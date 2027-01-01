import FourierSchur.PulseGeneration.BookFineTape
import FourierSchur.Recursion.RecursionNodeTreeCost
import FourierSchur.Uniformity.PositiveMatrixSign
import FourierSchur.Uniformity.PositiveCostJoinLog
import FourierSchur.CollectiveSwaps.One
import FourierSchur.CircuitPrimitives.CBuildPadding
import FourierSchur.Uniformity.PositiveVariableMiddleSplit
import FourierSchur.Uniformity.GridOffset
import FourierSchur.TensorPowers.Depth
import FourierSchur.Hecke.BasisChange
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.ExteriorPowers.ExteriorFlowFixed
import FourierSchur.Recursion.Direct
import FourierSchur.CircuitAssembly.Charge

-- Main Swap Envelope
section

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open ExteriorJoin (SwapAction)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open EffectiveLibraryBits SmallUniform
open SmallEraseTM (parameters)
variable {t d L A : ℕ} {p C c : ℝ}
variable {w J F : ℕ → ℕ} {D : ∀ x, Circuit (w x)}
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
open QueryPhysical (Library Billed squares squares_append)
open Recursion (radius weight radius_nonneg radius_one)
variable {T r e g : ℕ} {B S R : ℝ} {cs : List ℕ}
open RecursionNode (Receipt Chunk multiplier program)
variable {P W : ℕ} {rows : List Chunk}
variable {f : ℕ}

/-! A common polylogarithmic multiplier for all node prices. -/
section
def coefficient (C : ℝ) (r : ℕ) : ℝ := 1 + 22^r * C

def exponent (p : ℝ) (e d f : ℕ) : ℝ := ((5+e:ℕ):ℝ) * (p-1) + ((f*d:ℕ):ℝ)

def ceiling (p C : ℝ) (e d f r L : ℕ) : ℝ :=
  coefficient C r * (L:ℝ)^exponent p e d f

theorem coefficient_pos (hC : 0 < C) (r : ℕ) : 0 < coefficient C r := by
  unfold coefficient
  positivity

theorem exponent_nonneg (hp : 2 ≤ p) (e d f : ℕ) : 0 ≤ exponent p e d f := by
  have h : 0 ≤ p - 1 := by linarith
  unfold exponent
  positivity

theorem envelope (hp : 2 ≤ p) (hC : 0 < C) (hL : 100 ≤ L)
    (hP : P ≤ L^e) (hT : T ≤ L^f) :
    Transfer.factor p (multiplier L P) (surcharge C d T r) ≤
      ceiling p C e d f r L := by
  let E : ℝ := ((5+e:ℕ):ℝ)
  let F : ℝ := ((f*d:ℕ):ℝ)
  have hL₁ : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL₀ : (0:ℝ) < L := by linarith
  have hB : multiplier L P ≤ (L:ℝ)^E := by
    unfold E
    rw [Real.rpow_natCast]
    exact RecursionNode.multiplier_le hL hP
  have hS : surcharge C d T r ≤ 22^r * C * (L:ℝ)^F := by
    unfold F surcharge
    rw [Real.rpow_natCast,pow_mul]
    gcongr
    exact_mod_cast hT
  have hB₀ : 0 ≤ multiplier L P := by unfold multiplier; positivity
  have hS₀ := surcharge_nonneg hC d T r
  have hh := Real.rpow_le_rpow hB₀ hB (sub_nonneg.mpr hp)
  have hz : E ≤ exponent p e d f := by
    change E ≤ E*(p-1)+F
    nlinarith [show 0 ≤ E by unfold E; positivity,show 0 ≤ F by unfold F; positivity]
  calc
    _ ≤ (L:ℝ)^exponent p e d f +
        (L:ℝ)^E * ((L:ℝ)^E)^(p-2) * (22^r*C*(L:ℝ)^F) :=
      add_le_add (hB.trans (Real.rpow_le_rpow_of_exponent_le hL₁ hz))
        (mul_le_mul (mul_le_mul hB hh (by positivity) (by positivity)) hS hS₀ (by positivity))
    _ = _ := by
      have he : (L:ℝ)^E * ((L:ℝ)^E)^(p-2) * (L:ℝ)^F = (L:ℝ)^exponent p e d f := by
        rw [← Real.rpow_mul hL₀.le,← Real.rpow_add hL₀,← Real.rpow_add hL₀]
        congr 1
        change E + E*(p-2) + F = E*(p-1)+F
        ring
      unfold ceiling coefficient
      rw [← he]
      ring

theorem node_bound (hp : 2 ≤ p) (hC : 0 < C) (hD : Whole p C d D)
    (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (hP : P ≤ L^e) (hT : T ≤ L^f)
    (h : List.Forall₂ (Receipt m P) (program L m W) rows)
    (hb : Billed (library D T r) U (rows.map Chunk.gates).sum (rows.flatMap Chunk.tensors)) :
    (U.length:ℝ) ≤ weight (p-2) m W * ceiling p C e d f r L := by
  have hx := radius_nonneg m W
  exact (node hp hC hD hL hw hw' hm h hb).trans
    (mul_le_mul_of_nonneg_left (envelope hp hC hL hP hT) (by unfold weight; positivity))

end

/-! Interleave ordinary gates, swap invocations and directly recursive
narrow Fourier calls. Placements are on the original physical lists. -/
section
open RecursionNode (fourierChildren)
abbrev Item := ℕ × ℕ
abbrev Device := Σ n, Circuit n
variable {Y : Item → Device} {lib : Library} {calls : List Item}

inductive Mixed (lib : Library) (Y : Item → Device) {n : ℕ} :
    Circuit n → ℕ → List ℕ → List Item → Prop
  | localGates {U : Circuit n} {g : ℕ} {cs : List ℕ} :
      Billed lib U g cs → Mixed lib Y U g cs []
  | fourier {U : Circuit n} {i : Item} {j : ℕ} :
      j ≤ 1 → parts (Y i).2 i.1 j n i.1 U → Mixed lib Y U 0 [] [i]
  | seq {U V : Circuit n} {g h : ℕ} {cs ds : List ℕ} {l m : List Item} :
      Mixed lib Y U g cs l → Mixed lib Y V h ds m →
        Mixed lib Y (U++V) (g+h) (cs++ds) (l++m)

def fees (Y : Item → Device) (l : List Item) : ℕ :=
  (l.map fun i => (Y i).2.length).sum

theorem Mixed.separate (h : Mixed lib Y U g cs calls) :
    ∃ V : Circuit n, Billed lib V g cs ∧ U.length ≤ V.length + 22*fees Y calls := by
  induction h with
  | localGates h => exact ⟨_,h,by simp [fees]⟩
  | @fourier U i j hj h =>
    have h₁ : 22^j ≤ (22:ℕ) := (Nat.pow_le_pow_right (by decide : 0 < 22) hj).trans_eq
      (pow_one _)
    have hh := (cell h).trans (Nat.mul_le_mul_right _ h₁)
    refine ⟨[],.gates [],?_⟩
    simpa [fees] using hh
  | seq _ _ ih ig =>
    obtain ⟨V,hv,h₁⟩ := ih
    obtain ⟨Z,hz,h₂⟩ := ig
    refine ⟨V++Z,.seq hv hz,?_⟩
    simp only [fees,List.length_append,List.map_append,List.sum_append] at *
    omega

theorem Mixed.split (h : Mixed lib Y U g cs calls) {l : List Item} (hl : calls.Perm l) :
    ∃ V : Circuit n, Billed lib V g cs ∧
      (U.length:ℝ) ≤ V.length + 22*(l.map fun i => ((Y i).2.length:ℝ)).sum := by
  obtain ⟨V,hv,hs⟩ := h.separate
  refine ⟨V,hv,?_⟩
  rw [fees,(hl.map (fun i => (Y i).2.length)).sum_eq] at hs
  have hr := Nat.cast_le (α:=ℝ) |>.mpr hs
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_list_sum,List.map_map,
    Function.comp_def] using hr

end

/-! All costs are measured on the indexed physical gate lists. At each node
the recursive calls may be interleaved and permuted. Counting multiplicities
and the factor 22 for a control still gives the required contraction. -/
section
open RecursionNode (fourierChildren)
variable {Y : Item → Device} {lib : Library} {calls : List Item}

inductive Installed (D : ∀ x, Circuit (w x)) (L e T r : ℕ) :
    ℕ → ℕ → ℕ → Device → Prop
  | step {k m W n P : ℕ} {rows : List Chunk} {U : Circuit n}
      {calls : List Item} {Y : Item → Device}
      (cap : P ≤ L^e)
      (site : List.Forall₂ (Receipt m P) (program L m W) rows)
      (gates : Mixed (library D T r) Y U (rows.map Chunk.gates).sum
        (rows.flatMap Chunk.tensors) calls)
      (order : calls.Perm (fourierChildren L m W))
      (children : ∀ i ∈ fourierChildren L m W, Installed D L e T r k i.1 i.2 (Y i)) :
      Installed D L e T r (k+1) m W ⟨n,U⟩

theorem monotone_power (hp : 2 ≤ p) {a b : ℕ} (ha : a ≤ m) (hb : b ≤ W) :
    radius a b ^ (p-2) ≤ radius m W ^ (p-2) :=
  Real.rpow_le_rpow (radius_nonneg _ _) (Transfer.radius_mono ha hb) (sub_nonneg.mpr hp)

theorem controlled (hp : 2 ≤ p) (hB : 0 ≤ B) (hL : 1000 ≤ L)
    (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (h : ∀ i ∈ fourierChildren L m W, ((Y i).2.length:ℝ) ≤ 2*weight (p-2) i.1 i.2 * B) :
    22*((fourierChildren L m W).map fun i => ((Y i).2.length:ℝ)).sum ≤ weight (p-2) m W * B := by
  have hR := radius_nonneg m W
  have hi := RecursionNode.controlled_mass hL hw hw' hm
  have hv := (RecursionNode.valid_children (by omega : 100 ≤ L) hw hw' hm).2.1
  let R : ℝ := radius m W ^ (p-2)
  have ht : 44*((((fourierChildren L m W).map Prod.fst).sum:ℕ):ℝ) ≤ m := by exact_mod_cast hi
  have hs := RecursionNode.sum_cost (xs:=fourierChildren L m W) (B:=R*B)
    (fun i => ((Y i).2.length:ℝ)) (by
      intro i hz
      obtain ⟨_,ha,_,hb⟩ := hv i hz
      refine (h i hz).trans ?_
      calc
        _ ≤ 2*((i.1:ℝ)*R)*B := by
          have hhi : radius i.1 i.2 ^ (p-2) ≤ R :=
            monotone_power (m:=m) (W:=W) hp ha.le (hb.le.trans (min_le_left _ _))
          rw [weight]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg _)) (by norm_num)) hB
        _ = _ := by ring)
  refine (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 22)).trans ?_
  have hn : 0 ≤ R := by unfold R; positivity
  change _ ≤ ((m:ℝ)*R)*B
  linarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg hn hB)]

theorem tree_cost (hp : 2 ≤ p) (hC : 0 < C) (hD : Whole p C d D)
    (hL : 1000 ≤ L) (hT : T ≤ L^f)
    (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    {F : Device} (h : Installed D L e T r k m W F) :
    (F.2.length:ℝ) ≤ 2 * weight (p-2) m W * ceiling p C e d f r L := by
  have hb : 0 ≤ ceiling p C e d f r L :=
    mul_nonneg (coefficient_pos hC r).le (Real.rpow_nonneg (by positivity) _)
  induction h with
  | @step k m W n P rows U calls Y hP hs hg ho _ ih =>
    obtain ⟨V,hv,hl⟩ := hg.split ho
    have hx := node_bound hp hC hD (by omega : 100 ≤ L) hw hw' hm hP hT hs hv
    have hy := controlled (Y:=Y) hp hb hL hw hw' hm (by
      intro i hi
      obtain ⟨_,ha,h₀,h₁⟩ := (RecursionNode.valid_children
        (by omega : 100 ≤ L) hw hw' hm).2.1 i hi
      exact ih i hi h₀ (h₁.le.trans (min_le_right _ _)) (ha.le.trans hm))
    exact hl.trans ((add_le_add hx hy).trans_eq (by ring))

end

/-! Simultaneous composition of actual direct Fourier lists and their
clean promises. The local simulation uses the child accuracy from the
rectangular subroutine, not the final accuracy of the ancestor. -/
section
open RecursionNode (fourierChildren)
variable {Y : Item → Device} {lib : Library} {calls : List Item}
open GateBounds (narrow)
open RowHalvingScale (tolerance)
variable {A₀ : ℝ} {z : ℕ} {X : ℕ → Item → Device}

def sound (i : Item) (U : Device) (δ : ℝ) : Prop :=
  let Q := narrow Main.data i.1 i.2
  ∃ h : Q.wires ≤ U.1, ∀ x y, Q.valid x y → ‖x‖ = 1 → ‖defect U.2 h x y‖ ≤ δ

theorem sound.mono {i : Item} {U : Device} {δ δ' : ℝ} (h : sound i U δ) (hle : δ ≤ δ') :
    sound i U δ' := by
  obtain ⟨w,h⟩ := h
  exact ⟨w,fun x y hxy hn => (h x y hxy hn).trans hle⟩

def internal (k j : ℕ) : ℝ := 1+7*((k-j:ℕ):ℝ)

theorem close_level (hj : j+1 ≤ k) :
    internal k j = internal k (j+1) + 7 := by
  unfold internal
  rw [show k-j = k-(j+1)+1 by omega,Nat.cast_add,Nat.cast_one]
  ring

theorem cascade (hL : 1000 ≤ L) (hm : n ≤ 4^L)
    (localStep : ∀ j < k, ∀ i : Item, 1 ≤ i.2 → i.2 ≤ i.1 → i.1 ≤ n → i.2 ≤ W →
      i.1 < 2^(j+1) →
      let Z := X (j+1) i
      let A := internal k (j+1)
      (∃ P ≤ L^e, ∃ rows : List Chunk,
        List.Forall₂ (Receipt i.1 P) (program L i.1 i.2) rows ∧
        ∃ calls : List Item, calls.Perm (fourierChildren L i.1 i.2) ∧
          Mixed (library D T r) (X j) Z.2 (rows.map Chunk.gates).sum
            (rows.flatMap Chunk.tensors) calls) ∧
      ((∀ b ∈ fourierChildren L i.1 i.2, sound b (X j b) (tolerance (A+4) L / 80)) →
        sound i Z (Real.exp (-A*L)))) :
    ∀ j ≤ k, ∀ i : Item, 1 ≤ i.2 → i.2 ≤ i.1 → i.1 ≤ n → i.2 ≤ W →
      i.1 < 2^j →
      Installed D L e T r j i.1 i.2 (X j i) ∧
      sound i (X j i) (Real.exp (-internal k j * L)) := by
  intro j
  induction j with
  | zero =>
    intro _ i hi hv _ _ hs
    rw [pow_zero] at hs
    omega
  | succ j ih =>
    intro hj i hi hv hn hw hs
    have hl : 100 ≤ L := by omega
    have hsize := hn.trans hm
    have hshort := RecursionNode.small_children hl hi hv hsize hs
    have hchild := (RecursionNode.valid_children hl hi hv hsize).2.1
    have child (b : Item) (hb : b ∈ fourierChildren L i.1 i.2) :
        Installed D L e T r j b.1 b.2 (X j b) ∧
          sound b (X j b) (Real.exp (-internal k j * L)) := by
      obtain ⟨_,ha,h₁,h₂⟩ := hchild b hb
      exact ih (by omega) b h₁ (h₂.le.trans (min_le_right _ _)) (ha.le.trans hn)
        (h₂.le.trans ((min_le_left _ _).trans hw)) (hshort b hb)
    obtain ⟨⟨P,hP,rows,hg,calls,hcalls,hV⟩,run⟩ := localStep j hj i hi hv hn hw hs
    refine ⟨Installed.step hP hg hV hcalls (fun b hb => (child b hb).1),run ?_⟩
    intro b hb
    apply (child b hb).2.mono
    rw [close_level hj]
    exact RecursionNode.child_precision hl _

theorem root_sound {Q : GateBounds.Task} {δ : ℝ} {Z : Circuit (Q.wires+a)}
    (h : ∃ h : Q.wires ≤ Q.wires+a, ∀ x y, Q.valid x y → ‖x‖ = 1 →
      ‖defect Z h x y‖ ≤ δ) :
    ∀ x y, Q.valid x y → ‖x‖ = 1 →
      ‖run Z (clean _ a x) - clean _ a y‖ ≤ δ := by
  obtain ⟨hw,hv⟩ := h
  intro x y hxy hn
  have hz := hv x y hxy hn
  rw [defect,ReachPad_add] at hz
  exact hz

end

/-! The integer precision and recursive depth from binary inputs. -/
section
open EffectiveLibraryTime A2TM Computability
variable {H q : ℕ}

def ticks (H n q : ℕ) : ℕ := H+psClock n (6*q)
def level (H n q : ℕ) : ℕ := 2000*ticks H n q
def depth (H n q : ℕ) : ℕ := 2*ticks H n q + 1
def slope (H : ℕ) : ℝ := 2000*((H:ℝ) + psClockBinaryFactor)

theorem ticks_small {α : Type} [Data α] {n q : α → ℕ} (H : ℕ) (hn : Fast n) (hq : Fast q) :
    Small (fun i => ticks H (n i) (q i)) :=
  (Small.const H).add (psClock_six_small hn hq)

theorem level_small {α : Type} [Data α] {n q : α → ℕ} (H : ℕ) (hn : Fast n) (hq : Fast q) :
    Small (fun i => level H (n i) (q i)) :=
  (Small.const 2000).mul (ticks_small H hn hq)

theorem depth_small {α : Type} [Data α] {n q : α → ℕ} (H : ℕ) (hn : Fast n) (hq : Fast q) :
    Small (fun i => depth H (n i) (q i)) :=
  ((Small.const 2).mul (ticks_small H hn hq)).add (Small.const 1)

theorem ticks_large (H n q : ℕ) : 2 ≤ ticks H n q := by unfold ticks psClock; omega

theorem level_large (H n q : ℕ) : H ≤ level H n q := by unfold level ticks; omega

theorem slope_pos (H : ℕ) : 0 < slope H := by
  have h := psClockBinaryFactor_pos
  unfold slope
  positivity

theorem level_bound (H : ℕ) (hn : 2 ≤ n) (hq : 10 ≤ q) :
    (level H n q:ℝ) ≤ slope H * Real.log (2*(n:ℝ)*q) := by
  have h := mul_le_mul_of_nonneg_left (psCost_log_one hn hq) (Nat.cast_nonneg (α:=ℝ) H)
  have hi := psClock_binary_log hn hq
  unfold level slope ticks
  rw [Nat.cast_mul,Nat.cast_add]
  norm_num only [Nat.cast_ofNat]
  linarith

theorem ticks_bound (H : ℕ) (hn : 2 ≤ n) (hq : 10 ≤ q) :
    Real.log (2*n/(1/(q:ℝ))) ≤ ticks H n q := by
  have hz : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [one_div,div_inv_eq_mul]
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  have h := psClock_scale n (6*q)
  push_cast at h
  have h₂ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ (2:ℝ)^psClock n (6*q) := by nlinarith
    _ ≤ (2:ℝ)^ticks H n q :=
      pow_le_pow_right₀ (by norm_num) (by unfold ticks; omega)
    _ ≤ Real.exp 1 ^ ticks H n q := pow_le_pow_left₀ (by norm_num) h₂ _
    _ = _ := by rw [← Real.exp_nat_mul,mul_one]

theorem chosen_precision (H : ℕ) (hn : 2 ≤ n) (hq : 10 ≤ q) :
    let L := level H n q
    1000 ≤ L ∧ 1000+64*(1+7*(depth H n q:ℝ)) ≤ (L:ℝ) ∧
    n < 2^depth H n q ∧ n ≤ 4^L ∧ (n:ℝ) ≤ Real.exp L ∧
    Real.exp (-(1:ℝ)*L) ≤ 1/q := by
  have hq₁ : (10:ℝ) ≤ q := by exact_mod_cast hq
  exact RecursionNode.internal_precision (ticks_large H n q) (by omega : 1 ≤ n)
    (by positivity : (0:ℝ) < 1/q) (one_div_le_one_div_of_le (by norm_num) hq₁)
    (ticks_bound H hn hq)

end

end FourierSchur.MainSwap
end

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5900
noncomputable section
namespace FourierSchur.MainSwap
open RecursionNode (Site Tree Deck Request batch timed schedule valid_children fourierChildren program geometry)
open RowHalvingScale (Call Valid tolerance calls base halving extension terminal_scale)
open RowRecursionPrice (changes)
open RowRecursionChild (cap)
open InitSchedule (size)
open InitCapacity (factor)
variable {L m M W r v b J i k n : ℕ} {A : ℝ} {s : Site} {D : Deck}

/-! A fixed enlarged precision for every occurrence. Using the stage threshold
at the increasing depth parameter would put a variable inside a factorial.
Instead the validity inequalities are derived from the actual schedule
at N = L² before instantiating any approximation theorem. -/
section
theorem square_large (hL : 100 ≤ L) :
    L ≤ L^2 ∧ (4:ℝ)*L ≤ ((L^2:ℕ):ℝ) := by
  refine ⟨Nat.le_self_pow (by decide) _,?_⟩
  exact_mod_cast (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega : 4 ≤ L) : 4*L ≤ L^2)

theorem square_calls (h : RowHalvingScale.Input L M r v)
    (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (2*L))
    (hL : 100 ≤ L) (hx : 16 * (factor A 2 + 1) ≤ (L:ℝ))
    (hw : (b:ℝ)+1 ≤ factor A 2 * L) (he : size (base L r) J + M ≤ 2^b)
    (c : Call) (hc : c ∈ calls L M r v J) : Valid M r (L^2) c := by
  obtain ⟨hn,hk⟩ := square_large hL
  have hh : (2*factor A 2)*L ≤ ((L^2:ℕ):ℝ) := by
    rw [Nat.cast_pow,sq]
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) L]) (by positivity)
  rcases List.mem_append.mp hc with hu|hu
  · obtain ⟨i,hi,hi'⟩ := (RowHalvingScale.occurrence ..).mp hu
    obtain ⟨h₁,h₂,_⟩ := halving h ha (by omega) hn (by linarith) hh hw he i hi
    rcases hi' with rfl|rfl
    · exact h₁
    exact h₂
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
  have hy' := List.mem_reverse.mp hy
  have hyM : y.cap = M := by
    simp only [changes,List.mem_cons,List.not_mem_nil,or_false] at hy'
    rcases hy' with rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨_,hs,hb⟩ := terminal_scale h ha
  have he' := RowRecursionPrice.admissible (extension h) hs hn
    (by linarith : (2+1+1:ℝ)*L ≤ ((L^2:ℕ):ℝ)) y hy'
  rw [hyM] at he'
  exact ⟨hyM,he'.1,he'.2.1,hb,he'.2.2⟩

theorem square_batch (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L) (hx : 16 * (factor A 2 + 1) ≤ (L:ℝ))
    (hq : s ∈ program L m W) (ht : timed L m A J b s)
    (a : Call) (ha : a ∈ batch L m J s) :
    Valid (s.cap m) (s.divisor m) (L^2) a := by
  have hr := (schedule (by omega : 4 ≤ L) hw hw' hm).1 s hq
  cases s with
  | small => contradiction
  | leaf => contradiction
  | extend u s v =>
    obtain ⟨hv,_,hi⟩ := hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    have hs : s ≤ 2*m :=
      hi.upper.trans (Nat.mul_le_mul_left 2 (hi.site.trans (min_le_left _ _)))
    have hsize : ((s*v:ℕ):ℝ) ≤ Real.exp (3*L) := by
      rw [Nat.cast_mul,show 3*(L:ℝ) = L+L+L by ring,Real.exp_add,Real.exp_add]
      have hl : 100 ≤ (L:ℝ) := by exact_mod_cast hL
      have h2 : (2:ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp (L:ℝ)]
      have hx' : (s:ℝ) ≤ 2*m := by exact_mod_cast hs
      exact mul_le_mul (hx'.trans (mul_le_mul h2 he (by positivity) (by positivity)))
        ((Nat.cast_le.mpr (hv.trans hw')).trans he) (by positivity) (by positivity)
    have e : c.cap = min m (s*v) := by
      simp only [changes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨hn,hk⟩ := square_large hL
    have t := RowRecursionPrice.admissible hi hsize hn
      (by linarith : (3+1:ℝ)*L ≤ ((L^2:ℕ):ℝ)) c hc
    rw [e] at t
    exact ⟨e,t.1,t.2.1,le_rfl,t.2.2⟩
  | perm r v inv =>
    obtain ⟨_,hv,_,h₁,h₂,h₃⟩ := hr
    have hi : RowHalvingScale.Input L (cap m r v) r v :=
      ⟨by omega,h₁,h₂,h₃,min_le_right _ _⟩
    have hr' := h₃.trans (min_le_left _ _)
    have hs : ((r*v:ℕ):ℝ) ≤ Real.exp (2*L) := by
      rw [Nat.cast_mul,two_mul,Real.exp_add]
      exact mul_le_mul ((Nat.cast_le.mpr hr').trans he)
        ((Nat.cast_le.mpr (hv.trans hw')).trans he) (by positivity) (by positivity)
    exact square_calls hi hs hL hx ht.2.2.2.1 ht.2.2.2.2.1 a ha

theorem square_tree (hL : 100 ≤ L) (tree : Tree L k m W A D)
    (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hx : 1000+64*(A + 7*k) ≤ (L:ℝ)) :
    ∀ R ∈ D.requests, R.1.change.cap ≤ m ∧
      ∃ i : ℕ, i < k ∧ R.2 = tolerance (A+7*i+4) L ∧
        Valid R.1.change.cap 1 (L^2) R.1 := by
  induction tree with
  | @grow d m W A k J b ps steps children hcorrect ih =>
    rw [Nat.cast_succ] at hx
    intro R hR
    rcases List.mem_append.mp hR with h|h
    · obtain ⟨q,hq,hr'⟩ := List.mem_flatMap.mp h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr'
      have hg := geometry q ((schedule (by omega : 4 ≤ L) hw hw' hm).1 _ hq)
      have hf : 16 * (factor (A+4) 2 + 1) ≤ (L:ℝ) := by
        unfold factor
        linarith [Nat.cast_nonneg (α:=ℝ) d]
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := square_batch hL hw hw' hm he hf hq (steps q hq) a ha
      refine ⟨h₁.le.trans hg.2.1,0,by omega,by simp,?_⟩
      simp only [Nat.cast_zero,mul_zero,add_zero,h₁]
      exact ⟨h₁,h₂,h₃,hg.1.trans h₄,h₅⟩
    obtain ⟨j,hj,hr'⟩ := List.mem_flatMap.mp h
    obtain ⟨_,hc,hv,hw₂⟩ := (valid_children hL hw hw' hm).2.1 j hj
    obtain ⟨hn,i,hi,ht,hs⟩ := ih j hj hv (hw₂.le.trans (min_le_right _ _))
      (hc.le.trans hm) ((Nat.cast_le.mpr hc.le).trans he) (by linarith) R hr'
    refine ⟨hn.trans hc.le,i+1,by omega,?_,hs⟩
    rw [Nat.cast_succ,show A+7*((i:ℝ)+1)+4 = A+7+7*i+4 by ring,ht]

theorem fixed_tolerance (hi : i < k) (hL : 100 ≤ L)
    (hx : 1000+64*(A+7*k) ≤ (L:ℝ)) :
    Real.exp (-((L^2:ℕ):ℝ)) ≤ tolerance (A+7*i+4) L / 80 := by
  have hl : (100:ℝ) ≤ L := by exact_mod_cast hL
  have hv : (i:ℝ) ≤ k := by exact_mod_cast hi.le
  have hb : (80:ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp (L:ℝ)]
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 80)).mpr
  refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,tolerance,Real.exp_le_exp,Nat.cast_pow,sq]
  have h : A+7*i+4+1+1+1 ≤ (L:ℝ) := by linarith
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) L)]

end

/-! The squared logarithmic clock suffices for all basis changes in the
recursion tree. Every estimate now refers to the same fixed exponents. -/
section
variable {q H : ℕ}
open QueryPulseThreshold (threshold callBits callExponent pulseDegree)
open GateBounds (narrow)

theorem data {c : Call} (h : Valid c.change.cap 1 (L^2) c)
    (hL : threshold 1 1 10 ≤ L) (hk : k ≤ c.change.cap) :
    let N := L^2
    QuerySegmentsFlow.Data (2*k) c.change.alphabet c.change.limit N 2 10 (1+1)
      c.D (1+1) c.z ∧
    ((Nat.clog 2 k + 1:ℕ):ℝ) ≤ (N:ℝ)^2 ∧ (3:ℝ) ≤ (N:ℝ)^2 := by
  obtain ⟨_,_,hm,hr,hp,_,hv,_,hd,hD,h₀,h₁,hz⟩ := h
  have hmd : (k:ℝ) ≤ (c.D:ℝ)^2 := by exact_mod_cast hk.trans hp
  exact QueryPulseThreshold.data (A:=1) (C:=1) (r:=10)
    le_rfl le_rfl (hL.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) L))
    (by exact_mod_cast hr) hmd (Nat.cast_le.mpr hd) (Nat.cast_le.mpr hv)
    (by rw [one_mul]; exact hD)
    (by rw [one_mul]; exact (Nat.cast_le.mpr hk).trans hm) h₀ h₁ hz

theorem digital {c : Call} {δ : ℝ} (h : Valid c.change.cap 1 (L^2) c)
    (hL : threshold 1 1 10 ≤ L) (hδ : δ ≤ Real.exp (-callExponent 1 1 10 * (L^2:ℕ))) :
    QueryPhysical.accuracy (callBits (L^2) 1 1 10) c.change.cap c.change.alphabet c.D δ ≤
      Real.exp (-(1+1+pulseDegree 1 1 10)*(L^2:ℕ)) := by
  obtain ⟨_,_,hm,hr,_,_,_,_,hd,hD,_⟩ := h
  exact QueryPulseThreshold.precision (A:=1) (C:=1) (r:=10)
    (hL.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) L))
    (by rw [one_mul]; exact hm)
    (by rw [one_mul]; exact (Nat.cast_le.mpr hd).trans hD) hr hδ

theorem fixed_requests (H : ℕ) (hn : 2 ≤ n) (hq : 10 ≤ q)
    (hw : 1 ≤ W) (hw' : W ≤ n) :
    let L := level H n q
    ∃ D : Deck, Tree L (depth H n q) n W 1 D ∧
      (∀ R ∈ D.requests, R.1.change.cap ≤ n ∧
        Valid R.1.change.cap 1 (L^2) R.1 ∧ Real.exp (-((L^2:ℕ):ℝ)) ≤ R.2 / 80) ∧
      ∀ G : Call → ℝ,
        (∀ c, c.change.cap ≤ n → Valid c.change.cap 1 (L^2) c →
          ∀ h : 1 ≤ c.change.alphabet,
            AppendPort.Change c.change.cap c.change.alphabet c.change.limit h
              (Real.exp (-Real.pi*c.z)) (G c) (Real.exp (-((L^2:ℕ):ℝ)))) →
        (narrow Main.data n W).both (D.fee (fun R => G R.1)) (1/q) := by
  intro L
  obtain ⟨hL,hx,_,hm,he,_⟩ := chosen_precision H hn hq
  have hq' : (10:ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨D,tree,hc,_⟩ := RecursionNode.at_precision (ticks_large H n q) hw hw'
    (by positivity : (0:ℝ) < 1/q) (one_div_le_one_div_of_le (by norm_num) hq')
    (ticks_bound H hn hq)
  have hv : ∀ R ∈ D.requests, R.1.change.cap ≤ n ∧
      Valid R.1.change.cap 1 (L^2) R.1 ∧ Real.exp (-((L^2:ℕ):ℝ)) ≤ R.2 / 80 := by
    intro R hR
    obtain ⟨hc,i,hi,ht,hV⟩ := square_tree (by omega : 100 ≤ level H n q)
      tree hw hw' hm he hx R hR
    exact ⟨hc,hV,by rw [ht]; exact fixed_tolerance (A:=1) hi (by omega : 100 ≤ level H n q) hx⟩
  refine ⟨D,tree,hv,fun G hg => hc (fun R => G R.1) ?_⟩
  intro R hR h
  obtain ⟨hcap,hV,hδ⟩ := hv R hR
  apply RectEncoder.weaken (hg R.1 hcap hV h) le_rfl
  have h₀ := (Real.exp_pos _).le.trans hδ
  linarith

end

end FourierSchur.MainSwap
end

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open ExteriorJoin (SwapAction)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open EffectiveLibraryBits SmallUniform
open SmallEraseTM (parameters)
variable {t d L A : ℕ} {p C c : ℝ}
variable {w J F : ℕ → ℕ} {D : ∀ x, Circuit (w x)}
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
open QueryPhysical (Library Billed squares squares_append)
open Recursion (radius weight radius_nonneg radius_one)
variable {T r e g : ℕ} {B S R : ℝ} {cs : List ℕ}

/-! Local payment for a Proposition 7.1 bank. Only dimensions actually
licensed by its own slot certificates are needed. In particular the
denominator stays D at this step, even when the alphabet is smaller. -/
section
open QueryPhysical (Proposition71 Priced)
variable {M K w₀ G h : ℕ} {δ : ℝ} {lib : Library}

def restricted (lib : Library) (R : ℝ) : Library :=
  fun n a U => lib n a U ∧ (a:ℝ) ≤ R

theorem restricted_billed (hb : Billed lib U g cs)
    (ha : ∀ a ∈ cs, (a:ℝ) ≤ R) : Billed (restricted lib R) U g cs := by
  induction hb with
  | gates => exact .gates _
  | call h => exact .call ⟨h,ha _ List.mem_cons_self⟩
  | seq _ _ ih ig =>
    exact .seq (ih fun a h => ha _ (List.mem_append_left _ h))
      (ig fun a h => ha _ (List.mem_append_right _ h))

def limit (M w₀ G : ℕ) : ℝ := max 1 ((M:ℝ)/w₀)*G

theorem restricted_family (h₇ : Proposition71 lib h M j w₀ G δ) :
    Proposition71 (restricted lib (limit M w₀ G)) h M j w₀ G δ := by
  intro K a hK hK' ha ha'
  obtain ⟨u,hu,V,g,hg,l,hl,hb,hV,run⟩ := h₇ _ _ hK hK' ha ha'
  refine ⟨u,hu,V,g,hg,l,hl,hb,restricted_billed hV ?_,run⟩
  intro b h
  exact (hb _ h).trans (mul_le_mul_of_nonneg_right
    (max_le_max le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr hK') (by positivity)))
    (by positivity))

def tariff (p C : ℝ) (d T r : ℕ) (R : ℝ) :=
  ⌈R^(p-2) * surcharge C d T r⌉₊

theorem restricted_price (hp : 2 ≤ p) (hC : 0 < C) (hD : Whole p C d D) :
    Priced (restricted (library D T r) R) (tariff p C d T r R) := by
  rintro n a U ⟨h,hR⟩
  have hh : Billed (library D T r) U 0 [a] := .call h
  have hm := paid_cost hp hC hD hh (R:=R) (by simpa using hR)
  simp only [Nat.cast_zero,zero_add,squares,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero,Nat.cast_pow] at hm
  have he := hm.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))
  unfold tariff
  exact_mod_cast he

theorem bank (hp : 2 ≤ p) (hC : 0 < C) (hD : Whole p C d D)
    (hm : 0 < M) (hj : 0 < j) (hw : j ≤ w₀) (hδ : 0 ≤ δ)
    (h₇ : Proposition71 (library D T r) h M j w₀ G δ) :
    QuerySegmentsBank.Bank (restricted (library D T r) (limit M w₀ G)) h M j w₀ G
      (tariff p C d T r (limit M w₀ G)) δ :=
  ⟨restricted_family h₇,restricted_price hp hC hD,hδ,hm,hj,hw⟩

theorem tariff_bound (hC : 0 < C) (hR : 0 ≤ R) :
    (tariff p C d T r R:ℝ) ≤ R^(p-2) * surcharge C d T r + 1 := by
  have h := surcharge_nonneg hC d T r
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ R^(p-2) * surcharge C d T r)).le

end

/-! One threshold and one internal time for all occurrences of the primitive.
The natural powers in the printing bounds depend only on the fixed input
exponents of the local reduction. -/
section
open RecursionNode (Receipt Chunk multiplier program)
variable {P W : ℕ} {rows : List Chunk}
variable {f : ℕ}
open EffectiveLibraryTime A2TM Computability
variable {H q : ℕ}
open QueryPulseThreshold (threshold callBits callExponent pulseDegree)

def minimum (e : ℕ) : ℕ :=
  max (6+e) (max (threshold 1 1 10) ⌈callExponent 1 1 10⌉₊)

theorem threshold_le (h : minimum e ≤ L) : threshold 1 1 10 ≤ L :=
  (le_max_left _ _).trans ((le_max_right _ _).trans h)

theorem cube_error (h : minimum e ≤ L) :
    Real.exp (-((L^3:ℕ):ℝ)) ≤ Real.exp (-callExponent 1 1 10 * (L^2:ℕ)) := by
  have hs : callExponent 1 1 10 ≤ (L:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans h)))
  rw [Real.exp_le_exp,neg_mul,neg_le_neg_iff,Nat.cast_pow,Nat.cast_pow,pow_succ' (L:ℝ) 2]
  exact mul_le_mul_of_nonneg_right hs (by positivity)

theorem cube_rounding {c₀ : RowHalvingScale.Call}
    (h : RowHalvingScale.Valid c₀.change.cap 1 (L^2) c₀)
    (hL : minimum e ≤ L) :
    QueryPhysical.accuracy (callBits (L^2) 1 1 10) c₀.change.cap c₀.change.alphabet c₀.D
      (Real.exp (-((L^3:ℕ):ℝ))) ≤ Real.exp (-(1+1+pulseDegree 1 1 10)*(L^2:ℕ)) :=
  digital h (threshold_le hL) (cube_error hL)

theorem dimension_fit (h : minimum e ≤ L) (hm : (m:ℝ) ≤ Real.exp L)
    (ha : (a:ℝ) ≤ m*(L:ℝ)^(5+e)) : (a:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) := by
  have ht : 6+e ≤ L := (le_max_left _ _).trans h
  have hL : (L:ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp (L:ℝ)]
  refine ha.trans ((mul_le_mul hm (pow_le_pow_left₀ (by positivity) hL _)
    (by positivity) (by positivity)).trans ?_)
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,Nat.cast_pow,sq]
  have h₀ : ((6+e:ℕ):ℝ) ≤ L := by exact_mod_cast ht
  have hi := mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg (α:=ℝ) L)
  push_cast at hi ⊢
  linarith

theorem dimension_cube (h : minimum e ≤ L) (hm : (m:ℝ) ≤ Real.exp L)
    (ha : (a:ℝ) ≤ m*(L:ℝ)^(5+e)) : (a:ℝ) ≤ Real.exp ((L^3:ℕ):ℝ) := by
  have ht : 6+e ≤ L := (le_max_left _ _).trans h
  exact (dimension_fit h hm ha).trans (Real.exp_le_exp.mpr
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 2 ≤ 3))))

theorem license (hL : 100 ≤ L) (h : minimum e ≤ L)
    (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) (hs : (m:ℝ) ≤ Real.exp L)
    (hP : P ≤ L^e) (hr : List.Forall₂ (Receipt m P) (program L m W) rows)
    (ha : a ∈ rows.flatMap Chunk.tensors) : (a:ℝ) ≤ Real.exp ((L^3:ℕ):ℝ) := by
  have hh := (ledger hL hw hw' hm hr).2.2 a ha
  have hx : Recursion.radius m W ≤ (m:ℝ) :=
    (min_le_left _ _).trans (Nat.cast_le.mpr hw')
  apply dimension_cube h hs
  exact hh.trans (mul_le_mul hx (RecursionNode.multiplier_le hL hP)
    (by unfold multiplier; positivity) (by positivity))

theorem licensed (hD : Whole p C d D) (hL : 100 ≤ L) (h : minimum e ≤ L)
    (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) (hs : (m:ℝ) ≤ Real.exp L)
    (hP : P ≤ L^e) (hr : List.Forall₂ (Receipt m P) (program L m W) rows)
    (ha : a ∈ rows.flatMap Chunk.tensors) (ha' : 1 ≤ a) :
    ((D (Nat.pair a (L^3))).length:ℝ) ≤ price p C d a (L^3) ∧
    SwapAction (D (Nat.pair a (L^3))) (32*L^3) (a^2) a (Real.exp (-((L^3:ℕ):ℝ))) :=
  hD a (L^3) ha' (Nat.pow_pos (by omega : 0 < L))
    (license hL h hw hw' hm hs hP hr ha)

end

/-! Evaluate the physical recursion on the binary clock, then convert the
very same generated width family to the four conclusions of Theorem 1.1. -/
section
open RecursionNode (Receipt Chunk multiplier program)
variable {P W : ℕ} {rows : List Chunk}
variable {f : ℕ}
open EffectiveLibraryTime A2TM Computability
variable {H q : ℕ}
open GateBounds (narrow)
open FourierSchur.Uniform (Instance problem params generated statement)
variable {a₀ : Instance → ℕ}
variable {V₀ : ∀ x, Circuit ((problem (narrow Main.data) x).wires + a₀ x)}

def capital (p C : ℝ) (e d f r H : ℕ) :=
  2 * coefficient C r * (slope H)^exponent p e d f

theorem capital_pos (hC : 0 < C) (p : ℝ) (e d f r H : ℕ) :
    0 < capital p C e d f r H := by
  have h := coefficient_pos hC r
  have h' := slope_pos H
  unfold capital
  positivity

theorem exponent_pos (hp : 2 ≤ p) (e d f : ℕ) : 0 < exponent p e d f := by
  have h : 0 < p-1 := by linarith
  unfold exponent
  positivity

theorem evaluated (hp : 2 ≤ p) (hC : 0 < C) (hD : Whole p C d D)
    (hn : 2 ≤ n) (hq : 10 ≤ q) (hw : 1 ≤ W) (hw' : W ≤ n)
    {N : ℕ} {U : Circuit N} (hT : T ≤ (level H n q)^f)
    (h : Installed D (level H n q) e T r (depth H n q) n W ⟨_,U⟩) :
    (U.length:ℝ) ≤ weight (p-2) n W *
      (capital p C e d f r H * Real.log (2*(n:ℝ)*q)^exponent p e d f) := by
  obtain ⟨hL,_,_,hm,_,_⟩ := chosen_precision H hn hq
  have hy := tree_cost hp hC hD hL hT hw hw' hm h
  have hs := slope_pos H
  have hl := zero_lt_one.trans_le (psCost_log_one hn hq)
  have hh := Real.rpow_le_rpow (Nat.cast_nonneg _) (level_bound H hn hq)
    (exponent_nonneg hp e d f)
  rw [Real.mul_rpow hs.le hl.le] at hh
  have hc := coefficient_pos hC r
  have hR := radius_nonneg n W
  have hW : 0 ≤ weight (p-2) n W := by unfold weight; positivity
  refine hy.trans ?_
  unfold ceiling capital
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hc.le)
    (show 0 ≤ 2*weight (p-2) n W by positivity)).trans_eq (by ring)

theorem dispatch (hp : 2 ≤ p) (hC : 0 < C) (hD : Whole p C d D)
    (H e f r : ℕ)
    (hv : Generation.Uniform params _ V₀)
    (h : ∀ x : Instance, 2 ≤ x.1 → 1 ≤ x.2.1 → x.2.1 ≤ x.1 → 10 ≤ x.2.2 →
      let L := level H x.1 x.2.2
      (∃ T ≤ L^f, Installed D L e T r (depth H x.1 x.2.2) x.1 x.2.1 ⟨_,V₀ x⟩) ∧
      ∀ u v, (problem (narrow Main.data) x).valid u v → ‖u‖ = 1 →
        ‖run (V₀ x) (clean _ (a₀ x) u) - clean _ (a₀ x) v‖ ≤ Real.exp (-(1:ℝ)*L)) :
    statement Main.data p := by
  apply from_width hp (capital_pos hC p e d f r H) (exponent_pos hp e d f)
  refine ⟨a₀,V₀,hv,TMAdjoint.uniform_dagger hv,?_⟩
  rintro x ⟨hn,hw,hw'⟩ hq
  obtain ⟨⟨T,ht,hu⟩,hv'⟩ := h x hn hw hw' hq
  refine ⟨evaluated hp hC hD hn hq hw hw' ht hu,?_⟩
  intro u v h₁ h₂
  exact (hv' u v h₁ h₂).trans (chosen_precision H hn hq).2.2.2.2.2

end

/-! Feed an integer-clock generator the time computed from the original
reciprocal binary input. The external matrix precision stays unchanged. -/
section
open RecursionNode (Receipt Chunk multiplier program)
variable {P W : ℕ} {rows : List Chunk}
variable {f : ℕ}
open EffectiveLibraryTime A2TM Computability
variable {H q : ℕ}
open GateBounds (narrow)
open FourierSchur.Uniform (Instance problem params generated statement)
variable {a₀ : Instance → ℕ}
variable {V₀ : ∀ x, Circuit ((problem (narrow Main.data) x).wires + a₀ x)}

def bind (H : ℕ) (x : Instance) : Instance :=
  (x.1,x.2.1,ticks H x.1 x.2.2)

theorem bind_fast (H : ℕ) : Fast (fun z => callKey (bind H (callParse z))) := by
  have hq := TMPair.unpair.snd.comp TMPair.unpair.snd
  have ht := (ticks_small H TMPair.unpair.fst hq).binary
  exact fast_two (f:=Nat.pair) TMPair.pair TMPair.unpair.fst
    (fast_two (f:=Nat.pair) TMPair.pair (TMPair.unpair.fst.comp TMPair.unpair.snd) ht)

theorem bind_print (H : ℕ) (hv : Generation.Uniform params _ V₀) :
    Generation.Uniform params (fun x => (problem (narrow Main.data) x).wires + a₀ (bind H x))
      (fun x => V₀ (bind H x)) :=
  uniform_call_map hv (bind H) (bind_fast H)

theorem from_clock (hp : 2 ≤ p) (hC : 0 < C) (hD : Whole p C d D)
    (H e f r : ℕ)
    (hv : Generation.Uniform params _ V₀)
    (h : ∀ x : Instance, 2 ≤ x.1 → 1 ≤ x.2.1 → x.2.1 ≤ x.1 →
      let L := 2000*x.2.2
      let k := 2*x.2.2+1
      H ≤ L → 1000 ≤ L → 1000+64*(1+7*(k:ℝ)) ≤ (L:ℝ) →
      x.1 < 2^k → x.1 ≤ 4^L → (x.1:ℝ) ≤ Real.exp L →
      (∃ T ≤ L^f, Installed D L e T r k x.1 x.2.1 ⟨_,V₀ x⟩) ∧
      ∀ u v, (problem (narrow Main.data) x).valid u v → ‖u‖ = 1 →
        ‖run (V₀ x) (clean _ (a₀ x) u) - clean _ (a₀ x) v‖ ≤ Real.exp (-(1:ℝ)*L)) :
    statement Main.data p := by
  apply dispatch (a₀:=fun x => a₀ (bind H x)) (V₀:=fun x => V₀ (bind H x))
    hp hC hD H e f r (bind_print H hv)
  intro x hn hw hw' hq
  obtain ⟨hL,hx,hd,hm,he,_⟩ := chosen_precision H hn hq
  exact h (bind H x) hn hw hw' (level_large H _ _) hL hx hd hm he

end

/-! Local direct circuits suffice when the printed root is the very same
list. The recursive error and total price are both consequences here. -/
section
open RecursionNode (Receipt Chunk multiplier program)
variable {P W : ℕ} {rows : List Chunk}
variable {f : ℕ}
open EffectiveLibraryTime A2TM Computability
variable {H q : ℕ}
open GateBounds (narrow)
open FourierSchur.Uniform (Instance problem params generated statement)
variable {a₀ : Instance → ℕ}
variable {V₀ : ∀ x, Circuit ((problem (narrow Main.data) x).wires + a₀ x)}
open RecursionNode (fourierChildren)
open RowHalvingScale (tolerance)

theorem composition (hp : 2 ≤ p) (hC : 0 < C) (hD : Whole p C d D)
    (H e f r : ℕ)
    (hv : Generation.Uniform params _ V₀)
    (X : Instance → ℕ → Item → Device)
    (eqRoot : ∀ x : Instance, X x (2*x.2.2+1) (x.1,x.2.1) = ⟨_,V₀ x⟩)
    (localStep : ∀ x : Instance, 2 ≤ x.1 → 1 ≤ x.2.1 → x.2.1 ≤ x.1 →
      let L := 2000*x.2.2
      let k := 2*x.2.2+1
      H ≤ L → 1000 ≤ L → 1000+64*(1+7*(k:ℝ)) ≤ (L:ℝ) →
      x.1 < 2^k → x.1 ≤ 4^L → (x.1:ℝ) ≤ Real.exp L →
      ∀ j < k, ∀ i : Item, 1 ≤ i.2 → i.2 ≤ i.1 → i.1 ≤ x.1 → i.2 ≤ x.2.1 →
      i.1 < 2^(j+1) →
      let Z := X x (j+1) i
      let A := internal k (j+1)
      (∃ P ≤ L^e, ∃ rows : List Chunk,
        List.Forall₂ (Receipt i.1 P) (program L i.1 i.2) rows ∧
        ∃ calls : List Item, calls.Perm (fourierChildren L i.1 i.2) ∧
          Mixed (library D (L^f) r) (X x j) Z.2 (rows.map Chunk.gates).sum
            (rows.flatMap Chunk.tensors) calls) ∧
      ((∀ b ∈ fourierChildren L i.1 i.2,
          sound b (X x j b) (tolerance (A+4) L / 80)) → sound i Z (Real.exp (-A*L)))) :
    statement Main.data p := by
  apply from_clock (a₀:=a₀) (V₀:=V₀) hp hC hD H e f r hv
  intro x hn hw hw' L k hH hL hlarge hs hm hexp
  have facts := cascade (X:=X x) (W:=x.2.1) (k:=k) (T:=L^f) (r:=r) (D:=D) (e:=e)
    hL hm (localStep x hn hw hw' hH hL hlarge hs hm hexp)
    k le_rfl (x.1,x.2.1) hw hw' le_rfl le_rfl hs
  have eq : X x k (x.1,x.2.1) = ⟨_,V₀ x⟩ := eqRoot x
  rw [eq,show internal k k = 1 by simp [internal]] at facts
  exact ⟨⟨L^f,le_rfl,facts.1⟩,root_sound (Q:=problem (narrow Main.data) x) facts.2⟩

end

end FourierSchur.MainSwap
end

end

-- Main Space Print Control
section

/-! # Output-sensitive binary printing of a list of controlled requests

Each entry uses a common scratch interval. Repeated requests occur in
the order supplied by the caller, including both orientations. -/
set_option autoImplicit false
set_option maxHeartbeats 252000
set_option maxRecDepth 7100
noncomputable section
namespace FourierSchur.MainInstall.Batch
open Model Model.Generation QueryPhysical EffectiveLibraryBits
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
open PulseSlot.Variable.Physical.Digit.Unified.Switch
open LayerEquipment
open Sequencer (atIndex)
universe u
variable {V : ℕ → Σ n, Circuit n} {lib : Library} {N M d D G W : ℕ}

abbrev Key := ℕ × ℕ × Bool × Bool

def base (V : ℕ → Σ n, Circuit n) (N D : ℕ) (x : Key) :=
  V (request N x.1 D x.2.1)

def pulse (V : ℕ → Σ n, Circuit n) (N D : ℕ) (x : Key) :=
  choice V x.2.2.1 x.2.2.2 (request N x.1 D x.2.1)

def paid (V : ℕ → Σ n, Circuit n) (N D : ℕ) (x : Key) :=
  14*((base V N D x).1+1)

def total (V : ℕ → Σ n, Circuit n) (N D : ℕ) (xs : List Key) :=
  (xs.map (fun x => 2*(base V N D x).2.length + paid V N D x)).sum

def Valid (M d : ℕ) (x : Key) : Prop :=
  0 < x.1 ∧ x.1 ≤ M ∧ 0 < x.2.1 ∧ x.2.1 ≤ d

def gates (V : ℕ → Σ n, Circuit n) (N D W r : ℕ) (off : ℕ → ℕ) (x : ℕ → Key) :=
  Sequencer.tape W r off (fun j => pulse V N D (x j))

theorem pulse_length (V : ℕ → Σ n, Circuit n) (N D : ℕ) (x : Key) :
    (pulse V N D x).2.length = 2*(base V N D x).2.length + paid V N D x := by
  unfold pulse choice
  rw [arm_length,facing_length]
  rfl

theorem emits (V : ℕ → Σ n, Circuit n) (N D : ℕ) (x : Key) :
    0 < (pulse V N D x).2.length := by
  rw [pulse_length]
  unfold paid
  omega

variable {r R : ℕ} {off : ℕ → ℕ} {x : ℕ → Key}

def Fits (V : ℕ → Σ n, Circuit n) (N D W r : ℕ) (off : ℕ → ℕ) (x : ℕ → Key) :=
  ∀ j<r, off j + (pulse V N D (x j)).1 ≤ W

theorem length (hf : Fits V N D W r off x) :
    (gates V N D W r off x).length = total V N D ((List.range r).map x) := by
  unfold gates
  rw [Sequencer.tape_length _ _ hf]
  simp only [total,List.map_map,Function.comp_def,pulse_length]

theorem fits_of_valid (h : Switched.{u} V lib N M D G) (hd : d≤D)
    (hx : ∀ j<r, Valid M d (x j))
    (ho : ∀ j<r, off j + (x j).1*(16*G+14) ≤ W) : Fits V N D W r off x := by
  intro j hj
  obtain ⟨hk,hk',hi,hi'⟩ := hx j hj
  have ht := h _ _ _ hk hk' hi hi' hd (x j).2.2.1 (x j).2.2.2
  exact (Nat.add_le_add_left ht.1 _).trans (ho j hj)

theorem printed (hv : Printed V) {f g w k : ℕ → ℕ}
    {a : ℕ → ℕ → ℕ} {y : ℕ → ℕ → Key}
    (hf : Fast f) (hg : Fast g) (hw : Fast w) (hk : Fast k)
    (ha : Fast (atIndex a)) (hy : Fast (atIndex y))
    (h : ∀ q, Fits V (f q) (g q) (w q) (k q) (a q) (y q)) :
    Printed (fun q => ⟨w q,gates V (f q) (g q) (w q) (k q) (a q) (y q)⟩) := by
  have hu := TMPair.unpair.fst
  have ht := Switch.printed hv (hf.comp hu) hy.fst (hg.comp hu)
    hy.snd.fst hy.snd.snd.fst hy.snd.snd.snd
  exact Sequencer.printed (F:=fun q j => pulse V (f q) (g q) (y q j))
    hw hk ha ht h (fun _ _ _ => emits ..)

def pairs (r : ℕ) (x : ℕ → Key) :=
  (List.range r).flatMap (fun j => [(x j).1,(x j).1])

def cost (V : ℕ → Σ n, Circuit n) (N D r : ℕ) (x : ℕ → Key) :=
  ((List.range r).map (fun j => paid V N D (x j))).sum

theorem receipt (h : Installed V lib N M D G R (precisionAt 1 10 N))
    (hd : d≤D) (hx : ∀ j<r, Valid M d (x j))
    (hf : Fits V N D W r off x) :
    ∃ g ≤ cost V N D r x + (pairs r x).sum*G,
    ∃ l : List ℕ, squares l ≤ (pairs r x).sum*G ∧
      InteractionLayerNext.Receipt V lib N M d D (max 1 ((M:ℝ)/D)*G)
        (gates V N D W r off x) (cost V N D r x) g (pairs r x) l := by
  have hi : InteractionLayerNext.Installed V lib N M D G R (precisionAt 1 10 N) := h
  refine Sequencer.receipt hi hd off (fun j => pulse V N D (x j))
    (fun j => paid V N D (x j)) (fun j => [(x j).1,(x j).1]) hf ?_
  intro j hj
  obtain ⟨hk,hk',hi,hi'⟩ := hx j hj
  exact two_slots V N D (x j).2.2.1 (x j).2.2.2 hk hk' hi hi'

end FourierSchur.MainInstall.Batch

end
end

-- Main Swap Power
section

/-! Validate every native dimension against the domain of the swap
hypothesis at the binary cube clock. Bounds do not depend on p−2
being strictly positive. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainSwap.Direct
open Model QueryPhysical
open ExteriorJoin (SwapAction)
open PulseSlot.Visit (parts)
open TransformReduction (Machine)
open RecursionNode (dial digitalTolerance)
variable {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)} {V : Machine}
  {L r t M u j B G d a : ℕ} {C p δ : ℝ}

theorem local_fit (ht : 1+2*t ≤ L) (hm : 0 < M) (he : (M:ℝ) ≤ Real.exp L)
    (hu : u ≤ M) (hB : 1 ≤ B) (hg : G ≤ (L^2)^t)
    (ha : (a:ℝ) ≤ max 1 ((u:ℝ)/B)*G) : (a:ℝ) ≤ Real.exp ((L^3:ℕ):ℝ) := by
  have hr : max 1 ((u:ℝ)/B) ≤ (M:ℝ) := by
    have h : (1:ℝ) ≤ B := by exact_mod_cast hB
    exact max_le (by exact_mod_cast (show 1 ≤ M from hm))
      ((div_le_self (by positivity) h).trans (Nat.cast_le.mpr hu))
  have hp : (G:ℝ) ≤ (Real.exp L)^(2*t) := by
    refine (Nat.cast_le.mpr hg).trans ?_
    rw [Nat.cast_pow,Nat.cast_pow,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (L:ℝ)]) 2) _
  refine ha.trans ((mul_le_mul (hr.trans he) hp (by positivity) (by positivity)).trans ?_)
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,Nat.cast_pow]
  have ht' : (1:ℝ)+2*t ≤ (L:ℝ)^2 := by
    exact_mod_cast ht.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) L)
  calc
    (L:ℝ)+↑(2*t)*L = (1+2*(t:ℝ))*L := by push_cast;ring
    _ ≤ (L:ℝ)^2*L := mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg L)
    _ = _ := (pow_succ (L:ℝ) 2).symm

theorem native_call (hD : Whole p C d D) (ht : 1+2*t ≤ L)
    (hm : 0 < M) (he : (M:ℝ) ≤ Real.exp L) (hu : u ≤ M)
    (hB : 1 ≤ B) (hg : G ≤ (L^2)^t) (h₁ : 1 ≤ a)
    (ha : (a:ℝ) ≤ max 1 ((u:ℝ)/B)*G) (r : ℕ) :
    let F := D (cubeKey L a)
    SwapAction F (32*L^3) (a*a) a (Real.exp (-((L^3:ℕ):ℝ))) ∧
    (F.length:ℝ) ≤ (a:ℝ)^p * (C*(L:ℝ)^(3*d)) ∧
    Billed (library D (L^3) r) F 0 [a] ∧
    Billed (library D (L^3) r) (dagger F) 0 [a] := by
  have hl : 1 ≤ L := by omega
  have h := local_fit ht hm he hu hB hg ha
  obtain ⟨hcost,hact⟩ := cube_action hD hl h₁ h
  exact ⟨hact,hcost,.call ⟨_,le_rfl,Nat.one_le_pow 3 _ hl,h₁,h,0,Nat.zero_le _,
    rfl,.inl .base⟩,.call ⟨_,le_rfl,Nat.one_le_pow 3 _ hl,h₁,h,0,Nat.zero_le _,
    rfl,.inr .base⟩⟩

theorem endpoint_call (hD : Whole 2 C d D) (ht : 1+2*t ≤ L)
    (hm : 0 < M) (he : (M:ℝ) ≤ Real.exp L) (hu : u ≤ M)
    (hB : 1 ≤ B) (hg : G ≤ (L^2)^t) (h₁ : 1 ≤ a)
    (ha : (a:ℝ) ≤ max 1 ((u:ℝ)/B)*G) :
    ((D (cubeKey L a)).length:ℝ) ≤ (a:ℝ)^2 * (C*(L:ℝ)^(3*d)) := by
  simpa only [Real.rpow_two] using (native_call hD ht hm he hu hB hg h₁ ha 0).2.1

theorem alphabet_one (hD : Whole p C d D) (hl : 1 ≤ L) :
    SwapAction (D (cubeKey L 1)) (32*L^3) 1 1 (Real.exp (-((L^3:ℕ):ℝ))) ∧
    ((D (cubeKey L 1)).length:ℝ) ≤ C*(L:ℝ)^(3*d) := by
  have h₁ : ((1:ℕ):ℝ) ≤ Real.exp ((L^3:ℕ):ℝ) := by
    rw [Nat.cast_one]
    linarith [Real.add_one_le_exp ((L^3:ℕ):ℝ),Nat.cast_nonneg (α:=ℝ) (L^3)]
  obtain ⟨hcost,hact⟩ := cube_action hD hl le_rfl h₁
  exact ⟨hact,by simpa only [Nat.cast_one,Real.one_rpow,one_mul] using hcost⟩

end FourierSchur.MainSwap.Direct

end
end

-- Main Physical Installed
section

/-! Instantiate the physical slot, preserving its literal prices and tensor
occurrences when passing from the slot account to the coherent layer. -/
set_option autoImplicit false
set_option maxHeartbeats 252000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.MainPhysical
open Model QueryPhysical
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open InteractionLayerNext (Layer61 Rows52 reqM reqN)
open TransformReduction (Machine)
open EffectiveLibraryBits (Fast)

def bank (V : Machine) (t K : ℕ) (A : ℝ) (s : ℕ) : Prop :=
  ∀ N ≥ K, ∃ G R u : ℕ, G ≤ N^t ∧ R ≤ N^t ∧ Deploy.fractionAt u + 3 ≤ s*N ∧
    ∀ M D : ℕ, 0 < M → 1 ≤ D → (M:ℝ) ≤ Real.exp N → (D:ℝ) ≤ Real.exp N →
      let lib := pool 1 10 growthRate M D N
      InteractionLayerNext.Installed V lib N M D G (ratio M D ^ 3 * R) (precisionAt 1 10 N) ∧
      (∀ n b (F : Circuit n), lib n b F → TensorOccurrence b u F (Real.exp (-A*N)))

theorem physical_bank :
    ∃ (V : Machine) (t K : ℕ) (A : ℝ) (s : ℕ),
      2 ≤ t ∧ 0 < A ∧ InteractionLayerNext.Printed V ∧ bank V t K A s := by
  obtain ⟨V,G,R,A,s,K,t,hv,ha,ht,_,_,hp⟩ := MainLayer.provision.{0}
  refine ⟨V,t,K,A,s,ht,ha,hv,?_⟩
  intro N hN
  obtain ⟨hg,hr,u,l,hu,_,_,hw⟩ := hp N hN
  refine ⟨G.eval N,R.eval N,u,hg,hr,hu,?_⟩
  intro M D hM hD hm hd
  obtain ⟨hi,_,hc,_⟩ := hw M D hM hD hm hd
  exact ⟨hi,hc⟩

theorem bank.hardware {V : Machine} {t K s : ℕ} {A : ℝ} (h : bank V t K A s) :
    hardware V t K := by
  intro N hN M D hM hD hm hd
  obtain ⟨G,R,u,hg,hr,_,hp⟩ := h N hN
  exact ⟨_,G,R,_,hg,hr,(hp M D hM hD hm hd).1⟩

theorem actual_device :
    ∃ (V T : Machine) (t K e : ℕ) (A : ℝ) (s : ℕ),
      2 ≤ t ∧ 0 < A ∧ InteractionLayerNext.Printed V ∧ bank V t K A s ∧
      Fast (fun q => (T q).1) ∧ (∀ q, (T q).1 = reqM q * reqN q ^ e) ∧
      Layer61 V T t K e ∧ Rows52 V T t K e ∧ execution V T K e := by
  obtain ⟨V,t,K₀,A,s,ht,ha,hv,hb⟩ := physical_bank
  obtain ⟨K,e,T,hk,hf,hw,hl,hr,hx⟩ := assemble ht hb.hardware
  exact ⟨V,T,t,K,e,A,s,ht,ha,hv,fun n hn => hb n (hk.trans hn),hf,hw,hl,hr,hx⟩

theorem direct_families : GateBounds.GateTheorem Main.data 5 := by
  obtain ⟨V,t,K,A,s,ht,_,_,hb⟩ := physical_bank
  exact direct_bounds ht hb.hardware

end FourierSchur.MainPhysical

end
end

-- Main Space Print Issued
section

/-! # Binary requests to the same engine as the installed layer -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.MainInstall.Binary
open Model QueryPhysical OriginalAlphabet LayerEquipment
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
open PulseSlot.Variable.Physical.Digit.Unified.Switch
open MainLayer PhaseLogCalls QueryPulseThreshold QueryPulse
open EffectiveLibraryBits DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open scoped Real
universe u
variable {V : ℕ → Σ n, Circuit n} {G R : Polynomial ℕ} {s : Source}
variable {fee : ℕ → ℕ → ℕ → ℕ}

def library (s : Source) (M D L : ℕ) :=
  poolWith (engine:=s) 1 10 growthRate M D L

def Bank (s : Source) (V : ℕ → Σ n, Circuit n) (G : Polynomial ℕ)
    (fee : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ L₀ : ℕ, ∀ N ≥ L₀, ∀ M D : ℕ, 0<M → 1≤D →
    (M:ℝ) ≤ Real.exp N → (D:ℝ) ≤ Real.exp N →
    Installed V (library s M D N) N M D (G.eval N) (fee M D N) (precisionAt 1 10 N) ∧
    ∀ K j, 0<K → K≤M → j≤D →
      Receipt (library s M D N) (V (request N K D j)) 1 10 growthRate N K j D G

structure Ready (s : Source) (V : ℕ → Σ n, Circuit n) (G : Polynomial ℕ)
    (fee : ℕ → ℕ → ℕ → ℕ) : Prop where
  plain : Printed V
  slot : ∀ {H X Y J : ℕ → ℕ}, Fast H → Fast X → Fast Y → Fast J →
    Printed (fun i => V (request (H i) (X i) (Y i) (J i)))
  controlled : ∀ {H X Y J : ℕ → ℕ} {c i : ℕ → Bool}, Fast H → Fast X →
    Fast Y → Fast J → Fast c → Fast i →
    Printed (fun z => choice V (c z) (i z) (request (H z) (X z) (Y z) (J z)))
  bank : Bank s V G fee
  layer : ∃ (A : ℝ) (b N₀ t : ℕ), 0 < A ∧ 2 ≤ t ∧
    ∀ N ≥ N₀, G.eval N ≤ N^t ∧
    ∃ (d : ℕ) (l : List Query), Deploy.fractionAt d + 3 ≤ b*N ∧
      l.length ≤ N^3 ∧ Inside (-1) l ∧
      ∀ M D : ℕ, 0 < M → 1 ≤ D → (M:ℝ) ≤ Real.exp N → (D:ℝ) ≤ Real.exp N →
        let lib := library s M D N
        Installed V lib N M D (G.eval N) (fee M D N) (precisionAt 1 10 N) ∧
        Switched.{u} V lib N M D (G.eval N) ∧
        (∀ n k (F : Circuit n), lib n k F → TensorOccurrence k d F (Real.exp (-A*N))) ∧
        Program l lib d N M D (G.eval N) (fee M D N) t (Real.exp (-A*N))

theorem issue (hv : Generated V) (hp : Bank s V G fee) : Ready.{u} s V G fee := by
  refine ⟨hv,fun {_ _ _ _} h₁ h₂ h₃ h₄ => pull hv h₁ h₂ h₃ h₄,
    fun {_ _ _ _ _ _} h₁ h₂ h₃ h₄ h₅ h₆ => Switch.printed hv h₁ h₂ h₃ h₄ h₅ h₆,hp,?_⟩
  obtain ⟨N₁,hN₁⟩ := hp
  obtain ⟨A,b,hA,hs⟩ := tensor_callsWith (engine:=s) (A:=1) (a:=growthRate)
    zero_le_one le_rfl 10
  obtain ⟨N₂,t,ht,hr⟩ := polynomial_rates G G
  obtain ⟨B,_,hb⟩ := script (A:=1) zero_le_one 10
  let L := threshold ((1:ℝ)+4+6) 1 10
  refine ⟨A,b,max (max N₁ N₂) (max L ⌈B⌉₊),t,hA,ht,?_⟩
  intro N hN
  obtain ⟨h',h''⟩ := max_le_iff.mp hN
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h'
  obtain ⟨hL,hB⟩ := max_le_iff.mp h''
  obtain ⟨hN',hg,_⟩ := hr N h₂
  obtain ⟨d,hd,hc⟩ := hs N hN'
  obtain ⟨l,hl,hI,hf⟩ := hb N hL ((Nat.le_ceil _).trans (Nat.cast_le.mpr hB))
  refine ⟨hg,d,l,hd,hl,hI,?_⟩
  intro M D hM hD hm he lib
  have hi := (hN₁ N h₁ M D hM hD hm he).1
  exact ⟨hi,installed_switch hi hD hm he,hc M D,apply_script hf hm he hi hg (hc M D)⟩

def externalFee (R : Polynomial ℕ) (M D L : ℕ) := ratio M D ^ 3 * R.eval L

theorem priced (hp : Published 1 10 growthRate V G R (library s)) :
    Ready.{u} s V G (externalFee R) := by
  apply issue hp.generated
  obtain ⟨l,t,hw⟩ := hp.wide growth_one
  refine ⟨l,?_⟩
  intro N hN M D hM hD hm hd
  obtain ⟨hT,_,_,_,hc⟩ := hw N hN
  have cert := hc M D hD hd hm
  refine ⟨⟨hT,PulseSlot.Variable.Physical.Digit.charge 1 10 N,
    fun _ hb hb' => cert.bank hM (ratio_pos M D) (ratio_room M hD) hb hb',?_⟩,cert.records⟩
  intro K j hk hk' _ hj
  exact slot_of_record (cert.records K j hk hk' hj)

open MainTensor (Shears)
open SmallUniform (pvParameter pvOpen)
open FourierSchur.Uniform (params)
open SchurSlice (W)
open OriginalAlphabet.ClockLift.Request (capacity)
variable {τ : ℝ} {B : pvParameter → ℕ} {S : ℕ → ℕ}

theorem recursive (F : Shears τ) (D : MainCount.Driver)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (hs : Fast S)
    (hb : Fast (fun y => B (pvOpen y))) (hu : Model.Generation.Uniform params (fun x => W x.1+B x) U)
    (h : Recursive.Requests U S) (hτ : Rank.omega < τ) (ht : τ≤3) (hF : F.Compact D)
    {X Q : Polynomial ℕ}
    (hw : ∀ z d i, Recursive.Called S z i → B (Recursive.slot S z d i) ≤
      (capacity z)^2*X.eval (Tensor.radius z d))
    (hg : ∀ z d, capacity z ≤ 2^d → ∀ i, Recursive.Called S z i →
      B (Recursive.slot S z d i)+(U (Recursive.slot S z d i)).length ≤
        (capacity z)^3*Q.eval d) :
    ∃ P V G R,
      let E := Recursive.installed F D U hs hb hu h P
      Published 1 10 growthRate V G R (library E) ∧ Ready.{u} E V G (externalFee R) := by
  obtain ⟨P,V,G,R,hp⟩ := Recursive.supply F D U hs hb hu h hτ ht hF hw hg
    (A:=1) (a:=growthRate) zero_le_one 10 le_rfl
  exact ⟨P,V,G,R,hp,priced (s:=Recursive.installed F D U hs hb hu h P) hp⟩

end FourierSchur.MainInstall.Binary

end
end
