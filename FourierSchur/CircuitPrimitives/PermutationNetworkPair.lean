import FourierSchur.Interactions.WindowMarks
import FourierSchur.Recursion.RecursionNodeGlobalCircuit
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.Interactions.NextTracePlan
import FourierSchur.CircuitPrimitives.SmallUniformPathUpdate
import FourierSchur.Uniformity.Program

-- Permutation Network Pair
section

/-! Random access to a complete halving round. The high T, packed-word
converter and inverse low T all act at the same deformation parameter.
The bridge action is stated in packed coordinates; the charged conversions
to and from BitCircuit.loc are accounted for by PermutationNetwork.packed. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.PermutationNetwork
open Model InteractionLayerNext EffectiveLibraryBits
open SmallUniform (nplus nprod)
open RowHalvingPrint (bridge bridgeRoom bridgeKey explicitJ initialWidth level)
open RowHalvingScale (Call Input calls high low base)
open RowHalving (state_one state_columns state_norm amplitude liftLabel)
open InitLaunch (Domain)
open InitDecay (parameter)
open HalfPhysical (state)
variable {V T : Driver} {lib : QueryPhysical.Library} {t e L M r v A d j i : ℕ}
  {u : Device} {θ ε : ℝ} {bills : Call → List ℕ}

def jump (q : ℕ) : Device := ⟨_,bridge q⟩

theorem jump_printed : Printed jump := by
  have hm := nplus TMPair.unpair.fst (fast_const 1)
  have hd := nprod (fast_const 2) TMPair.unpair.snd
  have h₁ := RowHalvingPrint.pairBits_fast hm hd
  have h₂ := RowHalvingPrint.pairBits_fast hm TMPair.unpair.snd
  exact ⟨nplus (nplus h₁ h₂) (fast_const 3),
    RowHalvingPrint.print_forward,RowHalvingPrint.print_reverse⟩

def Runs {X : Type} {n m : ℕ} (u : Device) (x : X → Space n) (y : X → Space m) (ε : ℝ) :
    Prop :=
  ∃ hx : n ≤ u.1, ∃ hy : m ≤ u.1,
    ∀ z, ‖run u.2 (ReachPad hx (x z)) - ReachPad hy (y z)‖ ≤ ε ∧
      ‖run (dagger u.2) (ReachPad hy (y z)) - ReachPad hx (x z)‖ ≤ ε

theorem Runs.reverse {X : Type} {n m : ℕ} {x : X → Space n} {y : X → Space m}
    (h : Runs u x y ε) : Runs (Rows.directed u true) y x ε := by
  obtain ⟨hx,hy,he⟩ := h
  refine ⟨hy,hx,fun z => ⟨(he z).2,?_⟩⟩
  change ‖run (dagger (dagger u.2)) (ReachPad hx (x z)) - ReachPad hy (y z)‖ ≤ ε
  rw [run_dagger,run_dagger]
  exact (he z).1

theorem acts_on_words (hd : 2 ≤ d) (hr : r ≤ d)
    (act : Acts u M d v (by omega) θ ε) :
    Runs u (fun x : Domain M r v => state hd hr 1 x) (state hd hr θ) ε := by
  obtain ⟨hw,he⟩ := act
  refine ⟨hw,hw,?_⟩
  intro x
  have h := he _ (liftLabel (M:=M) (v:=v) hr) (amplitude x)
  dsimp only at h
  rw [← state_one hd hr x,← state_columns hd hr θ x] at h
  have hnorm := h.1.symm.trans (state_norm hd hr zero_lt_one x)
  rw [hnorm,state_norm hd hr zero_lt_one,mul_one] at h
  exact h.2

theorem paired_actions (h : Input L M r v) (hl : 4 ≤ L)
    (hi : i < explicitJ L M r A)
    (hp : ∀ a ∈ calls L M r v (explicitJ L M r A),
      Paid V T lib t (L^2) L M r v e a (bills a)) :
    let j := level L r (explicitJ L M r A) i
    let θ := parameter (L^5) j L
    let ε := Real.exp (-((L^2:ℕ):ℝ))
    ∃ hj : 2 ≤ j, ∃ hr : r ≤ j,
      Runs (runAt T (job L M r v A (2*i)))
        (fun x : Domain M r v => state (by omega : 2 ≤ 2*j) (by omega) 1 x)
        (state (by omega : 2 ≤ 2*j) (by omega) θ) ε ∧
      Runs (runAt T (job L M r v A (2*i+1)))
        (fun x : Domain M r v => state hj hr θ x) (state hj hr 1) ε := by
  intro j θ ε
  obtain ⟨hj,hr,_⟩ := RowHalvingPrint.level_bounds h hi
  obtain ⟨_,hu,hd,_⟩ := RowHalvingPrint.paired L M r v hi
  obtain ⟨h₁,h₂⟩ := RowHalvingPrint.level_parameter h hl hi
  have top := (hp _ (List.mem_of_getElem? hu)).2.1
  have bot := (hp _ (List.mem_of_getElem? hd)).2.1
  have hr' : r ≤ j := (Nat.le_add_right ..).trans hr
  refine ⟨hj,hr',?_⟩
  rw [runAt_eq T h hu,runAt_eq T h hd]
  have a := acts_on_words (by omega : 2 ≤ 2*j) (by omega : r ≤ 2*j)
    (top (by change 1 ≤ 2*j; omega))
  have b := acts_on_words hj hr' (bot (by change 1 ≤ j; omega))
  unfold RowHalvingPaid.time at a b
  rw [h₁] at a
  rw [h₂] at b
  exact ⟨a,b.reverse⟩

open RowHalvingPrint (pairBits room shrink shrink_cost shrink_error)

theorem jump_action {B : ℝ} (h : Input L M r v)
    (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hl : (A:ℝ)+1+B+2 ≤ L) (hi : i < explicitJ L M r A) :
    let j := level L r (explicitJ L M r A) i
    let θ := parameter (L^5) j L
    let b := initialWidth L M r A
    let u := jump (bridgeKey M j)
    ∃ hj : 2 ≤ j, ∃ hr : r ≤ j, u.1 ≤ 12*M*(b+1) ∧ u.2.length ≤ 48*M*(b+1) ∧
    Runs u
      (fun x : Domain M r v => RowHalvingPrint.state (by omega : 2 ≤ 2*j) (by omega) θ x)
      (RowHalvingPrint.state hj hr θ) (Real.exp (-((A:ℝ)+1)*L)) := by
  intro j θ b u
  have hm : 1 ≤ M := le_trans (by decide) (RowHalvingScale.data h).2.2.2.1
  have hb : 1 ≤ L^5 := le_trans (by decide) (RowHalvingScale.data h).1
  obtain ⟨hj,hr,hw⟩ := RowHalvingPrint.level_bounds h hi
  refine ⟨hj,(Nat.le_add_right ..).trans hr,?_⟩
  have he : u = ⟨_,shrink hm (2*j) j⟩ := RowHalvingPrint.bridge_eq hm j
  rw [he]
  obtain ⟨h₁,h₂⟩ := shrink_cost hm hj hw
  have h₃ : pairBits M (2*j) ≤ room M (2*j) j := by unfold room; omega
  have h₄ : pairBits M j ≤ room M (2*j) j := by unfold room; omega
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  intro x
  have hh := shrink_error hm hj hb hr (by positivity : 0 ≤ (A:ℝ)+1) hB hl
    (RowHalvingScale.terminal_scale h ha).1 x h₃ h₄
  refine ⟨hh,?_⟩
  rw [run_dagger,← (run (shrink hm (2*j) j)).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact hh

end FourierSchur.PermutationNetwork

end
end

-- Transform Reduction Local Resource
section

/-! The physical transcript at each site, read either forwards or
backwards, with explicit common powers of the logarithmic parameter.
The width one and capacity one cases use the same estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.TransformReduction.Local
open Model RecursionNode Recursion
open QueryPhysical (Library Extended Billed squares)
open RowHalvingPrint (Token decode)
open RecursionNodePrint (tickets)
open RowHalvingScale (Bounded)
open PermutationNetwork (key)

variable {L m W e A : ℕ} {J b : Site → ℕ}
  {V T : ℕ → Σ n, Circuit n} {lib : Library} {ts : Token → List ℕ}

theorem budget_le (hL : 1000 ≤ L) (e : ℕ) :
    22*multiplier L (rate L e) ≤ (L:ℝ)^(8+2*e) := by
  have hh : rate L e ≤ L^(2+2*e) := by rw [rate,pow_add,pow_mul]
  have hl : 22 ≤ (L:ℝ) := by exact_mod_cast (show 22 ≤ L by omega)
  rw [show 8+2*e = (5+(2+2*e))+1 by omega,pow_succ,mul_comm 22]
  exact mul_le_mul (multiplier_le (by omega : 100 ≤ L) hh) hl (by norm_num) (by positivity)

theorem copies_reverse {α : Type} (n : ℕ) (l : List α) :
    (copies n l).reverse = copies n l.reverse := by
  have hs (k : ℕ) (z : List α) : copies (k+1) z = z ++ copies k z := by
    simp [copies,List.replicate_succ]
  have he (k : ℕ) (z : List α) : z ++ copies k z = copies k z ++ z := by
    induction k with
    | zero => simp [copies]
    | succ k ih => rw [hs,List.append_assoc,ih]
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [hs,hs,List.reverse_append,ih,he n l.reverse]

theorem ticket_order (L m W A : ℕ) (ts : Token → List ℕ) :
    let z := copies 22 (tokens L m W A)
    let a := copies 22 ((tokens L m W A).flatMap (ledger ts))
    z.flatMap (ledger ts) = a ∧
      z.reverse.flatMap (fun x => (ledger ts x).reverse) = a.reverse := by
  intro z a
  have h : z.flatMap (ledger ts) = a := copies_flat _ _ _
  exact ⟨h,by rw [← reverse_ledger,h]⟩

theorem occurrence {z : List Token}
    (hr : ∀ x ∈ z, Recorded V T lib L e ts x) :
    let f := copies 22 z
    let g := count lib T L ts
    let t := ledger ts
    (∀ x ∈ f, (T (key (L^2) x)).1 ≤ (decode x).change.cap*(L^2)^e ∧
      g x ≤ (decode x).change.cap*(L^2)^e ∧
      Billed (Extended lib) (box T L x) (g x) (t x)) ∧
    (∀ x ∈ f.reverse,
      Billed (Extended lib) (dagger (box T L x)) (g x) (t x).reverse) ∧
    (f.reverse.map g).sum = (f.map g).sum := by
  intro f g t
  refine ⟨?_,?_,by rw [List.map_reverse,List.sum_reverse]⟩
  · intro x hx
    have h := hr x (copies_mem hx)
    exact ⟨h.1,(forward h).1,(bill h).1⟩
  · intro x hx
    exact (bill (hr x (copies_mem (List.mem_reverse.mp hx)))).2

theorem by_dimension {a : List ℕ} {E : ℕ} (D : Node m W ((L:ℝ)^E))
    (ha : List.ofFn D.a = a) :
    Bounded (m*L^E) (radius m W * (L:ℝ)^E) a := by
  constructor
  · have ht : (a.map (·^2)).sum = ∑ i, D.a i ^ 2 := by
      simp only [← ha,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
    rw [squares,ht]
    exact_mod_cast D.mass
  · intro u hu
    rw [← ha] at hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    exact D.bound i

theorem driven (hL : 1000 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ))
    (ht : ∀ q ∈ program L m W, timed L m ((A:ℝ)+4) (J q) (b q) q)
    (hr : ∀ q ∈ program L m W, ∀ x ∈ tickets L m (A+4) q, Recorded V T lib L e ts x) :
    let t := copies 22 (tokens L m W A)
    let a := t.flatMap (ledger ts)
    let c := copies 22 (fourierChildren L m W)
    let E := 8+2*e
    let H := radius m W * (L:ℝ)^E
    2*(c.map Prod.fst).sum ≤ m ∧
    (∀ j ∈ c, 2 ≤ j.1 ∧ j.1 < m ∧ 1 ≤ j.2 ∧ j.2 = min W j.1) ∧
    (t.map (count lib T L ts)).sum ≤ m*L^E ∧
    Bounded (m*L^E) H a ∧ Bounded (m*L^E) H
      (t.reverse.flatMap (fun x => (ledger ts x).reverse)) := by
  intro t a c E H
  have hB := budget_le hL e
  have hh := receipts (by omega : 100 ≤ L) hw hw' hm he hb ht hr
  obtain ⟨D,_,ha,hg⟩ := node hL hw hw' hm hh hB
  obtain ⟨h₁,h₂⟩ := accounts lib T L m A ts (program L m W)
  rw [h₁] at hg
  rw [h₂] at ha
  have hdim : Bounded (m*L^E) H a := by
    unfold a t
    rw [copies_flat]
    exact by_dimension D ha
  refine ⟨?_,?_,?_,hdim,by rw [← reverse_ledger]; exact hdim.flip⟩
  · unfold c
    rw [copies_map,copies_sum,smul_eq_mul,← mul_assoc]
    exact controlled_mass hL hw hw' hm
  · intro j hj
    exact (valid_children (by omega : 100 ≤ L) hw hw' hm).2.1 j (copies_mem hj)
  · unfold t tokens
    rw [copies_map,copies_sum,smul_eq_mul]
    have hp := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg m)
    have hl := mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 22)
    rw [← mul_assoc,mul_comm (m:ℝ) 22,mul_assoc] at hp
    exact_mod_cast hl.trans hp

end FourierSchur.TransformReduction.Local
end

end

-- Transform Reduction Local Tape
section

/-! At a common machine width the real directed tickets use a single
choice of padded gate lists. A different surrounding gate list may follow
each occurrence. This allows the interior of an extension to be billed
without moving its child to the end of the program. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.TransformReduction.Local
open Model RecursionNode
open QueryPhysical (Library Extended Billed)
open RowHalvingPrint (Token decode)
open RecursionNodePrint (tickets tickets_eq)
open PermutationNetwork (key)

variable {N L m W e A : ℕ} {J b : Site → ℕ}
  {V T : ℕ → Σ n, Circuit n} {lib : Library} {ts : Token → List ℕ}
  {z : List Token} {p : Token → Circuit N} {k : Token → ℕ}

def weave (p : Token → Circuit N) (u : List (Token × Circuit N)) : Circuit N :=
  u.flatMap fun r => p r.1 ++ r.2

def span (u : List (Token × Circuit N)) := (u.map fun r => r.2.length).sum

theorem weave_bill (u : List (Token × Circuit N))
    (h : ∀ x ∈ u.map Prod.fst, Billed (Extended lib) (p x) (k x) (ledger ts x)) :
    Billed (Extended lib) (weave p u) (span u + ((u.map Prod.fst).map k).sum)
      ((u.map Prod.fst).flatMap (ledger ts)) := by
  induction u with
  | nil => exact .gates []
  | cons r u ih =>
    rw [List.map_cons] at h
    have hh := h r.1 List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem r.1 hx))
    have h₁ := (hh.seq (.gates r.2)).seq ht
    rw [List.append_nil] at h₁
    have he : span (r::u) = r.2.length + span u := by simp [span]
    rw [he,List.map_cons,List.map_cons,List.sum_cons,List.flatMap_cons]
    rw [show r.2.length+span u + (k r.1+((u.map Prod.fst).map k).sum) =
        k r.1+r.2.length+(span u+((u.map Prod.fst).map k).sum) by omega]
    exact h₁

theorem weave_length (p : Token → Circuit N) (u : List (Token × Circuit N)) :
    (weave p u).length = span u + ((u.map Prod.fst).map fun x => (p x).length).sum := by
  induction u with
  | nil => rfl
  | cons r u ih =>
    have he : span (r::u) = r.2.length + span u := by simp [span]
    rw [he,List.map_cons,List.map_cons,List.sum_cons,
      show weave p (r::u) = (p r.1 ++ r.2) ++ weave p u from rfl,
      List.length_append,List.length_append,ih]
    omega

theorem selected (hr : ∀ x ∈ z, Recorded V T lib L e ts x)
    (hs : ∀ x ∈ z, (T (key (L^2) x)).1 ≤ N) :
    ∃ p : Token → Circuit N,
      (∀ x ∈ z, ∃ h : (T (key (L^2) x)).1 ≤ N, (p x).length = (box T L x).length ∧
        ∀ v, run (p x) (ReachPad h v) = ReachPad h (run (box T L x) v) ∧
          run (dagger (p x)) (ReachPad h v) = ReachPad h (run (dagger (box T L x)) v)) ∧
      ∀ u : List (Token × Circuit N), u.map Prod.fst = z →
        let g := span u + (z.map (count lib T L ts)).sum
        (weave p u).length = span u + (z.map (fun x => (box T L x).length)).sum ∧
        Billed (Extended lib) (weave p u) g (z.flatMap (ledger ts)) ∧
        Billed (Extended lib) (dagger (weave p u)) g
          (z.reverse.flatMap (fun x => (ledger ts x).reverse)) := by
  have hu (x : Token) (hx : x ∈ z) := (bill (hr x hx)).1.pad (hs x hx)
  choose! p hp using hu
  refine ⟨p,?_,?_⟩
  · intro x hx
    obtain ⟨hl,_,he⟩ := hp x hx
    refine ⟨hs x hx,hl,fun v => ⟨he v,?_⟩⟩
    rw [run_dagger,run_dagger]
    apply (run (p x)).injective
    rw [LinearIsometryEquiv.apply_symm_apply,he,LinearIsometryEquiv.apply_symm_apply]
  intro u ht g
  subst z
  have h := weave_bill (p:=p) (ts:=ts) (lib:=lib) (k:=count lib T L ts) u
    (fun x hx => (hp x hx).2.1)
  refine ⟨?_,h,by rw [← reverse_ledger]; exact h.dagger⟩
  rw [weave_length]
  exact congrArg (fun y : List ℕ => span u + y.sum)
    (List.map_congr_left (fun x hx => (hp x hx).1))

theorem workspace (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (ht : ∀ q ∈ program L m W, timed L m ((A:ℝ)+4) (J q) (b q) q)
    (hr : ∀ q ∈ program L m W, ∀ x ∈ tickets L m (A+4) q, Recorded V T lib L e ts x) :
    ∀ x ∈ tokens L m W A, (T (key (L^2) x)).1 ≤ m*(L^2)^e := by
  intro x hx
  obtain ⟨q,hq,hx⟩ := List.mem_flatMap.mp hx
  have hv := (schedule (by omega : 4 ≤ L) hw hw' hm).1 q hq
  have hy : decode x ∈ batch L m (J q) q := by
    rw [← tickets_eq (A:=A+4) (b:=b q) hv (by simpa using ht q hq)]
    exact List.mem_map_of_mem hx
  have hs := (batch_valid hL hw hw' hm he hq (ht q hq) _ hy).1
  exact (hr q hq x hx).1.trans (Nat.mul_le_mul_right _ (hs.le.trans (geometry q hv).2.1))

end FourierSchur.TransformReduction.Local
end

end

-- Small Uniform Chronology Frame Fixed
section

/-! # A uniform fixed-degree Fourier call in Appendix J's native packet encoding -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallQFT (accuracy)
open SmallConvert (conversion scaled K_pos)

theorem fourierViaPad {a : ℕ} (U : Circuit (W n+a))
    (h : ∀ x : Perm n → ℂ, ‖Krovi.source x‖ = 1 →
      ‖run U (ReachPad (Nat.le_add_right _ a) (Krovi.source x)) -
       ReachPad (Nat.le_add_right _ a) (Krovi.target x)‖ ≤ δ) :
    Krovi.Fourier n a U δ := by
  intro x hx
  rw [← ReachPad_add]
  exact h x hx

def asPacket {a w : ℕ} (h : w = W n + a) (U : Circuit w) : Circuit (W n + a) := h ▸ U

theorem fourierViaFrame {a w : ℕ} (e : w = W n + a) (h₀ : W n ≤ w)
    (U : Circuit w) (hn : 2≤n)
    (h : ∀ x : Perm n → ℂ, ‖run U (ReachPad h₀ (inSum le_rfl x)) -
      ReachPad h₀ (outSum le_rfl x)‖ ≤ δ * ‖coef x‖) :
    Krovi.Fourier n a (asPacket e U) δ := by
  subst w
  apply fourierViaPad (n:=n) (a:=a) U
  intro x hx
  have hc := h x
  rw [inSum_full,outSum_full,SmallConvert.size (by omega),hx,mul_one] at hc
  exact hc

def fullPacket (hn : 2≤n) (q : ℕ) :=
  asPacket (n:=n) (a:=frameExtra n q) (w:=frameWidth n q) rfl (packetQFT hn le_rfl q)

theorem packetQFT_full (hn : 2≤n) (hq : degree q=n)
    (ha : SmallQFT.Action n (work q) (generatedQFT q) δ) :
    Krovi.Fourier n (frameExtra n q) (fullPacket hn q) δ :=
  fourierViaFrame (n:=n) (a:=frameExtra n q) (w:=frameWidth n q) rfl (roomInput n q)
    (packetQFT hn le_rfl q) hn (packetQFT_run hn le_rfl hq ha)

def fixedPacket (q : ℕ) := packetQFT (degree_ge q) le_rfl q
theorem fixedPacket_print :
    Uniform parameters (fun q => frameWidth (degree q) q) fixedPacket :=
  packetQFT_print degree_fast degree_fast fast_id degree_ge (fun _ => le_rfl)
theorem fixedPacket_identify (hn : 2≤n) (hq : degree q=n) :
    HEq (fixedPacket q) (packetQFT hn le_rfl q) := by
  subst n
  rfl

theorem fixedPacket_dyadic (hn : 2≤n) (D : ℕ) :
    let i := request n D
    HEq (fixedPacket i) (packetQFT hn le_rfl i) ∧
    Krovi.Fourier n (frameExtra n i) (fullPacket hn i) (((2:ℝ)^D)⁻¹) ∧
    (packetQFT hn le_rfl i).length ≤ (generatedQFT i).length+(n+2)*rowCost n :=
  ⟨fixedPacket_identify hn (decode hn D).1,
    packetQFT_full hn (decode hn D).1 (generatedQFT_dyadic hn D).2.2,
    packetQFT_fee hn le_rfl (decode hn D).1⟩

theorem packetEstimate {A ε : ℝ} {s : ℕ} (ha : 0<A)
    (hn : 2≤n) (he : 0<ε) (hu : ε ≤ 1/10)
    (hc : ((generatedQFT q).length:ℝ) ≤ A*(n:ℝ)^2*Real.sqrt n*Real.log (n/(ε/6))^s)
    (hq : degree q=n) :
    ((packetQFT hn le_rfl q).length:ℝ) ≤
      (A*2^s+SmallConvert.K)*(n:ℝ)^2*Real.sqrt n*Real.log (n/ε)^(s+3) := by
  have hr : (1:ℝ) ≤ Real.sqrt n :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have hl := (Krovi.logarithm hn he hu).1
  have hp := pow_le_pow_right₀ hl (Nat.le_add_left 3 s)
  have ht := scaled s hn he hu
  have hd := Nat.cast_le (α:=ℝ) |>.mpr (packetQFT_fee hn le_rfl hq)
  rw [Nat.cast_add] at hd
  refine hd.trans ((add_le_add hc (conversion hn he hu)).trans ?_)
  have hb := K_pos
  calc
    _ ≤ A*(n:ℝ)^2*Real.sqrt n * (2^s*Real.log (n/ε)^(s+3)) +
        SmallConvert.K*(n:ℝ)^2*Real.sqrt n * Real.log (n/ε)^(s+3) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left ht (by positivity)
      · exact mul_le_mul (le_mul_of_one_le_right (by positivity) hr) hp
          (pow_nonneg (by linarith) _) (by positivity)
    _ = _ := by ring

theorem fixedPacket_uniform :
    Fast (fun q => frameWidth (degree q) q) ∧
    Uniform parameters (fun q => frameWidth (degree q) q) fixedPacket ∧
    Uniform parameters (fun q => frameWidth (degree q) q) (fun q => dagger (fixedPacket q)) ∧
    ∃ C : ℝ, 0<C ∧ ∃ s : ℕ, ∀ (n : ℕ) (ε : ℝ) (hn : 2≤n), 0<ε → ε≤1/10 →
      let i := request n (SmallQFT.accuracy (ε/6))
      HEq (fixedPacket i) (packetQFT hn le_rfl i) ∧
      Krovi.Fourier n (frameExtra n i) (fullPacket hn i) (ε/6) ∧
      ((packetQFT hn le_rfl i).length:ℝ) ≤ C*(n:ℝ)^2*Real.sqrt n*Real.log (n/ε)^s := by
  obtain ⟨A,ha,s,H⟩ := lemma_A_7.2.2.2.2
  have hb := K_pos
  refine ⟨frameWidth_fast degree_fast fast_id,fixedPacket_print,
    TMAdjoint.uniform_dagger fixedPacket_print,A*2^s+SmallConvert.K,by positivity,s+3,?_⟩
  intro n ε hn he hu
  obtain ⟨_,hc,_,ha'⟩ := H n (ε/6) hn (by positivity) (by linarith)
  have hd := (decode hn (SmallQFT.accuracy (ε/6))).1
  exact ⟨fixedPacket_identify hn hd,packetQFT_full hn hd ha',packetEstimate ha hn he hu hc hd⟩

end FourierSchur.SmallUniform

end
end

-- Transform Reduction Node
section

/-! One occurrence of Algorithm 5.1 charged against the literal
sequence of T keys. The supplied Fourier accuracies may be different
at each position. No assumed bound on the layer's physical rate. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.TransformReduction
open RecursionNode
open RecursionNodePrint (tickets tickets_eq)
open RowHalvingPrint (Token decode)
open RowHalvingScale (tolerance)
open InteractionLayerNext (Layer61)
open QueryPhysical (Library)
open GateBounds (narrow)
open Local (tokens box ledger rate)
open Recursion (Node radius segmentSize)

variable {V T : Machine} {L m W A e t N₀ : ℕ} {J b : Site → ℕ} {lib : Library}

theorem invoice_eq (T : Machine) (hl : 100 ≤ L)
    (qs : List Site) (hv : ∀ q ∈ qs, Site.Valid L m W q)
    (ht : ∀ q ∈ qs, timed L m ((A:ℝ)+4) (J q) (b q) q) :
    basisInvoice L m J (fun _ => fee T L) qs =
      ((qs.flatMap (tickets L m (A+4))).map (fun x => ((box T L x).length:ℝ))).sum := by
  induction qs with
  | nil => simp [basisInvoice]
  | cons q qs ih =>
    have hq := hv q List.mem_cons_self
    have hi := ih (fun z h => hv z (List.mem_cons_of_mem _ h))
      (fun z h => ht z (List.mem_cons_of_mem _ h))
    have ht' : timed L m ((A+4:ℕ):ℝ) (J q) (b q) q := by
      simpa using ht q List.mem_cons_self
    simp only [basisInvoice,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.map_append,List.sum_append] at hi ⊢
    rw [hi,← tickets_eq hq ht',List.map_map]
    refine congrArg (· + _) (congrArg List.sum (List.map_congr_left ?_))
    intro x hx
    dsimp only [Function.comp_apply]
    have h2 : 2 ≤ L := by omega
    rw [fee,token_decode h2 (ticket_form h2 hq hx)
      (RowCircuitGenerator.fraction h2 hq hx).1,abs_of_nonneg (Nat.cast_nonneg _)]
    exact congrArg (fun y : ℕ => (y:ℝ)) (directed_cost (unit T L x) x.1.2.2.2).symm

def LocalFiles (V T : Machine) (lib : Library) (L m W A e : ℕ) (ts : Token → List ℕ) :=
  ∀ q ∈ program L m W, ∀ x ∈ tickets L m (A+4) q,
    actual V T lib L e (x,A+4) (ts x)

theorem collect_node (hl : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (he : (m:ℝ) ≤ Real.exp L)
    (hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ))
    (ht : ∀ q ∈ program L m W, timed L m ((A:ℝ)+4) (J q) (b q) q)
    (layer : Layer61 V T t N₀ e) (hN : N₀ ≤ L^2)
    (hs : ∀ x ∈ tokens L m W A, ready V lib t (L^2) (decode x)) :
    ∃ ts : Token → List ℕ, LocalFiles V T lib L m W A e ts ∧
      ∀ q ∈ program L m W,
      feed L m (J q) q (fee T L) (tolerance ((A:ℝ)+4) L) := by
  have hc (q : Site) (hq : q ∈ program L m W) (x : Token)
      (hx : x ∈ tickets L m (A+4) q) :=
    ticket_clock hl hw hw' hm he hb hq (ht q hq) hx
  have htape (x : Token) (hx : x ∈ tokens L m W A) :
      ∃ l, actual V T lib L e (x,A+4) l := by
    obtain ⟨q,hq,hx'⟩ := List.mem_flatMap.mp hx
    exact serve layer hN (hc q hq x hx') (hs x hx)
  choose! ts ht' using htape
  have hf : LocalFiles V T lib L m W A e ts :=
    fun q hq x hx => ht' x (List.mem_flatMap.mpr ⟨q,hq,hx⟩)
  refine ⟨ts,hf,?_⟩
  intro q hq a ha hd
  have hv := (schedule (by omega : 4 ≤ L) hw hw' hm).1 q hq
  have hm' : timed L m ((A+4:ℕ):ℝ) (J q) (b q) q := by simpa using ht q hq
  rw [← tickets_eq hv hm'] at ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  have h := (hf q hq x hx).available (by omega) (hc q hq x hx) hd
  simpa only [paid,RowCircuitGenerator.restore,Nat.cast_add,Nat.cast_ofNat] using h

def ChildSupply (L m W A : ℕ) (g : ℕ → ℕ → ℝ) (η : ℕ × ℕ → ℝ) :=
  ∀ i ∈ fourierChildren L m W, η i ≤ Real.exp (-((A:ℝ)+7)*L) ∧
    (narrow Main.data i.1 i.2).has (g i.1 i.2) (η i)

theorem reduction (layer : Layer61 V T t N₀ e) :
    ∃ c : ℕ, ∀ a : ℝ, 0 < a →
    let A := ⌈a⌉₊
    ∀ {L m W : ℕ}, 1000+64*(A:ℝ) ≤ L → N₀ ≤ L^2 →
    1 ≤ W → W ≤ m → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    ∃ J b : Site → ℕ,
      (∀ q ∈ program L m W, timed L m ((A:ℝ)+4) (J q) (b q) q) ∧
      (∀ i ∈ fourierChildren L m W, 2 ≤ i.1 ∧ i.1 < m ∧ 1 ≤ i.2 ∧ i.2 = min W i.1) ∧
      44*((fourierChildren L m W).map Prod.fst).sum ≤ m ∧
      ∀ {lib : Library}, (∀ x ∈ tokens L m W A, ready V lib t (L^2) (decode x)) →
      ∃ ts : Token → List ℕ, LocalFiles V T lib L m W A e ts ∧
      ∀ B : ℝ, (L:ℝ)^c + 22*multiplier L (rate L e) ≤ B →
      ∃ D : Node m W B,
        List.ofFn D.d = copies 22 (capacities L m W) ∧
        List.ofFn D.a = copies 22 ((tokens L m W A).flatMap (ledger ts)) ∧
        ∀ (g : ℕ → ℕ → ℝ) (η : ℕ × ℕ → ℝ), ChildSupply L m W A g η →
          (narrow Main.data m W).both
            (m*(L:ℝ)^c + 22*((tokens L m W A).map (fun x => ((box T L x).length:ℝ))).sum +
              22*invoice g (fourierChildren L m W)) (Real.exp (-a*L)) ∧
          ∀ X p : ℝ, Weighted lib (devicePrice (segmentSize (radius m W) X) B p g) →
            (narrow Main.data m W).both (D.work p X + D.children X g) (Real.exp (-a*L)) := by
  obtain ⟨c,cost⟩ := global_step
  refine ⟨c,?_⟩
  intro a ha A L m W hL hN hw hw' hm he
  have hu : a ≤ (A:ℝ) := Nat.le_ceil _
  have h1000 : 1000 ≤ L := by exact_mod_cast (show (1000:ℝ) ≤ L by linarith)
  have hl : 100 ≤ L := by omega
  have hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ) := by
    unfold InitCapacity.factor
    linarith
  obtain ⟨J,b,ht,hv,hf,go⟩ := cost A (ha.trans_le hu) h1000 hw hw' hm he hb (by linarith)
  refine ⟨J,b,ht,hv,hf,?_⟩
  intro lib hs
  obtain ⟨ts,hfiles,hfeed⟩ := collect_node hl hw hw' hm he hb ht layer hN hs
  refine ⟨ts,hfiles,?_⟩
  intro B hB
  have hrecord : ∀ q ∈ program L m W, ∀ x ∈ tickets L m (A+4) q,
      Recorded V T lib L e ts x := fun q hq x hx => (hfiles q hq x hx).1
  obtain ⟨D,hd,ha',hc⟩ := Local.actual_cost h1000 hw hw' hm he hb ht hrecord
    ((le_add_of_nonneg_left (by positivity : 0 ≤ (L:ℝ)^c)).trans hB)
  refine ⟨D,hd,ha',?_⟩
  intro g η hg
  have hh := child_precision hl A
  have hf := go (fun _ => fee T L) g hfeed (fun i hi =>
    GateBounds.mono (hg i hi).2 le_rfl ((hg i hi).1.trans hh))
  rw [invoice_eq T hl _ (schedule (by omega : 4 ≤ L) hw hw' hm).1 ht] at hf
  obtain ⟨z,C,hC,run⟩ := hf
  have hε := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg hu) (Nat.cast_nonneg (α:=ℝ) L))
  refine ⟨⟨z,C,hC,fun x y h hn => ⟨(run x y h hn).1.trans hε,(run x y h hn).2.trans hε⟩⟩,?_⟩
  intro X p hwgt
  exact ⟨z,C,hC.trans (hc X p _ g hwgt hB),fun x y h hn =>
    ⟨(run x y h hn).1.trans hε,(run x y h hn).2.trans hε⟩⟩

end FourierSchur.TransformReduction

end
end

-- Transform Reduction Tree
section

/-! The whole chronological tape of a direct expansion uses one layer
printer T. Every charge is the actual length at its printed key, and
every tensor ledger has the direction of that occurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.TransformReduction
open RecursionNode (Tree Deck volume basis_geometry weighted_requests basisArithmetic peakRate
  Weighted priced_at_precision lift_dimension scaling lift_price internal_precision)
open RecursionNodePrint (usable usable_iff)
open InteractionLayerNext (Printed Layer61 Rows52)
open RowCircuitGenerator (Ticket tape restore tape_eq)
open RowHalvingPrint (decode)
open RowHalvingScale (Bounded)
open QueryPhysical (Library)
open Recursion (radius radius_nonneg weight)
open GateBounds (narrow)

variable {V T : Machine} {lib : Library} {L e t N₀ : ℕ} {H K : ℝ}
  {w : ℕ → ℝ} {ts : Ticket → List ℕ}

def worklist (ts : Ticket → List ℕ) (z : Ticket) :=
  ordered (ts z) z.1.1.2.2.2

def lengthAt (T : Machine) (L : ℕ) (z : Ticket) := gates T L z.1

theorem list_audit (hl : 2 ≤ L) (hw : Weighted lib w) (hK : 0 ≤ K)
    (hx : ∀ b : ℕ, (b:ℝ) ≤ H * ((L^2)^e:ℕ) → w b ≤ (b:ℝ)^2*K)
    (zs : List Ticket)
    (hc : ∀ z ∈ zs, OnClock L z)
    (ha : ∀ z ∈ zs, actual V T lib L e z (ts z))
    (hr : ∀ z ∈ zs, max 1 (((decode z.1).change.cap:ℝ) / (decode z.1).D) ≤ H) :
    let P := (L^2)^e
    let rs := zs.map (restore L)
    peakRate (paid T L) rs ≤ P*(1+K) ∧
    ((zs.map (lengthAt T L)).sum:ℝ) ≤ volume rs * ((P:ℝ)*(1+K)) ∧
    Bounded (volume rs * P) (H*P) (zs.flatMap (worklist ts)) := by
  intro P rs
  unfold rs
  induction zs with
  | nil =>
    simp only [List.map_nil,List.flatMap_nil,peakRate,volume,List.sum_nil,Nat.cast_zero,
      zero_mul]
    exact ⟨by positivity,le_rfl,by simp [Bounded,QueryPhysical.squares]⟩
  | cons z zs ih =>
    obtain ⟨hp,hg,hs⟩ := ih (fun i hi => hc i (List.mem_cons_of_mem _ hi))
      (fun i hi => ha i (List.mem_cons_of_mem _ hi))
      (fun i hi => hr i (List.mem_cons_of_mem _ hi))
    have hz := ha z List.mem_cons_self
    have h₁ := hr z List.mem_cons_self
    have hb := hz.gate_bound hw hK h₁ hx
    obtain ⟨_,_,_,_,hl'⟩ := Entry.bill hz
    have hd : Bounded ((decode z.1).change.cap*P) (H*P) (worklist ts z) :=
      ⟨hl'.1,fun i hi => (hl'.2 i hi).trans
        (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _))⟩
    have hz' := hc z List.mem_cons_self
    have hpos : 0 < ((decode z.1).change.cap:ℝ) :=
      Nat.cast_pos.mpr hz'.2.2.2.2.1.2.1
    have hvol : volume ((restore L z)::zs.map (restore L)) =
        (decode z.1).change.cap + volume (zs.map (restore L)) := by
      rw [volume,List.map_cons,List.sum_cons]
      rfl
    rw [List.map_cons,peakRate,hvol,List.map_cons,List.sum_cons,List.flatMap_cons]
    refine ⟨max_le ?_ hp,?_,?_⟩
    · rw [exact_fee hl hz',abs_of_nonneg (Nat.cast_nonneg _)]
      change _ / ((decode z.1).change.cap:ℝ) ≤ _
      rw [div_le_iff₀ hpos,mul_comm _ ((decode z.1).change.cap:ℝ)]
      exact hb
    · rw [Nat.cast_add,Nat.cast_add,add_mul]
      exact add_le_add hb hg
    · rw [add_mul]
      exact hd.join hs

def Supply (V : Machine) (lib : Library) (t L : ℕ) (zs : List Ticket) : Prop :=
  ∀ z ∈ zs, ready V lib t (L^2) (decode z.1)

def Record (V T : Machine) (lib : Library) (L e : ℕ) (zs : List Ticket)
    (ts : Ticket → List ℕ) : Prop :=
  ∀ z ∈ zs, actual V T lib L e z (ts z) ∧
    paid T L (restore L z) = (lengthAt T L z:ℝ)

theorem audited_tree (layer : Layer61 V T t N₀ e) (hN : N₀ ≤ L^2)
    {n W d A : ℕ} {p : Deck} (tree : Tree L d n W (A:ℝ) p)
    (hu : usable L n W) (he : (n:ℝ) ≤ Real.exp L)
    (ha : 0 < A) (hL : 1000+64*((A:ℝ)+7*d) ≤ (L:ℝ))
    (hw : Weighted lib w) (hK : 0 ≤ K)
    (hx : ∀ b : ℕ, (b:ℝ) ≤ radius n W * ((L^2)^e:ℕ) → w b ≤ (b:ℝ)^2*K)
    (hs : Supply V lib t L (tape L d n W A)) :
    let zs := tape L d n W A
    let P := (L^2)^e
    ∃ ts : Ticket → List ℕ, Record V T lib L e zs ts ∧ p.supplied (paid T L) ∧
      peakRate (paid T L) p.requests ≤ P*(1+K) ∧
      ((zs.map (lengthAt T L)).sum:ℝ) ≤ volume p.requests * ((P:ℝ)*(1+K)) ∧
      Bounded (volume p.requests * P) (radius n W*P) (zs.flatMap (worklist ts)) := by
  intro zs P
  obtain ⟨h100,hv,hv',hm⟩ := (usable_iff ..).mp hu
  have h2 : 2 ≤ L := by omega
  have clock := tape_clock tree rfl hu he hL
  have tickets : ∀ z ∈ zs, ∃ l, actual V T lib L e z l :=
    fun z hz => serve layer hN (clock z hz) (hs z hz)
  choose! ts ht using tickets
  have htape : zs.map (restore L) = p.requests := tape_eq tree hu
  have hgeo := (basis_geometry tree hv hv' hm he (Nat.cast_pos.mpr ha) hL).2
  have hr : ∀ z ∈ zs, max 1 (((decode z.1).change.cap:ℝ) / (decode z.1).D) ≤ radius n W := by
    intro z hz
    exact hgeo (restore L z) (by rw [← htape]; exact List.mem_map.mpr ⟨z,hz,rfl⟩)
  refine ⟨ts,fun z hz => ⟨ht z hz,exact_fee h2 (clock z hz)⟩,?_,?_⟩
  · intro r h
    rw [← htape] at h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact (ht z hz).available h2 (clock z hz)
  · rw [← htape]
    exact list_audit h2 hw hK hx zs clock ht hr

end FourierSchur.TransformReduction

end
end

-- Small Uniform Chronology Park
section

/-! # A clean pair of auxiliary wires routes unused two-qubit gates to the zero input -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

def skipper (s : Bool) : Bits 3 := fun i => if i=0 then s else false
def parked (i j f : Fin n) (hij : i ≠ j) (hfi : f ≠ i) (hfj : f ≠ j) :=
  [controlNot i j hij] ++ triple f j i hfj hfi hij.symm ++ [controlNot i j hij]

def exchangeBits (i j f : Fin n) (x : Bits n) : Bits n :=
  if x f then x ∘ Equiv.swap i j else x

theorem parked_run (i j f : Fin n) (hij : i ≠ j) (hfi : f ≠ i) (hfj : f ≠ j) (x : Bits n) :
    run (parked i j f hij hfi hfj) (ket x) = ket (exchangeBits i j f x) := by
  rw [parked,run_append,run_append,controlledNot_run,triple_action,controlledNot_run,
    Function.update_of_ne hij,Function.update_of_ne hfj,Function.update_self,
    Function.update_self,Function.update_of_ne hij.symm,Function.update_self]
  congr 1
  funext u
  unfold exchangeBits
  by_cases hi : u=i
  · subst u
    cases x f <;> cases hx : x i <;> cases hy : x j <;> simp [hij,hx,hy]
  by_cases hj : u=j
  · subst u
    cases x f <;> cases hx : x i <;> cases hy : x j <;> simp [hx,hy]
  cases x f <;> simp [hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]

theorem exchange_at {f : Fin n} (x : Bits n) : exchangeBits i j f x i = if x f then x j else x i := by
  unfold exchangeBits
  split <;> simp

theorem exchange_away {f u : Fin n} (x : Bits n) (hi : u ≠ i) (hj : u ≠ j) :
    exchangeBits i j f x u = x u := by
  simp [exchangeBits,ite_apply,Equiv.swap_apply_of_ne_of_ne hi hj]

theorem exchange_twice {f : Fin n} (x : Bits n) (hfi : f ≠ i) (hfj : f ≠ j) :
    exchangeBits i j f (exchangeBits i j f x) = x := by
  have he := exchange_away (f:=f) x hfi hfj
  unfold exchangeBits at *
  rw [he]
  split
  · funext u
    simp
  · rfl

def skipWire (n : ℕ) := right n 3 0
def parkedAt (i : Fin n) (j : Fin 3) (hj : j ≠ 0) :=
  parked (left n 3 i) (right n 3 j) (skipWire n) (separate _ _ _ _)
    (separate _ _ _ _).symm (fun h => hj (right_inj _ _ h.symm))
def swapAt (i : Fin n) (j : Fin 3) := exchangeBits (left n 3 i) (right n 3 j) (skipWire n)

theorem parkedAt_run (i : Fin n) (j : Fin 3) (hj : j ≠ 0) (x : Bits (n+3)) :
    run (parkedAt i j hj) (ket x) = ket (swapAt i j x) := parked_run _ _ _ _ _ _ _

theorem swapAt_twice (i : Fin n) (j : Fin 3) (hj : j ≠ 0) (x : Bits (n+3)) :
    swapAt i j (swapAt i j x) = x :=
  exchange_twice _ (separate _ _ _ _).symm (fun h => hj (right_inj _ _ h.symm))

theorem swapAt_skip (i : Fin n) (j : Fin 3) (hj : j ≠ 0) (x : Bits (n+3)) :
    swapAt i j x (skipWire n) = x (skipWire n) :=
  exchange_away _ (separate _ _ _ _).symm (fun h => hj (right_inj _ _ h.symm))

end FourierSchur.SmallUniform

end
end

-- Transform Reduction Proposition
section

/-! Proposition 3.2 with explicit precision padding, actual records,
and a single overhead exponent for the ordinary and controlled calls.
The child accuracy is specified individually before use. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.TransformReduction
open RecursionNode
open RowHalvingPrint (Token decode)
open InteractionLayerNext (Layer61)
open QueryPhysical (Library)
open GateBounds (narrow)
open Local (tokens count box ledger rate)
open Recursion (Node radius segmentSize)
open RowHalvingScale (Bounded)
variable {V T : Machine} {L m W A e t N₀ : ℕ} {lib : Library}

def degree (c e E : ℕ) := max c (max (8+2*e) E) + 1

theorem overhead (c e E : ℕ) {F : ℝ} (hF : F ≤ (L:ℝ)) (hL : 1000 ≤ L) :
    let b := degree c e E
    F*(L:ℝ)^E ≤ (L:ℝ)^b ∧ (L:ℝ)^b ≤ Real.exp ((b:ℝ)*L) ∧
    (L:ℝ)^c + 22*multiplier L (rate L e) ≤ (L:ℝ)^b := by
  intro b
  let d := max c (max (8+2*e) E)
  have hl : (2:ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
  have h₁ : (1:ℝ) ≤ L := by linarith
  have h : ∀ i ≤ d, (L:ℝ)^i ≤ (L:ℝ)^d :=
    fun _ hi => pow_le_pow_right₀ h₁ hi
  have he : (L:ℝ)^b = L*(L:ℝ)^d := by change (L:ℝ)^(d+1) = _; rw [pow_succ,mul_comm]
  refine ⟨?_,?_,?_⟩
  · rw [he]
    exact mul_le_mul hF (h E (by unfold d; omega)) (by positivity) (by positivity)
  · rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (L:ℝ)]) _
  · rw [he]
    have h₂ := (Local.budget_le hL e).trans (h _ (by unfold d; omega))
    linarith only [h₂,h c (le_max_left ..),
      mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (L:ℝ)^d)]

def Resources (V T : Machine) (lib : Library) (L m W A e : ℕ)
    (ts : Token → List ℕ) (c b : ℕ) : Prop :=
  let z := copies 22 (tokens L m W A)
  let calls := copies 22 (fourierChildren L m W)
  let cost := (z.map (count lib T L ts)).sum
  let H := radius m W * (L:ℝ)^b
  let B := m * L^b
  LocalFiles V T lib L m W A e ts ∧
  2*(calls.map Prod.fst).sum ≤ m ∧
  (∀ i ∈ calls, 2 ≤ i.1 ∧ i.1 < m ∧ 1 ≤ i.2 ∧ i.2 = min W i.1) ∧
  m*L^c + cost ≤ B ∧ Bounded B H (z.flatMap (ledger ts)) ∧
    Bounded B H (z.reverse.flatMap (fun x => (ledger ts x).reverse))

theorem resources (c E : ℕ) (hl : 1000 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ))
    {J b : Site → ℕ} (ht : ∀ q ∈ program L m W, timed L m ((A:ℝ)+4) (J q) (b q) q)
    {ts : Token → List ℕ} (book : LocalFiles V T lib L m W A e ts) :
    Resources V T lib L m W A e ts c (degree c e E) := by
  have hr : ∀ q ∈ program L m W, ∀ x ∈ RecursionNodePrint.tickets L m (A+4) q,
      Recorded V T lib L e ts x := fun q hq x hx => (book q hq x hx).1
  obtain ⟨hsmall,hchildren,hordinary,hfor,hback⟩ :=
    Local.driven hl hw hw' hm he hb ht hr
  let d := max c (max (8+2*e) E)
  have h₁ : L^c ≤ L^d := Nat.pow_le_pow_right (by omega) (le_max_left ..)
  have h₂ : L^(8+2*e) ≤ L^d := Nat.pow_le_pow_right (by omega) (by unfold d; omega)
  have h₃ : L^(8+2*e) ≤ L^degree c e E :=
    Nat.pow_le_pow_right (by omega) (by unfold degree; omega)
  have enlarge {l : List ℕ} (h : Bounded (m*L^(8+2*e))
      (radius m W * (L:ℝ)^(8+2*e)) l) :
      Bounded (m*L^degree c e E) (radius m W * (L:ℝ)^degree c e E) l :=
    ⟨h.1.trans (Nat.mul_le_mul_left _ h₃),fun i hi =>
      (h.2 i hi).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h₃)
        (Recursion.radius_nonneg ..))⟩
  refine ⟨book,hsmall,hchildren,?_,enlarge hfor,enlarge hback⟩
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ h₁)
    (hordinary.trans (Nat.mul_le_mul_left _ h₂))).trans ?_
  change m*L^d+m*L^d ≤ m*L^(d+1)
  rw [← Nat.mul_add,← Nat.mul_two,pow_succ]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

theorem proposition_3_2 (layer : Layer61 V T t N₀ e) (F : ℝ) (E : ℕ) :
    ∃ c : ℕ, ∀ a : ℝ, 0 < a →
    let A := ⌈a⌉₊
    let b := degree c e E
    ∀ {n L m W : ℕ} {ε : ℝ}, 1 ≤ W → W ≤ m → m ≤ n →
    0 < ε → ε ≤ 1/10 → Real.log (2*n/ε) ≤ L →
    1000+64*(A:ℝ) ≤ L → N₀ ≤ L^2 → F ≤ L →
    let B := (L:ℝ)^b
    F*(L:ℝ)^E ≤ B ∧ B ≤ Real.exp ((b:ℝ)*L) ∧
    ∀ {lib : Library}, (∀ x ∈ tokens L m W A, ready V lib t (L^2) (decode x)) →
    ∃ (ts : Token → List ℕ) (D : Node m W B),
      Resources V T lib L m W A e ts c b ∧
      List.ofFn D.d = copies 22 (capacities L m W) ∧
      List.ofFn D.a = copies 22 ((tokens L m W A).flatMap (ledger ts)) ∧
      ∀ (g : ℕ → ℕ → ℝ) (η : ℕ × ℕ → ℝ), ChildSupply L m W A g η →
        (narrow Main.data m W).both
          (m*(L:ℝ)^c + 22*((tokens L m W A).map (fun x => ((box T L x).length:ℝ))).sum +
            22*invoice g (fourierChildren L m W)) (Real.exp (-a*L)) ∧
        ∀ X p : ℝ, Weighted lib (devicePrice (segmentSize (radius m W) X) B p g) →
          (narrow Main.data m W).both (D.work p X + D.children X g) (Real.exp (-a*L)) := by
  obtain ⟨c,go⟩ := reduction layer
  refine ⟨c,?_⟩
  intro a ha A b n L m W ε hw hw' hn he he' hlog hL hN hF B
  obtain ⟨hsize,hm⟩ := size_of_precision (hw.trans (hw'.trans hn)) hn he he' hlog
  have hl : 1000 ≤ L := by
    exact_mod_cast (show (1000:ℝ) ≤ L by linarith [Nat.cast_nonneg (α:=ℝ) A])
  have hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ) := by
    unfold InitCapacity.factor
    linarith
  obtain ⟨h₁,h₂,h₃⟩ := overhead c e E hF hl
  refine ⟨h₁,h₂,?_⟩
  intro lib hs
  obtain ⟨J,k,ht,_,_,run⟩ := go a ha hL hN hw hw' hm hsize
  obtain ⟨ts,hfiles,pack⟩ := run hs
  obtain ⟨D,hd,htens,finish⟩ := pack B h₃
  exact ⟨ts,D,resources c E hl hw hw' hm hsize hb ht hfiles,hd,htens,finish⟩

end FourierSchur.TransformReduction

end
end

-- Transform Reduction Market
section

/-! Per-call physical prices. Different (capacity, divisor) pairs may
be installed against different libraries at different rates. Reuse
their original circuits and exact ancilla witnesses in a single
library covering the root. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.TransformReduction
open Model QueryPhysical
open InteractionLayerNext (Installed)
open RecursionNode (Tree Deck Weighted basis_geometry scaling all_valid)
open RecursionNodePrint (usable usable_iff)
open RowCircuitGenerator (tape restore tape_eq)
open Recursion (radius radius_nonneg)
open RowHalvingPrint (decode)
variable {V : Machine} {L N M D t G R R' d A n W : ℕ} {δ : ℝ}
  {lib : Library} {p : Deck}

def pool (R : ℕ) : Library := fun _ b c => c.length ≤ b^2*R

theorem reprice {n g : ℕ} {c : Circuit n} {l : List ℕ}
    (h : Billed lib c g l) (hR : Priced lib R) (hr : R ≤ R') :
    Billed (pool R') c g l := by
  induction h with
  | gates c => exact .gates c
  | call hx => exact .call ((hR _ _ _ hx).trans (Nat.mul_le_mul_left _ hr))
  | seq _ _ ih ij => exact .seq ih ij

theorem same_installation (h : Installed V lib N M D G R δ)
    (hd : 0 < D) (hr : R ≤ R') :
    Installed V (pool R') N M D G R' δ := by
  obtain ⟨ht,hδ,hb,hs⟩ := h
  refine ⟨ht,hδ,?_,?_⟩
  · intro d hj hd'
    have b := hb d hj hd'
    refine ⟨?_,fun _ _ _ i => i,b.tolerance,b.sites,b.letters,b.scale⟩
    intro K j hK hK' hj hj'
    obtain ⟨a,ha,c,g,hg,l,hl,hdim,hc,hact⟩ := b.compiles K j hK hK' hj hj'
    exact ⟨a,ha,c,g,hg,l,hl,hdim,reprice hc b.prices hr,hact⟩
  · intro K j hK hK' hj hj'
    obtain ⟨hw,⟨g,hg,l,hf,hi,hcost⟩,hact⟩ := hs K j hK hK' hj hj'
    have hprice := (hb D hd le_rfl).prices
    exact ⟨hw,⟨g,hg,l,reprice hf hprice hr,reprice hi hprice hr,hcost⟩,hact⟩

def LocalRates (V : Machine) (t L : ℕ) (v : ℝ) (r : ℕ) : Prop :=
  ∀ M D : ℕ, 0 < M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 →
    (D:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) →
    ∃ (lib : Library) (G R : ℕ) (δ : ℝ), G ≤ (L^2)^t ∧
      (R:ℝ) ≤ max 1 ((M:ℝ)/D) ^ v * (L:ℝ)^r ∧
      Installed V lib (L^2) M D G R δ

theorem pool_weighted (R : ℕ) : Weighted (pool R) (fun b => (b:ℝ)^2 * R) := by
  intro n b c hc
  unfold pool at hc
  change (c.length:ℝ) ≤ (b:ℝ)^2*R
  exact_mod_cast hc

theorem host_price {v : ℝ} {r e : ℕ} (hv : 0 ≤ v)
    (hprice : LocalRates V t L v r) (tree : Tree L d n W (A:ℝ) p)
    (hu : usable L n W) (he : (n:ℝ) ≤ Real.exp L)
    (ha : 0 < A) (hL : 1000+64*((A:ℝ)+7*d) ≤ (L:ℝ)) :
    let P := (L^2)^e
    let K := scaling n W P v * (L:ℝ)^r
    ∃ (lib : Library) (w : ℕ → ℝ), Weighted lib w ∧
      (∀ a : ℕ, (a:ℝ) ≤ radius n W * P → w a ≤ (a:ℝ)^2 * K) ∧
      Supply V lib t L (tape L d n W A) := by
  intro P K
  obtain ⟨hl,hw,hw',hm⟩ := (usable_iff ..).mp hu
  have h₁ : 1 ≤ L := by omega
  have hP : (1:ℝ) ≤ P := by exact_mod_cast Nat.one_le_pow e _ (Nat.one_le_pow _ _ h₁)
  have hge := (basis_geometry tree hw hw' hm he (Nat.cast_pos.mpr ha) hL).2
  have hcap := all_valid hl tree hw hw' hm he
  have hrad := radius_nonneg n W
  have hK : 0 ≤ K := by unfold K scaling; positivity
  refine ⟨pool ⌊K⌋₊,_,pool_weighted _,fun a _ =>
    mul_le_mul_of_nonneg_left (Nat.floor_le hK) (sq_nonneg _),?_⟩
  intro z hz
  have hr : restore L z ∈ p.requests := by
    rw [← tape_eq tree hu]
    exact List.mem_map.mpr ⟨z,hz,rfl⟩
  obtain ⟨_,_,_,_,valid,_⟩ := tape_clock tree rfl hu he hL z hz
  obtain ⟨_,hM,_,hD,harea,_,_,_,_,hexp,_⟩ := valid
  have hm' := (Nat.cast_le.mpr (hcap _ hr).1).trans he
  obtain ⟨lib,G,R,δ,hG,hR,hi⟩ := hprice _ _ hM hm' harea hexp
  have hr' : (R:ℝ) ≤ K := by
    refine hR.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    refine (Real.rpow_le_rpow (le_max_of_le_left zero_le_one) (hge _ hr) hv).trans ?_
    exact le_mul_of_one_le_right (Real.rpow_nonneg hrad _) (one_le_pow₀ hP)
  exact ⟨G,⌊K⌋₊,δ,hG,same_installation hi hD (Nat.le_floor hr')⟩

end FourierSchur.TransformReduction

end
end

-- Transform Reduction Rows
section

/-! Match the grouped Algorithm 5.2 output to the cost and the
physical accuracy at every direct row-extension site, at every depth.
The inverse bit and repeated keys are retained. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.TransformReduction
open RowRecursionPrice (Input changes Change deformation)
open InteractionLayerNext (Rows52)
open RecursionNode (Site program schedule row Tree Deck)
open RecursionNodePrint (record table usable usable_iff table_next line_valid child_usable
  tickets planList statement)
open RowCircuitGenerator (Ticket tape sequence)
open RowHalvingPrint (rowToken pack decode decode_row)
open RowHalvingScale (tolerance)
open RowExtension (Book issue key_eq)
open QueryPhysical (Library)
variable {L M n m u s w d W A N₀ e t : ℕ} {V T : Machine}
  {zs : List Ticket} {lib : Library} {p : Deck}

def rowTicket (L u s w A : ℕ) (c : Change) : Ticket :=
  (rowToken L u s w (pack c),A)

theorem row_fee (T : Machine) (h : Input L M u s w) {c : Change}
    (hc : c ∈ changes L M u s w) :
    fee T L (row L u s w c) = (InteractionLayerNext.Rows.cost T (L^2) L M u s w c:ℝ) := by
  have he : row L u s w c = decode (rowToken L u s w (pack c)) := (decode_row ..).symm
  rw [he,fee,token_decode h.scale (row_form h (pack c)) (RowRecursionPrice.cut_ok h).2.1,
    InteractionLayerNext.Rows.cost_eq,key_eq _ hc]
  rfl

def FourRows (V T : Machine) (lib : Library) (L M u s w A e : ℕ) : Prop :=
  let P := (L^2)^e
  let H := max 1 ((M:ℝ)/(s+w:ℕ))*(((L^2:ℕ):ℝ)^e)
  let ε := tolerance (A:ℝ) L
  let cs := changes L M u s w
  RowRecursionPrice.Supply L M u s w (fun c => fee T L (row L u s w c)) ε ∧
    ∃ (R : ℕ) (bills : Change → List ℕ),
      Book V T lib (L^2) L M u s w (M*P) R H ε bills ∧
      (∀ c ∈ cs, actual V T lib L e (rowTicket L u s w A c) (bills c)) ∧
      ((cs.map (rowTicket L u s w A)).map (lengthAt T L)).sum ≤ 4*(M*P)*(1+R)

theorem row_group (rows : Rows52 V T t N₀ e) (hN : N₀ ≤ L^2)
    (h : Input L M u s w) (hclock : ∀ z ∈ zs, OnClock L z)
    (hs : Supply V lib t L zs) (hc : ∀ c ∈ changes L M u s w, rowTicket L u s w A c ∈ zs) :
    FourRows V T lib L M u s w A e := by
  let c : Change := ⟨M,u,w,false⟩
  have hz := hc c List.mem_cons_self
  obtain ⟨_,_,_,_,hv,hε⟩ := hclock _ hz
  obtain ⟨G,R,δ,hG,hi⟩ := hs _ hz
  obtain ⟨_,_,hm,_,_,_,_,_,_,hD,_⟩ := hv
  have hA : ((A:ℝ)+1+1)*L ≤ ((L^2:ℕ):ℝ) := by
    change Real.exp (-((L^2:ℕ):ℝ)) ≤ Real.exp (-(((A:ℝ)+1+1)*L)) at hε
    exact neg_le_neg_iff.mp (Real.exp_le_exp.mp hε)
  obtain ⟨bills,hb⟩ := issue rows hN h (by positivity : 0 < (A:ℝ)+1) hA hm hD hG hi
  unfold FourRows
  intro P H ε cs
  refine ⟨?_,R,bills,hb,?_,?_⟩
  · intro a ha hd
    dsimp only
    rw [row_fee T h ha]
    exact hb.exact_price a ha hd
  · intro a ha
    obtain ⟨ht,hact⟩ := hb.1 a ha
    change Entry V lib (L^2) ((L^2)^e) (decode (rowToken L u s w (pack a))) ε
      (unit T L (rowToken L u s w (pack a))) (bills a)
    rw [decode_row,unit,← key_eq _ ha]
    unfold Entry
    dsimp only
    rw [InteractionLayerNext.Rows.cap ha,InteractionLayerPrice.peak,Nat.cast_pow]
    exact ⟨ht,hact⟩
  · rw [List.map_map]
    refine le_trans (le_of_eq (congrArg List.sum (List.map_congr_left ?_))) hb.2.2
    intro a ha
    change gates T L (rowToken L u s w (pack a)) = _
    rw [gates,directed_cost,unit,← key_eq _ ha,InteractionLayerNext.Rows.cost_eq]

theorem record_sites (hu : usable L n W) {r : RecursionNodePrint.Record}
    (hr : r ∈ table L d n W A) :
    usable L r.1 r.2.1 ∧ r = record L r.1 r.2.1 r.2.2.1 := by
  induction d generalizing n W A with
  | zero =>
    rw [table,line_valid hu] at hr
    change r ∈ [record L n W A] at hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨hu,rfl⟩
  | succ d ih =>
    rw [table_next hu] at hr
    rcases List.mem_append.mp hr with h | h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨hu,rfl⟩
    · obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
      exact ih (child_usable hu hi).1 h

theorem all_rows (rows : Rows52 V T t N₀ e) (hN : N₀ ≤ L^2)
    (tree : Tree L d n W (A:ℝ) p) (hu : usable L n W)
    (he : (n:ℝ) ≤ Real.exp L) (hL : 1000+64*((A:ℝ)+7*d) ≤ (L:ℝ))
    (hs : Supply V lib t L (tape L d n W A)) :
    ∀ r ∈ table L d n W A, ∀ u s w : ℕ,
      Site.extend u s w ∈ program L r.1 r.2.1 →
      FourRows V T lib L (min r.1 (s*w)) u s w (r.2.2.1+4) e := by
  intro r hr u s w hq
  obtain ⟨hr₁,hr₂⟩ := record_sites hu hr
  obtain ⟨hl,hw,hw',hm⟩ := (usable_iff ..).mp hr₁
  have h := ((schedule (by omega : 4 ≤ L) hw hw' hm).1 _ hq).2.2
  refine row_group rows hN h (tape_clock tree rfl hu he hL) hs ?_
  intro c hc
  refine List.mem_flatMap.mpr ⟨r,hr,?_⟩
  have hs' : sequence r = sequence (record L r.1 r.2.1 r.2.2.1) :=
    congrArg sequence hr₂
  rw [hs']
  simp only [RowCircuitGenerator.sequence,record,planList,if_pos hr₁,List.flatMap_map,statement]
  exact List.mem_flatMap.mpr ⟨_,hq,List.mem_map.mpr
    ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,rfl⟩⟩

end FourierSchur.TransformReduction

end
end

-- Small Uniform Chronology Park Two
section

/-! # Conditional execution of every two-qubit gate fixing the all-zero vector -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

def quietGate (g : Gate n) := g.active = 1 ∨ g.U (ket (zeros g.active)) = ket (zeros g.active)
def quiet (c : Circuit n) := ∀ g ∈ c, quietGate g

theorem extend_blank {U : UnitaryOn k} (e : Model.Layout n k a) (x : Bits n)
    (h : U (ket (zeros k)) = ket (zeros k)) (h₀ : ∀ i : Fin k, x (e (.inl i)) = false) :
    extend e U (ket x) = ket x := by
  obtain ⟨⟨v,y⟩,hx⟩ := (Model.splitBits e).symm.surjective x
  change pack e v y = x at hx
  subst x
  have hy : y=zeros k := by
    funext i
    change y i=false
    simpa only [pack_left] using h₀ i
  subst y
  apply (split e).injective
  apply PiLp.ext
  intro u
  rw [extend_block,GridFlagAux.split_ket]
  split
  · exact h
  · exact map_zero _

def skipSlot (n : ℕ) (s : Bool) := slot (flat n 3) (skipper s)
theorem skipSlot_ket (s : Bool) (x : Bits n) :
    skipSlot n s (ket x) = ket (join x (skipper s)) := slot_ket _ _ _

theorem park_idle (i : Fin n) (j : Fin 3) (hj : j ≠ 0) (v : Space n) :
    run (parkedAt i j hj) (skipSlot n false v) = skipSlot n false v := by
  rw [← NandCompiler.expand v]
  simp only [map_sum,map_smul,skipSlot_ket,parkedAt_run]
  apply Finset.sum_congr rfl
  intro x _
  have he : swapAt i j (join x (skipper false)) = join x (skipper false) := by
    rw [swapAt,exchangeBits,skipWire,join_right]
    exact if_neg (by decide)
  rw [he]

theorem parked_blank (i j : Fin n) (hij : i ≠ j) (x : Bits n) :
    let z := swapAt j 2 (swapAt i 1 (join x (skipper true)))
    z (left n 3 i) = false ∧ z (left n 3 j) = false := by
  dsimp only
  have hi : left n 3 i ≠ left n 3 j := fun h => hij (left_inj _ _ h)
  have hj : right n 3 2 ≠ right n 3 1 := fun h => absurd (right_inj _ _ h) (by decide)
  constructor
  · rw [swapAt,exchange_away _ hi (separate _ _ _ _),swapAt,exchange_at,skipWire,join_right,join_right]
    rfl
  · rw [swapAt,exchange_at,swapAt_skip _ _ (by decide),swapAt,
      exchange_away _ (separate _ _ _ _).symm hj,skipWire,join_right,join_right]
    rfl

def parkTwo (e : Model.Layout n 2 a) (U : UnitaryOn 2) : Circuit (n+3) :=
  let i := e (.inl 0)
  let j := e (.inl 1)
  parkedAt i 1 (by decide) ++ parkedAt j 2 (by decide) ++
    place (flat n 3) [⟨2,.inr rfl,a,e,U⟩] ++
    parkedAt j 2 (by decide) ++ parkedAt i 1 (by decide)

theorem parkTwo_active (e : Model.Layout n 2 a) (U : UnitaryOn 2) (v : Space n) :
    run (parkTwo e U) (skipSlot n false v) = skipSlot n false (extend e U v) := by
  simp only [parkTwo,run_append,park_idle]
  rw [show skipSlot n false v = slot (flat n 3) (skipper false) v from rfl,slot_run]
  change run _ (run _ (skipSlot n false (extend e U v))) = _
  rw [park_idle,park_idle]

theorem parkTwo_skip (e : Model.Layout n 2 a) {U : UnitaryOn 2}
    (h : U (ket (zeros 2)) = ket (zeros 2)) (v : Space n) :
    run (parkTwo e U) (skipSlot n true v) = skipSlot n true v := by
  rw [← NandCompiler.expand v]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro x _
  let i := e (.inl 0)
  let j := e (.inl 1)
  have hi : i ≠ j := fun he => absurd (Sum.inl.inj (e.injective he)) (by decide)
  let z := swapAt j 2 (swapAt i 1 (join x (skipper true)))
  have he : run (place (flat n 3) [⟨2,.inr rfl,a,e,U⟩]) (ket z) = ket z := by
    apply extend_blank (nest (flat n 3) e) z h
    intro i
    fin_cases i
    · exact (parked_blank _ _ hi x).1
    · exact (parked_blank _ _ hi x).2
  simp only [parkTwo,run_append,skipSlot_ket,parkedAt_run]
  rw [he,parkedAt_run,parkedAt_run]
  unfold z
  rw [swapAt_twice _ _ (by decide),swapAt_twice _ _ (by decide)]

end FourierSchur.SmallUniform

end
end

-- Transform Reduction Global
section

/-! The direct recursion with a single layer printer. The clock is
fixed once at the root. All leaf charges are lengths at the exact
addresses on the request tape, including inverse occurrences. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.TransformReduction
open GateBounds (narrow GateTheorem)
open QueryPhysical (Library)
open Recursion (radius weight radius_nonneg radius_one)
open RecursionNode (Tree Deck volume basis_geometry basisArithmetic weighted_requests
  Weighted priced_at_precision internal_precision lift_dimension scaling from_adaptive
  scaleBits scaleBits_bounds)
open RecursionNodePrint (usable usable_iff)
open RowCircuitGenerator (Ticket tape restore tape_eq)
open RowHalvingScale (Bounded)
open InteractionLayerNext (Goal Printed Layer61 Rows52)
variable {V T : Machine} {t N₀ e : ℕ}

theorem direct (layer : Layer61 V T t N₀ e) :
    ∃ b : ℕ, ∀ {u n W : ℕ} {ε : ℝ}, 2 ≤ u → 1 ≤ W → W ≤ n → 0 < ε → ε ≤ 1/10 →
    Real.log (2*n/ε) ≤ u →
    let L := 2000*u
    N₀ ≤ L^2 →
    let zs := tape L (2*u+1) n W 1
    let P := (L^2)^e
    ∃ p : Deck, Tree L (2*u+1) n W 1 p ∧ zs.map (restore L) = p.requests ∧
      volume p.requests ≤ 2*L^6*n ∧
      (∀ v : ℝ, 0 ≤ v → (p.requests.map (basisArithmetic v)).sum ≤
        2*(L:ℝ)^6 * weight v n W) ∧
      ∀ {lib : Library} {w : ℕ → ℝ} {K : ℝ}, 0 ≤ K → Weighted lib w →
      (∀ a : ℕ, (a:ℝ) ≤ radius n W * P → w a ≤ (a:ℝ)^2*K) →
      Supply V lib t L zs →
      ∃ ts : Ticket → List ℕ, Record V T lib L e zs ts ∧
        Bounded (volume p.requests * P) (radius n W * P) (zs.flatMap (worklist ts)) ∧
        ((zs.map (lengthAt T L)).sum:ℝ) ≤ volume p.requests * ((P:ℝ)*(1+K)) ∧
        (narrow Main.data n W).both (p.fee (paid T L)) ε ∧
        p.fee (paid T L) ≤ n*(L:ℝ)^b*(1+P*(1+K)) := by
  obtain ⟨b,run⟩ := priced_at_precision
  refine ⟨b,?_⟩
  intro u n W ε hu hw hw' hε hε' hlog L hN zs P
  obtain ⟨hL,hlarge,_,hm,hsize,_⟩ := internal_precision hu (hw.trans hw') hε hε' hlog
  obtain ⟨p,tree,build⟩ := run hu hw hw' hε hε' hlog
  have htree : Tree L (2*u+1) n W ((1:ℕ):ℝ) p := by simpa only [Nat.cast_one] using tree
  have ht : usable L n W := (usable_iff ..).mpr ⟨by unfold L; omega,hw,hw',hm⟩
  have hv := (basis_geometry tree hw hw' hm hsize (by norm_num) hlarge).1
  refine ⟨p,tree,tape_eq htree ht,hv,fun _ hp =>
    weighted_requests tree hw hw' hm hsize (by norm_num) hlarge hp,?_⟩
  intro lib w K hK hg hx hs
  obtain ⟨ts,receipt,supply,peak,cost,bills⟩ := audited_tree layer hN htree ht hsize
    Nat.one_pos (by simpa only [Nat.cast_one] using hlarge) hg hK hx hs
  obtain ⟨circ,hc⟩ := build _ supply
  refine ⟨ts,receipt,bills,cost,circ,?_⟩
  rw [show (L:ℝ) = 2000*u by simp [L]]
  exact hc.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl peak) (by positivity))

theorem absorb {n W L : ℕ} {v : ℝ} (hL : 3 ≤ L) (hw : 1 ≤ W)
    (hw' : W ≤ n) (hv : 0 ≤ v) (b e r : ℕ) :
    let P := (L^2)^e
    n * (L:ℝ)^b * (1+P*(1+scaling n W P v*(L:ℝ)^r)) ≤
      weight v n W * (L:ℝ)^(b+2*e*(1+⌈v⌉₊)+r+1) := by
  intro P
  have h₃ : (3:ℝ) ≤ L := by exact_mod_cast hL
  have h₁ : (1:ℝ) ≤ L := by linarith
  have hp : (1:ℝ) ≤ P := by
    exact_mod_cast Nat.one_le_pow e _ (Nat.one_le_pow 2 L (by omega))
  have hr : 1 ≤ scaling n W P v :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (radius_one (hw.trans hw') hw) hv)
      (one_le_pow₀ hp)
  have hx : 1+P*(1+scaling n W P v*(L:ℝ)^r) ≤ P*scaling n W P v*(2+(L:ℝ)^r) := by
    linarith only [hp,le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) P) hr]
  have hh : 2+(L:ℝ)^r ≤ (L:ℝ)^r * L := by
    linarith only [one_le_pow₀ (n:=r) h₁,mul_le_mul_of_nonneg_left h₃
      (by positivity : (0:ℝ) ≤ (L:ℝ)^r)]
  refine (mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_left hh
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hr))))
    (by positivity : 0 ≤ (n:ℝ)*L^b)).trans_eq ?_
  unfold scaling P weight
  rw [pow_succ (L:ℝ) (b+2*e*(1+⌈v⌉₊)+r),pow_add _ _ r,pow_add _ b,pow_mul (L:ℝ) (2*e),pow_add _ 1,pow_one,
      pow_mul (L:ℝ) 2 e]
  push_cast
  ring

theorem gate_bounds (layer : Layer61 V T t N₀ e) {τ : ℝ} (hτ : Rank.omega < τ)
    (h : ∃ r : ℕ, ∀ L : ℕ, 1000 ≤ L → N₀ ≤ L^2 → LocalRates V t L (τ-2) r) :
    GateTheorem Main.data τ := by
  obtain ⟨r,tariff⟩ := h
  obtain ⟨b,build⟩ := direct layer
  have hv : 0 ≤ τ-2 := by linarith [Rank.two_le_omega]
  let d := b+2*e*(1+⌈τ-2⌉₊)+r+1
  apply from_adaptive (k:=N₀+1) (e:=d) hτ
  intro n W ε hw hw' he he'
  let u := scaleBits n ε + N₀
  let L := 2000*u
  let P := (L^2)^e
  obtain ⟨hu,hlog,hpad⟩ := RecursionNode.precision_padding N₀ (hw.trans hw') he he'
  have hl : 3 ≤ L := by unfold L u; omega
  have hN : N₀ ≤ L^2 := (show N₀ ≤ L by unfold L u; omega).trans
    (by simpa using Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 1 ≤ 2))
  obtain ⟨h1000,hsize,_,hm,heL,_⟩ := internal_precision hu (hw.trans hw') he he' hlog
  obtain ⟨p,tree,_,_,_,run⟩ := build hu hw hw' he he' hlog hN
  have ht : Tree L (2*u+1) n W ((1:ℕ):ℝ) p := by simpa only [Nat.cast_one] using tree
  have hgood : usable L n W := (usable_iff ..).mpr ⟨by unfold L u; omega,hw,hw',hm⟩
  obtain ⟨lib,w,hwgt,hprice,hs⟩ := host_price (e:=e) hv (tariff L h1000 hN) ht hgood heL
    Nat.one_pos (by simpa only [Nat.cast_one] using hsize)
  have hn := radius_nonneg n W
  have hK : 0 ≤ scaling n W P (τ-2)*(L:ℝ)^r := by unfold scaling; positivity
  obtain ⟨_,_,_,_,⟨a,C,hC,hgood⟩,hc⟩ := run hK hwgt
    hprice hs
  have hp : (L:ℝ) ≤ 8000*((N₀+1:ℕ):ℝ)*Real.log (2*n/ε) := by
    apply hpad.trans
    have hge : 0 ≤ Real.log (2*n/ε) := by
      have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hw.trans hw'
      exact Real.log_nonneg ((le_div_iff₀ he).mpr (by linarith))
    apply mul_le_mul_of_nonneg_right _ hge
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) N₀]
  refine ⟨a,C,((hC.trans hc).trans (absorb hl hw hw' hv b e r)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp d) ?_),hgood⟩
  unfold weight
  positivity

end FourierSchur.TransformReduction

end
end

-- Small Uniform Chronology Park One
section

/-! # A controlled one-qubit gate with a readable matrix and exact phase -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

open Control (split_promote)

def whenClear (U : UnitaryOn 1) :=
  multiplex (flat 1 1) (fun t => if t 0 then LinearIsometryEquiv.refl ℂ (Space 1) else U)
def antiPair (e : Model.Layout n 1 p) (i : Fin p) (U : UnitaryOn 1) :=
  pairGate (promote e (bitLayout i)) (whenClear U)

theorem antiPair_split (e : Model.Layout n 1 p) (i : Fin p) (U : UnitaryOn 1)
    (ψ : Space n) (t : Bits p) :
    split e (run (antiPair e i U) ψ) t =
      if t i then split e ψ t else U (split e ψ t) := by
  let f := bitLayout i
  obtain ⟨⟨u,v⟩,ht⟩ := (Model.splitBits f).symm.surjective t
  change pack f u v = t at ht
  subst t
  have hv : pack f u v i = v 0 := by
    have h' := pack_left f u v 0
    rw [show f (.inl 0) = i from bitLayout_index i] at h'
    exact h'
  rw [antiPair,pairGate_run,hv,← split_promote,extend_block,whenClear,multiplex_block,split_promote]
  split_ifs <;> rfl

def parkOne (e : Model.Layout n 1 a) (U : UnitaryOn 1) :=
  antiPair (nest (flat n 3) e) (right a 3 0) U

theorem parkOne_split (e : Model.Layout n 1 a) (U : UnitaryOn 1)
    (ψ : Space (n+3)) (t : Bits 3) :
    split (flat n 3) (run (parkOne e U) ψ) t =
      if t 0 then split (flat n 3) ψ t else extend e U (split (flat n 3) ψ t) := by
  apply (split e).injective
  apply PiLp.ext
  intro v
  rw [← split_nest,parkOne,antiPair_split,
    show right a 3 0 = flat a 3 (.inr 0) from rfl,pack_right,split_nest]
  split
  · rfl
  · rw [extend_block]

theorem parkOne_run (e : Model.Layout n 1 a) (U : UnitaryOn 1) (s : Bool) (v : Space n) :
    run (parkOne e U) (skipSlot n s v) = skipSlot n s (if s then v else extend e U v) := by
  apply (split (flat n 3)).injective
  apply PiLp.ext
  intro t
  rw [parkOne_split,skipSlot,slot_block,slot_block]
  by_cases ht : t=skipper s
  · subst t
    rw [if_pos rfl,if_pos rfl]
    rfl
  · rw [if_neg ht,if_neg ht,map_zero,ite_self]

def parkGate : Gate n → Circuit (n+3)
  | ⟨1,_,_,e,U⟩ => parkOne e U
  | ⟨2,_,_,e,U⟩ => parkTwo e U
  | _ => []

theorem parkGate_run (g : Gate n) (h : quietGate g) (s : Bool) (v : Space n) :
    run (parkGate g) (skipSlot n s v) = skipSlot n s (if s then v else g.act v) := by
  rcases g with ⟨k,hk,a,e,U⟩
  rcases hk with rfl|rfl
  · exact parkOne_run e U s v
  · cases s
    · exact parkTwo_active e U v
    · exact parkTwo_skip e (U:=U) (h.resolve_left (by decide : ¬ (2:ℕ)=1)) v

theorem parkGate_fee (g : Gate n) : 1 ≤ (parkGate g).length ∧ (parkGate g).length ≤ 29 := by
  rcases g with ⟨k,hk,a,e,U⟩
  rcases hk with rfl|rfl
  · change 1 ≤ 1 ∧ 1 ≤ 29
    decide
  · change 1 ≤ 29 ∧ 29 ≤ 29
    decide

def parkCircuit (c : Circuit n) := c.flatMap parkGate

theorem parkCircuit_run (h : quiet c) (s : Bool) (v : Space n) :
    run (parkCircuit c) (skipSlot n s v) = skipSlot n s (if s then v else run c v) := by
  induction c generalizing v with
  | nil => cases s <;> rfl
  | cons g c ih =>
    have hg := h g (List.mem_cons_self ..)
    have hc : quiet c := fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [parkCircuit,List.flatMap_cons,run_append,parkGate_run g hg,← parkCircuit,ih hc]
    cases s <;> rfl

theorem parkCircuit_fee (c : Circuit n) :
    c.length ≤ (parkCircuit c).length ∧ (parkCircuit c).length ≤ 29*c.length := by
  induction c with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons g c ih =>
    rw [parkCircuit,List.flatMap_cons,List.length_append,← parkCircuit,List.length_cons,Nat.mul_succ]
    have := parkGate_fee g
    omega

end FourierSchur.SmallUniform

end
end

-- Transform Reduction Panel
section

/-! Gate bounds directly from the common pulse panel, with the
original Compiles ancilla and the installed error. No printed layer
statement or assumption on individual Fourier children is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.TransformReduction
open GateBounds (narrow GateTheorem)
open RecursionNode (Tree Deck Devices devices_at_precision internal_precision scaling
  from_adaptive scaleBits precision_padding)
open RecursionNodePrint (usable usable_iff)
open RowCircuitGenerator (tape restore tape_eq)
open RowHalvingPrint (decode)
open RowHalvingPaid (rank)
open InteractionLayerPrice (peak)
open Recursion (weight radius_nonneg)
open QueryPhysical (Library)
variable {V : Machine} {t : ℕ}

/-- The polynomial envelope is uniform in the input and in depth.
Every actual request is taken from its occurrence on the tape. -/
theorem panel_devices (ht : 2 ≤ t) :
    ∃ N : ℕ, ∀ {d n W A L : ℕ} {p : Deck} {lib : Library}, N ≤ L^2 →
      Tree L d n W (A:ℝ) p → usable L n W → (n:ℝ) ≤ Real.exp L →
      1000+64*((A:ℝ)+7*d) ≤ (L:ℝ) → Supply V lib t L (tape L d n W A) →
      ∀ q ∈ p.requests, Devices lib ((L^2)^rank 1 10 (4*t+51)) q.2 q.1 := by
  obtain ⟨B,_,sector⟩ := InteractionLayerPanel.sector
  refine ⟨⌈B⌉₊,?_⟩
  intro d n W A L p lib hN tree hu he hL hs q hq
  have hB : B ≤ ((L^2:ℕ):ℝ) := (Nat.le_ceil B).trans (Nat.cast_le.mpr hN)
  rw [← tape_eq tree hu] at hq
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
  obtain ⟨_,hd,_,_,hv,hε⟩ := tape_clock tree rfl hu he hL z hz
  obtain ⟨G,R,δ,hG,hi⟩ := hs z hz
  let a := decode z.1
  have h := sector (M:=a.change.cap) (D:=a.D) (w:=a.change.limit) (h:=a.z)
    hB hd hv ht hG hi
  have hl := ((usable_iff ..).mp hu).1
  have hg : G ≤ (L^2)^rank 1 10 (4*t+51) :=
    hG.trans (Nat.pow_le_pow_right (by positivity) (by unfold rank; omega))
  intro _
  exact InteractionLayerPrice.Paid.mono h le_rfl le_rfl
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hg) (le_max_of_le_left zero_le_one)) hε

theorem panel_gate_bounds {τ : ℝ} (hτ : Rank.omega < τ) (ht' : 2 ≤ t)
    (h : ∃ r N : ℕ, ∀ L : ℕ, 1000 ≤ L → N ≤ L → LocalRates V t L (τ-2) r) :
    GateTheorem Main.data τ := by
  obtain ⟨r,N,tariff⟩ := h
  obtain ⟨N₁,provide⟩ := panel_devices (V:=V) ht'
  let N₀ := N₁+N
  let e := rank 1 10 (4*t+51)
  obtain ⟨b,build⟩ := devices_at_precision
  have hv : 0 ≤ τ-2 := by linarith [Rank.two_le_omega]
  let d := b+2*e*(1+⌈τ-2⌉₊)+r+1
  apply from_adaptive (k:=N₀+1) (e:=d) hτ
  intro n W ε hw hw' he he'
  let u := scaleBits n ε + N₀
  let L := 2000*u
  let P := (L^2)^e
  obtain ⟨hu,hlog,hpad⟩ := RecursionNode.precision_padding N₀ (hw.trans hw') he he'
  have hl : 3 ≤ L := by unfold L u; omega
  have hN : N₀ ≤ L^2 := (show N₀ ≤ L by unfold L u; omega).trans
    (by simpa using Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 1 ≤ 2))
  obtain ⟨h1000,hsize,_,hm,heL,_⟩ := internal_precision hu (hw.trans hw') he he' hlog
  obtain ⟨p,tree,_,_,run⟩ := build hu hw hw' he he' hlog
  have ht : Tree L (2*u+1) n W ((1:ℕ):ℝ) p := by simpa only [Nat.cast_one] using tree
  have hvalid : usable L n W := (usable_iff ..).mpr ⟨by unfold L u; omega,hw,hw',hm⟩
  have hn₀ : N ≤ L := by unfold L u N₀; omega
  obtain ⟨lib,w,hwgt,hprice,hs⟩ := host_price (e:=e) hv (tariff L h1000 hn₀) ht hvalid heL
    Nat.one_pos (by simpa only [Nat.cast_one] using hsize)
  have hn := radius_nonneg n W
  have hK : 0 ≤ scaling n W P (τ-2)*(L:ℝ)^r := by unfold scaling; positivity
  have hd := provide ((Nat.le_add_right N₁ N).trans hN) ht hvalid heL
    (by simpa only [Nat.cast_one] using hsize) hs
  obtain ⟨a,C,hC,hgood⟩ := run (P:=P) hK hwgt hprice hd
  have hp : (L:ℝ) ≤ 8000*((N₀+1:ℕ):ℝ)*Real.log (2*n/ε) := by
    apply hpad.trans
    have hge : 0 ≤ Real.log (2*n/ε) := by
      have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hw.trans hw'
      exact Real.log_nonneg ((le_div_iff₀ he).mpr (by linarith))
    apply mul_le_mul_of_nonneg_right _ hge
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) N₀]
  refine ⟨a,C,(hC.trans (absorb hl hw hw' hv b e r)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp d) ?_),hgood⟩
  unfold weight
  positivity

end FourierSchur.TransformReduction

end
end

-- Transform Reduction Realized
section

/-! A single choice of layer circuits across all precision levels,
child error profiles, local node calls and recursive occurrences. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.TransformReduction
open RecursionNode
open RowHalvingPrint (Token decode)
open InteractionLayerNext (Layer61)
open QueryPhysical (Library)
open GateBounds (narrow)
open Local (tokens count box ledger rate)
open Recursion (Node radius segmentSize)
open RowHalvingScale (Bounded)
open InteractionLayerNext (Rows52)
open RowCircuitGenerator (Ticket tape restore)
open Recursion (weight)

theorem realized (V : Machine) {t : ℕ} (ht : 2 ≤ t) :
    ∃ (N₀ e : ℕ) (T : Machine),
    EffectiveLibraryBits.Fast (fun q => (T q).1) ∧
    (∀ q, (T q).1 = InteractionLayerNext.reqM q * InteractionLayerNext.reqN q ^ e) ∧
    Layer61 V T t N₀ e ∧ Rows52 V T t N₀ e ∧
    (∀ (F : ℝ) (E : ℕ),
    ∃ c : ℕ, ∀ a : ℝ, 0 < a →
    let A := ⌈a⌉₊
    let b := degree c e E
    ∀ {n L m W : ℕ} {ε : ℝ}, 1 ≤ W → W ≤ m → m ≤ n →
    0 < ε → ε ≤ 1/10 → Real.log (2*n/ε) ≤ L →
    1000+64*(A:ℝ) ≤ L → N₀ ≤ L^2 → F ≤ L →
    let B := (L:ℝ)^b
    F*(L:ℝ)^E ≤ B ∧ B ≤ Real.exp ((b:ℝ)*L) ∧
    ∀ {lib : Library}, (∀ x ∈ tokens L m W A, ready V lib t (L^2) (decode x)) →
    ∃ (ts : Token → List ℕ) (D : Node m W B),
      Resources V T lib L m W A e ts c b ∧
      List.ofFn D.d = copies 22 (capacities L m W) ∧
      List.ofFn D.a = copies 22 ((tokens L m W A).flatMap (ledger ts)) ∧
      ∀ (g : ℕ → ℕ → ℝ) (η : ℕ × ℕ → ℝ), ChildSupply L m W A g η →
        (narrow Main.data m W).both
          (m*(L:ℝ)^c + 22*((tokens L m W A).map (fun x => ((box T L x).length:ℝ))).sum +
            22*invoice g (fourierChildren L m W)) (Real.exp (-a*L)) ∧
        ∀ X p : ℝ, Weighted lib (devicePrice (segmentSize (radius m W) X) B p g) →
          (narrow Main.data m W).both (D.work p X + D.children X g) (Real.exp (-a*L))) ∧
    ∃ b : ℕ, ∀ {u n W : ℕ} {ε : ℝ}, 2 ≤ u → 1 ≤ W → W ≤ n → 0 < ε → ε ≤ 1/10 →
    Real.log (2*n/ε) ≤ u →
    let L := 2000*u
    N₀ ≤ L^2 →
    let zs := tape L (2*u+1) n W 1
    let P := (L^2)^e
    ∃ p : Deck, Tree L (2*u+1) n W 1 p ∧ zs.map (restore L) = p.requests ∧
      volume p.requests ≤ 2*L^6*n ∧
      (∀ v : ℝ, 0 ≤ v → (p.requests.map (basisArithmetic v)).sum ≤
        2*(L:ℝ)^6 * weight v n W) ∧
      ∀ {lib : Library} {w : ℕ → ℝ} {K : ℝ}, 0 ≤ K → Weighted lib w →
      (∀ a : ℕ, (a:ℝ) ≤ radius n W * P → w a ≤ (a:ℝ)^2*K) →
      Supply V lib t L zs →
      ∃ ts : Ticket → List ℕ, Record V T lib L e zs ts ∧
        Bounded (volume p.requests * P) (radius n W * P) (zs.flatMap (worklist ts)) ∧
        ((zs.map (lengthAt T L)).sum:ℝ) ≤ volume p.requests * ((P:ℝ)*(1+K)) ∧
        (narrow Main.data n W).both (p.fee (paid T L)) ε ∧
        p.fee (paid T L) ≤ n*(L:ℝ)^b*(1+P*(1+K)) := by
  obtain ⟨N₀,e,T,hw,hb,h,h'⟩ := InteractionLayerVoucher.binary_width V ht
  exact ⟨N₀,e,T,hw,hb,h,h',proposition_3_2 h,direct h⟩

end FourierSchur.TransformReduction

end
end

-- Small Uniform Chronology Park Matrix
section

/-! # Computing controlled entries from the matrix digits of a single-qubit gate -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

open Toffoli (perm cx)
open TMPlaceCore (cat fast_unsigned)
open TMAdjointGate (Entry)
variable {α : Type} [Data α]

structure ParkTables where
  E : Ix → Numerators 1
  C : Ix → Numerators 2
  V : Ix → Numerators 2
  B : Ix → Numerators 2
  fe : Fast E
  fc : Fast C
  fv : Fast V
  fb : Fast B
  ae : ∀ q, Accurate (LinearIsometryEquiv.refl ℂ (Space 1)) (E q) q.val
  ac : ∀ q, Accurate (perm cx) (C q) q.val
  av : ∀ q, Accurate rootX (V q) q.val
  ab : ∀ q, Accurate rootXBack (B q) q.val

theorem parkTables : Nonempty ParkTables := by
  have he : Printed (LinearIsometryEquiv.refl ℂ (Space 1)) := by
    have hi : perm (Equiv.refl (Bits 1)) = LinearIsometryEquiv.refl ℂ (Space 1) := by
      ext x i
      rfl
    rw [← hi]
    exact print_perm _
  obtain ⟨E,hE,aE⟩ := he
  obtain ⟨C,hC,aC⟩ := print_perm cx
  obtain ⟨V,hV,aV⟩ := print_rootX
  obtain ⟨B,hB,aB⟩ := print_rootXBack
  exact ⟨⟨E,C,V,B,hE,hC,hV,hB,aE,aC,aV,aB⟩⟩

def parkMatrix (A E : Numerators 1) : Numerators 2 := fun i j =>
  let u := Model.splitBits (flat 1 1) i
  let v := Model.splitBits (flat 1 1) j
  if u.1 = v.1 then (if u.1 0 then E u.2 v.2 else A u.2 v.2) else (0,0)

theorem parkMatrix_fast {A E : α → Numerators 1} (ha : Fast A) (he : Fast E) :
    Fast (fun q => parkMatrix (A q) (E q)) := by
  apply TMMatrix.assemble
  intro i j
  unfold parkMatrix
  dsimp only
  split_ifs
  · exact TMMatrix.coordinate E he _ _
  · exact TMMatrix.coordinate A ha _ _
  · exact fast_const _

theorem park_entry (U : UnitaryOn 1) (t s x y : Bits 1) :
    entry 2 (whenClear U) (pack (flat 1 1) t x) (pack (flat 1 1) s y) =
    if t=s then (if t 0 then entry 1 (LinearIsometryEquiv.refl ℂ (Space 1)) x y else entry 1 U x y)
    else 0 := by
  change whenClear U (ket (pack (flat 1 1) s y)) (pack (flat 1 1) t x) = _
  rw [← Control.split_pack,whenClear,multiplex_block,GridFlagAux.split_ket]
  by_cases h : t = s
  · rw [if_pos h,if_pos h]
    split <;> rfl
  · rw [if_neg h,if_neg h,map_zero]
    rfl

theorem parkMatrix_acc {A E : Numerators 1} {U : UnitaryOn 1}
    (ha : Accurate U A p) (he : Accurate (LinearIsometryEquiv.refl ℂ (Space 1)) E p) :
    Accurate (whenClear U) (parkMatrix A E) p := by
  intro i j
  obtain ⟨t,x,rfl⟩ := GridFlagAux.pack_surj (flat 1 1) i
  obtain ⟨s,y,rfl⟩ := GridFlagAux.pack_surj (flat 1 1) j
  rw [park_entry]
  simp only [parkMatrix,Control.pack,Equiv.apply_symm_apply]
  split_ifs
  · exact he x y
  · exact ha x y
  · simp [AccurateReal]

end FourierSchur.SmallUniform

end
end

-- Transform Reduction Installation
section

/-! A dimension tariff suffices. Restrict each physical library to
the dimensions actually used in the slot and its adjoint. This yields
the integer quadratic rate required by the panel, including rounding.
No circuit, error or work-register bound is replaced. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.TransformReduction
open QueryPhysical (Library Billed Proposition71)
open QueryPulseThreshold (threshold)
open RecursionNode (Weighted charges range_charge range_billed onRange dial digitalTolerance)
open InteractionLayerNext (Slot Installed)
open OriginalAlphabet
variable {V : Machine} {t L M D G K j r : ℕ} {lib : Library} {v δ H : ℝ}

/-- Both the general physical compilation and the fixed printable
slot carry the exact constants of the original physical interface. -/
def DigitalSupply (V : Machine) (t L : ℕ) (v : ℝ) (r : ℕ) : Prop :=
  threshold (1+4+6) 1 10 ≤ L^2 ∧
  ∀ M D : ℕ, 0 < M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 →
    (D:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) →
    ∃ (lib : Library) (G : ℕ) (δ : ℝ),
      G ≤ (L^2)^t ∧ 0 ≤ δ ∧ δ ≤ digitalTolerance L ∧
      Weighted lib (charges v ((L:ℝ)^r)) ∧
      Proposition71 lib (dial L) M D D G δ ∧
      ∀ K j, 0 < K → K ≤ M → 0 < j → j ≤ D →
        Slot (V (Nat.pair (GridPrinter.Request.key (0,0,K,D,L^2-1)) j)) lib
          (dial L) K j D G δ

def raised (t r : ℕ) (v : ℝ) := 2*t*⌈v⌉₊ + r + 1

theorem rate_ceiling (hL : 2 ≤ L) (hH : 1 ≤ H)
    (hv : 0 ≤ v) (hG : G ≤ (L^2)^t) (r : ℕ) :
    (⌈(H*G)^v * (L:ℝ)^r⌉₊:ℝ) ≤ H^v * (L:ℝ)^raised t r v := by
  let d := 2*t*⌈v⌉₊
  have h₂ : (2:ℝ) ≤ L := by exact_mod_cast hL
  have h₁ : (1:ℝ) ≤ L := by linarith
  have hG' : (G:ℝ) ≤ (L:ℝ)^(2*t) := by
    rw [pow_mul]
    exact_mod_cast hG
  have hp : (G:ℝ)^v ≤ (L:ℝ)^d := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hG' hv).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ h₁) (Nat.le_ceil v)).trans_eq ?_
    rw [Real.rpow_natCast,← pow_mul]
  have hi := Real.one_le_rpow hH hv
  have hh : 1 ≤ H^v * (L:ℝ)^(d+r) :=
    one_le_mul_of_one_le_of_one_le hi (one_le_pow₀ h₁)
  have hm : (H*G)^v*(L:ℝ)^r ≤ H^v*(L:ℝ)^(d+r) := by
    rw [Real.mul_rpow (by positivity) (by positivity),pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by positivity))
      (zero_le_one.trans hi)
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (H*G)^v*(L:ℝ)^r)).le.trans ?_
  change _ ≤ H^v * (L:ℝ)^(d+r+1)
  rw [pow_succ,← mul_assoc]
  linarith only [hm,hh,mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hh)]

theorem install_by_dimension (hL : 2 ≤ L) (hv : 0 ≤ v)
    (h : DigitalSupply V t L v r) :
    LocalRates V t L v (raised t r v) := by
  intro M D hM hm harea he
  obtain ⟨lib,G,δ,hG,hδ,hε,hp,compile,slot⟩ := h.2 M D hM hm harea he
  let H := max 1 ((M:ℝ)/D)
  let lib' := onRange (H*G) lib
  have hK {k : ℕ} (hk : k ≤ M) : max 1 ((k:ℝ)/D)*G ≤ H*G :=
    mul_le_mul_of_nonneg_right (max_le_max le_rfl
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (Nat.cast_nonneg _)))
      (Nat.cast_nonneg _)
  refine ⟨lib',G,⌈(H*G)^v * (L:ℝ)^r⌉₊,δ,hG,
    rate_ceiling hL (le_max_left ..) hv hG r,h.1,hε,?_,?_⟩
  · intro d hd hd'
    refine ⟨?_,range_charge hv (by positivity) hp,hδ,hM,hd,hd'⟩
    intro K j hk hk' hj hj'
    obtain ⟨a,ha,c,g,hg,l,hq,hb,hbilled,hact⟩ := compile K j hk hk' hj (hj'.trans hd')
    exact ⟨a,ha,c,g,hg,l,hq,hb,
      range_billed hbilled (fun b h => (hb b h).trans (hK hk')),hact⟩
  · intro K j hk hk' hj hj'
    obtain ⟨hw,⟨g,hg,l,hf,hr,hl,hb⟩,hact⟩ := slot K j hk hk' hj hj'
    have bound : ∀ b ∈ l, (b:ℝ) ≤ H*G := fun b h => (hb b h).trans (hK hk')
    exact ⟨hw,⟨g,hg,l,range_billed hf bound,range_billed hr bound,hl,hb⟩,hact⟩

open GateBounds (GateTheorem)

theorem panel_by_dimension {τ : ℝ} (hτ : Rank.omega < τ) (ht : 2 ≤ t)
    (h : ∃ r N : ℕ, ∀ L : ℕ, 1000 ≤ L → N ≤ L → DigitalSupply V t L (τ-2) r) :
    GateTheorem Main.data τ := by
  obtain ⟨r,N,provide⟩ := h
  have hp : 0 ≤ τ-2 := by linarith [Rank.two_le_omega]
  exact panel_gate_bounds (V:=V) hτ ht ⟨raised t r (τ-2),N,fun L hl hN =>
    install_by_dimension (by omega) hp (provide L hl hN)⟩

end FourierSchur.TransformReduction

end
end

-- Small Uniform Chronology Park Tape
section

/-! # Binary stream for each seven-gate conditional exchange -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

open Toffoli (perm cx)
open TMPlaceCore (cat fast_unsigned)
open TMAdjointGate (Entry)
variable {α : Type} [Data α]

def parkTape (T : ParkTables) (p : Ix) (i j f : ℕ) :=
  recordTwo i j (T.C p) ++
  (recordTwo j i (T.V p) ++ recordTwo f j (T.C p) ++ recordTwo j i (T.B p) ++
    recordTwo f j (T.C p) ++ recordTwo f i (T.V p)) ++
  recordTwo i j (T.C p)

theorem parkTape_fast {i j f : α → ℕ} {r : α → Ix} (T : ParkTables)
    (hp : Fast r) (hi : Fast i) (hj : Fast j) (hf : Fast f) :
    Fast (fun q => parkTape T (r q) (i q) (j q) (f q)) := by
  have h₁ := fast_recordTwo hi hj (T.fc.comp hp)
  have h₂ := fast_recordTwo hj hi (T.fv.comp hp)
  have h₃ := fast_recordTwo hf hj (T.fc.comp hp)
  have h₄ := fast_recordTwo hj hi (T.fb.comp hp)
  have h₅ := fast_recordTwo hf hi (T.fv.comp hp)
  exact cat (cat h₁ (cat (cat (cat (cat h₂ h₃) h₄) h₃) h₅)) h₁

theorem parkTape_run (T : ParkTables) (r : Ix) (i j f : Fin n)
    (hij : i ≠ j) (hfi : f ≠ i) (hfj : f ≠ j) :
    Stream r.val (parked i j f hij hfi hfj) (parkTape T r i.val j.val f.val) := by
  have h₁ := Stream.single (describe_two i j hij _ _ (T.ac r))
  have h₂ := Stream.single (describe_two j i hij.symm _ _ (T.av r))
  have h₃ := Stream.single (describe_two f j hfj _ _ (T.ac r))
  have h₄ := Stream.single (describe_two j i hij.symm _ _ (T.ab r))
  have h₅ := Stream.single (describe_two f i hfi _ _ (T.av r))
  exact (h₁.append ((((h₂.append h₃).append h₄).append h₃).append h₅)).append h₁

theorem pair_tape (e : Model.Layout n 2 a) (U : UnitaryOn 2) (A : Numerators 2)
    (h : Accurate U A p) :
    Stream p (pairGate e U) (recordTwo (e (.inl 0)).val (e (.inl 1)).val A) := by
  let g : Gate n := ⟨2,.inr rfl,a,e,U⟩
  refine Stream.single (g:=g) ⟨A,h,?_⟩
  have h₀ : TMParse.wire g 0 = (e (.inl 0)).val := rfl
  have h₁ : TMParse.wire g 1 = (e (.inl 1)).val := rfl
  rw [TMMatrix.record_eq g A,TMParse.two_heading g rfl,h₀,h₁]
  rfl

def parkTwoTape (T : ParkTables) (r : Ix) (n i j : ℕ) (A : Numerators 2) :=
  parkTape T r i (n+1) n ++ parkTape T r j (n+2) n ++ recordTwo i j A ++
    parkTape T r j (n+2) n ++ parkTape T r i (n+1) n

theorem parkTwoTape_run (T : ParkTables) (r : Ix) (e : Model.Layout n 2 a)
    (U : UnitaryOn 2) (A : Numerators 2) (h : Accurate U A r.val) :
    Stream r.val (parkTwo e U) (parkTwoTape T r n (e (.inl 0)).val (e (.inl 1)).val A) := by
  have hi (i : Fin n) (j : Fin 3) (hj : j ≠ 0) : Stream r.val (parkedAt i j hj)
      (parkTape T r i.val (n+j.val) n) :=
    parkTape_run T r (left n 3 i) (right n 3 j) (skipWire n) _ _ _
  have h₁ := hi (e (.inl 0)) 1 (by decide)
  have h₂ := hi (e (.inl 1)) 2 (by decide)
  have hc := pair_tape (nest (flat n 3) e) U A h
  exact ((((h₁.append h₂).append hc).append h₂).append h₁)

theorem parkOneTape_run (T : ParkTables) (r : Ix) (e : Model.Layout n 1 a)
    (U : UnitaryOn 1) (A : Numerators 1) (h : Accurate U A r.val) :
    Stream r.val (parkOne e U) (recordTwo (e (.inl 0)).val n (parkMatrix A (T.E r))) := by
  let l := nest (flat n 3) e
  let i := right a 3 0
  have hc := pair_tape (promote l (bitLayout i)) (whenClear U) _ (parkMatrix_acc h (T.ae r))
  have he : (promote l (bitLayout i) (.inl 1)).val = n := by
    change (l (.inr (bitLayout i (.inl 0)))).val = _
    rw [bitLayout_index,show i = flat a 3 (.inr 0) from rfl]
    simp [l,nest,flat]
  rw [he] at hc
  exact hc

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Park Print
section

/-! # From any uniform gate stream to a uniform conditional stream -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

open Toffoli (perm cx)
open TMPlaceCore (cat fast_unsigned)
open TMAdjointGate (Entry)
variable {α : Type} [Data α]

open TMAdjointGate (large fast_raw fast_one fast_two)
open SKInput (Slot)
open TMList (Rows)
open Polynomial (X eval_X)

abbrev ParkEntry := (ℕ × Ix) × Entry
def encodePark (T : ParkTables) (z : ParkEntry) :=
  let a := TMParse.wire z.2.g 0
  let b := TMParse.wire z.2.g 1
  if large z.2 then parkTwoTape T z.1.2 z.1.1 a b (TMAdjointGate.two z.2)
  else recordTwo a z.1.1 (parkMatrix (TMAdjointGate.one z.2) (T.E z.1.2))

theorem encodePark_fast (T : ParkTables) : Fast (encodePark T) := by
  have h := fast_id (α:=ParkEntry)
  have hn := h.fst.fst
  have hp := h.fst.snd
  have hi := fast_raw.comp h.snd
  have ha := hi.snd.fst
  have hb := hi.snd.snd.fst
  have h₁ := parkTape_fast T hp ha (nplus hn (fast_const 1)) hn
  have h₂ := parkTape_fast T hp hb (nplus hn (fast_const 2)) hn
  have hc := fast_recordTwo ha hb (TMAdjointGate.fast_two.comp h.snd)
  have hm := parkMatrix_fast (TMAdjointGate.fast_one.comp h.snd) (T.fe.comp hp)
  exact hi.fst.branch (cat (cat (cat (cat h₁ h₂) hc) h₂) h₁) (fast_recordTwo ha hn hm)

theorem encodePark_stream (T : ParkTables) (r : Ix) (g : Gate n) (A : Numerators g.active)
    (h : Accurate g.U A r.val) :
    Stream r.val (parkGate g) (encodePark T ((n,r),⟨n,g,A⟩)) := by
  rcases g with ⟨k,hk,a,e,U⟩
  rcases hk with rfl|rfl
  · exact parkOneTape_run T r e U A h
  · exact parkTwoTape_run T r e U A h

def parkOutput (T : ParkTables) (z : (ℕ × Rows Entry) × Ix) :=
  unsigned (z.1.1+3) ++ z.1.2.vals.flatMap (fun s => encodePark T ((z.1.1,z.2),s))

theorem parkOutput_fast (T : ParkTables) : Fast (parkOutput T) := by
  have h := fast_id (α:=(ℕ × Rows Entry) × Ix)
  have he := TMList.fast_emit (α:=ℕ × Ix) (β:=Entry) (g:=encodePark T) (encodePark_fast T)
  have hd := he.comp ((h.fst.fst.pair h.snd).pair h.fst.snd)
  have hg := cat (fast_unsigned.comp (nplus h.fst.fst (fast_const 3))) hd
  exact hg

theorem park_stream (T : ParkTables) (L : List (Slot n)) (p : ℕ) :
    Stream p (parkCircuit (L.map Slot.g))
      ((TMAdjoint.rows L p).2.vals.flatMap (fun s => encodePark T ((n,⟨p⟩),s))) := by
  induction L with
  | nil => exact Stream.empty _ _
  | cons s l ih =>
    exact Stream.append (encodePark_stream T ⟨p⟩ s.g (s.read p) (s.acc p)) ih

variable {w : ℕ → ℕ} {C : ∀ i, Circuit (w i)}
theorem parkCircuit_print (h : Uniform parameters w C) :
    Uniform parameters (fun q => w q+3) (fun q => parkCircuit (C q)) := by
  obtain ⟨T⟩ := parkTables
  obtain ⟨L,hL,hw⟩ := SKInput.input C h
  have hi := TMParse.split_writes (N:=fun t : ℕ × ℕ => w t.1)
    (fun t => L t.1) Prod.snd hw
  have ht : Writes (charge parameters C) (query parameters)
      (fun i => code (TMAdjoint.rows (L i.1) i.2)) :=
    TMList.writes_congr hi (fun i => TMAdjoint.code_rows _ _)
  have hp := (fast_id (α:=Ix × Ix)).snd.apply (u:=SmallEraseTM.input) (parse C)
  let z := fun q : ℕ × ℕ => (TMAdjoint.rows (L q.1) q.2,Ix.mk q.2)
  have hy := (parkOutput_fast T).apply (u:=z) (EffectiveLibraryInteger.tuple ht hp)
  apply (uniform_iff parameters _).mpr
  refine ⟨fun q => parkOutput T (z q),hy.reindex id X ?_,?_⟩
  · intro t
    have := (parkCircuit_fee (C t.1)).1
    simp only [eval_X,id,charge]
    omega
  · intro t
    obtain ⟨ts,hr,he⟩ := park_stream T (L t.1) t.2
    rw [hL] at hr
    exact ⟨ts,hr,congrArg (fun x => unsigned (w t.1+3) ++ x) he⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Quiet
section

/-! # The zero-vector condition is invariant under composition, placement and inversion -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

open SmallCycleControl (bits registers wires)
open SmallLayer (before after)
open BinaryQFT (pair localGate switchWires)
open SchurControl (carry)
variable {r : ℕ} {g : Gate n}

theorem quiet_nil : quiet ([] : Circuit n) := by
  intro g hg
  cases hg

theorem quiet_cons (hg : quietGate g) (hc : quiet c) : quiet (g::c) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact hg
  · exact hc _ ha

theorem quiet_single (hg : quietGate g) : quiet [g] := quiet_cons hg quiet_nil

theorem quiet_cat (hc : quiet c) (hd : quiet d) : quiet (c++d) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (hc _) (hd _)

theorem quiet_dagger (hc : quiet c) : quiet (dagger c) := by
  intro g hg
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  rcases hc u (List.mem_reverse.mp hu) with hi|hi
  · exact Or.inl hi
  · apply Or.inr
    exact u.U.symm_apply_eq.mpr hi.symm

theorem quiet_place (e : Model.Layout N n a) (hc : quiet c) : quiet (place e c) := by
  intro g hg
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  exact hc u hu

theorem quiet_carry (t : ℕ) (hc : quiet c) : quiet (carry t c) := quiet_place _ hc
theorem quiet_widen (h : n≤N) (hc : quiet c) : quiet (widen h c) := quiet_place _ hc

theorem quiet_rows {α : Type} {f : α → Circuit n} (l : List α) (hf : ∀ a, quiet (f a)) :
    quiet (l.flatMap f) := by
  intro g hg
  obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hg
  exact hf u g hu

theorem quiet_ite {A : Prop} [Decidable A] (hc : quiet c) (hd : quiet d) :
    quiet (if A then c else d) := by
  split <;> assumption

theorem quiet_one (h : g.active = 1) : quiet [g] := quiet_single (Or.inl h)
theorem quiet_not (i : Fin n) : quiet [bitNot i] := quiet_one rfl

theorem fixed_cx : Toffoli.perm Toffoli.cx (ket (zeros 2)) = ket (zeros 2) := by
  change Toffoli.perm Toffoli.cx (Toffoli.basis (zeros 2)) = Toffoli.basis (zeros 2)
  rw [Toffoli.perm_basis]
  rfl

theorem quiet_cnot (i j : Fin n) (h : i ≠ j) : quiet [controlNot i j h] :=
  quiet_single (Or.inr fixed_cx)

theorem fixed_root : rootX (ket (zeros 2)) = ket (zeros 2) := by
  rw [rootX_eq,fixed_cx,← add_smul,Toffoli.coeff_add,one_smul]
theorem fixed_root_back : rootXBack (ket (zeros 2)) = ket (zeros 2) := by
  rw [rootXBack_eq,fixed_cx,← add_smul,add_comm,Toffoli.coeff_add,one_smul]

theorem quiet_triple (i j f : Fin n) (hij : i ≠ j) (hif : i ≠ f) (hjf : j ≠ f) :
    quiet (triple i j f hij hif hjf) :=
  quiet_cons (Or.inr fixed_root) (quiet_cons (Or.inr fixed_cx)
    (quiet_cons (Or.inr fixed_root_back) (quiet_cons (Or.inr fixed_cx)
      (quiet_single (Or.inr fixed_root)))))

theorem fixed_switch : BinaryQFT.switch (ket (zeros 2)) = ket (zeros 2) := by
  apply PiLp.ext
  intro x
  rw [BinaryQFT.switch_at]
  have he : x ∘ Equiv.swap 0 1 = zeros 2 ↔ x = zeros 2 := by
    constructor
    · intro h
      funext i
      simpa only [Function.comp_apply,Equiv.swap_apply_self,zeros] using congrFun h (Equiv.swap 0 1 i)
    · rintro rfl
      rfl
  simp [ket,PiLp.single_apply,he]

theorem quiet_switch (i j : Fin n) : quiet (switchWires i j) := by
  unfold switchWires
  split
  · exact quiet_nil
  · exact quiet_single (Or.inr fixed_switch)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Quiet Base
section

/-! # The reversible compiler, bridges, and both external record codecs satisfy the routing condition -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

open SmallCycleControl (bits registers wires)
open SmallLayer (before after)
open BinaryQFT (pair localGate switchWires)
open SchurControl (carry)
variable {r : ℕ} {g : Gate n}

theorem quiet_pull (t n j : ℕ) (h : j≤n) : quiet (pull t n j h) := by
  induction j with
  | zero => exact quiet_nil
  | succ j ih =>
    rw [pull]
    exact quiet_cat (ih _) (quiet_switch _ _)

theorem quiet_shift (t n : ℕ) : quiet (shift t n) := quiet_pull t n n le_rfl
theorem quiet_drop (k : ℕ) : quiet (drop k) := quiet_shift _ _
theorem quiet_bridge (h : n+m≤N) {F G : Circuit N} (hf : quiet F) (hg : quiet G) :
    quiet (frontBridge h F G) :=
  quiet_cat (quiet_cat hf (quiet_dagger (quiet_place _ hg))) (quiet_widen _ (quiet_shift _ _))

theorem quiet_tap (s : Tap n) : quiet (tapGate s) :=
  quiet_ite (quiet_ite (quiet_not _) (quiet_cat (quiet_not _) (quiet_not _)))
    (quiet_cat (quiet_ite (quiet_cnot _ _ _) (quiet_triple _ _ _ _ _ _)) (quiet_not _))

theorem quiet_plan (r : TracePlan m n) : quiet (emitPlan r) := by
  have ha : quiet (ahead r.cmds) := quiet_rows _ quiet_tap
  have hh : quiet (sendBits r.send) := quiet_rows _ (fun _ => quiet_cnot _ _ _)
  exact quiet_cat (quiet_cat ha hh) (quiet_dagger ha)

theorem quiet_window {s c : ℕ} {R : ℕ → Step} {O : ℕ → ℕ}
    (h : Windows N a n b s c t) (hr : Live n t R)
    (ho : Accepts (n+t) s O) : quiet (windowEmit h hr ho) := quiet_plan _

theorem quiet_wireBridge (r : WireRule n m t) (s : WireRule m n t)
    (hn : 0<n) (hm : 0<m) (hw : n+m+t<N) :
    quiet (wireBridge r s hn hm hw) :=
  quiet_bridge _ (quiet_plan _) (quiet_plan _)

theorem quiet_inputCodec (hk : 2≤k) (h : k≤n) : quiet (inputCodec hk h) :=
  quiet_wireBridge _ _ _ _ _
theorem quiet_labelCodec (hk : 2≤k) (h : k≤n) : quiet (labelCodec hk h) :=
  quiet_wireBridge _ _ _ _ _
theorem quiet_peelGate (hn : 0<n) (h : k≤n) : quiet (peelGate hn h) :=
  quiet_wireBridge _ _ _ _ _
theorem quiet_unpeel (q j : ℕ) : quiet (unpeel q j) :=
  quiet_widen _ (quiet_carry _ (quiet_dagger (quiet_peelGate _ _)))
theorem quiet_peel (q : ℕ) : quiet (peel q) :=
  quiet_dagger (quiet_rows _ (quiet_unpeel q))

theorem quiet_range {U : ℕ → Circuit n} (h : ∀ i, quiet (U i)) (k : ℕ) :
    quiet (rowRange U k) := quiet_rows _ h

theorem quiet_packet (hk : 2≤k) (h : k≤n) (q : ℕ) (hq : quiet (generatedQFT q)) :
    quiet (packetQFT hk h q) :=
  quiet_cat (quiet_cat (quiet_cat (quiet_widen _ (quiet_inputCodec hk h))
    (quiet_widen _ (quiet_peel q))) (quiet_widen _ hq))
    (quiet_widen _ (quiet_dagger (quiet_labelCodec hk h)))

end FourierSchur.SmallUniform

end
end

-- Row Recursion Print Route
section

/-! Put the computed overflow bit on the physical control of the three-wire
parking circuit. The other two wires are zero and can be used by the guard. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.RowRecursionPrint
open Model Model.Generation EffectiveLibraryBits A2TM Control ShuffleLift
open SmallUniform SmallEraseTM
open NandCompiler (ket join left right join_left join_right bits_ext)
open BinaryQFT (switchWires switch)
open scoped Classical

variable {n N : ℕ}
def first (h : n < N) : Fin (N+3) := ⟨n,by omega⟩
def dest (N : ℕ) : Fin (N+3) := ⟨N,by omega⟩
def route (h : n < N) : Circuit (N+3) := switchWires (first h) (dest N)

theorem apart (h : n < N) : first h ≠ dest N :=
  fun e => h.ne (congrArg Fin.val e)

theorem route_length (h : n < N) : (route h).length = 1 := by
  rw [route,switchWires,dif_neg (apart h)]
  rfl

theorem route_print {u v : ℕ → ℕ} (hu : Fast u) (hv : Fast v)
    (h : ∀ q, u q < v q) :
    Uniform parameters (fun q => v q + 3) (fun q => route (h q)) := by
  simp only [route,switchWires,dif_neg (apart _)]
  exact uniform_two switch (print_perm Reach.flipTwo) (nplus hv (fast_const 3))
    (i:=fun q => first (h q)) (j:=fun q => dest (v q)) hu hv (fun q => apart (h q))

theorem route_run (h : n < N) (f : Bool) (y : Bits n) :
    run (route h) (ReachPad (show n+1 ≤ N+3 by omega)
      (slot (flat n 1) (fun _ => f) (ket y))) =
      skipSlot N f (ReachPad h.le (ket y)) := by
  rw [route,slot_ket,ReachPad_ket,switch_basis,ReachPad_ket,skipSlot_ket]
  apply congrArg ket
  let p := first h
  let q := dest N
  change (fun i : Fin (N+3) => if hi : i.val < n+1 then
    join y (fun _ : Fin 1 => f) ⟨i,hi⟩ else false) ∘ Equiv.swap p q =
      join (fun i : Fin N => if hi : i.val < n then y ⟨i,hi⟩ else false) (skipper f)
  apply bits_ext
  · intro i
    rw [join_left,Function.comp_apply]
    by_cases hp : i.val = n
    · have hy : left N 3 i = p := Fin.ext hp
      rw [hy,Equiv.swap_apply_left,dif_neg (show ¬ q.val < n+1 by
        change ¬ N < n+1; omega),dif_neg (by omega)]
    · have e₁ : left N 3 i ≠ p := fun he => hp (congrArg Fin.val he)
      have e₂ : left N 3 i ≠ q := fun he => i.isLt.ne (congrArg Fin.val he)
      rw [Equiv.swap_apply_of_ne_of_ne e₁ e₂]
      change (if hi : i.val < n+1 then
        join y (fun _ : Fin 1 => f) ⟨i.val,hi⟩ else false) = _
      by_cases hi : i.val < n
      · rw [dif_pos (by omega),dif_pos hi]
        exact join_left y _ ⟨i.val,hi⟩
      · rw [dif_neg (by omega),dif_neg hi]
  · intro i
    rw [join_right,Function.comp_apply,skipper]
    by_cases hi : i = 0
    · rw [if_pos hi,hi,show right N 3 0 = q from rfl,Equiv.swap_apply_right,
        dif_pos (show p.val < n+1 by exact Nat.lt_succ_self _)]
      exact join_right y (fun _ : Fin 1 => f) 0
    · have e₁ : right N 3 i ≠ p := by
        intro he
        have : N+i.val=n := congrArg Fin.val he
        omega
      have e₂ : right N 3 i ≠ q := by
        intro he
        have : N+i.val=N := congrArg Fin.val he
        omega
      rw [if_neg hi,Equiv.swap_apply_of_ne_of_ne e₁ e₂,
        dif_neg (show ¬(right N 3 i).val < n+1 by change ¬N+i.val < n+1; omega)]

end FourierSchur.RowRecursionPrint

end
end

-- Small Uniform Chronology Quiet Phase
section

/-! # The phase gates, binary Fourier rows, erasure step and real rotations preserve routing -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

open SmallCycleControl (bits registers wires)
open SmallLayer (before after)
open BinaryQFT (pair localGate switchWires)
open SchurControl (carry)
variable {r : ℕ} {g : Gate n}

open BinaryQFT (diag hGate phaseRow compile tail upper)
theorem quiet_diag {φ : Bits 2 → ℝ} (h : φ (zeros 2)=0) :
    diag φ (ket (zeros 2)) = ket (zeros 2) := by
  apply PiLp.ext
  intro x
  change Complex.exp (φ x * Complex.I) * ket (zeros 2) x = _
  by_cases hx : x=zeros 2
  · subst x
    simp [h]
  · simp [ket,hx]

theorem quiet_sign (i j : Fin n) (h : i ≠ j) : quiet [pairedSign i j h] :=
  quiet_single (Or.inr (quiet_diag (φ:=signAngle) rfl))

theorem quiet_phases (a : Fin n) (w : Fin p ↪ Fin n) (h : ∀ i, w i ≠ a) :
    quiet (phaseRow a w h) := by
  induction p with
  | zero => exact quiet_nil
  | succ p ih =>
    rw [phaseRow]
    refine quiet_cons (.inr ?_) (ih _ _)
    apply quiet_diag
    simp [zeros]

theorem quiet_binary (w v : Fin p ↪ Fin n) : quiet (compile w v) := by
  induction p with
  | zero => exact quiet_nil
  | succ p ih =>
    rw [compile]
    exact quiet_cat (quiet_cat (quiet_cat (ih _ _) (quiet_phases _ _ _)) (quiet_one rfl))
      (quiet_switch _ _)

theorem quiet_digit (m : ℕ) : quiet (SmallErase.digit m) :=
  quiet_cat (quiet_one rfl) (quiet_place _ (quiet_binary _ _))
theorem quiet_erase (k : ℕ) : quiet (SmallLayer.erase k) :=
  quiet_place _ (quiet_digit _)

theorem quiet_turnMatrix (a : ℝ) :
    turnMatrix a (ket (zeros 2)) = ket (zeros 2) := by
  have he : zeros 2 = Control.pack (flat 1 1) (zeros 1) (zeros 1) :=
    (GridFlagAux.pack_zero _).symm
  apply (split (flat 1 1)).injective
  apply PiLp.ext
  intro t
  rw [turnMatrix,multiplex_block,he,GridFlagAux.split_ket]
  by_cases ht : t=zeros 1
  · subst t
    rfl
  · rw [if_neg ht,map_zero]

theorem quiet_turn (i j : Fin n) (h : i ≠ j) (a : ℝ) : quiet (turning i j h a) :=
  quiet_single (Or.inr (quiet_turnMatrix a))

theorem quiet_reflect {T : Circuit (n+(1+a))} (b : Bool) (h : quiet T) :
    quiet (SmallReflectionTM.reflect b T) :=
  quiet_cat (quiet_cat h (quiet_one rfl)) (quiet_dagger h)

theorem quiet_program {A S D : Circuit n} (ha : quiet A) (hs : quiet S) (hd : quiet D)
    (p : ℕ) : quiet (SmallAmplify.program A S D p) := by
  induction p with
  | zero => exact ha
  | succ p ih =>
    rw [SmallAmplify.program]
    exact quiet_cat (quiet_cat (quiet_cat (quiet_cat ih hs) (quiet_dagger ha)) hd) ha

theorem quiet_boost {c : Circuit n} {S D : Circuit (n+(1+a))}
    (hc : quiet c) (hs : quiet S) (hd : quiet D) (p : ℕ) : quiet (boost c S D p) :=
  quiet_program (quiet_widen _ hc) (quiet_reflect _ hs) (quiet_reflect _ hd) p

end FourierSchur.SmallUniform

end
end

-- Row Recursion Print Control
section

/-! A generated flag in the decoder's control position. The output is
valid for coherent sums with length-dependent skip bits. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPrint
open Model Model.Generation NandCompiler Control ShuffleLift RowRecursion
open SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open BinaryQFT (switchWires switch)
open RowRecursionBoundary (packed)
open RowCut (Words)
open AppendInsert (Source)
open CutWidth (cutoff)
open scoped Classical

variable {M r d h w N : ℕ}

theorem strict (h : room M d ≤ N) : region M d < N :=
  lt_of_lt_of_le (show region M d < room M d by unfold room; omega) h

def prepare (b : ℕ) (h : room M d ≤ N) : Circuit (N+3) :=
  widen (h.trans (Nat.le_add_right _ 3)) (circuit M d b) ++ route (strict h)

theorem prepare_price (b : ℕ) (h : room M d ≤ N) :
    (prepare b h).length ≤ price M (CosetCode.n M d)+1 := by
  rw [prepare,List.length_append,widen_length,route_length]
  exact Nat.add_le_add_right (gate_bound M d b).2 _

theorem prepare_quiet (b : ℕ) (h : room M d ≤ N) : quiet (prepare b h) :=
  quiet_cat (quiet_widen (h.trans (Nat.le_add_right _ 3))
    (quiet_window (DiscreteGaussianPrint.emitWindow (Nat.lt_succ_self _)
      (output_lt (region M d) (bits M))) (table_live M d b)
      (DiscreteGaussianPrint.emitOutput (output_lt _ _)))) (quiet_switch _ _)

theorem prepare_print {m e b n : ℕ → ℕ} (hm : Fast m) (he : Fast e) (hb : Fast b)
    (hn : Fast n) (h : ∀ q, room (m q) (e q) ≤ n q) :
    Uniform parameters (fun q => n q+3) (fun q => prepare (b q) (h q)) :=
  TMAdjoint.uniform_append
    (widen_uniform (print hm he hb) (nplus hn (fast_const 3))
      (fun q => (h q).trans (Nat.le_add_right _ 3)))
    (route_print (region_fast hm he) hn (fun q => strict (h q)))

theorem prepare_basis (hd : 1 ≤ d) (b : ℕ) (hk : room M d ≤ N) (i : Upper M r d) :
    run (prepare b hk) (ReachPad ((strict hk).le.trans (Nat.le_add_right _ 3))
      (ket (rawBits hd i))) =
      skipSlot N (overflow b (lengthField i) (lengthField i))
        (ReachPad (strict hk).le (ket (rawBits hd i))) := by
  have h₀ := hk.trans (Nat.le_add_right _ 3)
  have h₁ : RowRecursion.flagged M d ≤ region M d+1 := by unfold RowRecursion.flagged region; omega
  have h₂ : region M d+1 ≤ N+3 := (strict hk).trans_le (Nat.le_add_right _ 3)
  rw [prepare,run_append,← ReachPad_comp (raw_le M d) h₀,widen_run,run_basis,
    ReachPad_comp,← ReachPad_comp h₁ h₂,flagBits,flag_order,route_run]

def separated (hd : 1 ≤ d) (b : ℕ) (hk : room M d ≤ N) (u : Words (Upper M r d)) :=
  ∑ i, u i • skipSlot N (overflow b (lengthField i) (lengthField i))
    (ReachPad (strict hk).le (ket (rawBits hd i)))

theorem prepare_run (hd : 1 ≤ d) (b : ℕ) (hk : room M d ≤ N) (u : Words (Upper M r d)) :
    run (prepare b hk) (ReachPad ((strict hk).le.trans (Nat.le_add_right _ 3))
      (liftWords (rawBits hd) u)) = separated hd b hk u := by
  simp only [separated,liftWords,map_sum,map_smul,prepare_basis]

theorem prepare_inverse (hd : 1 ≤ d) (b : ℕ) (hk : room M d ≤ N) (u : Words (Upper M r d)) :
    run (dagger (prepare b hk)) (separated hd b hk u) =
      ReachPad ((strict hk).le.trans (Nat.le_add_right _ 3)) (liftWords (rawBits hd) u) := by
  rw [run_dagger,← prepare_run,LinearIsometryEquiv.symm_apply_apply]

theorem prepare_all : Uniform parameters (fun q => requestRoom q + 3)
    (fun q => prepare
      (q.unpair.2.unpair.1*cutoff q.unpair.1.unpair.1
        (q.unpair.1.unpair.2+q.unpair.2.unpair.1) q.unpair.2.unpair.2)
      (M:=q.unpair.1.unpair.1) (d:=q.unpair.2.unpair.1) (le_refl (requestRoom q))) := by
  have x := TMPair.unpair.comp TMPair.unpair.fst
  have y := TMPair.unpair.comp TMPair.unpair.snd
  exact prepare_print x.fst y.fst (cutoff_fast x.fst x.snd y.fst y.snd)
    (room_fast x.fst y.fst) (fun _ => le_rfl)

def lastWire (N : ℕ) : Fin (N+3) := ⟨N+2,by omega⟩
def finish (N : ℕ) : Circuit (N+3) := switchWires (dest N) (lastWire N)

theorem finish_apart (N : ℕ) : dest N ≠ lastWire N := by
  intro he
  have : N=N+2 := congrArg Fin.val he
  omega

theorem finish_print {v : ℕ → ℕ} (hv : Fast v) :
    Uniform parameters (fun q => v q + 3) (fun q => finish (v q)) := by
  simp only [finish,switchWires,dif_neg (finish_apart _)]
  exact uniform_two switch (print_perm Reach.flipTwo) (nplus hv (fast_const 3))
    (i:=fun q => dest (v q)) (j:=fun q => lastWire (v q)) hv
      (nplus hv (fast_const 2)) (fun q => finish_apart (v q))

theorem finish_run (f : Bool) (x : Space N) :
    run (finish N) (skipSlot N f x) =
      slot (flat (N+2) 1) (fun _ => f) (ReachPad (Nat.le_add_right N 2) x) := by
  have base (y : Bits N) : run (finish N) (skipSlot N f (ket y)) =
      slot (flat (N+2) 1) (fun _ => f) (ReachPad (Nat.le_add_right N 2) (ket y)) := by
    rw [finish,skipSlot_ket,switch_basis,ReachPad_add,clean_ket,slot_ket]
    apply congrArg ket
    change join y (skipper f) ∘ Equiv.swap (dest N) (lastWire N) =
      join (join y (zeros 2)) (fun _ : Fin 1 => f)
    apply bits_ext (n:=N+2) (m:=1)
    · intro i
      rw [join_left,Function.comp_apply]
      obtain ⟨j,rfl⟩ := (finSumFinEquiv : Layout (N+2) N 2).surjective i
      cases j with
      | inl j =>
        have h₁ : left (N+2) 1 (left N 2 j) ≠ dest N :=
          fun h => j.isLt.ne (congrArg Fin.val h)
        have h₂ : left (N+2) 1 (left N 2 j) ≠ lastWire N := by
          intro h
          have : j.val = N+2 := congrArg Fin.val h
          omega
        change join y (skipper f) (Equiv.swap (dest N) (lastWire N)
          (left (N+2) 1 (left N 2 j))) = join y (zeros 2) (left N 2 j)
        rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂,join_left]
        exact join_left y _ j
      | inr j =>
        change join y (skipper f) (Equiv.swap (dest N) (lastWire N)
          (left (N+2) 1 (right N 2 j))) = join y (zeros 2) (right N 2 j)
        rw [join_right]
        fin_cases j
        · change join y (skipper f) (Equiv.swap (dest N) (lastWire N) (dest N)) = false
          rw [Equiv.swap_apply_left]
          exact join_right y (skipper f) 2
        · have h₁ : right N 3 1 ≠ dest N := by
            intro h
            have : N+1 = N := congrArg Fin.val h
            omega
          have h₂ : right N 3 1 ≠ lastWire N := by
            intro h
            have : N+1 = N+2 := congrArg Fin.val h
            omega
          change join y (skipper f) (Equiv.swap (dest N) (lastWire N) (right N 3 1)) = false
          rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
          exact join_right y (skipper f) 1
    · intro i
      rw [join_right,Function.comp_apply,Subsingleton.elim i 0]
      change join y (skipper f) (Equiv.swap (dest N) (lastWire N) (lastWire N)) = f
      rw [Equiv.swap_apply_right]
      exact join_right y (skipper f) 0
  rw [← expand x]
  simp only [map_sum,map_smul,base]

def guard (hn : region M d < N) (c : Circuit N) : Circuit (N+3) :=
  route hn ++ parkCircuit c ++ finish N

theorem guard_print {m e n : ℕ → ℕ} {c : ∀ q, Circuit (n q)}
    (hm : Fast m) (he : Fast e) (hn : Fast n)
    (h : ∀ q, region (m q) (e q) < n q) (hc : Uniform parameters n c) :
    Uniform parameters (fun q => n q+3) (fun q => guard (h q) (c q)) :=
  TMAdjoint.uniform_append (TMAdjoint.uniform_append
    (route_print (region_fast hm he) hn h) (parkCircuit_print hc)) (finish_print hn)

theorem guard_cost (hn : region M d < N) (c : Circuit N) :
    (guard hn c).length ≤ 2+29*c.length := by
  rw [guard,List.length_append,List.length_append,route_length]
  have hf : (finish N).length ≤ 1 := BinaryQFT.switch_cost _ _
  have hp := (parkCircuit_fee c).2
  omega

theorem before_guard (hd : 1 ≤ d) (hn : region M d < N)
    (s : Bool) (u : Words (Upper M r d)) :
    run (route hn) (ReachPad (show RowRecursion.flagged M d ≤ N+3 by
        unfold RowRecursion.flagged; unfold region at hn; omega)
      (liftWords (fun i => branchBits hd i s) u)) =
      skipSlot N s (ReachPad hn.le (liftWords (rawBits hd) u)) := by
  have ha : RowRecursion.flagged M d ≤ region M d+1 := by unfold RowRecursion.flagged region; omega
  have hb : region M d+1 ≤ N+3 := hn.trans_le (Nat.le_add_right _ 3)
  rw [← ReachPad_comp ha hb]
  simp only [liftWords,map_sum,map_smul,flag_order,route_run]

theorem guard_run (hd : 1 ≤ d) (hn : region M d < N) {c : Circuit N}
    (hc : quiet c) (s : Bool) (u : Words (Upper M r d)) :
    let x := ReachPad hn.le (liftWords (rawBits hd) u)
    run (guard hn c) (ReachPad (show RowRecursion.flagged M d ≤ N+3 by
        unfold RowRecursion.flagged; unfold region at hn; omega)
      (liftWords (fun i => branchBits hd i s) u)) =
      slot (flat (N+2) 1) (fun _ => s)
        (ReachPad (Nat.le_add_right N 2) (if s then x else run c x)) := by
  dsimp only
  rw [guard,run_append,run_append,before_guard,parkCircuit_run hc,finish_run]

theorem guarded (hd : 1 ≤ d) (hn : region M d < N) {c : Circuit N} (hc : quiet c)
    (t : ℝ) (v r h w : ℕ) :
    Guarded hd t v (fun ψ : Words (Source M r d h w) =>
      run c (ReachPad hn.le (packed hd t v ψ))) (2+29*c.length) 0 := by
  refine ⟨N+2,hn.le.trans (Nat.le_add_right N 2),Nat.le_add_right N 2,
    guard hn c,?_,?_,?_⟩
  · exact_mod_cast guard_cost hn c
  · intro ψ
    have e (x : Space (N+2)) : slot (flat (N+2) 1) (fun _ => false) x =
        ReachPad (Nat.le_add_right (N+2) 1) x := by
      rw [← empty_last,RowRecursionBoundary.branches,map_zero,add_zero]
    rw [ideal,guard_run hd hn hc,e,ReachPad_comp]
    simp only [packed,Bool.false_eq_true,if_false,sub_self,norm_zero,zero_mul,le_refl]
  · intro u
    rw [guard_run hd hn hc]
    simp only [if_true,ReachPad_comp]

def guardedTest (b : ℕ) (hk : room M d ≤ N) (c : Circuit N) :=
  widen (hk.trans (Nat.le_add_right _ 3)) (circuit M d b) ++ guard (strict hk) c

theorem guardedTest_print {m e b n : ℕ → ℕ} {c : ∀ q, Circuit (n q)}
    (hm : Fast m) (he : Fast e) (hb : Fast b) (hn : Fast n)
    (h : ∀ q, room (m q) (e q) ≤ n q) (hc : Uniform parameters n c) :
    Uniform parameters (fun q => n q+3) (fun q => guardedTest (b q) (h q) (c q)) :=
  TMAdjoint.uniform_append (widen_uniform (print hm he hb) (nplus hn (fast_const 3))
    (fun q => (h q).trans (Nat.le_add_right _ 3)))
    (guard_print hm he hn (fun q => strict (h q)) hc)

theorem guardedTest_cost (b : ℕ) (hk : room M d ≤ N) (c : Circuit N) :
    (guardedTest b hk c).length ≤ price M (CosetCode.n M d)+(2+29*c.length) := by
  rw [guardedTest,List.length_append,widen_length]
  exact Nat.add_le_add (gate_bound M d b).2 (guard_cost _ _)

theorem guardedTest_run (hd : 1 ≤ d) (b : ℕ) (hk : room M d ≤ N) {c : Circuit N}
    (hc : quiet c) (i : Upper M r d) :
    let s := overflow b (lengthField i) (lengthField i)
    let x := ReachPad (strict hk).le (ket (rawBits hd i))
    run (guardedTest b hk c) (ReachPad ((strict hk).le.trans (Nat.le_add_right _ 3))
        (ket (rawBits hd i))) =
      slot (flat (N+2) 1) (fun _ => s)
        (ReachPad (Nat.le_add_right N 2) (if s then x else run c x)) := by
  dsimp only
  rw [guardedTest,guard,← List.append_assoc,← List.append_assoc]
  change run (prepare b hk ++ parkCircuit c ++ finish N) _ = _
  rw [run_append,run_append,prepare_basis,parkCircuit_run hc,finish_run]

theorem ideal_action (hd : 1 ≤ d) (hn : region M d < N) {c : Circuit N} (hc : quiet c)
    (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    run (guard hn c) (ReachPad (show RowRecursion.flagged M d ≤ N+3 by
        unfold RowRecursion.flagged; unfold region at hn; omega) (ideal hd t v ψ)) =
      ReachPad (Nat.le_add_right N 3) (run c (ReachPad hn.le (packed hd t v ψ))) := by
  have e (x : Space (N+2)) : slot (flat (N+2) 1) (fun _ => false) x =
      ReachPad (Nat.le_add_right (N+2) 1) x := by
    rw [← empty_last,RowRecursionBoundary.branches,map_zero,add_zero]
  rw [ideal,guard_run hd hn hc,e,ReachPad_comp]
  rfl

theorem guardedTest_error {Δ : ℕ} {L C A : ℝ}
    (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (hk : room M (2*Δ) ≤ N)
    {c : Circuit N} (hc : quiet c) (ψ : Words (Source M r (2*Δ) h w)) :
    let hd : 1 ≤ 2*Δ := by omega
    let t := AppendInsert.parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let x := ReachPad ((strict hk).le.trans (Nat.le_add_right _ 3)) (input hd t ψ)
    let y := ReachPad (Nat.le_add_right N 3)
      (run c (ReachPad (strict hk).le (packed hd t v ψ)))
    let u := guardedTest (2*Δ*v) hk c
    ‖run u x - y‖ ≤ Real.exp (-A*L) * ‖ψ‖ ∧
      ‖run (dagger u) y - x‖ ≤ Real.exp (-A*L) * ‖ψ‖ := by
  intro hd t v x y u
  have h₀ := hk.trans (Nat.le_add_right _ 3)
  have ex : run u x = run (guard (strict hk) c)
      (ReachPad h₀ (run (circuit M (2*Δ) (2*Δ*v))
        (ReachPad (raw_le M _) (input hd t ψ)))) := by
    unfold u x
    rw [guardedTest,run_append,← ReachPad_comp (raw_le M _) h₀,widen_run]
  have ey : y = run (guard (strict hk) c)
      (ReachPad h₀ (ReachPad (flag_le M _) (ideal hd t v ψ))) := by
    rw [ReachPad_comp,ideal_action hd (strict hk) hc]
  have hxy : ‖run u x - y‖ ≤ Real.exp (-A*L) * ‖ψ‖ := by
    rw [ex,ey,← map_sub,LinearIsometryEquiv.norm_map,← map_sub,LinearIsometry.norm_map]
    exact (coherent_error hL hC hA hΔ hu hs ψ).1
  refine ⟨hxy,?_⟩
  rw [run_dagger,← (run u).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact hxy

end FourierSchur.RowRecursionPrint

end
end

-- Small Uniform Chronology Quiet Tests
section

/-! # Routing through the actual masked comparators and tableau validity circuits -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

open SmallCycleControl (bits registers wires)
open SmallLayer (before after)
open BinaryQFT (pair localGate switchWires)
open SchurControl (carry)
variable {r : ℕ} {g : Gate n}

theorem quiet_negative (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    quiet (negativeAnd i j k hij hik hjk) :=
  quiet_cat (quiet_cat (quiet_not i) (quiet_triple i j k hij hik hjk)) (quiet_not i)
theorem quiet_testRow (n j : ℕ) : quiet (testRow n j) := quiet_negative _ _ _ _ _ _
theorem quiet_blank (n : ℕ) : quiet (blankTest n) :=
  quiet_cat (quiet_not _) (quiet_rows _ (quiet_testRow n))
theorem quiet_borrow (n d j : ℕ) : quiet (borrowRow n d j) :=
  quiet_ite (quiet_cat (quiet_negative _ _ _ _ _ _) (quiet_not _)) (quiet_testRow _ _)
theorem quiet_cmp (n d : ℕ) : quiet (cmp n d) :=
  quiet_cat (quiet_rows _ (quiet_borrow n d)) (quiet_dagger (quiet_rows _ (quiet_borrow n d)))
theorem quiet_literal (b : Bool) (n j : ℕ) : quiet (literal b n j) :=
  quiet_ite (quiet_triple _ _ _ _ _ _) (quiet_testRow _ _)
theorem quiet_fold (b : Bool) (n : ℕ) : quiet (foldGate b n) :=
  quiet_cat (quiet_not _) (quiet_rows _ (quiet_literal b n))
theorem quiet_failure (b : Bool) (n : ℕ) : quiet (failure b n) :=
  quiet_cat (quiet_fold b n) (quiet_ite (quiet_not _) (quiet_cat (quiet_not _) (quiet_not _)))

theorem quiet_copyBack {T : Circuit n} (i j : Fin n) (h : i ≠ j) (ht : quiet T) :
    quiet (copyBack T i j h) :=
  quiet_cat (quiet_cat ht (quiet_cnot i j h)) (quiet_dagger ht)

theorem quiet_probe {s H : ℕ} {T : Circuit (n+(1+a))}
    (hs : s+n ≤ N) (hw : N+3+(1+a) ≤ H) (r : Fin H)
    (hr : N ≤ r.val ∧ r.val < N+3) (ht : quiet T) : quiet (probe hs hw r hr T) :=
  quiet_copyBack _ _ _ (quiet_place _ ht)

theorem quiet_conjunction {s r H : ℕ} {T : Circuit (n+(1+a))} {U : Circuit (m+(1+b))}
    (hs : s+n ≤ N) (hr : r+m ≤ N) (ha : 3+a ≤ H) (hb : 3+b ≤ H)
    (ht : quiet T) (hu : quiet U) : quiet (conjunction hs hr ha hb T U) :=
  quiet_cat (quiet_cat (quiet_probe _ _ _ _ ht) (quiet_probe _ _ _ _ hu))
    (quiet_triple _ _ _ _ _ _)

theorem quiet_head {H : ℕ} {T : Circuit (n+(1+a))} (h : n+3+(1+a) ≤ H) (N : ℕ)
    (ht : quiet T) : quiet (headTest h N T) := quiet_copyBack _ _ _ (quiet_place _ ht)

theorem quiet_outer {d H : ℕ} {T : ℕ → Circuit (n+(1+a))}
    (h : d+4+a ≤ H) (h' : d+1+3+(1+(d+1)) ≤ H) (ht : ∀ i, quiet (T i)) :
    quiet (outerTest h h' T) :=
  quiet_cat (quiet_rows _ (fun j => quiet_probe _ _ _ _ (ht j)))
    (quiet_head _ _ (quiet_fold _ _))

theorem quiet_checker (b : Bool) (m n : ℕ) : quiet (foldCheck b m n) :=
  quiet_cat (quiet_rows _ (fun _ => quiet_probe _ _ _ _ (quiet_failure b n)))
    (quiet_copyBack _ _ _ (quiet_place _ (quiet_blank m)))

theorem quiet_slot (P : SlotTable k m n) : quiet (slotTable P) :=
  quiet_rows _ (fun _ => quiet_plan _)

theorem quiet_path (k : ℕ) : quiet (rawChecker k) := by
  apply quiet_outer
  intro i
  exact quiet_cat (quiet_slot _) (quiet_head _ _ (quiet_checker _ _ _))

theorem quiet_padded {H : ℕ} {T : Circuit (n+(1+a))} (h : n < N)
    (ha : 3+a ≤ H) (ht : 16*(2*N+2)+3 ≤ H) (he : quiet T) : quiet (paddedTest h ha ht T) :=
  quiet_conjunction _ _ ha (trail_room h ht) he (quiet_blank _)

theorem quiet_source (h : before k < N) : quiet (sourceCheck h (rawChecker k)) :=
  quiet_padded h (first_room k N) (end_room k N) (quiet_conjunction _ _ _ _ (quiet_cmp _ _) (quiet_path k))
theorem quiet_dest (h : wires k < N) : quiet (destCheck h (rawChecker (k+1))) :=
  quiet_padded h (goal_room k N) (end_room k N) (quiet_conjunction _ _ _ _ (quiet_blank _) (quiet_path _))

end FourierSchur.SmallUniform

end
end

-- Row Recursion Print Clock
section

/-! A chronological scan of a flat sparse path. Each nonzero digit adds
one to the upper word length. The result is the original path clock. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.RowRecursionPrint.Scan
open Model SmallUniform AppendRoute Finset
open scoped Classical
variable {n M a k : ℕ} {v : ℕ → Bool}

def val (x : Reg M) (i : ℕ) := if h : i<M then (x ⟨i,h⟩).val else 0
def tallied (x : Reg M) (k : ℕ) := ∑ i ∈ range k, if 0 < val x i then 1 else 0

theorem tallied_mono (x : Reg M) (hk : k ≤ M) : tallied x k ≤ tallied x M :=
  sum_le_sum_of_subset (range_mono hk)

theorem tallied_all (x : Reg M) :
    tallied x M = (univ.filter fun i => 0 < x i).card := by
  rw [tallied,← Fin.sum_univ_eq_sum_range,card_filter]
  refine sum_congr rfl fun i _ => ?_
  simp only [val,dif_pos i.isLt,Fin.lt_def,Fin.val_zero]

def width (M : ℕ) := bits (2*M)
def fee (M : ℕ) := block (width M) + sumFee (bits M)
def size (M : ℕ) := 2 + fee M*M
def base (n M k : ℕ) := n+2+fee M*k
def prior (n M a k j : ℕ) :=
  if k=0 then a+j else sumWord (base n M (k-1)+block (width M)) j
def bit (n M k j : ℕ) :=
  if j=0 then base n M k+7*width M else n
def piece (n M a k : ℕ) :=
  concatAt (block (width M))
    (compareRows (base n M k) (fixedWord n 0) (wordAt 0 (width M) k))
    (sumRows (base n M k+block (width M)) (prior n M a k) (bit n M k))
def program (n M a : ℕ) :=
  concatAt 2 firstPair (tile (fee M) (piece n M a))

theorem prior_safe (ha : a+bits M ≤ n) (k : ℕ) :
    Accepts (base n M k) (bits M) (prior n M a k) := by
  cases k with
  | zero =>
    intro i hi
    rw [prior,if_pos rfl,base]
    omega
  | succ k =>
    have e : base n M (k+1) = base n M k+block (width M)+sumFee (bits M) := by
      unfold base
      rw [Nat.mul_succ,fee]
      omega
    rw [e]
    intro i hi
    rw [prior,if_neg (by omega),Nat.add_sub_cancel]
    exact sum_before _ _ _ hi

theorem last_safe (ha : a+bits M ≤ n) :
    Accepts (n+size M) (bits M) (prior n M a M) := by
  rw [size,← Nat.add_assoc]
  exact prior_safe ha _

theorem safe (ha : a+bits M ≤ n) (hm : M*width M ≤ n) :
    Live n (size M) (program n M a) := by
  apply concat_safe (firstPair_safe n)
  apply tile_safe
  intro k hk
  have e : n+2 ≤ base n M k := Nat.le_add_right _ _
  have hx : Accepts (base n M k) (width M) (wordAt 0 (width M) k) :=
    (wordAt_before 0 M (width M) k hk).weaken (by omega)
  have h₁ := compare_safe ((fixedWord_safe n 0 (width M)).weaken e) hx
  have hb : Accepts (base n M k+block (width M)) (bits M) (bit n M k) := by
    intro j _
    unfold bit block
    split <;> omega
  exact concat_safe h₁ (sum_safe ((prior_safe ha k).weaken (Nat.le_add_right _ _)) hb)

theorem bit_value (hz : FixedPair v n) (M k : ℕ) :
    Encodes v (bits M) (bit n M k) (if v (base n M k + 7*width M) then 1 else 0) := by
  intro j hj
  by_cases h : j=0
  · subst j
    cases hu : v (base n M k + 7*width M) <;> simp [bit,hu]
  · have hu := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1 ≤ j)
    rw [bit,if_neg h,hz.1,Nat.testBit_lt_two_pow (by split <;> omega)]

theorem step_run {x y : ℕ} (hz : FixedPair v n)
    (hx : Encodes v (width M) (wordAt 0 (width M) k) x)
    (hy : Encodes v (bits M) (prior n M a k) y)
    (h₁ : x < 2^width M) (h₂ : y+(if 0<x then 1 else 0) < 2^bits M)
    (hr : Runs (base n M k) (fee M) (piece n M a k) v) :
    Encodes v (bits M) (prior n M a (k+1)) (y+(if 0<x then 1 else 0)) := by
  obtain ⟨hc,hs⟩ := concat_run hr
  have h := compare_result hc (fixedWord_run hz 0 _) hx (Nat.two_pow_pos _) h₁
  have hb := bit_value hz M k
  simp only [h,decide_eq_true_eq] at hb
  have conv {u : ℕ} {z : ℕ → ℕ} (hu : u < 2^bits M) (he : Encodes v (bits M) z u) :
      Stores v z (BitVec.ofNat (bits M) u) := by
    rw [stores_nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hu]
    exact he
  have ho := sum_run (conv (by omega) hy) (conv (by omega) hb) hs
  rw [← BitVec.ofNat_add,stores_nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h₂] at ho
  intro j hj
  simpa only [prior,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel] using ho j hj

theorem scan_run {x : Reg M} {u : ℕ}
    (hx : ∀ i < M, Encodes v (width M) (wordAt 0 (width M) i) (val x i))
    (hu : Encodes v (bits M) (fun j => a+j) u)
    (hc : u+tallied x M ≤ M) (hr : Runs n (size M) (program n M a) v) :
    Encodes v (bits M) (prior n M a M) (u+tallied x M) := by
  obtain ⟨h₀,h⟩ := concat_run hr
  have hh : M < 2^bits M := Nat.le_pow_clog (by decide) _
  have aux (k : ℕ) (hk : k ≤ M) :
      Encodes v (bits M) (prior n M a k) (u+tallied x k) := by
    induction k with
    | zero =>
      intro j hj
      simpa [prior,tallied] using hu j hj
    | succ k ih =>
      have h₁ : val x k < 2^width M := by
        rw [val,dif_pos (show k<M from hk)]
        exact (x ⟨k,hk⟩).isLt.trans_le (Nat.le_pow_clog (by decide) _)
      have h₂ := tallied_mono x hk
      have e : u+tallied x (k+1) = u+tallied x k + (if 0 < val x k then 1 else 0) := by
        rw [tallied,tallied,sum_range_succ,Nat.add_assoc]
      rw [e]
      exact step_run (firstPair_run h₀) (hx k hk) (ih (by omega)) h₁ (by omega) (tile_run h k hk)
  exact aux M le_rfl

end FourierSchur.RowRecursionPrint.Scan

/-! A reversible clock-regeneration bridge on the explicit Packed path
layout. Arbitrary payload bits after the upper clock are preserved. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.RowRecursionPrint.Scan
open Model SmallUniform AppendRoute
open LabelConversion (Packed)
open NandCompiler (ket join)
open BitCircuit (code)
open scoped Classical
variable {M n r d h w : ℕ}

def offset (M : ℕ) := M*width M+M*width M
def span (M n : ℕ) := M*width M+(M*width M+(bits M+n))
def full (M n : ℕ) := bits M+span M n
def space (M n : ℕ) := span M n + full M n + size M + 1

def input (x y : Reg M) (u : Fin (M+1)) (z : Bits n) : Bits (span M n) :=
  join (code (⟨x⟩ : Packed M (Digit M)))
    (join (code (⟨y⟩ : Packed M (Digit M))) (join (code u) z))

theorem ceiling (M n : ℕ) : offset M + bits M ≤ span M n := by
  unfold offset span
  omega

def forward (M n : ℕ) : WireRule (span M n) (full M n) (size M) where
  rows := program (span M n) M (offset M)
  taps := joinAt (bits M) (prior (span M n) M (offset M) M) id
  live := safe (ceiling M n) (Nat.le_add_right _ _)
  before := join_safe (last_safe (ceiling M n)) ((seq_safe _).weaken (Nat.le_add_right _ _))

def backward (M n : ℕ) : WireRule (full M n) (span M n) (size M) where
  rows := fun _ => fixedStep false
  taps := fun i => bits M+i
  live := by intro i _; simp [fixedStep,permitted]
  before := (seq_at (bits M) (span M n)).weaken (Nat.le_add_right _ _)

theorem correct {x : Reg M} (y : Reg M) {u b : Fin (M+1)} (z : Bits n)
    (hc : u.val+tallied x M=b.val) :
    (forward M n).Maps (input x y u z) (join (code b) (input x y u z)) := by
  intro v hv hr
  obtain ⟨hx,hy⟩ := at_join.mp hv
  have h₁ : ∀ i < M, Encodes v (width M) (wordAt 0 (width M) i) (val x i) := by
    intro i hi j hj
    let a : Fin M := ⟨i,hi⟩
    let p : Fin (width M) := ⟨j,hj⟩
    have hp := hx (finProdFinEquiv (a,p))
    change v (0+(j+width M*i)) = _ at hp
    rw [wordAt,val,dif_pos hi,show 0+width M*i+j=0+(j+width M*i) by omega,hp]
    exact (SchurCode.pack_bit (fun k => code (x k)) a p).trans (fin_numbered (x a) p)
  have h₂ := (at_join.mp (at_join.mp hy).2).1
  have h₃ : Encodes v (bits M) (fun j => offset M+j) u.val := by
    intro j hj
    have hz := h₂ ⟨j,hj⟩
    change v (0+M*width M+M*width M+j) = _ at hz
    rw [Nat.zero_add] at hz
    exact hz.trans (fin_numbered u _)
  have he := scan_run h₁ h₃ (by omega) hr
  rw [hc] at he
  exact ((reads_word (fin_numbered b)).mpr he).joined (reads_seq hv)

theorem undo (u : Fin (M+1)) (x : Bits (span M n)) :
    (backward M n).Maps (join (code u) x) x := by
  intro v hv _
  have h := (at_join.mp hv).2
  rw [Nat.zero_add] at h
  exact h

theorem positive (hm : 1 ≤ M) (n : ℕ) : 0 < span M n := by
  have h : 0 < bits M := Nat.clog_pos (by decide) (by omega)
  unfold span
  omega

theorem positive_full (hm : 1 ≤ M) (n : ℕ) : 0 < full M n :=
  (positive hm n).trans_le (Nat.le_add_left _ _)

def gates (hm : 1 ≤ M) (n : ℕ) : Circuit (space M n) :=
  wireBridge (forward M n) (backward M n) (positive hm n) (positive_full hm n)
    (Nat.lt_succ_self _)

theorem silent (hm : 1 ≤ M) (n : ℕ) : quiet (gates hm n) :=
  quiet_wireBridge (forward M n) (backward M n) (positive hm n) (positive_full hm n) (Nat.lt_succ_self _)

theorem cost (hm : 1 ≤ M) (n : ℕ) :
    1 ≤ (gates hm n).length ∧ (gates hm n).length ≤ 24*size M+span M n+2*full M n :=
  wireBridge_fee (forward M n) (backward M n) (positive hm n) (positive_full hm n) (Nat.lt_succ_self _)

theorem left (M n : ℕ) : span M n ≤ space M n := by unfold space; omega
theorem right (M n : ℕ) : full M n ≤ space M n := by unfold space; omega

theorem gate_run (hm : 1 ≤ M) (x y : Reg M) (u b : Fin (M+1)) (z : Bits n)
    (hc : u.val+tallied x M=b.val) :
    run (gates hm n) (ReachPad (left M n) (ket (input x y u z))) =
      ReachPad (right M n) (ket (join (code b) (input x y u z))) :=
  wireBridge_run (positive hm n) (positive_full hm n) (Nat.lt_succ_self _) (left M n) (right M n)
    (correct y z hc) (undo _ _)

open AppendInsert (Source key record restrict)

def lower (x : Source M r d h w) (z : Bits n) :=
  input (record (key (r+d) x) false) (record (key (r+d) x) true) (restrict r d h x).1 z

theorem restore (hm : 1 ≤ M) (x : Source M r d h w) (z : Bits n) :
    let s := ReachPad (left M n) (ket (lower x z))
    let t := ReachPad (right M n) (ket (join (code x.1) (lower x z)))
    run (gates hm n) s = t ∧ run (dagger (gates hm n)) t = s := by
  intro s t
  have he : run (gates hm n) s = t :=
    gate_run hm _ _ _ _ _ (by rw [tallied_all]; exact RowRecursionLength.total x false)
  exact ⟨he,by rw [run_dagger,← he,LinearIsometryEquiv.symm_apply_apply]⟩

end FourierSchur.RowRecursionPrint.Scan

end
end
end
