import Reference.PulseGeneration.BookFineTape
import Reference.Recursion.RecursionNodeTreeCost
import Reference.Uniformity.PositiveMatrixSign
import Reference.Uniformity.PositiveCostJoinLog
import Reference.CollectiveSwaps.One
import Reference.CircuitPrimitives.CBuildPadding
import Reference.Uniformity.PositiveVariableMiddleSplit
import Reference.Uniformity.GridOffset
import Reference.TensorPowers.Depth
import Reference.Hecke.BasisChange
import Reference.AlphabetCircuits.GridRequestTM
import Reference.Interactions.LedgerChosen
import Reference.ExteriorPowers.ExteriorFlowFixed
import Reference.Recursion.Direct
import Reference.CircuitAssembly.Charge

-- Main Swap Envelope
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem coefficient_pos (hC : 0 < C) (r : ℕ) : 0 < coefficient C r := by sorry

theorem exponent_nonneg (hp : 2 ≤ p) (e d f : ℕ) : 0 ≤ exponent p e d f := by sorry

theorem envelope (hp : 2 ≤ p) (hC : 0 < C) (hL : 100 ≤ L)
    (hP : P ≤ L^e) (hT : T ≤ L^f) :
    Transfer.factor p (multiplier L P) (surcharge C d T r) ≤
      ceiling p C e d f r L := by sorry

theorem node_bound (hp : 2 ≤ p) (hC : 0 < C) (hD : Whole p C d D)
    (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (hP : P ≤ L^e) (hT : T ≤ L^f)
    (h : List.Forall₂ (Receipt m P) (program L m W) rows)
    (hb : Billed (library D T r) U (rows.map Chunk.gates).sum (rows.flatMap Chunk.tensors)) :
    (U.length:ℝ) ≤ weight (p-2) m W * ceiling p C e d f r L := by sorry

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
    ∃ V : Circuit n, Billed lib V g cs ∧ U.length ≤ V.length + 22*fees Y calls := by sorry

theorem Mixed.split (h : Mixed lib Y U g cs calls) {l : List Item} (hl : calls.Perm l) :
    ∃ V : Circuit n, Billed lib V g cs ∧
      (U.length:ℝ) ≤ V.length + 22*(l.map fun i => ((Y i).2.length:ℝ)).sum := by sorry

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
    radius a b ^ (p-2) ≤ radius m W ^ (p-2) := by sorry

theorem controlled (hp : 2 ≤ p) (hB : 0 ≤ B) (hL : 1000 ≤ L)
    (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (h : ∀ i ∈ fourierChildren L m W, ((Y i).2.length:ℝ) ≤ 2*weight (p-2) i.1 i.2 * B) :
    22*((fourierChildren L m W).map fun i => ((Y i).2.length:ℝ)).sum ≤ weight (p-2) m W * B := by sorry

theorem tree_cost (hp : 2 ≤ p) (hC : 0 < C) (hD : Whole p C d D)
    (hL : 1000 ≤ L) (hT : T ≤ L^f)
    (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    {F : Device} (h : Installed D L e T r k m W F) :
    (F.2.length:ℝ) ≤ 2 * weight (p-2) m W * ceiling p C e d f r L := by sorry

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
    sound i U δ' := by sorry

def internal (k j : ℕ) : ℝ := 1+7*((k-j:ℕ):ℝ)

theorem close_level (hj : j+1 ≤ k) :
    internal k j = internal k (j+1) + 7 := by sorry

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
      sound i (X j i) (Real.exp (-internal k j * L)) := by sorry

theorem root_sound {Q : GateBounds.Task} {δ : ℝ} {Z : Circuit (Q.wires+a)}
    (h : ∃ h : Q.wires ≤ Q.wires+a, ∀ x y, Q.valid x y → ‖x‖ = 1 →
      ‖defect Z h x y‖ ≤ δ) :
    ∀ x y, Q.valid x y → ‖x‖ = 1 →
      ‖run Z (clean _ a x) - clean _ a y‖ ≤ δ := by sorry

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
    Small (fun i => ticks H (n i) (q i)) := by sorry

theorem level_small {α : Type} [Data α] {n q : α → ℕ} (H : ℕ) (hn : Fast n) (hq : Fast q) :
    Small (fun i => level H (n i) (q i)) := by sorry

theorem depth_small {α : Type} [Data α] {n q : α → ℕ} (H : ℕ) (hn : Fast n) (hq : Fast q) :
    Small (fun i => depth H (n i) (q i)) := by sorry

theorem ticks_large (H n q : ℕ) : 2 ≤ ticks H n q := by sorry

theorem level_large (H n q : ℕ) : H ≤ level H n q := by sorry

theorem slope_pos (H : ℕ) : 0 < slope H := by sorry

theorem level_bound (H : ℕ) (hn : 2 ≤ n) (hq : 10 ≤ q) :
    (level H n q:ℝ) ≤ slope H * Real.log (2*(n:ℝ)*q) := by sorry

theorem ticks_bound (H : ℕ) (hn : 2 ≤ n) (hq : 10 ≤ q) :
    Real.log (2*n/(1/(q:ℝ))) ≤ ticks H n q := by sorry

theorem chosen_precision (H : ℕ) (hn : 2 ≤ n) (hq : 10 ≤ q) :
    let L := level H n q
    1000 ≤ L ∧ 1000+64*(1+7*(depth H n q:ℝ)) ≤ (L:ℝ) ∧
    n < 2^depth H n q ∧ n ≤ 4^L ∧ (n:ℝ) ≤ Real.exp L ∧
    Real.exp (-(1:ℝ)*L) ≤ 1/q := by sorry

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
    L ≤ L^2 ∧ (4:ℝ)*L ≤ ((L^2:ℕ):ℝ) := by sorry

theorem square_calls (h : RowHalvingScale.Input L M r v)
    (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (2*L))
    (hL : 100 ≤ L) (hx : 16 * (factor A 2 + 1) ≤ (L:ℝ))
    (hw : (b:ℝ)+1 ≤ factor A 2 * L) (he : size (base L r) J + M ≤ 2^b)
    (c : Call) (hc : c ∈ calls L M r v J) : Valid M r (L^2) c := by sorry

theorem square_batch (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L) (hx : 16 * (factor A 2 + 1) ≤ (L:ℝ))
    (hq : s ∈ program L m W) (ht : timed L m A J b s)
    (a : Call) (ha : a ∈ batch L m J s) :
    Valid (s.cap m) (s.divisor m) (L^2) a := by sorry

theorem square_tree (hL : 100 ≤ L) (tree : Tree L k m W A D)
    (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hx : 1000+64*(A + 7*k) ≤ (L:ℝ)) :
    ∀ R ∈ D.requests, R.1.change.cap ≤ m ∧
      ∃ i : ℕ, i < k ∧ R.2 = tolerance (A+7*i+4) L ∧
        Valid R.1.change.cap 1 (L^2) R.1 := by sorry

theorem fixed_tolerance (hi : i < k) (hL : 100 ≤ L)
    (hx : 1000+64*(A+7*k) ≤ (L:ℝ)) :
    Real.exp (-((L^2:ℕ):ℝ)) ≤ tolerance (A+7*i+4) L / 80 := by sorry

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
    ((Nat.clog 2 k + 1:ℕ):ℝ) ≤ (N:ℝ)^2 ∧ (3:ℝ) ≤ (N:ℝ)^2 := by sorry

theorem digital {c : Call} {δ : ℝ} (h : Valid c.change.cap 1 (L^2) c)
    (hL : threshold 1 1 10 ≤ L) (hδ : δ ≤ Real.exp (-callExponent 1 1 10 * (L^2:ℕ))) :
    QueryPhysical.accuracy (callBits (L^2) 1 1 10) c.change.cap c.change.alphabet c.D δ ≤
      Real.exp (-(1+1+pulseDegree 1 1 10)*(L^2:ℕ)) := by sorry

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
        (narrow Main.data n W).both (D.fee (fun R => G R.1)) (1/q) := by sorry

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
    (ha : ∀ a ∈ cs, (a:ℝ) ≤ R) : Billed (restricted lib R) U g cs := by sorry

def limit (M w₀ G : ℕ) : ℝ := max 1 ((M:ℝ)/w₀)*G

theorem restricted_family (h₇ : Proposition71 lib h M j w₀ G δ) :
    Proposition71 (restricted lib (limit M w₀ G)) h M j w₀ G δ := by sorry

def tariff (p C : ℝ) (d T r : ℕ) (R : ℝ) :=
  ⌈R^(p-2) * surcharge C d T r⌉₊

theorem restricted_price (hp : 2 ≤ p) (hC : 0 < C) (hD : Whole p C d D) :
    Priced (restricted (library D T r) R) (tariff p C d T r R) := by sorry

theorem bank (hp : 2 ≤ p) (hC : 0 < C) (hD : Whole p C d D)
    (hm : 0 < M) (hj : 0 < j) (hw : j ≤ w₀) (hδ : 0 ≤ δ)
    (h₇ : Proposition71 (library D T r) h M j w₀ G δ) :
    QuerySegmentsBank.Bank (restricted (library D T r) (limit M w₀ G)) h M j w₀ G
      (tariff p C d T r (limit M w₀ G)) δ := by sorry

theorem tariff_bound (hC : 0 < C) (hR : 0 ≤ R) :
    (tariff p C d T r R:ℝ) ≤ R^(p-2) * surcharge C d T r + 1 := by sorry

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

theorem threshold_le (h : minimum e ≤ L) : threshold 1 1 10 ≤ L := by sorry

theorem cube_error (h : minimum e ≤ L) :
    Real.exp (-((L^3:ℕ):ℝ)) ≤ Real.exp (-callExponent 1 1 10 * (L^2:ℕ)) := by sorry

theorem cube_rounding {c₀ : RowHalvingScale.Call}
    (h : RowHalvingScale.Valid c₀.change.cap 1 (L^2) c₀)
    (hL : minimum e ≤ L) :
    QueryPhysical.accuracy (callBits (L^2) 1 1 10) c₀.change.cap c₀.change.alphabet c₀.D
      (Real.exp (-((L^3:ℕ):ℝ))) ≤ Real.exp (-(1+1+pulseDegree 1 1 10)*(L^2:ℕ)) := by sorry

theorem dimension_fit (h : minimum e ≤ L) (hm : (m:ℝ) ≤ Real.exp L)
    (ha : (a:ℝ) ≤ m*(L:ℝ)^(5+e)) : (a:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) := by sorry

theorem dimension_cube (h : minimum e ≤ L) (hm : (m:ℝ) ≤ Real.exp L)
    (ha : (a:ℝ) ≤ m*(L:ℝ)^(5+e)) : (a:ℝ) ≤ Real.exp ((L^3:ℕ):ℝ) := by sorry

theorem license (hL : 100 ≤ L) (h : minimum e ≤ L)
    (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) (hs : (m:ℝ) ≤ Real.exp L)
    (hP : P ≤ L^e) (hr : List.Forall₂ (Receipt m P) (program L m W) rows)
    (ha : a ∈ rows.flatMap Chunk.tensors) : (a:ℝ) ≤ Real.exp ((L^3:ℕ):ℝ) := by sorry

theorem licensed (hD : Whole p C d D) (hL : 100 ≤ L) (h : minimum e ≤ L)
    (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) (hs : (m:ℝ) ≤ Real.exp L)
    (hP : P ≤ L^e) (hr : List.Forall₂ (Receipt m P) (program L m W) rows)
    (ha : a ∈ rows.flatMap Chunk.tensors) (ha' : 1 ≤ a) :
    ((D (Nat.pair a (L^3))).length:ℝ) ≤ price p C d a (L^3) ∧
    SwapAction (D (Nat.pair a (L^3))) (32*L^3) (a^2) a (Real.exp (-((L^3:ℕ):ℝ))) := by sorry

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
    0 < capital p C e d f r H := by sorry

theorem exponent_pos (hp : 2 ≤ p) (e d f : ℕ) : 0 < exponent p e d f := by sorry

theorem evaluated (hp : 2 ≤ p) (hC : 0 < C) (hD : Whole p C d D)
    (hn : 2 ≤ n) (hq : 10 ≤ q) (hw : 1 ≤ W) (hw' : W ≤ n)
    {N : ℕ} {U : Circuit N} (hT : T ≤ (level H n q)^f)
    (h : Installed D (level H n q) e T r (depth H n q) n W ⟨_,U⟩) :
    (U.length:ℝ) ≤ weight (p-2) n W *
      (capital p C e d f r H * Real.log (2*(n:ℝ)*q)^exponent p e d f) := by sorry

theorem dispatch (hp : 2 ≤ p) (hC : 0 < C) (hD : Whole p C d D)
    (H e f r : ℕ)
    (hv : Generation.Uniform params _ V₀)
    (h : ∀ x : Instance, 2 ≤ x.1 → 1 ≤ x.2.1 → x.2.1 ≤ x.1 → 10 ≤ x.2.2 →
      let L := level H x.1 x.2.2
      (∃ T ≤ L^f, Installed D L e T r (depth H x.1 x.2.2) x.1 x.2.1 ⟨_,V₀ x⟩) ∧
      ∀ u v, (problem (narrow Main.data) x).valid u v → ‖u‖ = 1 →
        ‖run (V₀ x) (clean _ (a₀ x) u) - clean _ (a₀ x) v‖ ≤ Real.exp (-(1:ℝ)*L)) :
    statement Main.data p := by sorry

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

theorem bind_fast (H : ℕ) : Fast (fun z => callKey (bind H (callParse z))) := by sorry

theorem bind_print (H : ℕ) (hv : Generation.Uniform params _ V₀) :
    Generation.Uniform params (fun x => (problem (narrow Main.data) x).wires + a₀ (bind H x))
      (fun x => V₀ (bind H x)) := by sorry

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
    statement Main.data p := by sorry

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
    statement Main.data p := by sorry

end

end FourierSchur.MainSwap
end

end

-- Main Space Print Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (pulse V N D x).2.length = 2*(base V N D x).2.length + paid V N D x := by sorry

theorem emits (V : ℕ → Σ n, Circuit n) (N D : ℕ) (x : Key) :
    0 < (pulse V N D x).2.length := by sorry

variable {r R : ℕ} {off : ℕ → ℕ} {x : ℕ → Key}

def Fits (V : ℕ → Σ n, Circuit n) (N D W r : ℕ) (off : ℕ → ℕ) (x : ℕ → Key) :=
  ∀ j<r, off j + (pulse V N D (x j)).1 ≤ W

theorem length (hf : Fits V N D W r off x) :
    (gates V N D W r off x).length = total V N D ((List.range r).map x) := by sorry

theorem fits_of_valid (h : Switched.{u} V lib N M D G) (hd : d≤D)
    (hx : ∀ j<r, Valid M d (x j))
    (ho : ∀ j<r, off j + (x j).1*(16*G+14) ≤ W) : Fits V N D W r off x := by sorry

theorem printed (hv : Printed V) {f g w k : ℕ → ℕ}
    {a : ℕ → ℕ → ℕ} {y : ℕ → ℕ → Key}
    (hf : Fast f) (hg : Fast g) (hw : Fast w) (hk : Fast k)
    (ha : Fast (atIndex a)) (hy : Fast (atIndex y))
    (h : ∀ q, Fits V (f q) (g q) (w q) (k q) (a q) (y q)) :
    Printed (fun q => ⟨w q,gates V (f q) (g q) (w q) (k q) (a q) (y q)⟩) := by sorry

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
        (gates V N D W r off x) (cost V N D r x) g (pairs r x) l := by sorry

end FourierSchur.MainInstall.Batch

end
end

-- Main Swap Power
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (ha : (a:ℝ) ≤ max 1 ((u:ℝ)/B)*G) : (a:ℝ) ≤ Real.exp ((L^3:ℕ):ℝ) := by sorry

theorem native_call (hD : Whole p C d D) (ht : 1+2*t ≤ L)
    (hm : 0 < M) (he : (M:ℝ) ≤ Real.exp L) (hu : u ≤ M)
    (hB : 1 ≤ B) (hg : G ≤ (L^2)^t) (h₁ : 1 ≤ a)
    (ha : (a:ℝ) ≤ max 1 ((u:ℝ)/B)*G) (r : ℕ) :
    let F := D (cubeKey L a)
    SwapAction F (32*L^3) (a*a) a (Real.exp (-((L^3:ℕ):ℝ))) ∧
    (F.length:ℝ) ≤ (a:ℝ)^p * (C*(L:ℝ)^(3*d)) ∧
    Billed (library D (L^3) r) F 0 [a] ∧
    Billed (library D (L^3) r) (dagger F) 0 [a] := by sorry

theorem endpoint_call (hD : Whole 2 C d D) (ht : 1+2*t ≤ L)
    (hm : 0 < M) (he : (M:ℝ) ≤ Real.exp L) (hu : u ≤ M)
    (hB : 1 ≤ B) (hg : G ≤ (L^2)^t) (h₁ : 1 ≤ a)
    (ha : (a:ℝ) ≤ max 1 ((u:ℝ)/B)*G) :
    ((D (cubeKey L a)).length:ℝ) ≤ (a:ℝ)^2 * (C*(L:ℝ)^(3*d)) := by sorry

theorem alphabet_one (hD : Whole p C d D) (hl : 1 ≤ L) :
    SwapAction (D (cubeKey L 1)) (32*L^3) 1 1 (Real.exp (-((L^3:ℕ):ℝ))) ∧
    ((D (cubeKey L 1)).length:ℝ) ≤ C*(L:ℝ)^(3*d) := by sorry

end FourierSchur.MainSwap.Direct

end
end

-- Main Physical Installed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      2 ≤ t ∧ 0 < A ∧ InteractionLayerNext.Printed V ∧ bank V t K A s := by sorry

theorem bank.hardware {V : Machine} {t K s : ℕ} {A : ℝ} (h : bank V t K A s) :
    hardware V t K := by sorry

theorem actual_device :
    ∃ (V T : Machine) (t K e : ℕ) (A : ℝ) (s : ℕ),
      2 ≤ t ∧ 0 < A ∧ InteractionLayerNext.Printed V ∧ bank V t K A s ∧
      Fast (fun q => (T q).1) ∧ (∀ q, (T q).1 = reqM q * reqN q ^ e) ∧
      Layer61 V T t K e ∧ Rows52 V T t K e ∧ execution V T K e := by sorry

theorem direct_families : GateBounds.GateTheorem Main.data 5 := by sorry

end FourierSchur.MainPhysical

end
end

-- Main Space Print Issued
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem issue (hv : Generated V) (hp : Bank s V G fee) : Ready.{u} s V G fee := by sorry

def externalFee (R : Polynomial ℕ) (M D L : ℕ) := ratio M D ^ 3 * R.eval L

theorem priced (hp : Published 1 10 growthRate V G R (library s)) :
    Ready.{u} s V G (externalFee R) := by sorry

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
      Published 1 10 growthRate V G R (library E) ∧ Ready.{u} E V G (externalFee R) := by sorry

end FourierSchur.MainInstall.Binary

end
end
