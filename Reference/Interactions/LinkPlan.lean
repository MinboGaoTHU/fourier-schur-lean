import Reference.Interactions.NextBandFinish
import Reference.Interactions.ShareNarrow
import Reference.Discretization.GridGroverInput
import Reference.Interactions.PriceChecked
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.CircuitPrimitives.SmallQFTLog
import Reference.Gaussian.Sign
import Reference.Gaussian.StatePreparation
import Reference.ExteriorPowers.MomentEstimates
import Reference.Interactions.SharePulse
import Reference.TensorPowers.ControlledTransform
import Reference.RowOperations.RowRecursionPathRead
import Reference.RepresentationTheory.YoungClassification
import Reference.Interactions.LedgerNarrow
import Reference.Arithmetic.ConditionalProbabilities
import Reference.HarmonicAnalysis.PieriSpectrum
import Reference.HarmonicAnalysis.HaarDesign
import Reference.Interactions.ApproximateDesigns

-- Interaction Layer Link Plan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual reversible cut plan and the complete two-kind bus.
One mask panel is used throughout each side of the cut. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLink
open QueryCutLevelRows (Cuts)
open InteractionLayerShare (Positive FullFamily stacked)
open InteractionLayerPrice (Plan)
open InteractionLayerNext.BandTree (Cut Bus)
variable {X : Type} {M d D w n i m R g : ℕ} {j : Fin 3}

def commonFee (p M d m R : ℕ) :=
  InteractionLayerCommonPhase.fee M d R + dockFee p M d m R

theorem cut (p : ℕ) (hd : 1 ≤ d) (hw : w ≤ D)
    (hp : ∀ rs : Strips M d, (∀ k, Pick n i (rs k)) → (∀ k, Cuts (rs k)) → Panels rs R)
    (hg : commonFee p M d (i % Nat.clog 2 d) R ≤ g)
    (hi : i < (Nat.clog 2 M+2)*Nat.clog 2 d) {x y : FullFamily M d X}
    (h : ∀ k, x k = y k ∨ Nat.clog 2 k.val.val = n ∧ Cut D w m i j (x k) (y k)) :
    Plan p M d D g (stacked hd x) (stacked hd y) := by sorry

theorem assemble (p : ℕ) (hd : 1 ≤ d) (hD : 0 < D) (hw : w ≤ D)
    (ht : ∀ n ≤ Nat.clog 2 M, InteractionLayerDock.cost p M d n ≤ g)
    (hp : ∀ n ≤ Nat.clog 2 M, ∀ i < (Nat.clog 2 M+2)*Nat.clog 2 d,
      ∀ rs : Strips M d, (∀ k, Pick n i (rs k)) → (∀ k, Cuts (rs k)) → Panels rs R)
    (hc : ∀ l ≤ Nat.clog 2 d, commonFee p M d l R ≤ g) :
    Bus p D w m M d g X hd := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Small Capacity Direct
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform constants in the gate bound for coherent base capacities.
The circuit at a fixed capacity is independent of the width cut. -/
set_option autoImplicit false
set_option maxHeartbeats 510000
noncomputable section
namespace FourierSchur.SmallCapacity
open Model GateBounds SchurSlice
open scoped Classical

theorem direct :
    ∃ C : ℝ, 0 < C ∧ ∃ s : ℕ, ∀ (n : ℕ) (δ : ℝ), 2 ≤ n → 0 < δ → δ ≤ 1/10 →
    ∀ cut : Pairs n → Prop, (fourierTask YoungForm.young (FourierCode.code n) cut).both
      (C*(n:ℝ)^4*Real.log (n/δ)^s) δ := by sorry

theorem narrow_direct :
    ∃ C : ℝ, 0 < C ∧ ∃ s : ℕ, ∀ (n w : ℕ) (δ : ℝ), 2 ≤ n → 0 < δ → δ ≤ 1/10 →
    (narrow Main.data n w).has (C*(n:ℝ)^4*Real.log (n/δ)^s) δ := by sorry

end FourierSchur.SmallCapacity

end
end

-- Recursion Node Tensor Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Apply the physical four-call theorem to the positive-length rows of
the segmented list. This uses the actual coherent capacity-one identity,
rather than charging an unlisted recursive call on that sector. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FourierSchur.RecursionNode
open Recursion GateBounds
open TensorCall (Input exactInput exactOutput)
variable {m W s l : ℕ} {B p A c L X : ℝ}

def activePrice (g : ℕ → ℕ → ℝ) (l : ℕ) := if l ≤ 1 then 0 else g l l

theorem full_slot {tensors : List ℕ} {z : ℕ × ℕ} (hz : z ∈ tensorRows s tensors)
    {calls : List ℕ} (W : ℕ) (g : ℕ → ℕ → ℝ) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ i ∈ childList W s calls tensors, (narrow Main.data i.1 i.2).has (g i.1 i.2) ε) :
    (full Main.data z.2).has (activePrice g z.2) ε := by sorry

theorem alphabet_exp (D : Node m W B) (X : ℝ) {tensors : List ℕ}
    (ht : List.ofFn D.a = tensors) {z : ℕ × ℕ}
    (hz : z ∈ tensorRows (segmentSize (radius m W) X) tensors)
    (hw : W ≤ m) (hm : (m:ℝ) ≤ Real.exp (c*L)) (hb : B ≤ Real.exp (c*L)) :
    (z.1:ℝ) ≤ Real.exp (2*c*L) := by sorry

/-- Each pair in the nonzero part of the actual segmented table has
a bidirectional circuit on the exact dyadic Hamiltonian inputs and outputs.
The bound uses the same per-row reserve summed in node_bill. -/
theorem physical_row (hp : Rank.omega < 2+p) (hA : 0 < A) (hc : 0 < c) :
    ∃ F : ℝ, ∃ E : ℕ, 0 < F ∧
    ∀ {m W : ℕ} {B L X : ℝ} (D : Node m W B)
      {calls tensors : List ℕ}, List.ofFn D.d = calls → List.ofFn D.a = tensors →
      W ≤ m → (m:ℝ) ≤ Real.exp (c*L) → B ≤ Real.exp (c*L) → F*L^E ≤ B → 1 ≤ L →
      ∀ g : ℕ → ℕ → ℝ,
      (∀ i ∈ childList W (segmentSize (radius m W) X) calls tensors,
        (narrow Main.data i.1 i.2).has (g i.1 i.2) (Real.exp (-(A+12)*L))) →
      ∀ z ∈ tensorRows (segmentSize (radius m W) X) tensors, ∀ ha : 2 ≤ z.1, 1 ≤ z.2 →
      ∀ b d : ℕ, 1 ≤ b → (b:ℝ) ≤ L^(2*c) → d ≤ b →
      RoutedBoth (fun x : Input z.2 z.1 b d => exactInput ha x) (fun x => exactOutput ha x)
        (reserve B p g z) (Real.exp (-A*L)) := by sorry

end FourierSchur.RecursionNode

end
end

-- Discrete Gaussian Growth
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary uniformity and a common polynomial accounting for the signed
Gaussian preparation, including all scratch space and amplification rounds. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.DiscreteGaussianGrowth
open Model EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_mul nat_sub)
open SmallUniform (min_fast succ_fast)
open ElementarySize (IsPolynomial const index)
open DiscreteGaussianOracle (work price work_poly price_poly)
open DiscreteGaussianArithmetic (digits)
open DiscreteGaussianMatch (rounds)
open DiscreteGaussianError (extra)
open DiscreteGaussianMain (prepareSigned scratch)

theorem extra_small : Small extra := by sorry

theorem rounds_fast : Fast rounds := by sorry

theorem rounds_cap (c : ℕ) : rounds c ≤ 16*(c+1) := by sorry

def aux (c : ℕ) := scratch (2*c) (digits c+1) (work c)

theorem digits_poly : IsPolynomial digits := by sorry

theorem digits_fast : Fast digits := by sorry

theorem aux_poly : IsPolynomial aux := by sorry

theorem aux_fast : Fast aux := by sorry

def total (c : ℕ) : ℕ :=
  let n := 2*c
  let t := digits c+1
  let p := 16*(c+1)
  aux c + ((2*p+1)*(n^2+n+2*(t^2+t)+(2*price c+1)) +
    p*(28*(n+(t+work c+1))+6))

theorem total_poly : IsPolynomial total := by sorry

theorem bound : ∃ P : Polynomial ℕ, ∀ c, total c ≤ P.eval c := by sorry

theorem space_bound (c : ℕ) : aux c ≤ total c := by sorry

theorem circuit_bound (c : ℕ) (C : Circuit (2*c))
    (D : Circuit (2*c+(digits c+1)+(1+work c)))
    (hc : C.length ≤ (2*c)^2+2*c) (hd : D.length ≤ price c) :
    aux c + (prepareSigned C D (rounds c)).length ≤ total c := by sorry

end FourierSchur.DiscreteGaussianGrowth

end
end

-- Discrete Gaussian Print Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Work space for the printed Gaussian threshold row.  The two window
tests, selection, and final comparison fit the reversible oracle's work
allocation together with the polynomial evaluation circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace FourierSchur.DiscreteGaussianPrint
open DiscreteGaussianArithmetic (entries digits prec fee keepFee windowFee compareFee)
open DiscreteGaussianOracle (work price)

def budget (c h : ℕ) :=
  let w := 2*c
  let d := prec w c (digits c)
  let v := 2*d+4
  let s := 1+7*(w+2)+9
  2+(h+((s+(s+(4*v+4*v)))+((1+9*v)+(1+7*v+9))))

theorem row_budget (q h : ℕ)
    (he : h ≤ ElementaryPolynomial.gates (2*(q+4)) (entries (q+4)) (digits (q+4)) 2) :
    q ≤ budget (q+4) h ∧ budget (q+4) h < DiscreteGaussianOracle.work (q+4) := by sorry

theorem gates_price {c t : ℕ} (ht : t < DiscreteGaussianOracle.work c) :
    12*t+1 ≤ DiscreteGaussianOracle.price c := by sorry

end FourierSchur.DiscreteGaussianPrint

end

-- Small Uniform Tag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The paper's retained-digit comparison, including restoration of all scratch bits -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open SmallCycleControl (bits registers price Digit off mark)
open RoutingCircuit (toBits toBits_val)
open NandCompiler (separate right_inj)
variable {k : ℕ}

def flagged (x : BitVec m) (b : Bool) : Bits (m+1) :=
  join (BitCircuit.code x) (fun _ : Fin 1 => b)

theorem cmp_pad (x : BitVec (n+1)) (b : Bool) (h : n+1+1 ≤ testWidth n) :
    ReachPad h (ket (flagged x b)) =
      ket (Function.update (cmpInput x) (cmpWire n) b) := by sorry

theorem cmp_padded {m : ℕ} (hm : m = n+1) (x d : BitVec m) (h : m+1 ≤ testWidth n) :
    run (cmp n d.toNat) (ReachPad h (ket (flagged x false))) =
      ReachPad h (ket (flagged x (decide (x.toNat < d.toNat)))) := by sorry

theorem off_eq (d : Digit k) : off d = flagged (toBits d) false := by sorry

theorem mark_eq (i d : Digit k) : mark i d = flagged (toBits d) (decide (d.val < i.val)) := by sorry

def flagWidth (k : ℕ) := testWidth (bits k - 1)
def compareDigit (k d : ℕ) := cmp (bits k - 1) d

theorem flag_room (k : ℕ) : registers k ≤ flagWidth k := by sorry

theorem compareDigit_bounds (k d : ℕ) :
    flagWidth k ≤ registers k + price k ∧ (compareDigit k d).length ≤ price k ∧
    1 ≤ (compareDigit k d).length := by sorry

theorem compareDigit_run (hk : 0 < k) (i d : Digit k) :
    run (compareDigit k i.val) (ReachPad (flag_room k) (ket (off d))) =
      ReachPad (flag_room k) (ket (mark i d)) := by sorry

theorem flagWidth_fast : Fast flagWidth := by sorry

theorem uniform_compareDigit {a b : ℕ → ℕ} (ha : Fast a) (hb : Fast b) :
    Uniform parameters (fun q => flagWidth (a q)) (fun q => compareDigit (a q) (b q)) := by sorry

theorem uniform_compareDigit_all :
    Uniform parameters (fun q => flagWidth q.unpair.1)
      (fun q => compareDigit q.unpair.1 q.unpair.2) := by sorry

theorem uniform_compareDigit_inverse :
    Uniform parameters (fun q => flagWidth q.unpair.1)
      (fun q => dagger (compareDigit q.unpair.1 q.unpair.2)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Halving Paid Last
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Four calls of Algorithm 5.2 in the terminal adjoint. Lift the
actual tickets at retained alphabet r−2Δ and appended height Δ. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open RowRecursionPrice (changes delta width retained parameter_eq)
open RowHalving (loss)
open QueryPhysical (Library)
variable {L M r v J Q F : ℕ} {A δ H : ℝ} {lib : Library} {T : Call → List ℕ}

theorem terminal (h : Input L M r v) (hs : Compiled lib L M r v J Q F H δ T) :
    let t := AppendInsert.parameter L (delta L r)
    let a := retained L r
    let d := 2 * delta L r
    let p := d + delta L r
    let w := width M r v
    let pmt := last L M r v T
    (∀ hd, Shift lib M (a+d) v hd t Q δ (pmt r v false)) ∧
    (∀ hd, Shift lib M d w hd t Q δ (pmt d w true)) ∧
    (∀ hd, Shift lib M p w hd t Q δ (pmt p w false)) ∧
    (∀ hd, Shift lib M (a+p) v hd t Q δ (pmt (base L r) v true)) := by sorry

def endCost (L M r v Q : ℕ) (g g' K C : ℝ) (e c : ℕ) :=
  RowRecursion.linearPrice M (2*delta L r) (delta L r) (width M r v) Q Q Q Q
    (3*g+K*(rect L M r v)*(L:ℝ)^e) g' C L c

def cost (L M r v J b Q : ℕ) (A B g g' K C : ℝ) (e c : ℕ) :=
  RowHalving.charge M b J r A B L (fun _ => Q) (fun _ => Q)
    (endCost L M r v Q g g' K C e c)

theorem last_error (hL : 1 ≤ (L:ℝ)) (A : ℝ) :
    allot A L + Real.exp (-(A+1+1)*L) ≤ loss (A+1) L := by sorry

end FourierSchur.RowHalvingPaid

end
end

-- Row Extension Refine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Refine a bill for composite calls to one for the physical devices.
For controlled calls the controller is rebuilt block by block. It
implements the same unitary on the full space and is billed twice on
that one implementation, once at each resolution. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowExtension
open Model QueryPhysical Control ShuffleLift RowRecursionLedger
open RowRecursionBoundary (branches zero_control)
open RowHalvingScale (Bounded)
open QuerySegmentsConjugate (bar bar_twice run_bar)
variable {lib graph : Library} {n i j k F J : ℕ} {c u : Circuit n}
  {l : List ℕ} {H : ℝ} {P Q : ℕ → ℕ}

/-- The ordinary charge and squared device dimensions have separate caps. -/
def Paid (lib : Library) {n : ℕ} (c : Circuit n) (J F : ℕ) (H : ℝ) : Prop :=
  ∃ j ≤ J, ∃ l, Bounded F H l ∧ Billed (Extended lib) c j l

theorem Paid.gates (lib : Library) (c : Circuit n) (H : ℝ) : Paid lib c c.length 0 H := by sorry

theorem Paid.dagger (p : Paid lib c J F H) : Paid lib (Model.dagger c) J F H := by sorry

theorem Paid.conjugate (p : Paid lib c J F H) :
    Paid lib (c.map QuerySegmentsConjugate.gate) J F H := by sorry

theorem Paid.layout {m a : ℕ} (p : Paid lib c J F H) (e : Layout m n a) :
    Paid lib (place e c) J F H := by sorry

theorem Paid.relax {K : ℕ} (p : Paid lib c J F H) (h : J ≤ K) :
    Paid lib c K F H := by sorry

theorem Paid.append {J' F' : ℕ} (p : Paid lib c J F H) (q : Paid lib u J' F' H) :
    Paid lib (c++u) (J+J') (F+F') H := by sorry

def Item (graph lib : Library) (i J F : ℕ) (H : ℝ) : Prop :=
  ∀ n c, graph n i c → Paid lib c J F H

theorem Item.extended (h : Item graph lib i J F H) (e : Extended graph n i c) :
    Paid lib c J F H := by sorry

theorem guard_length (b : Billed (Extended lib) c j l) :
    ∃ D : Circuit (n+1), ∃ k ≤ 22*j, Billed (Extended (Under lib)) D k l ∧
      D.length ≤ 22*c.length ∧
      ∀ x z, run D (branches x z) = branches (run c x) z := by sorry

theorem branches_all (v : Space (n+1)) :
    ∃ x z : Space n, v = branches x z := by sorry

theorem Item.rebuild (h : Item graph lib i J F H) (e : Under graph n i c) :
    ∃ u, run u = run c ∧ Under graph n i u ∧ Paid (Under lib) u (22*J) F H := by sorry

theorem Item.replace (h : Item graph lib i J F H) (e : Extended (Under graph) n i c) :
    ∃ u, run u = run c ∧ Extended (Under graph) n i u ∧ Paid (Under lib) u (22*J) F H := by sorry

def Covers (graph lib : Library) (P Q : ℕ → ℕ) (H : ℝ) (l : List ℕ) : Prop :=
  ∀ i ∈ l, Item graph lib i (P i) (Q i) H

theorem Covers.expand (h : Covers graph lib P Q H l) (b : Billed (Extended graph) c j l) :
    Paid lib c (j + (l.map P).sum) (l.map Q).sum H := by sorry

theorem Covers.replace (h : Covers graph lib P Q H l)
    (b : Billed (Extended (Under graph)) c j l) :
    ∃ u, run u = run c ∧ Billed (Extended (Under graph)) u j l ∧
      Paid (Under lib) u (j + 22*(l.map P).sum) (l.map Q).sum H := by sorry

end FourierSchur.RowExtension

end
end

-- Row Recursion Ledger Linear
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single extension circuit on all coefficient vectors. The register
permutations, prefix, narrow decoder and insertion use ordinary gates.
The two inverse alphabet shifts contribute reversed dimension lists. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionLedger
open Model AppendInsert RectShift QueryPhysical
open RowHalvingScale (Shift Extend TracedMove)
open RowCut (Words)
open CutWidth (cutoff)
open RowRecursionBoundary (packed decoded)
open RowRecursion (entry entry_norm exit_norm grouped linearPrice clean_flag prefix_step
  eight_errors packed_norm)
open GateBounds (narrow)
variable {M r d h w : ℕ} {G δ : ℝ} {lib : Library} {l : List ℕ}

theorem extension_of_step {hu : 1 ≤ r+d} {hs : 1 ≤ r+(d+h)}
    (hd : 2 ≤ d) (hsize : r+(d+h) ≤ 2*M)
    (he : Step lib (fun ψ : Words (Source M r d h w) => ‖ψ‖) (entry hu)
      (fun ψ => ∑ x, ψ x • RectEncoder.output hs (AppendPort.label x)) G δ l) :
    Extend lib M r d h w hu hs G δ l := by sorry

theorem linear (A B : ℝ) (ha : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {lib : Library} {l₁ l₂ l₃ l₄ lE : List ℕ} {M r Δ h w : ℕ} {L g G₁ G₂ G₃ G₄ E η : ℝ},
    7 ≤ L → (M:ℝ) ≤ Real.exp (B*L) → 840+5*B+(A+1) ≤ L →
    ∀ hΔ : 1 ≤ Δ, 8*Δ ≤ r+2*Δ → r+(2*Δ+h) ≤ 2*M →
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let δ := Real.exp (-((A+1)*L))
    1 ≤ v → v ≤ w → 2*Δ*v ≤ M →
    Shift lib M (r+2*Δ) w (by omega) t G₁ δ l₁ →
    Shift lib M (2*Δ) v (by omega) t G₂ δ l₂ →
    Shift lib M (2*Δ+h) v (by omega) t G₃ δ l₃ →
    Shift lib M (r+(2*Δ+h)) w (by omega) t G₄ δ l₄ →
    0 ≤ η → Encoder lib M (2*Δ+h) v (by omega) E η lE →
    (narrow Main.data (2*Δ*v) w).has g (δ/80) →
    Extend lib M r (2*Δ) h w (by omega) (by omega)
      (linearPrice M (2*Δ) h v G₁ G₂ G₃ G₄ E g C L c) (η + Real.exp (-A*L))
      (l₁ ++ l₂.reverse ++ lE ++ l₃ ++ l₄.reverse) := by sorry

end FourierSchur.RowRecursionLedger

end
end

-- Row Recursion Ledger Stage Data
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Typed digit converters at the entrance and exit of the printed
clock/split stage. The residual length is read from the compact digits,
so no residual clock needs to be supplied to the printed splitter. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionLedger.Stage
open AppendRoute BitCircuit RoutingCircuit Model
open AppendInsert (lowerReg)
open RowRecursion (Upper lowerClock)
open RowRecursionSplit
variable {M r d : ℕ}

def old (hd : 2 ≤ d) (i : Upper M r d) :=
  (lowerReg i.1,source hd (leftInput i),source hd (rightInput i))

def before (i : Upper M r d) :=
  ((lowerReg i.1,i.2.1),original (leftInput i),original (rightInput i))

def after (i : Upper M r d) :=
  ((lowerClock i.1,i.2.1),(retained (leftInput i),small (leftInput i)),
    (retained (rightInput i),small (rightInput i)))

def two (M : ℕ) := M * unitPrice M + M * unitPrice M
def withClock (M : ℕ) := readPrice M + (readPrice M + M * unitPrice M)

variable (hd : 2 ≤ d) (hn : r+d ≤ 2*M)
include hd hn

theorem load : From (old (M:=M) (r:=r) hd) before (two M) := by sorry

theorem unload : From (before (M:=M) (r:=r) (d:=d)) (old hd) (two M) := by sorry

theorem recover : From (small (M:=M) (r:=r) (d:=d))
    (fun z => (target hd z).2) (withClock M) := by sorry

theorem finish : From (after (M:=M) (r:=r) (d:=d)) (pairTarget hd)
    (withClock M + withClock M) := by sorry

theorem unfinish : From (pairTarget (M:=M) (r:=r) hd) after (two M) := by sorry

end FourierSchur.RowRecursionLedger.Stage

namespace FourierSchur.RowRecursionLedger.Stage
open AppendRoute BitCircuit RoutingCircuit Model FanInTwo LabelConversion
open AppendInsert (record)
open RowRecursion (Upper lowerClock)
open RowRecursionSplit
variable {M r d n m : ℕ} {A : Type} [BitCircuit.Encoding A]

structure Padded {A : Type} [BitCircuit.Encoding A] {n : ℕ} (h : width A ≤ n) where
  get : A

instance paddedEncoding (h : width A ≤ n) : BitCircuit.Encoding (Padded h) where
  width := n
  code x i := if hi : i.val < width A then code x.get ⟨i.val,hi⟩ else false
  inj := by
    rintro ⟨a⟩ ⟨b⟩ h₀
    congr 1
    apply BitCircuit.Encoding.inj
    funext i
    have he := congrFun h₀ (Fin.castLE h i)
    simp only [Fin.val_castLE,dif_pos i.isLt] at he
    exact he

theorem pad (h : width A ≤ n) : HasCost (fun x : A => (⟨x⟩ : Padded h)) 1 := by sorry

theorem unpad (h : width A ≤ n) : HasCost (fun x : Padded h => x.get) 0 := by sorry

abbrev Block (M : ℕ) := Packed M (Digit M)
abbrev Low (M : ℕ) := Block M × Block M × Fin (M+1) × BitVec 0

def segment (i : Upper M r d) : Low M :=
  (⟨record i.1 false⟩,⟨record i.1 true⟩,i.2.1,0)

def front (hc : width (Low M) ≤ n) (hp : width (Block M) ≤ m) (i : Upper M r d) :=
  ((⟨segment i⟩ : Padded hc),(⟨⟨original (leftInput i)⟩⟩ : Padded hp),
    (⟨⟨original (rightInput i)⟩⟩ : Padded hp))

def back (hc : width (Fin (M+1) × Low M) ≤ n) (hp : width (Block M × Block M) ≤ m)
    (i : Upper M r d) :=
  ((⟨(i.1.1,segment i)⟩ : Padded hc),
    (⟨(⟨retained (leftInput i)⟩,⟨small (leftInput i)⟩)⟩ : Padded hp),
    (⟨(⟨retained (rightInput i)⟩,⟨small (rightInput i)⟩)⟩ : Padded hp))

theorem enter (hc : width (Low M) ≤ n) (hp : width (Block M) ≤ m) :
    From (before (M:=M) (r:=r) (d:=d)) (front hc hp) 5 := by sorry

theorem unenter (hc : width (Low M) ≤ n) (hp : width (Block M) ≤ m) :
    From (front (r:=r) (d:=d) hc hp) before 0 := by sorry

theorem exit (hc : width (Fin (M+1) × Low M) ≤ n) (hp : width (Block M × Block M) ≤ m) :
    From (back (r:=r) (d:=d) hc hp) after 0 := by sorry

theorem unexit (hc : width (Fin (M+1) × Low M) ≤ n) (hp : width (Block M × Block M) ≤ m) :
    From (after (M:=M) (r:=r) (d:=d)) (back hc hp) 5 := by sorry

end FourierSchur.RowRecursionLedger.Stage

/-! The actual input has the upper clock only. Expand the two columns
on the paired masks before adding the full clock. The identity is for
arbitrary linear combinations of source labels, including both clocks. -/
open scoped Classical
namespace FourierSchur.RowRecursionLedger.Stage
open Model NandCompiler BitCircuit
open RectShift (front_ket)
open AppendInsert (Source key Key upperWords restrict)
open AlphabetMask (Paired Pair low mergePair pair_injective)
open RowRecursionSplit (source source_code leftInput rightInput)
open RowRecursion (Upper rawBits liftWords input)
open RowRecursionLength (unclocked)
open RowRecursionBoundary (block_column)
open RectMiddle (front_sum front_smul)
open CutWidthProjection (Inputs)
open RowCut (Words)
open CutLaw (act act_apply)
variable {M r d h w n B : ℕ} {t : ℝ}

abbrev Pairs (x : Source M r d h w) := Paired (restrict r d h x).1.val r d
abbrev Basis (M r d h w : ℕ) := Σ x : Source M r d h w, Pairs x
def index (i : Basis M r d h w) : Upper M r d :=
  ⟨key (r+d) i.1,(restrict r d h i.1).1,i.2⟩

def weight (t : ℝ) (x : Source M r d h w) (z : Pairs x) :=
  HeckeFactor.split (low r d) _ t z (restrict r d h x).2.val

theorem column (hd : 2 ≤ d) (ht : 0 < t) (s : Key M) (q : Inputs M (r+d) w) :
    (∑ z : Paired q.1.val r d, HeckeFactor.split (low r d) q.1.val t z q.2.val •
      ket (code (old hd (⟨s,q.1,z⟩ : Upper M r d)))) =
      RectShift.front (code (AppendInsert.lowerReg s)) (AppendPort.column (by omega) t q) := by sorry

theorem raw_column (hd : 1 ≤ d) (x : Source M r d h w) :
    (∑ i, upperWords M w r d h t i x • ket (rawBits hd i)) =
      ∑ z : Pairs x, weight t x z • ket (rawBits hd (index ⟨x,z⟩)) := by sorry

theorem input_eq (hd : 1 ≤ d) (ψ : Words (Source M r d h w)) :
    input hd t ψ = ∑ x, ψ x • ∑ z : Pairs x,
      weight t x z • ket (rawBits hd (index ⟨x,z⟩)) := by sorry

theorem lift (hd : 2 ≤ d) (ht : 0 < t)
    (hc : Reach (fun i : Basis M r d h w => ket (code (old hd (index i))))
      (fun i => ket (rawBits (d:=d) (by omega) (index i))) B) :
    Reach (unclocked (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) (by omega) t)
      (input (by omega) t) B := by sorry

open RowHalvingScale (Shift)
open QueryPhysical (Library)
open RectRegisters (A)
open RowRecursion (entry entry_norm region)
variable {m : ℕ} {lib : Library} {l : List ℕ} {G δ : ℝ}

theorem shift_first (hu : 1 ≤ r+d) (hd : 2 ≤ d) (hs : r+d ≤ 2*M) (h : ℕ)
    (hδ : 0 ≤ δ) (hc : Shift lib M (r+d) w hu t G δ l) :
    Step lib (fun ψ : Words (Source M r d h w) => ‖ψ‖) (entry hu) (unclocked hu t) G δ l := by sorry

def preCost (M r d n m : ℕ) :=
  192*(two M+5+(0+two M)) +
    3*(width (AppendInsert.Bus M)+(A M (r+d)+A M (r+d))+(n+(m+m)))

def postCost (M d n m : ℕ) :=
  192*(0+(withClock M+withClock M)+(two M+5)) + 3*(n+(m+m)+region M d)

theorem pre (hd : 2 ≤ d) (hn : r+d ≤ 2*M)
    (hc : width (Low M) ≤ n) (hp : width (Block M) ≤ m) :
    Reach (fun i : Upper M r d => ket (code (old hd i)))
      (fun i => ket (code (front hc hp i))) (preCost M r d n m) := by sorry

theorem post (hd : 2 ≤ d) (hn : r+d ≤ 2*M)
    (hc : width (Fin (M+1) × Low M) ≤ n) (hp : width (Block M × Block M) ≤ m) :
    Reach (fun i : Upper M r d => ket (code (back hc hp i)))
      (fun i => ket (rawBits (d:=d) (by omega) i)) (postCost M d n m) := by sorry

end FourierSchur.RowRecursionLedger.Stage

namespace FourierSchur.RowRecursionLedger.Stage
open BitCircuit AppendRoute RowRecursionSplit
open RowRecursion (TagReg region)

theorem fits {M r d n m B : ℕ} (hm : 1 ≤ M) (hn : r+d ≤ 2*M)
    (hb : B + 6*(n+(m+m)) ≤ 100000*(M*(Nat.clog 2 (M+1)+1)^3)) :
    preCost M r d n m + B + postCost M d n m ≤ 2 * fee M := by sorry

end FourierSchur.RowRecursionLedger.Stage

end
end

-- Interaction Layer Link Power
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical bank, both data conversions, the phase preparations
and the length-dependent metadata all fit a single near-linear fee. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FourierSchur.InteractionLayerLink
open BitCircuit
open QueryPulseThreshold (base digits threshold)
open InteractionLayerShare (Clock)
open InteractionLayerCommonPhase (prepare)
open InteractionLayerRoute (forwardFee digitFee)
variable {M d p L t m r R : ℕ} {A : ℝ}

theorem setup (hM : 0 < M) (hp : p ≤ L^t)
    (hk : Nat.clog 2 (M+1) ≤ L^t) (hd : Nat.clog 2 d ≤ L^t)
    (h₀ : 16 ≤ L^t) :
    InteractionLayerShare.loadFee M d (width (Dial p)) + 2 * prepare M d R +
      192 * (digitFee (M+1) + R) ≤ 20000*(M*L^t)+576*R := by sorry

theorem common_power (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : p ≤ L^t) (hn : m ≤ Nat.clog 2 d) (hR : R ≤ M*L^(4*t+27)) :
    commonFee p M d m R ≤ M * L^(4*t+44) := by sorry

theorem bus_power {D w u : ℕ} {X : Type}
    (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : p ≤ L^t) (hR : R ≤ M*L^(4*t+27))
    (hP : ∀ n ≤ Nat.clog 2 M, ∀ i < (Nat.clog 2 M+2)*Nat.clog 2 d,
      ∀ rs : Strips M d, (∀ k, Pick n i (rs k)) → (∀ k, QueryCutLevelRows.Cuts (rs k)) → Panels rs R)
    (hd₀ : 1 ≤ d) (hD : 0 < D) (hw : w ≤ D) :
    InteractionLayerNext.BandTree.Bus p D w u M d (M * L^(4*t+44)) X hd₀ := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Digital Pulse Calls
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 7.2, line 5. Repeating the physical matrix-controlled tensor call

The control word and length stay in the same registers across all calls.
The powers below act on arbitrary joint amplitudes, without measuring
the Hamiltonian or asking the circuit to test its operator norm.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.DigitalPulse
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open TensorCall (Input Raw transform exactInput exactOutput physical)
open SmallAmplifyTM (copies copies_length copies_succ)
open scoped Matrix.Norms.L2Operator ShearGatesPhysical Classical
variable {u b l p d q : ℕ} {B δ : ℝ}

def progress (x : Input l b p d) (j : ℕ) : Input l b p d := by
  let y := transform (fun h => (target d h)^j) x.val
  have drop (h : Block b p) (hh : x.val h = 0) : y h = 0 := by
    funext k
    simp [y,transform,hh]
  refine ⟨y,?_,fun h hh => x.property.2 h (mt (drop h) hh)⟩
  refine Eq.trans ?_ x.property.1
  apply Finset.sum_congr rfl
  intro h _
  by_cases he : x.val h = 0
  · rw [drop h he,he]
  have hu : target d h ∈ unitary (Mat b) :=
    hamiltonian_unitary (x.property.2 h he).1
  exact Finset.sum_congr rfl fun k _ => TensorCall.tensor_mass ((unitary _).pow_mem hu j) (x.val h k)

theorem progress_start (x : Input l b p d) : progress x 0 = x := by sorry

theorem progress_step (hb : 2 ≤ b) (x : Input l b p d) (j : ℕ) :
    exactInput hb (progress x (j+1)) = exactOutput hb (progress x j) := by sorry

theorem repeated_call (hb : 2 ≤ b) (q : ℕ)
    (h : RoutedBoth (fun x : Input l b p d => exactInput hb x) (fun x => exactOutput hb x) B δ) :
    RoutedBoth (fun x : Input l b p d => exactInput hb x)
      (fun x => exactInput hb (progress x q)) (q*B) (q*δ) := by sorry

open Tableaux (Word)
open NandCompiler (ket)
open TensorCall (single fixedSrc vector InputWidth)
open BitCircuit (width code)
open ShuffleLift (slot)
open Control (flat)
open GridFlagAux (turn)

abbrev V (k b : ℕ) := EuclideanSpace ℂ (Word k b)

def basisInput (k : Fin (l+1)) (H : Block b p) (x : V k.val b)
    (hx : ‖x‖ = 1) (hH : IsSelfAdjoint (decode d H) ∧ ‖decode d H‖ ≤ 1) :
    Input l b p d := by
  refine ⟨Pi.single H (single k x.ofLp),?_,?_⟩
  · rw [Finset.sum_eq_single H]
    · rw [Pi.single_eq_same,TensorCall.single_norm]
      change (∑ y, ‖x y‖ ^ 2) = 1
      rw [← EuclideanSpace.norm_sq_eq x,hx,one_pow]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  intro j hj
  by_cases h : j = H
  · subst j
    exact hH
  exact False.elim (hj (Pi.single_eq_of_ne h _))

def packet (hb : 2 ≤ b) (k : Fin (l+1)) (H : Block b p) (x : Word k.val b → ℂ) :
    Space (width (Block b p) + InputWidth l b) :=
  slot (turn (flat _ _)) (code H) (fixedSrc hb k x)

theorem packet_norm (hb : 2 ≤ b) (k : Fin (l+1)) (H : Block b p)
    (x y : Word k.val b → ℂ) :
    ‖packet hb k H x - packet hb k H y‖ =
      ‖(WithLp.toLp 2 (x-y) : V k.val b)‖ := by sorry

theorem packet_progress (hb : 2 ≤ b) (k : Fin (l+1)) (H : Block b p) (x : V k.val b)
    (hx : ‖x‖ = 1) (hH : IsSelfAdjoint (decode d H) ∧ ‖decode d H‖ ≤ 1) (j : ℕ) :
    exactInput hb (progress (basisInput k H x hx hH) j) =
      packet hb k H (SlotBlocks.tensor k.val (target d H ^ j) x.ofLp) := by sorry

theorem packet_start (hb : 2 ≤ b) (k : Fin (l+1)) (H : Block b p) (x : V k.val b)
    (hx : ‖x‖ = 1) (hH : IsSelfAdjoint (decode d H) ∧ ‖decode d H‖ ≤ 1) :
    exactInput hb (basisInput k H x hx hH) = packet hb k H x.ofLp := by sorry

def encodeWord {k : ℕ} (e : Fin u ↪ Fin b) (v : V k u) : V k b :=
  WithLp.toLp 2 (wordInclusion k e *ᵥ v.ofLp)

theorem encodeWord_norm [NeZero u] {k : ℕ} (e : Fin u ↪ Fin b) (v : V k u) :
    ‖encodeWord e v‖ = ‖v‖ := by sorry

/-- A group in a cell meeting the analytic good set. The data vector
    is arbitrary on this length sector. Only the rounded block is retained
    on the matrix control wires of the tensor circuit. -/
structure Group (u b q : ℕ) (η : ℝ) where
  e : Fin u ↪ Fin b
  k : Fin (b^2+1)
  dual : Bool
  t : ℝ
  Z : Mat u
  Y : Mat u
  x : V k.val u
  ht : |t| ≤ 1
  hz : 2 * ‖Z‖ ≤ q
  hs : IsSelfAdjoint Z
  hy : IsSelfAdjoint Y
  hc : ‖Y-Z‖ ≤ η
  hx : ‖x‖ = 1

variable {η : ℝ}

namespace Group

variable (G : Group u b q η)

def control (d : ℕ) := pad G.e G.dual G.t q d G.k.val G.Y

theorem promise (hq : 0 < q) (hm : radius b q d η ≤ 1/2) :
    IsSelfAdjoint (decode d (G.control d)) ∧ ‖decode d (G.control d)‖ ≤ 1 := by sorry

def src (hb : 2 ≤ b) (d : ℕ) :=
  packet hb G.k (G.control d) (encodeWord G.e G.x).ofLp

def dst (hb : 2 ≤ b) (d : ℕ) :=
  packet hb G.k (G.control d)
    (wordInclusion G.k.val G.e *ᵥ SlotBlocks.tensor G.k.val
      (ideal G.dual G.t G.Z) G.x.ofLp)

variable [NeZero u]

def input (hq : 0 < q) (hm : radius b q d η ≤ 1/2) : Input (b^2) b (d+3) d :=
  basisInput G.k (G.control d) (encodeWord G.e G.x)
    ((encodeWord_norm G.e G.x).trans G.hx) (G.promise hq hm)

theorem input_eq (hb : 2 ≤ b) (hq : 0 < q) (hm : radius b q d η ≤ 1/2) :
    exactInput hb (G.input hq hm) = G.src hb d := by sorry

theorem output_error (hb : 2 ≤ b) (hq : 0 < q) (hm : radius b q d η ≤ 1/2) :
    ‖exactInput hb (progress (G.input hq hm) q) - G.dst hb d‖ ≤
      G.k.val * (q * radius b q d η) := by sorry

end Group

variable [NeZero u]

/-- Digital and implementation errors add on the actual initialized wires.
    Every group, including the empty word, uses the same circuit. -/
theorem grouped_call (hb : 2 ≤ b) (hq : 0 < q) (hm : radius b q d η ≤ 1/2)
    (h : RoutedBoth (fun x : Input (b^2) b (d+3) d => exactInput hb x)
      (fun x => exactOutput hb x) B δ) :
    RoutedBoth (fun G : Group u b q η => G.src hb d) (fun G => G.dst hb d)
      (q*B) (q*δ + (b:ℝ)^2 * (q * radius b q d η)) := by sorry

/-- Cost in terms of the four Fourier calls required by Lemma 3.3.
    No uniform printer for those calls is inferred from an instance cost. -/
theorem fourier_cost {τ A c : ℝ} (hτ : Rank.omega < τ) (hA : 0 < A) (hc : 0 < c) :
    ∃ B : ℝ, ∃ C : ℕ, 0 < B ∧
      ∀ (u b q d : ℕ) [NeZero u] (L g η : ℝ) (hb : 2 ≤ b), 0 < q →
      1 ≤ L → (b:ℝ) ≤ Real.exp (c*L) → ((d+3:ℕ):ℝ) ≤ L^c →
      radius b q d η ≤ 1/2 →
      (GateBounds.full Main.data (b^2)).has g (Real.exp (-(A+12)*L)) →
      RoutedBoth (fun G : Group u b q η => G.src hb d) (fun G => G.dst hb d)
        (q * (4*g+B*(b:ℝ)^τ*L^C))
        (q * Real.exp (-A*L) + (b:ℝ)^2 * (q * radius b q d η)) := by sorry

/-- A concrete instantiation with the direct Fourier circuit. Its cost is
    stated separately from the sharper recursive call accounting. -/
theorem direct_cost {τ A c : ℝ} (hτ : Rank.omega < τ) (hA : 0 < A) (hc : 0 < c) :
    ∃ F B : ℝ, ∃ s C : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (u b q d : ℕ) [NeZero u] (L η : ℝ) (hb : 2 ≤ b), 0 < q →
      1 ≤ L → (b:ℝ) ≤ Real.exp (c*L) → ((d+3:ℕ):ℝ) ≤ L^c →
      radius b q d η ≤ 1/2 →
      RoutedBoth (fun G : Group u b q η => G.src hb d) (fun G => G.dst hb d)
        (q * (4*(F*((b^2:ℕ):ℝ)^4 * Real.log (((b^2:ℕ):ℝ) / Real.exp (-(A+12)*L))^s) +
          B*(b:ℝ)^τ*L^C))
        (q * Real.exp (-A*L) + (b:ℝ)^2 * (q * radius b q d η)) := by sorry

/-- A linear budget for the fractional precision. -/
def precision (A c L : ℝ) : ℕ := ⌈(A+4*c+2)*L/Real.log 2⌉₊

theorem precision_upper {A c L : ℝ} (hA : 0 < A) (hc : 0 < c) (hL : 1 ≤ L) :
    ((precision A c L + 3 : ℕ) : ℝ) ≤ ((A+4*c+2)/Real.log 2 + 4)*L := by sorry

theorem precision_bound {A c L : ℝ} (hA : 0 < A) (hL : 1 ≤ L)
    (hb : 2 ≤ b) (hq : 0 < q) (hbe : (b:ℝ) ≤ Real.exp (c*L))
    (hqe : (q:ℝ) ≤ Real.exp (c*L)) (hη : 0 ≤ η)
    (hη' : η ≤ Real.exp (-(A+2*c+2)*L)) (hd : precision A c L ≤ d) :
    radius b q d η ≤ 1/2 ∧
    q*Real.exp (-(A+c+2)*L) + (b:ℝ)^2 * (q * radius b q d η) ≤ Real.exp (-A*L) := by sorry

theorem precision_power {A c L : ℝ} (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L)
    (hL' : (A+4*c+2)/Real.log 2 + 4 ≤ L) :
    ((precision A c L + 3 : ℕ):ℝ) ≤ L^c := by sorry

/-- Exponential accuracy with a fixed linear choice of precision and a
    concrete (nonrecursive) implementation of every Fourier subcall. -/
theorem direct_accurate {τ A c : ℝ} (hτ : Rank.omega < τ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s C : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (u b q : ℕ) [NeZero u] (L η : ℝ) (hb : 2 ≤ b), 0 < q →
      1 ≤ L → (A+4*c+2)/Real.log 2 + 4 ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      0 ≤ η → η ≤ Real.exp (-(A+2*c+2)*L) →
      RoutedBoth (fun G : Group u b q η => G.src hb (precision A c L))
        (fun G => G.dst hb (precision A c L))
        (q * (4*(F*((b^2:ℕ):ℝ)^4 * Real.log (((b^2:ℕ):ℝ) /
          Real.exp (-(A+c+2+12)*L))^s) + B*(b:ℝ)^τ*L^C))
        (Real.exp (-A*L)) := by sorry

end FourierSchur.DigitalPulse

end
end

-- Small Capacity Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Absorb any fixed polynomial capacity threshold into the common
logarithmic factor of the recursion, at exponential accuracy. -/
set_option autoImplicit false
set_option maxHeartbeats 540000
noncomputable section
namespace FourierSchur.SmallCapacity
open GateBounds
variable {n : ℕ} {A L : ℝ}

def error (A L : ℝ) := Real.exp (-((A+5)*L))

theorem error_le (ha : 0 < A) (hl : 2 ≤ L) :
    0 < error A L ∧ error A L ≤ 1/10 ∧ error A L ≤ Real.exp (-(A*L)) := by sorry

theorem log_le (ha : 0 < A) (hn : 2 ≤ n) (hl : 2 ≤ L) (h : Real.log n ≤ L) :
    0 ≤ Real.log (n/error A L) ∧ Real.log (n/error A L) ≤ (A+6)*L := by sorry

theorem absorb (s r : ℕ) {C : ℝ} (hc : 0 < C) (ha : 0 < A) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c → ∀ (n : ℕ) (L : ℝ),
      2 ≤ n → 2 ≤ L → Real.log n ≤ L → (n:ℝ) ≤ L^r →
      C*(n:ℝ)^4*Real.log (n/error A L)^s ≤ n*L^c := by sorry

theorem base (r : ℕ) (ha : 0 < A) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c → ∀ (m w : ℕ) (L : ℝ),
      2 ≤ m → 2 ≤ L → Real.log m ≤ L → (m:ℝ) ≤ L^r →
      (narrow Main.data m w).has (m*L^c) (Real.exp (-(A*L))) := by sorry

end FourierSchur.SmallCapacity

end
end

-- Recursion Node Tensor Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Section 3. Match the two recursive premises of Reduces.step
to the list of all direct and segmented calls. Charge each positive
segment once to the same node's work and error reserves. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FourierSchur.RecursionNode
open Recursion GateBounds
open TensorCall (Input exactInput exactOutput)
variable {m W : ℕ} {B X A p c : ℝ}

theorem supply_children (D : Node m W B) {calls tensors : List ℕ}
    (hc : List.ofFn D.d = calls) (_ht : List.ofFn D.a = tensors)
    (R : ℕ → ℕ → Prop) (hd : ∀ i, R (D.d i) (min W (D.d i)))
    (hs : ∀ l, 2 ≤ l → l ≤ segmentSize (radius m W) X → R l l) :
    ∀ i ∈ childList W (segmentSize (radius m W) X) calls tensors, R i.1 i.2 := by sorry

/-- For every admissible tensor dimension and bit precision, all
nonempty segments have the physical circuit of Lemma 3.3. The two
quantitative conclusions refer to that very same list of requests. -/
theorem segment_bank (hp : Rank.omega < 2+p) (hA : 0 < A) (hc : 0 < c) :
    ∃ F : ℝ, ∃ E : ℕ, 0 < F ∧
    ∀ {m W : ℕ} {B L X : ℝ} (D : Node m W B)
      {calls tensors : List ℕ}, List.ofFn D.d = calls → List.ofFn D.a = tensors →
      W ≤ m → (m:ℝ) ≤ Real.exp (c*L) → B ≤ Real.exp (c*L) → F*L^E ≤ B → 1 ≤ L →
      ∀ g : ℕ → ℕ → ℝ,
      let ε := Real.exp (-((A+2*c)+12)*L)
      (∀ i, (narrow Main.data (D.d i) (min W (D.d i))).has
        (g (D.d i) (min W (D.d i))) ε) →
      (∀ l, 2 ≤ l → l ≤ segmentSize (radius m W) X →
        (narrow Main.data l l).has (g l l) ε) →
      let zs := liveRows (segmentSize (radius m W) X) tensors
      let δ := Real.exp (-(A+2*c)*L)
      (∀ z ∈ zs, ∀ ha : 2 ≤ z.1, ∀ b d : ℕ, 1 ≤ b → (b:ℝ) ≤ L^(2*c) → d ≤ b →
        RoutedBoth (fun x : Input z.2 z.1 b d => exactInput ha x) (fun x => exactOutput ha x)
          (reserve B p g z) δ) ∧
      (∀ G : ℝ, G ≤ m * B → G + invoice g (calls.map (fun i => (i,min W i))) +
        (zs.map (reserve B p g)).sum ≤ D.work p X + D.children X g) ∧
      zs.length * δ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.RecursionNode

end
end

-- Discrete Gaussian Family
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same threshold predicate is used at the physical interface
and in the vector error bound. Only the two smallest supported
precisions use the empty preparation. No global phase is discarded. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.DiscreteGaussianFamily
open Model Model.Generation EffectiveLibraryBits
open NandCompiler (ket zeros)
open DiscreteGaussianError (signedState empty_error)
open DiscreteGaussianGrowth (aux aux_fast total bound space_bound circuit_bound
  digits_fast rounds_fast)
open DiscreteGaussianWindow (actual actual_uniform actual_cost)
open DiscreteGaussianOracle (work work_fast price oracle)
open DiscreteGaussianMain (prepareSigned generated plus_fast)
open DiscreteGaussianMatch (predicate actual_error rounds rounds_pos)
open DiscreteGaussianArithmetic (digits)
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex)
open SmallReflectionTM (Sets)

abbrev regs (c : ℕ) := 2*c+aux c
def orbits (q : ℕ) := 2*(q+4)+(digits (q+4)+1)+(1+work (q+4))
abbrev Tests := ∀ q, Circuit (orbits q)

def Good (D : Tests) : Prop :=
  ∀ q, (D q).length ≤ price (q+4) ∧ Sets (predicate (q+4)) (D q)

theorem tests : ∃ D : Tests, Good D := by sorry

def tail (D : Tests) (q : ℕ) : Circuit (regs (q+4)) :=
  prepareSigned (actual (q+2)) (D q) (rounds (q+4))

def family (D : Tests) := splice regs (tail D)

theorem implementation {D : Tests} (h : Good D) (c : ℕ) :
    aux c + (family D c).length ≤ total c ∧
    (c < 4 → family D c = []) ∧
    (2 ≤ c → ‖run (family D c) (ket (zeros (regs c))) -
      clean (2*c) (aux c) (signedState (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) := by sorry

theorem regs_fast : Fast regs := by sorry

theorem uniform {D : Tests} (hD : Uniform parameters orbits D) :
    Uniform parameters regs (family D) ∧
    Uniform parameters regs (fun c => dagger (family D c)) := by sorry

/-- One family of physical circuits for all precisions, without
assuming a supplied threshold circuit. This statement makes no
uniformity assertion about the choice of threshold circuits. -/
theorem physical_family :
    ∃ (scratch : ℕ → ℕ) (P : Polynomial ℕ)
      (C : ∀ c : ℕ, Circuit (2*c+scratch c)), Fast scratch ∧
      (∀ c, c < 4 → C c = []) ∧
      ∀ c, 2 ≤ c → scratch c + (C c).length ≤ P.eval c ∧
        ‖run (C c) (ket (zeros (2*c+scratch c))) -
          clean (2*c) (scratch c) (signedState (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c)) ∧
        ‖run (dagger (C c)) (clean (2*c) (scratch c) (signedState (2*c))) -
          ket (zeros (2*c+scratch c))‖ ≤ 5 * Grid.spacing (2^(2*c)) := by sorry

end FourierSchur.DiscreteGaussianFamily

end
end

-- Small Uniform Gap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Efficiently inserting the tableau bank before the comparison workspace -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open SmallCycleControl (bits registers price Digit off mark tagged wires)
open Control GridFlagAux ShuffleLift
open NandCompiler (expand)
open Reach (gapLayout pad_back)
variable {k t a : ℕ}

def gapMap (p : ℕ × ℕ) (i : ℕ) := if i < p.1 then i else i+p.2

theorem gapMap_fast : Fast (fun x : (ℕ × ℕ) × ℕ => gapMap x.1 x.2) := by sorry

theorem uniform_gap {w u v : ℕ → ℕ} {C : ∀ q, Circuit (w q)}
    (hC : Uniform parameters w C) (hw : Fast w) (hu : Fast u) (hv : Fast v)
    (h : ∀ q, u q ≤ w q) :
    Uniform parameters (fun q => w q+v q)
      (fun q => place (gapLayout (h q) (v q)) (C q)) := by sorry

theorem gap_run {C : Circuit N} (h : n ≤ N) (x y : Bits n)
    (he : run C (ReachPad h (ket x)) = ReachPad h (ket y)) (v : Space t) :
    run (place (gapLayout h t) C)
      (ReachPad (Nat.add_le_add_right h t) (tagged x v)) =
      ReachPad (Nat.add_le_add_right h t) (tagged y v) := by sorry

def placeCompare (k d : ℕ) :=
  place (gapLayout (flag_room k) (SmallLayer.after k)) (compareDigit k d)

theorem placeCompare_length (k d : ℕ) :
    (placeCompare k d).length = (compareDigit k d).length := by sorry

theorem placeCompare_run (hk : 0 < k) (i d : Digit k) (v : Space (SmallLayer.after k)) :
    run (placeCompare k i.val)
      (ReachPad (Nat.add_le_add_right (flag_room k) _) (tagged (off d) v)) =
      ReachPad (Nat.add_le_add_right (flag_room k) _) (tagged (mark i d) v) := by sorry

theorem uniform_placeCompare {u v : ℕ → ℕ} (hu : Fast u) (hv : Fast v) :
    Uniform parameters (fun q => flagWidth (u q)+SmallLayer.after (u q))
      (fun q => placeCompare (u q) (v q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Off
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Digit-range and zero-flag validity on the entire computational basis

The extra flag is the high bit of one unsigned word, so a single comparison
with k+1 recognizes both requirements even when k+1 is a power of two.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open SmallCycleControl (bits registers Digit off)
open SmallReflectionTM (Sets wire reflect uniform_reflect reflect_length reflect_run reflect_inverse_run)
open SmallBatch (word_iff all_bits digitRoom digitPrice)
open SmallLayer (isWord)
open RoutingCircuit (toBits toBits_val)
variable {k : ℕ}

theorem digit_lt_pow (k : ℕ) : k+1 < 2^registers k := by sorry

theorem off_bits (d : Digit k) :
    off d = BitCircuit.code (BitVec.ofNat (registers k) d.val) := by sorry

theorem off_accept (k : ℕ) (x : BitVec (registers k)) :
    isWord (@off k) (BitCircuit.code x) = decide (x.toNat < k+1) := by sorry

def offTest (k : ℕ) := cmp (bits k) (k+1)

theorem off_sets (k : ℕ) : Sets (isWord (@off k)) (offTest k) := by sorry

theorem off_bounds (k : ℕ) :
    (offTest k).length ≤ digitPrice k ∧ registers k ≤ digitRoom k := by sorry

theorem uniform_offTest : Uniform parameters (fun k => registers k+(1+registers k)) offTest := by sorry

def offPhase (b : Bool) (k : ℕ) := reflect b (offTest k)

theorem uniform_offPhase (b : Bool) :
    Uniform parameters (fun k => registers k+(1+registers k)) (offPhase b) := by sorry

theorem uniform_offPhase_inverse (b : Bool) :
    Uniform parameters (fun k => registers k+(1+registers k)) (fun k => dagger (offPhase b k)) := by sorry

theorem offPhase_action (b : Bool) (k : ℕ) (v : Space (registers k)) :
    let z := clean (registers k) (1+registers k)
    let y := z (SmallReflection.phase (isWord (@off k)) b v)
    run (offPhase b k) (z v) = y ∧ run (dagger (offPhase b k)) (z v) = y := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Halving Paid Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The linear extension charges each of its four changes once and
uses three narrow Fourier calls for each of the two rectangles.
One bound covers ordinary gates in both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingPaid
open AppendRoute (fee)
open RowRecursionChild (cap)
open RowRecursionCosts (length_le split_le boundary_le fee_poly)
open RowRecursion (linearPrice suffixPrice splitPrice insert_le)
open RowRecursionPrice (delta width)
open RowHalvingScale (Input rect data terminal_scale areas base)
open InitCapacity (factor)
open InitSchedule (size)
variable {M d h v r J b Q : ℕ} {A B : ℝ}

theorem linear_le (hm : 1 ≤ M) (hn : d*v ≤ M) (hs : d+h ≤ 2*M)
    (G₁ G₂ G₃ G₄ E g C L : ℝ) (c : ℕ) :
    linearPrice M d h v G₁ G₂ G₃ G₄ E g C L c ≤
      G₁ + (G₂+G₃+G₄+E+3*g+C*(d*v:ℕ)*L^c) + 17*(fee M:ℝ) := by sorry

def extra (M L : ℕ) (A B K C : ℝ) (e c : ℕ) :=
  3*10^53*M*(factor A B * L)^20 + |K| * M*(L:ℝ)^e +
    |C| * M*(L:ℝ)^c + 255000000*(2*|B|+3)^3*M*(L:ℝ)^3

theorem ordinary {L : ℕ} (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hj : J ≤ b) (hw : (b:ℝ)+1 ≤ factor A B * L) (he : size (base L r) J + M ≤ 2^b)
    (Q : ℕ) (g g' K C : ℝ) (e c : ℕ) :
    cost L M r v J b Q A B g g' K C e c ≤
      (2*(J:ℝ)+4)*Q + 3*(g+g') + extra M L A B K C e c := by sorry

end FourierSchur.RowHalvingPaid

end
end

-- Row Recursion Ledger Assembly
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The stopped implementation of Algorithm 5.2 with the actual controlled
bill and a single child at the prescribed local precision. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionLedger
open Model AppendInsert QueryPhysical
open RowHalvingScale (Shift Extend)
open RowCut (Words)
open CutWidth (cutoff)
open RowRecursionBoundary (packed decoded)
open RowRecursion (totalPrice prefix_step eight_errors packed_norm)
open GateBounds (narrow)

theorem assembly (A B : ℝ) (ha : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {lib : Library} {l₁ l₂ l₃ l₄ lE : List ℕ} {M r Δ h w : ℕ} {L g G₁ G₂ G₃ G₄ E : ℝ},
    7 ≤ L → (M:ℝ) ≤ Real.exp (B*L) → 840+5*B+(A+1) ≤ L →
    ∀ hΔ : 1 ≤ Δ, 8*Δ ≤ r+2*Δ → r+(2*Δ+h) ≤ 2*M →
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let δ := Real.exp (-((A+1)*L))
    1 ≤ v → v ≤ w → 2*Δ*v ≤ M →
    Shift lib M (r+2*Δ) w (by omega) t G₁ δ l₁ →
    Shift lib M (2*Δ) v (by omega) t G₂ δ l₂ →
    Shift lib M (2*Δ+h) v (by omega) t G₃ δ l₃ →
    Shift lib M (r+(2*Δ+h)) w (by omega) t G₄ δ l₄ →
    Encoder lib M (2*Δ+h) v (by omega) E δ lE →
    (narrow Main.data (2*Δ*v) w).has g (δ/80) →
    Extend (Under lib) M r (2*Δ) h w (by omega) (by omega)
      (totalPrice M (2*Δ) h v G₁ G₂ G₃ G₄ E g C L c) (Real.exp (-A*L))
      (l₁ ++ l₂.reverse ++ lE ++ l₃ ++ l₄.reverse) := by sorry

end FourierSchur.RowRecursionLedger

end
end

-- Interaction Layer Panel Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Cost of the common bank, with no input-dependent routing or
per-length wiring hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.InteractionLayerPanel
open QueryPulseThreshold (threshold base digits)
open InteractionLayerShare (fetchFee gateCost)
open InteractionLayerRoute (Instruction)
open InteractionLayerNext.BandTree (Bus)
open BitCircuit (width)
variable {M n L t r p D d w u : ℕ} {A : ℝ} {X : Type}

theorem common (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t) (hM : 0 < M)
    (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) (hp : p ≤ L^t)
    (hd₀ : 1 ≤ d) (hD : 0 < D) (hw : w ≤ D) :
    Bus p D w u M d (M * L^(4*t+44)) X hd₀ := by sorry

theorem control_price (hL : threshold A 1 r ≤ L) (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L)
    (t : ℕ) :
    gateCost M (M*L^(4*t+44)) ≤ M*L^(4*t+51) := by sorry

end FourierSchur.InteractionLayerPanel

end
end

-- Digital Pulse Coordinates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 7.2 on cells meeting the good region of Appendix H.1

The matrix used by the physical call depends only on a cell label, the
pulse parameters and the length. The point in the cell is used to
bound the error. The circuit never receives a norm-test bit.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.DigitalPulse
open Model Matrix PulseCoordinate HaarPulse ShearGatesWords ShearGatesNumbers
open scoped Matrix.Norms.L2Operator Classical
variable {b g r N C : ℕ} {L A c : ℝ}

def repeats (L : ℝ) (C : ℕ) : ℕ := ⌈2 * L^C⌉₊
def axes (A c L : ℝ) : ℕ := 2 ^ (2 * precision A c L)
def cellError (r N : ℕ) : ℝ := 2 * Real.sqrt (2 * (r:ℝ)) * Grid.spacing N

theorem repeats_pos (hL : 1 ≤ L) (C : ℕ) : 0 < repeats L C := by sorry

theorem repeats_le (hL : 1 ≤ L) (hc : (C:ℝ)+2 ≤ c) :
    (repeats L C:ℝ) ≤ Real.exp (c*L) := by sorry

theorem axes_neZero (A c L : ℝ) : NeZero (axes A c L) := by sorry

theorem axes_spacing (A c L : ℝ) :
    Grid.spacing (axes A c L) =
      Real.sqrt (2 * Real.pi) * ((2:ℝ)^precision A c L)⁻¹ := by sorry

theorem cellError_nonneg (r N : ℕ) : 0 ≤ cellError r N := by sorry

theorem cellError_precision (hL : 1 ≤ L) (hc : 2 ≤ c)
    (hL' : (A+4*c+2)/Real.log 2 + 4 ≤ L) (hA : 0 < A)
    (hr : 2*r ≤ b) (hb : 2 ≤ b) (he : (b:ℝ) ≤ Real.exp (c*L)) :
    cellError r (axes A c L) ≤ Real.exp (-(A+2*c+2)*L) := by sorry

attribute [local instance] axes_neZero

/-- A value of the retained cell and length controls together with a
    comparison point and an arbitrary normalized word in this sector. -/
structure Cell (g r b C : ℕ) (A c L : ℝ) where
  p : Pulse g r
  a : Fin g
  t : ℝ
  z : Axis g r → ZMod (axes A c L)
  u : Point g r
  k : Fin (b^2+1)
  x : V k.val (2*r)
  hp : ‖p.phase‖ ≤ 1
  ht : |t| ≤ 1
  hu : u ∈ box z
  good : ‖block p a u‖ ≤ L^C
  hx : ‖x‖ = 1

namespace Cell

variable (D : Cell g r b C A c L)

def group (hr : 2*r ≤ b) :
    Group (2*r) b (repeats L C) (cellError r (axes A c L)) where
  e := Fin.castLEEmb hr
  k := D.k
  dual := D.p.which && D.p.dual
  t := D.t
  Z := block D.p D.a D.u
  Y := block D.p D.a (midpoint D.z)
  x := D.x
  ht := D.ht
  hz := (mul_le_mul_of_nonneg_left D.good (by norm_num : (0:ℝ) ≤ 2)).trans (Nat.le_ceil _)
  hs := block_self D.p D.a D.u
  hy := block_self D.p D.a (midpoint D.z)
  hc := box_error D.p D.hp D.a D.z D.hu
  hx := D.hx

theorem control (hr : 2*r ≤ b) :
    (D.group hr).control (precision A c L) =
      pad (Fin.castLEEmb hr) (D.p.which && D.p.dual) D.t
        (repeats L C) (precision A c L) D.k.val (block D.p D.a (midpoint D.z)) := by sorry

theorem promise (hA : 0 < A) (hc : (C:ℝ)+2 ≤ c) (hL : 1 ≤ L)
    (hL' : (A+4*c+2)/Real.log 2 + 4 ≤ L) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (he : (b:ℝ) ≤ Real.exp (c*L)) :
    let H := (D.group hr).control (precision A c L)
    IsSelfAdjoint (decode (precision A c L) H) ∧ ‖decode (precision A c L) H‖ ≤ 1 := by sorry

def src (hr : 2*r ≤ b) (hb : 2 ≤ b) := (D.group hr).src hb (precision A c L)
def dst (hr : 2*r ≤ b) (hb : 2 ≤ b) := (D.group hr).dst hb (precision A c L)

end Cell

variable {X I : Type} [Fintype I] {m n t : ℕ} {B δ : ℝ}

/-- The finite reference register may retain a purification of the cell,
    length, pulse controls and any additional quantum data. -/
structure Branches (I X : Type) [Fintype I] where
  data : I → X
  weight : I → ℂ
  mass : ∑ i, ‖weight i‖^2 = 1

def branches (p : I → Bits t) (v : X → Space n) (x : Branches I X) :=
  TensorCall.controlled p (v ∘ x.data) x.weight

theorem add_reference (p : I → Bits t) (hp : Function.Injective p)
    (v : X → Space n) (w : X → Space m) (hδ : 0 ≤ δ) (h : RoutedBoth v w B δ) :
    RoutedBoth (branches p v) (branches p w) B δ := by sorry

/-- The same circuit implements all allowed matrix controls, times and
    lengths, including their coherent superpositions with a reference.
    The cost shows the four recursive calls of Lemma 3.3 explicitly. -/
theorem cell_cost {τ : ℝ} (hτ : Rank.omega < τ) (hA : 0 < A) (hc : (C:ℝ)+2 ≤ c) :
    ∃ B : ℝ, ∃ D : ℕ, 0 < B ∧
      ∀ (g r b : ℕ) [NeZero r] (L ν : ℝ) (hr : 2*r ≤ b) (hb : 2 ≤ b),
      1 ≤ L → (A+4*c+2)/Real.log 2 + 4 ≤ L → (b:ℝ) ≤ Real.exp (c*L) →
      (GateBounds.full Main.data (b^2)).has ν (Real.exp (-(A+c+2+12)*L)) →
      ∀ (I : Type) [Fintype I] (t : ℕ) (p : I → Bits t), Function.Injective p →
      RoutedBoth (branches p (fun x : Cell g r b C A c L => x.src hr hb))
        (branches p (fun x => x.dst hr hb))
        (repeats L C * (4*ν + B*(b:ℝ)^τ*L^D)) (Real.exp (-A*L)) := by sorry

/-- Direct, nonrecursive construction of the repeated group call at
    exponential accuracy, with all numerical precision choices fixed. -/
theorem cell_explicit {τ : ℝ} (hτ : Rank.omega < τ) (hA : 0 < A) (hc : (C:ℝ)+2 ≤ c) :
    ∃ F B : ℝ, ∃ s D : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (g r b : ℕ) [NeZero r] (L : ℝ) (hr : 2*r ≤ b) (hb : 2 ≤ b),
      1 ≤ L → (A+4*c+2)/Real.log 2 + 4 ≤ L → (b:ℝ) ≤ Real.exp (c*L) →
      ∀ (I : Type) [Fintype I] (t : ℕ) (p : I → Bits t), Function.Injective p →
      RoutedBoth (branches p (fun x : Cell g r b C A c L => x.src hr hb))
        (branches p (fun x => x.dst hr hb))
        (repeats L C * (4*(F*((b^2:ℕ):ℝ)^4 * Real.log (((b^2:ℕ):ℝ) /
          Real.exp (-(A+c+2+12)*L))^s) + B*(b:ℝ)^τ*L^D)) (Real.exp (-A*L)) := by sorry

end FourierSchur.DigitalPulse

end
end

-- Digital Pulse Generator
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The group target is exactly the exponential of the collective J

Use the same single-site matrix units as on the joint data word, and
the same orientation convention as the actual pulse Hamiltonian.
-/
set_option autoImplicit false
set_option maxHeartbeats 760000
noncomputable section
namespace FourierSchur.DigitalPulse
open Finset Matrix NormedSpace ShearGatesNumbers Tableaux
open HighestWeight (powerMatrix powerMatrix_one)
open scoped Matrix.Norms.L2Operator Classical
variable {u b k q d : ℕ} {η t : ℝ} {Z Y : Mat u}

abbrev WordMatrix (k b : ℕ) := Matrix (Word k b) (Word k b) ℂ

theorem site_one (a : Fin k) : siteHom a (1:Mat b) = 1 := by sorry

theorem site_exp (a : Fin k) (X : Mat b) :
    exp (siteHom a X) = siteHom a (exp X) := by sorry

theorem sites_commute {a z : Fin k} (h : a ≠ z) (X Y : Mat b) :
    Commute (siteHom a X) (siteHom z Y) := by sorry

theorem exp_sites (k : ℕ) (X : Mat b) :
    exp (∑ a : Fin k, siteHom a X) = powerMatrix k (exp X) := by sorry

/-- The fixed-length matrix of the collective word unit from (2.8). -/
def unitMatrix (k : ℕ) (i j : Fin b) : WordMatrix k b :=
  Matrix.of (HaarPair.entry i j)

theorem unit_sites (k : ℕ) (i j : Fin b) :
    unitMatrix k i j = ∑ a : Fin k, siteHom a (Matrix.single i j 1) := by sorry

theorem linear_sites (k : ℕ) (X : Mat b) :
    (∑ i, ∑ j, X i j • unitMatrix k i j) = ∑ a : Fin k, siteHom a X := by sorry

/-- At a scalar quadrature point the oscillator entries act by scalars. -/
def J (k : ℕ) (dual : Bool) (Z : Mat b) : WordMatrix k b :=
  Collective.J (Haar.oriented dual (unitMatrix k))
    (fun i j => Z i j • (1 : WordMatrix k b))

theorem J_sites (k : ℕ) (dual : Bool) (Z : Mat b) :
    J k dual Z = -(∑ a : Fin k, siteHom a (signedMatrix dual Z)) := by sorry

theorem word_target (k : ℕ) (dual : Bool) (t : ℝ) (Z : Mat b) :
    powerMatrix k (ideal dual t Z) = exp ((-Complex.I*(t:ℂ)) • J k dual Z) := by sorry

theorem generator_error [NeZero b] [NeZero u] (e : Fin u ↪ Fin b) (dual : Bool) (k : ℕ)
    (hq : 0 < q) (ht : |t| ≤ 1) (hz : 2 * ‖Z‖ ≤ q)
    (hs : IsSelfAdjoint Z) (hy : IsSelfAdjoint Y)
    (hc : ‖Y-Z‖ ≤ η) (hm : radius b q d η ≤ 1/2) :
    ‖wordCall k d (pad e dual t q d k Y)^q * wordInclusion k e -
      wordInclusion k e * exp ((-Complex.I*(t:ℂ)) • J k dual Z)‖ ≤
      k * (q * radius b q d η) := by sorry

/-- The physical output in the repeated-call bound is the initialized
    packet with the complete collective exponential on the word. -/
theorem Group.dst_exponential (G : Group u b q η) (hb : 2 ≤ b) (d : ℕ) :
    G.dst hb d = packet hb G.k (G.control d)
      (wordInclusion G.k.val G.e *ᵥ
        (exp ((-Complex.I*(G.t:ℂ)) • J G.k.val G.dual G.Z) *ᵥ G.x.ofLp)) := by sorry

end FourierSchur.DigitalPulse

end
end

-- Small Capacity Node
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.1, lines 1–4. Instantiate the small-capacity branch of
the physical recursion with no recursive and no tensor-power calls. -/
set_option autoImplicit false
set_option maxHeartbeats 510000
noncomputable section
namespace FourierSchur.SmallCapacity
open GateBounds Recursion
variable {p B ε : ℝ} {n m w : ℕ}

def leaf (m w : ℕ) (hm : 0 < m) (hb : 0 ≤ B) : Node m w B where
  k := 0
  d := Fin.elim0
  j := 0
  a := Fin.elim0
  nontrivial := fun i => Fin.elim0 i
  half := by simp;positivity
  mass := by simp;positivity
  bound := fun i => Fin.elim0 i

theorem empty_sum (f : Fin 0 → ℝ) : (∑ i, f i) = 0 := by sorry

theorem no_calls (hm : 0 < m) (hb : 0 ≤ B) (X : ℝ) (f : ℕ → ℕ → ℝ) :
    (leaf m w hm hb).children X f = 0 := by sorry

theorem work (hm : 0 < m) (hb : 0 ≤ B) (p X : ℝ) :
    (leaf m w hm hb).work p X = m*B := by sorry

theorem small_node (hp : 0 < p) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c → ∀ (n : ℕ) (ε : ℝ),
    2 ≤ n → 0 < ε → ε ≤ 1/10 → let L := Real.log (2*n/ε)
    ∀ m w : ℕ, 2 ≤ m → m ≤ n → (m:ℝ) ≤ (L^5)^4 →
    ∃ D : Node m w (L^c), D.k = 0 ∧ D.j = 0 ∧
      ∀ (X : ℝ) (g e : ℕ → ℕ → ℝ), (narrow Main.data m w).both
        (D.work p X+D.children X g) (localError n ε p+D.children X e) := by sorry

end FourierSchur.SmallCapacity

end
end
