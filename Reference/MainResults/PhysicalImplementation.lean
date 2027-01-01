import Reference.Hecke.Algebra
import Mathlib.Algebra.Order.Archimedean.Basic
import Reference.Foundations.MatrixMultiplication
import Reference.CircuitPrimitives.FockUnitaryPulseFull
import Reference.RowOperations.RowRecursionSplitLength
import Reference.Interactions.LedgerNarrow
import Reference.PulseCircuits.RegisterLoadingFrontTM
import Reference.RowOperations.RowHalvingScaleLayer
import Reference.AlphabetCircuits.Generators
import Reference.ExteriorPowers.ExteriorFlowAdjoint
import Reference.ExteriorPowers.ExteriorHaarOpen
import Reference.PulseGeneration.EdgePhysical
import Reference.AlphabetCircuits.SignalPort
import Reference.SparsePulses.BridgeTrajectory
import Reference.SparsePulses.SampleFull

-- Main Physical Improve
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A fixed integral number of square-root extractions suffices for
each round. The number of rounds is independent of all input sizes. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.MainPhysical.Improve

def delta (k : ℕ) := (1/2:ℝ)^k
def step (p₀ : ℝ) (k : ℕ) (p : ℝ) :=
  max (p₀+delta k) ((1-delta k/2)*p)

theorem bounds (k : ℕ) :
    0 < delta k ∧ delta k ≤ 1 ∧ 0 < 1-delta k/2 ∧ 1-delta k/2 < 1 := by sorry

theorem select {p₀ q : ℝ} (h : p₀ < q) : ∃ k : ℕ, p₀+delta k < q := by sorry

theorem iterate_estimate {p₀ : ℝ} (h : 0 ≤ p₀) (k n : ℕ) :
    0 ≤ (step p₀ k)^[n] 6 ∧
    (step p₀ k)^[n] 6 ≤ max (p₀+delta k) ((1-delta k/2)^n*6) := by sorry

theorem finite {p₀ q : ℝ} (hp : 0 ≤ p₀) (hq : p₀ < q) :
    ∃ k n : ℕ, p₀+delta k < q ∧ (step p₀ k)^[n] 6 < q := by sorry

theorem close {P : ℝ → Prop} {p₀ q : ℝ} (hp : 0 ≤ p₀) (hq : p₀ < q)
    (first : P 6) (next : ∀ k : ℕ, ∀ p, 0 ≤ p → P p → P (step p₀ k p)) :
    ∃ p, 0 ≤ p ∧ p < q ∧ P p := by sorry

end FourierSchur.MainPhysical.Improve

end
end

-- Main Physical Rounds
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.MainPhysical.Improve

theorem last {τ : ℝ} (hτ : Rank.omega < τ) :
    ∃ (p₀ : ℝ) (k n : ℕ), 0 < p₀ ∧ Rank.omega < 2+p₀ ∧
      (∀ m : ℕ, 0 < (step p₀ k)^[m] 6) ∧
      2 + step p₀ k ((step p₀ k)^[n] 6) < τ := by sorry

end FourierSchur.MainPhysical.Improve

end
end

-- Query Narrow Tables
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every query and every intermediate layer obey the promise of §6, on
the physical control/word registers. No pulse oracle or circuit hypothesis
occurs in the construction of these tables. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
noncomputable section
open scoped Classical
namespace FourierSchur.QueryNarrow
open PrefixCoordinates QuerySegmentsLayer QuerySegmentsRows QuerySegmentsSession
open QuerySegmentsFlags QuerySegmentsTargets TwoGroupsCoherent QueryPulseThreshold
open PhaseLogCalls QueryPulse

variable {k d w L M D r n t : ℕ} {A : ℝ} {X J : Type}
  [Fintype J] [Nonempty J] [Nonempty (Fin d)]

theorem propagate {m : ℕ} (h : J → ℝ) (ys : Query → List (Layer J k d w m))
    (l : List Query)
    (hs : ∀ q ∈ l, ∀ f : X → J → Full k d, OnBasis w f → Width (ys q) f)
    (v : X → J → Full k d)
    (hv : Ready h (family k d) (domain w) l v) :
    Ready h (family k d) (fun q f => Width (ys q) f) l v := by sorry

theorem tables (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)
    (ha : 0 ≤ A) (hl : threshold (A+6) 1 r ≤ L) (hk : 0 < k)
    (hM : k ≤ M) (hm : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hd : d ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (h : J → ℝ) (hh : ∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r)
    (l : List Query) (hi : Inside (-1) l) :
    ∃ ys : Query → Layers J k d w L r A,
      (∀ q ∈ l, WellFormed P X D L r A (ys q)) ∧
      (∀ q ∈ l, ∀ j, total (ys q) j = op k d (family k d (branch h q j).parameter)) ∧
      ∀ v : X → J → Full k d, Ready h (family k d) (domain w) l v →
        Ready h (family k d) (fun q f => Width (ys q) f) l v := by sorry

end FourierSchur.QueryNarrow

end
end

-- Query Narrow Promises
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Section 6.1, proof of the intermediate promises in the whole
phase-corrected script. Both the timing tables and the retained parameter
are independent of the input vector. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
noncomputable section
open scoped Classical
namespace FourierSchur.QueryNarrow
open PrefixCoordinates QuerySegmentsLayer QuerySegmentsSession QuerySegmentsFlags
open QuerySegmentsTargets TwoGroupsCoherent QueryPulseThreshold QueryPulse
open PhaseLogCalls PhaseLogRetained QueryCapacityPack

variable {k d w M D r n t : ℕ} {A : ℝ} {X J : Type}
  [Fintype J] [Nonempty J] [Nonempty (Fin d)]

theorem promises (e : Fin n ≃ Sites k) {τ : J → Model.Bits t} (hτ : Function.Injective τ)
    (ha : 0 ≤ A) :
    let P := QueryCapacityPack.embed d e hτ
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℕ, threshold (A+6) 1 r ≤ L → B ≤ L →
    0 < k → k ≤ M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 → w ≤ D → d ≤ D →
    (D:ℝ) ≤ Real.exp L → ∀ h : J → ℝ, (∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r) →
    ∃ (l : List Query) (ys : Query → Layers J k d w L r A),
      RealEncoding P ∧ l.length ≤ L^3 ∧ Inside (-1) l ∧
      (∀ q ∈ l, WellFormed P X D L r A (ys q)) ∧
      (∀ q ∈ l, ∀ j, total (ys q) j = op k d (family k d (branch h q j).parameter)) ∧
      ∀ x : X → Coeff J k d, (∀ i, energy (x i) ≤ 1) →
        (∀ i j a, w < Tableaux.width a.1.val → x i j a = 0) →
        Ready h (family k d) (fun q f => Width (ys q) f) l (fun i => data (fun _ => 0) (x i)) ∧
        Close (fun i => pack P (fun j => op k d
          (run (family k d) (l.map (scale (-(h j))))) (data (fun _ => 0) (x i) j)))
          (fun i => pack P (data h (x i))) 0 (Real.exp (-A*L)) := by sorry

end FourierSchur.QueryNarrow

end
end

-- Pulse Slot Bank Join Sector
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single length sector with the graded cost of every tensor call. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLength
open PrefixCoordinates QuerySegmentsLayer QuerySegmentsSession QuerySegmentsBank
open QuerySegmentsTargets QueryPulseThreshold QueryPhysical QueryPulse
open PhaseLogCalls (Query Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)
open TwoGroupsCoherent (family)
open QuerySegmentsRotation (source)
open QueryCapacityPack (embed real_encoding)
variable {k d w M D L r G R t n p : ℕ} {A δ h : ℝ} {lib : Library} {X : Type}

variable [Nonempty (Fin d)]

theorem charged_sector (ha : 0 ≤ A) (hl : threshold (A+4+6) 1 r ≤ L)
    (hk : 0 < k) (hkM : k ≤ M) (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hb : Bank lib (callBits L (A+4+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t)
    (hi : Inside (-1) (program n p (-1))) :
    ∃ ys : Query → Layers Unit k d w L r (A+4),
      (∀ q ∈ program n p (-1), WellFormed (carrier k d) X D L r (A+4) (ys q)) ∧
      ((∀ q ∈ program n p (-1), QuerySegmentsSession.Priced (carrier k d) X M D L r t (A+4) (ys q)) →
        ∀ x : X → QuerySegmentsTargets.Coeff Unit k d, (∀ i, energy (x i) ≤ 1) →
        (∀ i j a, w < Tableaux.width a.1.val → x i j a = 0) →
        InteractionLayerPrice.Paid lib (fun i => start (x i))
          (fun i => stop ((program n p (-1)).map (scale (-h))) (x i))
          (bill M L r t A (program n p (-1))) (bill M L r t A (program n p (-1)))
          (InteractionLayerPrice.peak M D G)
          ((program n p (-1)).length * Real.exp (-(A+4)*L))) := by sorry

end FourierSchur.InteractionLayerLength

end
end

-- Pulse Slot Bank Join Sectors
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same typed phase program is selected before the input
at all lengths. Its price components retain the original denominator D. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLength
open QuerySegmentsSession QuerySegmentsBank QueryPulseThreshold
open QuerySegmentsTargets (data energy)
open QueryPhysical (TwoWay Library)
open PhaseLogCalls (Query Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)
open TwoGroupsCoherent (family)
open SmallCapacity (Approx)
variable {M d w D L r G R t n p : ℕ} {A δ h : ℝ} {lib : Library}

variable [Nonempty (Fin d)]

theorem charged_sectors (ha : 0 ≤ A) (hl : threshold (A+4+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hb : Bank lib (callBits L (A+4+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t)
    (hi : Inside (-1) (program n p (-1))) :
    ∃ ys : Schedule M d w L r A, Valid D (program n p (-1)) ys ∧
    (Paid D t (program n p (-1)) ys → ∀ k : Fin (M+1), 0 < k.val →
      InteractionLayerPrice.Paid lib (fun x : UnitInput M d w => small k.val (encoded 1 (extend x.val) k))
        (fun x => small k.val (applied ((program n p (-1)).map (scale (-h))) (extend x.val) k))
        (bill M L r t A (program n p (-1))) (bill M L r t A (program n p (-1)))
        (InteractionLayerPrice.peak M D G)
        ((program n p (-1)).length * Real.exp (-(A+4)*L))) := by sorry

end FourierSchur.InteractionLayerLength

end
end

-- Pulse Slot Bank Join Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The direct multi-length construction also accepts an arbitrary
device rate. The sector certificates still have the separate bills.
The direct composition keeps its explicit overhead per length. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLength
open Model NandCompiler BitCircuit RectShift
open SmallCapacity (Approx)
open SmallCycleControl (off)
open SchurControl (store)
open PhaseLogCalls (Query)
open QueryPhysical (TwoWay)
open RectRegisters (A)
open AppendPort (column)
open CutWidthProjection (Inputs)
variable {M d w k G : ℕ} {δ ε h : ℝ} {X : Type}

open QuerySegmentsSession QuerySegmentsBank QueryPulseThreshold
open QueryPhysical (Library)
open PhaseLogCalls (Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)

theorem charged_joint {a : ℝ} (ha : 0 ≤ a) :
    ∃ B : ℝ, 0 < B ∧ ∀ {L r : ℕ}, threshold (a+4+6) 1 r ≤ L →
      B ≤ L → ∃ n p : ℕ, Odd p ∧ (program n p (-1)).length ≤ L^3 ∧
      Inside (-1) (program n p (-1)) ∧
      ∀ {M d w D G R t : ℕ} [Nonempty (Fin d)] {δ h : ℝ} {lib : Library},
      ∀ hd : 2 ≤ d, (M:ℝ) ≤ Real.exp L → M ≤ D^2 → w ≤ D → (D:ℝ) ≤ Real.exp L →
      (-1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r) →
      Bank lib (callBits L (a+4+6) 1 r) M d D G R δ →
      δ ≤ Real.exp (-callExponent (a+4+6) 1 r * L) →
      2 ≤ t → G ≤ L^t →
      ∃ ys : Schedule M d w L r a, Valid D (program n p (-1)) ys ∧
        (Paid D t (program n p (-1)) ys →
          (∀ k : Fin (M+1), 0 < k.val →
            InteractionLayerPrice.Paid lib (fun x : UnitInput M d w => small k.val (encoded 1 (extend x.val) k))
              (fun x => small k.val (applied ((program n p (-1)).map (scale (-h))) (extend x.val) k))
              (bill M L r t a (program n p (-1))) (bill M L r t a (program n p (-1)))
              (InteractionLayerPrice.peak M D G)
              ((program n p (-1)).length * Real.exp (-(a+4)*L))) ∧
          AppendPort.Change M d w (by omega) (Real.exp (-Real.pi*h))
            (directPrice M d (bill M L r t a (program n p (-1)) +
              bill M L r t a (program n p (-1))*R)) (Real.exp (-a*L))) := by sorry

end FourierSchur.InteractionLayerLength

end
end

-- Group Pulse Coherent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithms 7.1 and 7.2. Coherent times with the grouped length test

The continuously generated group factors are individually controlled
by the exact length test. This comparison includes the retained seed
and an arbitrary reference, prior to discretization of the fields.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 3500
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarDynamics HaarFinalParam PaddedPhysical
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {k l g r K d L c h n : ℕ} {a A C : ℝ}

def groupDifference (k l g r L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b)
    (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ) :
    States k l g r →ₗ[ℂ] Space k l g r D.n :=
  let n := repetitions L (A+1) a
  let σ := PaddedTime.scale y n
  let T := groupWord k l D.n L countPower (chosen r hg dual) (schedule L dual y) σ
  let e := preparation k l g r dual D
  let U := QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y
  (T^n).comp e - e.comp U.toLinearMap

theorem groupDifference_apply (L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b)
    (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ) (ψ : States k l g r) :
    let n := repetitions L (A+1) a
    let σ := PaddedTime.scale y n
    let T := groupWord k l D.n L countPower (chosen r hg dual) (schedule L dual y) σ
    groupDifference k l g r L A a hg dual D y ψ =
      (T^n) (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) -
        prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D
          (QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y ψ) := by sorry

variable [NeZero g] [NeZero r]

theorem groupLoop_scaled
    (hg : g = Moments.groupCount K (bits L countPower d)) (hr : r = Moments.groupSize K (bits L countPower d))
    (dual : Bool) (D : Haar.Design (g*r))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hA : Real.exp (((A+1)+1+countPower+1)+4*(a+1)) ≤ L)
    (hd : 1 ≤ d) (he : (2*(countPower+4+smallPower ((A+1)+1) (a+1)*4))^2 ≤ L)
    (y : ℝ) (hy : |y| ≤ ((g*r:ℕ):ℝ)/d) (ψ : States k l g r)
    (hψ : SetZero ψ) :
    ‖groupDifference k l g r L A a (chosen_count hg) dual D y ψ‖ ≤ ‖ψ‖ * Real.exp (-A*L) := by sorry

theorem groupLoop_coherent {I : Type*}
    (hg : g = Moments.groupCount K (bits L countPower d)) (hr : r = Moments.groupSize K (bits L countPower d))
    (dual : Bool) (D : Haar.Design (g*r))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hA : Real.exp (((A+1)+1+countPower+1)+4*(a+1)) ≤ L)
    (hd : 1 ≤ d) (he : (2*(countPower+4+smallPower ((A+1)+1) (a+1)*4))^2 ≤ L)
    (y : I → ℝ) (hy : ∀ i, |y i| ≤ ((g*r:ℕ):ℝ)/d) (ψ : I → States k l g r)
    (hψ : ∀ i, SetZero (ψ i)) (hn : HasSum (fun i => ‖ψ i‖^2) 1) :
    let v := fun i => groupDifference k l g r L A a (chosen_count hg) dual D (y i) (ψ i)
    (Summable fun i => ‖v i‖^2) ∧ Real.sqrt (∑' i, ‖v i‖^2) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.HaarTail

end
end

-- Exterior Haar Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The trace identity and H.1 with absolute constant 60, including empty and partial words. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}

variable {dual : Bool}

theorem partial_product {f : Fin 2 → Option (Fin 2)} (hf : Numerical.Partial f)
    (A : Fin 2 → Haar.Mat g) (B : Fin 2 → Haar.Mat r)
    (ha : ∀ i j, f i = some j → IsContraction (A i))
    (hb : ∀ i j, f i = some j → IsContraction (B i)) :
    ExteriorFlow.Product (generators k l g r dual) 0 0
      (Matrix.of fun i j => Numerical.partialBlock f A B i j • 1) := by sorry

theorem trace_gram {I H : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (X : Matrix I I (Module.End ℂ H)) (v : H) :
    inner ℂ v (Matrix.trace (Xᴴ * X) v) = ((∑ i, ∑ j, ‖X i j v‖^2 : ℝ) : ℂ) := by sorry

theorem evaluation_trace (D : Design (g*r)) (ψ : States k l g r) (X : Word k l g r) :
    (∑ z, inner ℂ (seed dual D ψ z)
      (Matrix.trace (Xᴴ * X) (seed dual D ψ z))) =
        ((‖evaluate dual D ψ X‖^2 : ℝ) : ℂ) := by sorry

theorem h_one_trace [NeZero g] [NeZero r] {D : Design (g*r)} {X : Word k l g r}
    (h : ExteriorFlow.Product (generators k l g r dual) d u X)
    (hR : FullRegime m D) (hdm : d ≤ m+1)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (∑ z, inner ℂ (seed dual D ψ z)
      (Matrix.trace (Xᴴ * X) (seed dual D ψ z))) =
      ((‖evaluate dual D ψ X‖^2 : ℝ) : ℂ) ∧
    ‖evaluate dual D ψ X‖ ^ 2 ≤ 2 * ((g*r:ℕ):ℝ) * (60*d:ℝ)^(60*d) * (g:ℝ)^(2*u) := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Haar Isometry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact isometry of the seeded exterior state at every pulse prefix, including arbitrary references. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}

open ExteriorFlow (measured)
variable (dual : Bool) (D : Design (g*r)) (H : ℕ → Op (W k l g r)) (t : ℕ → ℝ)
    (h : ℕ)

theorem sqrt_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {p : ℝ} (hp : 0 ≤ p) (ψ φ : E) :
    inner ℂ ((Real.sqrt p : ℂ) • ψ) ((Real.sqrt p : ℂ) • φ) = (p:ℂ) * inner ℂ ψ φ := by sorry

theorem seed_inner (ψ φ : States k l g r) :
    (∑ z, inner ℂ (seed dual D ψ z) (seed dual D φ z)) = inner ℂ ψ φ := by sorry

theorem isometric_seed (ψ : States k l g r) :
    (∑ z, ‖seed dual D ψ z‖^2) = ‖ψ‖^2 := by sorry

theorem run_norm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (G : ℕ → Op E) (hG : ∀ i < h, IsSelfAdjoint (G i)) (x : E) :
    ‖ExteriorFlow.run G t x h‖ = ‖x‖ := by sorry

theorem prefix_norm (hH : ∀ i < h, IsSelfAdjoint (H i)) (ψ : States k l g r) :
    ‖measured H t h (seed dual D ψ) 1‖ = ‖ψ‖ := by sorry

def prefixIsometry (hH : ∀ i < h, IsSelfAdjoint (H i)) :
    States k l g r →ₗᵢ[ℂ] FockUnitary.Multi (Fin D.n) (W k l g r) where
  toLinearMap := measuredAction dual D H t h 1
  norm_map' ψ := prefix_norm dual D H t h hH ψ

theorem reference_unit {I : Type*} (hH : ∀ i < h, IsSelfAdjoint (H i))
    (x : I → States k l g r) (hx : HasSum (fun i => ‖x i‖^2) 1) :
    HasSum (fun i => ‖measured H t h (seed dual D (x i)) 1‖^2) 1 := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Haar Adjoint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical generators and all nested products are closed under taking adjoints. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}

variable (k l g r : ℕ) (dual : Bool)

theorem data_adjoint (w : Bool) :
    (dataWord k l g r dual w)ᴴ = dataWord k l g r dual w := by sorry

theorem field_adjoint (q : Bool) :
    (fieldWord k l g r q)ᴴ = fieldWord k l g r q := by sorry

theorem num_adjoint (N : Numerical g r) :
    (num N k l)ᴴ = num N.dagger k l := by sorry

variable {k l g r dual}

theorem pin_adjoint (X : Word k l g r) :
    ((generators k l g r dual).pin X)ᴴ = (generators k l g r dual).pin Xᴴ := by sorry

theorem adjoint_product {X : Word k l g r}
    (h : ExteriorFlow.Product (generators k l g r dual) d u X) :
    ExteriorFlow.Product (generators k l g r dual) d u Xᴴ := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Haar All
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Initial moments for arbitrary spectator coordinates, including infinite square-summable families. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}

variable (dual : Bool) (D : Design (g*r)) (X : Word k l g r)

def evaluateLinear : States k l g r →ₗ[ℂ] Total k l g r D where
  toFun ψ := evaluate dual D ψ X
  map_add' ψ φ := by
    apply PiLp.ext
    intro ij
    exact map_add (measuredAction dual D (fun _ => 0) (fun _ => 0) 0 (X ij.1 ij.2)) ψ φ
  map_smul' z ψ := by
    apply PiLp.ext
    intro ij
    exact map_smul (measuredAction dual D (fun _ => 0) (fun _ => 0) 0 (X ij.1 ij.2)) z ψ

variable {dual D X} [NeZero g] [NeZero r]

theorem reference_bound {I : Type*} (h : ExteriorFlow.Product (generators k l g r dual) d u X)
    (hR : FullRegime m D) (hd : d ≤ m+1) (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (ψ : I → States k l g r) (hψ : HasSum (fun i => ‖ψ i‖ ^ 2) 1) :
    (Summable fun i => ‖evaluate dual D (ψ i) X‖ ^ 2) ∧
    (∑' i, ‖evaluate dual D (ψ i) X‖ ^ 2) ≤
      2 * ((g*r:ℕ):ℝ) * (60*d:ℝ)^(48*d) * (g:ℝ)^(2*u) := by sorry

theorem finite_reference_bound {I : Type*} [Fintype I]
    (h : ExteriorFlow.Product (generators k l g r dual) d u X)
    (hR : FullRegime m D) (hd : d ≤ m+1) (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (ψ : I → States k l g r) (hψ : (∑ i, ‖ψ i‖ ^ 2) = 1) :
    (∑ i, ‖evaluate dual D (ψ i) X‖ ^ 2) ≤
      2 * ((g*r:ℕ):ℝ) * (60*d:ℝ)^(48*d) * (g:ℝ)^(2*u) := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Pulse Slot Sparse Cap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Add all the physical scratch errors on one register in implementation order. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

variable {g r n : ℕ}
open HaarFinalParam HaarQuadrature

theorem reference_budget [NeZero r] (hg : ∃ e : ℕ, g = 2^e)
    (hk : k ≤ K) (hl : l ≤ K) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N) (hu : works hr hb hw U g q δ)
    (dual : Bool) (y : PulseChoice) (ht : |t| ≤ 1) (hδ : 0 ≤ δ)
    (e : n ≤ M) (A : W k l g r → Space n) (C : Fin g → Circuit M)
    (hC : ∀ j v, ‖defect (C j) e (A v)
      (A (guardedBlock k l (chosen r hg dual y) b t j v))‖ ≤
        groupCost hr hb hw U hg j dual y hk hl t v) (v : W k l g r) :
    let op := chosen r hg dual y
    ‖defect ((List.finRange g).flatMap C) e (A v) (A (groupedPulse k l op b t v))‖ ≤
      g * groupBudget k l op b q τ δ v := by sorry

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Signal Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The explicit list preserves the faithful row relation of a digital pulse -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.OriginalAlphabet.SignalCopy
open Model PulseSlot PulseCompact
open BitCircuit (width)
variable {K k m b w κ τ N M : ℕ}

theorem nonempty (r κ τ : ℕ) : 1 ≤ width (Signals r κ τ) := by sorry

theorem row_room (e : PulseSlot.rowWidth k m b w κ τ ≤ M) : width (Signals (2^w) κ τ) ≤ M := by sorry

def sheltered (e : PulseSlot.rowWidth k m b w κ τ ≤ M) (V : Circuit M) :=
  protect (nonempty (2^w) κ τ) (row_room e) V

theorem row_protection (e : PulseSlot.rowWidth k m b w κ τ ≤ M) (V : Circuit M) :
    protectedRow (signalWire e) V (sheltered e V) := by sorry

theorem faithful_action (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : PulseSlot.rowWidth k m b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V) :
    (sheltered e V).length = V.length + 2*width (Signals (2^w) κ τ) ∧
    protectedRow (signalWire e) V (sheltered e V) ∧
    faithful hr hb h U (e.trans (Nat.le_add_right _ _)) (sheltered e V) := by sorry

end FourierSchur.OriginalAlphabet.SignalCopy

end
end

-- Pulse Slot Sparse Modes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! In the sparse regime r = 1. One address holds the four coordinates
of one oscillator group. Keep all four digits, including dormant ones. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.PulseSlot.Sparse
open Model BitCircuit RoutingRecord HaarDynamics PulseCoordinate
open PulseSparse PulseSparsePlace ShearGatesDigits LabelRankBits
open scoped Classical
variable {p κ τ : ℕ}

def modeMap (p κ : ℕ) : Cells p 0 κ ≃ Modes p (4*κ) where
  toFun z := modeWords (fun i => toWord ((toMod κ).symm (z i)))
  invFun x i := toMod κ (digit (unfuse (x i.1.2.1) (i.1.1,i.2)))
  left_inv z := by
    funext i
    rcases i with ⟨⟨a,t,h,j⟩,b⟩
    have hh : h = 0 := by apply Fin.ext; simp only [Fin.val_zero]; omega
    have hj : j = 0 := by apply Fin.ext; simp only [Fin.val_zero]; omega
    subst h j
    simp only [modeWords,unfuse_fuse]
    exact (toMod κ).apply_symm_apply _
  right_inv x := by
    funext a
    change fuse (fun i => toWord ((toMod κ).symm
      (toMod κ (digit (unfuse (x a) (i.1,i.2)))))) = x a
    simp only [RingEquiv.symm_apply_apply]
    exact fuse_unfuse _

theorem signal_match (a : Word p) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Cells p 0 κ) :
    signal (header dual y v) (modeMap p κ z a) = signals (w:=0) a dual y v z := by sorry

theorem axis_read (z : Cells p 0 κ) (a : Word p) (i : Bool × Bool) :
    toMod κ (digit (unfuse (modeMap p κ z a) i)) = z (axis a i) := by sorry

end FourierSchur.PulseSlot.Sparse

end
end
