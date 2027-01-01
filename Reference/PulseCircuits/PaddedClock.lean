import Reference.AlphabetCircuits.BankOuter
import Reference.PulseCircuits.Run
import Reference.SparsePulses.SampleFull
import Reference.SparsePulses.BridgeTrajectory
import Reference.AlphabetCircuits.ScheduleTM
import Reference.AlphabetCircuits.ScheduleCutoff
import Reference.Interactions.LinkPlan
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.SparsePulses.PlaceProgram

-- Pulse Slot Padded Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Padded words with a retained time register, including the set-zero restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Padded
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

theorem adjust (hd : 1 ≤ D) (hL : 240 ≤ L) (e : s = 2^d)
    (hs : (s:ℝ) ≤ Real.exp ((a+1)*L)) (dual : Bool) (A : ℝ) (hw : dataSize k l d ≤ M)
    (u : Bits (timePrecision L A (a+1)+2)) (v : sector k l s) (x : ℝ)
    (hx : v ≠ 0 → |x| ≤ 1 ∧ Retained.bits (timePrecision L A (a+1)) x = u)
    (z : Space M)
    (hz : ‖z - ReachPad hw (signal k l e (move k l s D dual (value (timePrecision L A (a+1)) u) v))‖ ≤
      ‖v‖ * Real.exp (-(A+1)*L)) :
    ‖z - ReachPad hw (signal k l e (move k l s D dual x v))‖ ≤ ‖v‖ * Real.exp (-A*L) := by sorry

def cleanBlock (k l D : ℕ) (e : s = 2^d) (dual : Bool) (B : ℕ) (δ : ℝ) : Prop :=
  ∀ y : ℝ, |y| ≤ (s:ℝ)/D →
    ∃ M, ∃ hw : dataSize k l d ≤ M, ∃ U : Circuit M,
      U.length ≤ B ∧ ∀ x : HaarPair.PairSpace k l s, SetZero x → ‖x‖ = 1 →
        ‖defect U hw (pairEncode k l e x.val) (pairEncode k l e
          (QueryPrecision.evolution (blockHamiltonian k l s dual) s y x).val)‖ ≤ δ

def clocked (k l D L : ℕ) (e : s = 2^d) (dual : Bool) (B : ℕ) (A a : ℝ) : Prop :=
  let p := timePrecision L A (a+1)
  ∃ M, ∃ hw : dataSize k l d ≤ M, ∃ U : Circuit (p+2+M),
    U.length ≤ (p+2)*(22*B) ∧
      ∀ {I : Type ι} (x : I → Bits (p+2) → ℝ) (v : I → Bits (p+2) → sector k l s),
        (∀ i u, v i u ≠ 0 → |x i u| ≤ 1 ∧ Retained.bits p (x i u) = u) →
        HasSum (fun i => ∑ u, ‖v i u‖^2) 1 →
        let f := signal k l e
        let w := fun i u => move k l s D dual (x i u) (v i u)
        let err := fun i => ‖defect U (Nat.add_le_add_left hw (p+2))
          (input f (v i)) (input f (w i))‖^2
        Summable err ∧ √(∑' i,err i) ≤ Real.exp (-A*L)

theorem clock_block (hd : 1 ≤ D) (hL : 240 ≤ L) (e : s = 2^d)
    (hs : (s:ℝ) ≤ Real.exp ((a+1)*L)) (dual : Bool) (hc : Retained.coefficient A (a+1) ≤ L)
    (hb : cleanBlock k l D e dual B (Real.exp (-(A+1+1)*L))) :
    clocked.{ι} k l D L e dual B A a := by sorry

end FourierSchur.PulseSlot.Padded

end
end

-- Pulse Sparse Sample Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Signed time words and arbitrary coherent retained real times -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

open HaarLoops (States initial)
open HaarPulse.Pulse (family)
open HaarDynamics HaarFinalParam
open HaarTail (groupedPulse)
open PulseGrid (clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prepError prep_clock)
open scoped Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type*} {L c D h d : ℕ} {a A C ε : ℝ}

open PulseGrid (initialGrid samplePrepared)
universe ι

open PulseGrid (quality quality_pos traceTimes traceLabels traceTimes_bound orbit_reference
  repetition repetition_length repeat_reference)
open PaddedPhysical (countPower smallPower orbit orbit_norm SetZero schedule_budget orbit_end)
set_option maxHeartbeats 1900000

open PulseGrid (pairBits jointData)
open PaddedPhysical (blockHamiltonian repetitions)
open OriginalAlphabet (seededData)
open HaarTail (groupLoop_budget)

open OriginalAlphabet (designCoefficient bill timePrecision)
open OriginalAlphabet.Retained (State coefficient correct digits_linear front)
open OriginalAlphabet.VacuumGrid (rawBits)
open PulseSlot.Signed (signed_controls digits decoded query)
open PulseGrid (call_accuracy range_weight callExponent real_alphabet)
open PulseSlot (scalePoly scaled_price)
variable {j price ω : ℕ} {P : ℝ}

theorem signed (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (he : (2*bill (A+1) a)^2 ≤ L)
    (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool) (hω : ω+3 ≤ L^2)
    (hf : ∀ y : ℝ, |y| ≤ ((2^p*1:ℕ):ℝ)/D →
      finiteTrajectory.{0} hg hr k l (A+1+1+1+1) (designCoefficient a) price dual y) :
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (2*ω+4+M),
      V.length ≤ (ω+3)*(22*specificPrice k l L D price a (A+1)) ∧
      query ω k l j D dual hw V (Real.exp (-A*L)) := by sorry

theorem retained (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (he : (2*bill (A+1+1) a)^2 ≤ L)
    (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool)
    (hD' : (D:ℝ) ≤ Real.exp (C*L)) (hc : coefficient A C ≤ L)
    (hf : ∀ y : ℝ, |y| ≤ ((2^p*1:ℕ):ℝ)/D →
      finiteTrajectory.{0} hg hr k l (A+1+1+1+1+1) (designCoefficient a) price dual y) :
    let ω := timePrecision L A C
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (ω+2+M),
      V.length ≤ (ω+2)*(22*specificPrice k l L D price a (A+1+1)) ∧
      correct.{ι} k l j D L A C dual hw V ∧
      ∀ (b : Bits (ω+2)) (v : State k l j D) (ψ : Model.Space (ω+2+M)),
        split (front (ω+2) M) ψ b = ReachPad hw (OriginalAlphabet.Retained.data v) →
        ‖split (front (ω+2) M) (Model.run V ψ) b -
          ReachPad hw (OriginalAlphabet.Retained.data
            (OriginalAlphabet.Retained.evolution k l j D dual (OriginalAlphabet.Retained.value ω b) v))‖ ≤
              ‖v‖ * Real.exp (-(A+1)*L) := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Sparse Sample Weight
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Final time controls, weighted calls and uniform accuracy reserve per call -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

open HaarLoops (States initial)
open HaarPulse.Pulse (family)
open HaarDynamics HaarFinalParam
open HaarTail (groupedPulse)
open PulseGrid (clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prepError prep_clock)
open scoped Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type*} {L c D h d : ℕ} {a A C ε : ℝ}

open PulseGrid (initialGrid samplePrepared)
universe ι

open PulseGrid (quality quality_pos traceTimes traceLabels traceTimes_bound orbit_reference
  repetition repetition_length repeat_reference)
open PaddedPhysical (countPower smallPower orbit orbit_norm SetZero schedule_budget orbit_end)
set_option maxHeartbeats 1900000

open PulseGrid (pairBits jointData)
open PaddedPhysical (blockHamiltonian repetitions)
open OriginalAlphabet (seededData)
open HaarTail (groupLoop_budget)

open OriginalAlphabet (designCoefficient bill timePrecision)
open OriginalAlphabet.Retained (State coefficient correct digits_linear front)
open OriginalAlphabet.VacuumGrid (rawBits)
open PulseSlot.Signed (signed_controls digits decoded query)
open PulseGrid (call_accuracy range_weight callExponent real_alphabet)
open PulseSlot (scalePoly scaled_price)
variable {j price ω : ℕ} {P : ℝ}

def gateBudget (a A : ℝ) := scalePoly (totalGatePolynomial a A)
def weightBudget (a A : ℝ) := scalePoly (totalWeightPolynomial a A)
def callCount (K L ω : ℕ) (a A : ℝ) := (ω+2)*22*(K*(totalCallPolynomial a A).eval L)

theorem time_charge
    (hk : k ≤ K) (hl : l ≤ K) (hK : 1 ≤ K)
    (ha : (power countPower:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L)) (hd : 1 ≤ D)
    (hL : 240 ≤ L) (hR : OriginalAlphabet.RationalPair.library.constant ≤ L)
    (ht : 80*(a+1)+1 ≤ L) (hK' : (K:ℝ) ≤ Real.exp (C*L))
    (hm : price ≤ K*(gatePolynomial a (A+1+1+1)).eval L +
      (K*(callPolynomial a (A+1+1+1)).eval L)*⌈P⌉₊) (hω : ω ≤ L^2) (B : ℝ) :
    let calls := callCount K L ω a A
    let b := 2*L^degree countPower
    (ω+2)*(22*specificPrice k l L D price a A) ≤ K*(gateBudget a A).eval L + calls*⌈P⌉₊ ∧
      (∑ _ : Fin calls, b^2) ≤ K*(weightBudget a A).eval L ∧
      (b:ℝ) ≤ max 1 ((K:ℝ)/D)*alphabetPolynomial.eval L ∧
      calls * Real.exp (-callExponent B C (weightBudget a A)*L) ≤ Real.exp (-B*L) := by sorry

theorem retained_digits (hL : 240 ≤ L) (hc : coefficient A C ≤ L) :
    timePrecision L A C ≤ L^2 := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Retained
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The retained-time circuit and the full sparse physical charge. -/
set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open HaarFinalParam HaarQuadrature
open DigitalPulse SmallCycleControl
open PaddedPhysical (countPower)
open OriginalAlphabet OriginalAlphabet.VacuumGrid
universe ι
variable {K k l p L D j : ℕ} {a σ A C : ℝ}

def sparseStart (A C : ℝ) := max (sparseThreshold (growth C) (A+1+1))
  (max (Retained.coefficient A C) RationalPair.library.constant)

theorem sparse_retained (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ L ≥ sparseStart A C, ∀ (K D : ℕ),
        K < 2^bits L countPower D → 0 < K →
        (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ dual : Bool,
        let a := growth C
        let p := timePrecision L A C
        let b := capacity 1 L countPower
        let m := PulseSparseSample.callCount K L p a (A+1+1)
        let P := PulseSparseSample.gateBudget a (A+1+1)
        let Q := PulseSparseSample.weightBudget a (A+1+1)
        let price := unitBound b L (A+1+1) C σ F B s E
        ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M),
          Retained.correct.{ι} k l j D L A C dual hw V ∧
          V.length ≤ K*P.eval L + m*price ∧
          (∑ _ : Fin m, b^2) ≤ K*Q.eval L ∧
          (b:ℝ) ≤ max 1 ((K:ℝ)/D)*PulseSparseSample.alphabetPolynomial.eval L ∧
          m*Real.exp (-callExponent A C Q*L) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Sparse Both
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common gate bound for both size regimes, with the same accuracy exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open HaarFinalParam HaarQuadrature
open DigitalPulse SmallCycleControl
open PaddedPhysical (countPower)
open OriginalAlphabet OriginalAlphabet.VacuumGrid
universe ι
variable {K k l p L D j : ℕ} {a σ A C : ℝ}

variable {v m b : ℕ}

theorem enlarge_bill {P Q R P' Q' R' : Polynomial ℕ} {z z' : ℕ} {B B' : ℝ}
    (hv : v ≤ K*P.eval L + m*z)
    (hw : (∑ _ : Fin m, b^2) ≤ K*Q.eval L)
    (hb : (b:ℝ) ≤ max 1 ((K:ℝ)/D)*R.eval L)
    (he : m*Real.exp (-B*L) ≤ Real.exp (-A*L))
    (hP : P.eval L ≤ P'.eval L) (hQ : Q.eval L ≤ Q'.eval L) (hR : R.eval L ≤ R'.eval L)
    (hz : z ≤ z') (hB : B ≤ B') :
    v ≤ K*P'.eval L + m*z' ∧
    (∑ _ : Fin m, b^2) ≤ K*Q'.eval L ∧
    (b:ℝ) ≤ max 1 ((K:ℝ)/D)*R'.eval L ∧
    m*Real.exp (-B'*L) ≤ Real.exp (-A*L) := by sorry

def allSizes (A C : ℝ) := max (finalThreshold A C) (sparseStart A C)

theorem either_regime (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ F B F' B' : ℝ, ∃ s E s' E' : ℕ, 0 < F ∧ 0 < B ∧ 0 < F' ∧ 0 < B' ∧
    ∃ P Q R : Polynomial ℕ, ∃ A' : ℝ, 0 < A' ∧
      ∀ L ≥ allSizes A C, ∀ (K D : ℕ), 0 < K →
        (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ dual : Bool,
        let r := Moments.groupSize K (bits L countPower D)
        let p := timePrecision L A C
        let b := capacity r L countPower
        let price := unitBound b L (A+1+1) C σ F B s E + unitBound b L (A+1+1) C σ F' B' s' E'
        ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M), ∃ m : ℕ,
          Retained.correct.{ι} k l j D L A C dual hw V ∧
          V.length ≤ K*P.eval L + m*price ∧
          (∑ _ : Fin m, b^2) ≤ K*Q.eval L ∧
          (b:ℝ) ≤ max 1 ((K:ℝ)/D)*R.eval L ∧
          m*Real.exp (-A'*L) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Substitute Sparse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Propagate the substituted tensor implementation through sparse evolution and time control. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarFinalParam HaarQuadrature
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical OriginalAlphabet OriginalAlphabet.VacuumGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}
variable {k l j : ℕ} {C x : ℝ}

theorem sparse_from_tensor {p : ℕ} (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK' : (K:ℝ) ≤ Real.exp (a*L))
    (hC : 128*(a+1) ≤ C) (hD₁ : 1 ≤ D) (ht : rowTensor 1 L a A P)
    (dual : Bool) (y : ℝ) (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D) :
    PulseSparseSample.finiteTrajectory.{ι} hg hr k l A C (sparsePrice K L a A P) dual y := by sorry

theorem retained_small (hA : 0 < A) (ht : sparseStart A C ≤ L)
    (hs : K < 2^bits L countPower D) (hK : 0 < K)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK' : (K:ℝ) ≤ Real.exp (C*L))
    (hu : rowTensor 1 L (growth C) (A+1+1+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool) :
    let a := growth C
    let p := timePrecision L A C
    let b := capacity 1 L countPower
    let m := PulseSparseSample.callCount K L p a (A+1+1)
    let X := PulseSparseSample.gateBudget a (A+1+1)
    let Q := PulseSparseSample.weightBudget a (A+1+1)
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M),
      Retained.correct.{ι} k l j D L A C dual hw V ∧
      V.length ≤ K*X.eval L + m*⌈P⌉₊ ∧
      (∑ _ : Fin m, b^2) ≤ K*Q.eval L ∧
      (b:ℝ) ≤ max 1 ((K:ℝ)/D)*PulseSparseSample.alphabetPolynomial.eval L ∧
      m*Real.exp (-callExponent A C Q*L) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Substitute Both
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Propagate the substituted tensor implementation over both size ranges. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarFinalParam HaarQuadrature
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical OriginalAlphabet OriginalAlphabet.VacuumGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}
variable {k l j : ℕ} {C x : ℝ}

def interactionGates (A C : ℝ) := gatePoly A C + PulseSparseSample.gateBudget (growth C) (A+1+1)
def interactionWeight (A C : ℝ) := weightPoly A C + PulseSparseSample.weightBudget (growth C) (A+1+1)
def interactionAlphabet := alphabetPolynomial + PulseSparseSample.alphabetPolynomial
def interactionAccuracy (A C : ℝ) := max (callExponent A C (weightPoly A C))
  (callExponent A C (PulseSparseSample.weightBudget (growth C) (A+1+1)))
def interactionGroup (K L D : ℕ) := Moments.groupSize K (bits L countPower D)
def interactionBlock (K L D : ℕ) := capacity (interactionGroup K L D) L countPower

theorem interactionAccuracy_pos (hA : 0 < A) (C : ℝ) : 0 < interactionAccuracy A C := by sorry

def physicalInteraction (K k l j L D : ℕ) (A C : ℝ) (dual : Bool) (price : ℕ) : Prop :=
  let p := timePrecision L A C
  let b := interactionBlock K L D
  ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M), ∃ m : ℕ,
    Retained.correct.{ι} k l j D L A C dual hw V ∧
    V.length ≤ K*(gatePoly A C + PulseSparseSample.gateBudget (growth C) (A+1+1)).eval L + m*price ∧
    (∑ _ : Fin m, b^2) ≤ K*(weightPoly A C + PulseSparseSample.weightBudget (growth C) (A+1+1)).eval L ∧
    (b:ℝ) ≤ max 1 ((K:ℝ)/D)*(alphabetPolynomial + PulseSparseSample.alphabetPolynomial).eval L ∧
    m*Real.exp (-max (callExponent A C (weightPoly A C)) (callExponent A C (PulseSparseSample.weightBudget (growth C) (A+1+1)))*L) ≤ Real.exp (-A*L)

theorem raise_dense {v m b z : ℕ} {B B' : ℝ} {X Y Z X' Y' Z' : Polynomial ℕ}
    (hv : v ≤ K*X.eval L + m*z)
    (hw : (∑ _ : Fin m, b^2) ≤ K*Y.eval L)
    (hb : (b:ℝ) ≤ max 1 ((K:ℝ)/D)*Z.eval L)
    (he : m*Real.exp (-B*L) ≤ Real.exp (-A*L)) :
    v ≤ K*(X+X').eval L + m*z ∧
      (∑ _ : Fin m, b^2) ≤ K*(Y+Y').eval L ∧
      (b:ℝ) ≤ max 1 ((K:ℝ)/D)*(Z+Z').eval L ∧
      m*Real.exp (-max B B'*L) ≤ Real.exp (-A*L) := by sorry

theorem raise_sparse {v m b z : ℕ} {B B' : ℝ} {X Y Z X' Y' Z' : Polynomial ℕ}
    (hv : v ≤ K*X'.eval L + m*z)
    (hw : (∑ _ : Fin m, b^2) ≤ K*Y'.eval L)
    (hb : (b:ℝ) ≤ max 1 ((K:ℝ)/D)*Z'.eval L)
    (he : m*Real.exp (-B'*L) ≤ Real.exp (-A*L)) :
    v ≤ K*(X+X').eval L + m*z ∧
      (∑ _ : Fin m, b^2) ≤ K*(Y+Y').eval L ∧
      (b:ℝ) ≤ max 1 ((K:ℝ)/D)*(Z+Z').eval L ∧
      m*Real.exp (-max B B'*L) ≤ Real.exp (-A*L) := by sorry

theorem tensor_interaction (hA : 0 < A) (ht : allSizes A C ≤ L) (hK : 0 < K)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK' : (K:ℝ) ≤ Real.exp (C*L))
    (hu : rowTensor (interactionGroup K L D) L (growth C) (A+1+1+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool) :
    physicalInteraction.{ι} K k l j L D A C dual ⌈P⌉₊ := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Play Substitute Sparse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The sparse price includes the whole program and the reference trajectory. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarFinalParam HaarQuadrature
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical OriginalAlphabet OriginalAlphabet.VacuumGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}
variable {k l j : ℕ} {C x : ℝ}

theorem sparse_from_tensor {p : ℕ} (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK' : (K:ℝ) ≤ Real.exp (a*L))
    (hC : 128*(a+1) ≤ C) (hD₁ : 1 ≤ D) (ht : rowTensor 1 L a A P)
    (dual : Bool) (y : ℝ) (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D)
    (sample : ℕ → ℝ) (hsample : ∀ j < (PaddedPhysical.schedule L dual y).length,
       PulseCompact.Program.Resolution (clockDepth a (quality ((A+1)+1) a countPower) L countPower)
         (sample j) (traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1) a)) j)) :
    PulseSparseSample.finiteTrajectory.{ι} hg hr k l A C (sparsePrice K L a A P) dual y := by sorry

end FourierSchur.PulseSlot.Playback

end
end

-- Digital Pulse Edge Cut
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The actual failure field is controlled by the proved trajectory moments -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail
open PulseCoordinate FockUnitary HaarFinalParam HaarQuadrature PulseGrid
open Arithmetic (work digits)
open MeasureTheory hiding average
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r b q d κ τ N L c D : ℕ} {a A C δ t : ℝ}
universe ι

theorem length_contraction (op : Pulse g r) (a : Fin g) (b : ℕ)
    (v : States k l g r) : ‖routeFlag k l op b a v‖ ≤ ‖v‖ := by sorry

theorem violation_subset (hr : 0 < r) (hq : 0 < q) (hbd : b ≤ 2^d)
    (hm : 256*slack r d ≤ 1) (hrb : 2*r ≤ b) (op : Pulse g r) (a : Fin g) (τ : ℕ)
    (ht : |t| ≤ 1) :
    violation hrb op q (frac (2*d) τ) t a ⊆ bad op (q/2) := by sorry

theorem charged_lost (hr : 0 < r) (hq : 0 < q) (hbd : b ≤ 2^d)
    (hm : 256*slack r d ≤ 1) (hrb : 2*r ≤ b) (op : Pulse g r) (a : Fin g) (τ : ℕ)
    (ht : |t| ≤ 1) (v : W k l g r) :
    ‖lost k l hrb op q (frac (2*d) τ) t a v‖ ≤ ‖failed k l op (q/2) v‖ := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Fourier Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The four Fourier calls per tensor power and their concrete specialization. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarFinalParam HaarQuadrature
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical OriginalAlphabet OriginalAlphabet.VacuumGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}
variable {k l j : ℕ} {C x : ℝ}

def innerGoal (A : ℝ) := A+1+1+1+1+1

theorem interaction_ready (ht : allSizes A C ≤ L) :
    evolutionReady (growth C) (innerGoal A) L := by sorry

theorem interaction_from_fourier (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ B : ℝ, ∃ E : ℕ, 0 < B ∧
      ∀ L ≥ allSizes A C, ∀ K D : ℕ, 0 < K →
        (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
        let b := interactionBlock K L D
        ∀ z : ℝ, fourierAt b L (growth C) (innerGoal A) z →
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ dual : Bool, physicalInteraction.{ι} K k l j L D A C dual
          ⌈fourierPrice b L B σ z E⌉₊ := by sorry

theorem concrete_interaction (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ L ≥ allSizes A C, ∀ K D : ℕ, 0 < K →
        (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
        let b := interactionBlock K L D
        let z := directFourier b L (growth C) (innerGoal A) F s
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ dual : Bool, physicalInteraction.{ι} K k l j L D A C dual
          ⌈fourierPrice b L B σ z E⌉₊ := by sorry

end FourierSchur.PulseSlot

end
end

-- Digital Pulse Edge Calibrate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The real-clock table meets the coherent per-group trajectory budget -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail
open PulseCoordinate FockUnitary HaarFinalParam HaarQuadrature PulseGrid
open Arithmetic (work digits)
open MeasureTheory hiding average
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r b q d κ τ N L c D : ℕ} {a A C δ t : ℝ}
universe ι

theorem clock_achieve [NeZero r] (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hA : Real.exp (A+1+4*(a+1)) ≤ L)
    (hbd : capacity r L c ≤ 2^d) (hm : 256*slack r d ≤ 1)
    (hw : totalWidth K r (capacity r L c) (2*d) τ ≤ N)
    {U : Circuit N} (hu : CellWorks (capacity_room r hL c) (capacity_two hL c) hw U g
      (repeats L (degree c)) (Real.exp (-(A+1)*L))) :
    achieved.{ι} hg hr (capacity_room r hL c) (capacity_two hL c) hw U A C := by sorry

theorem tight_width {A c L : ℝ} (hA : 0 < A) (hc : 3 ≤ c) (hL : 2 ≤ L)
    (hL' : 6*((A+2+4*c+2)/Real.log 2 + 4) ≤ L) :
    ((work (digits A c L) + ticks (digits A c L) + 3:ℕ):ℝ) ≤ L^c := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Padded Actual
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Padded words with a retained time register, including the set-zero restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Padded
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

def runAt (k l s : ℕ) (dual : Bool) (y : ℝ) (x : sector k l s) : sector k l s :=
  ⟨QueryPrecision.evolution (blockHamiltonian k l s dual) s y x.val,
    SetZero.evolution x.property dual y⟩

theorem normalized (hs : 0 < s) (hD : 1 ≤ D) (dual : Bool) (y : ℝ) (v : sector k l s) :
    move k l s D dual (y*D/s) v = runAt k l s dual y v := by sorry

def correct (k l D L : ℕ) (e : s = 2^d) (dual : Bool) (B : ℕ) (A a : ℝ) : Prop :=
  let p := timePrecision L A (a+1)
  ∃ M, ∃ hw : dataSize k l d ≤ M, ∃ U : Circuit (p+2+M),
    U.length ≤ (p+2)*(22*B) ∧
      ∀ {I : Type ι} (y : I → Bits (p+2) → ℝ) (v : I → Bits (p+2) → sector k l s),
        (∀ i u, v i u ≠ 0 → |y i u| ≤ (s:ℝ)/D ∧ Retained.bits p (y i u * D/s) = u) →
        HasSum (fun i => ∑ u, ‖v i u‖^2) 1 →
        let f := signal k l e
        let w := fun i u => runAt k l s dual (y i u) (v i u)
        let err := fun i => ‖defect U (Nat.add_le_add_left hw (p+2))
          (input f (v i)) (input f (w i))‖^2
        Summable err ∧ √(∑' i,err i) ≤ Real.exp (-A*L)

theorem to_actual (hD : 1 ≤ D) {e : s = 2^d} {dual : Bool}
    (h : clocked.{ι} k l D L e dual B A a) : correct.{ι} k l D L e dual B A a := by sorry

end FourierSchur.PulseSlot.Padded

end
end

-- Digital Pulse Edge Select
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One selected reversible row is shared by both physical layouts -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail
open PulseCoordinate FockUnitary HaarFinalParam HaarQuadrature PulseGrid
open Arithmetic (work digits)
open MeasureTheory hiding average
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r b q d κ τ N L c D : ℕ} {a A C δ t : ℝ}
universe ι

open PaddedPhysical (countPower)
open PulseSlot
variable {F B σ P : ℝ} {s E : ℕ}

def depth (L : ℕ) (a A : ℝ) :=
  clockDepth a (quality ((A+1)+1) a countPower) L countPower

def blockPrice (r L : ℕ) (a A σ F B : ℝ) (s E : ℕ) := directCharge F B s E
  (capacity r L countPower) σ (rowAccuracy a A) (callFactor a) L

def RealRows [NeZero r] (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (a A P : ℝ) : Prop :=
  let t := depth L a A
  let b := capacity r L countPower
  let q := repeats L (degree countPower)
  ∃ N, ∃ hw : totalWidth K r b (2*t) (ticks t) ≤ N, ∃ U : Circuit N,
    (U.length:ℝ) ≤ rowCharge K r b q t P ∧
    CellWorks (capacity_room r hL countPower) (capacity_two hL countPower) hw U g q
      (Real.exp (-rowAccuracy a A*L)) ∧
    ∀ C, 128*(a+1) ≤ C →
      achieved.{ι} hg hr (capacity_room r hL countPower) (capacity_two hL countPower)
        hw U (quality ((A+1)+1) a countPower) C

theorem rows (hσ : Rank.omega < σ) (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (K D L g r : ℕ) [NeZero r] (hg : g = Moments.groupCount K (bits L countPower D))
        (hr : r = Moments.groupSize K (bits L countPower D))
        (H : evolutionReady a A L), (D:ℝ) ≤ Real.exp (a*L) →
      RealRows.{ι} hg hr H.1 a A (blockPrice r L a A σ F B s E) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Printed Digits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Select the one sign bit and the positive dyadic places used by the retained register. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained
open Model Control PulseGrid PulseCompact
open GridFlagAux (turn)
open ShuffleLift (slot slot_block)
open scoped Classical Real
variable {E : Type} [NormedAddCommGroup E] {p n N B : ℕ} {δ : ℝ}

def printedIndex {p : ℕ} (i : Fin (p+2)) : Fin (p+1+2) := i.castSucc

theorem printed_weight (p : ℕ) (i : Fin (p+2)) :
    PulseSlot.Signed.weights p (printedIndex i) = weight p i := by sorry

theorem printed_digits (p : ℕ) (f : E → Space n) (T : ℝ → E → E)
    (h₀ : ∀ v, T 0 v = v) (hadd : ∀ s t v, T (s+t) v = T s (T t v))
    (hn : ∀ s v, ‖T s v‖ = ‖v‖) (hδ : 0 ≤ δ)
    (h : ∀ i : Fin (p+2), ∃ M, ∃ hw : n ≤ M, ∃ V : Circuit M,
      V.length ≤ B ∧ ∀ v, ‖defect V hw (f v) (f (T (weight p i) v))‖ ≤ ‖v‖*δ) :
    ∃ M, ∃ hw : n ≤ M, ∃ C : Circuit (p+2+M), C.length ≤ (p+2)*(22*B) ∧
      ∀ (u : Bits (p+2)) (v : E) (ψ : Space (p+2+M)),
      split (front (p+2) M) ψ u = ReachPad hw (f v) →
      ‖split (front (p+2) M) (run C ψ) u - ReachPad hw (f (T (value p u) v))‖ ≤
        ‖v‖ * (((p+2:ℕ):ℝ)*δ) := by sorry

end FourierSchur.OriginalAlphabet.Retained

end
end

-- Pulse Slot Padded Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Padded words with a retained time register, including the set-zero restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Padded
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

open HaarTail (capacity)
variable {P σ : ℝ}

def ready (a A : ℝ) (L : ℕ) :=
  max (evolutionThreshold a (A+1+1+1)) (Retained.coefficient A (a+1)) ≤ L

def denseCost (K k l g r L D : ℕ) (a A P : ℝ) :=
  blockPrice k l g r L D (pulseLimit K k l g r L countPower D a (A+1+1+1+1+1) 0 0 P 0 0)
    a (A+1+1)

def lightCost (K k l L D : ℕ) (a A P : ℝ) :=
  2*walkPrice k l L D a + sparsePrice K L a (A+1+1+1) P

theorem dense (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (ht : ready a A L)
    (hd : 1 ≤ D) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (h : rowTensor r L a (A+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hk' : k ≤ g*r*r) (hl' : l ≤ g*r*r) (dual : Bool) :
    correct.{ι} k l D L (size_eq hg hr) dual (denseCost K k l g r L D a A P) A a := by sorry

theorem sparse (hs : K < 2^p) (hK : 0 < K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (ht : ready a A L)
    (hd : 1 ≤ D) (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK' : (K:ℝ) ≤ Real.exp (a*L))
    (h : rowTensor 1 L a (A+1+1+1) P) (hk : k ≤ K) (hl : l ≤ K) (dual : Bool) :
    correct.{ι} k l D L (size_eq hg hr) dual (lightCost K k l L D a A P) A a := by sorry

end FourierSchur.PulseSlot.Padded

end
end

-- Digital Pulse Edge Track Entry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reusing the wire ledger at the larger time precision -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseSlot PulseGrid BitCircuit Arithmetic
variable {K r b q d p k t u m N n : ℕ} {P : ℝ}

theorem time_capacity (d : ℕ) : d ≤ ticks d := by sorry

theorem stage_mono (r b : ℕ) {i j k l : ℕ} (h₁ : i ≤ j) (h₂ : k ≤ l) :
    stageLoad r b (2*i) k (work i) ≤ stageLoad r b (2*j) l (work j) := by sorry

theorem rowCharge_mono (K r b q d : ℕ) (P : ℝ) :
    rowCharge K r b q d P ≤ PulseSlot.entry K r b q (ticks d) P := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Track Dense
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Returning from each real-clock scan to the fixed grid and the prepared vacuum -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail
open PulseCoordinate FockUnitary HaarFinalParam HaarQuadrature PulseGrid
open Arithmetic (work digits)
open MeasureTheory hiding average
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r b q d κ τ N L c D : ℕ} {a A C δ t : ℝ}
universe ι

open PaddedPhysical (countPower)
open PulseSlot
variable {F B σ P : ℝ} {s E : ℕ}

variable {x y : ℝ}

def wideLimit (K k l g r L D : ℕ) (a A P : ℝ) :=
  let t := depth L a A
  let b := capacity r L countPower
  let q := repeats L (degree countPower)
  perPulse K k l g r L countPower D (2*t) (ticks t)
    ⌈rowCharge K r b q t P⌉₊

theorem dense_from_rows (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hD₁ : 1 ≤ D)
    [NeZero r] (hs : RealRows.{ι} hg hr H.1 a A P) (hC : 128*(a+1) ≤ C)
    (hk : k ≤ K) (hl : l ≤ K) (dual grid : Bool) (y : ℝ) (hy : |y| ≤ ((g*r:ℕ):ℝ)/D) :
    finiteTrajectory.{ι} hg hr k l a A C
      (wideLimit K k l g r L D a A P) dual grid y := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Track Ledger
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The same sparse polynomial bound covers the finer signed time word -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseSparseSample
open PulseGrid (quality quality_pos evolutionReady size_parameters exact_repeats clockDepth)
open HaarFinalParam (degree power bits cap)
open PaddedPhysical (countPower smallPower repetitions)
open scoped Real
variable {p k l t u K L T R b q n m D : ℕ} {P a A : ℝ}
set_option maxHeartbeats 2800000

theorem variable_charge
    (hs : K < 2^p) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (h : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK : (K:ℝ) ≤ Real.exp (a*L))
    (ht : t ≤ cap L countPower) (hT : T = L^degree countPower)
    (hu' : 2*u ≤ L^2)
    (hq : q = repeats L (degree countPower))
    (hm : m ≤ rowPrice K k t (2*T) u q P)
    (hn : n ≤ rowPrice K l t (2*T) u q P) :
    let calls := K * (callPolynomial a A).eval L
    repetitions L (A+1) a * (K * allPrice p K t T u u m n) ≤
        K*(gatePolynomial a A).eval L + calls*⌈P⌉₊ ∧
      calls*(2*T)^2 ≤ K*(weightPolynomial a A).eval L ∧
      D*(2*T) ≤ max D K*alphabetPolynomial.eval L := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Printed Block
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! It suffices to run G.1 at the explicitly addressed retained-bit weights. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Padded
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

def digitBlocks (k l D p : ℕ) (e : s = 2^d) (dual : Bool) (B : ℕ) (δ : ℝ) : Prop :=
  ∀ j : Fin (p+2), let y := Retained.weight p j * s / D

    ∃ M, ∃ hw : dataSize k l d ≤ M, ∃ U : Circuit M,
      U.length ≤ B ∧ ∀ x : HaarPair.PairSpace k l s, SetZero x → ‖x‖ = 1 →
        ‖defect U hw (pairEncode k l e x.val) (pairEncode k l e
          (QueryPrecision.evolution (blockHamiltonian k l s dual) s y x).val)‖ ≤ δ

theorem clock_printed (hd : 1 ≤ D) (hL : 240 ≤ L) (e : s = 2^d)
    (hs : (s:ℝ) ≤ Real.exp ((a+1)*L)) (dual : Bool) (hc : Retained.coefficient A (a+1) ≤ L)
    (hb : digitBlocks k l D (timePrecision L A (a+1)) e dual B (Real.exp (-(A+1+1)*L))) :
    clocked.{ι} k l D L e dual B A a := by sorry

end FourierSchur.PulseSlot.Padded

end
end

-- Pulse Slot Padded Answer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Padded words with a retained time register, including the set-zero restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Padded
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

def charge (K k l g r L D : ℕ) (a A P : ℝ) :=
  if g*r ≤ K then denseCost K k l g r L D a A P else lightCost K k l L D a A P

theorem by_size (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (ht : ready a A L)
    (hd : 1 ≤ D) (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK : 0 < K) (hK' : (K:ℝ) ≤ Real.exp (a*L))
    {P : ℝ} (h : rowTensor r L a (A+1+1+1) P)
    (hk : k ≤ min K (g*r*r)) (hl : l ≤ min K (g*r*r)) (dual : Bool) :
    correct.{ι} k l D L (size_eq hg hr) dual (charge K k l g r L D a A P) A a := by sorry

theorem padded_circuits {σ : ℝ} (hσ : Rank.omega < σ) (ha : (power countPower:ℝ) ≤ a)
    (hA : 0 < A) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K g r D L : ℕ) (hg : g = Moments.groupCount K (bits L countPower D))
      (hr : r = Moments.groupSize K (bits L countPower D)),
      ready a A L → 1 ≤ D → (D:ℝ) ≤ Real.exp (a*L) → 0 < K → (K:ℝ) ≤ Real.exp (a*L) →
      ∀ (k l : ℕ), k ≤ min K (g*r*r) → l ≤ min K (g*r*r) → ∀ dual : Bool,
      let b := HaarTail.capacity r L countPower
      let P := fourierPrice b L B σ (directFourier b L a (A+1+1+1) F s) E
      correct.{ι} k l D L (size_eq hg hr) dual (charge K k l g r L D a A P) A a := by sorry

end FourierSchur.PulseSlot.Padded

end
end

-- Digital Pulse Edge Track Port
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Stable sparse ports with a coherent long clock and a protected input copy -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseSlot PulseGrid BitCircuit
open PulseSparseSample (rowPrice allPrice)
open PulseRoute (widthN)
open PulseCompact (totalWidth)
open scoped Classical
variable {K r b q d p k t u m N n : ℕ} {P : ℝ}

theorem slot_mono (K d u r b κ κ' τ : ℕ) (h : κ ≤ κ') :
    fullPrice K d u r b κ τ ≤ fullPrice K d u r b κ' τ := by sorry

theorem real_port (k t : ℕ) (hr : 2*1 ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K 1 b (2*u) (ticks u) ≤ N) (U : Circuit N)
    (hU : (U.length:ℝ) ≤ rowCharge K 1 b q u P) :
    ∃ M, ∃ e : rowWidth k (t*K) b 0 (2*u) (ticks u) ≤ M, ∃ V : Circuit M,
      V.length ≤ rowPrice K k t b (ticks u) q P ∧
      faithful (k:=k) (m:=t*K) (w:=0) hr hb hw U e V ∧ noCross e V := by sorry

theorem all_mono (p K t T u m n : ℕ) :
    allPrice p K t T u (ticks u) m n ≤ allPrice p K t T (ticks u) (ticks u) m n := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Track Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The dense ledger bounds the larger time field at the same polynomial cost -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail
open PulseCoordinate FockUnitary HaarFinalParam HaarQuadrature PulseGrid
open Arithmetic (work digits)
open MeasureTheory hiding average
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r b q d κ τ N L c D : ℕ} {a A C δ t : ℝ}
universe ι

open PaddedPhysical (countPower)
open PulseSlot
variable {F B σ P : ℝ} {s E : ℕ}

set_option maxHeartbeats 2100000
set_option maxRecDepth 6600

def exterior (K k l g r L c D u : ℕ) :=
  perPulse K k l g r L c D (2*u) (ticks u) 0 +
    g*⌈PulseSlot.entry K r (capacity r L c) (repeats L (degree c)) (ticks u) 0⌉₊

theorem exterior_bound (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hd : 2^bits L c D ≤ K)
    (hk : k ≤ K) (hl : l ≤ K) (hL : 240 ≤ L)
    (hB : bits L c D ≤ L^2) (hK : Nat.clog 2 K ≤ L^2) (ht : ticks τ ≤ L^2) :
    exterior K k l g r L c D τ ≤ K*gateAllowance (denseScale c L) := by sorry

theorem wide_components (hg : g = Moments.groupCount K (bits L countPower D))
    (k l r : ℕ) (a A P : ℝ) :
    let t := depth L a A
    let q := repeats L (degree countPower)
    wideLimit K k l g r L D a A P ≤
      exterior K k l g r L countPower D t + PulseSlot.controlled g q * ⌈P⌉₊ := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Track Original
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Preparation and removal of the physical vacuum, seed and parity on the original alphabet -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail
open PulseCoordinate FockUnitary HaarFinalParam HaarQuadrature PulseGrid
open Arithmetic (work digits)
open MeasureTheory hiding average
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r b q d κ τ N L c D : ℕ} {a A C δ t : ℝ}
universe ι

open PaddedPhysical (countPower)
open PulseSlot
variable {F B σ P : ℝ} {s E : ℕ}

open OriginalAlphabet OriginalAlphabet.VacuumGrid
variable {j : ℕ} {x : ℝ}
set_option maxHeartbeats 3900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 960

def densePrice (K k l g r L D : ℕ) (A C P : ℝ) :=
  restrictedPrice k l g r L D (wideLimit K k l g r L D (growth C) (A+1+1+1) P)
    (growth C) A

theorem original_from_rows [NeZero r] (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (ht : originalThreshold A C ≤ L) (hd : (D:ℝ) ≤ Real.exp (C*L))
    (hs : RealRows.{0} hg hr (alphabet_ready (max_le_iff.mp ht).1).2.1 (growth C) (A+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D)
    (dual : Bool) (hx : |x| ≤ 1) :
    specific k l j D dual x (densePrice K k l g r L D A C P) (Real.exp (-A*L)) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Bank Track
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Match the chronologically addressed pulses to the single-sign encoding
used by the physical retained register. Include the choice of effective
accuracy before any of the input sizes are provided. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model OriginalAlphabet OriginalAlphabet.PulseAddress
open PaddedPhysical (countPower repetitions schedule)
open PulseGrid (quality clockDepth traceTimes)
open SmallEraseTM (parameters)
variable {k l K D L s : ℕ} {A a B : ℝ} {dual : Bool}

def level (A a : ℝ) := accuracy (A+1+1+1) a - 3

theorem level_large (A a : ℝ) : A ≤ level A a := by sorry

theorem level_exact (A a : ℝ) : accuracy (A+1+1+1) a = level A a+1+1+1 := by sorry

def record (k l K D L : ℕ) (A B a : ℝ) (dual : Bool) (Q : ∀ z, Circuit (Digit.width B a z))
    (j : Fin (timePrecision L A (a+1)+2)) (y : ℝ) (sample : ℕ → ℝ) : Prop :=
  ∀ i < (schedule L dual y).length,
    let z := address k l K D L i (Retained.printedIndex j).val
    Emitted (n:=Digit.ticks B a z) (Q z)
      (clockDepth a (quality ((A+1+1+1+1)+1) a countPower) L countPower)
      (sample i) (traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1+1+1+1) a)) i)

theorem physical_record {Q : ∀ z, Circuit (Digit.width B a z)}
    (hQ : Bank A (a+1) B a dual Q) (hA : accuracy B a = A+1+1+1)
    (e : s = 2^HaarFinalParam.bits L countPower D) (hL : 240 ≤ L) (hD : 1 ≤ D)
    (k l K : ℕ) (j : Fin (timePrecision L A (a+1)+2)) :
    ∃ sample, record k l K D L A B a dual Q j (Retained.weight _ j * s / D) sample := by sorry

end FourierSchur.PulseSlot.Playback

end
end

-- Digital Pulse Edge Track Sparse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Sparse oscillator initialization, pulse scan and reset, on the occupied subspace -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail
open PulseCoordinate FockUnitary HaarFinalParam HaarQuadrature PulseGrid
open Arithmetic (work digits)
open MeasureTheory hiding average
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r b q d κ τ N L c D : ℕ} {a A C δ t : ℝ}
universe ι

open PaddedPhysical (countPower)
open PulseSlot
variable {F B σ P : ℝ} {s E : ℕ}

open PaddedPhysical (smallPower repetitions schedule_budget)
variable {p : ℕ}
set_option maxHeartbeats 7200000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 960
theorem sparse_from_rows (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK' : (K:ℝ) ≤ Real.exp (a*L))
    (hC : 128*(a+1) ≤ C) (hD₁ : 1 ≤ D)
    (rows : RealRows.{ι} hg hr H.1 a A P) (dual : Bool) (y : ℝ)
    (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D) :
    PulseSparseSample.finiteTrajectory.{ι} hg hr k l A C (sparsePrice K L a A P) dual y := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Track Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Vacuum, parity and tensor-call accounting for the real-clock grid -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail
open PulseCoordinate FockUnitary HaarFinalParam HaarQuadrature PulseGrid
open Arithmetic (work digits)
open MeasureTheory hiding average
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r b q d κ τ N L c D : ℕ} {a A C δ t : ℝ}
universe ι

open PaddedPhysical (countPower)
open PulseSlot
variable {F B σ P : ℝ} {s E : ℕ}

open OriginalAlphabet OriginalAlphabet.VacuumGrid
set_option maxHeartbeats 3000000
set_option maxRecDepth 7400

theorem core_charge (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D)) (hd : 2^bits L countPower D ≤ K)
    (hk : k ≤ K) (hl : l ≤ K) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (ht : blockThreshold a A ≤ L) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hK : (K:ℝ) ≤ Real.exp (a*L)) (P : ℝ) :
    let b := capacity r L countPower
    let m := L^(blockDegree a A)
    let q := repeats L (degree countPower)
    let calls := m*controlled g q
    let B' := quality (A+1+1+1) a countPower
    OriginalAlphabet.VacuumGrid.blockPrice k l g r L D (wideLimit K k l g r L D a (A+1) P) a A ≤
      K*(chargePolynomial a A).eval L + calls*⌈P⌉₊ ∧
    calls*b^2 ≤ K*(weightPolynomial a A).eval L ∧
    D*b ≤ max D K*alphabetPolynomial.eval L := by sorry

theorem outer_charge (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hd : 2^bits L countPower D ≤ K) (hk : k ≤ K) (hl : l ≤ K) (hA : 0 < A)
    (ht : blockThreshold (growth C) (A+1+1) ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK : (K:ℝ) ≤ Real.exp (C*L))
    (P : ℝ) :
    let b := capacity r L countPower
    let calls := totalCalls A C g L
    let price := ⌈P⌉₊
    densePrice K k l g r L D A C P ≤ K*(parityBudget A C).eval L + calls*price ∧
    calls*b^2 ≤ K*(parityWeight A C).eval L ∧
    D*b ≤ max D K*alphabetPolynomial.eval L := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Printed Dense
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual retained weights, the common binary printer and the exact
G.1 clock values drive all the dense trajectory estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Padded.Scheduled
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

open HaarTail (capacity)
variable {P σ : ℝ}

open OriginalAlphabet.PulseAddress (accuracy)
variable {B₀ : ℝ} {dual : Bool} {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Digit.width B₀ a z)}

theorem dense (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (ht : ready a A L)
    (hd : 1 ≤ D) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (h : rowTensor r L a (A+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hk' : k ≤ g*r*r) (hl' : l ≤ g*r*r) (hQ : Playback.Bank A (a+1) B₀ a dual Q)
    (hB : accuracy B₀ a = A+1+1+1) :
    correct.{ι} k l D L (size_eq hg hr) dual (denseCost K k l g r L D a A P) A a := by sorry

end FourierSchur.PulseSlot.Padded.Scheduled

end
end

-- Pulse Slot Printed Sparse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual retained weights, the common binary printer and the exact
G.1 clock values drive all the sparse trajectory estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Padded.Scheduled
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

open HaarTail (capacity)
variable {P σ : ℝ}

open OriginalAlphabet.PulseAddress (accuracy)
variable {B₀ : ℝ} {dual : Bool} {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Digit.width B₀ a z)}

theorem sparse (hs : K < 2^p) (hK : 0 < K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (ht : ready a A L)
    (hd : 1 ≤ D) (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK' : (K:ℝ) ≤ Real.exp (a*L))
    (h : rowTensor 1 L a (A+1+1+1) P) (hk : k ≤ K) (hl : l ≤ K) (hQ : Playback.Bank A (a+1) B₀ a dual Q)
    (hB : accuracy B₀ a = A+1+1+1) :
    correct.{ι} k l D L (size_eq hg hr) dual (lightCost K k l L D a A P) A a := by sorry

end FourierSchur.PulseSlot.Padded.Scheduled

end
end

-- Digital Pulse Edge Track Sparse Poly
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reversible active-mode table with zero restored spare modes and controlled seed -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail
open PulseCoordinate FockUnitary HaarFinalParam HaarQuadrature PulseGrid
open Arithmetic (work digits)
open MeasureTheory hiding average
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r b q d κ τ N L c D : ℕ} {a A C δ t : ℝ}
universe ι

open PaddedPhysical (countPower)
open PulseSlot
variable {F B σ P : ℝ} {s E : ℕ}

open OriginalAlphabet OriginalAlphabet.VacuumGrid
variable {j : ℕ}
set_option maxHeartbeats 3300000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 960

theorem retained_small_rows (hA : 0 < A) (ht : sparseStart A C ≤ L)
    (hs : K < 2^bits L countPower D) (hK : 0 < K)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK' : (K:ℝ) ≤ Real.exp (C*L))
    (hg : 2^bits L countPower D = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    {h₀ : 240 ≤ L} (hu : RealRows.{0} hg hr h₀ (growth C) (A+1+1+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool) :
    let a := growth C
    let p := timePrecision L A C
    let b := capacity 1 L countPower
    let m := PulseSparseSample.callCount K L p a (A+1+1)
    let X := PulseSparseSample.gateBudget a (A+1+1)
    let Q := PulseSparseSample.weightBudget a (A+1+1)
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M),
      Retained.correct.{ι} k l j D L A C dual hw V ∧
      V.length ≤ K*X.eval L + m*⌈P⌉₊ ∧
      (∑ _ : Fin m, b^2) ≤ K*Q.eval L ∧
      (b:ℝ) ≤ max 1 ((K:ℝ)/D)*PulseSparseSample.alphabetPolynomial.eval L ∧
      m*Real.exp (-callExponent A C Q*L) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Track Retained
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Controlled real-clock scan through all dense oscillator registers -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail
open PulseCoordinate FockUnitary HaarFinalParam HaarQuadrature PulseGrid
open Arithmetic (work digits)
open MeasureTheory hiding average
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r b q d κ τ N L c D : ℕ} {a A C δ t : ℝ}
universe ι

open PaddedPhysical (countPower)
open PulseSlot
variable {F B σ P : ℝ} {s E : ℕ}

open OriginalAlphabet OriginalAlphabet.VacuumGrid
variable {j : ℕ}
set_option maxHeartbeats 3300000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 960

theorem retained_from_rows [NeZero r] (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (ht : finalThreshold A C ≤ L)
    (hd : 2^bits L countPower D ≤ K) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (hK : (K:ℝ) ≤ Real.exp (C*L))
    {h₀ : 240 ≤ L} (hs : RealRows.{0} hg hr h₀ (growth C) (A+1+1+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool) :
    let p := timePrecision L A C
    let b := capacity r L countPower
    let m := count A C g L
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M),
      Retained.correct.{ι} k l j D L A C dual hw V ∧
      V.length ≤ K*(gatePoly A C).eval L + m*⌈P⌉₊ ∧
      (∑ _ : Fin m, b^2) ≤ K*(weightPoly A C).eval L ∧
      (b:ℝ) ≤ max 1 ((K:ℝ)/D)*alphabetPolynomial.eval L ∧
      m*Real.exp (-callExponent A C (weightPoly A C)*L) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Printed Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform generation of all addressed pulse clocks and their inverses
together with the padded action and its full-workspace bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Padded.Scheduled
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

open OriginalAlphabet.PulseAddress (accuracy)
open SmallEraseTM (parameters)
variable {B₀ : ℝ} {dual : Bool} {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Digit.width B₀ a z)}

theorem by_size (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (ht : ready a A L)
    (hd : 1 ≤ D) (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK : 0 < K) (hK' : (K:ℝ) ≤ Real.exp (a*L))
    {P : ℝ} (h : rowTensor r L a (A+1+1+1) P)
    (hk : k ≤ min K (g*r*r)) (hl : l ≤ min K (g*r*r)) (hQ : Playback.Bank A (a+1) B₀ a dual Q)
    (hB : accuracy B₀ a = A+1+1+1) :
    correct.{ι} k l D L (size_eq hg hr) dual (charge K k l g r L D a A P) A a := by sorry

end FourierSchur.PulseSlot.Padded.Scheduled

end
end

-- Digital Pulse Edge Track All
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # True-angle clock implementation through the complete controlled interaction

The very same row construction supplies the dense and active-mode allocations.
The price is for actual calls.  No promise on the norm of the oscillator
coordinate and no supplied tensor circuit are needed in this theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail
open PulseCoordinate FockUnitary HaarFinalParam HaarQuadrature PulseGrid
open Arithmetic (work digits)
open MeasureTheory hiding average
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r b q d κ τ N L c D : ℕ} {a A C δ t : ℝ}
universe ι

open PaddedPhysical (countPower)
open PulseSlot
variable {F B σ P : ℝ} {s E : ℕ}

open OriginalAlphabet OriginalAlphabet.VacuumGrid
set_option maxHeartbeats 3300000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 960

theorem real_interaction (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ L ≥ allSizes A C, ∀ K D : ℕ, 0 < K →
        (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
        let b := interactionBlock K L D
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ dual : Bool, physicalInteraction.{ι} K k l j L D A C dual
          ⌈directCharge F B s E b σ (rowAccuracy (growth C) (innerGoal A))
            (callFactor (growth C)) L⌉₊ := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Printed Answer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform generation of all addressed pulse clocks and their inverses
together with the padded action and its full-workspace bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Padded.Scheduled
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

open OriginalAlphabet.PulseAddress (accuracy)
open SmallEraseTM (parameters)
variable {B₀ : ℝ} {dual : Bool} {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Digit.width B₀ a z)}

theorem padded_circuits {σ : ℝ} (hσ : Rank.omega < σ) (ha : (power countPower:ℝ) ≤ a)
    (hA : 0 < A) (dual : Bool) :
    let A₀ := Playback.level A a
    let R := OriginalAlphabet.PulseAddress.Digit.width (A+1+1+1) a
    ∃ Q : ∀ z, Circuit (R z),
    Generation.Uniform parameters R Q ∧
    Generation.Uniform parameters R (fun z => dagger (Q z)) ∧
    Playback.Bank A₀ (a+1) (A+1+1+1) a dual Q ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K g r D L : ℕ) (hg : g = Moments.groupCount K (bits L countPower D))
      (hr : r = Moments.groupSize K (bits L countPower D)),
      ready a A₀ L → 1 ≤ D → (D:ℝ) ≤ Real.exp (a*L) → 0 < K → (K:ℝ) ≤ Real.exp (a*L) →
      ∀ (k l : ℕ), k ≤ min K (g*r*r) → l ≤ min K (g*r*r) →
      let b := HaarTail.capacity r L countPower
      let P := fourierPrice b L B σ (directFourier b L a (A₀+1+1+1) F s) E
      correct.{ι} k l D L (size_eq hg hr) dual (charge K k l g r L D a A₀ P) A₀ a := by sorry

end FourierSchur.PulseSlot.Padded.Scheduled

end
end

-- Digital Pulse Edge TM Four Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Recover every sparse row field and the correct signed pulse from the original size request

The request consists of k,l,K,D,L−1 and the chronological pulse index.
Neither the allocation length, the pulse orientation nor any derived
wire or clock width is an extra input to the machine. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Binary (raw L index which actionBit raw_fast which_fast
  κ_fast count_fast bit_fast L_fast)
open OriginalAlphabet.GridPrinter (fadd fmul)
open PaddedPhysical (countPower)
open HaarFinalParam (degree)
open PulseGrid (traceLabels)
open scoped Classical
variable {A a : ℝ} {z : ℕ}

def sparseLetters (z : ℕ) := if (which z).1 then (raw z).2.1 else (raw z).1
def sparseSlots (z : ℕ) := total (L z) * (raw z).2.2.1
def sparseCapacity (z : ℕ) := (2*(L z)^(degree countPower))^2
def sparseIndex (A a : ℝ) (z : ℕ) := Binary.κ A a z-1
def sparseClock (A a : ℝ) (z : ℕ) := Binary.κ A a z+4
def sparseWidth (A a : ℝ) (z : ℕ) := fourWidth (sparseLetters z) (sparseSlots z)
  (sparseCapacity z) (sparseIndex A a z) (sparseClock A a z)

theorem sparseLetters_fast : Fast sparseLetters := by sorry

theorem sparseSlots_fast : Fast sparseSlots := by sorry

theorem sparseCapacity_fast : Fast sparseCapacity := by sorry

theorem sparseIndex_fast (A a : ℝ) : Fast (sparseIndex A a) := by sorry

theorem sparseClock_fast (A a : ℝ) : Fast (sparseClock A a) := by sorry

theorem sparseWidth_fast (A a : ℝ) : Fast (sparseWidth A a) := by sorry

theorem sparseIndex_exact (A a : ℝ) (z : ℕ) :
    sparseIndex A a z+1 = 2*depth (L z) a (accuracy A a) := by sorry

theorem sparseClock_exact (A a : ℝ) (z : ℕ) :
    sparseClock A a z = ticks (depth (L z) a (accuracy A a)) := by sorry

theorem sparseSlots_exact (z : ℕ) (dual : Bool) (y : ℝ) :
    sparseSlots z = (PaddedPhysical.schedule (L z) dual y).length * (raw z).2.2.1 := by sorry

theorem sparseLetters_exact (dual : Bool) (y : ℝ) (hz : index z < total (L z)) :
    sparseLetters z =
      if (traceLabels (L z) dual y (index z)).1 then (raw z).2.1 else (raw z).1 := by sorry

def sparseLayer (A a : ℝ) (z : ℕ) : Circuit (sparseWidth A a z) :=
  fourRow (sparseLetters z) (sparseSlots z) (sparseCapacity z)
    (sparseIndex A a z) (sparseClock A a z) (actionBit z)

theorem uniform_sparseLayer (A a : ℝ) :
    Generation.Uniform parameters (sparseWidth A a) (sparseLayer A a) := by sorry

theorem uniform_sparseLayer_inverse (A a : ℝ) :
    Generation.Uniform parameters (sparseWidth A a) (fun z => dagger (sparseLayer A a z)) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Tape Entry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Read the full nested G.1 clock bank at an arbitrary digit, parity
pulse and inner pulse. Both endpoints and both sign addresses are allowed. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank.All
open PaddedPhysical (countPower repetitions)
open HaarFinalParam (bits)
open PulseGrid (traceTimes quality clockDepth)
open PulseCompact.Program (Resolution resolved)
variable {A C R B a : ℝ} {dual : Bool} {x : ℕ}

theorem angle_bound (hl : 240 ≤ L x) (hd : 1 ≤ d x)
    (h : Fin (digits A C x)) (u : Fin (outer R a dual x)) :
    |angle h u| ≤ ((2^bits (L x) countPower (d x):ℕ):ℝ)/d x := by sorry

def lookup (s : Fin (cells A C R a dual x) → ℝ) (h : Fin (digits A C x))
    (u : Fin (outer R a dual x)) (i : ℕ) :=
  if hi : i < total (L x) then s (address h u ⟨i,hi⟩) else 0

theorem at_pulse {s : Fin (cells A C R a dual x) → ℝ}
    (hs : Reads A C R B a dual x s) (h : Fin (digits A C x))
    (u : Fin (outer R a dual x)) (i : ℕ)
    (hi : i < (PaddedPhysical.schedule (L x) dual (angle h u)).length) :
    Resolution (clockDepth a (quality ((accuracy B a+1)+1) a countPower) (L x) countPower)
      (lookup s h u i) (traceTimes (L x) dual (angle h u)
        (PaddedTime.scale (angle h u) (repetitions (L x) (accuracy B a+1) a)) i) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Bank.All

end
end

-- Digital Pulse Edge TM Four Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Put the sparse Fourier pair around a single controlled row

The two basis changes do not need any quantum controls.  Both are
generated from the size record.  Their actions cancel exactly on every
unselected slot, including coherent superpositions of stored digits. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open PulseGrid PulseCompact PulseCoordinate PulseRoutePlace
open PulseSparsePlace (rowWidth order order_length lanes Planes fourier withRow rotate)
open PulseSlot (Header Signals)
open BitCircuit (width code)
open Control (place flat)
open NandCompiler (ket)
open Model.Generation SmallEraseTM EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul)
open scoped Classical
variable {n p k m B τ : ℕ}
open PulseSparsePlace (Controls)
open Control (place_run)
variable {C D : Circuit n} {F : Circuit (n+1)}

def around (C D : Circuit n) := C ++ D ++ dagger C

def controlledAround (C : Circuit n) (F : Circuit (n+1)) :=
  place (flat n 1) C ++ F ++ place (flat n 1) (dagger C)

theorem around_controls (C : Circuit n) (h : Controls D F) :
    Controls (around C D) (controlledAround C F) := by sorry

theorem around_length (C : Circuit n) (F : Circuit (n+1)) :
    (controlledAround C F).length = 2*C.length + F.length := by sorry

theorem around_available (C D : Circuit n) :
    ∃ F : Circuit (n+1), F.length ≤ 2*C.length+22*D.length ∧ Controls (around C D) F := by sorry

theorem around_uniform {w : ℕ → ℕ} (hw : Fast w) {C : ∀ z, Circuit (w z)}
    {F : ∀ z, Circuit (w z+1)} (hC : Generation.Uniform parameters w C)
    (hF : Generation.Uniform parameters (fun z => w z+1) F) :
    Generation.Uniform parameters (fun z => w z+1) (fun z => controlledAround (C z) (F z)) := by sorry

theorem around_defect (C D : Circuit n) (x y : Space n) :
    ‖run (around C D) x - y‖ = ‖run D (run C x) - run C y‖ := by sorry

theorem around_preserves {e : Fin n ≃ Fin m} {V W : Circuit m}
    (h : ∀ x, run V (transport e x) = transport e (run C x))
    (h' : ∀ x, run W (transport e x) = transport e (run D x)) (ψ : Space n) :
    run (around V W) (transport e ψ) = transport e (run (around C D) ψ) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Original Alphabet Select Playback
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The actual masked clock words satisfy the playback hypothesis

On a disabled branch the target schedule has time zero. Its length and
all its labels agree with the active schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.OriginalAlphabet.Select
open Model Retained
open GridPrinter.Request (Input)
open PulseAddress.Bank
open PulseAddress (accuracy clock_eq total)
open PulseCompact.Program (Resolution resolved)
open PulseGrid (traceTimes traceLabels clockDepth quality)
open PaddedPhysical (schedule repetitions countPower)
variable {A C a : ℝ} {dual : Bool} {x : Input}

def chosenTime (A C a : ℝ) (dual : Bool) (x : Input) (t : Bits (Timed.clock A C x))
    (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x))) :=
  if t (pin (Timed.precision A C x) h.val) then All.angle h u else 0

theorem chosen_bound (A C a : ℝ) (dual : Bool) (x : Input) (t : Bits (Timed.clock A C x))
    (hL : 240 ≤ All.L (Tape.request x)) (hd : 1 ≤ All.d (Tape.request x))
    (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x))) :
    |chosenTime A C a dual x t h u| ≤
      ((2^HaarFinalParam.bits (All.L (Tape.request x)) countPower
        (All.d (Tape.request x)):ℕ):ℝ)/All.d (Tape.request x) := by sorry

theorem zero_trace (L n i : ℕ) (hi : i < total L) (dual : Bool) :
    traceTimes L dual 0 (PaddedTime.scale 0 n) i = 0 := by sorry

theorem pulse {s : Fin (Tape.index A C a dual x) → ℝ} (hs : Controls A C a dual x s)
    (t : Bits (Timed.clock A C x)) (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x))) (i : ℕ) :
    let L := All.L (Tape.request x)
    let y := chosenTime A C a dual x t h u
    let B := PulseAddress.accuracy (Tape.inner A) a
    i < (schedule L dual y).length →
      traceLabels L dual y i = traceLabels L dual (All.angle h u) i ∧
      Resolution (clockDepth a (quality ((B+1)+1) a countPower) L countPower)
        (All.lookup (take A C a dual x t s) h u i)
        (traceTimes L dual y (PaddedTime.scale y (repetitions L (B+1) a)) i) := by sorry

end FourierSchur.OriginalAlphabet.Select

end
end

-- Digital Pulse Edge TM Four Port
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Substituting the generated Fourier layers into the actual two-sided sparse row

The address equivalence identifies the packed bit order with the abstract
coordinate register.  It is applied to gate wire addresses and has zero
gate cost.  The same middle control works for all oscillator inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open PulseGrid PulseCompact PulseCoordinate PulseRoutePlace
open PulseSparsePlace (rowWidth order order_length lanes Planes fourier withRow rotate)
open PulseSlot (Header Signals)
open BitCircuit (width code)
open Control (place flat)
open NandCompiler (ket)
open Model.Generation SmallEraseTM EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul)
open scoped Classical
variable {n p k m B τ : ℕ}
open PulseSparsePlace (Controls rotate_length)
open PulseSparseRotate (rotated extend_length)
open PulseSparseBridge (rowChange)
variable {M : ℕ}

def boundRow (k m B p τ : ℕ) (q : Bool) : Circuit (rowWidth k m B (p+1) τ) :=
  relabel (portMap k m B p τ) (fourRow k m B p τ q)

theorem boundRow_length (k m B p τ : ℕ) (q : Bool) :
    (boundRow k m B p τ q).length ≤ 4*((p+1)^2+3*(p+1)+2) := by sorry

theorem boundRow_run (k m B p τ : ℕ) (q : Bool) :
    run (boundRow k m B p τ q) = run (rotate k m B (p+1) τ (fourier (p+1) q)) := by sorry

theorem rowChange_append (k m B p τ : ℕ) (P : Circuit (gridBits 1 1 (p+1))) (q : Bool) :
    rowChange k m B τ P q =
      rotate k m B (p+1) τ P ++ rotate k m B (p+1) τ (fourier (p+1) q) := by sorry

def pairedRow (k m B p τ : ℕ) (P : Circuit (gridBits 1 1 (p+1))) (q : Bool) :=
  rotate k m B (p+1) τ P ++ boundRow k m B p τ q

theorem pairedRow_run (k m B p τ : ℕ) (P : Circuit (gridBits 1 1 (p+1))) (q : Bool) :
    run (pairedRow k m B p τ P q) = run (rowChange k m B τ P q) := by sorry

theorem pairedRow_cost (k m B p τ : ℕ) (P : Circuit (gridBits 1 1 (p+1))) (q : Bool) :
    (pairedRow k m B p τ P q).length ≤ P.length + 4*((p+1)^2+3*(p+1)+2) := by sorry

theorem pairedRow_controls (h : rowWidth k m B (p+1) τ ≤ M) (V : Circuit M)
    (P : Circuit (gridBits 1 1 (p+1))) (q : Bool)
    (F : Circuit (M+1)) (hF : Controls V F) :
    Controls (rotated h (rowChange k m B τ P q) V)
      (controlledAround (PulseSparseRotate.extend h (pairedRow k m B p τ P q)) F) := by sorry

theorem actual_controlled_row (h : rowWidth k m B (p+1) τ ≤ M) (V : Circuit M)
    (P : Circuit (gridBits 1 1 (p+1))) (q : Bool) :
    ∃ F : Circuit (M+1), F.length ≤ 22*V.length ∧ Controls V F ∧
      let E := PulseSparseRotate.extend h (pairedRow k m B p τ P q)
      (controlledAround E F).length ≤ 2*(P.length+4*((p+1)^2+3*(p+1)+2))+22*V.length ∧
      Controls (rotated h (rowChange k m B τ P q) V) (controlledAround E F) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Original Alphabet Commands Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reconstruction of every routed digital header from the two physical arrays

The payload is read from the selected clock tape and the four header
Booleans are the first four bits of the corresponding command row. The
two remaining wires specify precisely the grid transform and parity. -/
set_option autoImplicit false
set_option maxHeartbeats 1160000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.OriginalAlphabet.Commands
open Model Retained PulseAddress
open GridPrinter.Request (Input)
open PulseAddress.Bank
open PulseGrid (traceLabels traceTimes quality clockDepth)
open PulseCompact (clockWord)
open PulseCompact.Program (Resolution)
open PaddedPhysical (repetitions schedule countPower)
open GridTensorCore (read)
variable {A C a : ℝ} {dual : Bool} {x : Input}

def fields (A C a : ℝ) (dual : Bool) (x : Input) (i : Fin (Tape.index A C a dual x)) :=
  read (Hot.rows (Tape.index A C a dual x) 6) (staticBits A C a dual x) i

def payload (A C a : ℝ) (dual : Bool) (x : Input) (t : Bits (Timed.clock A C x))
    (s : Fin (Tape.index A C a dual x) → ℝ) :=
  read (Hot.rows (Tape.index A C a dual x) (Tape.depth A a x+2))
    (Select.words (Tape.depth A a x) (Select.take A C a dual x t s))

def Records (A C a : ℝ) (dual : Bool) (x : Input) (s : Fin (Tape.index A C a dual x) → ℝ) : Prop :=
  ∀ (t : Bits (Timed.clock A C x))
    (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)))
    (i : Fin (total (All.L (Tape.request x)))),
    let j := All.address h u i
    let L := All.L (Tape.request x)
    let y := Select.chosenTime A C a dual x t h u
    let B := PulseAddress.accuracy (Tape.inner A) a
    let q := traceLabels L dual y i.val
    let f := fields A C a dual x j
    let z := Select.take A C a dual x t s j
    let w := clockWord (Tape.depth A a x) z
    payload A C a dual x t s j = BitCircuit.code w ∧
    header f w = PulseSlot.header dual q w ∧ f 4 = q.2.2.1 ∧
    f 5 = (if dual then Outer.switch L u.val else false) ∧
    Resolution (clockDepth a (quality ((B+1)+1) a countPower) L countPower) z
      (traceTimes L dual y (PaddedTime.scale y (repetitions L (B+1) a)) i.val)

theorem read_flags (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)))
    (i : Fin (total (All.L (Tape.request x)))) :
    fields A C a dual x (All.address h u i) =
      flags dual (traceLabels (All.L (Tape.request x)) dual (All.angle h u) i.val)
        (if dual then Outer.switch (All.L (Tape.request x)) u.val else false) := by sorry

theorem records {s : Fin (Tape.index A C a dual x) → ℝ} (hs : Select.Controls A C a dual x s) :
    Records A C a dual x s := by sorry

end FourierSchur.OriginalAlphabet.Commands

end
end

-- Digital Pulse Edge TM Guard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The length digit, the selection bit and all oscillator words remain in
the input order. Only the comparison scratch is put after the payload. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

def select (k N : ℕ) : Layout (registers k+N) (N+1) (bits k) :=
  promote (turn (flat (registers k) N)) (turn (flat (bits k) 1))

def attach (k : ℕ) (D : Circuit (N+1)) := place (select k N) D

theorem attach_length (k : ℕ) (D : Circuit (N+1)) :
    (attach k D).length = D.length := by sorry

theorem attach_run (i d : Digit k) (hF : Controls C F) (v : Space N) :
    run (attach k F) (tagged (mark i d) v) =
      tagged (mark i d) (if d < i then run C v else v) := by sorry

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Original Alphabet Commands Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The physical command and timing arrays, generated together with the design

Both adjoints and their charges refer to the same emitted circuit. The
full time register remains coherent, including on non-basis inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5100
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Commands
open Model Retained
open GridPrinter.Request (Input parameters)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j : ℕ}

def budget (A C a : ℝ) (dual flip : Bool) (x : Input) :=
  Select.budget A C a dual flip x + Tape.index A C a dual x * 24

theorem final_cost (V : ∀ x, Circuit (Select.width A C a dual x)) (x : Input)
    (h : (V x).length + (dagger (V x)).length ≤ Select.budget A C a dual flip x) :
    (combine A C a dual V x).length + (dagger (combine A C a dual V x)).length ≤
      budget A C a dual flip x := by sorry

def Implements (A C a : ℝ) (dual flip : Bool) (k l : ℕ) (hL : 240 ≤ L) (hj : j ≤ d)
    (V : Circuit (size A C a dual (k,l,L,d,j))) : Prop :=
  let x := (k,l,L,d,j)
  V.length + (dagger V).length ≤ budget A C a dual flip x ∧
  ∃ s : Fin (Tape.index A C a dual x) → ℝ,
    Select.Controls A C a dual x s ∧ Records A C a dual x s ∧
    ∀ (I : Type) [Fintype I] (t : I → Bits (Timed.clock A C x))
      (v : I → State k l j d) (μ : I → ℂ),
      let ψ := clean _ (extra A C a dual x)
        (∑ i, μ i • Select.start A C a dual hj (t i) (v i))
      let φ := endState A C a dual x
        (∑ i, μ i • Select.output A C a dual flip hL hj s (t i) (v i))
      run V ψ = φ ∧ run (dagger V) φ = ψ

theorem reversible {n : ℕ} (U : Circuit n) {ψ φ : Space n} (h : run U ψ = φ) :
    run U ψ = φ ∧ run (dagger U) φ = ψ := by sorry

theorem generated (A C a : ℝ) (dual flip : Bool) :
    ∃ V : ∀ x, Circuit (size A C a dual x), Generation.Uniform parameters _ V ∧
      Generation.Uniform parameters _ (fun x => dagger (V x)) ∧
      ∀ (k l L d j : ℕ) (hL : 240 ≤ L) (_hd : 1 ≤ d) (hj : j ≤ d),
        Implements A C a dual flip k l hL hj (V (k,l,L,d,j)) := by sorry

end FourierSchur.OriginalAlphabet.Commands

end
end

-- Digital Pulse Edge TM Guard Place
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The payload and its flag have a single fast address map, independent of matrix precision. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

open TMPlaceCore (fast_unsigned)
open SmallUniform (uniform_place registers_fast)
variable {w a : ℕ → ℕ} {D : ∀ z, Circuit (w z+1)}

def address (p : ℕ × ℕ) (j : ℕ) := if j < p.2 then p.1+1+j else p.1

theorem address_fast : Fast (fun z : (ℕ × ℕ) × ℕ => address z.1 z.2) := by sorry

theorem address_eq (k N : ℕ) (i : Fin (N+1)) :
    (select k N (.inl i)).val = address (bits k,N) i.val := by sorry

theorem attach_uniform (ha : Fast a) (hw : Fast w)
    (hD : Uniform parameters (fun z => w z+1) D) :
    Uniform parameters (fun z => registers (a z)+w z) (fun z => attach (a z) (D z)) := by sorry

theorem powers (hF : Controls C F) (q : ℕ) : Controls (copies C q) (copies F q) := by sorry

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Original Alphabet Commands Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A fixed polynomial for the two physical endpoint programs

The bound is linear in an upper bound K for the two word lengths. Neither
the alphabet size nor any dimension of the selected tapes occurs in the
polynomial. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5900
noncomputable section
namespace FourierSchur.OriginalAlphabet.Commands
open Model PulseAddress.Bank
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open GridPrinter.Request (parameters)
open Polynomial (X)
variable {k l j L d K : ℕ} {a : ℝ}

def rule (u v m : ℕ) : Polynomial ℕ :=
  2*((X^2+1)*(4*(X^2+1)^4)+19*(X^u*X^3)) + 38*(Polynomial.C m * X^v)

theorem eval_rule (u v m L : ℕ) :
    (rule u v m).eval L =
      2*((L^2+1)*(4*(L^2+1)^4)+19*(L^u*L^3)) + 38*(m * L^v) := by sorry

def polynomial (A C a : ℝ) (dual : Bool) : Polynomial ℕ :=
  rule (seedPower countPower) (All.power (Tape.outer A a) a dual+2)
    ((All.rate A C+3)*(PulseAddress.slope (Tape.inner A) a+2))

theorem eval (A C a : ℝ) (dual : Bool) (k l j : ℕ) (hL : 1 ≤ L) (d : ℕ) :
    (polynomial A C a dual).eval L =
      2*((L^2+1)*(4*(L^2+1)^4)+19*(L^(seedPower countPower)*L^3)) +
      38*Tape.price A C a dual (k,l,L,d,j) := by sorry

theorem tape_size (A C a : ℝ) (dual : Bool) (k l j : ℕ) (hL : 240 ≤ L) (hd : 1 ≤ d) :
    Tape.index A C a dual (k,l,L,d,j) ≤ Tape.work A C a dual (k,l,L,d,j) ∧
      Tape.work A C a dual (k,l,L,d,j) ≤ Tape.price A C a dual (k,l,L,d,j) := by sorry

theorem bound (A C : ℝ) (dual flip : Bool) (j : ℕ)
    (hk : k ≤ K) (hl : l ≤ K) (hK : 1 ≤ K)
    (ha : (power countPower:ℝ) ≤ a) (hd : 1 ≤ d) (hD : (d:ℝ) ≤ Real.exp (a*L))
    (hL : 240 ≤ L) (hR : RationalPair.library.constant ≤ L) (ht : 80*(a+1)+1 ≤ L) :
    budget A C a dual flip (k,l,L,d,j) ≤ K*(polynomial A C a dual).eval L := by sorry

theorem full (A C a : ℝ) (dual flip : Bool) :
    ∃ V : ∀ x, Circuit (size A C a dual x), Generation.Uniform parameters _ V ∧
      Generation.Uniform parameters _ (fun x => dagger (V x)) ∧
      ∀ (k l L d j K : ℕ), k ≤ K → l ≤ K → 1 ≤ K →
        (power countPower:ℝ) ≤ a → 1 ≤ d → (d:ℝ) ≤ Real.exp (a*L) →
        ∀ (hL : 240 ≤ L), RationalPair.library.constant ≤ L → 80*(a+1)+1 ≤ L →
        ∀ (hj : j ≤ d), Implements A C a dual flip k l hL hj (V (k,l,L,d,j)) ∧
          (V (k,l,L,d,j)).length + (dagger (V (k,l,L,d,j))).length ≤
            K * (polynomial A C a dual).eval L := by sorry

end FourierSchur.OriginalAlphabet.Commands

end
end
