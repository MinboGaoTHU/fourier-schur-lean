import Reference.SparsePulses.BridgeTrajectory
import Reference.AlphabetCircuits.ScheduleCutoff
import Reference.AlphabetCircuits.GridSurround
import Reference.PulseCircuits.Run
import Reference.PulseGeneration.EdgePhysical
import Reference.SparsePulses.Resources
import Reference.CircuitPrimitives.PulseCompactPhysical
import Reference.CircuitPrimitives.SmallUniformBlockAddress
import Reference.AlphabetCircuits.ScheduleTM
import Reference.AlphabetCircuits.Generators
import Reference.SparsePulses.PlaceProgram

-- Pulse Sparse Sample Full
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One physical quartic word, including both sparse Gaussian boundaries -/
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

theorem once (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hlg : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (he : Real.exp (quality A a countPower + 4*(a+1)) ≤ L)
    (hu : u = clockDepth a (quality A a countPower) L countPower)
    (hT : T = L^(degree countPower)) (dual : Bool) (y : ℝ)
    (ht : t = (PaddedPhysical.schedule L dual y).length)
    (σ : ℝ) (hσ : |σ| ≤ ((L:ℝ)^(smallPower A (a+1)))⁻¹)
    (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) (s : ℕ → BitVec (τ+2)) :
    ∃ J, ∃ e : width (Words p k l) ≤ J, ∃ Q : Circuit J,
      Q.length ≤ K*allPrice p K t T u τ U.length V.length ∧
      ∀ {I : Type ι} (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1),
        (letI : NeZero (2^p*1) := chosen_nonzero hg hr
         dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L)))) →
        (∀ i, SetZero (x i)) → HasSum (fun i => ‖x i‖^2) 1 →
        (∀ j < t, ReferenceError p K L countPower f g U V dual (traceLabels L dual y)
          (traceTimes L dual y σ) s dist x j ((2:ℝ)^p * Real.exp (-(quality A a countPower*L)))) →
        CoherentBound (fun i z => defect Q e (raw (rotatedData dual dist (x i) z))
          (raw (rotatedData dual dist (orbit dual y (x i) (σ^4)) z))) (2*Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Play Sparse Estimate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One printed clock word serves all reference states, labels, and slots. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

open PulseSparseSample (comparison ReferenceError atStep)
open HaarFinalParam HaarQuadrature
universe ι
variable {L c D h J u : ℕ} {A C : ℝ}

theorem sparse_reference (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L c D)) (hr : 1 = Moments.groupSize K (bits L c D))
    (hrb : 2*1 ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K 1 b κ τ ≤ J) (W₀ : Circuit J) (ha : PulseCompact.Program.achieved.{ι} hg hr hrb hb hw W₀ A C)
    (f : rowWidth k m b 0 κ τ ≤ M) (g : rowWidth l m b 0 κ τ ≤ N)
    (U : Circuit M) (V : Circuit N)
    (hf : faithful (k:=k) (m:=m) (w:=0) hrb hb hw W₀ f U) (hf' : noCross f U)
    (hg' : faithful (k:=l) (m:=m) (w:=0) hrb hb hw W₀ g V) (hg'' : noCross g V)
    {I : Type ι} (dual : Bool) (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1)
    (y : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hd : letI : NeZero (2^p*1) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ HaarFinalParam.cap L c) (hk' : k ≤ 2^p*1*1) (hl' : l ≤ 2^p*1*1)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |time i| ≤ duration L c)
    (sample : ℝ) (hs : PulseCompact.Program.Resolution τ sample (time h)) :
    let v := atStep dual dist x y time h
    let op := chosen 1 (chosen_count hg) dual (y h)
    let T := groupedPulse k l op b (time h)
    CoherentBound (fun i z => comparison (m:=m) (B:=b^2) (κ:=κ) (τ:=τ) (k:=k) (l:=l)
      p K f g U V dual (y h) (clockWord τ sample) (v i z) (T (v i z)))
      ((2:ℝ)^p * Real.exp (-(A*L))) := by sorry

end FourierSchur.PulseSlot.Playback

end
end

-- Pulse Sparse Sample Output
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reuse of the same sparse workspace in every subdivision -/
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

def seedPair (dual : Bool) (dist : Haar.Design (2^p*1)) (x : States k l (2^p) 1)
    (z : Fin dist.n) := jointData k l (2^p) 1 (seededData dual dist x z)

theorem seedPair_eq (dual : Bool) (dist : Haar.Design (2^p*1)) (x : States k l (2^p) 1)
    (z : Fin dist.n) :
    seedPair dual dist x z = raw (rotatedData dual dist x z) := by sorry

theorem repeat_word (dual : Bool) (dist : Haar.Design (2^p*1))
    (U : Circuit N) (hw : pairBits k l (2^p) 1 ≤ N)
    (y : ℝ) (m : ℕ) (hm : 0 < m) (x : I → States k l (2^p) 1)
    (hx : ∀ i, SetZero (x i)) (hn : HasSum (fun i => ‖x i‖^2) 1)
    (he : ∀ w : I → States k l (2^p) 1, (∀ i, SetZero (w i)) →
      HasSum (fun i => ‖w i‖^2) 1 →
      CoherentBound (fun i z => defect U hw
        (seedPair dual dist (w i) z)
        (seedPair dual dist (orbit dual y (w i) (PaddedTime.scale y m ^ 4)) z)) ε) :
    let Y := QueryPrecision.evolution (blockHamiltonian k l (2^p*1) dual) (2^p*1:ℕ) y
    CoherentBound (fun i z => defect (repetition U m) hw
      (seedPair dual dist (x i) z) (seedPair dual dist (Y (x i)) z)) (m*ε) := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Sparse Sample Trajectory
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # End-to-end physical pair evolution in the sparse regime -/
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

def finiteTrajectory (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (k l : ℕ) (A C : ℝ) (price : ℕ) (dual : Bool) (y : ℝ) : Prop :=
  ∃ J, ∃ e : pairBits k l (2^p) 1 ≤ J, ∃ Q : Circuit J, Q.length ≤ price ∧
    ∀ {I : Type ι} (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1),
      (letI : NeZero (2^p*1) := chosen_nonzero hg hr
       dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L)))) →
      (∀ i, SetZero (x i)) → HasSum (fun i => ‖x i‖^2) 1 →
      let Y := QueryPrecision.evolution (blockHamiltonian k l (2^p*1) dual) (2^p*1:ℕ) y
      CoherentBound (fun i z => defect Q e
        (seedPair dual dist (x i) z) (seedPair dual dist (Y (x i)) z)) (Real.exp (-A*L))

theorem finite_mono {hg : 2^p = Moments.groupCount K (bits L countPower D)}
    {hr : 1 = Moments.groupSize K (bits L countPower D)} {price bound : ℕ}
    {dual : Bool} {y : ℝ}
    (h : finiteTrajectory.{ι} hg hr k l A C price dual y) (hb : price ≤ bound) :
    finiteTrajectory.{ι} hg hr k l A C bound dual y := by sorry

theorem finite_trajectory (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hlg : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (he : Real.exp (quality ((A+1)+1) a countPower + 4*(a+1)) ≤ L)
    (hu : u = clockDepth a (quality ((A+1)+1) a countPower) L countPower)
    (hT : T = L^(degree countPower)) (dual : Bool) (y : ℝ)
    (ht : t = (PaddedPhysical.schedule L dual y).length)
    (hD₁ : 1 ≤ D) (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D)
    (hsub : (2*(countPower+4+smallPower ((A+1)+1) (a+1)*4))^2 ≤ L)
    (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) (s : ℕ → BitVec (τ+2))
    (href : ∀ {I : Type ι} (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1),
      (letI : NeZero (2^p*1) := chosen_nonzero hg hr
       dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L)))) →
      HasSum (fun i => ‖x i‖^2) 1 →
      ∀ j < t, ReferenceError p K L countPower f g U V dual (traceLabels L dual y)
        (traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1) a))) s dist x j
          ((2:ℝ)^p * Real.exp (-(quality ((A+1)+1) a countPower*L)))) :
    finiteTrajectory.{ι} hg hr k l A C
      (repetitions L (A+1) a * (K*allPrice p K t T u τ U.length V.length)) dual y := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Sparse Sample Close
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Preparation and exact clearing of the retained design seed without a dense grid -/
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

open OriginalAlphabet (withSeed designCoefficient size_eq dataSize)
open OriginalAlphabet.VacuumGrid (blank prepend_zero data data_room decode decode_length
  walkPrice seedSize target clear)
open Control (flat pack_right)
open GridFlagAux (pack_turn)
open ShuffleLift (slot_ket)

theorem without_grid (x : Model.Space m) :
    withSeed (ket (zeros 0)) x = ReachPad (Nat.le_add_left m 0) x := by sorry

theorem blank_eq (dual : Bool) (dist : Haar.Design (2^p*1)) (x : States k l (2^p) 1)
    (z : Fin dist.n) :
    blank 0 k l (2^p) 1 dual dist x z =
      ReachPad (Nat.le_add_left _ (gridBits (2^p) 1 0)) (seedPair dual dist x z) := by sorry

theorem finite_block
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (dual : Bool) (y : ℝ)
    (hf : finiteTrajectory.{0} hg hr k l A (designCoefficient a) m dual y) :
    let e := size_eq hg hr
    ∃ J, ∃ h : dataSize k l (bits L countPower D) ≤ J, ∃ V : Circuit J,
      V.length ≤ 2*walkPrice k l L D a + m ∧
      ∀ x : States k l (2^p) 1, SetZero x → ‖x‖ = 1 →
        ‖defect V h (data k l e x) (data k l e (target k l (2^p) 1 dual y x))‖ ≤
          Real.exp (-A*L) := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Sparse Sample Original
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Sparse controlled evolution on letters of the unpadded alphabet -/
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

open OriginalAlphabet (designCoefficient size_eq dataSize bill parityCost restricted width_le
  pulseFlow interaction sequence_cost contraction_program bill_exponent error_sum
  inside pad pad_setZero pad_norm exact_evolution)
open OriginalAlphabet.VacuumGrid (walkPrice data target sequence_circuit adjust original_room
  unpadCircuit unpad_length unpad_norm)
variable {j price : ℕ} {x y : ℝ}

def specificPrice (k l L D price : ℕ) (a A : ℝ) :=
  L^bill A a * (2*parityCost k (bits L countPower D) + (2*walkPrice k l L D a + price))

theorem restricted_circuit (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (he : (2*bill A a)^2 ≤ L)
    (hd : 1 ≤ D) (hj : 1 ≤ j) (h : j ≤ 2^p*1) (dual : Bool)
    (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D)
    (hf : ∀ y : ℝ, |y| ≤ ((2^p*1:ℕ):ℝ)/D →
      finiteTrajectory.{0} hg hr k l (A+1+1+1) (designCoefficient a) price dual y) :
    let e := size_eq hg hr
    ∃ M, ∃ hw : dataSize k l (bits L countPower D) ≤ M, ∃ V : Circuit M,
      V.length ≤ specificPrice k l L D price a A ∧
      ∀ x : States k l (2^p) 1, SetZero x → ‖x‖ = 1 →
        ‖defect V hw (data k l e x)
          (data k l e (QueryPrecision.evolution (restricted k l h dual) (2^p*1:ℕ) y x))‖ ≤
          Real.exp (-A*L) := by sorry

theorem specific (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (he : (2*bill A a)^2 ≤ L)
    (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool) (hx : |x| ≤ 1)
    (hf : ∀ y : ℝ, |y| ≤ ((2^p*1:ℕ):ℝ)/D →
      finiteTrajectory.{0} hg hr k l (A+1+1+1) (designCoefficient a) price dual y) :
    PulseSlot.specific k l j D dual x (specificPrice k l L D price a A) (Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The controlled tensor-power contribution to the compiled row cost -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PulseSlot
open DigitalPulse DigitalPulse.Arithmetic
open scoped Classical
variable {K g b κ τ r n q : ℕ}

def entry (K r b q τ : ℕ) (P : ℝ) :=
  guardedCost (K+b^2) (Price r b q τ τ P)

theorem entry_linear (K r b q τ : ℕ) (P : ℝ) :
    entry K r b q τ P = entry K r b q τ 0 + 22*q*P := by sorry

theorem entry_bound (K r b q τ : ℕ) (P : ℝ) :
    ⌈entry K r b q τ P⌉₊ ≤ ⌈entry K r b q τ 0⌉₊ + 22*q*⌈P⌉₊ := by sorry

theorem cost_separation (g K r b q τ base : ℕ) (P : ℝ) :
    base + g*⌈entry K r b q τ P⌉₊ ≤ base + g*⌈entry K r b q τ 0⌉₊ + (22*g*q)*⌈P⌉₊ := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Weight
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Size and weighted repetition bounds for the actual rounded group size -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PulseSlot
open HaarTail HaarDynamics HaarFinalParam Moments
variable {g r K L c D : ℕ}

def controlled (g q : ℕ) := 22*g*q

theorem row_weight (hg : g = groupCount K (bits L c D))
    (hr : r = groupSize K (bits L c D)) (hd : 2^bits L c D ≤ K) (m q : ℕ) :
    m * controlled g q * (capacity r L c)^2 ≤ K*(176*m*q*(L^degree c)^2) := by sorry

theorem largest (hr : r = groupSize K (bits L c D)) (hd : D ≤ 2^bits L c D) :
    D * capacity r L c ≤ 4*max D K*L^degree c := by sorry

theorem dense_slots (hg : g = groupCount K (bits L c D))
    (hr : r = groupSize K (bits L c D)) (hd : 2^bits L c D ≤ K) :
    K + g*(capacity r L c)^2 ≤ K*(1+8*(L^degree c)^2) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Grid Ledger
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Bit-level dimensions and a polynomial allowance for each padded row -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.PulseGrid
open Model BitCircuit PulseCompact PulseSlot RoutingRecord ShearGatesWords
open DigitalPulse.Arithmetic (Input Params)
open scoped Classical
variable {K k l p w g r b d u κ τ R N : ℕ}

theorem fin_charge_width (m : ℕ) : width (Fin m) = Nat.clog 2 m := by sorry

theorem flag_charge_width : width Bool = 1 := by sorry

theorem header_width (τ : ℕ) : width (Header τ) = τ+6 := by sorry

theorem packet_width (r κ τ : ℕ) : width (Input r κ τ) = τ+7+4*(r^2*κ) := by sorry

theorem signal_width (r κ τ : ℕ) : width (Signals r κ τ) = τ+6+4*(r^2*κ) := by sorry

theorem packed_width (d u b : ℕ) : width (Fin d × Tableaux.Word (b^2) u) =
    Nat.clog 2 d + b^2 * Nat.clog 2 u := by sorry

theorem port_width (d u r b κ τ : ℕ) : width (Port d u r b κ τ) =
    τ+6+4*(r^2*κ) + (Nat.clog 2 d + b^2*Nat.clog 2 u) := by sorry

theorem raw_row_width (d u r b κ τ : ℕ) : width (Raw d u r b κ τ) =
    τ+7+4*(r^2*κ) + (Nat.clog 2 d + b^2*Nat.clog 2 u) := by sorry

theorem load_width (r b κ τ : ℕ) : width (Load r b κ τ) =
    τ+7+4*(r^2*κ) + (Nat.clog 2 (b^2+1) + b^2*Nat.clog 2 b) := by sorry

theorem out_width (K r b κ τ : ℕ) : width (Out K r b κ τ) =
    τ+7+4*(r^2*κ) + ((Nat.clog 2 (K+b^2+1)+1) +
      (τ+7+4*(r^2*κ) + (Nat.clog 2 (b^2+1) + b^2*Nat.clog 2 b))) := by sorry

def shiftAllowance {X : Type} [CommSemiring X] (t : X) := t * 2 + t * (4*t+8) + 2

theorem resize_le (hm : Nat.clog 2 (N+1) ≤ R) :
    SmallCapacity.cost N ≤ shiftAllowance R := by sorry

theorem recode_le (hN : 0 < N) (hm : Nat.clog 2 N ≤ R) :
    PulseSlot.charge N ≤ shiftAllowance R := by sorry

theorem shift_big (R : ℕ) : R ≤ shiftAllowance R := by sorry

theorem row_bound (hb : 0 < b) (hr : r ≤ b) (hd : 0 < d) (hu : 0 < u)
    (hK : Nat.clog 2 (K+b^2+1) ≤ R) (hd' : Nat.clog 2 d ≤ R)
    (hu' : Nat.clog 2 u ≤ R) (hκ : κ ≤ R) (hτ : τ ≤ R) (hR : 1 ≤ R) :
    fullPrice K d u r b κ τ ≤ b^2 * (100000 * shiftAllowance R) := by sorry

end FourierSchur.PulseGrid

end
end

-- Pulse Slot Rate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Extracting the repeated-call coefficient from the concrete gate bound -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.PulseSlot
open HaarTail HaarDynamics HaarFinalParam PulseGrid DigitalPulse DigitalPulse.Arithmetic
open scoped Classical
variable {K k l g r L c D κ τ n : ℕ}

theorem pulse_calls (hg : g = Moments.groupCount K (bits L c D)) (k l r κ τ n : ℕ) :
    perPulse K k l g r L c D κ τ n = perPulse K k l g r L c D κ τ 0 + g*n := by sorry

def outside (K k l g r L c D τ : ℕ) :=
  perPulse K k l g r L c D (2*τ) τ 0 +
    g*⌈entry K r (capacity r L c) (repeats L (degree c)) τ 0⌉₊

theorem price_components (hg : g = Moments.groupCount K (bits L c D))
    (k l r : ℕ) (a A σ F B : ℝ) (s E : ℕ) :
    let A' := quality A a c
    let d := a + (degree c:ℝ) + 2
    let τ := clockDepth a A' L c
    let b := capacity r L c
    let q := repeats L (degree c)
    let P := directCharge F B s E b σ (A'+1) d L
    pulseLimit K k l g r L c D a A σ F B s E ≤
      outside K k l g r L c D τ + controlled g q * ⌈P⌉₊ := by sorry

theorem price_weight (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hd : 2^bits L c D ≤ K)
    (k l m : ℕ) (a A σ F B : ℝ) (s E : ℕ) :
    let A' := quality A a c
    let d := a + (degree c:ℝ) + 2
    let τ := clockDepth a A' L c
    let b := capacity r L c
    let q := repeats L (degree c)
    let P := directCharge F B s E b σ (A'+1) d L
    let calls := m*controlled g q
    m * pulseLimit K k l g r L c D a A σ F B s E ≤
      m * outside K k l g r L c D τ + calls * ⌈P⌉₊ ∧
    calls * b^2 ≤ K * (176*m*q*(L^degree c)^2) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Arbitrary Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A physical grouped pulse with its own guard, matrix arithmetic,
tensor powers and inverse changes of word basis. No circuit is supplied
as a hypothesis. Both input and output use the grid for the requested
position or momentum coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r p w b q N κ τ M : ℕ} {t δ : ℝ}

open DigitalPulse SmallCycleControl DigitalPulse.Arithmetic
variable {A c σ : ℝ}

def otherGates (K k l p w b q τ : ℕ) (y : PulseChoice) :=
  2*letterCharge k l p y + bundlePrice K k l p w b (2*τ) τ 0 +
    2^p*⌈entry K (2^w) b q τ 0⌉₊

theorem raw_price (K k l p w b q τ : ℕ) (y : PulseChoice) (P : ℝ) {n : ℕ}
    (hn : (n:ℝ) ≤ entry K (2^w) b q τ P) :
    2*letterCharge k l p y + bundlePrice K k l p w b (2*τ) τ n ≤
      otherGates K k l p w b q τ y + (22*2^p*q)*⌈P⌉₊ := by sorry

theorem arbitrary_pulse (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K k l g r p w b q : ℕ) (L : ℝ) (hg : g = 2^p), r = 2^w →
      k ≤ K → l ≤ K → 2*r ≤ b → 2 ≤ b → 0 < q → 1 ≤ L →
      6*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      ∀ (dual : Bool) (y : PulseChoice) (t : ℝ), |t| ≤ 1 →
      let op := chosen (g:=g) r ⟨p,hg⟩ dual y
      let τ := digits A c L
      let f := initialGrid (2*τ) k l g r y.2.2.1
      let P := directCharge F B s E b σ A c L
      ∃ M, ∃ e : basisWidth (2*τ) k l g r ≤ M, ∃ C : Circuit M,
        C.length ≤ otherGates K k l p w b q τ y + (22*g*q)*⌈P⌉₊ ∧
        ∀ v : W k l g r, ‖defect C e (f v) (f ((op.groupH k l).U t v))‖ ≤
          stepBudget k l op b q τ (Real.exp (-A*L)) v := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Grid Ledger Entry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Arithmetic and flag costs without a tensor-power call -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.PulseGrid
open Model BitCircuit PulseCompact PulseSlot RoutingRecord ShearGatesWords
open DigitalPulse.Arithmetic (Input Params)
open scoped Classical
variable {K k l p w g r b d u κ τ R N : ℕ}

open DigitalPulse.Arithmetic
variable {q : ℕ}

def wordAllowance {X : Type} [CommSemiring X] (t : X) :=
  4+2*t*3+(6*t+4)*3+16*((6*t+4)+1)^3

def loadAllowance {X : Type} [CommSemiring X] (t : X) :=
  20000*(wordAllowance t+(6*t+4)+t)

def entryAllowance {X : Type} [CommSemiring X] (t : X) :=
  10000*t+44*loadAllowance t

theorem input_width (b : ℕ) : TensorCall.InputWidth (b^2) b =
    Nat.clog 2 (b^2+1) + b^2*Nat.clog 2 b := by sorry

theorem word_charge (hτ : τ ≤ R) : unit (2*τ) (work τ+τ+3) ≤ wordAllowance R := by sorry

theorem stage_load (hb : 0 < b) (hr : r ≤ b)
    (hB : Nat.clog 2 (b^2+1) ≤ R) (hτ : τ ≤ R) (hR : 1 ≤ R) :
    stageLoad r b (2*τ) τ (work τ) ≤ b^2 * loadAllowance R := by sorry

theorem flag_charge (hK : Nat.clog 2 (K+b^2+1) ≤ R) (hR : 1 ≤ R) :
    SmallCycleControl.price (K+b^2) ≤ 5000*R := by sorry

theorem entry_free (q : ℕ) (hb : 0 < b) (hr : r ≤ b)
    (hK : Nat.clog 2 (K+b^2+1) ≤ R) (hτ : τ ≤ R) (hR : 1 ≤ R) :
    ⌈entry K r b q τ 0⌉₊ ≤ b^2 * entryAllowance R := by sorry

end FourierSchur.PulseGrid

end
end

-- Pulse Slot Supply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Use the same physical tensor-power implementation at every request of
this size. The precision includes q repetitions, conjugate transposition,
and restoring the compacted input and its flag. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}

def tensorAt (b d : ℕ) (P δ : ℝ) : Prop :=
  ∀ hb : 2 ≤ b, RoutedBoth (fun x : TensorCall.Input (b^2) b (d+3) d => TensorCall.exactInput hb x)
    (fun x => TensorCall.exactOutput hb x) P δ

theorem used_tensor (K g : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (hr' : 0 < r) (hq : 0 < q) (hA : 0 < A) (hc : 2 ≤ c) (hL : (1:ℝ) ≤ L)
    (hL' : 6*((A+2+4*c+2)/Real.log 2 + 4) ≤ (L:ℝ))
    (he : (b:ℝ) ≤ Real.exp (c*L)) (hq' : (q:ℝ) ≤ Real.exp (c*L))
    (hs : tensorAt b (work (digits A c L)+τ) P (Real.exp (-(A+c+2)*L))) :
    ∃ N, ∃ h : totalWidth K r b (2*digits A c L) τ ≤ N, ∃ U : Circuit N,
      (U.length:ℝ) ≤ guardedCost (K+b^2) (Price r b q (digits A c L) τ P) ∧
      works hr hb h U g q (Real.exp (-A*L)) := by sorry

theorem substitute_price (b L : ℕ) (A a P : ℝ) :
    directCharge 0 P 0 0 b 0 A a L = P := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Pulse Reference
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One physical gate list with an arbitrary external reference. The
input is in the coordinate register of the pulse. No prefix or vacuum
hypothesis is used. The last two terms allow nonzero tails. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r p w b q N κ τ M : ℕ} {t δ : ℝ}

open DigitalPulse SmallCycleControl DigitalPulse.Arithmetic
variable {A c σ : ℝ}

theorem tail_free_error (op : Pulse g r) (b q : ℕ) (v : W k l g r)
    {L : ℝ} (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L)
    (hb : (b:ℝ) ≤ Real.exp (c*L)) (hq : (q:ℝ) ≤ Real.exp (c*L))
    (hl : overflow k l op b v = 0) (hm : failed k l op (q/2) v = 0) :
    stepBudget k l op b q (digits A c L) (Real.exp (-A*L)) v ≤
      ‖v‖ * (2*g*Real.exp (-A*L)) := by sorry

universe u

theorem coordinate_pulse (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K k l g r p w b q : ℕ) (L : ℝ) (hg : g = 2^p), r = 2^w →
      k ≤ K → l ≤ K → 2*r ≤ b → 2 ≤ b → 0 < q → 1 ≤ L →
      6*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      ∀ (dual : Bool) (y : PulseChoice) (t : ℝ), |t| ≤ 1 →
      let op := chosen (g:=g) r ⟨p,hg⟩ dual y
      let τ := digits A c L
      let f := initialGrid (2*τ) k l g r y.2.2.1
      let P := directCharge F B s E b σ A c L
      ∃ M, ∃ e : basisWidth (2*τ) k l g r ≤ M, ∃ C : Circuit M,
        C.length ≤ otherGates K k l p w b q τ y + (22*g*q)*⌈P⌉₊ ∧
        ∀ (I : Type u) (v : I → W k l g r), HasSum (fun i => ‖v i‖^2) 1 →
          (∀ i, overflow k l op b (v i) = 0) →
          (∀ i, failed k l op (q/2) (v i) = 0) →
          let err := fun i => ‖defect C e (f (v i)) (f ((op.groupH k l).U t (v i)))‖^2
          Summable err ∧ √(∑' i, err i) ≤ 2*g*Real.exp (-A*L) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Grid Ledger Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Dense sorting, fixed-basis rotations and row lookup with common bounded widths -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.PulseGrid
open Model BitCircuit PulseCompact PulseSlot RoutingRecord ShearGatesWords
open DigitalPulse.Arithmetic (Input Params)
open scoped Classical
variable {K k l p w g r b d u κ τ R N : ℕ}

def sortingAllowance {X : Type} [CommSemiring X] (t : X) :=
  600030*(t*(3*t+2)*t^2) + 700*(t*t)

def basisAllowance {X : Type} [CommSemiring X] (t : X) :=
  (t+1)+4*t*(t^2+3*t+2)

theorem router_bound (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hp : p+w ≤ R) (hκ : κ ≤ R) (hτ : τ ≤ R)
    (hN : N ≤ K*R) (hn : PulseRoute.logSize N ≤ R)
    (hg : 2^p*(2^w)^2 ≤ K*R) :
    sorting p w N κ τ ≤ K*sortingAllowance R := by sorry

theorem basis_bound (hk : k ≤ K) (hl : l ≤ K) (hp : p ≤ R) (hκ : κ ≤ R)
    (hg : g*r^2 ≤ K*R) :
    basisCharge κ k l g r p ≤ K*basisAllowance R := by sorry

theorem packed_row (hk : k ≤ K) (hb : 0 < b) (hr : 2^w ≤ b) (hR : 1 ≤ R)
    (hw : w+1 ≤ R) (hκ : κ ≤ R) (hτ : τ ≤ R)
    (hn : PulseRoute.logSize (K+2^p*b^2) ≤ R) :
    rowPrice K k p w b κ τ ≤ b^2*(100000*shiftAllowance R) := by sorry

theorem table_bound (hk : k ≤ K) (hl : l ≤ K) (hK : 1 ≤ K) (hb : 0 < b)
    (hr : 2^w ≤ b) (hR : 1 ≤ R)
    (hp : p+w ≤ R) (hw : w+1 ≤ R) (hκ : κ ≤ R) (hτ : τ ≤ R)
    (hN : K+2^p*b^2 ≤ K*R) (hn : PulseRoute.logSize (K+2^p*b^2) ≤ R) :
    bundlePrice K k l p w b κ τ 0 ≤ K*(2*sortingAllowance R + R*(100000*shiftAllowance R)) := by sorry

end FourierSchur.PulseGrid

end
end

-- Pulse Slot Select
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Select one physical tensor call per size before choosing a group or a time. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}

def callFactor (a : ℝ) := a + (degree countPower:ℝ) + 2
def rowAccuracy (a A : ℝ) := quality ((A+1)+1) a countPower + 1
def callDigits (a A : ℝ) (L : ℕ) :=
  let t := digits (rowAccuracy a A) (callFactor a) L
  work t + t
def callAccuracy (a A : ℝ) := rowAccuracy a A + callFactor a + 2
def rowTensor (r L : ℕ) (a A P : ℝ) :=
  tensorAt (capacity r L countPower) (callDigits a A L) P (Real.exp (-callAccuracy a A*L))

theorem callFactor_le (ha : (power countPower:ℝ) ≤ a) :
    (degree countPower:ℝ)+2 ≤ callFactor a := by sorry

theorem callFactor_two (ha : (power countPower:ℝ) ≤ a) : 2 ≤ callFactor a := by sorry

theorem rowAccuracy_pos (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) :
    0 < rowAccuracy a A := by sorry

theorem pick_tensor [NeZero r] (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hs : rowTensor r L a A P) :
    selected.{ι} (a:=a) 0 (quality ((A+1)+1) a countPower) (callFactor a) 0 P 0 0 H.1 hg hr := by sorry

end FourierSchur.PulseSlot

end
end

-- Digital Pulse Edge Failure
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The true matrix failure projection
The zero-threshold length test selects the nonempty group before the
coordinate cut. This is an analytic decomposition, without any matrix
test gate or extra assumptions on the spectators.
-/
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

open PulseCompact Model BitCircuit Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open MeasureTheory hiding average
open Finset Tableaux
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ m n : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

attribute [local instance 9000] HaarPulse.Pulse.realNormed

def lost (k l : ℕ) (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ) (t : ℝ) (a : Fin g)
    (v : W k l g r) : Waves (States k l g r) g r :=
  cutMap (violation_measurable hr p q j t a) (basisMap k l g r p.momentum (tooLong k l p 0 a v))

theorem lost_ae (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ) (t : ℝ) (a : Fin g)
    (v : W k l g r) :
    let T := basisMap k l g r p.momentum
    ∀ᵐ u ∂volume, lost k l hr p q j t a v u =
      if u ∈ violation hr p q j t a then routeFlag k l p 0 a (T v u) else 0 := by sorry

theorem active_commute (p : Pulse g r) (b : ℕ) (t : ℝ) (a d : Fin g)
    (v : W k l g r) :
    tooLong k l p 0 a (guardedBlock k l p b t d v) =
      guardedBlock k l p b t d (tooLong k l p 0 a v) := by sorry

theorem active_product (p : Pulse g r) (b : ℕ) (t : ℝ) (a : Fin g) (as : List (Fin g))
    (v : W k l g r) :
    tooLong k l p 0 a (groupProduct (guardedBlock k l p b t) as v) =
      groupProduct (guardedBlock k l p b t) as (tooLong k l p 0 a v) := by sorry

theorem lost_prefix (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ) (t : ℝ) (a : Fin g)
    (as : List (Fin g)) (v : W k l g r) :
    ‖lost k l hr p q j t a (groupProduct (guardedBlock k l p b t) as v)‖ =
      ‖lost k l hr p q j t a v‖ := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Grid Ledger Dense
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A K-linear polynomial covering all non-call gates in a dense pulse -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PulseGrid
open PulseSlot PaddedPhysical HaarDynamics HaarFinalParam HaarTail
open scoped Classical Real
variable {K k l g r L c D τ R : ℕ} {a A C : ℝ}

def denseScale {X : Type} [CommSemiring X] (c : ℕ) (x : X) :=
  1+x^2+(1+8*(x^degree c)^2)

def gateAllowance {X : Type} [CommSemiring X] (t : X) :=
  2*basisAllowance t+(2*sortingAllowance t+t*(100000*shiftAllowance t))+t*entryAllowance t

theorem outside_bound (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hd : 2^bits L c D ≤ K)
    (hk : k ≤ K) (hl : l ≤ K) (hL : 240 ≤ L)
    (hB : bits L c D ≤ L^2) (hK : Nat.clog 2 K ≤ L^2) (ht : 2*τ ≤ L^2) :
    outside K k l g r L c D τ ≤ K*gateAllowance (denseScale c L) := by sorry

end FourierSchur.PulseGrid

end
end

-- Pulse Slot Recursive
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Select one physical tensor call per size before choosing a group or a time. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}

theorem callAccuracy_pos (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) : 0 < callAccuracy a A := by sorry

def fourierPrice (b L : ℕ) (B σ z : ℝ) (E : ℕ) := 4*z + B*(b:ℝ)^σ*(L:ℝ)^E

def fourierAt (b L : ℕ) (a A z : ℝ) :=
  (GateBounds.full Main.data (b^2)).has z (Real.exp (-(callAccuracy a A+12)*L))

theorem tensor_from_fourier (hσ : Rank.omega < σ)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) :
    ∃ B : ℝ, ∃ E : ℕ, 0 < B ∧
    ∀ (K g r D L : ℕ) [NeZero r],
      g = Moments.groupCount K (bits L countPower D) →
      r = Moments.groupSize K (bits L countPower D) →
      evolutionReady a A L → (D:ℝ) ≤ Real.exp (a*L) →
      let b := capacity r L countPower
      ∀ z : ℝ, fourierAt b L a A z → rowTensor r L a A (fourierPrice b L B σ z E) := by sorry

def directFourier (b L : ℕ) (a A F : ℝ) (s : ℕ) :=
  F*((b^2:ℕ):ℝ)^4 * Real.log (((b^2:ℕ):ℝ) / Real.exp (-(callAccuracy a A+12)*L))^s

theorem direct_fourier (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) :
    ∃ F : ℝ, ∃ s : ℕ, 0 < F ∧ ∀ (b L : ℕ), 2 ≤ b → 1 ≤ L →
      fourierAt b L a A (directFourier b L a A F s) := by sorry

end FourierSchur.PulseSlot

end
end

-- Digital Pulse Edge Support
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Only a nonempty group with a failing rounded norm contributes to the error -/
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

open PulseCompact Model BitCircuit Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open MeasureTheory hiding average
open Finset Tableaux
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ m n : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

attribute [local instance 9000] HaarPulse.Pulse.realNormed

def Admissible (k l : ℕ) (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ) (t : ℝ)
    (v : W k l g r) : Prop :=
  overflow k l p b v = 0 ∧
  ∀ᵐ u ∂volume, ∀ a : Fin g,
    routeFlag k l p 0 a (basisMap k l g r p.momentum v u) ≠ 0 →
      ‖padMatrix (Fin.castLEEmb hr) t q j 1 (block p a u)‖ ≤ 1

theorem lost_zero_iff (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ) (t : ℝ) (a : Fin g)
    (v : W k l g r) :
    lost k l hr p q j t a v = 0 ↔
      ∀ᵐ u ∂volume, routeFlag k l p 0 a (basisMap k l g r p.momentum v u) ≠ 0 →
        ‖padMatrix (Fin.castLEEmb hr) t q j 1 (block p a u)‖ ≤ 1 := by sorry

theorem admissible_iff (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ) (t : ℝ)
    (v : W k l g r) :
    Admissible k l hr p q j t v ↔
      overflow k l p b v = 0 ∧ ∀ a, lost k l hr p q j t a v = 0 := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Average Map
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Integration of the full defect with a separate failure field -/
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

open PulseCompact
open MeasureTheory hiding average
open PulseCoordinate PulseGrid Model Finset
open scoped Classical
variable {M E : Type} [Fintype M] [DecidableEq M] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {n N L : ℕ} [NeZero L]

theorem integrate (v w y : PulseGrid.Field M E) (h : n ≤ N) (c : Circuit N)
    (δ : ℝ) (A : (M → ZMod L) → E → Space n)
    (B : (M → ZMod L) → E →L[ℂ] Space n) (hB : ∀ z x, B z x = A z x)
    (hgood : ∀ z, ∀ᵐ x ∂volume, x ∈ cube z →
      ‖defect c h (A z (v x)) (A z (w x))‖^2 ≤ ‖v x‖^2 * δ^2 + 4 * ‖y x‖^2) :
    ∑ z, ‖defect c h (A z (average v z)) (A z (average w z))‖^2 ≤
      ‖v‖^2 * δ^2 + 4 * ‖y‖^2 := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Separation of the q tensor calls from routing and real-time arithmetic -/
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

open PulseSlot Arithmetic HaarDynamics
variable {K g b κ τ r n q : ℕ}

def rowCharge (K r b q d : ℕ) (P : ℝ) :=
  guardedCost (K+b^2) (Price r b q d (ticks d) P)

theorem row_linear (K r b q d : ℕ) (P : ℝ) :
    rowCharge K r b q d P = rowCharge K r b q d 0 + 22*q*P := by sorry

theorem row_charge (K r b q d : ℕ) (P : ℝ) :
    ⌈rowCharge K r b q d P⌉₊ ≤ ⌈rowCharge K r b q d 0⌉₊ + 22*q*⌈P⌉₊ := by sorry

def overhead (K k l p w b q d : ℕ) (y : PulseChoice) :=
  2*letterCharge k l p y + bundlePrice K k l p w b (2*d) (ticks d) 0 +
    2^p*⌈rowCharge K (2^w) b q d 0⌉₊

theorem schedule_charge (K k l p w b q d : ℕ) (y : PulseChoice) (P : ℝ) {n : ℕ}
    (hn : (n:ℝ) ≤ rowCharge K (2^w) b q d P) :
    2*letterCharge k l p y + bundlePrice K k l p w b (2*d) (ticks d) n ≤
      overhead K k l p w b q d y + (22*2^p*q)*⌈P⌉₊ := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Grid Ledger Polynomial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Fixed polynomials for all remaining dense-block charges and (7.1) -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PulseGrid
open PulseSlot PaddedPhysical HaarDynamics HaarFinalParam HaarTail
open scoped Classical Real
variable {K k l g r L c D τ R : ℕ} {a A C : ℝ}

open OriginalAlphabet OriginalAlphabet.VacuumGrid DigitalPulse
open Polynomial

def blockThreshold (a A : ℝ) :=
  max (evolutionThreshold a (A+1)) RationalPair.library.constant

def blockDegree (a A : ℝ) :=
  countPower+4+smallPower (A+1+1+1) (a+1)*4+countPower

def gateRule {X : Type} [CommSemiring X] (m n d : ℕ) (t : X) :=
  2*(19*(t^m*t^3))+
    (2*(8*(3*1500^8*(t^2)^9))+t^n*gateAllowance (1+t^2+(1+8*(t^d)^2)))

def weightRule {X : Type} [CommSemiring X] (n d : ℕ) (t : X) :=
  176*t^n*(2*t^d)*(t^d)^2

def blockAllowance {X : Type} [CommSemiring X] (a A : ℝ) (t : X) :=
  gateRule (seedPower countPower) (blockDegree a A) (HaarFinalParam.degree countPower) t

def totalWeight {X : Type} [CommSemiring X] (a A : ℝ) (t : X) :=
  weightRule (blockDegree a A) (HaarFinalParam.degree countPower) t

def chargePolynomial (a A : ℝ) : Polynomial ℕ := blockAllowance a A X
def weightPolynomial (a A : ℝ) : Polynomial ℕ := totalWeight a A X
def alphabetRule {X : Type} [CommSemiring X] (d : ℕ) (t : X) := 4*t^d
def alphabetPolynomial : Polynomial ℕ := alphabetRule (HaarFinalParam.degree countPower) X

theorem eval_gateRule (m n d L : ℕ) :
    (gateRule m n d (X : Polynomial ℕ)).eval L = gateRule m n d L := by sorry

theorem eval_weightRule (n d L : ℕ) :
    (weightRule n d (X : Polynomial ℕ)).eval L = weightRule n d L := by sorry

theorem eval_alphabetRule (d L : ℕ) :
    (alphabetRule d (X:Polynomial ℕ)).eval L = alphabetRule d L := by sorry

theorem eval_charge (a A : ℝ) (L : ℕ) : (chargePolynomial a A).eval L = blockAllowance a A L := by sorry

theorem eval_weight (a A : ℝ) (L : ℕ) : (weightPolynomial a A).eval L = totalWeight a A L := by sorry

theorem eval_alphabet (L : ℕ) : alphabetPolynomial.eval L = alphabetRule (HaarFinalParam.degree countPower) L := by sorry

theorem exact_repeats (L c : ℕ) : repeats L c = 2*L^c := by sorry

theorem walk_bound (hk : k ≤ K) (hl : l ≤ K) (hK : 1 ≤ K)
    (ha : (power countPower:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hL : 240 ≤ L) (hR : RationalPair.library.constant ≤ L) (ht : 80*(a+1)+1 ≤ L) :
    walkPrice k l L D a ≤ K*(19*(L^(seedPower countPower)*L^3)) := by sorry

theorem prep_bound (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D)) (hd : 2^bits L countPower D ≤ K)
    (ht : τ+3 ≤ L^2) :
    prepPrice τ g r ≤ K*(8*(3*1500^8*(L^2)^9)) := by sorry

theorem ledger_add {j b e x y z m n p : ℕ}
    (h₁ : j ≤ K*x) (h₂ : b ≤ K*y) (h₃ : e ≤ K*z) (hp : m*p ≤ m*e+n) :
    2*j+(2*b+m*p) ≤ K*(2*x+(2*y+m*z))+n := by sorry

end FourierSchur.PulseGrid

end
end

-- Digital Pulse Edge Occupancy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The physical word count is exactly the zero test of the length projection -/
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

open PulseCompact Model BitCircuit Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open MeasureTheory hiding average
open Finset Tableaux
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ m n : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

attribute [local instance 9000] HaarPulse.Pulse.realNormed

theorem zero_flag_iff (p : Pulse g r) (a : Fin g) (b : ℕ) (w : States k l g r) :
    routeFlag k l p b a w = 0 ↔
      ∀ x : PairWords k l g r, (routeBasis k l p w).val x ≠ 0 → routeCount p a x ≤ b^2 := by sorry

theorem overflow_iff (p : Pulse g r) (b : ℕ) (v : W k l g r) :
    overflow k l p b v = 0 ↔ ∀ a, tooLong k l p b a v = 0 := by sorry

theorem over_ae (p : Pulse g r) (b : ℕ) (v : W k l g r) :
    overflow k l p b v = 0 ↔
      ∀ᵐ u ∂volume, ∀ a : Fin g, routeFlag k l p b a (basisMap k l g r p.momentum v u) = 0 := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Average Both
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Averaged defects with the true failure projection -/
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

open PulseCompact Model BitCircuit Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open MeasureTheory hiding average
open Finset Tableaux
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ m n : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

theorem integratedLeft [NeZero r] (hw : CellWorks hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (hk : k ≤ K)
    (ht : |t| ≤ 1) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireLeft (k:=k) (l:=l) (κ:=κ) (τ:=τ) hr hb hk hg a dual y t
    let m := BitCircuit.width (PulseCompact.Labels k l g r)
    let V := guardedBlock k l p b t a v
    ∑ z, ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A z (average (T v) z)) (A z (average (T V) z))‖^2 ≤
        ‖v‖^2 * δ^2 + 4 * ‖lost k l hr p q (frac κ τ) t a v‖^2 := by sorry

theorem integratedRight [NeZero r] (hw : CellWorks hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (hk : l ≤ K)
    (ht : |t| ≤ 1) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireRight (k:=k) (l:=l) (κ:=κ) (τ:=τ) hr hb hk hg a dual y t
    let m := BitCircuit.width (PulseCompact.Labels l k g r)
    let V := guardedBlock k l p b t a v
    ∑ z, ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A z (average (T v) z)) (A z (average (T V) z))‖^2 ≤
        ‖v‖^2 * δ^2 + 4 * ‖lost k l hr p q (frac κ τ) t a v‖^2 := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Grid Ledger Block
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Original two-word encoding and the full dense cost in Proposition 7.1 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PulseGrid
open PulseSlot PaddedPhysical HaarDynamics HaarFinalParam HaarTail
open scoped Classical Real
variable {K k l g r L c D τ R : ℕ} {a A C : ℝ}

open OriginalAlphabet OriginalAlphabet.VacuumGrid DigitalPulse

theorem block_charge (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D)) (hd : 2^bits L countPower D ≤ K)
    (hk : k ≤ K) (hl : l ≤ K) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (ht : blockThreshold a A ≤ L) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hK : (K:ℝ) ≤ Real.exp (a*L)) (σ F B : ℝ) (s E : ℕ) :
    let b := capacity r L countPower
    let m := L^(blockDegree a A)
    let q := repeats L (degree countPower)
    let calls := m*controlled g q
    let B' := quality (A+1+1+1) a countPower
    let P := directCharge F B s E b σ (B'+1) (a+degree countPower+2) L
    blockPrice k l g r L D (pulseLimit K k l g r L countPower D a (A+1+1+1) σ F B s E) a A ≤
      K*(chargePolynomial a A).eval L + calls*⌈P⌉₊ ∧
    calls*b^2 ≤ K*(weightPolynomial a A).eval L ∧
    D*b ≤ max D K*alphabetPolynomial.eval L := by sorry

end FourierSchur.PulseGrid

end
end

-- Digital Pulse Edge Coverage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Equivalence with the two support conditions of Algorithm 7.2 -/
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

open PulseCompact Model BitCircuit Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open MeasureTheory hiding average
open Finset Tableaux
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ m n : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

attribute [local instance 9000] HaarPulse.Pulse.realNormed

theorem active_iff (hr : 2*r ≤ b) (p : Pulse g r) (a : Fin g) (q j : ℕ)
    (t : ℝ) (u : Point g r) (w : States k l g r) :
    (routeFlag k l p 0 a w ≠ 0 →
      ‖padMatrix (Fin.castLEEmb hr) t q j 1 (block p a u)‖ ≤ 1) ↔
    ∀ x : PairWords k l g r, (routeBasis k l p w).val x ≠ 0 →
      ‖padMatrix (Fin.castLEEmb hr) t q j (routeCount p a x) (block p a u)‖ ≤ 1 := by sorry

def Promise (k l : ℕ) (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ)
    (t : ℝ) (v : W k l g r) : Prop :=
  ∀ᵐ u ∂volume, ∀ x : PairWords k l g r,
    (routeBasis k l p (basisMap k l g r p.momentum v u)).val x ≠ 0 →
    ∀ a : Fin g, routeCount p a x ≤ b^2 ∧
      ‖padMatrix (Fin.castLEEmb hr) t q j (routeCount p a x) (block p a u)‖ ≤ 1

theorem promise_iff (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ)
    (t : ℝ) (v : W k l g r) :
    Promise k l hr p q j t v ↔ Admissible k l hr p q j t v := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Average
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # All discrete grid cells with one table for both words -/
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

open PulseCompact Model BitCircuit Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open MeasureTheory hiding average
open Finset Tableaux
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ m n : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

theorem costLeft_closed [NeZero r] (hw : CellWorks hr hb h U g q δ)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (hy : y.1 = false) (hk : k ≤ K) (ht : |t| ≤ 1) (v : W k l g r) :
    (costLeft (k:=k) (l:=l) hr hb h U hg a dual y hk t v)^2 ≤
        ‖v‖^2 * δ^2 + 4 * ‖lost k l hr (chosen r hg dual y) q (frac κ τ) t a v‖^2 := by sorry

theorem costRight_closed [NeZero r] (hw : CellWorks hr hb h U g q δ)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (hy : y.1 = true) (hk : l ≤ K) (ht : |t| ≤ 1) (v : W k l g r) :
    (costRight (k:=k) (l:=l) hr hb h U hg a dual y hk t v)^2 ≤
        ‖v‖^2 * δ^2 + 4 * ‖lost k l hr (chosen r hg dual y) q (frac κ τ) t a v‖^2 := by sorry

theorem groupCost_closed [NeZero r] (hw : CellWorks hr hb h U g q δ)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (hk : k ≤ K) (hl : l ≤ K) (ht : |t| ≤ 1) (v : W k l g r) :
    (PulseCompact.groupCost hr hb h U hg a dual y hk hl t v)^2 ≤
        ‖v‖^2 * δ^2 + 4 * ‖lost k l hr (chosen r hg dual y) q (frac κ τ) t a v‖^2 := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Grid Ledger Calls
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The two call estimates in (7.1) and one fixed error exponent for every compiled call -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PulseGrid
open PulseSlot PaddedPhysical HaarDynamics HaarFinalParam HaarTail
open scoped Classical Real
variable {K k l g r L c D τ R : ℕ} {a A C : ℝ}

open Finset
variable {m b : ℕ}

theorem range_weight (hb : m*b^2 ≤ K*(R:ℕ)) :
    (∑ _ : Fin m, b^2) ≤ K*R := by sorry

theorem real_alphabet (hD : 1 ≤ D) (hb : D*b ≤ max D K * R) :
    (b:ℝ) ≤ max 1 ((K:ℝ)/D) * R := by sorry

theorem polynomial_bound (P : Polynomial ℕ) (hL : 1 ≤ L) :
    P.eval L ≤ P.eval 1 * L^P.natDegree := by sorry

def exponentCost (P : Polynomial ℕ) : ℝ := ((P.eval 1:ℕ):ℝ) + (P.natDegree:ℝ)

theorem polynomial_exponential (P : Polynomial ℕ) (hL : 1 ≤ L) :
    ((P.eval L:ℕ):ℝ) ≤ Real.exp (exponentCost P * L) := by sorry

def callExponent (A C : ℝ) (P : Polynomial ℕ) := A + (max C 0 + exponentCost P)

theorem callExponent_pos (hA : 0 < A) (C : ℝ) (P : Polynomial ℕ) : 0 < callExponent A C P := by sorry

theorem call_accuracy (A : ℝ) (P : Polynomial ℕ) (hL : 1 ≤ L)
    (hK : (K:ℝ) ≤ Real.exp (C*L)) (hb : 1 ≤ b)
    (hw : m*b^2 ≤ K*P.eval L) :
    m * Real.exp (-callExponent A C P*L) ≤ Real.exp (-A*L) := by sorry

theorem compiled_calls {I α : Type*} {N n : ℕ} (A : ℝ) (P : Polynomial ℕ)
    (hL : 1 ≤ L) (hK : (K:ℝ) ≤ Real.exp (C*L)) (hb : 1 ≤ b)
    (U : α → Model.Circuit N) (a : List α) (v : List α → I → Fin n → Model.Space N)
    (hw : a.length*b^2 ≤ K*P.eval L)
    (h : ∀ as j, CircuitBound (U j) (v as) (v (j::as)) (Real.exp (-callExponent A C P*L))) :
    CircuitBound (chain U a) (v []) (v a) (Real.exp (-A*L)) := by sorry

end FourierSchur.PulseGrid

end
end

-- Digital Pulse Edge Tail
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # All prior guarded blocks preserve the exact one-group matrix tails -/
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

open PulseCompact Model BitCircuit Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open MeasureTheory hiding average
open Finset Tableaux
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ m n : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

attribute [local instance 9000] HaarPulse.Pulse.realNormed

def rowBound (k l : ℕ) (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ)
    (t δ : ℝ) (v : W k l g r) :=
  ‖v‖ * δ + 2 * ∑ a : Fin g, ‖lost k l hr p q j t a v‖

theorem row_nonneg (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ)
    (t : ℝ) (hδ : 0 ≤ δ) (v : W k l g r) :
    0 ≤ rowBound k l hr p q j t δ v := by sorry

theorem row_prefix [NeZero r] (hg : ∃ i : ℕ, g = 2^i)
    (hk : k ≤ K) (hl : l ≤ K) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N) (hu : CellWorks hr hb hw U g q δ)
    (dual : Bool) (y : PulseChoice) (ht : |t| ≤ 1) (hδ : 0 ≤ δ)
    (a : Fin g) (as : List (Fin g)) (v : W k l g r) :
    let op := chosen r hg dual y
    let T := guardedBlock k l op b t
    (PulseCompact.groupCost hr hb hw U hg a dual y hk hl t (groupProduct T as v))^2 ≤
      (rowBound k l hr op q (frac κ τ) t δ v)^2 := by sorry

def totalBound (k l : ℕ) (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ)
    (t δ : ℝ) (v : W k l g r) :=
  g * rowBound k l hr p q j t δ v + 2 * ‖overflow k l p b v‖

theorem total_good (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ)
    (t δ : ℝ) (v : W k l g r) (hv : Admissible k l hr p q j t v) :
    totalBound k l hr p q j t δ v = ‖v‖ * (g*δ) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Loop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The entire group scan in the physical basis, with the inverse letter gates -/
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

open PulseCompact PulseGrid PulseSlot HaarDynamics HaarPulse PulseCoordinate HaarTail HaarPulse.Pulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r p w b q N κ τ M : ℕ} {t δ : ℝ}

theorem dense_table (hg : g = 2^p) (hrg : r = 2^w) (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N) (hu : CellWorks hr hb hw U g q δ)
    (dual : Bool) (y : PulseChoice) (ht : |t| ≤ 1) (hδ : 0 ≤ δ) :
    let op := chosen (g:=g) r ⟨p,hg⟩ dual y
    let f := inBasisCells κ k l op
    ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ V : Circuit M,
      V.length ≤ bundlePrice K k l p w b κ τ U.length ∧
        ∀ v : W k l g r, ‖defect V e (f v) (f (groupedPulse k l op b t v))‖ ≤
          g * rowBound k l hr op q (frac κ τ) t δ v := by sorry

theorem physical_table (hg : g = 2^p) (hr : r = 2^w)
    (hk : k ≤ K) (hl : l ≤ K) (hrb : 2*r ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N) (hu : CellWorks hrb hb hw U g q δ)
    (dual : Bool) (y : PulseChoice) (ht : |t| ≤ 1) (hδ : 0 ≤ δ) :
    let op := chosen (g:=g) r ⟨p,hg⟩ dual y
    let f := initialGrid κ k l g r y.2.2.1
    ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ C : Circuit M,
      C.length ≤ 2*letterCharge k l p y + bundlePrice K k l p w b κ τ U.length ∧
        ∀ v : W k l g r, ‖defect C e (f v) (f ((op.groupH k l).U t v))‖ ≤
          totalBound k l hrb op q (frac κ τ) t δ v := by sorry

theorem reverse_defect {n : ℕ} (e : n ≤ M) (C : Circuit M) (x y : Space n) :
    ‖defect (dagger C) e y x‖ = ‖defect C e x y‖ := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Scan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The dense physical scan, with both circuit directions

The bound holds for every amplitude, including nonzero projected length
and matrix failure components. The one time word feeds every group.
-/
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

open PulseCompact PulseGrid PulseSlot HaarDynamics HaarPulse PulseCoordinate HaarTail HaarPulse.Pulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r p w b q N κ τ M : ℕ} {t δ : ℝ}

open Arithmetic (work digits)

theorem scan {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K k l g r p w b q : ℕ) (L : ℝ) (hg : g = 2^p) (hrb : 2*r ≤ b), r = 2^w →
      k ≤ K → l ≤ K → 2 ≤ b → 0 < q → 1 ≤ L →
      7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      ∀ (dual : Bool) (y : PulseChoice) (t : ℝ), |t| ≤ 1 →
      let op := chosen (g:=g) r ⟨p,hg⟩ dual y
      let d := digits A c L
      let j := work d + ticks d
      let f := initialGrid (2*d) k l g r y.2.2.1
      let P := directCharge F B s E b σ A c L
      ∃ M, ∃ e : basisWidth (2*d) k l g r ≤ M, ∃ C : Circuit M,
        C.length ≤ overhead K k l p w b q d y + (22*g*q)*⌈P⌉₊ ∧
        (dagger C).length = C.length ∧
        ∀ v : W k l g r,
          let x := f v
          let z := f ((op.groupH k l).U t v)
          let ε := totalBound k l hrb op q j t (Real.exp (-A*L)) v
          ‖defect C e x z‖ ≤ ε ∧ ‖defect (dagger C) e z x‖ ≤ ε := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Reference
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Algorithm 7.2, both directions and arbitrary external reference

All nonzero projected group amplitudes use the true matrix test.
The amplitude family need not be normalized. The same list is used
before and after adjoining an arbitrary reference index.
-/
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

open PulseCompact PulseGrid PulseSlot HaarDynamics HaarPulse PulseCoordinate HaarTail HaarPulse.Pulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r p w b q N κ τ M : ℕ} {t δ : ℝ}

open Arithmetic (work digits)

universe u

theorem compare_reference {I : Type u} {D v : I → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hv : Summable (fun i => (v i)^2))
    (hd : ∀ i, 0 ≤ D i ∧ D i ≤ v i * ε) :
    Summable (fun i => (D i)^2) ∧
      √(∑' i, (D i)^2) ≤ √(∑' i, (v i)^2) * ε := by sorry

theorem coordinate_pulse {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K k l g r p w b q : ℕ) (L : ℝ) (hg : g = 2^p) (hrb : 2*r ≤ b), r = 2^w →
      k ≤ K → l ≤ K → 2 ≤ b → 0 < q → 1 ≤ L →
      7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      ∀ (dual : Bool) (y : PulseChoice) (t : ℝ), |t| ≤ 1 →
      let op := chosen (g:=g) r ⟨p,hg⟩ dual y
      let d := digits A c L
      let j := work d + ticks d
      let f := initialGrid (2*d) k l g r y.2.2.1
      let P := directCharge F B s E b σ A c L
      ∃ M, ∃ e : basisWidth (2*d) k l g r ≤ M, ∃ C : Circuit M,
        C.length ≤ overhead K k l p w b q d y + (22*g*q)*⌈P⌉₊ ∧
        (dagger C).length = C.length ∧
        ∀ (I : Type u) (v : I → W k l g r), Summable (fun i => ‖v i‖^2) →
          (∀ i, Admissible k l hrb op q j t (v i)) →
          let x := fun i => f (v i)
          let z := fun i => f ((op.groupH k l).U t (v i))
          let η := √(∑' i, ‖v i‖^2) * (g*Real.exp (-A*L))
          let ef := fun i => ‖defect C e (x i) (z i)‖^2
          let er := fun i => ‖defect (dagger C) e (z i) (x i)‖^2
          (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge All
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Algorithm 7.2 on all occupied words and their actual coordinate amplitudes

The same physical gate list, including the letter basis change and
its inverse, handles all square-summable reference families. There is
no smallness assumption on the unscaled coordinate matrix. The charge
includes the two length comparisons and the matrix uncomputation.
-/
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

open PulseCompact PulseGrid PulseSlot HaarDynamics HaarPulse PulseCoordinate HaarTail HaarPulse.Pulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r p w b q N κ τ M : ℕ} {t δ : ℝ}

open Arithmetic (work digits)
universe u

theorem algorithm_7_2 {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K k l g r p w b q : ℕ) (L : ℝ) (hg : g = 2^p) (hrb : 2*r ≤ b), r = 2^w →
      k ≤ K → l ≤ K → 2 ≤ b → 0 < q → 1 ≤ L →
      7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      ∀ (dual : Bool) (y : PulseChoice) (t : ℝ), |t| ≤ 1 →
      let op := chosen (g:=g) r ⟨p,hg⟩ dual y
      let d := digits A c L
      let j := work d + ticks d
      let f := initialGrid (2*d) k l g r y.2.2.1
      let P := directCharge F B s E b σ A c L
      ∃ M, ∃ e : basisWidth (2*d) k l g r ≤ M, ∃ C : Circuit M,
        C.length ≤ overhead K k l p w b q d y + (22*g*q)*⌈P⌉₊ ∧
        (dagger C).length = C.length ∧
        ∀ (I : Type u) (v : I → W k l g r), Summable (fun i => ‖v i‖^2) →
          (∀ i, Promise k l hrb op q j t (v i)) →
          let x := fun i => f (v i)
          let z := fun i => f ((op.groupH k l).U t (v i))
          let η := √(∑' i, ‖v i‖^2) * (g*Real.exp (-A*L))
          let ef := fun i => ‖defect C e (x i) (z i)‖^2
          let er := fun i => ‖defect (dagger C) e (z i) (x i)‖^2
          (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Original Alphabet Schedule Field TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # From the binary command index to the header gates -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Field
open Model Computability EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters)
open GridPrinter (fadd)
open HaarDynamics
variable {n m τ : ℕ → ℕ} {q : ℕ → PulseChoice}

theorem fast_N (ht : Fast τ) (hm : Fast m) : Fast (fun z => N (τ z) (m z)) := by sorry

theorem write_uniform {b : ℕ → Bool} {i : ∀ z, Fin (n z)} (hn : Fast n) (hb : Fast b)
    (hi : Fast (fun z => (i z).val)) :
    Generation.Uniform parameters n (fun z => write (i z) (b z)) := by sorry

theorem uniform (dual : Bool) (ht : Fast τ) (hm : Fast m) (hq : Fast q) :
    Generation.Uniform parameters (fun z => N (τ z) (m z))
      (fun z => stage (τ z) (m z) dual (q z)) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Field

namespace FourierSchur.OriginalAlphabet.PulseAddress.Binary
open Model Computability EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fmul)
open PulseGrid (clockDepth quality)
open PaddedPhysical (countPower)
open PulseSlot (Signals)
open ShearGatesWords (Block)
open SmallEraseTM (parameters)

def τ (A a : ℝ) (z : ℕ) := clockDepth a (quality ((accuracy A a+1)+1) a countPower)
  (L z) countPower

theorem τ_fast (A a : ℝ) : Fast (τ A a) := by sorry

def cells (A a : ℝ) (z : ℕ) :=
  BitCircuit.width (Block (r z) (κ A a z) × Block (r z) (κ A a z))

theorem cells_fast (A a : ℝ) : Fast (cells A a) := by sorry

def headerWidth (A a : ℝ) (z : ℕ) := BitCircuit.width (Signals (r z) (κ A a z) (τ A a z))
def headerGates (A a : ℝ) (dual : Bool) (z : ℕ) : Circuit (headerWidth A a z) :=
  Field.stage (τ A a z) (cells A a z) dual (which z)

theorem header_uniform (A a : ℝ) (dual : Bool) :
    Generation.Uniform parameters (headerWidth A a) (headerGates A a dual) := by sorry

theorem erase_uniform (A a : ℝ) (dual : Bool) :
    Generation.Uniform parameters (headerWidth A a) (fun z => dagger (headerGates A a dual z)) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Binary

end
end

-- Original Alphabet Schedule Signals
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Actual routed signal input and its coherent erasure

The same printer works for all retained times. The argument v is the
signed digit field already present in the port. Its bits and both
sample blocks are unchanged, including in coherent superpositions. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Field
open RoutingRecord Model BitCircuit PulseSlot PulseRoute HaarDynamics PulseCoordinate
open ShearGatesWords (Block)
open NandCompiler (ket join)
variable {p w κ τ : ℕ}

def empty : PulseChoice := (false,false,false,false)

theorem on_row (dual : Bool) (q : PulseChoice) (v : BitVec (τ+2)) (a : Word p)
    (x : Axis (2^p) (2^w) → ZMod (2^κ)) :
    run (stage τ (width (Block (2^w) κ × Block (2^w) κ)) dual q)
      (ket (code (signals a false empty v x))) =
      ket (code (signals a dual q v x)) := by sorry

def Prepared (p w κ τ : ℕ) (dual : Bool) (q : PulseChoice)
    (C : Circuit (width (Signals (2^w) κ τ))) : Prop :=
  C.length ≤ 4 ∧ ∀ {I : Type} [Fintype I] (u : I → Word p) (v : I → BitVec (τ+2))
    (x : I → Axis (2^p) (2^w) → ZMod (2^κ)) (c : I → ℂ),
    let ψ := ∑ i, c i • ket (code (signals (u i) false empty (v i) (x i)))
    let φ := ∑ i, c i • ket (code (signals (u i) dual q (v i) (x i)))
    run C ψ = φ ∧ run (dagger C) φ = ψ

theorem coherent (p w κ τ : ℕ) (dual : Bool) (q : PulseChoice) :
    Prepared p w κ τ dual q (stage τ (width (Block (2^w) κ × Block (2^w) κ)) dual q) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Field

namespace FourierSchur.OriginalAlphabet.PulseAddress.Binary
open RoutingRecord Model PulseSlot PulseRoute HaarDynamics PulseCoordinate
open NandCompiler (ket)
open BitCircuit (code)

def w (z : ℕ) := Moments.groupBits (raw z).2.2.1 (b z)
def p (z : ℕ) := b z - w z

theorem chosen_eq (dual : Bool) (y : ℝ) {z : ℕ} (hz : index z < total (L z)) :
    which z = PulseGrid.traceLabels (L z) dual y (index z) := by sorry

theorem headers (A a : ℝ) (dual : Bool) (y : ℝ) {z : ℕ} (hz : index z < total (L z)) :
    Field.Prepared (p z) (w z) (κ A a z) (τ A a z) dual
      (PulseGrid.traceLabels (L z) dual y (index z)) (headerGates A a dual z) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Binary

end
end

-- Original Alphabet Schedule Digit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Retained signed-digit weights in the actual pulse-time machine

The seven binary fields are k, l, K, D, L-1, the G.1 pulse index and
the addressed retained-time digit. Both sign-digit calls have weight -1.
The requested time is rescaled by the actual padded dimension divided by D.
-/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Digit
open EffectiveLibraryBits EffectiveLibraryBinary A2TM SmallEraseTM
open PaddedPhysical (countPower repetitions invert)
open Binary (g r index raw)
open Clock (Aux feed)
open PulseSlot.Signed (weights)
open GridPrinter (fmul)

def weight (p j : ℕ) : ℝ :=
  if j < p+1 then (2:ℝ)^min j p / 2^p else -1

theorem signed (p : ℕ) (i : Fin (p+1+2)) : weight p i.val = weights p i := by sorry

theorem exact_weight {α : Type} [Data α] {p j : α → ℕ} (hp : Small p) (hj : Fast j) :
    Exact (fun x => weight (p x) (j x)) := by sorry

def tag (z j : ℕ) := Nat.pair z j
def base (x : Aux) := x.2.unpair.1
def level (x : Aux) := x.1.val+1
def offset (q : ℕ) := (raw q.unpair.1).2.2.2.2
def bits (A C : ℝ) (x : Aux) := timePrecision (level x) A C
def input (A C : ℝ) (x : Aux) :=
  weight (bits A C x) x.2.unpair.2 * ((g (base x)*r (base x):ℕ):ℝ) /
    (raw (base x)).2.2.2.1
def depth (B a : ℝ) (x : Aux) := slope B a * level x
def pulses (B a : ℝ) (x : Aux) := repetitions (level x) (accuracy B a+1) a

theorem base_fast : Fast base := by sorry

theorem level_small : Small level := by sorry

theorem offset_fast : Fast offset := by sorry

theorem bits_small (A C : ℝ) : Small (bits A C) := by sorry

theorem input_exact (A C : ℝ) : Exact (input A C) := by sorry

theorem depth_small (B a : ℝ) : Small (depth B a) := by sorry

theorem pulses_fast (B a : ℝ) : Fast (pulses B a) := by sorry

theorem depth_ge (B a : ℝ) (q : ℕ) : offset q ≤ depth B a (feed offset q) := by sorry

def target (A C B a : ℝ) (dual : Bool) (x : Aux) :=
  duration (level x) (invert dual (input A C x))
    (PaddedTime.scale (input A C x) (pulses B a x)) (index (base x))

theorem target_printable (A C B a : ℝ) (dual : Bool) : Printable (target A C B a dual) := by sorry

theorem load_input (A C : ℝ) (z : ℕ) (j : Fin (timePrecision (Binary.L z) A C+1+2)) :
    input A C (feed offset (tag z j.val)) =
      weights (timePrecision (Binary.L z) A C) j * ((g z*r z:ℕ):ℝ)/(raw z).2.2.2.1 := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Digit

end
end

-- Original Alphabet Schedule Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 7.1, lines 2 and 8, on a signed retained-time digit

For every input digit and every chronological pulse, a single charged
binary machine prints actual X gates, not a list of real instructions.
It also prints their exact adjoint. Its physical output is a valid clock
word within one ulp of the time of the G.1 evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Digit
open Model SmallEraseTM Clock PaddedPhysical HaarFinalParam
open Binary (L index g r raw)
open PulseSlot.Signed (weights bounded)
open NandCompiler (ket zeros)
open PulseCompact (clock clockWord)

def ticks (B a : ℝ) (q : ℕ) := depth B a (feed offset q)
def width (B a : ℝ) (q : ℕ) := ticks B a q+2

theorem sync (B a : ℝ) (z j : ℕ) : ticks B a (tag z j) = Binary.τ B a z := by sorry

def padded (z : ℕ) (x : ℝ) := x*((g z*r z:ℕ):ℝ)/(raw z).2.2.2.1
def time (B a : ℝ) (dual : Bool) (z : ℕ) (y : ℝ) :=
  PulseGrid.traceTimes (L z) dual y (PaddedTime.scale y (Binary.times B a z)) (index z)

theorem target_eq (A C B a : ℝ) (dual : Bool) {z : ℕ} (hz : index z < total (L z))
    (j : Fin (timePrecision (L z) A C+1+2)) :
    target A C B a dual (feed offset (tag z j.val)) =
      time B a dual z (padded z (weights (timePrecision (L z) A C) j)) := by sorry

theorem time_unit (B a : ℝ) (dual : Bool) {z : ℕ} (hl : 240 ≤ L z)
    (hd : 1 ≤ (raw z).2.2.2.1) {x : ℝ} (hx : |x| ≤ 1) :
    |time B a dual z (padded z x)| ≤ 1 := by sorry

def Correct (n : ℕ) (t : ℝ) (Q : Circuit (n+2)) : Prop :=
  n+2 ≤ Q.length ∧ Q.length ≤ 2*(n+2) ∧
  ∃ s : ℝ, |s| ≤ 1 ∧ clock n s = s ∧ |s-t| ≤ ((2:ℝ)^n)⁻¹ ∧
    run Q (ket (zeros (n+2))) = ket (BitCircuit.code (clockWord n s)) ∧
    run (dagger Q) (ket (BitCircuit.code (clockWord n s))) = ket (zeros (n+2))

theorem correct_of_unit {n : ℕ} {t : ℝ} {Q : Circuit (n+2)}
    (hc : Clock.Prepared n t Q) (ht : |t| ≤ 1) : Correct n t Q := by sorry

theorem generated (A C B a : ℝ) (dual : Bool) :
    ∃ Q : ∀ q, Circuit (width B a q),
      Generation.Uniform parameters (width B a) Q ∧
      Generation.Uniform parameters (width B a) (fun q => dagger (Q q)) ∧
      ∀ z, 240 ≤ L z → 1 ≤ (raw z).2.2.2.1 → index z < total (L z) →
        ∀ j : Fin (timePrecision (L z) A C+1+2),
          Correct (ticks B a (tag z j.val))
            (time B a dual z (padded z (weights (timePrecision (L z) A C) j)))
            (Q (tag z j.val)) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Digit

end
end

-- Original Alphabet Schedule Active
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Gate generators for the time, routed controls and grid switch of a pulse -/
set_option autoImplicit false
set_option maxHeartbeats 980000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Digit
open Model SmallEraseTM
open Binary (L index g r raw)
open PulseSlot.Signed (weights)

theorem tensor {n : ℕ} {t : ℝ} {Q : Circuit (n+2)} (hc : Correct n t Q) :
    Clock.Acts n t Q := by sorry

def At (A C B a : ℝ) (dual : Bool) (Q : ∀ q, Circuit (width B a q))
    (z : ℕ) (j : Fin (timePrecision (L z) A C+1+2)) : Prop :=
  Clock.Acts (ticks B a (tag z j.val))
    (time B a dual z (padded z (weights (timePrecision (L z) A C) j))) (Q (tag z j.val))

theorem generated_controls (A C B a : ℝ) (d dual : Bool) :
    ∃ Q : ∀ q, Circuit (width B a q),
    Generation.Uniform parameters (width B a) Q ∧
    Generation.Uniform parameters (width B a) (fun q => dagger (Q q)) ∧
    Generation.Uniform parameters (Binary.headerWidth B a) (Binary.headerGates B a dual) ∧
    Generation.Uniform parameters (Binary.headerWidth B a)
      (fun z => dagger (Binary.headerGates B a dual z)) ∧
    Generation.Uniform parameters (Binary.width B a) (Binary.front B a d) ∧
    Generation.Uniform parameters (Binary.width B a) (fun z => dagger (Binary.front B a d z)) ∧
    ∀ z, 240 ≤ L z → 1 ≤ (raw z).2.2.2.1 → index z < total (L z) →
    ∀ j : Fin (timePrecision (L z) A C+1+2),
      ticks B a (tag z j.val) = Binary.τ B a z ∧
      (Q (tag z j.val)).length ≤ 2*(ticks B a (tag z j.val) + 2) ∧
      At A C B a dual Q z j := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Digit

end
end

-- Original Alphabet Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Printing a full bank of distinct local circuits

Each local request consists of the original binary size and one natural
index. The printer translates every wire to its own consecutive block. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank
open Model Model.Generation Control EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters)
open SmallUniform (indexed)
open GridPrinter (fadd fmul)
open Hot (bankLayout rows rows_at batch batch_action)
open GridTensorCore (state)
variable {m n : ℕ} {N W : ℕ → ℕ}

def bank (C : Fin n → Circuit m) := batch (rows n m) C (List.finRange n)

theorem run_bank (C : Fin n → Circuit m) (x : Fin n → Space m) :
    run (bank C) (state (rows n m) x) = state (rows n m) (fun i => run (C i) (x i)) := by sorry

theorem length_bank (C : Fin n → Circuit m) {l u : ℕ}
    (h : ∀ i, l ≤ (C i).length ∧ (C i).length ≤ u) :
    n*l ≤ (bank C).length ∧ (bank C).length ≤ n*u := by sorry

def circuit (N : ℕ → ℕ) (D : ∀ x, ℕ → Circuit (W x)) (x : ℕ) :=
  bank (fun i : Fin (N x) => D x i.val)

def slot (hn : ∀ x, 0 < N x) (x i : ℕ) : Fin (N x) := ⟨i%N x,Nat.mod_lt i (hn x)⟩
def row (hn : ∀ x, 0 < N x) (D : ∀ x, ℕ → Circuit (W x)) (x i : ℕ) :=
  place (bankLayout (rows (N x) (W x)) (slot hn x i)) (D x i)

theorem as_rows (hn : ∀ x, 0 < N x) (D : ∀ x, ℕ → Circuit (W x)) :
    SmallUniform.rows (row hn D) N = circuit N D := by sorry

theorem uniform {D : ∀ x, ℕ → Circuit (W x)} (hn : ∀ x, 0 < N x) (hN : Fast N) (hW : Fast W)
    (hd : Generation.Uniform parameters (fun z => W z.unpair.1) (indexed D))
    (hl : ∀ x (i : Fin (N x)), 0 < (D x i.val).length) :
    Generation.Uniform parameters (fun x => N x*W x) (circuit N D) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Bank

end
end

-- Original Alphabet Outer Request
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One binary address for both contraction loops and the retained time digit

Inputs are k, l, K, D, L-1, inner index, signed digit, outer index and
original alphabet size j. No rounded times or parity decisions are supplied. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Outer
open EffectiveLibraryBits A2TM SmallEraseTM PaddedPhysical
open Binary (L index raw)
open Digit (level base pulses depth padded)
open Clock (Aux feed)
open PulseSlot.Signed (weights)

def tag (z h u j : ℕ) := Nat.pair (Digit.tag z h) (Nat.pair u j)
def sub (x : Aux) : Aux := (x.1,x.2.unpair.1)
def outer (q : ℕ) := q.unpair.2.unpair.1
def alphabet (q : ℕ) := q.unpair.2.unpair.2
def inner (q : ℕ) := q.unpair.1.unpair.1
def offset (q : ℕ) := Digit.offset q.unpair.1
def ticks (B a : ℝ) (q : ℕ) := depth B a (feed offset q)
def width (B a : ℝ) (q : ℕ) := ticks B a q+2

theorem coordinates (z h u j : ℕ) :
    inner (tag z h u j) = z ∧ outer (tag z h u j) = u ∧ alphabet (tag z h u j) = j := by sorry

theorem sub_fast : Fast sub := by sorry

theorem inner_fast : Fast inner := by sorry

theorem outer_fast : Fast outer := by sorry

theorem alphabet_fast : Fast alphabet := by sorry

theorem offset_fast : Fast offset := by sorry

theorem sync (B a : ℝ) (z h u j : ℕ) : ticks B a (tag z h u j) = Binary.τ B a z := by sorry

theorem depth_ge (B a : ℝ) (q : ℕ) : offset q ≤ depth B a (feed offset q) := by sorry

def target (A C R B a : ℝ) (x : Aux) :=
  let y := time (level x) (R+1) (a+1) (Digit.input A C (sub x)) (outer x.2)
  duration (level x) (invert true y) (PaddedTime.scale y (pulses B a x)) (index (base (sub x)))

theorem target_printable (A C R B a : ℝ) : Printable (target A C R B a) := by sorry

def atDigit (A C R a : ℝ) (z : ℕ) (h : Fin (timePrecision (L z) A C+1+2)) (u : ℕ) :=
  time (L z) (R+1) (a+1) (padded z (weights (timePrecision (L z) A C) h)) u

theorem target_eq (A C R B a : ℝ) {z : ℕ} (hz : index z < PulseAddress.total (L z))
    (h : Fin (timePrecision (L z) A C+1+2)) (u j : ℕ) :
    target A C R B a (feed offset (tag z h.val u j)) =
      Digit.time B a true z (atDigit A C R a z h u) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Outer

end
end

-- Pulse Slot Emitted
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The full chronological list of clock registers of a retained digit.
The width, signed samples and their uncomputation all refer to one fixed
pair of uniform machines, with the level and pulse index in binary. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model OriginalAlphabet OriginalAlphabet.PulseAddress
open PaddedPhysical (countPower repetitions schedule)
open PulseGrid (quality clockDepth traceTimes)
open PulseCompact (clockWord clock)
open Signed (weights)
open NandCompiler (ket zeros)
open SmallEraseTM (parameters)
open scoped Classical

def depth (L : ℕ) (B a : ℝ) :=
  clockDepth a (quality ((accuracy B a+1)+1) a countPower) L countPower

def address (k l K D L i j : ℕ) := Digit.tag (Binary.request k l K D (L-1) i) j

def argument (L D : ℕ) (x : ℝ) :=
  x*((2^HaarFinalParam.bits L countPower D:ℕ):ℝ)/D

def target (L : ℕ) (B a : ℝ) (dual : Bool) (y : ℝ) :=
  traceTimes L dual y (PaddedTime.scale y (repetitions L (accuracy B a+1) a))

def Emitted {n : ℕ} (Q : Circuit (n+2)) (τ : ℕ) (sample t : ℝ) : Prop :=
  n = τ ∧ n+2 ≤ Q.length ∧ Q.length ≤ 2*(n+2) ∧
  PulseCompact.Program.Resolution τ sample t ∧
  run Q (ket (zeros (n+2))) = ket (BitCircuit.code (clockWord n sample)) ∧
  run (dagger Q) (ket (BitCircuit.code (clockWord n sample))) = ket (zeros (n+2)) ∧
  Q = Clock.circuit (BitCircuit.code (clockWord n sample))

theorem emitted {n τ : ℕ} {v : ℤ} {t : ℝ} (h : n = τ)
    (hr : |v| ≤ 2^n) (he : |Clock.read n v-t| ≤ ((2:ℝ)^n)⁻¹) :
    ∃ sample, Emitted (n:=n) (Clock.load (n+2) v) τ sample t := by sorry

def Bank (A C B a : ℝ) (dual : Bool) (Q : ∀ z, Circuit (Digit.width B a z)) : Prop :=
  ∀ k l K D L : ℕ, 240 ≤ L → 1 ≤ D → ∀ j : Fin (timePrecision L A C+1+2),
  let y := argument L D (weights (timePrecision L A C) j)
  ∃ sample : ℕ → ℝ, ∀ i < (schedule L dual y).length,
    Emitted (n:=Digit.ticks B a (address k l K D L i j.val))
      (Q (address k l K D L i j.val)) (depth L B a) (sample i) (target L B a dual y i)

theorem bank (A C B a : ℝ) (dual : Bool) :
    ∃ Q : ∀ z, Circuit (Digit.width B a z),
      Generation.Uniform parameters (Digit.width B a) Q ∧
      Generation.Uniform parameters (Digit.width B a) (fun z => dagger (Q z)) ∧
      Bank A C B a dual Q := by sorry

end FourierSchur.PulseSlot.Playback

end
end

-- Original Alphabet Bank Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # All signed clock words in one consecutive bank

The widths may depend on the problem, but are constant across the
chronological pulse index. The subroutine for each pulse is obtained by
pairing the size with a binary index. -/
set_option autoImplicit false
set_option maxHeartbeats 940000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank
open Model EffectiveLibraryBits SmallEraseTM GridTensorCore
open SmallUniform (indexed)
open NandCompiler (ket zeros)
open PulseCompact (clock clockWord)
open Hot (rows)
variable {N W : ℕ → ℕ} {n m : ℕ}

theorem from_indexed (C : ∀ z : ℕ, Circuit (W z.unpair.1)) :
    ∃ D : ∀ x, ℕ → Circuit (W x), indexed D = C := by sorry

theorem lower {f : ℕ → ℕ → ℝ} (D : ∀ x, ℕ → Circuit (W x+2))
    (h : ∀ z : ℕ, Clock.Prepared (W z.unpair.1) (f z.unpair.1 z.unpair.2) (indexed D z))
    (x i : ℕ) : Clock.Prepared (W x) (f x i) (D x i) := by sorry

def loaded (n m : ℕ) (s : Fin n → ℝ) :=
  state (rows n (m+2)) (fun i => ket (BitCircuit.code (clockWord m (s i))))

def blank (n m : ℕ) := state (rows n (m+2)) (fun _ => ket (zeros (m+2)))

def Prepared (n m : ℕ) (t : Fin n → ℝ) (C : Circuit (n*(m+2))) : Prop :=
  n*(m+2) ≤ C.length ∧ C.length ≤ n*(2*(m+2)) ∧
  ∃ s : Fin n → ℝ, (∀ i, |s i| ≤ 1 ∧ clock m (s i) = s i ∧
    (|t i| ≤ 1 → |s i-t i| ≤ ((2:ℝ)^m)⁻¹)) ∧
    run C (blank n m) = loaded n m s ∧ run (dagger C) (loaded n m s) = blank n m

theorem prepared {t : Fin n → ℝ} (C : Fin n → Circuit (m+2))
    (h : ∀ i, Clock.Prepared m (t i) (C i)) : Prepared n m t (bank C) := by sorry

theorem pack {f : ℕ → ℕ → ℝ} (hn : ∀ x, 0 < N x) (hN : Fast N) (hW : Fast W)
    (C : ∀ z : ℕ, Circuit (W z.unpair.1+2))
    (hc : Generation.Uniform parameters _ C)
    (h : ∀ z : ℕ, Clock.Prepared (W z.unpair.1) (f z.unpair.1 z.unpair.2) (C z)) :
    ∃ Q : ∀ x, Circuit (N x*(W x+2)),
      Generation.Uniform parameters _ Q ∧
      Generation.Uniform parameters _ (fun x => dagger (Q x)) ∧
      ∀ x, Prepared (N x) (W x) (fun i => f x i.val) (Q x) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Bank

end
end

-- Original Alphabet Outer Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The physical clock and its inverse in the actual contraction sequence -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Outer
open Model SmallEraseTM PaddedPhysical
open Binary (L index raw g r)
open Digit (padded)
open PulseSlot.Signed (weights bounded)
open HaarFinalParam (duration_range)
variable {z u : ℕ}

theorem at_valid (A C R a : ℝ) (hl : 240 ≤ L z) (hd : 1 ≤ (raw z).2.2.2.1)
    (hu : u < length (L z) (R+1) (a+1)) (h : Fin (timePrecision (L z) A C+1+2)) :
    |atDigit A C R a z h u| ≤ ((g z*r z:ℕ):ℝ)/(raw z).2.2.2.1 := by sorry

theorem unit (A C R B a : ℝ) (hl : 240 ≤ L z) (hd : 1 ≤ (raw z).2.2.2.1)
    (hu : u < length (L z) (R+1) (a+1)) (h : Fin (timePrecision (L z) A C+1+2)) :
    |Digit.time B a true z (atDigit A C R a z h u)| ≤ 1 := by sorry

def At (A C R B a : ℝ) (Q : ∀ q, Circuit (width B a q)) (z : ℕ)
    (h : Fin (timePrecision (L z) A C+1+2)) (u j : ℕ) : Prop :=
  Clock.Acts (ticks B a (tag z h.val u j))
    (Digit.time B a true z (atDigit A C R a z h u)) (Q (tag z h.val u j))

theorem generated (A C R B a : ℝ) :
    ∃ Q : ∀ q, Circuit (width B a q),
    Generation.Uniform parameters (width B a) Q ∧
    Generation.Uniform parameters (width B a) (fun q => dagger (Q q)) ∧
    ∀ z, 240 ≤ L z → 1 ≤ (raw z).2.2.2.1 → index z < PulseAddress.total (L z) →
    ∀ u, u < length (L z) (R+1) (a+1) →
    ∀ (h : Fin (timePrecision (L z) A C+1+2)) (j : ℕ),
      ticks B a (tag z h.val u j) = Binary.τ B a z ∧
      (Q (tag z h.val u j)).length ≤ 2*(ticks B a (tag z h.val u j)+2) ∧
      At A C R B a Q z h u j := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Outer

end
end

-- Original Alphabet Outer Parity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The parity-conjugation gate list selected by the outer schedule -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Outer.Parity
open Computability EffectiveLibraryBits EffectiveLibraryTime Model Model.Generation
open Threshold.Parity (Input)
open Binary (L raw)
open TMPlaceCore (cat fast_unsigned)
open SmallEraseTM (parameters)
open HaarPair (PairSpace)

def fields (q : ℕ) : Input :=
  ((raw (inner q)).1,(raw (inner q)).2.1,Binary.b (inner q),alphabet q)
def active (q : ℕ) := switch (L (inner q)) (outer q)
def width (q : ℕ) := Threshold.Parity.size (fields q)
def base (q : ℕ) : Circuit (width q) := Threshold.Parity.program (fields q)
def gates := guard active base

theorem fields_fast : Fast fields := by sorry

theorem active_fast : Fast active := by sorry

theorem width_fast : Fast width := by sorry

theorem base_uniform : Generation.Uniform parameters width base := by sorry

theorem uniform : Generation.Uniform parameters width gates := by sorry

theorem inverse_uniform : Generation.Uniform parameters width (fun z => dagger (gates z)) := by sorry

def Realizes (x : Input) (i : Fin 2) (C : Circuit (Threshold.Parity.size x)) : Prop :=
  ∀ {s : ℕ} (e : s = 2^x.2.2.1) (h : x.2.2.2 ≤ s), 1 ≤ x.2.2.1 →
    C.length ≤ parityCost x.1 x.2.2.1 ∧
    ∀ v : PairSpace x.1 x.2.1 s,
      let y := if i = 0 then v else parity x.1 x.2.1 s (inside h) v
      run C (pairEncode x.1 x.2.1 e v.val) = pairEncode x.1 x.2.1 e y.val ∧
      run (dagger C) (pairEncode x.1 x.2.1 e y.val) = pairEncode x.1 x.2.1 e v.val

theorem realize (x : Input) (b : Bool) :
    Realizes x (label b) (if b then Threshold.Parity.program x else []) := by sorry

theorem physical (z h u j : ℕ) :
    Realizes (fields (tag z h u j)) (label (switch (L z) u)) (gates (tag z h u j)) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Outer.Parity

end
end

-- Pulse Slot Write Header
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Execute the printed gate list on the time field, then set the four
pulse flags. This lemma addresses the entire tape, not a single block. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model BitCircuit Control NandCompiler
open OriginalAlphabet.PulseAddress
open HaarDynamics (PulseChoice)
open PulseCompact (beside beside_length)
variable {m n τ : ℕ}

theorem next {x y : Bits n} (v : Bits m) {C : Circuit n} (hc : run C (ket x) = ket y) :
    run (beside m C) (ket (join v x)) = ket (join v y) := by sorry

theorem first_run {x y : Bits n} (v : Bits m) {C : Circuit n} (hc : run C (ket x) = ket y) :
    run (place (flat n m) C) (ket (join x v)) = ket (join y v) := by sorry

theorem leading_zero (m : ℕ) : join (code false) (zeros m) = zeros (1+m) := by sorry

theorem prepend_false {y : Bits n} {C : Circuit n}
    (h : run C (ket (zeros n)) = ket y) :
    run (beside 1 C) (ket (zeros (1+n))) = ket (join (code false) y) := by sorry

def enter (Q : Circuit (τ+2)) : Circuit (width (Header τ)) :=
  beside 1 (beside 1 (beside 1 (beside 1 Q)))

theorem enter_run {Q : Circuit (τ+2)} {v : BitVec (τ+2)}
    (h : run Q (ket (zeros (τ+2))) = ket (code v)) :
    run (enter Q) (ket (zeros (width (Header τ)))) =
    ket (code (false,false,false,false,v)) := by sorry

def writeHeader (m : ℕ) (dual : Bool) (q : PulseChoice) (Q : Circuit (τ+2)) :=
  place (flat (width (Header τ)) m) (enter Q) ++ Field.stage τ m dual q

theorem header_charge (m : ℕ) (dual : Bool) (q : PulseChoice) (Q : Circuit (τ+2)) :
    (writeHeader m dual q Q).length ≤ Q.length+4 := by sorry

theorem header_run {Q : Circuit (τ+2)} {v : BitVec (τ+2)}
    (h : run Q (ket (zeros (τ+2))) = ket (code v))
    (x : Bits m) (dual : Bool) (q : PulseChoice) :
    run (writeHeader m dual q Q) (ket (join (zeros (width (Header τ))) x)) =
      ket (join (code (header dual q v)) x) := by sorry

end FourierSchur.PulseSlot.Playback

end
end

-- Original Alphabet Bank Request
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The full G.1 bank count and physical precision from the size record -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank
open Model EffectiveLibraryBits A2TM SmallEraseTM PaddedPhysical
open Clock (Aux feed)
open GridPrinter.Request (parse key parse_key parse_fast)
open Hot.Actual (pair_nat)
open HaarDynamics (PulseChoice)

theorem stamp_pos (q : Pulse.Tree PulseChoice) (b e : Bool) : 0 < (stamp q b e).length := by sorry

theorem marks_pos : 0 < marks.length := by sorry

theorem total_pos {L : ℕ} (hl : 0 < L) : 0 < total L := by sorry

def input (k l K d L₀ h : ℕ) := Nat.pair (key (k,l,K,d,L₀)) h
def pulse (x i : ℕ) := Nat.pair x.unpair.1 i
def offset (x : ℕ) := (parse x.unpair.1).2.2.2.2
def level (x : ℕ) := offset x+1
def count (x : ℕ) := total (level x)
def ticks (B a : ℝ) (x : ℕ) := slope B a * level x
def width (B a : ℝ) (x : ℕ) := count x*(ticks B a x+2)

theorem time_slot (x i : ℕ) :
    Binary.L (pulse x i) = level x ∧ Binary.index (pulse x i) = i := by sorry

theorem offset_fast : Fast offset := by sorry

theorem level_fast : Fast level := by sorry

theorem count_fast : Fast count := by sorry

theorem count_pos (x : ℕ) : 0 < count x := by sorry

theorem ticks_fast (B a : ℝ) : Fast (ticks B a) := by sorry

def plain (q : ℕ) := Digit.tag (pulse q.unpair.1 q.unpair.2) q.unpair.1.unpair.2
theorem plain_fast : Fast plain := by sorry

def lifted (f : ℕ → ℕ) (q : Aux) : Aux := (q.1,f q.2)
theorem lifted_fast {f : ℕ → ℕ} (hf : Fast f) : Fast (lifted f) := by sorry

theorem direct {M O : ℕ → ℕ} (hm : ∀ x, 0 < M x) (hM : Fast M) (hO : Fast O) {s : Aux → ℝ} (k : ℕ) (hk : 0 < k) (hs : Printable s) :
    ∃ Q : ∀ x, Circuit (M x*(k*(O x+1)+2)),
    Generation.Uniform parameters (fun x => M x*(k*(O x+1)+2)) Q ∧
    Generation.Uniform parameters (fun x => M x*(k*(O x+1)+2)) (fun x => dagger (Q x)) ∧
    ∀ x, Prepared (M x) (k*(O x+1))
      (fun i => s (⟨O x⟩,Nat.pair x i.val)) (Q x) := by sorry

theorem generate {s : Aux → ℝ} (B a : ℝ) (hs : Printable s) :
    ∃ Q : ∀ x, Circuit (width B a x),
    Generation.Uniform parameters (width B a) Q ∧
    Generation.Uniform parameters (width B a) (fun x => dagger (Q x)) ∧
    ∀ x, Prepared (count x) (ticks B a x)
      (fun i => s (⟨offset x⟩,Nat.pair x i.val)) (Q x) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Bank

end
end

-- Pulse Slot Reassociate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reorder entire encoded registers and reassociate without charging a
Boolean reconstruction circuit for each signal. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model NandCompiler Reach
variable {n m t : ℕ} {I : Type}

theorem rotate_bits (x : I → Bits n) (y : I → Bits m) :
    Reach (fun i => ket (join (x i) (y i))) (fun i => ket (join (y i) (x i))) (n+m) := by sorry

theorem assoc_bits (x : Bits n) (y : Bits m) (z : Bits t) :
    join x (join y z) = leading (n+(m+t)) (join (join x y) z) := by sorry

theorem regroup (x : I → Bits n) (y : I → Bits m) (z : I → Bits t) :
    Reach (fun i => ket (join (x i) (join (y i) (z i))))
      (fun i => ket (join (join (x i) (y i)) (z i))) 0 := by sorry

end FourierSchur.PulseSlot.Playback

end
end

-- Original Alphabet Bank Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 7.1, lines 2 and 8, for the entire inner G.1 word

The printer now receives no pulse index. At each fixed retained digit it
prepares all chronological clock cells on one contiguous physical tape.
The reverse printer returns the entire tape to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank
open Model EffectiveLibraryBits A2TM
open SmallEraseTM (Printable parameters)
open NandCompiler (ket zeros)
open Clock (Aux)
open PulseSlot.Signed (weights)
open PaddedPhysical (countPower)

def target (A C B a : ℝ) (dual : Bool) (x : Aux) :=
  Digit.target A C B a dual (lifted plain x)

theorem target_printable (A C B a : ℝ) (dual : Bool) : Printable (target A C B a dual) := by sorry

def weight (A C : ℝ) (x : ℕ) := Digit.weight (timePrecision (level x) A C) x.unpair.2
def padded (A C : ℝ) (x : ℕ) := Digit.padded (pulse x 0) (weight A C x)
def time (A C B a : ℝ) (dual : Bool) (x i : ℕ) :=
  Digit.time B a dual (pulse x i) (padded A C x)

theorem weight_le (A C : ℝ) (x : ℕ) : |weight A C x| ≤ 1 := by sorry

theorem input_at (A C : ℝ) (x i : ℕ) :
    Digit.input A C (lifted plain (⟨offset x⟩,Nat.pair x i)) =
      Digit.padded (pulse x i) (weight A C x) := by sorry

theorem same (A C : ℝ) (x i : ℕ) :
    Digit.padded (pulse x i) (weight A C x) = padded A C x := by sorry

theorem target_at (A C B a : ℝ) (dual : Bool) (x : ℕ) (i : Fin (count x)) :
    target A C B a dual (⟨offset x⟩,Nat.pair x i.val) = time A C B a dual x i.val := by sorry

theorem time_bound (A C B a : ℝ) (dual : Bool) {x : ℕ} (hl : 240 ≤ level x)
    (hd : 1 ≤ (Binary.raw (pulse x 0)).2.2.2.1) (i : ℕ) :
    |time A C B a dual x i| ≤ 1 := by sorry

theorem generated (A C B a : ℝ) (dual : Bool) :
    ∃ Q : ∀ x, Circuit (width B a x),
    Generation.Uniform parameters (width B a) Q ∧
    Generation.Uniform parameters (width B a) (fun x => dagger (Q x)) ∧
    ∀ x, Prepared (count x) (ticks B a x)
      (fun i => time A C B a dual x i.val) (Q x) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Bank

end
end

-- Pulse Slot Header Reach
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Write the actual chronological clock and flags and leave all spectator
bits intact. The active time gates have an explicit slot in this preparation. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model BitCircuit NandCompiler
open HaarDynamics (PulseChoice)
open ShuffleLift (slot slot_ket)
open PulseCompact (clockWord)
variable {n m t τ : ℕ} {I : Type}

theorem write_prefix {Q : Circuit (τ+2)} {v : BitVec (τ+2)}
    (h : run Q (ket (zeros (τ+2))) = ket (code v))
    (x : I → Bits m) (dual : Bool) (q : PulseChoice) :
    Reach (fun i => ket (x i)) (fun i => ket (join (code (header dual q v)) (x i)))
      (m+width (Header τ)+(Q.length+4)) := by sorry

theorem prepend_region {x : I → Bits n} {y : I → Bits m} {B : ℕ}
    (h : Reach (fun i => ket (x i)) (fun i => ket (y i)) B) (z : I → Bits t) :
    Reach (fun i => ket (join (z i) (x i))) (fun i => ket (join (z i) (y i))) B := by sorry

theorem feed {Q : Circuit (τ+2)} {v : BitVec (τ+2)}
    (h : run Q (ket (zeros (τ+2))) = ket (code v))
    (hQ : Q.length ≤ 2*(τ+2)) (x : I → Bits m) (y : I → Bits n)
    (dual : Bool) (q : PulseChoice) :
    Reach (fun i => ket (join (x i) (y i)))
      (fun i => ket (join (join (code (header dual q v)) (x i)) (y i)))
      (m+n+width (Header τ)+(2*(τ+2)+4)) := by sorry

end FourierSchur.PulseSlot.Playback

end
end
