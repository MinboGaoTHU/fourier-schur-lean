import Reference.PulseCircuits.VariableScan
import Reference.SparsePulses.SampleFull
import Reference.PulseCircuits.PaddedClock
import Reference.PulseCircuits.TapePrinted
import Reference.AlphabetCircuits.HotControl
import Reference.PulseGeneration.EdgePhysical
import Reference.CircuitPrimitives.SmallUniformBlockAddress

-- Pulse Slot Variable Repeat
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual repetition of one physical word, including the four-power
time scale, the seeded state and the approximation of its final orbit. -/
set_option autoImplicit false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open PulseSlot.Visit (budget)
open PulseGrid
open Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature PaddedPhysical
open Model (run Circuit)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}
variable {y u : ℝ}

universe ι
variable {p w : ℕ}
variable {N price : ℕ}

variable {o q a₀ : ℕ} {T : Circuit o}

theorem finite_trajectory
    (hg : (2^p) = Moments.groupCount K (bits L countPower D))
    (hr : (2^w) = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD₁ : 1 ≤ D) (dual d : Bool) (y : ℝ) (hy : |y| ≤ (((2^p)*(2^w):ℕ):ℝ)/D)
    (hs : (2*(countPower+4+smallPower ((A+1)+1) (a+1)*4))^2 ≤ L)
    (hf : let m := (schedule L dual y).length
          let t := traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1) a))
          m ≤ cap L countPower → (∀ i < m, |t i| ≤ duration L countPower) →
          Variable.word.{ι} T a₀ q hg hr a ((A+1)+1) C m price dual d (traceLabels L dual y) t) :
    Variable.path.{ι} T a₀ (repetitions L (A+1) a * (OriginalAlphabet.PulseAddress.total L*q)) hg hr a A C price dual d y := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Passing from the normalized coherent estimate to arbitrary magnitudes
in the individual sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open NandCompiler PulseGrid

open Control (flat)
open GridFlagAux (turn)
open Visit (budget)

variable {q a₀ s B : ℕ} {Z : Circuit s} {ε : ℝ}
open PaddedPhysical (SetZero)
open OriginalAlphabet.VacuumGrid (target)
open scoped Real

theorem scale_active {dual : Bool} {y : ℝ}
    {V : Circuit M} (h : width (Pair p w K) ≤ M)
    (c : Frame p w K k) (f : Frame p w K l) (x : States k l (2^p) (2^w)) (hx : SetZero x)
    (unit : x ≠ 0 → ∀ v : States k l (2^p) (2^w), SetZero v → ‖v‖ = 1 →
      ‖defect V h (padData c f v) (padData c f (target k l (2^p) (2^w) dual y v))‖ ≤ ε) :
    ‖defect V h (padData c f x) (padData c f (target k l (2^p) (2^w) dual y x))‖ ≤ ‖x‖*ε := by sorry

theorem pointwise_block {dual : Bool} {y : ℝ} (hf : cleanBlock.{0} Z a₀ q K p w B dual y ε) :
    ∃ M, ∃ h : width (Pair p w K) ≤ M, ∃ V : Circuit M, budget Z a₀ V q B ∧
    ∀ x : AllWords p w K, withinCapacity x → ∀ i,
      ‖defect V h (wordPart i (x i)) (wordPart i (moved dual y x i))‖ ≤ ‖x i‖*ε := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Tensor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A shared tensor processor, active length independent, for the complete
chronological word. The price is computed before choosing both masks. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open PulseSlot.Visit (solved copied)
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

variable {o : ℕ} {T : Circuit o}

variable {p w : ℕ}

def pulsePrice (K p w L : ℕ) (a A : ℝ) :=
  let τ := clockDepth a (quality ((A+1)+1) a countPower) L countPower
  let b := HaarTail.capacity (2^w) L countPower
  let n := ⌈guardedCost (K+b^2) (Price (2^w) b (repeats L (degree countPower)) τ τ 0)⌉₊
  perStep K p w L countPower (2*τ) τ n

theorem dense_from_tensor (hg : (2^p) = Moments.groupCount K (bits L countPower D))
    (hr : (2^w) = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hD₁ : 1 ≤ D)
    (hs : solved T (2^w) L a A) (hC : 128*(a+1) ≤ C)
    (dual grid : Bool) (y : ℝ) (hy : |y| ≤ (((2^p)*(2^w):ℕ):ℝ)/D)
    (sample : ℕ → ℝ) (hsample : ∀ j < (PaddedPhysical.schedule L dual y).length,
       PulseCompact.Program.Resolution (clockDepth a (quality ((A+1)+1) a countPower) L countPower)
         (sample j) (traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1) a)) j)) :
    Variable.path.{ι} T 1 (copied L (2^p) a A) hg hr a A C
      (pulsePrice K p w L a A) dual grid y := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Together
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The cleaned block, simultaneous in both active masks, for arbitrary
magnitudes. The time digit and masks may later be entangled with a reference. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open NandCompiler PulseGrid

open Control (flat)
open GridFlagAux (turn)
open Visit (budget)

variable {q a₀ s B : ℕ} {Z : Circuit s} {ε : ℝ}
open PaddedPhysical (SetZero)
open OriginalAlphabet.VacuumGrid (target)
open scoped Real

theorem together_block {dual : Bool} {y : ℝ} (hε : 0 ≤ ε)
    (hf : cleanBlock.{0} Z a₀ q K p w B dual y ε) :
    ∃ N, ∃ e : width (Pair p w K) ≤ N, ∃ U : Circuit N,
      budget Z a₀ U q (2*saveCost p w K+B) ∧
      ∀ x : AllWords p w K, withinCapacity x →
        ‖defect U e (collect x) (collect (moved dual y x))‖ ≤ ‖collect x‖*ε := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Clocks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same processor before any mask, both directions of the uniformly
generated clock service, and the genuine output state for every time digit. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open PulseSlot.Padded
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

open PulseSlot.Visit (copied solved choose_tensor)
theorem generated_dense {σ : ℝ} (hσ : Rank.omega < σ) (ha : (power countPower:ℝ) ≤ a)
    (hA : 0 < A) (dual : Bool) :
    let A₀ := Playback.level A a
    let R := OriginalAlphabet.PulseAddress.Digit.width (A+1+1+1) a
    ∃ Q : ∀ z, Circuit (R z),
    Generation.Uniform parameters R Q ∧
    Generation.Uniform parameters R (fun z => dagger (Q z)) ∧
    Playback.Bank A₀ (a+1) (A+1+1+1) a dual Q ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K p w D L : ℕ) (hg : 2^p = Moments.groupCount K (bits L countPower D))
      (hr : 2^w = Moments.groupSize K (bits L countPower D)),
      ready a A₀ L → 1 ≤ D → (D:ℝ) ≤ Real.exp (a*L) →
      let b := HaarTail.capacity (2^w) L countPower
      let P := fourierPrice b L B σ (directFourier b L a (A₀+1+1+1) F s) E
      let A₁ := A₀+1+1+1
      ∃ o, ∃ T : Circuit o, (T.length:ℝ) ≤ P ∧ solved T (2^w) L a A₁ ∧
      ∀ j : Fin (timePrecision L A₀ (a+1)+2),
        let y := Retained.weight _ j * (((2^p)*(2^w):ℕ):ℝ) / D
        (∃ sample, Playback.record 0 0 K D L A₀ (A+1+1+1) a dual Q j y sample) ∧
        Variable.path.{ι} T 1 (copied L (2^p) a A₁) hg hr a A₁ (designCoefficient a)
          (pulsePrice K p w L a A₁) dual false y := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Retained
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single controlled list on the actual retained time and the full
masked input family. The error includes cleanup and arbitrary references. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open NandCompiler PulseGrid

open Control (flat)
open GridFlagAux (turn)
open Visit (budget)

variable {q a₀ s B : ℕ} {Z : Circuit s} {ε : ℝ}
open PaddedPhysical (SetZero)
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open scoped Real

open Control
open Retained (value front coherent_reference input)
variable {D L d : ℕ} {A a : ℝ}

universe ι
def atTime (Z : Circuit s) (a₀ q K p w D L B : ℕ) (dual : Bool) (A a : ℝ) : Prop :=
  let b := timePrecision L A (a+1)
  ∃ M, ∃ hw : width (Pair p w K) ≤ M, ∃ U : Circuit (b+2+M),
    budget Z (a₀+1) U ((b+2)*q) ((b+2)*(22*(2*saveCost p w K+B))) ∧
    ∀ {I : Type ι} (x : I → Bits (b+2) → ℝ) (v : I → Bits (b+2) → inputs p w K),
      (∀ i u, v i u ≠ 0 → |x i u| ≤ 1 ∧ Retained.bits b (x i u) = u) →
      HasSum (fun i => ∑ u, ‖v i u‖^2) 1 →
      let f := encodeWords (p:=p) (w:=w) (K:=K)
      let w' := fun i u => action D dual (x i u) (v i u)
      let err := fun i => ‖defect U (Nat.add_le_add_left hw (b+2))
        (input f (v i)) (input f (w' i))‖^2
      Summable err ∧ √(∑' i,err i) ≤ Real.exp (-A*L)

theorem join_digits (hd : 1 ≤ D) (hL : 240 ≤ L) (e : 2^p*2^w = 2^d)
    (hs : ((2^p*2^w:ℕ):ℝ) ≤ Real.exp ((a+1)*L)) (dual : Bool)
    (hc : Retained.coefficient A (a+1) ≤ L)
    (hb : ∀ j : Fin (timePrecision L A (a+1)+2),
      let z := Retained.weight _ j * ((2^p*2^w:ℕ):ℝ)/D
      cleanBlock.{0} Z a₀ q K p w B dual z (Real.exp (-(A+1+1)*L))) :
    atTime.{ι} Z a₀ q K p w D L B dual A a := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Timed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single physical tensor circuit, the actual clock program and cleaned
masked blocks on each signed digit, with all call multiplicities retained. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open PulseSlot.Padded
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

open PulseSlot.Visit (copied solved choose_tensor)
theorem clean_digits {σ : ℝ} (hσ : Rank.omega < σ) (ha : (power countPower:ℝ) ≤ a)
    (hA : 0 < A) (dual : Bool) :
    let A₀ := Playback.level A a
    let R := OriginalAlphabet.PulseAddress.Digit.width (A+1+1+1) a
    ∃ Q : ∀ z, Circuit (R z),
    Generation.Uniform parameters R Q ∧
    Generation.Uniform parameters R (fun z => dagger (Q z)) ∧
    Playback.Bank A₀ (a+1) (A+1+1+1) a dual Q ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K p w D L : ℕ) (_hg : 2^p = Moments.groupCount K (bits L countPower D))
      (_hr : 2^w = Moments.groupSize K (bits L countPower D)),
      ready a A₀ L → 1 ≤ D → (D:ℝ) ≤ Real.exp (a*L) →
      let b := HaarTail.capacity (2^w) L countPower
      let P := fourierPrice b L B σ (directFourier b L a (A₀+1+1+1) F s) E
      let A₁ := A₀+1+1+1
      ∃ o, ∃ T : Circuit o, (T.length:ℝ) ≤ P ∧ solved T (2^w) L a A₁ ∧
      ∀ j : Fin (timePrecision L A₀ (a+1)+2),
        let y := Retained.weight _ j * (((2^p)*(2^w):ℕ):ℝ) / D
        (∃ sample, Playback.record 0 0 K D L A₀ (A+1+1+1) a dual Q j y sample) ∧
        cleanBlock.{ι} T 1 (copied L (2^p) a A₁) K p w
          (blockCost K (2^p) (2^w) L D (pulsePrice K p w L a A₁) a (A₀+1+1))
          dual y (Real.exp (-(A₀+1+1)*L)) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable At Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical time |y| ≤ s/D, with data and clocks entangled. Error on
uncomputing the full list is measured on precisely the same branches. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open NandCompiler PulseGrid

open Control (flat)
open GridFlagAux (turn)
open Visit (budget)

variable {q a₀ s B : ℕ} {Z : Circuit s} {ε : ℝ}
open PaddedPhysical (SetZero)
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open scoped Real

open Control
open Retained (value front coherent_reference input)
variable {D L d : ℕ} {A a : ℝ}

universe ι
def evolveAt (dual : Bool) (y : ℝ) (x : inputs p w K) : inputs p w K :=
  ⟨WithLp.toLp 2 (fun i => Padded.runAt _ _ (2^p*2^w) dual y (x.val i)),by
    intro i hi
    change Padded.runAt _ _ _ dual y (x.val i) = 0
    rw [x.property i hi]
    apply Subtype.ext
    simp [Padded.runAt]⟩

theorem normalize_time (hd : 1 ≤ D) (dual : Bool) (y : ℝ) (x : inputs p w K) :
    action D dual (y*D/((2^p*2^w:ℕ):ℝ)) x = evolveAt dual y x := by sorry

def calls (q L : ℕ) (A a : ℝ) := (timePrecision L A (a+1)+2)*q

def ordinaryGates (K p w L B : ℕ) (A a : ℝ) :=
  (timePrecision L A (a+1)+2)*(22*(2*saveCost p w K+B))

def atScale (Z : Circuit s) (a₀ q K p w D L B : ℕ) (dual : Bool) (A a : ℝ) : Prop :=
  let b := timePrecision L A (a+1)
  let q' := calls q L A a
  let cost := ordinaryGates K p w L B A a
  let S : ℝ := ((2^p*2^w:ℕ):ℝ)
  ∃ M, ∃ hw : width (Pair p w K) ≤ M, ∃ U : Circuit (b+2+M),
    budget Z (a₀+1) U q' cost ∧ budget (dagger Z) (a₀+1) (dagger U) q' cost ∧
    U.length ≤ cost + q'*(22^(a₀+1)*Z.length) ∧ (dagger U).length = U.length ∧
    ∀ {I : Type ι} (y : I → Bits (b+2) → ℝ) (v : I → Bits (b+2) → inputs p w K),
      (∀ i u, v i u ≠ 0 → |y i u| ≤ S/D ∧ Retained.bits b (y i u*D/S) = u) →
      HasSum (fun i => ∑ u, ‖v i u‖^2) 1 →
      let f := encodeWords (p:=p) (w:=w) (K:=K)
      let w' := fun i u => evolveAt dual (y i u) (v i u)
      let e := Nat.add_le_add_left hw (b+2)
      let ef := fun i => ‖defect U e (input f (v i)) (input f (w' i))‖^2
      let er := fun i => ‖defect (dagger U) e (input f (w' i)) (input f (v i))‖^2
      (Summable ef ∧ √(∑' i,ef i) ≤ Real.exp (-A*L)) ∧
      (Summable er ∧ √(∑' i,er i) ≤ Real.exp (-A*L))

theorem physical_time {dual : Bool} (hd : 1 ≤ D) (h : atTime.{ι} Z a₀ q K p w D L B dual A a) :
    atScale.{ι} Z a₀ q K p w D L B dual A a := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Physical Time
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Dense allocation of Algorithm 7.1. The time is retained and controlled
coherently with the two active masks, spare data and external references. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open PulseSlot.Padded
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

open PulseSlot.Visit (copied solved choose_tensor)
theorem dense_time {σ : ℝ} (hσ : Rank.omega < σ) (ha : (power countPower:ℝ) ≤ a)
    (hA : 0 < A) (dual : Bool) :
    let A₀ := Playback.level A a
    let R := OriginalAlphabet.PulseAddress.Digit.width (A+1+1+1) a
    ∃ Q : ∀ z, Circuit (R z),
    Generation.Uniform parameters R Q ∧
    Generation.Uniform parameters R (fun z => dagger (Q z)) ∧
    Playback.Bank A₀ (a+1) (A+1+1+1) a dual Q ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K p w D L : ℕ) (_hg : 2^p = Moments.groupCount K (bits L countPower D))
      (_hr : 2^w = Moments.groupSize K (bits L countPower D)),
      ready a A₀ L → 1 ≤ D → (D:ℝ) ≤ Real.exp (a*L) →
      let b := HaarTail.capacity (2^w) L countPower
      let P := fourierPrice b L B σ (directFourier b L a (A₀+1+1+1) F s) E
      let A₁ := A₀+1+1+1
      ∃ o, ∃ T : Circuit o, (T.length:ℝ) ≤ P ∧ solved T (2^w) L a A₁ ∧
      (∀ j : Fin (timePrecision L A₀ (a+1)+2),
        let y := Retained.weight _ j * (((2^p)*(2^w):ℕ):ℝ) / D
        ∃ sample, Playback.record 0 0 K D L A₀ (A+1+1+1) a dual Q j y sample) ∧
      atTime.{ι} T 1 (copied L (2^p) a A₁) K p w D L
        (blockCost K (2^p) (2^w) L D (pulsePrice K p w L a A₁) a (A₀+1+1))
        dual A₀ a := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Measured
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both signs of the padded block generator at the algorithm's physical
time scale, including the two levels of controls on the same tensor device. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open PulseSlot.Padded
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

open PulseSlot.Visit (copied solved choose_tensor)
theorem measured_blocks {σ : ℝ} (hσ : Rank.omega < σ) (ha : (power countPower:ℝ) ≤ a)
    (hA : 0 < A) (dual : Bool) :
    let A₀ := Playback.level A a
    let R := OriginalAlphabet.PulseAddress.Digit.width (A+1+1+1) a
    ∃ Q : ∀ z, Circuit (R z),
    Generation.Uniform parameters R Q ∧
    Generation.Uniform parameters R (fun z => dagger (Q z)) ∧
    Playback.Bank A₀ (a+1) (A+1+1+1) a dual Q ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K p w D L : ℕ) (_hg : 2^p = Moments.groupCount K (bits L countPower D))
      (_hr : 2^w = Moments.groupSize K (bits L countPower D)),
      ready a A₀ L → 1 ≤ D → (D:ℝ) ≤ Real.exp (a*L) →
      let b := HaarTail.capacity (2^w) L countPower
      let P := fourierPrice b L B σ (directFourier b L a (A₀+1+1+1) F s) E
      let A₁ := A₀+1+1+1
      ∃ o, ∃ T : Circuit o, (T.length:ℝ) ≤ P ∧ solved T (2^w) L a A₁ ∧
      (∀ j : Fin (timePrecision L A₀ (a+1)+2),
        let y := Retained.weight _ j * (((2^p)*(2^w):ℕ):ℝ) / D
        ∃ sample, Playback.record 0 0 K D L A₀ (A+1+1+1) a dual Q j y sample) ∧
      atScale.{ι} T 1 (copied L (2^p) a A₁) K p w D L
        (blockCost K (2^p) (2^w) L D (pulsePrice K p w L a A₁) a (A₀+1+1))
        dual A₀ a := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Weights
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A uniform polynomial and one fixed precision exponent for the sum
of squared tensor dimensions on the masked dense allocation. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open NandCompiler PulseGrid

open Control (flat)
open GridFlagAux (turn)
open Visit (budget)

variable {q a₀ s B : ℕ} {Z : Circuit s} {ε : ℝ}
open PaddedPhysical (SetZero)
open OriginalAlphabet OriginalAlphabet.VacuumGrid HaarFinalParam DigitalPulse
open scoped Real

open Control
open Retained (value front coherent_reference input)
variable {D L d : ℕ} {A a : ℝ}

open PaddedPhysical (countPower)
open Visit (copied)
variable {g r : ℕ}
def sizePoly (n d : ℕ) : Polynomial ℕ :=
  let X := (Polynomial.X : Polynomial ℕ)
  X^2*(176*X^n*(2*X^d)*(X^d)^2)

def weightsPoly (a A : ℝ) := sizePoly (blockDegree a (A+1+1)) (degree countPower)

theorem size_eval (n d L : ℕ) :
    (sizePoly n d).eval L = L^2*(176*L^n*repeats L d*(L^d)^2) := by sorry

theorem copied_le (hL : 240 ≤ L) (g : ℕ) (a A : ℝ) :
    copied L g a (A+1+1+1) ≤
      L^blockDegree a (A+1+1) * controlled g (repeats L (degree countPower)) := by sorry

theorem count_aux {u f b n z : ℕ} (hx : u ≤ L*L)
    (ha : f ≤ n) (ht : n*b^2 ≤ K*z) :
    u*f*b^2 ≤ K*(L^2*z) := by sorry

theorem count_price (a A : ℝ) (L : ℕ) :
    (weightsPoly a A).eval L =
      L^2*(176*L^blockDegree a (A+1+1)*repeats L (degree countPower)*(L^degree countPower)^2) := by sorry

theorem digit_weight (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D)) (hd : 2^bits L countPower D ≤ K)
    (hL : 240 ≤ L) (hc : Retained.coefficient A (a+1) ≤ L) :
    calls (copied L g a (A+1+1+1)) L A a * (HaarTail.capacity r L countPower)^2 ≤
      K*(weightsPoly a A).eval L := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Invoice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Equation (7.1) for the retained-time dense block. In particular the
same list of dimensions bills the executed circuit and its adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open NandCompiler PulseGrid

open Control (flat)
open GridFlagAux (turn)
open Visit (budget)

variable {q a₀ s B : ℕ} {Z : Circuit s} {ε : ℝ}
open PaddedPhysical (SetZero)
open OriginalAlphabet OriginalAlphabet.VacuumGrid HaarFinalParam DigitalPulse
open scoped Real

open Control
open Retained (value front coherent_reference input)
variable {D L d : ℕ} {A a : ℝ}

open PaddedPhysical (countPower)
open Visit (copied)
variable {g r : ℕ}

open QueryPhysical (squares Billed)
def dimensions (L g r : ℕ) (a A : ℝ) :=
  List.replicate (calls (copied L g a (A+1+1+1)) L A a) (HaarTail.capacity r L countPower)

def prices (K L D g r : ℕ) (a A : ℝ) :=
  let v := dimensions L g r a A
  squares v ≤ K*(weightsPoly a A).eval L ∧
  (∀ b ∈ v, (b:ℝ) ≤ max 1 ((K:ℝ)/D)*alphabetPolynomial.eval L) ∧
  v.length * Real.exp (-callExponent A a (weightsPoly a A)*L) ≤ Real.exp (-A*L)

theorem invoice (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D)) (hd : 2^bits L countPower D ≤ K)
    (hL : 240 ≤ L) (hc : Retained.coefficient A (a+1) ≤ L)
    (ha : (power countPower:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hK : (K:ℝ) ≤ Real.exp (a*L)) (hd₁ : 1 ≤ D) :
    prices K L D g r a A := by sorry

theorem charged (r : ℕ) {V : Circuit N}
    (hV : Visit.budget Z 2 V (calls (copied L g a (A+1+1+1)) L A a) B) :
    let lib := Visit.parts Z (HaarTail.capacity r L countPower) 2
    let v := dimensions L g r a A
    ∃ u ≤ B, Billed lib V u v ∧ Billed lib (dagger V) u v := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Dense Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Dense, fully coherent, retained signed-time evolution on the extended
alphabet. The forward and inverse gates carry the same (7.1) list. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open PulseSlot.Padded
open Model BitCircuit Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open QueryPhysical (Billed)
open Retained (front fixed_digits value coherent_reference input)

open OriginalAlphabet.PulseAddress (accuracy)
open SmallEraseTM (parameters)
variable {B₀ : ℝ} {dual : Bool} {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Digit.width B₀ a z)}

open PulseSlot.Visit (copied solved choose_tensor)

variable {w : ℕ}
def executed {o : ℕ} (Z : Circuit o) (K p w D L B : ℕ) (dual : Bool) (A a : ℝ) : Prop :=
  let b := timePrecision L A (a+1)
  let v := dimensions L (2^p) (2^w) a A
  let lib := Visit.parts Z (HaarTail.capacity (2^w) L countPower) 2
  let cost := ordinaryGates K p w L B A a
  let S : ℝ := ((2^p*2^w:ℕ):ℝ)
  ∃ M, ∃ hw : width (Pair p w K) ≤ M, ∃ U : Circuit (b+2+M),
    (∃ u ≤ cost, Billed lib U u v ∧ Billed lib (dagger U) u v) ∧
    U.length ≤ cost + v.length*(22^2*Z.length) ∧ (dagger U).length = U.length ∧
    ∀ {I : Type ι} (y : I → Bits (b+2) → ℝ) (v : I → Bits (b+2) → inputs p w K),
      (∀ i u, v i u ≠ 0 → |y i u| ≤ S/D ∧ Retained.bits b (y i u*D/S) = u) →
      HasSum (fun i => ∑ u, ‖v i u‖^2) 1 →
      let f := encodeWords (p:=p) (w:=w) (K:=K)
      let w' := fun i u => evolveAt dual (y i u) (v i u)
      let e := Nat.add_le_add_left hw (b+2)
      let ef := fun i => ‖defect U e (input f (v i)) (input f (w' i))‖^2
      let er := fun i => ‖defect (dagger U) e (input f (w' i)) (input f (v i))‖^2
      (Summable ef ∧ √(∑' i,ef i) ≤ Real.exp (-A*L)) ∧
      (Summable er ∧ √(∑' i,er i) ≤ Real.exp (-A*L))

theorem dense_bound {σ : ℝ} (hσ : Rank.omega < σ) (ha : (power countPower:ℝ) ≤ a)
    (hA : 0 < A) (dual : Bool) :
    let A₀ := Playback.level A a
    let R := OriginalAlphabet.PulseAddress.Digit.width (A+1+1+1) a
    ∃ Q : ∀ z, Circuit (R z),
    Generation.Uniform parameters R Q ∧
    Generation.Uniform parameters R (fun z => dagger (Q z)) ∧
    Playback.Bank A₀ (a+1) (A+1+1+1) a dual Q ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K p w D L : ℕ) (_hg : 2^p = Moments.groupCount K (bits L countPower D))
      (_hr : 2^w = Moments.groupSize K (bits L countPower D)),
      ready a A₀ L → 1 ≤ D → (D:ℝ) ≤ Real.exp (a*L) →
      2^bits L countPower D ≤ K → (K:ℝ) ≤ Real.exp (a*L) →
      let b := HaarTail.capacity (2^w) L countPower
      let P := fourierPrice b L B σ (directFourier b L a (A₀+1+1+1) F s) E
      let A₁ := A₀+1+1+1
      ∃ o, ∃ T : Circuit o, (T.length:ℝ) ≤ P ∧ solved T (2^w) L a A₁ ∧
      (∀ j : Fin (timePrecision L A₀ (a+1)+2),
        let y := Retained.weight _ j * (((2^p)*(2^w):ℕ):ℝ) / D
        ∃ sample, Playback.record 0 0 K D L A₀ (A+1+1+1) a dual Q j y sample) ∧
      prices K L D (2^p) (2^w) a A₀ ∧
      executed.{ι} T K p w D L
        (blockCost K (2^p) (2^w) L D (pulsePrice K p w L a A₁) a (A₀+1+1))
        dual A₀ a := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Polynomial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Gate polynomial of the entire repeated word, with the tensor sublists
removed from the ordinary gate count. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseGrid HaarFinalParam HaarDynamics
open scoped Classical
variable {K k l p w g r b d m κ τ R N L D c : ℕ} {a A : ℝ}

open PaddedPhysical (countPower)
open OriginalAlphabet OriginalAlphabet.VacuumGrid

theorem exponents (hg : 2^p = Moments.groupCount K (bits L c D))
    (hr : 2^w = Moments.groupSize K (bits L c D)) :
    p = bits L c D - Moments.groupBits K (bits L c D) ∧
    w = Moments.groupBits K (bits L c D) ∧ p+w = bits L c D := by sorry

theorem whole_free (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (ht : blockThreshold a A ≤ L)
    (hd : 2^bits L countPower D ≤ K) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hK : (K:ℝ) ≤ Real.exp (a*L)) :
    blockCost K (2^p) (2^w) L D (pulsePrice K p w L a (A+1)) a A ≤
      22*(K*(chargePolynomial a A).eval L) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Ordinary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A K-linear ordinary gate estimate on the same signed clock, with
copies of both sector labels, and an extra control charged on every gate. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseGrid HaarFinalParam HaarDynamics
open scoped Classical
variable {K k l p w g r b d m κ τ R N L D c : ℕ} {a A : ℝ}

open PaddedPhysical (countPower)
open OriginalAlphabet OriginalAlphabet.VacuumGrid
def multiplier (P : Polynomial ℕ) : Polynomial ℕ :=
  let X := (Polynomial.X : Polynomial ℕ)
  X^2*(22*(2*(5000*(X^2+2))+22*P))

def gatePolyMasked (a A : ℝ) := multiplier (chargePolynomial a (A+1+1))

theorem clock_aggregate {v j t : ℕ} {P : Polynomial ℕ}
    (hv : v ≤ L^2) (hj : j ≤ K*(5000*(L^2+2))) (ht : t ≤ 22*(K*P.eval L)) :
    v*(22*(2*j+t)) ≤ K*(multiplier P).eval L := by sorry

def blockOrdinary (K p w L D : ℕ) (a A : ℝ) :=
  blockCost K (2^p) (2^w) L D (pulsePrice K p w L a (A+1+1+1)) a (A+1+1)

theorem clock_ordinary (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (ht : Padded.ready a A L)
    (hc : RationalPair.library.constant ≤ L)
    (hd : 2^bits L countPower D ≤ K) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hK : (K:ℝ) ≤ Real.exp (a*L)) :
    ordinaryGates K p w L (blockOrdinary K p w L D a A) A a ≤ K*(gatePolyMasked a A).eval L := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Algorithm Dense
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 7.1 on the extended alphabet, dense case. Both (7.1) bounds,
the fixed precision exponent and the K-linear ordinary gate estimate are
for the retained-time list itself, for both signs and the full direct sum. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open PulseSlot.Padded
open Model BitCircuit Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open QueryPhysical (Billed)
open Retained (front fixed_digits value coherent_reference input)

open OriginalAlphabet.PulseAddress (accuracy)
open SmallEraseTM (parameters)
variable {B₀ : ℝ} {dual : Bool} {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Digit.width B₀ a z)}

open PulseSlot.Visit (copied solved choose_tensor)

variable {w : ℕ}

def denseThreshold (a A : ℝ) :=
  max (max (evolutionThreshold a (A+1+1+1)) (Retained.coefficient A (a+1))) RationalPair.library.constant

theorem dense_algorithm_7_1 {σ : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) (dual : Bool) :
    let a := max C (power countPower:ℝ)
    let A₀ := Playback.level A a
    let R := OriginalAlphabet.PulseAddress.Digit.width (A+1+1+1) a
    ∃ Q : ∀ z, Circuit (R z),
    Generation.Uniform parameters R Q ∧
    Generation.Uniform parameters R (fun z => dagger (Q z)) ∧
    Playback.Bank A₀ (a+1) (A+1+1+1) a dual Q ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K p w D L : ℕ) (_hg : 2^p = Moments.groupCount K (bits L countPower D))
      (_hr : 2^w = Moments.groupSize K (bits L countPower D)),
      denseThreshold a A₀ ≤ L → 1 ≤ D → (D:ℝ) ≤ Real.exp (C*L) →
      2^bits L countPower D ≤ K → (K:ℝ) ≤ Real.exp (C*L) →
      let b := HaarTail.capacity (2^w) L countPower
      let P := fourierPrice b L B σ (directFourier b L a (A₀+1+1+1) F s) E
      let A₁ := A₀+1+1+1
      ∃ o, ∃ T : Circuit o, (T.length:ℝ) ≤ P ∧ solved T (2^w) L a A₁ ∧
      (∀ j : Fin (timePrecision L A₀ (a+1)+2),
        let y := Retained.weight _ j * (((2^p)*(2^w):ℕ):ℝ) / D
        ∃ sample, Playback.record 0 0 K D L A₀ (A+1+1+1) a dual Q j y sample) ∧
      prices K L D (2^p) (2^w) a A₀ ∧
      ordinaryGates K p w L (blockOrdinary K p w L D a A₀) A₀ a ≤ K*(gatePolyMasked a A₀).eval L ∧
      executed.{ι} T K p w D L (blockOrdinary K p w L D a A₀) dual A₀ a := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Restrict Parity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The phase test for contraction is controlled by the occupied-site
mask, including when unused letters have arbitrary nonzero values. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open NandCompiler

theorem letter_phase (h : j ≤ 2^p*2^w) (hj : 1 ≤ j) :
    ∃ C : Circuit (width (CharAt p w)), C.length ≤ (p+w+1)*(4*(p+w+1)^4) ∧
      Letter (p:=p) (w:=w) C (Matrix.diagonal (sign (inside h))) := by sorry

def fee (K p w : ℕ) := 22*K*((p+w+1)*(4*(p+w+1)^4))

theorem masked_phase (K : ℕ) (h : j ≤ 2^p*2^w) (hj : 1 ≤ j) :
    ∃ G : Circuit (width (Pair p w K)), G.length ≤ fee K p w ∧
      ∀ {k l : ℕ} (c : Frame p w K k) (f : Frame p w K l) (v : States k l (2^p) (2^w)),
        run G (registerPair c f v) =
          registerPair c f (parity k l (2^p*2^w) (inside h) v) := by sorry

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Physical Ordered
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Each letter carries its occupied bit as the most significant wire.
A single larger threshold tests both occupancy and the alphabet cut. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

def high (v : Bool) : Fin 2 := ⟨v.toNat,by cases v <;> decide⟩

def merge (x : Initial p w K) (i : Fin K) : Fin (2*(2*(2^p*2^w))) :=
  finProdFinEquiv (high (x.1 i),x.2 i)

def digits (p w : ℕ) := p+w+1
theorem digits_eq (p w : ℕ) : 2*(2^p*2^w) = 2^(digits p w) := by sorry

def limit (p w j : ℕ) := 2*(2^p*2^w)+j

def words (x : Pair p w K) : Bits (dataSize K K (digits p w)) :=
  (pairIndex K K (digits_eq p w)).symm (merge x.1,merge x.2)

theorem merged (x : Initial p w K) (i : Fin K) :
    (merge x i).val = (x.2 i).val + (2*(2^p*2^w))*(x.1 i).toNat := by sorry

theorem limit_lt (h : j ≤ 2^p*2^w) : limit p w j < 2^(digits p w+1) := by sorry

def scalar (j a : ℕ) : ℂ := if j ≤ a then -1 else 1

theorem threshold (h : j ≤ 2^p*2^w) (x : Initial p w K) (i : Fin K) :
    scalar (limit p w j) (merge x i).val =
      if x.1 i then OriginalAlphabet.sign (inside h) (x.2 i) else 1 := by sorry

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Slot
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Wire equivalence for a contiguous letter with a high mask bit. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open Control (pack flat)
open BinaryQFT (number number_injective)

def low (p w : ℕ) : Fin (digits p w) ≃ Fin (width (CharAt p w)) :=
  finCongr (Variable.letter_width p w).symm

def lane (x : Initial p w K) (i : Fin K) : Bits (digits p w+1) :=
  pack (flat (digits p w) 1) (code (x.1 i)) (code (x.2 i) ∘ low p w)

theorem lane_number (x : Initial p w K) (i : Fin K) :
    number (lane x i) = (merge x i).val := by sorry

def side (K p w : ℕ) :
    Fin K × Fin (digits p w+1) ≃ Fin (width (Initial p w K)) :=
  let f := (flat (digits p w) 1).symm.trans ((Equiv.sumComm _ _).trans
    (Equiv.sumCongr (Equiv.refl _) (low p w)))
  (Equiv.prodCongr (Equiv.refl _) f).trans ((Equiv.prodSumDistrib _ _ _).trans
    ((Equiv.sumCongr (loc (Fin K) 1) (loc (Fin K) _)).trans finSumFinEquiv))

theorem side_read (x : Initial p w K) (i : Fin K) (z : Fin (digits p w+1)) :
    code x (side K p w (i,z)) = lane x i z := by sorry

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Wires
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit exchange between the abstract BitCircuit ordering and
the contiguous binary registers consumed by the threshold printer. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

def wires (K p w : ℕ) :
    Fin (dataSize K K (digits p w)) ≃ Fin (width (Pair p w K)) :=
  (dataWires K K (digits p w)).symm.trans ((Equiv.sigmaEquivProd _ _).trans
    ((Equiv.sumProdDistrib _ _ _).trans
      ((Equiv.sumCongr (side K p w) (side K p w)).trans finSumFinEquiv)))

theorem order (x : Pair p w K) : code x ∘ wires K p w = words x := by sorry

theorem words_full (p w K : ℕ) : Function.Surjective (words (p:=p) (w:=w) (K:=K)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical

end
end
