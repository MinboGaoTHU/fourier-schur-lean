import Reference.PulseCircuits.PaddedClock
import Reference.PulseCircuits.Run
import Reference.AlphabetCircuits.GridSurround
import Reference.SparsePulses.SampleFull
import Reference.AlphabetCircuits.BankOuter

-- Pulse Slot Use Digits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A retained query assembled exclusively from the addressed digit calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.OnTape
open Model PulseGrid PulseCompact PulseSlot VacuumGrid
open scoped Classical Real
universe u
variable {k l j d p M L B : ℕ} {A C δ : ℝ}

theorem simultaneous (p : ℕ) (dual : Bool) (hδ : 0 ≤ δ)
    (h : ∀ j₀ : Fin (p+2), specific k l j d dual (weight p j₀) B δ) :
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M), V.length ≤ (p+2)*(22*B) ∧
      ∀ (u : Bits (p+2)) (v : State k l j d) (ψ : Space (p+2+M)),
      split (front (p+2) M) ψ u = ReachPad hw (data v) →
      ‖split (front (p+2) M) (run V ψ) u -
        ReachPad hw (data (evolution k l j d dual (value p u) v))‖ ≤
        ‖v‖ * (((p+2:ℕ):ℝ)*δ) := by sorry

theorem physical (hj : j ≤ d) (hd : 1 ≤ d) (hL : 240 ≤ L) (dual : Bool)
    (hD : (d:ℝ) ≤ Real.exp (C*L)) (hp : coefficient A C ≤ L)
    (h : ∀ j₀ : Fin (timePrecision L A C+2),
      specific k l j d dual (weight _ j₀) B (Real.exp (-(A+1+1)*L))) :
    let p := timePrecision L A C
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M),
      V.length ≤ (p+2)*(22*B) ∧ correct.{u} k l j d L A C dual hw V ∧
      ∀ (b : Bits (p+2)) (v : State k l j d) (ψ : Space (p+2+M)),
        split (front (p+2) M) ψ b = ReachPad hw (data v) →
        ‖split (front (p+2) M) (run V ψ) b -
          ReachPad hw (data (evolution k l j d dual (value p b) v))‖ ≤
          ‖v‖ * Real.exp (-(A+1)*L) := by sorry

end FourierSchur.OriginalAlphabet.Retained.OnTape

end
end

-- Pulse Slot Active Time
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Characterise precisely the calls made by the original-alphabet restriction.
The outer parity word of a contraction is accessed in chronological order. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress
open PaddedPhysical (countPower)
open HaarFinalParam (bits)
variable {A C R B a y t : ℝ} {dual : Bool} {x : ℕ}

def Used (L : ℕ) (R a : ℝ) (dual : Bool) (y t : ℝ) : Prop :=
  if dual then ∃ i < Outer.length L (R+1) (a+1), Outer.time L (R+1) (a+1) y i = t
  else y = t

theorem direct (L : ℕ) (R a y : ℝ) : Used L R a false y y := by sorry

theorem of_member {L : ℕ} {z} (hz : z ∈ sequence L (R+1) (a+1) y) :
    Used L R a true y z.2 := by sorry

namespace Bank.All

theorem located (h : Fin (digits A C x)) (ht : Used (L x) R a dual (inputTime h) t) :
    ∃ u : Fin (outer R a dual x), angle h u = t := by sorry

theorem locate_digit {s : ℕ} (e : s = 2^bits (L x) countPower (d x))
    (j : Fin (p A C x+2))
    (ht : Used (L x) R a dual (Retained.weight (p A C x) j * s / d x) t) :
    ∃ u : Fin (outer R a dual x), angle (A:=A) (C:=C) (Retained.printedIndex j) u = t := by sorry

end Bank.All
end FourierSchur.OriginalAlphabet.PulseAddress

end
end

-- Pulse Slot Tape Blocks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Link each used real time to a physical bank row. Row indices are
the outer product counters and the columns are the inner pulse counters. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress
open PaddedPhysical (countPower repetitions)
open HaarFinalParam (bits)
open PulseGrid (traceTimes quality clockDepth)
open PulseCompact.Program (Resolution)
variable {A C R B a t : ℝ} {dual : Bool} {x L D s : ℕ}

abbrev TapeData := ℕ → ℕ → ℕ → ℝ

def ReadsAt (L D : ℕ) (a R : ℝ) (dual : Bool) (y : ℝ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ t : ℝ, Used L R a dual y t →
    |t| ≤ ((2^bits L countPower D:ℕ):ℝ)/D ∧
    ∃ u : ℕ, u < (if dual then Outer.length L (R+1) (a+1) else 1) ∧
      (if dual then Outer.time L (R+1) (a+1) y u else y) = t ∧
      ∀ i < (PaddedPhysical.schedule L dual t).length,
        Resolution (clockDepth a (quality ((R+1+1+1+1)+1) a countPower) L countPower)
          (f u i) (traceTimes L dual t (PaddedTime.scale t (repetitions L (R+1+1+1+1) a)) i)

def Supplies (L D : ℕ) (A C a : ℝ) (dual : Bool) (f : TapeData) : Prop :=
  ∀ j : Fin (timePrecision L A C+2),
    ReadsAt L D a (A+1+1) dual
      (Retained.weight _ j * ((2^bits L countPower D:ℕ):ℝ) / D) (f j.val)

theorem Supplies.row {f : TapeData} (h : Supplies L D A C a dual f)
    (hs : s = 2^bits L countPower D) (j : Fin (timePrecision L A C+2)) :
    ReadsAt L D a (A+1+1) dual (Retained.weight _ j * s / D) (f j.val) := by sorry

namespace Bank.All

def readTape {x : ℕ} (s : Fin (cells A C R a dual x) → ℝ) : TapeData :=
  fun j u => if hj : j < digits A C x then if hu : u < outer R a dual x then
    lookup s ⟨j,hj⟩ ⟨u,hu⟩ else fun _ => 0 else fun _ => 0

theorem supplies {x : ℕ} {s : Fin (cells A C (A+1+1) a dual x) → ℝ}
    (he : accuracy B a = A+1+1+1+1+1) (hl : 240 ≤ All.L x) (hd : 1 ≤ d x)
    (h : Reads A C (A+1+1) B a dual x s) :
    Supplies (All.L x) (d x) A C a dual (readTape s) := by sorry

end Bank.All
end FourierSchur.OriginalAlphabet.PulseAddress

end
end

-- Pulse Slot Use Dense
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Require only those padded calls that occur in the printed outer product. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.VacuumGrid.OnTape
open OriginalAlphabet.PulseAddress (Used direct of_member)
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open HaarFinalParam
open PaddedPhysical (countPower SetZero)
variable {j K L d price : ℕ} {A a y : ℝ}

theorem finite_restricted
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (hd : 1 ≤ d) (hD : (d:ℝ) ≤ Real.exp (a*L)) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (he : (2*bill A a)^2 ≤ L) (hj : 1 ≤ j) (h : j ≤ g*r) (dual : Bool)
    (hy : |y| ≤ ((g*r:ℕ):ℝ)/d)
    (hf : ∀ t : ℝ, Used L A a dual y t →
      finiteTrajectory.{0} hg hr k l a (A+1+1+1) (designCoefficient a) price dual false t) :
    let e := size_eq hg hr
    ∃ M, ∃ hw : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      V.length ≤ restrictedPrice k l g r L d price a A ∧
      ∀ x : States k l g r, SetZero x → ‖x‖ = 1 →
        ‖defect V hw (data k l e x)
          (data k l e (QueryPrecision.evolution (restricted k l h dual) (g*r:ℕ) y x))‖ ≤
          Real.exp (-A*L) := by sorry

theorem finite_original
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (hd : 1 ≤ d) (hD : (d:ℝ) ≤ Real.exp (a*L)) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (he : (2*bill A a)^2 ≤ L) (hj : 1 ≤ j) (h : j ≤ d) (dual : Bool)
    {x : ℝ} (hx : |x| ≤ 1)
    (hf : ∀ t : ℝ, Used L A a dual (x*(g*r:ℕ)/d) t →
      finiteTrajectory.{0} hg hr k l a (A+1+1+1) (designCoefficient a) price dual false t) :
    let e := size_eq hg hr
    let hw := width_le hg hr
    let f := fun v => data k l e (pad k l (inside (h.trans hw)) hw v)
    ∃ M, ∃ hp : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      V.length ≤ restrictedPrice k l g r L d price a A ∧
      ∀ v : HaarPair.Space k l j d, ‖v‖ = 1 →
        ‖defect V hp (f v) (f (QueryPrecision.evolution (interaction k l j d dual) d x v))‖ ≤
          Real.exp (-A*L) := by sorry

end FourierSchur.OriginalAlphabet.VacuumGrid.OnTape

end
end

-- Pulse Slot Use Sparse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Require only those padded calls that occur in the printed outer product. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample.OnTape
open OriginalAlphabet.PulseAddress (Used direct of_member)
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

theorem restricted_circuit (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (he : (2*bill A a)^2 ≤ L)
    (hd : 1 ≤ D) (hj : 1 ≤ j) (h : j ≤ 2^p*1) (dual : Bool)
    (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D)
    (hf : ∀ t : ℝ, Used L A a dual y t →
      finiteTrajectory.{0} hg hr k l (A+1+1+1) (designCoefficient a) price dual t) :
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
    (hf : ∀ t : ℝ, Used L A a dual (x*(2^p*1:ℕ)/D) t →
      finiteTrajectory.{0} hg hr k l (A+1+1+1) (designCoefficient a) price dual t) :
    PulseSlot.specific k l j D dual x (specificPrice k l L D price a A) (Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSparseSample.OnTape

end
end

-- Pulse Slot Tape Literal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single binary two-index machine prints the literal list inserted at
the front of either physical sort. The elapsed level and address, including
both occurrences of the sign place, are input fields. -/
set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank.All
open Model EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open Clock (Aux feed)
open PulseCompact (clock clockWord)
open SmallUniform (indexed)

def clocks (B a : ℝ) := ∀ x : ℕ, ℕ → Circuit (ticks B a x+2)

def exactRow {n : ℕ} (Q : Circuit (n+2)) (t : ℝ) (s : ℝ) : Prop :=
  |s| ≤ 1 ∧ clock n s = s ∧ |s-t| ≤ ((2:ℝ)^n)⁻¹ ∧
    Q = Clock.circuit (BitCircuit.code (clockWord n s))

theorem literal (A C R B a : ℝ) (dual : Bool) :
    ∃ D : clocks B a,
      Generation.Uniform parameters (fun z => ticks B a z.unpair.1+2) (indexed D) ∧
      Generation.Uniform parameters (fun z => ticks B a z.unpair.1+2) (fun z => dagger (indexed D z)) ∧
      (∀ x i, 1 ≤ (D x i).length) ∧
      ∀ x, 240 ≤ L x → 1 ≤ d x → ∀ i, ∃ s,
        exactRow (D x i) (value A C R B a dual x i) s := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Bank.All

end
end

-- Pulse Slot Tape Dense
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The original-alphabet interaction uses only the rows addressed
by the retained digit and the chronological parity index. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.WithBank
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

open OriginalAlphabet.PulseAddress (Supplies ReadsAt TapeData)
variable {bank : TapeData}

theorem original_from_tensor (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (ht : originalThreshold A C ≤ L) (hd : (D:ℝ) ≤ Real.exp (C*L))
    (hs : rowTensor r L (growth C) (A+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D)
    (dual : Bool) (hx : |x| ≤ 1)
    {f : ℕ → ℕ → ℝ} (hf : ReadsAt L D (growth C) A dual (x * ((g*r:ℕ):ℝ) / D) f) :
    specific k l j D dual x (originalPrice K k l g r L D A C 0 0 P 0 0) (Real.exp (-A*L)) := by sorry

theorem retained_from_tensor (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (ht : finalThreshold A C ≤ L)
    (hd : 2^bits L countPower D ≤ K) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (hK : (K:ℝ) ≤ Real.exp (C*L))
    (hs : rowTensor r L (growth C) (A+1+1+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool)
    (hbank : Supplies L D A C (growth C) dual bank) :
    let p := timePrecision L A C
    let b := capacity r L countPower
    let m := count A C g L
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M),
      Retained.correct.{ι} k l j D L A C dual hw V ∧
      V.length ≤ K*(gatePoly A C).eval L + m*⌈P⌉₊ ∧
      (∑ _ : Fin m, b^2) ≤ K*(weightPoly A C).eval L ∧
      (b:ℝ) ≤ max 1 ((K:ℝ)/D)*alphabetPolynomial.eval L ∧
      m*Real.exp (-callExponent A C (weightPoly A C)*L) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.PulseSlot.WithBank

end
end

-- Pulse Slot Tape Sparse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The original-alphabet interaction uses only the rows addressed
by the retained digit and the chronological parity index. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.WithBank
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

open OriginalAlphabet.PulseAddress (Supplies ReadsAt TapeData)
variable {bank : TapeData}

theorem retained_small (hA : 0 < A) (ht : sparseStart A C ≤ L)
    (hs : K < 2^bits L countPower D) (hK : 0 < K)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK' : (K:ℝ) ≤ Real.exp (C*L))
    (hu : rowTensor 1 L (growth C) (A+1+1+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool)
    (hbank : Supplies L D A C (growth C) dual bank) :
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

end FourierSchur.PulseSlot.WithBank

end
end
