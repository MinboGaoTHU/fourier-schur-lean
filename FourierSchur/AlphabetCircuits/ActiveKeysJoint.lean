import FourierSchur.AlphabetCircuits.ActiveKeysAmplitude
import FourierSchur.PulseCircuits.WireRows
import FourierSchur.PulseCircuits.VisitPayment
import FourierSchur.PulseGeneration.BookPulseStep
import FourierSchur.PulseCircuits.VariableScan
import FourierSchur.PulseGeneration.PathLabel
import FourierSchur.PulseCircuits.VacuumCapacity
import FourierSchur.PulseCircuits.VacuaPrintDesignPrice
import FourierSchur.PulseGeneration.RouteInsertRateDense
import FourierSchur.PulseCircuits.WireSparseAddress
import FourierSchur.PulseCircuits.WireSparseHeader
import FourierSchur.PulseCircuits.VacuaSparseWrap

-- Original Alphabet Active Keys Joint
section

/-! Simultaneous implementation on all clock branches, both occupancies and all inactive letters, with original-alphabet interactions as target. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

open PulseSlot.Variable (Sectors occupied)
variable {ι : Type*}

open PulseSlot.Variable.Restrict (Raw act)
open PulseSlot.Signed (duration)
open Retained (State evolution)

theorem evolveAll_at (A C : ℝ) (dual : Bool) (z : ℕ) (x : Family A C z j)
    (t : Clocks A C z) (i : Branches z) :
    evolveAll A C dual z x t i = evolution _ _ j (Fan.Request.dim z) dual
      (PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t) (x t i) := rfl

theorem guarded_bound (hQ : Supplied Q z θ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (he : slots z = 2^groupBits z)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hD₁ : 1 ≤ Fan.Request.dim z) (hC : 128*(a+1) ≤ C)
    (dist : Haar.Design (dimension z)) (x : Family A C z j)
    (hd : dist.Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-(C*cut (Fan.Request.level z) countPower*Fan.Request.level z))))
    (u : Fin dist.n → Bits (M z)) (hu : Function.Injective u)
    (V : Circuit (widthPlus A C a dual M z w))
    (hv : ∀ t (i : Branches z), Cap A C a dual M z w V t he (Stamp.entry i) (Stamp.exitWord i) dist u)
    (hj : j ≤ Fan.Request.dim z) (hw : Fan.Request.dim z ≤ dimension z) (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z)
    (hp : coefficient A C+1 ≤ Fan.Request.level z)
    (ht : ∀ t, x t ≠ 0 → |PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t| ≤ 1) :
    let B := bundle A C a dual M z w (hj.trans hw) hw
    let y := evolveAll A C dual z x
    let G := guarded A C a dual M Q z w j V
    let ε := Real.sqrt (∑ t, ‖x t‖^2) * Real.exp (-A*Fan.Request.level z)
    ‖run G (B x) - B y‖ ≤ ε ∧ ‖run (dagger G) (B y) - B x‖ ≤ ε := by
  intro B y G ε
  unfold B G guarded ε
  with_reducible refine (branch_join A C a dual M z w (hj.trans hw) hw x y
    (digital A C a dual M Q z w j V) _ (Real.exp_pos _).le ?_)
  rintro ⟨t,i⟩
  have ht' : x t i ≠ 0 →
      |PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t| ≤ 1 := by
    intro hh
    apply ht t
    intro hz
    exact hh (by rw [hz]; rfl)
  have hh := digital_bound (M:=M) (z:=z) (θ:=θ) hQ hr hs t he (Stamp.entry i) (Stamp.exitWord i)
    ha hA H hD hD₁ hC dist (x t i) hd u hu V (hv t i) hj hw hb hp ht'
  dsimp only at hh
  dsimp only [branchInput,y]
  rw [evolveAll_at]
  with_reducible exact hh.1

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Reference
section

/-! The joint forward and inverse guarantees are stable under arbitrary references with square-summable amplitudes. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

open PulseSlot.Variable (Sectors occupied)
variable {ι : Type*}

open PulseSlot.Variable.Restrict (Raw act)
open PulseSlot.Signed (duration)
open Retained (State evolution)

theorem by_reference {n : ℕ} (U : Circuit n) (x y : I → Space n) (b : I → ℝ)
    (δ : ℝ) (hd : 0 ≤ δ) (hn : HasSum (fun i => b i ^ 2) 1)
    (he : ∀ i, ‖run U (x i) - y i‖ ≤ b i * δ ∧ ‖run (dagger U) (y i)-x i‖ ≤ b i * δ) :
    let E := fun i => ‖run U (x i) - y i‖^2
    let F := fun i => ‖run (dagger U) (y i) - x i‖^2
    (Summable E ∧ Real.sqrt (∑' i, E i) ≤ δ) ∧ (Summable F ∧ Real.sqrt (∑' i, F i) ≤ δ) :=
  ⟨PaddedPhysical.sum_control (fun i => ‖run U (x i) - y i‖)
    b hn hd (fun i => ⟨norm_nonneg _,(he i).1⟩),
   PaddedPhysical.sum_control (fun i => ‖run (dagger U) (y i) - x i‖)
    b hn hd (fun i => ⟨norm_nonneg _,(he i).2⟩)⟩

theorem guarded_reference (hQ : Supplied Q z θ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (he : slots z = 2^groupBits z)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hD₁ : 1 ≤ Fan.Request.dim z) (hC : 128*(a+1) ≤ C)
    (dist : Haar.Design (dimension z)) (x : I → Family A C z j)
    (hd : dist.Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-(C*cut (Fan.Request.level z) countPower*Fan.Request.level z))))
    (u : Fin dist.n → Bits (M z)) (hu : Function.Injective u)
    (V : Circuit (widthPlus A C a dual M z w))
    (hv : ∀ t (i : Branches z), Cap A C a dual M z w V t he (Stamp.entry i) (Stamp.exitWord i) dist u)
    (hj : j ≤ Fan.Request.dim z) (hw : Fan.Request.dim z ≤ dimension z) (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z)
    (hp : coefficient A C+1 ≤ Fan.Request.level z)
    (hn : HasSum (fun i => ∑ t, ‖x i t‖^2) 1)
    (ht : ∀ i t, x i t ≠ 0 → |PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t| ≤ 1) :
    let B := bundle A C a dual M z w (hj.trans hw) hw
    let y := fun i => evolveAll A C dual z (x i)
    let G := guarded A C a dual M Q z w j V
    let E := fun i => ‖run G (B (x i)) - B (y i)‖^2
    let F := fun i => ‖run (dagger G) (B (y i)) - B (x i)‖^2
    (Summable E ∧ Real.sqrt (∑' i, E i) ≤ Real.exp (-A*Fan.Request.level z)) ∧
      (Summable F ∧ Real.sqrt (∑' i, F i) ≤ Real.exp (-A*Fan.Request.level z)) := by
  intro B y G E F
  let n := fun i => Real.sqrt (∑ t, ‖x i t‖^2)
  have ha' : HasSum (fun i => n i ^ 2) 1 := by
    simp only [n,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    exact hn
  unfold E F
  with_reducible refine (by_reference G (fun i => B (x i)) (fun i => B (y i))
    n _ (Real.exp_pos _).le ha' ?_)
  intro i
  unfold n G B y
  with_reducible exact (guarded_bound (M:=M) (z:=z) (θ:=θ) hQ hr hs he ha hA H hD hD₁ hC
    dist (x i) hd u hu V hv hj hw hb hp (ht i))

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Meter
section

/-! The actual digital stream has the same multiplicity as the flat address bank, including quartic subdivision and both nested outer loops. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

open PulseSlot.Variable (Sectors occupied)
variable {ι : Type*}

open Polynomial (X eval_mul eval_add eval_pow eval_X eval_ofNat eval_one)
attribute [local irreducible] Nat.unpair

def frames (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  All.digits A C (Tape.request (Fan.Request.input z)) *
    All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z))

theorem steps_eq (A C a : ℝ) (dual : Bool) (z : ℕ) :
    Series.steps A C a dual z = frames A C a dual z *
      (Series.repeats A a (Fan.Request.input z) * PulseAddress.total (Fan.Request.level z)) := by
  unfold Series.steps Series.size Tape.index All.cells frames Fan.Request.level
  rw [All.stride_eq]
  ring

theorem uses_eq (A C a : ℝ) (dual : Bool) (z : ℕ) :
    invocations A C a dual z = Series.uses A C a dual z := by
  rw [Series.uses,steps_eq]
  unfold frames invocations callsPerSegment
  ring

theorem frames_le (A C a : ℝ) (dual : Bool) (z : ℕ) :
    frames A C a dual z ≤ Series.steps A C a dual z := by
  rw [steps_eq]
  have hl : 0 < Fan.Request.level z := Nat.succ_pos _
  have hr : 0 < Series.repeats A a (Fan.Request.input z) := pow_pos hl _
  exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hr (PulseAddress.Bank.total_pos hl))

theorem tensors (A C a : ℝ) (dual : Bool) (z : ℕ)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z) :
    invocations A C a dual z * (2^localBits z)^2 ≤
      Fan.Request.limit z * (Series.totalPoly A C a dual).eval (Fan.Request.level z) := by
  rw [uses_eq]
  exact Series.bill A C a dual z hL hd

def parityRule : Polynomial ℕ := (Polynomial.X^2+2)*(4*(Polynomial.X^2+2)^4)

theorem phase_bound (z j : ℕ) (hL : 240 ≤ Fan.Request.level z)
    (ha : (power countPower:ℝ) ≤ a) (ht : 80*(a+1)+1 ≤ Fan.Request.level z)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z)) :
    (PulseSlot.Variable.Physical.phase (groupBits z) (localBits z) (Fan.Request.limit z) j).length ≤
      Fan.Request.limit z * parityRule.eval (Fan.Request.level z) := by
  have h : localBits z ≤ Fan.Request.exponent z := min_le_left _ _
  have h' : digits (groupBits z) (localBits z) + 1 ≤ (Fan.Request.level z)^2+2 := by
    rw [digits,Rack.groupBits,Nat.sub_add_cancel h]
    exact Nat.add_le_add_right (bits_upper hL ha ht hd) 2
  refine (phase_fee _ _ _ _).trans ?_
  simp only [parityRule,eval_mul,eval_pow,eval_add,eval_ofNat,eval_X]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h'
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h' _)))

theorem annotations_le (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :
    annotations A C z ≤ widthPlus A C a dual M z w :=
  (Nat.add_le_add_right ((wordRoom z).trans (Nat.le_add_right _ _)) _).trans
    (clock_fits A C a dual M z w)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Ledger
section

/-! Exact accounting separates the cost of ordinary gates from the physical tensor lengths. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

open PulseSlot.Variable (Sectors occupied)
variable {ι : Type*}

open Polynomial (X eval_mul eval_add eval_pow eval_X eval_ofNat eval_one)
attribute [local irreducible] Nat.unpair

theorem sum_width {n b : ℕ} {f : ℕ → ℕ} (h : ∀ i, f i ≤ b) :
    ∑ i ∈ Finset.range n, f i ≤ n*b :=
  (Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp)

theorem digital_length (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlus A C a dual M z w))
    {u : ℕ}
    (hu : ∀ i, (unit A C a dual (prefixSize A C a dual) z i).length ≤ u) :
    let f := PulseSlot.Variable.Physical.phase (groupBits z) (localBits z) (Fan.Request.limit z) j
    let p := clockCircuit A C a dual Q (Fan.Request.input z)
    (digital A C a dual M Q z w j V).length ≤
      frames A C a dual z * (2*f.length + 2*V.length + 2*p.length) + Series.steps A C a dual z*u := by
  intro f p
  rw [digital_count,steps_eq,Nat.mul_assoc (frames A C a dual z),← Nat.mul_add]
  unfold frames
  rw [Nat.mul_assoc]
  refine sum_width fun h => sum_width fun o => Nat.add_le_add ?_ ?_
  · exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (by split <;> first | exact le_rfl | exact Nat.zero_le _)) _) _
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (sum_width fun i => hu (base A a dual z h o+i))

theorem close_accounts {g m f p v n s j t b q K L : ℕ}
    {X Y Z W R : Polynomial ℕ}
    (hs : s ≤ R.eval L) (hn : n ≤ s) (hm : m ≤ K*X.eval L)
    (hf : f ≤ K*Y.eval L) (hv : 2*v ≤ K*X.eval L) (hp : 2*p ≤ K*Z.eval L)
    (hg : g ≤ m*12 + (n*(2*f+2*v+2*p) + s*(K*W.eval L + q*t))) (hj : j = s*q) :
    g ≤ K * (12*X + R*(2*Y + X + Z + W)).eval L + j*t := by
  rw [hj]
  have hf' : 2*f ≤ K*(2*Y.eval L) := by
    rw [mul_left_comm K]
    exact Nat.mul_le_mul_left _ hf
  have h₁ := Nat.mul_le_mul (hn.trans hs) (Nat.add_le_add (Nat.add_le_add hf' hv) hp)
  have h₂ := Nat.mul_le_mul_right (K*W.eval L) hs
  rw [Nat.mul_add s,← add_assoc _ (s*(K*W.eval L))] at hg
  refine hg.trans ((Nat.add_le_add (Nat.mul_le_mul_right 12 hm) (Nat.add_le_add_right
    (Nat.add_le_add h₁ h₂) _)).trans_eq ?_)
  simp only [eval_mul,eval_add,eval_ofNat]
  ring

def ledger (A C a : ℝ) (dual : Bool) (P W : Polynomial ℕ) :=
  12*P + Series.tariff A C a dual*(2*parityRule + P + 2*Commands.polynomial A C a dual + W)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Invoice
section

/-! The physical operation on all branches pays the polynomial ordinary-gate budget plus the exact tensor multiplicity. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18000
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

open PulseSlot.Variable (Sectors occupied)
variable {ι : Type*}

open Polynomial (X eval_mul eval_add eval_pow eval_X eval_ofNat eval_one)
attribute [local irreducible] Nat.unpair

open PulseSlot.Variable.Physical.Vacua.Print (unit_budget volumeRule gateFee registerRule)

theorem clock_price (Q : Tape.Loader A C a dual)
    (ha : (power countPower:ℝ) ≤ a) (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hk : (Fan.Request.input z).1 ≤ Fan.Request.limit z)
    (hl : (Fan.Request.input z).2.1 ≤ Fan.Request.limit z)
    (hR : RationalPair.library.constant ≤ Fan.Request.level z)
    (ht : 80*(a+1)+1 ≤ Fan.Request.level z)
    (hq : Tape.Runs A C a dual (Fan.Request.input z) (Q (Fan.Request.input z))) :
    2*(clockCircuit A C a dual Q (Fan.Request.input z)).length ≤ Fan.Request.limit z *
      ((2:Polynomial ℕ)*Commands.polynomial A C a dual).eval (Fan.Request.level z) := by
  have hh : Fan.Request.level z = (Fan.Request.input z).2.2.1 :=
    (request_level _ hL).2
  rw [hh] at hD hL hR ht ⊢
  have h := timer_cost (Q:=Q) (K:=Fan.Request.limit z) (k:=(Fan.Request.input z).1)
    (l:=(Fan.Request.input z).2.1) (L:=(Fan.Request.input z).2.2.1)
    (d:=(Fan.Request.input z).2.2.2.1) (j:=(Fan.Request.input z).2.2.2.2)
    hk hl (Nat.succ_pos _) ha hd hD hL hR ht hq
  dsimp only at h
  rw [dagger_cost] at h
  rw [two_mul]
  exact h

def chargedRule (A C a : ℝ) (dual : Bool) (P : Polynomial ℕ) :=
  ledger A C a dual P (volumeRule * gateFee (registerRule A a))

theorem raw_charge (M : ℕ → ℕ) (z w : ℕ)
    (V : Circuit (widthPlus A C a dual M z w))
    (P : Polynomial ℕ) (hV : widthPlus A C a dual M z w + V.length + V.length ≤
      Fan.Request.limit z * P.eval (Fan.Request.level z)) :
    2*V.length ≤ Fan.Request.limit z * P.eval (Fan.Request.level z) ∧
    annotations A C z ≤ Fan.Request.limit z * P.eval (Fan.Request.level z) := by
  have hn := (annotations_le A C a dual M z w).trans
    (Nat.le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) hV)
  rw [Nat.add_assoc] at hV
  exact ⟨by rw [two_mul]; exact (Nat.le_add_left _ _).trans hV,hn⟩
theorem printed_bill (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlus A C a dual M z w))
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Fan.Request.level z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
 :
    let W := volumeRule * gateFee (registerRule A a)
    let f := PulseSlot.Variable.Physical.phase (groupBits z) (localBits z) (Fan.Request.limit z) j
    let p := clockCircuit A C a dual Q (Fan.Request.input z)
    (guarded A C a dual M Q z w j V).length ≤ annotations A C z*12 +
      (frames A C a dual z * (2*f.length + 2*V.length + 2*p.length) + Series.steps A C a dual z*
        (Fan.Request.limit z*W.eval (Fan.Request.level z) + (slots z * Request.rounds z) *
          (trigger (gates A a z)).length)) := by
  intro W f p
  refine (guarded_length A C a dual M Q z w j V).trans (Nat.add_le_add_left ?_ _)
  unfold W f p
  with_reducible refine (digital_length A C a dual M Q z w j V ?_)
  intro i
  with_reducible exact unit_budget C dual (prefixSize A C a dual) z i hA ha hL hD hK
theorem guarded_fee (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlus A C a dual M z w))
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hk : (Fan.Request.input z).1 ≤ Fan.Request.limit z)
    (hl : (Fan.Request.input z).2.1 ≤ Fan.Request.limit z)
    (hR : RationalPair.library.constant ≤ Fan.Request.level z)
    (ht : 80*(a+1)+1 ≤ Fan.Request.level z)
    (hq : Tape.Runs A C a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (P : Polynomial ℕ)
    (hV : widthPlus A C a dual M z w + V.length + V.length ≤
      Fan.Request.limit z * P.eval (Fan.Request.level z)) :
    (guarded A C a dual M Q z w j V).length ≤
      Fan.Request.limit z * (12*P + Series.tariff A C a dual*(2*parityRule + P +
        (2:Polynomial ℕ)*Commands.polynomial A C a dual + volumeRule * gateFee (registerRule A a))).eval (Fan.Request.level z) +
        invocations A C a dual z * (trigger (gates A a z)).length := by
  obtain ⟨hv,hn⟩ := raw_charge (A:=A) (C:=C) (a:=a) (dual:=dual) M z w V P hV
  have h₂ := clock_price (z:=z) Q ha hL hd hD hk hl hR ht hq
  have h₃ := phase_bound z j hL ha ht hD
  have hj := uses_eq A C a dual z
  unfold Series.uses at hj
  with_reducible refine (close_accounts (b:=0) (K:=Fan.Request.limit z)
    (n:=frames A C a dual z) (s:=Series.steps A C a dual z) (v:=V.length)
    (g:=(guarded A C a dual M Q z w j V).length) (m:=annotations A C z) (j:=invocations A C a dual z)
    (q:=slots z * Request.rounds z) (t:=(trigger (gates A a z)).length) (L:=Fan.Request.level z) (X:=P) (Y:=parityRule)
    (Z:=(2:Polynomial ℕ)*Commands.polynomial A C a dual)
    (W:=volumeRule * gateFee (registerRule A a)) (R:=Series.tariff A C a dual)
    (Series.tariff_bound A C a dual z hL hd) (frames_le A C a dual z) hn
    h₃ hv h₂ ?_ hj)
  with_reducible exact printed_bill M Q z w j V hA ha hL hD hK

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Machine
section

/-! The fully prepared masked schedule uses the same library, phase table and Gaussian workspace on all branches. Both printers are uniform on the binary input. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

open PulseSlot.Variable (Sectors occupied)
variable {ι : Type*}

open PulseSlot.Variable.Restrict (Raw act)
open PulseSlot.Signed (duration)
open Retained (State evolution)

open PulseSlot.Variable.Physical.Vacua
open PulseSlot.Variable.Physical.Vacua.Print (memory registerRule volumeRule gateFee)
attribute [local irreducible] Nat.unpair
attribute [local irreducible] Fan.Request.input Fan.Request.limit Fan.Request.level
attribute [local irreducible] Rack.localBits Rack.groupBits Fan.Request.dim
variable {T : ℕ → ℕ} {Z₀ : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}

abbrev machineWidth (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) :=
  allowance A C a dual T z + annotations A C z

def machine (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a)
    (T : ℕ → ℕ) (Z₀ : ∀ c, Circuit (2*c + T c)) (Q : Tape.Loader A C a dual) (J : ℕ → ℕ) (z : ℕ) :
    Circuit (machineWidth A C a dual T z) :=
  guarded A C a dual (Vacua.Print.memory a) Q z (Vacua.Print.extra A a T z) (J z)
    (entrance A C a dual ha T Z₀ z)

theorem machine_uniform (ha : 0 ≤ a) (ht : Fast T)
    (hz : Uniform parameters _ Z₀) (hq : Uniform GridPrinter.Request.parameters _ Q) (hj : Fast J) :
    let N := machineWidth A C a dual T
    let U := machine A C a dual ha T Z₀ Q J
    Fast N ∧ Uniform parameters N U ∧ Uniform parameters N (fun z => dagger (U z)) :=
  guarded_uniform (Vacua.Print.memory_fast a) (Vacua.Print.extra_fast A a ht) hj hq
    (entrance_uniform A C a dual ha ht hz).1

theorem machine_trace (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a)
    (T : ℕ → ℕ) (Z₀ : ∀ c, Circuit (2*c + T c)) (Q : Tape.Loader A C a dual) (J : ℕ → ℕ) (z : ℕ) :
    let U := machine A C a dual ha T Z₀ Q J z
    let F := trigger (gates A a z)
    let n := invocations A C a dual z
    Trace F U n ∧ Trace (dagger F) (dagger U) n :=
  guarded_trace A C a dual (Vacua.Print.memory a) Q z (Vacua.Print.extra A a T z) (J z)
    (entrance A C a dual ha T Z₀ z)

def assembly (A a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (hj : j ≤ Fan.Request.dim z) (x : Family A (precisionFactor a) z j) :
    Space (machineWidth A (precisionFactor a) a dual T z) :=
  bundle A (precisionFactor a) a dual (Vacua.Print.memory a) z (Vacua.Print.extra A a T z)
    (hj.trans (has_room z)) (has_room z) x

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Machine Action
section

/-! All clock and occupation branches including arbitrary references, specialized to the actual retained table supplier and the physical vacuum and design entrance. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

open PulseSlot.Variable (Sectors occupied)
variable {ι : Type*}

open PulseSlot.Variable.Restrict (Raw act)
open PulseSlot.Signed (duration)
open Retained (State evolution)

open PulseSlot.Variable.Physical.Vacua
open PulseSlot.Variable.Physical.Vacua.Print (memory registerRule volumeRule gateFee)
attribute [local irreducible] Nat.unpair
attribute [local irreducible] Fan.Request.input Fan.Request.limit Fan.Request.level
attribute [local irreducible] Rack.localBits Rack.groupBits Fan.Request.dim
variable {T : ℕ → ℕ} {Z₀ : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}

theorem machine_reference (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader A (precisionFactor a) a dual) (J : ℕ → ℕ) (z : ℕ)
    (hQ : Tape.Runs A (precisionFactor a) a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hz : ∀ c, 2 ≤ c → ‖run (Z₀ c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c)))
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : Vacua.threshold A a ≤ Fan.Request.level z)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd₁ : 1 ≤ Fan.Request.dim z)
    (hdense : 2^Fan.Request.exponent z ≤ Fan.Request.limit z)
    (hj : J z ≤ Fan.Request.dim z)
    (x : I → Family A (precisionFactor a) z (J z))
    (hn : HasSum (fun i => ∑ t, ‖x i t‖^2) 1)
    (ht : ∀ i t, x i t ≠ 0 → |PulseSlot.Signed.duration
      (Timed.precision A (precisionFactor a) (Fan.Request.input z)) t| ≤ 1) :
    let B := assembly A a dual T z hj
    let y := fun i => evolveAll A (precisionFactor a) dual z (x i)
    let G := machine A (precisionFactor a) a dual ha₀ T Z₀ Q J z
    let E := fun i => ‖run G (B (x i)) - B (y i)‖^2
    let F := fun i => ‖run (dagger G) (B (y i)) - B (x i)‖^2
    (Summable E ∧ Real.sqrt (∑' i, E i) ≤ Real.exp (-A*Fan.Request.level z)) ∧
      (Summable F ∧ Real.sqrt (∑' i, F i) ≤ Real.exp (-A*Fan.Request.level z)) := by
  obtain ⟨θ,hq,hr,hs⟩ := Vacua.provides (z:=z) (Q:=Q) hQ
  obtain ⟨H,hb,hp⟩ := Vacua.ready A a _ hL
  have he := Vacua.full_slots z hdense
  have hstart : 240 ≤ Fan.Request.level z := H.1
  have hv (t : Clocks A (precisionFactor a) z) (i : Branches z) :=
    Vacua.cap A (precisionFactor a) a dual ha₀ z hstart t he (Stamp.entry i) (Stamp.exitWord i) hz
  unfold assembly machine
  with_reducible exact (guarded_reference (Q:=Q) (M:=Vacua.Print.memory a) (z:=z)
    (θ:=θ) (w:=Vacua.Print.extra A a T z)
    hq hr hs he ha hA H hd hd₁ (coefficient_lower a)
    (Vacua.design a z hstart) x (Vacua.design_good a z hstart)
    (Vacua.key a z hstart) (Vacua.key_inj a z hstart)
    (entrance A (precisionFactor a) a dual ha₀ T Z₀ z) hv hj (has_room z) hb hp hn ht)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Wire Machine Space
section

/-! The tagged machine has two disjoint copies of the data width. Keep the complete active allocation and its clock as work when exposing one packet. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open GridPrinter.Request (key parse_key Input)
open OriginalAlphabet.PulseAddress.Bank
open Hot.Actual (pair_nat)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
variable {u : ℝ} {dual : Bool} {z : ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level Fan.Request.limit

open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate relocate_uniform)

def machineWidth (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (dual : Bool) (z : ℕ) :=
  ActiveKeys.machineWidth (fanAccuracy A r) (Vacua.precisionFactor u) u dual T (fan z)

def machineWork (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (dual : Bool) (z : ℕ) :=
  fanWidth A r u T dual z + (2*fanBits A r u z+4)

theorem fan_annotations (A : ℝ) (r : ℕ) (u : ℝ) (z : ℕ) :
    ActiveKeys.annotations (fanAccuracy A r) (Vacua.precisionFactor u) (fan z) =
      fanData z + (2*fanBits A r u z+4) := by
  rw [ActiveKeys.annotations,raw_fan]
  rfl

theorem machine_split (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (dual : Bool) (z : ℕ) :
    dataWidth (sites z) (high z) (low z)+machineWork A r u T dual z =
      machineWidth A r u T dual z := by
  rw [machineWidth,ActiveKeys.machineWidth,fan_annotations,machineWork,Nat.add_left_comm]
  rfl

theorem machineWork_fast (A : ℝ) (r : ℕ) (u : ℝ) (ht : Fast T) (dual : Bool) :
    Fast (machineWork A r u T dual) :=
  fadd (fanWidth_fast A r u ht dual) (tickWidth_fast (fanBits_fast A r u))

theorem machineWidth_fast (A : ℝ) (r : ℕ) (u : ℝ) (ht : Fast T) (dual : Bool) :
    Fast (machineWidth A r u T dual) := by
  have e : machineWidth A r u T dual = fun z => fanData z+machineWork A r u T dual z :=
    funext fun z => (machine_split A r u T dual z).symm
  rw [e]
  exact fadd fanData_fast (machineWork_fast A r u ht dual)

theorem machineWidth_bound (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (dual : Bool) (z : ℕ) :
    machineWidth A r u T dual z ≤ 2 * fanWidth A r u T dual z := by
  rw [machineWidth,ActiveKeys.machineWidth,two_mul]
  exact Nat.add_le_add_left (ActiveKeys.annotations_le _ _ u dual (Vacua.Print.memory u) (fan z)
    (Vacua.Print.extra _ u T (fan z))) _

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Active Keys Machine Bound
section

/-! Forward and reverse norm error on an arbitrary unnormalized physical input. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

open PulseSlot.Variable (Sectors occupied)
variable {ι : Type*}

open PulseSlot.Variable.Restrict (Raw act)
open PulseSlot.Signed (duration)
open Retained (State evolution)

open PulseSlot.Variable.Physical.Vacua
open PulseSlot.Variable.Physical.Vacua.Print (memory registerRule volumeRule gateFee)
attribute [local irreducible] Nat.unpair
attribute [local irreducible] Fan.Request.input Fan.Request.limit Fan.Request.level
attribute [local irreducible] Rack.localBits Rack.groupBits Fan.Request.dim
variable {T : ℕ → ℕ} {Z₀ : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}

theorem machine_bound (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader A (precisionFactor a) a dual) (J : ℕ → ℕ) (z : ℕ)
    (hQ : Tape.Runs A (precisionFactor a) a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hz : ∀ c, 2 ≤ c → ‖run (Z₀ c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c)))
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : Vacua.threshold A a ≤ Fan.Request.level z)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd₁ : 1 ≤ Fan.Request.dim z)
    (hdense : 2^Fan.Request.exponent z ≤ Fan.Request.limit z)
    (hj : J z ≤ Fan.Request.dim z)
    (x : Family A (precisionFactor a) z (J z))
    (ht : ∀ t, x t ≠ 0 → |PulseSlot.Signed.duration
      (Timed.precision A (precisionFactor a) (Fan.Request.input z)) t| ≤ 1) :
    let B := assembly A a dual T z hj
    let y := evolveAll A (precisionFactor a) dual z x
    let G := machine A (precisionFactor a) a dual ha₀ T Z₀ Q J z
    let ε := Real.sqrt (∑ t, ‖x t‖^2) * Real.exp (-A*Fan.Request.level z)
    ‖run G (B x) - B y‖ ≤ ε ∧ ‖run (dagger G) (B y) - B x‖ ≤ ε := by
  obtain ⟨θ,hq,hr,hs⟩ := Vacua.provides (z:=z) (Q:=Q) hQ
  obtain ⟨H,hb,hp⟩ := Vacua.ready A a _ hL
  have he := Vacua.full_slots z hdense
  have hstart : 240 ≤ Fan.Request.level z := H.1
  have hv (t : Clocks A (precisionFactor a) z) (i : Branches z) :=
    Vacua.cap A (precisionFactor a) a dual ha₀ z hstart t he (Stamp.entry i) (Stamp.exitWord i) hz
  unfold assembly machine
  with_reducible exact (guarded_bound (Q:=Q) (M:=Vacua.Print.memory a) (z:=z)
    (θ:=θ) (w:=Vacua.Print.extra A a T z)
    hq hr hs he ha hA H hd hd₁ (coefficient_lower a)
    (Vacua.design a z hstart) x (Vacua.design_good a z hstart)
    (Vacua.key a z hstart) (Vacua.key_inj a z hstart)
    (entrance A (precisionFactor a) a dual ha₀ T Z₀ z) hv hj (has_room z) hb hp ht)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Machine Fee
section

/-! The same machine receives a width bound, a gate count in both directions and the full tensor invocation budget. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

open PulseSlot.Variable (Sectors occupied)
variable {ι : Type*}

open PulseSlot.Variable.Restrict (Raw act)
open PulseSlot.Signed (duration)
open Retained (State evolution)

open PulseSlot.Variable.Physical.Vacua
open PulseSlot.Variable.Physical.Vacua.Print (memory registerRule volumeRule gateFee)
attribute [local irreducible] Nat.unpair
attribute [local irreducible] Fan.Request.input Fan.Request.limit Fan.Request.level
attribute [local irreducible] Rack.localBits Rack.groupBits Fan.Request.dim
variable {T : ℕ → ℕ} {Z₀ : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}

theorem machine_costs {K L v m n r q : ℕ} {Y F W : Polynomial ℕ}
    {U : Circuit (v+m)} {D : Circuit r} {s : ℕ}
    (hv : v + s + s ≤ K * Y.eval L) (hm : m ≤ v)
    (ht : n*q ≤ K * W.eval L)
    (hT : Trace D U n) (he : U.length ≤ K * F.eval L + n*D.length) :
    v + m ≤ K * ((2:Polynomial ℕ)*Y).eval L ∧
      n * q ≤ K * W.eval L ∧
      ∃ b ≤ K * F.eval L, U.length = b + n*D.length ∧
        (dagger U).length = b + n*(dagger D).length := by
  obtain ⟨b,hb',hh⟩ := DigitalPulse.Edge.Guard.unmarked hT he
  refine ⟨?_, ht, b, hb', hh, ?_⟩
  · have h₁ : v ≤ K * Y.eval L :=
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans hv
    rw [Polynomial.eval_mul,Polynomial.eval_ofNat,mul_left_comm K,two_mul]
    exact Nat.add_le_add h₁ (hm.trans h₁)
  rw [dagger_cost,dagger_cost]
  exact hh

theorem machine_fee (A C a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader A C a dual) (J : ℕ → ℕ) (z : ℕ)
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hk : (Fan.Request.input z).1 ≤ Fan.Request.limit z)
    (hl : (Fan.Request.input z).2.1 ≤ Fan.Request.limit z)
    (hR : RationalPair.library.constant ≤ Fan.Request.level z)
    (ht : 80*(a+1)+1 ≤ Fan.Request.level z)
    (hq : Tape.Runs A C a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hb : ∀ c, 2 ≤ c → T c + (Z₀ c).length ≤ P.eval c) :
    let U := machine A C a dual ha₀ T Z₀ Q J z
    let K := Fan.Request.limit z
    let L := Fan.Request.level z
    let n := invocations A C a dual z
    let D := trigger (gates A a z)
    let Y := Vacua.Print.topRule A C a dual + volumeRule * Vacua.Print.spaceFee (registerRule A a) +
      Vacua.Print.overhead A a P
    let F := 12*Y + Series.tariff A C a dual*(2*parityRule + Y +
      (2:Polynomial ℕ)*Commands.polynomial A C a dual + volumeRule * gateFee (registerRule A a))
    let B := K * F.eval L
    machineWidth A C a dual T z ≤ K * ((2:Polynomial ℕ)*Y).eval L ∧
      n * (2^localBits z)^2 ≤ K * (Series.totalPoly A C a dual).eval L ∧
      ∃ b ≤ B, U.length = b + n*D.length ∧ (dagger U).length = b+n*(dagger D).length := by
  intro U K L n D Y F B
  have hS := Vacua.stack A C a dual ha₀ hA ha z hk hl hL hd hD hK hb
  dsimp only at hS
  rw [dagger_cost] at hS
  let V := entrance A C a dual ha₀ T Z₀ z
  let w := Vacua.Print.extra A a T z
  have hv : widthPlus A C a dual (Vacua.Print.memory a) z w + V.length + V.length ≤
      K * Y.eval L := by
    unfold K L Y V w
    with_reducible exact hS
  have he : U.length ≤ B + n * D.length := by
    unfold U machine B F n D K L
    with_reducible exact (guarded_fee (Vacua.Print.memory a) Q z w (J z) V hA ha hL hd hD hK
      hk hl hR ht hq Y hv)
  with_reducible exact (machine_costs (K:=K) (L:=L) (v:=allowance A C a dual T z)
    (m:=annotations A C z) (n:=n) (q:=(2^localBits z)^2) (Y:=Y) (F:=F)
    (W:=Series.totalPoly A C a dual) (U:=U) (D:=D) (s:=V.length) hv
    (annotations_le A C a dual (Vacua.Print.memory a) z w) (tensors A C a dual z hL hd)
    (machine_trace A C a dual ha₀ T Z₀ Q J z).1 he)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Wire Machine Ready
section

/-! Install both actual families of annotated rows in the indexed query machine without a symbolic gate placeholder or width oracle. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open GridPrinter.Request (key parse_key Input)
open OriginalAlphabet.PulseAddress.Bank
open Hot.Actual (pair_nat)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
variable {u : ℝ} {dual : Bool} {z : ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level Fan.Request.limit

open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate relocate_uniform)

abbrev machineRows (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) :=
  ∀ dual x, ℕ → Circuit (ActiveKeys.machineWidth (fanAccuracy A r) (Vacua.precisionFactor u) u dual T x)

def machineRow (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ)
    (V : machineRows A r u T) (dual : Bool) (z i : ℕ) :
    Circuit (dataWidth (sites z) (high z) (low z)+machineWork A r u T dual z) :=
  relocate (machine_split A r u T dual z).symm (V dual (fan z) i)

theorem machineRow_length (V : machineRows A r u T) (dual : Bool) (z i : ℕ) :
    (machineRow A r u T V dual z i).length = (V dual (fan z) i).length :=
  relocated_length _ _

theorem machineRow_uniform {V : machineRows A r u T}
    (hv : Generation.Uniform parameters _ (indexed (V dual))) :
    Generation.Uniform parameters _ (indexed (machineRow A r u T V dual)) :=
  relocated_indexed (I:=machineWidth A r u T dual)
    (J:=fun z => dataWidth (sites z) (high z) (low z)+machineWork A r u T dual z)
    (F:=fun z => V dual (fan z)) (fun z => (machine_split A r u T dual z).symm)
    (indexed_reindex hv fan_fast)

def machineCircuit (hA : 0 ≤ A) (r : ℕ) (u : ℝ) (T : ℕ → ℕ)
    (V : machineRows A r u T) (z : ℕ) :=
  output (U:=machineWork A r u T) hA r (machineRow A r u T V) z

def machineSize (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (z : ℕ) :=
  sizeAt (precision A r z) (sites z) (high z) (low z) (fun i => machineWork A r u T i z)

theorem machineSize_fast (A : ℝ) (r : ℕ) (u : ℝ) (ht : Fast T) : Fast (machineSize A r u T) :=
  size_fast (U:=machineWork A r u T) (precision_fast A r) sites_fast high_fast low_fast
    (machineWork_fast A r u ht)

theorem machineCircuit_uniform (hA : 0 ≤ A) {V : machineRows A r u T} (ht : Fast T)
    (hv : ∀ dual, Generation.Uniform parameters _ (indexed (V dual))) :
    Generation.Uniform parameters (machineSize A r u T) (machineCircuit hA r u T V) ∧
    Generation.Uniform parameters (machineSize A r u T) (fun z => dagger (machineCircuit hA r u T V z)) :=
  output_uniform (U:=machineWork A r u T) hA r (machineRow A r u T V)
    (machineWork_fast A r u ht) (fun dual =>
      machineRow_uniform (V:=V) (dual:=dual) (hv dual))

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Active Keys Machine Tiles
section

/-! Physical trace accounting before and after the internal tensor control, with no padding of the ordinary-gate term. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

open PulseSlot.Variable (Sectors occupied)
variable {ι : Type*}

open PulseSlot.Variable.Restrict (Raw act)
open PulseSlot.Signed (duration)
open Retained (State evolution)

open PulseSlot.Variable.Physical.Vacua
open PulseSlot.Variable.Physical.Vacua.Print (memory registerRule volumeRule gateFee)
attribute [local irreducible] Nat.unpair
attribute [local irreducible] Fan.Request.input Fan.Request.limit Fan.Request.level
attribute [local irreducible] Rack.localBits Rack.groupBits Fan.Request.dim
variable {T : ℕ → ℕ} {Z₀ : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}

open DigitalPulse.Edge.Echo (twin)
open DigitalPulse.Edge.Echo.Local (trigger_cost controls)

theorem trace_charged {n u m k : ℕ} {D : Circuit n} {U : Circuit m}
    (h : Trace (trigger D) U k) (hp : ∃ b ≤ u, U.length = b + k*(trigger D).length ∧
      (dagger U).length = b + k*(dagger (trigger D)).length) :
    PulseSlot.Visit.budget (trigger D) 0 U k u ∧
    PulseSlot.Visit.budget (dagger (trigger D)) 0 (dagger U) k u ∧
    PulseSlot.Visit.Paid (twin D) U k u := by
  have ht : (trigger D).length ≤ 22*(twin D).length :=
    (trigger_cost D).trans (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨b,hv,hb,_⟩ := hp
  refine ⟨?_,?_,PulseSlot.Visit.paid (controls D) ht h ⟨b,hv,hb⟩⟩
  · obtain ⟨v,ht,he⟩ := PulseSlot.Visit.of_trace h
    exact ⟨v,(Nat.add_right_cancel (he.symm.trans hb)).trans_le hv,ht⟩
  obtain ⟨v,ht,he⟩ := PulseSlot.Visit.of_trace h
  exact ⟨v,(Nat.add_right_cancel (he.symm.trans hb)).trans_le hv,PulseSlot.Visit.tiles_dagger ht⟩

theorem trace_charged_le {n u m k : ℕ} {D : Circuit n} {U : Circuit m}
    (h : Trace (trigger D) U k) (hp : U.length ≤ u + k*(trigger D).length) :
    PulseSlot.Visit.budget (trigger D) 0 U k u ∧
    PulseSlot.Visit.budget (dagger (trigger D)) 0 (dagger U) k u ∧
    PulseSlot.Visit.Paid (twin D) U k u := by
  obtain ⟨b,hb,hh⟩ := DigitalPulse.Edge.Guard.unmarked h hp
  exact trace_charged h ⟨b,hb,hh,by rw [dagger_cost,dagger_cost];exact hh⟩

theorem machine_paid (A C a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader A C a dual) (J : ℕ → ℕ) (z : ℕ)
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hk : (Fan.Request.input z).1 ≤ Fan.Request.limit z)
    (hl : (Fan.Request.input z).2.1 ≤ Fan.Request.limit z)
    (hR : RationalPair.library.constant ≤ Fan.Request.level z)
    (ht : 80*(a+1)+1 ≤ Fan.Request.level z)
    (hq : Tape.Runs A C a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hb : ∀ c, 2 ≤ c → T c + (Z₀ c).length ≤ P.eval c) :
    let U := machine A C a dual ha₀ T Z₀ Q J z
    let K := Fan.Request.limit z
    let L := Fan.Request.level z
    let n := invocations A C a dual z
    let D := gates A a z
    let Y := Vacua.Print.topRule A C a dual + volumeRule * Vacua.Print.spaceFee (registerRule A a) +
      Vacua.Print.overhead A a P
    let F := 12*Y + Series.tariff A C a dual*(2*parityRule + Y +
      (2:Polynomial ℕ)*Commands.polynomial A C a dual + volumeRule * gateFee (registerRule A a))
    let B := K * F.eval L
    PulseSlot.Visit.budget (trigger D) 0 U n B ∧
    PulseSlot.Visit.budget (dagger (trigger D)) 0 (dagger U) n B ∧
    PulseSlot.Visit.Paid (twin D) U n B := by
  intro U K L n D Y F B
  have hS := Vacua.stack A C a dual ha₀ hA ha z hk hl hL hd hD hK hb
  dsimp only at hS
  rw [dagger_cost] at hS
  let V := entrance A C a dual ha₀ T Z₀ z
  let w := Vacua.Print.extra A a T z
  have hv : widthPlus A C a dual (Vacua.Print.memory a) z w + V.length + V.length ≤
      K * Y.eval L := by
    unfold K L Y V w
    with_reducible exact hS
  have he : U.length ≤ B + n * (trigger D).length := by
    unfold U machine B F n D K L
    with_reducible exact (guarded_fee (Vacua.Print.memory a) Q z w (J z) V hA ha hL hd hD hK
      hk hl hR ht hq Y hv)
  with_reducible exact (trace_charged_le (k:=n) (u:=B) (U:=U) (D:=D)
    (machine_trace A C a dual ha₀ T Z₀ Q J z).1 he)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Machine Capacity
section

/-! The actual alphabet of each tensor device obeys the weighted count and the maximum dimension in (7.1). -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

open PulseSlot.Variable (Sectors occupied)
variable {ι : Type*}

open PulseSlot.Variable.Restrict (Raw act)
open PulseSlot.Signed (duration)
open Retained (State evolution)

open PulseSlot.Variable.Physical.Vacua
open PulseSlot.Variable.Physical.Vacua.Print (memory registerRule volumeRule gateFee)
attribute [local irreducible] Nat.unpair
attribute [local irreducible] Fan.Request.input Fan.Request.limit Fan.Request.level
attribute [local irreducible] Rack.localBits Rack.groupBits Fan.Request.dim
variable {T : ℕ → ℕ} {Z₀ : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}

open HaarFinalParam (degree)
open Polynomial (X eval_X eval_mul eval_pow eval_ofNat)

def radiusRule (c : ℕ) : Polynomial ℕ := 4 * Polynomial.X ^ degree c
def countRule (c : ℕ) : Polynomial ℕ := (2 * Polynomial.X ^ degree c)^2

theorem radius_at_size {K D p : ℕ} (c L : ℕ) (hd : D ≤ 2^p) :
    D * HaarTail.capacity (Moments.groupSize K p) L c ≤
      max D K * (radiusRule c).eval L := by
  have h := Moments.alphabet_bound (L^degree c) (K:=K) hd
  rw [radiusRule,eval_mul,eval_ofNat,eval_pow,eval_X,← mul_assoc,mul_comm _ 4]
  exact h

theorem device_radius (z : ℕ) :
    Fan.Request.dim z * ClockLift.Request.capacity z ≤
      max (Fan.Request.dim z) (Fan.Request.limit z) * (radiusRule countPower).eval (Fan.Request.level z) :=
  radius_at_size (K:=Fan.Request.limit z) countPower (Fan.Request.level z)
    ((has_room z).trans_eq (dimension_eq z))

theorem device_dense (z : ℕ) (he : 2^Fan.Request.exponent z ≤ Fan.Request.limit z) :
    Fan.Request.dim z * 2^localBits z ≤ 2*Fan.Request.limit z ∧
    Fan.Request.dim z * ClockLift.Request.capacity z ≤ Fan.Request.limit z * (radiusRule countPower).eval (Fan.Request.level z) := by
  have hd := (has_room z).trans_eq (dimension_eq z)
  have hh := device_radius z
  rw [max_eq_right (hd.trans he)] at hh
  rw [← row_dimension z]
  exact ⟨(Nat.mul_le_mul_right _ hd).trans (Moments.dense_capacity he),hh⟩

theorem capacity_count (n r K L c : ℕ) (P : Polynomial ℕ) (h : n * r^2 ≤ K * P.eval L) :
    n * (HaarTail.capacity r L c)^2 ≤ K * (P * countRule c).eval L := by
  simp only [HaarTail.capacity,countRule,eval_mul,eval_X,eval_pow,eval_ofNat]
  rw [mul_comm 2 r,mul_assoc r,mul_pow,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem machine_weight (A C a : ℝ) (dual : Bool) (z : ℕ)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z) :
    invocations A C a dual z * (ClockLift.Request.capacity z)^2 ≤
      Fan.Request.limit z * (Series.totalPoly A C a dual * countRule countPower).eval (Fan.Request.level z) := by
  have h := tensors A C a dual z hL hd
  rw [← row_dimension z] at h
  exact capacity_count _ (Fan.Request.rank z) _ _ countPower _ h

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Machine Source
section

/-! A single clock supplier services the binary input for all admissible lengths. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

open PulseSlot.Variable (Sectors occupied)
variable {ι : Type*}

open PulseSlot.Variable.Restrict (Raw act)
open PulseSlot.Signed (duration)
open Retained (State evolution)

open PulseSlot.Variable.Physical.Vacua
open PulseSlot.Variable.Physical.Vacua.Print (memory registerRule volumeRule gateFee)
attribute [local irreducible] Nat.unpair
attribute [local irreducible] Fan.Request.input Fan.Request.limit Fan.Request.level
attribute [local irreducible] Rack.localBits Rack.groupBits Fan.Request.dim
variable {T : ℕ → ℕ} {Z₀ : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}

def machineThreshold (A a : ℝ) :=
  max (Vacua.threshold A a) (max RationalPair.library.constant ⌈80*(a+1)+1⌉₊)

theorem machine_ready {L : ℕ} (h : machineThreshold A a ≤ L) :
    Vacua.threshold A a ≤ L ∧ 240 ≤ L ∧ RationalPair.library.constant ≤ L ∧
      80*(a+1)+1 ≤ (L:ℝ) := by
  rw [machineThreshold,max_le_iff,max_le_iff] at h
  exact ⟨h.1,(Vacua.ready A a L h.1).1.1,h.2.1,Nat.ceil_le.mp h.2.2⟩

theorem machine_supplier (A C a : ℝ) (dual : Bool) :
    ∃ Q : Tape.Loader A C a dual, Uniform GridPrinter.Request.parameters _ Q ∧
      ∀ z, machineThreshold A a ≤ Fan.Request.level z → 1 ≤ Fan.Request.dim z →
        Tape.Runs A C a dual (Fan.Request.input z) (Q (Fan.Request.input z)) := by
  obtain ⟨Q,hq,hr⟩ := Tape.loaded A C a dual
  refine ⟨Q,hq,?_⟩
  intro z hL hd
  have h₁ := (machine_ready hL).2.1
  unfold Fan.Request.level at h₁
  unfold Fan.Request.dim at hd
  have h₂ := (request_level _ h₁).2
  exact hr _ (h₂ ▸ h₁) hd

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Sparse Fees Transcript
section

/-! Ordinary gates are counted after the actual controlled tensor sublists are removed, in the two physical orientations. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

def Recorded (F : Circuit N) (U : Circuit M) (b n u : ℕ) : Prop :=
  Trace F U n ∧ Trace (dagger F) (dagger U) n ∧
  ∃ g ≤ u, U.length = g+n*F.length ∧ (dagger U).length = g+n*(dagger F).length ∧
    Billed (PulseSlot.Visit.parts F b 0) U g (List.replicate n b) ∧
    Billed (PulseSlot.Visit.parts F b 0) (dagger U) g (List.replicate n b)

theorem record {F : Circuit N} {U : Circuit M} (b : ℕ) (h : Trace F U n)
    (he : U.length ≤ u+n*F.length) : Recorded F U b n u := by
  obtain ⟨g,hg,hv⟩ := PulseSlot.Visit.of_trace h
  rw [hv] at he
  refine ⟨h,Guard.inverted h,g,Nat.le_of_add_le_add_right he,hv,?_,PulseSlot.Visit.both_paid b hg⟩
  rw [dagger_cost,dagger_cost,hv]

theorem weaken {F : Circuit N} {U : Circuit M} (h : Recorded F U b n u) (he : u ≤ d) :
    Recorded F U b n d := by
  obtain ⟨ht,hi,g,hg,hg'⟩ := h
  exact ⟨ht,hi,g,hg.trans he,hg'⟩

theorem combine_list {ι : Type} {F : Circuit N} (U : ι → Circuit M) (l : List ι)
    (h : ∀ i, Recorded F (U i) b n u) :
    Recorded F (l.flatMap U) b (l.length*n) (l.length*u) := by
  induction l with
  | nil =>
    simp only [List.flatMap_nil,List.length_nil,Nat.zero_mul]
    exact record _ .empty (by simp)
  | cons i is ih =>
    obtain ⟨ht,_,g,hg,hv,_⟩ := h i
    obtain ⟨hi,_,f,hf,hw,_⟩ := ih
    rw [List.length_cons,add_comm _ 1,add_mul,one_mul,add_mul,one_mul,List.flatMap_cons]
    refine record _ (.join ht hi) ?_
    rw [List.length_append,hv,hw,add_mul]
    omega

theorem repeat_record {F : Circuit N} {U : Circuit M} (h : Recorded F U b n u) (j : ℕ) :
    Recorded F ((List.replicate j U).flatten) b (j*n) (j*u) := by
  have ht := combine_list (fun _ : Unit => U) (List.replicate j ()) (fun _ => h)
  simpa only [List.flatMap_def,List.map_replicate,List.length_replicate] using ht

theorem surround {F : Circuit N} {U : Circuit M} (h : Recorded F U b n u)
    (V W : Circuit M) : Recorded F (V ++ U ++ W) b n (V.length+u+W.length) := by
  obtain ⟨ht,_,g,hg,hv,_⟩ := h
  refine record _ ?_ ?_
  · have h₁ := Guard.primitive F V
    have h₂ := Guard.primitive F W
    simpa only [zero_add,add_zero] using Trace.join (Trace.join h₁ ht) h₂
  rw [List.length_append,List.length_append,hv]
  omega

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Step
section

/-! The charge for one true sparse pulse uses the length of the actual blank-preserving branch. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Dispatch.Coordinate.Inline.Rates (width_mono)

structure Sizes (m k p b q c a R : ℕ) : Prop where
  hm : 1 ≤ m
  hk : 1 ≤ k
  hb : 2 ≤ b
  hq : 1 ≤ q
  hc : 1 ≤ c
  ha : widthN (k+m*b^2) ≤ R
  hp : p+2 ≤ R
  ht : ticks c ≤ R
  hw : occupiedWidth c a ≤ R
  hs : span c ≤ R

theorem Sizes.index (h : Sizes m k p b q c a R) :
    Nat.clog 2 (k+b^2+1) ≤ R :=
  (width_mono (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ h.hm) _)).trans h.ha

theorem Sizes.volume (h : Sizes m k p b q c a R) :
    m+k ≤ k+m*b^2 := by
  have ht := Nat.le_mul_of_pos_right m (pow_pos ((by decide : 0 < 2).trans_le h.hb) 2)
  omega

def flatFee {X : Type} [CommSemiring X] (R : X) :=
  2*(4*(R + 2 + ((2*R)^2 + 3*(2*R) + 2))) + 2*(R+20)

theorem flat_aux (h : Sizes m k p b q c a R) (C : Circuit (2*c+a)) (hC : C.length ≤ R)
    (r : Bool) :
    2*(allGates m c a r C).length + 2*k*(p+20) ≤ (k+m*b^2)*flatFee R := by
  have hc : c ≤ R := by have ht := h.ht; unfold ticks at ht; omega
  have hp : p ≤ R := (Nat.le_add_right _ _).trans h.hp
  have hm : m ≤ k+m*b^2 := (Nat.le_add_right _ _).trans h.volume
  have hk : k ≤ k+m*b^2 := Nat.le_add_right _ _
  refine (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Wave.price h.hc m r C)) _).trans ?_
  unfold flatFee
  rw [Nat.mul_add (k+m*b^2) (2*_),Nat.mul_left_comm 2 m,Nat.mul_comm 2 k,
      Nat.mul_assoc k 2]
  gcongr

theorem step_receipt (h : Sizes m k p b q c a R) (i : Fin n)
    (hT : Idle.input b c ≤ N) (T : Circuit N) (y : PulseChoice) (C : Circuit (2*c+a))
    (hC : C.length ≤ R) :
    Recorded (branch hT T) (step k p b q c a y C h.hm i hT T) b (m*q)
      ((k+m*b^2)*(Clock.ledger.eval R + flatFee R)) := by
  have hU := (sparse_trace (Basis.ports k p) k p b q c a y.2.2.1 C h.hm i hT T).1
  refine record b (switch_trace y hU) ?_
  apply (switch_cost y (processor k p b q c a y C h.hm i hT T)).trans
  have hu := upkeep_le h.hm h.hb h.hq h.hc h.index h.ha h.hp h.ht h.hw h.hs
  have hf := flat_aux h C hC y.2.2.1
  have hv := sparse_length (Basis.ports k p) k p b q c a y.2.2.1 C h.hm i hT T
  change (Wave.sparse (Basis.ports k p) k p b q c a y.2.2.1 C h.hm i hT T).length + _ ≤ _
  dsimp only at hv
  rw [hv,Nat.mul_add (k+m*b^2)]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add hu hf) _)
  unfold upkeep
  ring_nf
  exact le_rfl

theorem series_receipt (h : Sizes m k p b q c a R) (n : ℕ)
    (hT : Idle.input b c ≤ N) (T : Circuit N) (y : ℕ → PulseChoice) (C : Circuit (2*c+a))
    (hC : C.length ≤ R) :
    Recorded (branch hT T) (series k p b q c a y C h.hm n hT T) b (n*(m*q))
      (n*((k+m*b^2)*(Clock.ledger.eval R + flatFee R))) := by
  unfold series
  have ht := combine_list _ (List.finRange n)
    (fun i => step_receipt h i hT T (y i.val) C hC)
  rw [List.length_finRange] at ht
  exact ht

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Feed
section

/-! Width of the two table copies, including every NAND scratch bit charged for their reversible transfer. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open DigitalPulse.Edge.Directory.Feed
open Dispatch.Coordinate.Inline.Rates (width_mono)

open Dispatch.Coordinate.Inline.Rates (sorter stable query lookup)
open PulseRoute (widthN)
theorem feed_resources {R₀ : ℕ} (hn : 0 < n) (hm : m+k ≤ n) (hw : widthN (m+k) ≤ R₀)
    (hp : p+1 ≤ R₀) (hb : b ≤ R₀) :
    2*(12*Feed.work m k p b + (half m p b+1)) ≤ n * Feed.toll R₀ := by
  have h₁ := stable (k:=p+1) (b:=b) hn hm hw (by omega)
  have h₂ := stable (k:=p+1) (b:=b) hn (by omega : m ≤ n)
    ((Nat.clog_mono_right 2 (by omega : m+1 ≤ m+k+1)).trans hw) (by
      have ht : widthN m ≤ widthN (m+k) := Nat.clog_mono_right 2 (by omega)
      omega)
  have h₃ : ∀ u ≤ R₀, ∀ v ≤ n, chunk p b u*v ≤ n*(1+15*R₀) := by
    intro u hu v hv
    rw [mul_comm n]
    exact Nat.mul_le_mul (by unfold chunk stride; omega) hv
  have h₄ : updateCost m p b ≤ n*(1+15*R₀) := by
    have h : 1+7*(p+1) ≤ (1+7*(p+1))*m ∨ m = 0 := by
      by_cases he : m = 0
      · exact Or.inr he
      exact Or.inl (Nat.le_mul_of_pos_right _ (by omega))
    rcases h with h|h
    · have t := h₃ _ hp m (by omega)
      rw [chunk,add_mul] at t
      unfold updateCost
      omega
    · rw [updateCost,h,Nat.mul_zero]
      exact le_trans (by omega : _ ≤ 1+15*R₀) (Nat.le_mul_of_pos_left _ hn)
  have h₅ := h₃ _ hp _ hm
  have h₆ := h₃ _ hb m (by omega)
  have h₇ : size m p b + 1 ≤ n*(2*R₀+2) := by
    have hu := Nat.mul_le_mul (show m ≤ n by omega) hp
    have hv := Nat.mul_le_mul (show m ≤ n by omega) hb
    unfold Directory.size
    rw [mul_add n,← mul_assoc n,mul_comm n 2,mul_assoc]
    omega

  have hc : Feed.fee k p ≤ n*(2+4*R₀) := by
    rw [Feed.fee,mul_add n,mul_comm n (4*R₀)]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ hn) (Nat.mul_le_mul (by omega) (by omega))
  have ht : Directory.Select.step m p ≤ n*(8*R₀) := by
    rw [Directory.Select.step,mul_comm n]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hq : Directory.Select.charge k m p ≤ n*lookup R₀ := by
    apply le_trans (Nat.le_add_right _ (4*(p+1)*m))
    exact query (k:=k) (m:=m) (p:=p+1) (b:=p+1) hn (by omega)
      (by rw [Nat.add_comm k m]; exact hw) (by omega) hp (by omega)
  have hy : m*(p+2) ≤ n*(2*R₀) := Nat.mul_le_mul (by omega) (by omega)
  have he : n * Feed.toll R₀ =
      2*(12*((4*n+3*(n*sorter R₀)+3*(n*(1+15*R₀))) + n*(2+4*R₀)
        + (n*lookup R₀ + 3*(n*(8*R₀)))) + n*(2*R₀+2) + n*(2*R₀)) := by
    unfold Feed.toll; ring
  rw [he]
  unfold Feed.work effort issueCost expandCost enterCost releaseCost finishCost Directory.Select.time half
  omega

theorem feed_width (h : Sizes m k p b q c a R) :
    Feed.room m k p (occupiedWidth c a) ≤
      (k+m*b^2)*(R+2*Feed.toll R) := by
  have hp : p+1 ≤ R := (Nat.le_succ _).trans h.hp
  have hr := feed_resources (Nat.add_pos_left h.hk _) h.volume
    ((width_mono h.volume).trans h.ha) hp h.hw
  have ht : Feed.ports k p ≤ (k+m*b^2)*R := Nat.mul_le_mul (Nat.le_add_right _ _) h.hp
  rw [Nat.mul_add (k+m*b^2),Nat.mul_left_comm (k+m*b^2) 2]
  unfold Feed.room GroupFlat.width flatWidth scratchSize
  omega

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Room
section

/-! All workspace including the idle detector, compaction banks and compressed planes. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

theorem Sizes.margin (h : Sizes m k p b q c a R) : 1 ≤ R :=
  (Nat.succ_pos _).trans h.hp

theorem Sizes.letters (h : Sizes m k p b q c a R) :
    Masked.total k p 0 ≤ (k+m*b^2)*(2*(R+1)) := by
  have hp := h.hp
  rw [Masked.total,Nat.add_zero,← Nat.mul_add,← Nat.mul_assoc,mul_two]
  exact Nat.mul_le_mul (Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    (Nat.add_le_add_right hp _)

theorem Sizes.front (h : Sizes m k p b q c a R) (hn : n ≤ m) :
    Clock.top (Basis.ports k p) n m c ≤ (k+m*b^2)*(R+R+4*(R+R)+1) := by
  have hd : Fan.bytes 1 (2*c) ≤ R := by
    have hw := h.hw
    rw [occupiedWidth,grid_width] at hw
    exact (Nat.le_add_right _ _).trans hw
  have hp : Basis.ports k p ≤ (k+m*b^2)*R := Nat.mul_le_mul (Nat.le_add_right _ _) h.hp
  have hm : m ≤ k+m*b^2 := (Nat.le_add_right _ _).trans h.volume
  have ht := Nat.mul_le_mul (hn.trans hm) h.hs
  have hx := (Vacua.Print.planes_bound m c (Fan.bytes 1 (2*c))).trans
    (Nat.mul_le_mul_left 4 (Nat.mul_le_mul hm (Nat.add_le_add h.hs hd)))
  have hk : 1 ≤ k+m*b^2 := h.hk.trans (Nat.le_add_right _ _)
  rw [Nat.mul_add (k+m*b^2),Nat.mul_one,Nat.mul_add (k+m*b^2),
    Nat.mul_add (k+m*b^2) R,Nat.mul_left_comm (k+m*b^2) 4]
  unfold Clock.top ClockLift.Active.offset ClockLift.Cell.head ClockLift.carry ClockLift.pre Fan.body
  omega

theorem padded_room (hT : Idle.input b c ≤ N) (hN : N+N ≤ b^2*deviceFee R) (hb : 2 ≤ b) :
    padding b c N ≤ b^2 * deviceFee (20*R) := by
  have hn : 1 ≤ N := by
    have ht : 0 < Idle.input b c := by
      unfold Idle.input Binary.Order.outSize Binary.result
      rw [Binary.Order.letters_width]
      have hx : 0 < b := by omega
      exact Nat.add_pos_left (by unfold Binary.Order.tensorCount; positivity) _
    exact ht.trans_le hT
  have h : padding b c N ≤ 20*(N+N) := by
    unfold padding adapted Idle.bytes flatWidth scratchSize
    rw [Idle.cost]
    omega
  refine h.trans ((Nat.mul_le_mul_left _ hN).trans ?_)
  rw [Nat.mul_left_comm 20 (b^2),deviceFee,deviceFee,mul_pow]
  exact Nat.mul_le_mul_left _ (by ring_nf;omega)

theorem Sizes.bank (h : Sizes m k p b q c a R)
    (hT : Idle.input b c ≤ N) (hN : N+N ≤ b^2*deviceFee R) :
    Connect.bank k m p (b^2) (Basis.depth m k b q c N) ≤ (k+m*b^2)*spaceFee (20*R) := by
  have hR : R ≤ 20*R := by omega
  have hh : 2*2^0 ≤ b := by simpa using h.hb
  exact Vacua.Print.space_bound h.hk h.hm hh h.hq (h.ha.trans hR) (h.hp.trans hR)
    (h.margin.trans hR) h.hc (h.ht.trans hR) (padded_room hT hN h.hb)

def roomFee {X : Type} [CommSemiring X] (R : X) :=
  2*(R+1)+((R+2*Feed.toll R)+(R+((R+R+4*(R+R)+1)+spaceFee (20*R))))

theorem room_bound (h : Sizes m k p b q c a R) (hn : n ≤ m)
    (hT : Idle.input b c ≤ N) (hN : N+N ≤ b^2*deviceFee R) :
    Basis.total n m k p b q c a N ≤ (k+m*b^2)*roomFee R := by
  have hm : m ≤ k+m*b^2 := (Nat.le_add_right _ _).trans h.volume
  unfold roomFee
  rw [Nat.mul_add (k+m*b^2) (2*(R+1)),Nat.mul_add (k+m*b^2) (R+2*Feed.toll R),
      Nat.mul_add (k+m*b^2) R ((R+R+4*(R+R)+1)+spaceFee (20*R)),
      Nat.mul_add (k+m*b^2) (R+R+4*(R+R)+1)]
  exact Nat.add_le_add h.letters (Nat.add_le_add (feed_width h)
    (Nat.add_le_add (Nat.mul_le_mul hm h.hw) (Nat.add_le_add (h.front hn) (h.bank hT hN))))

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Price
section

/-! Physical price of the idle detector, reset and deployed tensor device. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Dispatch.Coordinate.Inline.Rates (sorter lookup scan)
variable {L : ℕ}

theorem room_eval (V : Polynomial ℕ) (L : ℕ) :
    (roomFee V).eval L = roomFee (V.eval L) := by
  simp only [roomFee,Feed.toll,sorter,lookup,Dispatch.Coordinate.Inline.Rates.scan,
    eval_add,eval_mul,eval_one,eval_ofNat,eval_pow,Vacua.Print.spaceFee_eval]

def ordinary (R : Polynomial ℕ) := Clock.ledger.comp R + flatFee R

theorem ordinary_eval (V : Polynomial ℕ) (L : ℕ) :
    (ordinary V).eval L = Clock.ledger.eval (V.eval L) + flatFee (V.eval L) := by
  simp only [ordinary,flatFee,eval_add,eval_mul,eval_pow,eval_ofNat,eval_comp]

def priceRule {X : Type} [CommSemiring X] (B R : X) :=
  Clock.allowance R + 900*(64000000000000*B^3*R^3)

theorem price_eval (B V : Polynomial ℕ) (L : ℕ) :
    (priceRule B V).eval L = priceRule (B.eval L) (V.eval L) := by
  simp only [priceRule,Clock.allowance,eval_add,eval_mul,eval_pow,eval_ofNat,eval_one]

theorem price_device (h : Sizes m k p b q c a R)
    (hT : Idle.input b c ≤ N) (T : Circuit N) :
    (branch hT T).length ≤ b^2*Clock.allowance R + 900*T.length := by
  apply (Echo.Local.trigger_bound _).2.trans
  refine (Nat.mul_le_mul_left 30 (Idle.silent_length hT T).2).trans ?_
  refine le_trans ?_ (Nat.add_le_add_right (Clock.ticket h.hb h.index h.ht) (900*T.length))
  exact le_of_eq (by ring)

def target (hb : 2 ≤ b) (c : ℕ) :=
  branch (Deploy.room hb c) (Deploy.table hb c)

theorem priced (h : Sizes m k p b q c a R) (hw : b ≤ 2^c) :
    Priced (PulseSlot.Visit.parts (target h.hb c) b 0) (priceRule b R) := by
  have hc : c ≤ R := by have ht := h.ht; unfold ticks at ht; omega
  have hf := Deploy.Bill.bill h.hb h.hc hw
  have hv := (Nat.le_add_right _ _).trans hf
  have hu := hv.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 3))
  apply PulseSlot.Visit.parts_priced
  rw [pow_zero,one_mul]
  refine (price_device h (Deploy.room h.hb c) (Deploy.table h.hb c)).trans ?_
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 900 hu) _).trans_eq
    (by unfold priceRule; ring)

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Sizes
section

/-! The address polynomial covers all concrete row and Gaussian registers for the binary request. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

def localDepth (A a : ℝ) := Polynomial.C (PulseAddress.slope (Tape.inner A) a) * Polynomial.X

def address (A a : ℝ) (P : Polynomial ℕ) :=
  let D := localDepth A a
  2 * registerRule A a + (8*D + 4*P.comp D + 6)

theorem eval_address (A a : ℝ) (P : Polynomial ℕ) (z : ℕ) :
    (address A a P).eval (Fan.Request.level z) =
      2 * (4*(Vacua.Print.addressDepth A a z + 1)) +
        (8*depth A a z + 4*P.eval (depth A a z) + 6) := by
  simp only [address,localDepth,eval_mul,eval_add,eval_X,eval_C,eval_comp,eval_ofNat,
    Vacua.Print.register_eval]
  rfl

theorem band (c a : ℕ) : occupiedWidth c a = 8*c+4*a := by
  unfold occupiedWidth grid extra Dispatch.Coordinate.dim Dispatch.Coordinate.block
  ring

theorem actual_sizes (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a₀)
    (hL : 240 ≤ Fan.Request.level z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hZ : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    let R := (address A a₀ P).eval (Fan.Request.level z)
    let c := depth A a₀ z
    Sizes (slots z) (Fan.Request.limit z) (Fan.Request.exponent z) (capacity z) (ClockLift.Request.rounds z) c (T c) R ∧
      (Z c).length ≤ R ∧ capacity z ≤ 2^c := by
  intro R c
  have hv := Vacua.Print.magnitude hA ha hL hD hK
  obtain ⟨h,hp,hw,ht,_⟩ := Vacua.Print.addresses_le hA ha hL hD hK
  have he := Vacua.Print.bit_sum z
  have hc₀ : 2 ≤ c := (by omega : 2 ≤ Fan.Request.level z).trans (Vacua.Print.precision_level A a₀ z)
  have hz := hZ c hc₀
  have hk : 1 ≤ Fan.Request.limit z := by unfold Fan.Request.limit; exact Nat.succ_pos _
  refine ⟨⟨Fan.Request.slots_pos z,hk,ClockLift.Device.cap z,ClockLift.Request.rounds_pos z,
    Nat.le_of_succ_le hc₀,?_,?_,?_,?_,?_⟩,?_,hv.2⟩ <;>
    simp only [R,c,eval_address,band,span,Fan.Request.exponent] at * <;> omega

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Summary
section

/-! Joint certificate for the physical list and all charges at its actual width. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

def Summary (F : Circuit N) (U : Circuit M) (b n k L : ℕ)
    (X E S B D : Polynomial ℕ) : Prop :=
  M ≤ k*X.eval L ∧ b ≤ B.eval L ∧
  Priced (PulseSlot.Visit.parts F b 0) (D.eval L) ∧
  squares (List.replicate n b) ≤ k*S.eval L ∧
  Recorded F U b n (k*E.eval L)

def recur (V Y Q : Polynomial ℕ) := Y * (V*Q)
def plain (V Y R : Polynomial ℕ) := Y * (V*ordinary R)
def widthRule (V R : Polynomial ℕ) := V * roomFee R

theorem gross {V Y : Polynomial ℕ} (R : Polynomial ℕ)
    (hn : n ≤ Y.eval L) (hV : k+m*b^2 ≤ k*V.eval L) :
    n*((k+m*b^2)*(Clock.ledger.eval (R.eval L) + flatFee (R.eval L))) ≤
      k*(plain V Y R).eval L ∧
    (k+m*b^2)*roomFee (R.eval L) ≤ k*(widthRule V R).eval L := by
  rw [plain,eval_mul,eval_mul,ordinary_eval,widthRule,eval_mul,room_eval]
  constructor
  · refine (Nat.mul_le_mul hn (Nat.mul_le_mul_right _ hV)).trans_eq ?_
    ring
  exact (Nat.mul_le_mul_right _ hV).trans_eq (Nat.mul_assoc _ _ _)

theorem weights {V Y Q : Polynomial ℕ}
    (hn : n ≤ Y.eval L) (hV : k+m*b^2 ≤ k*V.eval L) (hq : q = Q.eval L) :
    squares (List.replicate (n*(m*q)) b) ≤ k*(recur V Y Q).eval L := by
  rw [PulseSlot.Visit.parts_weight,recur,eval_mul,eval_mul,← hq]
  have hw : m*b^2 ≤ V.eval L*k :=
    ((Nat.le_add_left _ _).trans hV).trans_eq (Nat.mul_comm _ _)
  exact ClockLift.Series.bill_calc hn hw q

theorem report {Y V X Q R : Polynomial ℕ}
    (h : Sizes m k p b q c a (R.eval L))
    (ht : n ≤ m) (hn : n ≤ Y.eval L) (hV : k+m*b^2 ≤ k*V.eval L)
    (hq : q = Q.eval L) (hb : b = X.eval L)
    (hw : b ≤ 2^c) (y : ℕ → PulseChoice)
    (C : Circuit (2*c+a)) (hC : C.length ≤ R.eval L) :
    Summary (target h.hb c) (series k p b q c a y C h.hm n (Deploy.room h.hb c)
      (Deploy.table h.hb c)) b (n*(m*q)) k L (widthRule V R)
      (plain V Y R) (recur V Y Q) X (priceRule X R) := by
  have hc : c ≤ R.eval L := by have ht' := h.ht; unfold ticks at ht'; omega
  have hv := gross R hn hV
  have hs := room_bound h ht (Deploy.room h.hb c) (Vacua.Print.device_cost h.hb h.hc hw hc)
  refine ⟨hs.trans hv.2,hb.le,?_,weights hn hV hq,?_⟩
  · rw [price_eval,← hb]
    exact priced h hw
  exact weaken (series_receipt h n (Deploy.room h.hb c) (Deploy.table h.hb c) y C hC) hv.1

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Series
section

/-! Fees for the printed sparse series on the entire low-occupancy interval. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

def pulses : Polynomial ℕ := Polynomial.X^countPower
def scaleTerm (d : ℕ) := (2:Polynomial ℕ)*Polynomial.X^d
abbrev groupScale := scaleTerm (HaarFinalParam.degree countPower)

theorem scale_eval (d L : ℕ) : (scaleTerm d).eval L = 2 * L ^ d := by
  rw [scaleTerm,eval_mul,eval_ofNat,eval_pow,eval_X]

theorem sparse_count (hL : 240 ≤ Fan.Request.level z) :
    sparseCount z ≤ pulses.eval (Fan.Request.level z) := by
  have ht := (PaddedPhysical.schedule_budget hL false 0).1
  rw [PulseAddress.count] at ht
  rw [pulses,eval_pow,eval_X]
  exact ht

theorem sparse_capacity (hz : Fan.Request.limit z < 2 ^ Fan.Request.exponent z) :
    capacity z = groupScale.eval (Fan.Request.level z) := by
  have ht : Fan.Request.rank z = 1 := Moments.sparse_group_size hz.le
  rw [ClockLift.Request.capacity,HaarTail.capacity,ht,mul_one,groupScale,scale_eval]

theorem sparse_rounds (z : ℕ) :
    ClockLift.Request.rounds z = groupScale.eval (Fan.Request.level z) := by
  rw [groupScale,scale_eval]
  rfl

def calls (z : ℕ) := sparseCount z * (slots z * ClockLift.Request.rounds z)

def box (A a : ℝ) (z : ℕ) := target (cap z) (depth A a z)

theorem series_summary (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a₀)
    (hL : 240 ≤ Fan.Request.level z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hs : Fan.Request.limit z < 2 ^ Fan.Request.exponent z)
    (hZ : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    let R := address A a₀ P
    Summary (box A a₀ z) (sparseSeries A a₀ T Z z) (capacity z) (calls z)
      (Fan.Request.limit z) (Fan.Request.level z)
      (widthRule volumeRule R) (plain volumeRule pulses R)
      (recur volumeRule pulses groupScale) groupScale (priceRule groupScale R) := by
  intro R
  obtain ⟨h,hc,hw⟩ := actual_sizes hA ha hL hD hK hZ
  have hn : sparseCount z ≤ slots z := by
    rw [sparse_slots hs]
    exact Nat.le_mul_of_pos_right _ (by unfold Fan.Request.limit; exact Nat.succ_pos _)
  unfold box sparseSeries Query.Wire.sparseWidth ClockLift.Device.gates ClockLift.Device.tapeWidth calls
  with_reducible exact (report h hn (sparse_count hL) (Vacua.Print.volume_bound hL)
    (sparse_rounds z) (sparse_capacity hs) hw (sparseChoice z) _ hc)

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Pulse Slot Wire Sparse Exchange
section

/-! An exchange of disjoint equal-length windows transports exactly the values certified by Writes. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation SmallUniform EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open HaarDynamics (PulseChoice)
open scoped Classical Real
variable {n m k p b c q a j : ℕ} {d w s t r l g e : ℕ}

open OriginalAlphabet.ClockLift
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet.Port (span)
open NandCompiler (ket zeros join)
open Control (flat place pack)
open ShuffleLift (slot slot_ket)
open PulseCompact (beside)
open OriginalAlphabet.Retained
variable {T M H O Z : ℕ → ℕ} {A C a₁ : ℝ} {dual : Bool} {z : ℕ}
variable {G : ∀ c, Circuit (2*c + T c)}

open Interlock (Writes patch takeWord)
open Control (pack_left pack_right)
variable {f : Bits r → Bits n} {g₀ : Bits r → Bits w}

theorem sparseExchange_val (ht : t+r ≤ s) (hs : s+r ≤ n) (i : Fin n) :
    (sparseExchange n s t r i).val = Interlock.address s t r i.val := by
  rw [sparseExchange,dif_pos (And.intro ht hs)]
  rfl

theorem sparseExchange_pair (ht : t+r ≤ s) (hs : s+r ≤ n)
    (U : Bits r → Bits r → Bits n) (hf : ∀ y, Writes t (fun x => U x y))
    (hg : ∀ x, Writes s (U x)) (x y : Bits r) (i : Fin n) :
    U x y (sparseExchange n s t r i) = U y x i := by
  let j := sparseExchange n s t r i
  have hj : j.val = Interlock.address s t r i.val := sparseExchange_val ht hs i
  by_cases h₁ : t ≤ i.val ∧ i.val < t+r
  · let a : Fin r := ⟨i.val-t,by omega⟩
    have ea : i.val = t+a.val := by dsimp only [a]; omega
    have ej : j.val = s+a.val := by rw [hj,ea,Interlock.moved ht]
    exact ((hg x).1 y j a ej).trans ((hf x).1 y i a ea).symm
  by_cases h₂ : s ≤ i.val ∧ i.val < s+r
  · let a : Fin r := ⟨i.val-s,by omega⟩
    have ea : i.val = s+a.val := by dsimp only [a]; omega
    have ej : j.val = t+a.val := by rw [hj,ea,Interlock.sent ht]
    exact ((hf y).1 x j a ej).trans ((hg y).1 x i a ea).symm
  have e : j = i := Fin.ext (by rw [hj]; unfold Interlock.address; split_ifs <;> omega)
  change U x y j = U y x i
  rw [e]
  exact ((hf y).2 x y i (by omega)).trans ((hg y).2 y x i (by omega))

theorem sparsePack_trans (e : Layout n k m) (p : Equiv.Perm (Fin n)) (u : Bits m)
    (v : Bits k) (i : Fin n) : pack (e.trans p) u v (p i) = pack e u v i := by
  obtain ⟨i,rfl⟩ := e.surjective i
  change pack (e.trans p) u v (e.trans p i) = _
  cases i with
  | inl i => rw [pack_left,pack_left]
  | inr i => rw [pack_right,pack_right]

theorem sparseJoin_pack (ht : t+r ≤ n) (hs : s+r ≤ w) (hf : Writes t f) (hg : Writes s g₀)
    (x y : Bits r) (v : Bits d) :
    pack (sparseJoin d n w t s r) (f y) (join v (g₀ x)) = join (join v (f x)) (g₀ y) := by
  funext i
  let p := sparseExchange (d+n+w) (d+n+s) (d+t) r
  obtain ⟨i,rfl⟩ := p.surjective i
  unfold sparseJoin
  rw [sparsePack_trans,ActiveKeys.append_pack]
  exact (sparseExchange_pair (s:=d+n+s) (t:=d+t) (by omega) (by omega)
    (fun x y => join (join v (f x)) (g₀ y))
    (fun y => (hf.prepend v).append (by omega) (g₀ y))
    (fun x => hg.prepend (join v (f x))) x y i).symm

theorem sparseJoin_slot (ht : t+r ≤ n) (hs : s+r ≤ w) (hf : Writes t f) (hg : Writes s g₀)
    (x y : Bits r) (v : Space d) :
    slot (sparseJoin d n w t s r) (f y) (slot (flat d w) (g₀ x) v) =
      slot (flat (d+n) w) (g₀ y) (slot (flat d n) (f x) v) := by
  rw [← NandCompiler.expand v]
  simp only [map_sum,map_smul,slot_ket]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun u => v i • ket u) (sparseJoin_pack ht hs hf hg x y i)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Sparse Fees Segment
section

/-! Combining every subdivision prints and charges the same physical sparse steps, including their adjoints. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

theorem Summary.iterate (h : Summary F U b n k L X E S B D)
    (hj : j ≤ P.eval L) :
    Summary F ((List.replicate j U).flatten) b (j*n) k L X (P*E) (P*S) B D := by
  obtain ⟨hx,hb,hd,hs,he⟩ := h
  refine ⟨hx,hb,hd,?_,weaken (repeat_record he j) ?_⟩
  · rw [PulseSlot.Visit.parts_weight] at hs ⊢
    rw [Nat.mul_assoc,eval_mul,Nat.mul_left_comm k]
    exact Nat.mul_le_mul hj hs
  rw [eval_mul,Nat.mul_left_comm k]
  exact Nat.mul_le_mul_right _ hj

theorem Summary.wrap (h : Summary F U b n k L X E S B D)
    (V W : Circuit M) (hw : V.length + W.length ≤ k * P.eval L) :
    Summary F (V ++ U ++ W) b n k L X (E+P) S B D := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,weaken (surround h.2.2.2.2 V W) ?_⟩
  rw [eval_add,Nat.mul_add]
  omega

def cycles (A a : ℝ) : Polynomial ℕ :=
  Polynomial.X^ClockLift.Series.exponent A a

theorem cycle_eval (A a : ℝ) (z : ℕ) :
    sparseRepeats A a z = (cycles A a).eval (Fan.Request.level z) := by
  rw [cycles,eval_pow,eval_X]
  rfl

def visits (A a : ℝ) (z : ℕ) := sparseRepeats A a z * calls z

theorem segment_summary (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a₀)
    (hL : 240 ≤ Fan.Request.level z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hs : Fan.Request.limit z < 2 ^ Fan.Request.exponent z)
    (hZ : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    let R := address A a₀ P
    Summary (box A a₀ z) (sparseSegment A a₀ T Z z) (capacity z) (visits A a₀ z)
      (Fan.Request.limit z) (Fan.Request.level z)
      (widthRule volumeRule R) (cycles A a₀ * plain volumeRule pulses R)
      (cycles A a₀ * recur volumeRule pulses groupScale) groupScale (priceRule groupScale R) := by
  exact Summary.iterate (series_summary hA ha hL hD hK hs hZ) (cycle_eval A a₀ z).le

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Pulse Slot Sparse Cap Seed Price
section

/-! Costs of the shared walk and its inverse, including the actual mask and seed registers. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation Control
open NandCompiler (zeros join)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters uniform_flat)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open Fan.Request (limit level exponent dim)
open HaarFinalParam (bits cut power)
open PaddedPhysical (countPower)
open HaarLoops (States)
open RationalPair (library)
open Vacua.Print (walk)
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary (suffix_fast)
open scoped Classical
variable {k l z : ℕ} {A C a : ℝ} {dual : Bool} {T : ℕ → ℕ}

attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.input
  Fan.Request.limit Fan.Request.slots Fan.Request.depth

theorem seedCap_length (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) (T : ℕ → ℕ) (z : ℕ) :
    let N := VacuumGrid.seedSize (Fan.Request.level z) (Fan.Request.dim z) a
    (seedCap A C a dual ha T z).length = N+(Fan.Request.limit z+Fan.Request.limit z)*(23*N) := by
  intro N
  unfold seedCap seedCore Prepare.loader
  erw [place_length, Prepare.keep_count, Prepare.design_length]
  unfold N VacuumGrid.seedSize
  rw [seed_bits z]

theorem seedMemory_size (a : ℝ) (z : ℕ) :
    seedMemory a z = 2*VacuumGrid.seedSize (Fan.Request.level z) (Fan.Request.dim z) a := by
  rw [seedMemory,Prepare.effort,two_mul]
  unfold VacuumGrid.seedSize
  rw [seed_bits z]

theorem seedCap_budget (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) (T : ℕ → ℕ) (z : ℕ)
    (hL : 240 ≤ Fan.Request.level z) (hu : (power countPower:ℝ) ≤ a)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z)) :
    sparseData z + seedMemory a z +
      (seedCap A C a dual ha T z).length + (dagger (seedCap A C a dual ha T z)).length ≤
    Fan.Request.limit z * (Vacua.Print.samplerRule a).eval (Fan.Request.level z) := by
  have hb := Vacua.Print.word_bound hL hu hd
  rw [seed_bits z] at hb
  rw [dagger_cost,seedCap_length,seedMemory_size,Vacua.Print.samplerRule_eval]
  exact Vacua.Print.tally (p:=Fan.Request.exponent z) (w:=0)
    (by unfold Fan.Request.limit; exact Nat.succ_pos _) hb (Vacua.Print.seed_budget hL hu hd)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Sparse Index
section

/-! A binary printer computes both sides of the physical exchange, including totalized out-of-range requests. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation SmallUniform EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open HaarDynamics (PulseChoice)
open scoped Classical Real
variable {n m k p b c q a j : ℕ} {d w s t r l g e : ℕ}

open OriginalAlphabet.ClockLift
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet.Port (span)
open NandCompiler (ket zeros join)
open Control (flat place pack)
open ShuffleLift (slot slot_ket)
open PulseCompact (beside)
open OriginalAlphabet.Retained
variable {T M H O Z : ℕ → ℕ} {A C a₁ : ℝ} {dual : Bool} {z : ℕ}
variable {G : ∀ c, Circuit (2*c + T c)}

open EffectiveLibraryBinary (nat_le nat_lt)
variable {D E W B S R X : ℕ → ℕ}

def sparseIndex (d e w t s r i : ℕ) : ℕ :=
  let j := if i < d then i else e+i
  if d+t+r ≤ d+e+s then
    if d+e+s+r ≤ d+e+w then Interlock.address (d+e+s) (d+t) r j else j
  else j

theorem sparseIndex_val (d e w t s r : ℕ) (i : Fin (d+w)) :
    sparseIndex d e w t s r i.val = (sparseJoin d e w t s r (.inl i)).val := by
  have h : ActiveKeys.Inserts d (flat d e) := by
    refine ⟨le_rfl,rfl,fun j => ?_⟩
    rw [if_pos j.isLt]
    rfl
  have hi := ((h.extend w).2.2 i).symm
  dsimp only [sparseIndex,sparseJoin,Equiv.trans_apply]
  rw [hi]
  by_cases he : d+t+r ≤ d+e+s ∧ d+e+s+r ≤ d+e+w
  · rw [if_pos he.1,if_pos he.2,sparseExchange_val he.1 he.2]
  rw [sparseExchange,dif_neg he]
  split_ifs <;> first | rfl | omega

theorem sparseIndex_fast (hd : Fast D) (he : Fast E) (hw : Fast W) (ht : Fast X)
    (hs : Fast S) (hr : Fast R) :
    Fast (fun q : ℕ × ℕ =>
      sparseIndex (D q.1) (E q.1) (W q.1) (X q.1) (S q.1) (R q.1) q.2) := by
  have h := fast_id (α:=ℕ × ℕ)
  have hj := A2TM.choose (nat_lt.comp (h.snd.pair (hd.comp h.fst))) h.snd
    (fadd (he.comp h.fst) h.snd)
  have hs₀ := fadd (fadd hd he) hs
  have ht₀ := fadd hd ht
  have hw₀ := fadd (fadd hd he) hw
  have hv := (Interlock.cross_fast hs₀ ht₀ hr).comp (h.fst.pair hj)
  have h₁ := (nat_le.comp ((fadd ht₀ hr).pair hs₀)).comp h.fst
  have h₂ := (nat_le.comp ((fadd hs₀ hr).pair hw₀)).comp h.fst
  have hh := A2TM.choose h₁ (A2TM.choose h₂ hv hj) hj
  simpa only [Bool.decide_eq_true,sparseIndex] using hh

theorem sparseJoin_uniform (hd : Fast D) (he : Fast E) (hw : Fast W) (ht : Fast X)
    (hs : Fast S) (hr : Fast R)
    {V : ∀ z, Circuit (D z + W z)} (hv : Uniform parameters _ V) :
    Uniform parameters (fun z => D z + E z + W z)
      (fun z => place (sparseJoin (D z) (E z) (W z) (X z) (S z) (R z)) (V z)) :=
  Rewire.uniform hv (fun z => sparseJoin (D z) (E z) (W z) (X z) (S z) (R z))
    id (SmallUniform.binary_k _) _ (fadd (fadd hd he) hw) (fun _ => rfl)
    (fun z => sparseIndex (D z) (E z) (W z) (X z) (S z) (R z))
    (sparseIndex_fast hd he hw ht hs hr) (fun _ i => sparseIndex_val _ _ _ _ _ _ i)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Sparse Dock
section

/-! The selected clock block is put on the free wires while all spectators and the other commands are retained. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation SmallUniform EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open HaarDynamics (PulseChoice)
open scoped Classical Real
variable {n m k p b c q a j : ℕ} {d w s t r l g e : ℕ}

open OriginalAlphabet.ClockLift
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet.Port (span)
open NandCompiler (ket zeros join)
open Control (flat place pack)
open ShuffleLift (slot slot_ket)
open PulseCompact (beside)
open OriginalAlphabet.Retained
variable {T M H O Z : ℕ → ℕ} {A C a₁ : ℝ} {dual : Bool} {z : ℕ}
variable {G : ∀ c, Circuit (2*c + T c)}

open Interlock.Packet (ClockInput Times)
open Interlock (Writes patch takeWord)
open Basis.SparseBoundary (residue free free_writes clock_room free_zero slot_side zero_slot)
variable {θ : Times A C a₁ dual (Fan.Request.input z)}
variable {Q : Tape.Loader A C a₁ dual}

theorem sparseJoin_commute (ht : t+r ≤ n) (hs : s+r ≤ w)
    {F : Bits r → Bits w} (hf : Writes s F) (hz : F (zeros r) = zeros w)
    (v : Bits n) (u : Bits m) (p : Bits k) (x : Space d) :
    slot (sparseJoin d (m+(k+n)) w (m+(k+t)) s r)
      (join u (join p (patch t v (zeros r))))
      (slot (flat d w) (F (takeWord ht v)) x) =
      Model.clean _ w (slot (flat d (m+(k+n))) (join u (join p v)) x) := by
  have h := sparseJoin_slot (by omega : m+(k+t)+r ≤ m+(k+n)) hs
    (((Interlock.read_patch (t:=t) (r:=r) v).prepend p).prepend u)
    hf (takeWord ht v) (zeros r) x
  rw [Interlock.patch_take ht,hz,zero_slot] at h
  exact h

theorem sparseClock_bound (A a : ℝ) (T : ℕ → ℕ) (z : ℕ) :
    sparseClock A a T z + sparseBlock A a z ≤ sparseResidue A a T z :=
  clock_room (sparseCount z) (Fan.Request.slots z) (Fan.Request.limit z)
    (Fan.Request.exponent z) (Fan.Request.depth A a z) ((ClockLift.Request.capacity z)^2)
    (Basis.depth (Fan.Request.slots z) (Fan.Request.limit z) (ClockLift.Request.capacity z)
      (ClockLift.Request.rounds z) (Fan.Request.depth A a z) (Device.tapeWidth A a z))
    (occupiedWidth (Fan.Request.depth A a z) (T (Fan.Request.depth A a z)))

def sparseKept (θ : Times A C a₁ dual (Fan.Request.input z)) (u : Bits (M z))
    (t : ClockInput A C (Fan.Request.input z)) (h : sparseDigit A C z)
    (o : sparseOuter A a₁ dual z) : Bits (sparsePort A C a₁ dual M z) :=
  join u (join (ActiveKeys.clockLoaded A C a₁ dual (Fan.Request.input z) t θ)
    (patch (sparseBase A a₁ dual z h.val o.val)
      (Port.snapshot A C a₁ dual (Fan.Request.input z) t θ) (zeros (sparseBlock A a₁ z))))

theorem sparseDock (T : ℕ → ℕ) (θ : Times A C a₁ dual (Fan.Request.input z))
    (u : Bits (M z)) (t : ClockInput A C (Fan.Request.input z))
    (h : sparseDigit A C z) (o : sparseOuter A a₁ dual z) (x : Space (sparseData z)) :
    slot (sparseLayout A C a₁ dual M T z h.val o.val) (sparseKept (M:=M) θ u t h o)
      (sparseState A a₁ T z (sparseBank θ t h o) x) =
    Model.clean _ (sparseResidue A a₁ T z) (slot (flat _ (sparsePort A C a₁ dual M z))
      (join u (join (ActiveKeys.clockLoaded A C a₁ dual (Fan.Request.input z) t θ)
        (Port.snapshot A C a₁ dual (Fan.Request.input z) t θ))) x) := by
  let j := Basis.depth (Fan.Request.slots z) (Fan.Request.limit z) (ClockLift.Request.capacity z)
    (ClockLift.Request.rounds z) (Fan.Request.depth A a₁ z) (Device.tapeWidth A a₁ z)
  let l := occupiedWidth (Fan.Request.depth A a₁ z) (T (Fan.Request.depth A a₁ z))
  have hw := free_writes (sparseCount z) (Fan.Request.slots z) (Fan.Request.limit z)
    (Fan.Request.exponent z) (Fan.Request.depth A a₁ z) ((ClockLift.Request.capacity z)^2) j l
  have hz := free_zero (sparseCount z) (Fan.Request.slots z) (Fan.Request.limit z)
    (Fan.Request.exponent z) (Fan.Request.depth A a₁ z) ((ClockLift.Request.capacity z)^2) j l
  have hv := sparseJoin_commute (sparseBase_bound h o) (sparseClock_bound A a₁ T z) hw hz
    (Port.snapshot A C a₁ dual (Fan.Request.input z) t θ) u
    (ActiveKeys.clockLoaded A C a₁ dual (Fan.Request.input z) t θ) x
  unfold sparseLayout sparseKept sparseState sparseBank Basis.SparseBoundary.arm sparsePort
  simp only [sparseData,sparseResidue,sparseClock,sparseBlock,sparseWidth,Fan.Request.prefixSize,
    Port.size,Basis.total,Basis.width,Basis.SparseBoundary.residue,j,l] at hv ⊢
  exact hv

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Sparse Fees Certificate
section

/-! A single binary printer and a single set of polynomials for every sparse request and every recursive invocation. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

def Report (F : Circuit N) (U : Circuit M) (b n k L m : ℕ)
    (X E S B D : Polynomial ℕ) : Prop :=
    let lib := PulseSlot.Visit.parts F b 0
    let l := List.replicate n b
    M ≤ k*X.eval L ∧ b ≤ B.eval L ∧ m*b ≤ max m k*B.eval L ∧
    Priced lib (D.eval L) ∧ squares l ≤ k*S.eval L ∧
    Trace F U n ∧ Trace (dagger F) (dagger U) n ∧
    ∃ g ≤ k*E.eval L, Billed lib U g l ∧ Billed lib (dagger U) g l ∧
      U.length = g+n*F.length ∧ (dagger U).length = g+n*(dagger F).length ∧
      U.length ≤ k*(E + S*D).eval L

theorem Summary.finish (h : Summary F U b n k L X E S B D) (m : ℕ) :
    Report F U b n k L m X E S B D := by
  obtain ⟨hx,hb,hd,hs,ht,hi,g,hg,hv,hw,h₁,h₂⟩ := h
  refine ⟨hx,hb,Nat.mul_le_mul (le_max_left _ _) hb,hd,hs,ht,hi,g,hg,h₁,h₂,hv,hw,?_⟩
  rw [eval_add,eval_mul,Nat.mul_add,← Nat.mul_assoc]
  exact (QueryPhysical.priced hd h₁).trans (Nat.add_le_add hg (Nat.mul_le_mul_right _ hs))

theorem certify {W : ℕ → ℕ} {U : ∀ z, Circuit (W z)}
    (hW : Fast W ∧ Uniform parameters W U ∧ Uniform parameters W (fun z => dagger (U z)))
    (h : ∀ z, 240 ≤ Fan.Request.level z →
      (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z) →
      (Fan.Request.limit z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z) →
      Fan.Request.limit z < 2 ^ Fan.Request.exponent z →
      Summary (box A a₀ z) (U z) (capacity z) (visits A a₀ z) (Fan.Request.limit z)
        (Fan.Request.level z) X E S B D) :
    ∃ X E S B D : Polynomial ℕ,
      Fast W ∧ Uniform parameters W U ∧ Uniform parameters W (fun z => dagger (U z)) ∧
      ∀ z, 240 ≤ Fan.Request.level z →
      (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z) →
      (Fan.Request.limit z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z) →
      Fan.Request.limit z < 2 ^ Fan.Request.exponent z →
      Report (box A a₀ z) (U z) (capacity z) (visits A a₀ z) (Fan.Request.limit z)
        (Fan.Request.level z) (Fan.Request.dim z) X E S B D := by
  refine ⟨X,E,S,B,D,hW.1,hW.2.1,hW.2.2,?_⟩
  intro z hL hD hK hs
  exact Summary.finish (h z hL hD hK hs) (Fan.Request.dim z)

theorem sparse_certificate (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a₀)
    (hT : Fast T) (hu : Uniform parameters _ Z)
    (hZ : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    let U := sparseSegment A a₀ T Z
    let W := Query.Wire.sparseWidth A a₀ T
    ∃ X E S B D : Polynomial ℕ,
      Fast W ∧ Uniform parameters W U ∧ Uniform parameters W (fun z => dagger (U z)) ∧
      ∀ z, 240 ≤ Fan.Request.level z →
      (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z) →
      (Fan.Request.limit z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z) →
      Fan.Request.limit z < 2 ^ Fan.Request.exponent z →
      Report (box A a₀ z) (U z) (capacity z) (visits A a₀ z) (Fan.Request.limit z)
        (Fan.Request.level z) (Fan.Request.dim z) X E S B D := by
  with_reducible exact (certify (A:=A) (a₀:=a₀)
    (Query.Wire.sparseSegment_uniform A a₀ hT hu)
    (fun _ hL hD hK hs => segment_summary hA ha hL hD hK hs hZ))

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Pulse Slot Wire Sparse Width
section

/-! Fast geometry of the full physical sparse clock, including the command prefix and the working suffix. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation SmallUniform EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open HaarDynamics (PulseChoice)
open scoped Classical Real
variable {n m k p b c q a j : ℕ} {d w s t r l g e : ℕ}

open OriginalAlphabet.ClockLift
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet.Port (span)
open NandCompiler (ket zeros join)
open Control (flat place pack)
open ShuffleLift (slot slot_ket)
open PulseCompact (beside)
open OriginalAlphabet.Retained
variable {T M H O Z : ℕ → ℕ} {A C a₁ : ℝ} {dual : Bool} {z : ℕ}
variable {G : ∀ c, Circuit (2*c + T c)}

theorem sparseData_fast : Fast sparseData :=
  Masked.total_fast Fan.Request.limit_fast Fan.Request.exponent_small.binary (fast_const 0)

theorem sparseResidue_fast (hw : Fast (sparseWidth A a₁ T)) : Fast (sparseResidue A a₁ T) :=
  Basis.SparseBoundary.suffix_fast sparseData_fast hw

theorem sparseClock_fast (A a : ℝ) (ht : Fast T) : Fast (sparseClock A a T) := by
  have hc := Fan.Request.depth_fast A a
  exact Basis.SparseBoundary.atClock_fast Fan.Request.slots_fast Fan.Request.limit_fast
    Fan.Request.exponent_small.binary (occupiedWidth_fast hc (ht.comp hc))

theorem sparseBlock_fast (A a : ℝ) : Fast (sparseBlock A a) :=
  fmul sparseCount_fast (Fan.Request.bits_fast A a)

theorem sparseBase_fast (A a : ℝ) (dual : Bool) (hz : Fast Z) (hh : Fast H) (ho : Fast O) :
    Fast (fun i => sparseBase A a dual (Z i) (H i) (O i)) :=
  fmul (fadd (fmul hh ((ActiveKeys.outer_fast A a dual).comp hz)) ho)
    ((sparseBlock_fast A a).comp hz)

theorem sparsePort_fast (A C a : ℝ) (dual : Bool) (hm : Fast M) :
    Fast (sparsePort A C a dual M) :=
  fadd hm ((Port.size_fast A C a dual).comp Fan.Request.input_fast)

theorem sparseExtent_fast (C : ℝ) (dual : Bool) (hm : Fast M) (hw : Fast (sparseWidth A a₁ T)) :
    Fast (sparseExtent A C a₁ dual M T) :=
  fadd (fadd sparseData_fast (sparsePort_fast A C a₁ dual hm)) (sparseResidue_fast hw)

theorem sparseLayout_uniform (C : ℝ) (dual : Bool) (hm : Fast M) (ht : Fast T)
    (hw : Fast (sparseWidth A a₁ T)) (hz : Fast Z) (hh : Fast H) (ho : Fast O)
    {V : ∀ i, Circuit (sparseWidth A a₁ T (Z i))} (hv : Uniform parameters _ V) :
    Uniform parameters (fun i => sparseExtent A C a₁ dual M T (Z i))
      (fun i => place (sparseLayout A C a₁ dual M T (Z i) (H i) (O i)) (V i)) := by
  have hf := fadd (hm.comp hz) (fadd ((Fan.Request.prefix_fast A C a₁ dual).comp hz)
    (sparseBase_fast A a₁ dual hz hh ho))
  have hu := sparseJoin_uniform (V:=V) (sparseData_fast.comp hz)
    ((sparsePort_fast A C a₁ dual hm).comp hz) ((sparseResidue_fast hw).comp hz)
    hf ((sparseClock_fast A a₁ ht).comp hz) ((sparseBlock_fast A a₁).comp hz) hv
  unfold sparseExtent sparseLayout
  exact hu

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Sparse Action
section

/-! Forward and inverse errors of a physical segment after loading, using, and uncomputing the full command tape. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation SmallUniform EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open HaarDynamics (PulseChoice)
open scoped Classical Real
variable {n m k p b c q a j : ℕ} {d w s t r l g e : ℕ}

open OriginalAlphabet.ClockLift
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet.Port (span)
open NandCompiler (ket zeros join)
open Control (flat place pack)
open ShuffleLift (slot slot_ket)
open PulseCompact (beside)
open OriginalAlphabet.Retained
variable {T M H O Z : ℕ → ℕ} {A C a₁ : ℝ} {dual : Bool} {z : ℕ}
variable {G : ∀ c, Circuit (2*c + T c)}

open Interlock.Packet (ClockInput Times)
open Interlock (Writes patch takeWord)
open Basis.SparseBoundary (residue free free_writes clock_room free_zero slot_side zero_slot)
variable {θ : Times A C a₁ dual (Fan.Request.input z)}
variable {Q : Tape.Loader A C a₁ dual}

theorem sparsePrepare {U : Circuit n} (u : Bits m) (b b' : Bits n)
    (hu : run U (ket b) = ket b') (w : ℕ) (x : Space d) :
    run (place (flat _ w) (beside d (beside m U)))
      (Model.clean _ w (slot (flat d (m+n)) (join u b) x)) =
    Model.clean _ w (slot (flat d (m+n)) (join u b') x) := by
  rw [← zero_slot,← zero_slot,ShuffleLift.slot_run,
    slot_side (ActiveKeys.with_prefix u b b' U hu)]

theorem sparseArm_action (T : ℕ → ℕ) (hQ : ActiveKeys.Supplied Q z θ)
    (u : Bits (M z)) (t : ClockInput A C (Fan.Request.input z))
    (h : sparseDigit A C z) (o : sparseOuter A a₁ dual z) (x : Space (sparseData z)) :
    run (sparseArm A C a₁ dual M T Q z) (sparseInlet A C a₁ dual M T z u t x) =
      slot (sparseLayout A C a₁ dual M T z h.val o.val) (sparseKept (M:=M) θ u t h o)
        (sparseState A a₁ T z (sparseBank θ t h o) x) := by
  rw [sparseDock]
  have ht := ActiveKeys.timer_run Q (Fan.Request.input z) θ hQ t
  exact sparsePrepare u _ _ ht (sparseResidue A a₁ T z) x

theorem sparseClosure (U : Circuit n) (e : Layout n k m) (u : Bits m) (V : Circuit k)
    {x y : Space n} {x' y' : Space k}
    (hx : run U x = slot e u x') (hy : run U y = slot e u y') :
    let W := Interlock.close U (place e V)
    let δ := ‖run V x' - y'‖
    ‖run W x - y‖ = δ ∧ ‖run (dagger W) y - x‖ = δ := by
  intro W δ
  rw [Interlock.opposite]
  refine and_self_iff.mpr ?_
  unfold W Interlock.close
  rw [run_append,run_append,run_dagger,← LinearIsometryEquiv.norm_map (run U) (_-_),map_sub,
    LinearIsometryEquiv.apply_symm_apply,hx,hy,ShuffleLift.slot_run,← map_sub,LinearIsometry.norm_map]

theorem sparseClocked_action (T : ℕ → ℕ) (hQ : ActiveKeys.Supplied Q z θ)
    (u : Bits (M z)) (t : ClockInput A C (Fan.Request.input z))
    (h : sparseDigit A C z) (o : sparseOuter A a₁ dual z)
    (V : Circuit (sparseWidth A a₁ T z)) (x y : Space (sparseData z)) :
    let W := sparseClocked A C a₁ dual M T Q z h.val o.val V
    let δ := ‖run V (sparseState A a₁ T z (sparseBank θ t h o) x) -
      sparseState A a₁ T z (sparseBank θ t h o) y‖
    ‖run W (sparseInlet A C a₁ dual M T z u t x) - sparseInlet A C a₁ dual M T z u t y‖ = δ ∧
    ‖run (dagger W) (sparseInlet A C a₁ dual M T z u t y) - sparseInlet A C a₁ dual M T z u t x‖ = δ := by
  dsimp only [sparseClocked]
  have h₀ := sparseClosure _ _ _ V (sparseArm_action (M:=M) T hQ u t h o x)
    (sparseArm_action (M:=M) T hQ u t h o y)
  dsimp only at h₀
  exact h₀

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Sparse Fees Composition
section

/-! The transcript is preserved by embedding, clock uncomputation, permutations and nested loops. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

theorem Recorded.sum_bound (h : Recorded F U b n u) :
    U.length ≤ u + n*F.length := by
  obtain ⟨_,_,g,hg,hv,_⟩ := h
  exact hv.trans_le (Nat.add_le_add_right hg _)

theorem Summary.placed (h : Summary F U b n k L X E S B D)
    (e : Layout w M s) (hw : w ≤ k*W.eval L) :
    Summary F (place e U) b n k L W E S B D := by
  obtain ⟨_,hb,hd,hs,he⟩ := h
  refine ⟨hw,hb,hd,hs,record _ (.atWires e he.1) ?_⟩
  rw [place_length]
  exact he.sum_bound

theorem Summary.permuted (h : Summary F U b n k L X E S B D)
    (e : Fin M ≃ Fin w) : Summary F (relabel e U) b n k L X E S B D := by
  obtain ⟨hx,hb,hd,hs,he⟩ := h
  have hw := Fintype.card_congr e
  rw [Fintype.card_fin,Fintype.card_fin] at hw
  refine ⟨hw ▸ hx,hb,hd,hs,record _ (.permute e he.1) ?_⟩
  rw [relabel_length]
  exact he.sum_bound

theorem Summary.closed (h : Summary F U b n k L X E S B D)
    (V : Circuit M) (hv : 2*V.length ≤ k * P.eval L) :
    Summary F (Interlock.close V U) b n k L X (E+P) S B D := by
  apply h.wrap
  rwa [dagger_cost,← two_mul]

theorem Summary.under (h : Summary F U b n k L X E S B D) (e : Layout w M s)
    (V : Circuit w) (hw : w ≤ k * W.eval L) (hv : 2*V.length ≤ k * P.eval L) :
    Summary F (Interlock.close V (place e U)) b n k L W (E+P) S B D :=
  (h.placed e hw).closed V hv

theorem across {V : ℕ → ℕ → Circuit M}
    (h : ∀ i o, Summary F (V i o) b n k L X E S B D)
    (hw : j*d ≤ P.eval L) :
    Summary F ((List.range j).flatMap (fun i => (List.range d).flatMap (V i)))
      b ((j*d)*n) k L X (P*E) (P*S) B D := by
  obtain ⟨hx,hb,hd,hs,_⟩ := h 0 0
  refine ⟨hx,hb,hd,?_,?_⟩
  · rw [PulseSlot.Visit.parts_weight] at hs ⊢
    rw [Nat.mul_assoc (j*d),eval_mul,Nat.mul_left_comm k]
    exact Nat.mul_le_mul hw hs
  have hv := combine_list _ (List.range j) (fun i =>
    combine_list (V i) (List.range d) (fun o => (h i o).2.2.2.2))
  simp only [List.length_range,← Nat.mul_assoc j d] at hv
  refine weaken hv ?_
  rw [eval_mul,Nat.mul_left_comm k]
  exact Nat.mul_le_mul_right _ hw

theorem Summary.tiles (h : Summary F U b n k L X E S B D) :
    PulseSlot.Visit.budget F 0 U n (k * E.eval L) ∧
      PulseSlot.Visit.budget (dagger F) 0 (dagger U) n (k * E.eval L) := by
  obtain ⟨_,_,_,_,ht,hi,g,hg,hv,hw,_⟩ := h
  obtain ⟨r,hr,hr'⟩ := PulseSlot.Visit.of_trace ht
  obtain ⟨s,hs,hs'⟩ := PulseSlot.Visit.of_trace hi
  exact ⟨⟨r,(Nat.add_right_cancel (hr'.symm.trans hv)).trans_le hg,hr⟩,
    s,(Nat.add_right_cancel (hs'.symm.trans hw)).trans_le hg,hs⟩

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Pulse Slot Wire Sparse Machine
section

/-! Uniform output of the command loader, exact physical layout, segment, and inverse loader, including the adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation SmallUniform EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open HaarDynamics (PulseChoice)
open scoped Classical Real
variable {n m k p b c q a j : ℕ} {d w s t r l g e : ℕ}

open OriginalAlphabet.ClockLift
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet.Port (span)
open NandCompiler (ket zeros join)
open Control (flat place pack)
open ShuffleLift (slot slot_ket)
open PulseCompact (beside)
open OriginalAlphabet.Retained
variable {T M H O Z : ℕ → ℕ} {A C a₁ : ℝ} {dual : Bool} {z : ℕ}
variable {G : ∀ c, Circuit (2*c + T c)}

variable {Q : Tape.Loader A C a₁ dual}

theorem sparseArm_uniform (hm : Fast M) (hw : Fast (sparseWidth A a₁ T))
    (hQ : Uniform GridPrinter.Request.parameters _ Q) :
    Uniform parameters _ (sparseArm A C a₁ dual M T Q) := by
  have hv := Fan.Request.pull Fan.Request.input_fast (ActiveKeys.clock_uniform hQ)
  have hp := (Port.size_fast A C a₁ dual).comp Fan.Request.input_fast
  have ht := RowMove.beside_uniform sparseData_fast (sparsePort_fast A C a₁ dual hm)
    (RowMove.beside_uniform hm hp hv)
  exact SmallEraseTM.uniform_flat ht (sparseResidue A a₁ T) (sparseExtent_fast C dual hm hw)

theorem sparseClocked_uniform (hm : Fast M) (ht : Fast T) (hw : Fast (sparseWidth A a₁ T))
    (hQ : Uniform GridPrinter.Request.parameters _ Q) (hz : Fast Z) (hh : Fast H) (ho : Fast O)
    {V : ∀ i, Circuit (sparseWidth A a₁ T (Z i))} (hv : Uniform parameters _ V) :
    Uniform parameters (fun i => sparseExtent A C a₁ dual M T (Z i))
      (fun i => sparseClocked A C a₁ dual M T Q (Z i) (H i) (O i) (V i)) := by
  have ha := uniform_reindex (sparseArm_uniform hm hw hQ) hz
  have hb := sparseLayout_uniform C dual hm ht hw hz hh ho hv
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append ha hb) (TMAdjoint.uniform_dagger ha)

theorem sparseClocked_inverse_uniform (hm : Fast M) (ht : Fast T) (hw : Fast (sparseWidth A a₁ T))
    (hQ : Uniform GridPrinter.Request.parameters _ Q) (hz : Fast Z) (hh : Fast H) (ho : Fast O)
    {V : ∀ i, Circuit (sparseWidth A a₁ T (Z i))} (hv : Uniform parameters _ V) :
    Uniform parameters (fun i => sparseExtent A C a₁ dual M T (Z i))
      (fun i => dagger (sparseClocked A C a₁ dual M T Q (Z i) (H i) (O i) (V i))) :=
  TMAdjoint.uniform_dagger (sparseClocked_uniform hm ht hw hQ hz hh ho hv)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Sparse Fees Clock
section

/-! A larger clock register adds its own width once and its computation and uncomputation at every use. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total Query.Wire.sparseWidth

theorem port_arithmetic (k L m s u : ℕ) (P Q R : Polynomial ℕ)
    (hm : m ≤ k*P.eval L) (hs : s ≤ k*Q.eval L) (hu : u ≤ R.eval L) (hk : 1 ≤ k) :
    m+(s+u) ≤ k*(P+(Q+R)).eval L := by
  rw [eval_add,eval_add,Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add hm (Nat.add_le_add hs (hu.trans (Nat.le_mul_of_pos_left _ hk)))

theorem port_size (A C : ℝ) (dual : Bool)
    (ha : (power countPower:ℝ) ≤ a₀)
    (hk : (Fan.Request.input z).1 ≤ Fan.Request.limit z)
    (hl : (Fan.Request.input z).2.1 ≤ Fan.Request.limit z)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hm : M₀ z ≤ Fan.Request.limit z*P.eval (Fan.Request.level z)) :
    sparsePort A C a₀ dual M₀ z ≤
      Fan.Request.limit z*((P + (clockRule A C a₀ dual + Commands.polynomial A C a₀ dual))).eval (Fan.Request.level z) := by
  have hs := Vacua.Print.prefix_budget A C a₀ dual z hk hl hL ha hd hD
  have ht := Vacua.Print.command_budget A C a₀ dual z hL hd
  have hx : 1 ≤ Fan.Request.limit z := by unfold Fan.Request.limit; exact Nat.succ_pos _
  unfold sparsePort Port.size Port.extra
  unfold Fan.Request.prefixSize at hs
  unfold Fan.Request.count Fan.Request.depth at ht
  with_reducible exact (port_arithmetic _ _ _ _ _ P (clockRule A C a₀ dual)
    (Commands.polynomial A C a₀ dual) hm hs ht hx)

theorem memory_size (ha : (power countPower:ℝ) ≤ a₀)
    (hL : 240 ≤ Fan.Request.level z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z)) :
    memory a₀ z ≤ Fan.Request.limit z*((2:Polynomial ℕ)*seedRule a₀).eval (Fan.Request.level z) := by
  have ht := Vacua.Print.seed_budget hL ha hD
  rw [Vacua.Print.memory_size,eval_mul,eval_ofNat]
  exact (Nat.mul_le_mul_left 2 ht).trans
    (Nat.le_mul_of_pos_left _ (by unfold Fan.Request.limit;exact Nat.succ_pos _))

theorem Summary.joinPort (h : Summary F U b n k L X E S B D) (e : Layout w M s)
    (V : Circuit w) (hs : s ≤ k*W.eval L) (hv : 2*V.length ≤ k * P.eval L) :
    Summary F (Interlock.close V (place e U)) b n k L (X+W) (E+P) S B D := by
  have hn := Fintype.card_congr e
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at hn
  refine h.under e V ?_ hv
  rw [← hn,eval_add,Nat.mul_add]
  exact Nat.add_le_add h.1 hs

theorem arm_cost (A C a : ℝ) (dual : Bool) (M T : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z : ℕ) :
    (sparseArm A C a dual M T Q z).length =
      (ActiveKeys.clockCircuit A C a dual Q (Fan.Request.input z)).length := by
  erw [sparseArm,place_length,PulseCompact.beside_length,PulseCompact.beside_length]

theorem clocked (ha : (power countPower:ℝ) ≤ a₀)
    (hk : (Fan.Request.input z).1 ≤ Fan.Request.limit z)
    (hl : (Fan.Request.input z).2.1 ≤ Fan.Request.limit z)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hR : RationalPair.library.constant ≤ Fan.Request.level z)
    (ht : 80*(a₀+1)+1 ≤ Fan.Request.level z)
    (hq : Tape.Runs A C a₀ dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hm : M₀ z ≤ Fan.Request.limit z*P.eval (Fan.Request.level z))
    {V : Circuit (Query.Wire.sparseWidth A a₀ T z)}
    (h : Summary F V b n (Fan.Request.limit z) (Fan.Request.level z) X E S B D)
    (i o : ℕ) :
    Summary F (sparseClocked A C a₀ dual M₀ T Q z i o V) b n
      (Fan.Request.limit z) (Fan.Request.level z)
      (X+(P + (clockRule A C a₀ dual + Commands.polynomial A C a₀ dual))) (E+2*Commands.polynomial A C a₀ dual) S B D := by
  apply h.joinPort _ _ (port_size A C dual ha hk hl hL hd hD hm)
  rw [arm_cost]
  exact ActiveKeys.clock_price Q ha hL hd hD hk hl hR ht hq

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Boundary
section

/-! The m sentinels are set once before the repetitions and cleared once afterwards. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

theorem slots_le (hL : 240 ≤ Fan.Request.level z) :
    slots z ≤ Fan.Request.limit z * volumeRule.eval (Fan.Request.level z) := by
  have hb := ClockLift.Device.cap z
  have ht := Nat.le_mul_of_pos_right (slots z)
    (pow_pos ((by decide : 0 < 2).trans_le hb) 2)
  exact (ht.trans (Nat.le_add_left _ _)).trans (Vacua.Print.volume_bound hL)

theorem Summary.wrapped_book {i k' p' b' q' c' a' : ℕ}
    {V : Circuit (Basis.total i m k' p' b' q' c' a' w)}
    (h : Summary F V b n k L X E S B D) (hm : m ≤ k*P.eval L) :
    Summary F (wrapped i m k' p' b' q' c' a' w V) b n k L X (E+2*P) S B D := by
  apply h.closed
  rw [(Basis.SparseBoundary.initBook_length i m k' p' b' q' c' a' w).1,
    eval_mul,eval_ofNat,Nat.mul_left_comm k]
  exact Nat.mul_le_mul_left _ hm

def equipped (A a : ℝ) (T : ℕ → ℕ) (Z : ∀ c, Circuit (2*c+T c)) (z : ℕ) :
    Circuit (Query.Wire.sparseWidth A a T z) :=
  wrapped (sparseCount z) (slots z) (Fan.Request.limit z) (Fan.Request.exponent z) (capacity z)
    (ClockLift.Request.rounds z) (depth A a z) (T (depth A a z)) (ClockLift.Device.tapeWidth A a z)
    (sparseSegment A a T Z z)

theorem equipped_summary (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a₀)
    (hL : 240 ≤ Fan.Request.level z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hs : Fan.Request.limit z < 2 ^ Fan.Request.exponent z)
    (hZ : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    let R := address A a₀ P
    Summary (box A a₀ z) (equipped A a₀ T Z z) (capacity z) (visits A a₀ z)
      (Fan.Request.limit z) (Fan.Request.level z)
      (widthRule volumeRule R) (cycles A a₀ * plain volumeRule pulses R + 2*volumeRule)
      (cycles A a₀ * recur volumeRule pulses groupScale) groupScale (priceRule groupScale R) := by
  exact Summary.wrapped_book (i:=sparseCount z) (m:=slots z) (k':=Fan.Request.limit z)
    (p':=Fan.Request.exponent z) (b':=capacity z) (q':=ClockLift.Request.rounds z)
    (c':=depth A a₀ z) (a':=T (depth A a₀ z)) (w:=ClockLift.Device.tapeWidth A a₀ z)
    (V:=sparseSegment A a₀ T Z z)
    (segment_summary hA ha hL hD hK hs hZ) (slots_le hL)

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Pulse
section

/-! A clock-addressed pulse including sentinel setup, cleanup and both traversals of the timing circuit. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

theorem equipped_uniform (A a : ℝ) (hT : Fast T) (hu : Uniform parameters _ Z) :
    Uniform parameters (Query.Wire.sparseWidth A a T) (equipped A a T Z) ∧
    Uniform parameters (Query.Wire.sparseWidth A a T) (fun z => dagger (equipped A a T Z z)) := by
  obtain ⟨hw,hf,_⟩ := Query.Wire.sparseSegment_uniform A a hT hu
  exact Basis.SparseBoundary.wrapped_uniform (L:=sparseCount) (B:=capacity)
    (Q:=ClockLift.Request.rounds) (J:=ClockLift.Device.tapeWidth A a)
    (V:=sparseSegment A a T Z) Fan.Request.slots_fast Fan.Request.limit_fast
    Fan.Request.exponent_small.binary (Fan.Request.depth_fast A a)
    (hT.comp (Fan.Request.depth_fast A a)) hw hf

theorem pulse (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a₀)
    (hk : (Fan.Request.input z).1 ≤ Fan.Request.limit z)
    (hl : (Fan.Request.input z).2.1 ≤ Fan.Request.limit z)
    (hL : ActiveKeys.machineThreshold A a₀ ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hs : Fan.Request.limit z < 2 ^ Fan.Request.exponent z)
    (hq : Tape.Runs A C a₀ dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hZ : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) (i o : ℕ) :
    let R := address A a₀ P
    let Y := Commands.polynomial A C a₀ dual
    Summary (box A a₀ z)
      (sparseClocked A C a₀ dual (memory a₀) T Q z i o (equipped A a₀ T Z z))
      (capacity z) (visits A a₀ z) (Fan.Request.limit z) (Fan.Request.level z)
      (widthRule volumeRule R + (2*seedRule a₀ + (clockRule A C a₀ dual + Y)))
      (cycles A a₀ * plain volumeRule pulses R + 2*volumeRule + 2*Y)
      (cycles A a₀ * recur volumeRule pulses groupScale) groupScale (priceRule groupScale R) := by
  obtain ⟨_,hl₀,hR,ht⟩ := ActiveKeys.machine_ready hL
  with_reducible exact (clocked ha hk hl hl₀ hd hD hR ht hq
    (M₀:=memory a₀) (T:=T) (P:=2*seedRule a₀) (memory_size ha hl₀ hD)
    (equipped_summary hA ha hl₀ hD hK hs hZ) i o)

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Digital
section

/-! Signed sparse evolution on the actual occupied letters. Every subdivision uses the same clock and seed registers. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

abbrev wordWidth (z : ℕ) :=
  dataSize (Fan.Request.limit z) (Fan.Request.limit z) (digits (Fan.Request.exponent z) 0)

theorem word_room (A C a : ℝ) (dual : Bool) (M T : ℕ → ℕ) (z : ℕ) :
    wordWidth z ≤ sparseExtent A C a dual M T z := by
  have hw : wordWidth z ≤ sparseData z := by
    unfold sparseData Masked.total
    exact Nat.le_add_right _ _
  exact (hw.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

def switch (A C a : ℝ) (dual : Bool) (M T : ℕ → ℕ) (z j : ℕ) (s : Bool) :
    Circuit (sparseExtent A C a dual M T z) :=
  if s then extendCircuit (word_room A C a dual M T z)
    (PulseSlot.Variable.Physical.phase (Fan.Request.exponent z) 0 (Fan.Request.limit z) j)
  else []

def switched (A C a : ℝ) (dual : Bool) (M T : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z j : ℕ) (V : Circuit (sparseExtent A C a dual M T z)) (Z : ∀ c, Circuit (2*c+T c)) (h o : ℕ) :=
  Interlock.close (switch A C a dual M T z j (ActiveKeys.flipped dual z o))
    (Interlock.close V (sparseClocked A C a dual M T Q z h o (equipped A a T Z z)))

def digit (A C a : ℝ) (dual : Bool) (M T : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z j : ℕ) (V : Circuit (sparseExtent A C a dual M T z)) (Z : ∀ c, Circuit (2*c+T c)) (h : ℕ) :=
  (List.range (All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z)))).flatMap
    (switched A C a dual M T Q z j V Z h)

def digital (A C a : ℝ) (dual : Bool) (M T : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z j : ℕ) (V : Circuit (sparseExtent A C a dual M T z)) (Z : ∀ c, Circuit (2*c+T c)) :=
  (List.range (All.digits A C (Tape.request (Fan.Request.input z)))).flatMap
    (digit A C a dual M T Q z j V Z)

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Periods
section

/-! The outer index set, its number of visits and the parity charge for zero local bits. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

theorem period_count (A C a : ℝ) (dual : Bool) (z : ℕ) :
    frames A C a dual z * visits A a z = invocations A C a dual z := by
  unfold frames invocations
  rw [mul_assoc]
  rfl

theorem periods {V : ℕ → ℕ → Circuit M}
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z)
    (h : ∀ i o, Summary (box A a₀ z) (V i o) (capacity z) (visits A a₀ z)
      (Fan.Request.limit z) (Fan.Request.level z) X E S B D)
    (C : ℝ) (dual : Bool) :
    let x := Tape.request (Fan.Request.input z)
    let U := (List.range (All.digits A C x)).flatMap (fun i =>
      (List.range (All.outer (Tape.outer A a₀) a₀ dual x)).flatMap (V i))
    let R := tariff A C a₀ dual
    Summary (box A a₀ z) U (capacity z) (invocations A C a₀ dual z)
      (Fan.Request.limit z) (Fan.Request.level z) X (R*E) (R*S) B D := by
  have hn := (ActiveKeys.frames_le A C a₀ dual z).trans
    (ClockLift.Series.tariff_bound A C a₀ dual z hL hd)
  intro x U R
  rw [← period_count]
  exact across h hn

theorem no_local (hs : Fan.Request.limit z < 2 ^ Fan.Request.exponent z) :
    localBits z = 0 ∧ groupBits z = Fan.Request.exponent z := by
  have hn : Nat.clog 2 (Fan.Request.limit z) ≤ Fan.Request.exponent z :=
    Nat.clog_le_of_le_pow hs.le
  unfold ClockLift.Rack.groupBits ClockLift.Rack.localBits Moments.groupBits
  simp [Nat.sub_eq_zero_of_le hn]

theorem switch_cost (A C : ℝ) (dual : Bool) (M T : ℕ → ℕ) (j : ℕ) (s : Bool)
    (ha : (power countPower:ℝ) ≤ a₀)
    (hL : 240 ≤ Fan.Request.level z) (ht : 80*(a₀+1)+1 ≤ Fan.Request.level z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hs : Fan.Request.limit z < 2 ^ Fan.Request.exponent z) :
    2*(switch A C a₀ dual M T z j s).length ≤
      Fan.Request.limit z * ((2:Polynomial ℕ)*ActiveKeys.parityRule).eval (Fan.Request.level z) := by
  obtain ⟨hw,hg⟩ := no_local hs
  have hv := ActiveKeys.phase_bound z j hL ha ht hD
  rw [hg,hw] at hv
  unfold switch
  split
  · rw [extend_length,eval_mul,eval_ofNat,Nat.mul_left_comm (Fan.Request.limit z)]
    exact Nat.mul_le_mul_left 2 hv
  simp

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Design
section

/-! The occupied-register design and both sign corrections are charged at the actual outer index. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

open Query.Wire (seedMemory seedCap seedCap_budget)
open Vacua.Print (samplerRule)

def circuit (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) (T : ℕ → ℕ)
    (Z : ∀ c, Circuit (2*c+T c)) (Q : Tape.Loader A C a dual) (J : ℕ → ℕ) (z : ℕ) :=
  digital A C a dual (seedMemory a) T Q z (J z) (seedCap A C a dual ha T z) Z

theorem prep (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) (T : ℕ → ℕ) (z : ℕ)
    (hL : 240 ≤ Fan.Request.level z) (hu : (power countPower:ℝ) ≤ a)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z)) :
    seedMemory a z ≤ Fan.Request.limit z * (samplerRule a).eval (Fan.Request.level z) ∧
    2*(seedCap A C a dual ha T z).length ≤
      Fan.Request.limit z * (samplerRule a).eval (Fan.Request.level z) := by
  have h := seedCap_budget A C a dual ha T z hL hu hd
  rw [dagger_cost] at h
  rw [two_mul]
  rw [Nat.add_assoc] at h
  exact ⟨((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans h,(Nat.le_add_left _ _).trans h⟩

theorem switch_summary (ha₀ : 0 ≤ a₀) (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a₀)
    (hk : (Fan.Request.input z).1 ≤ Fan.Request.limit z)
    (hl : (Fan.Request.input z).2.1 ≤ Fan.Request.limit z)
    (hL : ActiveKeys.machineThreshold A a₀ ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hs : Fan.Request.limit z < 2 ^ Fan.Request.exponent z)
    (hq : Tape.Runs A C a₀ dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hZ : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (i o j : ℕ) :
    let R := address A a₀ P
    let Y := Commands.polynomial A C a₀ dual
    let G := samplerRule a₀
    Summary (box A a₀ z)
      (switched A C a₀ dual (seedMemory a₀) T Q z j (seedCap A C a₀ dual ha₀ T z) Z i o)
      (capacity z) (visits A a₀ z) (Fan.Request.limit z) (Fan.Request.level z)
      (widthRule volumeRule R + (G + (clockRule A C a₀ dual + Y)))
      (cycles A a₀ * plain volumeRule pulses R + 2*volumeRule + 2*Y + G + 2*ActiveKeys.parityRule)
      (cycles A a₀ * recur volumeRule pulses groupScale) groupScale (priceRule groupScale R) := by
  obtain ⟨_,hl₀,hR,ht⟩ := ActiveKeys.machine_ready hL
  obtain ⟨hm,hv⟩ := prep A C a₀ dual ha₀ T z hl₀ ha hD
  have hu := clocked ha hk hl hl₀ hd hD hR ht hq (M₀:=seedMemory a₀) (T:=T)
    (P:=samplerRule a₀) hm (equipped_summary hA ha hl₀ hD hK hs hZ) i o
  unfold switched
  with_reducible exact ((hu.closed _ hv).closed _
    (switch_cost A C dual (seedMemory a₀) T j (ActiveKeys.flipped dual z o) ha hl₀ ht hD hs))

end FourierSchur.OriginalAlphabet.SparseFees

end
end
