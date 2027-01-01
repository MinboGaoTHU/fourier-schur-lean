import Reference.AlphabetCircuits.ActiveKeysAmplitude
import Reference.PulseCircuits.WireRows
import Reference.PulseCircuits.VisitPayment
import Reference.PulseGeneration.BookPulseStep
import Reference.PulseCircuits.VariableScan
import Reference.PulseGeneration.PathLabel
import Reference.PulseCircuits.VacuumCapacity
import Reference.PulseCircuits.VacuaPrintDesignPrice
import Reference.PulseGeneration.RouteInsertRateDense
import Reference.PulseCircuits.WireSparseAddress
import Reference.PulseCircuits.WireSparseHeader
import Reference.PulseCircuits.VacuaSparseWrap

-- Original Alphabet Active Keys Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t) (x t i) := by sorry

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
    ‖run G (B x) - B y‖ ≤ ε ∧ ‖run (dagger G) (B y) - B x‖ ≤ ε := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Reference
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (Summable E ∧ Real.sqrt (∑' i, E i) ≤ δ) ∧ (Summable F ∧ Real.sqrt (∑' i, F i) ≤ δ) := by sorry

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
      (Summable F ∧ Real.sqrt (∑' i, F i) ≤ Real.exp (-A*Fan.Request.level z)) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Meter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (Series.repeats A a (Fan.Request.input z) * PulseAddress.total (Fan.Request.level z)) := by sorry

theorem uses_eq (A C a : ℝ) (dual : Bool) (z : ℕ) :
    invocations A C a dual z = Series.uses A C a dual z := by sorry

theorem frames_le (A C a : ℝ) (dual : Bool) (z : ℕ) :
    frames A C a dual z ≤ Series.steps A C a dual z := by sorry

theorem tensors (A C a : ℝ) (dual : Bool) (z : ℕ)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z) :
    invocations A C a dual z * (2^localBits z)^2 ≤
      Fan.Request.limit z * (Series.totalPoly A C a dual).eval (Fan.Request.level z) := by sorry

def parityRule : Polynomial ℕ := (Polynomial.X^2+2)*(4*(Polynomial.X^2+2)^4)

theorem phase_bound (z j : ℕ) (hL : 240 ≤ Fan.Request.level z)
    (ha : (power countPower:ℝ) ≤ a) (ht : 80*(a+1)+1 ≤ Fan.Request.level z)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z)) :
    (PulseSlot.Variable.Physical.phase (groupBits z) (localBits z) (Fan.Request.limit z) j).length ≤
      Fan.Request.limit z * parityRule.eval (Fan.Request.level z) := by sorry

theorem annotations_le (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :
    annotations A C z ≤ widthPlus A C a dual M z w := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Ledger
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ∑ i ∈ Finset.range n, f i ≤ n*b := by sorry

theorem digital_length (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlus A C a dual M z w))
    {u : ℕ}
    (hu : ∀ i, (unit A C a dual (prefixSize A C a dual) z i).length ≤ u) :
    let f := PulseSlot.Variable.Physical.phase (groupBits z) (localBits z) (Fan.Request.limit z) j
    let p := clockCircuit A C a dual Q (Fan.Request.input z)
    (digital A C a dual M Q z w j V).length ≤
      frames A C a dual z * (2*f.length + 2*V.length + 2*p.length) + Series.steps A C a dual z*u := by sorry

theorem close_accounts {g m f p v n s j t b q K L : ℕ}
    {X Y Z W R : Polynomial ℕ}
    (hs : s ≤ R.eval L) (hn : n ≤ s) (hm : m ≤ K*X.eval L)
    (hf : f ≤ K*Y.eval L) (hv : 2*v ≤ K*X.eval L) (hp : 2*p ≤ K*Z.eval L)
    (hg : g ≤ m*12 + (n*(2*f+2*v+2*p) + s*(K*W.eval L + q*t))) (hj : j = s*q) :
    g ≤ K * (12*X + R*(2*Y + X + Z + W)).eval L + j*t := by sorry

def ledger (A C a : ℝ) (dual : Bool) (P W : Polynomial ℕ) :=
  12*P + Series.tariff A C a dual*(2*parityRule + P + 2*Commands.polynomial A C a dual + W)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Invoice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ((2:Polynomial ℕ)*Commands.polynomial A C a dual).eval (Fan.Request.level z) := by sorry

def chargedRule (A C a : ℝ) (dual : Bool) (P : Polynomial ℕ) :=
  ledger A C a dual P (volumeRule * gateFee (registerRule A a))

theorem raw_charge (M : ℕ → ℕ) (z w : ℕ)
    (V : Circuit (widthPlus A C a dual M z w))
    (P : Polynomial ℕ) (hV : widthPlus A C a dual M z w + V.length + V.length ≤
      Fan.Request.limit z * P.eval (Fan.Request.level z)) :
    2*V.length ≤ Fan.Request.limit z * P.eval (Fan.Request.level z) ∧
    annotations A C z ≤ Fan.Request.limit z * P.eval (Fan.Request.level z) := by sorry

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
          (trigger (gates A a z)).length)) := by sorry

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
        invocations A C a dual z * (trigger (gates A a z)).length := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast N ∧ Uniform parameters N U ∧ Uniform parameters N (fun z => dagger (U z)) := by sorry

theorem machine_trace (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a)
    (T : ℕ → ℕ) (Z₀ : ∀ c, Circuit (2*c + T c)) (Q : Tape.Loader A C a dual) (J : ℕ → ℕ) (z : ℕ) :
    let U := machine A C a dual ha T Z₀ Q J z
    let F := trigger (gates A a z)
    let n := invocations A C a dual z
    Trace F U n ∧ Trace (dagger F) (dagger U) n := by sorry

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
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (Summable F ∧ Real.sqrt (∑' i, F i) ≤ Real.exp (-A*Fan.Request.level z)) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Wire Machine Space
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      fanData z + (2*fanBits A r u z+4) := by sorry

theorem machine_split (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (dual : Bool) (z : ℕ) :
    dataWidth (sites z) (high z) (low z)+machineWork A r u T dual z =
      machineWidth A r u T dual z := by sorry

theorem machineWork_fast (A : ℝ) (r : ℕ) (u : ℝ) (ht : Fast T) (dual : Bool) :
    Fast (machineWork A r u T dual) := by sorry

theorem machineWidth_fast (A : ℝ) (r : ℕ) (u : ℝ) (ht : Fast T) (dual : Bool) :
    Fast (machineWidth A r u T dual) := by sorry

theorem machineWidth_bound (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (dual : Bool) (z : ℕ) :
    machineWidth A r u T dual z ≤ 2 * fanWidth A r u T dual z := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Active Keys Machine Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖run G (B x) - B y‖ ≤ ε ∧ ‖run (dagger G) (B y) - B x‖ ≤ ε := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Machine Fee
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        (dagger U).length = b + n*(dagger D).length := by sorry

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
      ∃ b ≤ B, U.length = b + n*D.length ∧ (dagger U).length = b+n*(dagger D).length := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Wire Machine Ready
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (machineRow A r u T V dual z i).length = (V dual (fan z) i).length := by sorry

theorem machineRow_uniform {V : machineRows A r u T}
    (hv : Generation.Uniform parameters _ (indexed (V dual))) :
    Generation.Uniform parameters _ (indexed (machineRow A r u T V dual)) := by sorry

def machineCircuit (hA : 0 ≤ A) (r : ℕ) (u : ℝ) (T : ℕ → ℕ)
    (V : machineRows A r u T) (z : ℕ) :=
  output (U:=machineWork A r u T) hA r (machineRow A r u T V) z

def machineSize (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (z : ℕ) :=
  sizeAt (precision A r z) (sites z) (high z) (low z) (fun i => machineWork A r u T i z)

theorem machineSize_fast (A : ℝ) (r : ℕ) (u : ℝ) (ht : Fast T) : Fast (machineSize A r u T) := by sorry

theorem machineCircuit_uniform (hA : 0 ≤ A) {V : machineRows A r u T} (ht : Fast T)
    (hv : ∀ dual, Generation.Uniform parameters _ (indexed (V dual))) :
    Generation.Uniform parameters (machineSize A r u T) (machineCircuit hA r u T V) ∧
    Generation.Uniform parameters (machineSize A r u T) (fun z => dagger (machineCircuit hA r u T V z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Active Keys Machine Tiles
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    PulseSlot.Visit.Paid (twin D) U k u := by sorry

theorem trace_charged_le {n u m k : ℕ} {D : Circuit n} {U : Circuit m}
    (h : Trace (trigger D) U k) (hp : U.length ≤ u + k*(trigger D).length) :
    PulseSlot.Visit.budget (trigger D) 0 U k u ∧
    PulseSlot.Visit.budget (dagger (trigger D)) 0 (dagger U) k u ∧
    PulseSlot.Visit.Paid (twin D) U k u := by sorry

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
    PulseSlot.Visit.Paid (twin D) U n B := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Machine Capacity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      max D K * (radiusRule c).eval L := by sorry

theorem device_radius (z : ℕ) :
    Fan.Request.dim z * ClockLift.Request.capacity z ≤
      max (Fan.Request.dim z) (Fan.Request.limit z) * (radiusRule countPower).eval (Fan.Request.level z) := by sorry

theorem device_dense (z : ℕ) (he : 2^Fan.Request.exponent z ≤ Fan.Request.limit z) :
    Fan.Request.dim z * 2^localBits z ≤ 2*Fan.Request.limit z ∧
    Fan.Request.dim z * ClockLift.Request.capacity z ≤ Fan.Request.limit z * (radiusRule countPower).eval (Fan.Request.level z) := by sorry

theorem capacity_count (n r K L c : ℕ) (P : Polynomial ℕ) (h : n * r^2 ≤ K * P.eval L) :
    n * (HaarTail.capacity r L c)^2 ≤ K * (P * countRule c).eval L := by sorry

theorem machine_weight (A C a : ℝ) (dual : Bool) (z : ℕ)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z) :
    invocations A C a dual z * (ClockLift.Request.capacity z)^2 ≤
      Fan.Request.limit z * (Series.totalPoly A C a dual * countRule countPower).eval (Fan.Request.level z) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Machine Source
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      80*(a+1)+1 ≤ (L:ℝ) := by sorry

theorem machine_supplier (A C a : ℝ) (dual : Bool) :
    ∃ Q : Tape.Loader A C a dual, Uniform GridPrinter.Request.parameters _ Q ∧
      ∀ z, machineThreshold A a ≤ Fan.Request.level z → 1 ≤ Fan.Request.dim z →
        Tape.Runs A C a dual (Fan.Request.input z) (Q (Fan.Request.input z)) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Sparse Fees Transcript
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (he : U.length ≤ u+n*F.length) : Recorded F U b n u := by sorry

theorem weaken {F : Circuit N} {U : Circuit M} (h : Recorded F U b n u) (he : u ≤ d) :
    Recorded F U b n d := by sorry

theorem combine_list {ι : Type} {F : Circuit N} (U : ι → Circuit M) (l : List ι)
    (h : ∀ i, Recorded F (U i) b n u) :
    Recorded F (l.flatMap U) b (l.length*n) (l.length*u) := by sorry

theorem repeat_record {F : Circuit N} {U : Circuit M} (h : Recorded F U b n u) (j : ℕ) :
    Recorded F ((List.replicate j U).flatten) b (j*n) (j*u) := by sorry

theorem surround {F : Circuit N} {U : Circuit M} (h : Recorded F U b n u)
    (V W : Circuit M) : Recorded F (V ++ U ++ W) b n (V.length+u+W.length) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Nat.clog 2 (k+b^2+1) ≤ R := by sorry

theorem Sizes.volume (h : Sizes m k p b q c a R) :
    m+k ≤ k+m*b^2 := by sorry

def flatFee {X : Type} [CommSemiring X] (R : X) :=
  2*(4*(R + 2 + ((2*R)^2 + 3*(2*R) + 2))) + 2*(R+20)

theorem flat_aux (h : Sizes m k p b q c a R) (C : Circuit (2*c+a)) (hC : C.length ≤ R)
    (r : Bool) :
    2*(allGates m c a r C).length + 2*k*(p+20) ≤ (k+m*b^2)*flatFee R := by sorry

theorem step_receipt (h : Sizes m k p b q c a R) (i : Fin n)
    (hT : Idle.input b c ≤ N) (T : Circuit N) (y : PulseChoice) (C : Circuit (2*c+a))
    (hC : C.length ≤ R) :
    Recorded (branch hT T) (step k p b q c a y C h.hm i hT T) b (m*q)
      ((k+m*b^2)*(Clock.ledger.eval R + flatFee R)) := by sorry

theorem series_receipt (h : Sizes m k p b q c a R) (n : ℕ)
    (hT : Idle.input b c ≤ N) (T : Circuit N) (y : ℕ → PulseChoice) (C : Circuit (2*c+a))
    (hC : C.length ≤ R) :
    Recorded (branch hT T) (series k p b q c a y C h.hm n hT T) b (n*(m*q))
      (n*((k+m*b^2)*(Clock.ledger.eval R + flatFee R))) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Feed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    2*(12*Feed.work m k p b + (half m p b+1)) ≤ n * Feed.toll R₀ := by sorry

theorem feed_width (h : Sizes m k p b q c a R) :
    Feed.room m k p (occupiedWidth c a) ≤
      (k+m*b^2)*(R+2*Feed.toll R) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Room
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem Sizes.margin (h : Sizes m k p b q c a R) : 1 ≤ R := by sorry

theorem Sizes.letters (h : Sizes m k p b q c a R) :
    Masked.total k p 0 ≤ (k+m*b^2)*(2*(R+1)) := by sorry

theorem Sizes.front (h : Sizes m k p b q c a R) (hn : n ≤ m) :
    Clock.top (Basis.ports k p) n m c ≤ (k+m*b^2)*(R+R+4*(R+R)+1) := by sorry

theorem padded_room (hT : Idle.input b c ≤ N) (hN : N+N ≤ b^2*deviceFee R) (hb : 2 ≤ b) :
    padding b c N ≤ b^2 * deviceFee (20*R) := by sorry

theorem Sizes.bank (h : Sizes m k p b q c a R)
    (hT : Idle.input b c ≤ N) (hN : N+N ≤ b^2*deviceFee R) :
    Connect.bank k m p (b^2) (Basis.depth m k b q c N) ≤ (k+m*b^2)*spaceFee (20*R) := by sorry

def roomFee {X : Type} [CommSemiring X] (R : X) :=
  2*(R+1)+((R+2*Feed.toll R)+(R+((R+R+4*(R+R)+1)+spaceFee (20*R))))

theorem room_bound (h : Sizes m k p b q c a R) (hn : n ≤ m)
    (hT : Idle.input b c ≤ N) (hN : N+N ≤ b^2*deviceFee R) :
    Basis.total n m k p b q c a N ≤ (k+m*b^2)*roomFee R := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (roomFee V).eval L = roomFee (V.eval L) := by sorry

def ordinary (R : Polynomial ℕ) := Clock.ledger.comp R + flatFee R

theorem ordinary_eval (V : Polynomial ℕ) (L : ℕ) :
    (ordinary V).eval L = Clock.ledger.eval (V.eval L) + flatFee (V.eval L) := by sorry

def priceRule {X : Type} [CommSemiring X] (B R : X) :=
  Clock.allowance R + 900*(64000000000000*B^3*R^3)

theorem price_eval (B V : Polynomial ℕ) (L : ℕ) :
    (priceRule B V).eval L = priceRule (B.eval L) (V.eval L) := by sorry

theorem price_device (h : Sizes m k p b q c a R)
    (hT : Idle.input b c ≤ N) (T : Circuit N) :
    (branch hT T).length ≤ b^2*Clock.allowance R + 900*T.length := by sorry

def target (hb : 2 ≤ b) (c : ℕ) :=
  branch (Deploy.room hb c) (Deploy.table hb c)

theorem priced (h : Sizes m k p b q c a R) (hw : b ≤ 2^c) :
    Priced (PulseSlot.Visit.parts (target h.hb c) b 0) (priceRule b R) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Sizes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        (8*depth A a z + 4*P.eval (depth A a z) + 6) := by sorry

theorem band (c a : ℕ) : occupiedWidth c a = 8*c+4*a := by sorry

theorem actual_sizes (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a₀)
    (hL : 240 ≤ Fan.Request.level z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hZ : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    let R := (address A a₀ P).eval (Fan.Request.level z)
    let c := depth A a₀ z
    Sizes (slots z) (Fan.Request.limit z) (Fan.Request.exponent z) (capacity z) (ClockLift.Request.rounds z) c (T c) R ∧
      (Z c).length ≤ R ∧ capacity z ≤ 2^c := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Summary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (k+m*b^2)*roomFee (R.eval L) ≤ k*(widthRule V R).eval L := by sorry

theorem weights {V Y Q : Polynomial ℕ}
    (hn : n ≤ Y.eval L) (hV : k+m*b^2 ≤ k*V.eval L) (hq : q = Q.eval L) :
    squares (List.replicate (n*(m*q)) b) ≤ k*(recur V Y Q).eval L := by sorry

theorem report {Y V X Q R : Polynomial ℕ}
    (h : Sizes m k p b q c a (R.eval L))
    (ht : n ≤ m) (hn : n ≤ Y.eval L) (hV : k+m*b^2 ≤ k*V.eval L)
    (hq : q = Q.eval L) (hb : b = X.eval L)
    (hw : b ≤ 2^c) (y : ℕ → PulseChoice)
    (C : Circuit (2*c+a)) (hC : C.length ≤ R.eval L) :
    Summary (target h.hb c) (series k p b q c a y C h.hm n (Deploy.room h.hb c)
      (Deploy.table h.hb c)) b (n*(m*q)) k L (widthRule V R)
      (plain V Y R) (recur V Y Q) X (priceRule X R) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Series
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem scale_eval (d L : ℕ) : (scaleTerm d).eval L = 2 * L ^ d := by sorry

theorem sparse_count (hL : 240 ≤ Fan.Request.level z) :
    sparseCount z ≤ pulses.eval (Fan.Request.level z) := by sorry

theorem sparse_capacity (hz : Fan.Request.limit z < 2 ^ Fan.Request.exponent z) :
    capacity z = groupScale.eval (Fan.Request.level z) := by sorry

theorem sparse_rounds (z : ℕ) :
    ClockLift.Request.rounds z = groupScale.eval (Fan.Request.level z) := by sorry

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
      (recur volumeRule pulses groupScale) groupScale (priceRule groupScale R) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Pulse Slot Wire Sparse Exchange
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (sparseExchange n s t r i).val = Interlock.address s t r i.val := by sorry

theorem sparseExchange_pair (ht : t+r ≤ s) (hs : s+r ≤ n)
    (U : Bits r → Bits r → Bits n) (hf : ∀ y, Writes t (fun x => U x y))
    (hg : ∀ x, Writes s (U x)) (x y : Bits r) (i : Fin n) :
    U x y (sparseExchange n s t r i) = U y x i := by sorry

theorem sparsePack_trans (e : Layout n k m) (p : Equiv.Perm (Fin n)) (u : Bits m)
    (v : Bits k) (i : Fin n) : pack (e.trans p) u v (p i) = pack e u v i := by sorry

theorem sparseJoin_pack (ht : t+r ≤ n) (hs : s+r ≤ w) (hf : Writes t f) (hg : Writes s g₀)
    (x y : Bits r) (v : Bits d) :
    pack (sparseJoin d n w t s r) (f y) (join v (g₀ x)) = join (join v (f x)) (g₀ y) := by sorry

theorem sparseJoin_slot (ht : t+r ≤ n) (hs : s+r ≤ w) (hf : Writes t f) (hg : Writes s g₀)
    (x y : Bits r) (v : Space d) :
    slot (sparseJoin d n w t s r) (f y) (slot (flat d w) (g₀ x) v) =
      slot (flat (d+n) w) (g₀ y) (slot (flat d n) (f x) v) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Sparse Fees Segment
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Summary F ((List.replicate j U).flatten) b (j*n) k L X (P*E) (P*S) B D := by sorry

theorem Summary.wrap (h : Summary F U b n k L X E S B D)
    (V W : Circuit M) (hw : V.length + W.length ≤ k * P.eval L) :
    Summary F (V ++ U ++ W) b n k L X (E+P) S B D := by sorry

def cycles (A a : ℝ) : Polynomial ℕ :=
  Polynomial.X^ClockLift.Series.exponent A a

theorem cycle_eval (A a : ℝ) (z : ℕ) :
    sparseRepeats A a z = (cycles A a).eval (Fan.Request.level z) := by sorry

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
      (cycles A a₀ * recur volumeRule pulses groupScale) groupScale (priceRule groupScale R) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Pulse Slot Sparse Cap Seed Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (seedCap A C a dual ha T z).length = N+(Fan.Request.limit z+Fan.Request.limit z)*(23*N) := by sorry

theorem seedMemory_size (a : ℝ) (z : ℕ) :
    seedMemory a z = 2*VacuumGrid.seedSize (Fan.Request.level z) (Fan.Request.dim z) a := by sorry

theorem seedCap_budget (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) (T : ℕ → ℕ) (z : ℕ)
    (hL : 240 ≤ Fan.Request.level z) (hu : (power countPower:ℝ) ≤ a)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z)) :
    sparseData z + seedMemory a z +
      (seedCap A C a dual ha T z).length + (dagger (seedCap A C a dual ha T z)).length ≤
    Fan.Request.limit z * (Vacua.Print.samplerRule a).eval (Fan.Request.level z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Sparse Index
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    sparseIndex d e w t s r i.val = (sparseJoin d e w t s r (.inl i)).val := by sorry

theorem sparseIndex_fast (hd : Fast D) (he : Fast E) (hw : Fast W) (ht : Fast X)
    (hs : Fast S) (hr : Fast R) :
    Fast (fun q : ℕ × ℕ =>
      sparseIndex (D q.1) (E q.1) (W q.1) (X q.1) (S q.1) (R q.1) q.2) := by sorry

theorem sparseJoin_uniform (hd : Fast D) (he : Fast E) (hw : Fast W) (ht : Fast X)
    (hs : Fast S) (hr : Fast R)
    {V : ∀ z, Circuit (D z + W z)} (hv : Uniform parameters _ V) :
    Uniform parameters (fun z => D z + E z + W z)
      (fun z => place (sparseJoin (D z) (E z) (W z) (X z) (S z) (R z)) (V z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Sparse Dock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      Model.clean _ w (slot (flat d (m+(k+n))) (join u (join p v)) x) := by sorry

theorem sparseClock_bound (A a : ℝ) (T : ℕ → ℕ) (z : ℕ) :
    sparseClock A a T z + sparseBlock A a z ≤ sparseResidue A a T z := by sorry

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
        (Port.snapshot A C a₁ dual (Fan.Request.input z) t θ))) x) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Sparse Fees Certificate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Report F U b n k L m X E S B D := by sorry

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
        (Fan.Request.level z) (Fan.Request.dim z) X E S B D := by sorry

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
        (Fan.Request.level z) (Fan.Request.dim z) X E S B D := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Pulse Slot Wire Sparse Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem sparseData_fast : Fast sparseData := by sorry

theorem sparseResidue_fast (hw : Fast (sparseWidth A a₁ T)) : Fast (sparseResidue A a₁ T) := by sorry

theorem sparseClock_fast (A a : ℝ) (ht : Fast T) : Fast (sparseClock A a T) := by sorry

theorem sparseBlock_fast (A a : ℝ) : Fast (sparseBlock A a) := by sorry

theorem sparseBase_fast (A a : ℝ) (dual : Bool) (hz : Fast Z) (hh : Fast H) (ho : Fast O) :
    Fast (fun i => sparseBase A a dual (Z i) (H i) (O i)) := by sorry

theorem sparsePort_fast (A C a : ℝ) (dual : Bool) (hm : Fast M) :
    Fast (sparsePort A C a dual M) := by sorry

theorem sparseExtent_fast (C : ℝ) (dual : Bool) (hm : Fast M) (hw : Fast (sparseWidth A a₁ T)) :
    Fast (sparseExtent A C a₁ dual M T) := by sorry

theorem sparseLayout_uniform (C : ℝ) (dual : Bool) (hm : Fast M) (ht : Fast T)
    (hw : Fast (sparseWidth A a₁ T)) (hz : Fast Z) (hh : Fast H) (ho : Fast O)
    {V : ∀ i, Circuit (sparseWidth A a₁ T (Z i))} (hv : Uniform parameters _ V) :
    Uniform parameters (fun i => sparseExtent A C a₁ dual M T (Z i))
      (fun i => place (sparseLayout A C a₁ dual M T (Z i) (H i) (O i)) (V i)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Sparse Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Model.clean _ w (slot (flat d (m+n)) (join u b') x) := by sorry

theorem sparseArm_action (T : ℕ → ℕ) (hQ : ActiveKeys.Supplied Q z θ)
    (u : Bits (M z)) (t : ClockInput A C (Fan.Request.input z))
    (h : sparseDigit A C z) (o : sparseOuter A a₁ dual z) (x : Space (sparseData z)) :
    run (sparseArm A C a₁ dual M T Q z) (sparseInlet A C a₁ dual M T z u t x) =
      slot (sparseLayout A C a₁ dual M T z h.val o.val) (sparseKept (M:=M) θ u t h o)
        (sparseState A a₁ T z (sparseBank θ t h o) x) := by sorry

theorem sparseClosure (U : Circuit n) (e : Layout n k m) (u : Bits m) (V : Circuit k)
    {x y : Space n} {x' y' : Space k}
    (hx : run U x = slot e u x') (hy : run U y = slot e u y') :
    let W := Interlock.close U (place e V)
    let δ := ‖run V x' - y'‖
    ‖run W x - y‖ = δ ∧ ‖run (dagger W) y - x‖ = δ := by sorry

theorem sparseClocked_action (T : ℕ → ℕ) (hQ : ActiveKeys.Supplied Q z θ)
    (u : Bits (M z)) (t : ClockInput A C (Fan.Request.input z))
    (h : sparseDigit A C z) (o : sparseOuter A a₁ dual z)
    (V : Circuit (sparseWidth A a₁ T z)) (x y : Space (sparseData z)) :
    let W := sparseClocked A C a₁ dual M T Q z h.val o.val V
    let δ := ‖run V (sparseState A a₁ T z (sparseBank θ t h o) x) -
      sparseState A a₁ T z (sparseBank θ t h o) y‖
    ‖run W (sparseInlet A C a₁ dual M T z u t x) - sparseInlet A C a₁ dual M T z u t y‖ = δ ∧
    ‖run (dagger W) (sparseInlet A C a₁ dual M T z u t y) - sparseInlet A C a₁ dual M T z u t x‖ = δ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Sparse Fees Composition
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    U.length ≤ u + n*F.length := by sorry

theorem Summary.placed (h : Summary F U b n k L X E S B D)
    (e : Layout w M s) (hw : w ≤ k*W.eval L) :
    Summary F (place e U) b n k L W E S B D := by sorry

theorem Summary.permuted (h : Summary F U b n k L X E S B D)
    (e : Fin M ≃ Fin w) : Summary F (relabel e U) b n k L X E S B D := by sorry

theorem Summary.closed (h : Summary F U b n k L X E S B D)
    (V : Circuit M) (hv : 2*V.length ≤ k * P.eval L) :
    Summary F (Interlock.close V U) b n k L X (E+P) S B D := by sorry

theorem Summary.under (h : Summary F U b n k L X E S B D) (e : Layout w M s)
    (V : Circuit w) (hw : w ≤ k * W.eval L) (hv : 2*V.length ≤ k * P.eval L) :
    Summary F (Interlock.close V (place e U)) b n k L W (E+P) S B D := by sorry

theorem across {V : ℕ → ℕ → Circuit M}
    (h : ∀ i o, Summary F (V i o) b n k L X E S B D)
    (hw : j*d ≤ P.eval L) :
    Summary F ((List.range j).flatMap (fun i => (List.range d).flatMap (V i)))
      b ((j*d)*n) k L X (P*E) (P*S) B D := by sorry

theorem Summary.tiles (h : Summary F U b n k L X E S B D) :
    PulseSlot.Visit.budget F 0 U n (k * E.eval L) ∧
      PulseSlot.Visit.budget (dagger F) 0 (dagger U) n (k * E.eval L) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Pulse Slot Wire Sparse Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Uniform parameters _ (sparseArm A C a₁ dual M T Q) := by sorry

theorem sparseClocked_uniform (hm : Fast M) (ht : Fast T) (hw : Fast (sparseWidth A a₁ T))
    (hQ : Uniform GridPrinter.Request.parameters _ Q) (hz : Fast Z) (hh : Fast H) (ho : Fast O)
    {V : ∀ i, Circuit (sparseWidth A a₁ T (Z i))} (hv : Uniform parameters _ V) :
    Uniform parameters (fun i => sparseExtent A C a₁ dual M T (Z i))
      (fun i => sparseClocked A C a₁ dual M T Q (Z i) (H i) (O i) (V i)) := by sorry

theorem sparseClocked_inverse_uniform (hm : Fast M) (ht : Fast T) (hw : Fast (sparseWidth A a₁ T))
    (hQ : Uniform GridPrinter.Request.parameters _ Q) (hz : Fast Z) (hh : Fast H) (ho : Fast O)
    {V : ∀ i, Circuit (sparseWidth A a₁ T (Z i))} (hv : Uniform parameters _ V) :
    Uniform parameters (fun i => sparseExtent A C a₁ dual M T (Z i))
      (fun i => dagger (sparseClocked A C a₁ dual M T Q (Z i) (H i) (O i) (V i))) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Sparse Fees Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    m+(s+u) ≤ k*(P+(Q+R)).eval L := by sorry

theorem port_size (A C : ℝ) (dual : Bool)
    (ha : (power countPower:ℝ) ≤ a₀)
    (hk : (Fan.Request.input z).1 ≤ Fan.Request.limit z)
    (hl : (Fan.Request.input z).2.1 ≤ Fan.Request.limit z)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hm : M₀ z ≤ Fan.Request.limit z*P.eval (Fan.Request.level z)) :
    sparsePort A C a₀ dual M₀ z ≤
      Fan.Request.limit z*((P + (clockRule A C a₀ dual + Commands.polynomial A C a₀ dual))).eval (Fan.Request.level z) := by sorry

theorem memory_size (ha : (power countPower:ℝ) ≤ a₀)
    (hL : 240 ≤ Fan.Request.level z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z)) :
    memory a₀ z ≤ Fan.Request.limit z*((2:Polynomial ℕ)*seedRule a₀).eval (Fan.Request.level z) := by sorry

theorem Summary.joinPort (h : Summary F U b n k L X E S B D) (e : Layout w M s)
    (V : Circuit w) (hs : s ≤ k*W.eval L) (hv : 2*V.length ≤ k * P.eval L) :
    Summary F (Interlock.close V (place e U)) b n k L (X+W) (E+P) S B D := by sorry

theorem arm_cost (A C a : ℝ) (dual : Bool) (M T : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z : ℕ) :
    (sparseArm A C a dual M T Q z).length =
      (ActiveKeys.clockCircuit A C a dual Q (Fan.Request.input z)).length := by sorry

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
      (X+(P + (clockRule A C a₀ dual + Commands.polynomial A C a₀ dual))) (E+2*Commands.polynomial A C a₀ dual) S B D := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Boundary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    slots z ≤ Fan.Request.limit z * volumeRule.eval (Fan.Request.level z) := by sorry

theorem Summary.wrapped_book {i k' p' b' q' c' a' : ℕ}
    {V : Circuit (Basis.total i m k' p' b' q' c' a' w)}
    (h : Summary F V b n k L X E S B D) (hm : m ≤ k*P.eval L) :
    Summary F (wrapped i m k' p' b' q' c' a' w V) b n k L X (E+2*P) S B D := by sorry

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
      (cycles A a₀ * recur volumeRule pulses groupScale) groupScale (priceRule groupScale R) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Uniform parameters (Query.Wire.sparseWidth A a T) (fun z => dagger (equipped A a T Z z)) := by sorry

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
      (cycles A a₀ * recur volumeRule pulses groupScale) groupScale (priceRule groupScale R) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Digital
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    wordWidth z ≤ sparseExtent A C a dual M T z := by sorry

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
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    frames A C a dual z * visits A a z = invocations A C a dual z := by sorry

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
      (Fan.Request.limit z) (Fan.Request.level z) X (R*E) (R*S) B D := by sorry

theorem no_local (hs : Fan.Request.limit z < 2 ^ Fan.Request.exponent z) :
    localBits z = 0 ∧ groupBits z = Fan.Request.exponent z := by sorry

theorem switch_cost (A C : ℝ) (dual : Bool) (M T : ℕ → ℕ) (j : ℕ) (s : Bool)
    (ha : (power countPower:ℝ) ≤ a₀)
    (hL : 240 ≤ Fan.Request.level z) (ht : 80*(a₀+1)+1 ≤ Fan.Request.level z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hs : Fan.Request.limit z < 2 ^ Fan.Request.exponent z) :
    2*(switch A C a₀ dual M T z j s).length ≤
      Fan.Request.limit z * ((2:Polynomial ℕ)*ActiveKeys.parityRule).eval (Fan.Request.level z) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Design
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      Fan.Request.limit z * (samplerRule a).eval (Fan.Request.level z) := by sorry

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
      (cycles A a₀ * recur volumeRule pulses groupScale) groupScale (priceRule groupScale R) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end
