import Reference.Uniformity.PositiveElementaryUniform
import Reference.PulseCircuits.PortIntro
import Reference.Uniformity.PositiveMatrixSign
import Reference.Uniformity.BranchBchRate

-- Pulse Slot Port Full Encoded
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A digit on all padded letters, under the two explicit length bounds. -/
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

open PulseSlot.Variable (padData)
open HaarPair (PairSpace)
open PulseSlot.Signed (weights bounded)

open Retained (State evolution evolution_norm evolution_zero evolution_add)

theorem padded_encoded_digit (hQ : Supplied Q z θ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (L : Sector z k) (R : Sector z l)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hD₁ : 1 ≤ Fan.Request.dim z) (hC : 128*(a+1) ≤ C)
    (dist : Haar.Design (dimension z)) (x : State k l j (Fan.Request.dim z))
    (hd : dist.Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-(C*cut (Fan.Request.level z) countPower*Fan.Request.level z))))
    (hn : ‖x‖ = 1)
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (u : Fin dist.n → Bits (M z)) (hu : Function.Injective u)
    (V : Circuit (widthPlus A C a dual M z w))
    (hv : Cap A C a dual M z w V t he L R dist u)
    (hk : k ≤ dimension z * 2^localBits z) (hl : l ≤ dimension z * 2^localBits z)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z) (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z) :
    let B := encoded A C a dual M z w t L R hj hw
    let y := angleAt A C (Fan.Request.input z) t h
    ‖run (digit A C a dual M Q z w j V h.val) (B x) -
      B (evolution k l j (Fan.Request.dim z) dual y x)‖ ≤
      Real.exp (-(Tape.outer A a)*Fan.Request.level z) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Port Full Decode
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The signed digital word on the padded alphabet. -/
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

open PulseSlot.Variable (padData)
open HaarPair (PairSpace)
open PulseSlot.Signed (weights bounded)

open Retained (State evolution evolution_norm evolution_zero evolution_add)

open PulseSlot.Signed (duration)

theorem padded_digital_unit (hQ : Supplied Q z θ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (L : Sector z k) (R : Sector z l)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hD₁ : 1 ≤ Fan.Request.dim z) (hC : 128*(a+1) ≤ C)
    (dist : Haar.Design (dimension z)) (x : State k l j (Fan.Request.dim z))
    (hd : dist.Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-(C*cut (Fan.Request.level z) countPower*Fan.Request.level z))))
    (hn : ‖x‖ = 1)
    (u : Fin dist.n → Bits (M z)) (hu : Function.Injective u)
    (V : Circuit (widthPlus A C a dual M z w))
    (hv : Cap A C a dual M z w V t he L R dist u)
    (hk : k ≤ dimension z * 2^localBits z) (hl : l ≤ dimension z * 2^localBits z)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z) (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z)
    (hp : coefficient A C+1 ≤ Fan.Request.level z)
    (ht : |PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t| ≤ 1) :
    let B := encoded A C a dual M z w t L R hj hw
    let y := PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t
    ‖run (digital A C a dual M Q z w j V) (B x) -
      B (evolution k l j (Fan.Request.dim z) dual y x)‖ ≤ Real.exp (-A*Fan.Request.level z) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Port Full Complete
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Remove the normalization and preserve zero sectors outside the promised lengths. -/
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

open PulseSlot.Variable (padData)
open HaarPair (PairSpace)
open PulseSlot.Signed (weights bounded)

open Retained (State evolution evolution_norm evolution_zero evolution_add)

theorem padded_digital_bound (hQ : Supplied Q z θ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (L : Sector z k) (R : Sector z l)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hD₁ : 1 ≤ Fan.Request.dim z) (hC : 128*(a+1) ≤ C)
    (dist : Haar.Design (dimension z)) (x : State k l j (Fan.Request.dim z))
    (hd : dist.Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-(C*cut (Fan.Request.level z) countPower*Fan.Request.level z))))
    (u : Fin dist.n → Bits (M z)) (hu : Function.Injective u)
    (V : Circuit (widthPlus A C a dual M z w))
    (hv : Cap A C a dual M z w V t he L R dist u)
    (hlen : x ≠ 0 → k ≤ dimension z * 2^localBits z ∧ l ≤ dimension z * 2^localBits z)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z) (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z)
    (hp : coefficient A C+1 ≤ Fan.Request.level z)
    (ht : x ≠ 0 → |PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t| ≤ 1) :
    let B := encoded A C a dual M z w t L R hj hw
    let y := PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t
    let Y := evolution k l j (Fan.Request.dim z) dual y x
    let U := digital A C a dual M Q z w j V
    ‖run U (B x) - B Y‖ ≤ ‖x‖ * Real.exp (-A*Fan.Request.level z) ∧
      ‖run (dagger U) (B Y) - B x‖ ≤ ‖x‖ * Real.exp (-A*Fan.Request.level z) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Wire Machine Invoice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A complete common library invoice for the generated list at the public fan key, including its adjoint and every marked invocation. -/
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
open PulseGrid
open OriginalAlphabet.PulseAddress
open Visit.Printer
open WithBank (aim_le)
open HaarFinalParam (power)
variable {R₀ : Polynomial ℕ} {V₀ : ∀ c, Circuit (2*c+T c)}
variable {o dep calls cost cols : Bool → ℕ} {device : ∀ i, Circuit (o i)}
variable {U : Bool → ℕ}

open Polynomial (X eval_X eval_add eval_mul eval_pow eval_ofNat eval_one)
variable {P₀ P₁ : Bool → Polynomial ℕ}

theorem machineInvoice {F : Circuit N} (P₀ : Bool → Polynomial ℕ)
    (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ u)
    (hl : fanThreshold A r u ≤ height z) (hd : 1 ≤ ambient z)
    (ht : 80*(u+1)+1 ≤ height z) (hD : (ambient z:ℝ) ≤ Real.exp (u * height z))
    (hs : sides (o:=fun _ => s) (fun _ => Z) (fun _ => d)
      (sideCalls (precision A r z) (atFan A r u z))
      (sideFee (precision A r z) (fanData z) (fun i => sites z*(P₀ i).eval (height z))) F) :
    let b := precision A r z
    let c := encounters b (atFan A r u z)
    let l := List.replicate c (2^low z)
    let S := Series.totalPoly (fanAccuracy A r) (Vacua.precisionFactor u) u
    let lib := Visit.parts Z (2^low z) d
    ∃ g ≤ sites z*(halfRule (P₀ true)+halfRule (P₀ false)).eval (height z),
      Billed lib F g l ∧ Billed lib (dagger F) g l ∧
      squares l ≤ sites z * (tableRule * (S true + S false)).eval (height z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Port Full Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Control the padded word over all admissible sector pairs simultaneously. -/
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

def Within (x : Family A C z j) : Prop :=
  ∀ t i, x t i ≠ 0 →
    (occupied i.1.1).card ≤ dimension z * 2^localBits z ∧
    (occupied i.2.1).card ≤ dimension z * 2^localBits z

theorem padded_guarded_bound (hQ : Supplied Q z θ)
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
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z) (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z)
    (hp : coefficient A C+1 ≤ Fan.Request.level z)
    (hlen : Within x)
    (ht : ∀ t, x t ≠ 0 → |PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t| ≤ 1) :
    let B := bundle A C a dual M z w hj hw
    let y := evolveAll A C dual z x
    let G := guarded A C a dual M Q z w j V
    let ε := Real.sqrt (∑ t, ‖x t‖^2) * Real.exp (-A*Fan.Request.level z)
    ‖run G (B x) - B y‖ ≤ ε ∧ ‖run (dagger G) (B y) - B x‖ ≤ ε := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Port Full Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The dense machine on the set-zero padded alphabet. -/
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

def padded_assembly (A a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (hj : j ≤ dimension z) (x : Family A (precisionFactor a) z j) :
    Space (machineWidth A (precisionFactor a) a dual T z) :=
  bundle A (precisionFactor a) a dual (Vacua.Print.memory a) z (Vacua.Print.extra A a T z)
    hj (has_room z) x

theorem padded_machine_bound (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader A (precisionFactor a) a dual) (J : ℕ → ℕ) (z : ℕ)
    (hQ : Tape.Runs A (precisionFactor a) a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hz : ∀ c, 2 ≤ c → ‖run (Z₀ c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c)))
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : Vacua.threshold A a ≤ Fan.Request.level z)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd₁ : 1 ≤ Fan.Request.dim z)
    (hdense : 2^Fan.Request.exponent z ≤ Fan.Request.limit z)
    (hj : J z ≤ dimension z)
    (x : Family A (precisionFactor a) z (J z))
    (hlen : Within x)
    (ht : ∀ t, x t ≠ 0 → |PulseSlot.Signed.duration
      (Timed.precision A (precisionFactor a) (Fan.Request.input z)) t| ≤ 1) :
    let B := padded_assembly A a dual T z hj
    let y := evolveAll A (precisionFactor a) dual z x
    let G := machine A (precisionFactor a) a dual ha₀ T Z₀ Q J z
    let ε := Real.sqrt (∑ t, ‖x t‖^2) * Real.exp (-A*Fan.Request.level z)
    ‖run G (B x) - B y‖ ≤ ε ∧ ‖run (dagger G) (B y) - B x‖ ≤ ε := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Port Full Reference
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reference systems for dense full-alphabet words of admissible lengths. -/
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

theorem padded_machine_reference (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader A (precisionFactor a) a dual) (J : ℕ → ℕ) (z : ℕ)
    (hQ : Tape.Runs A (precisionFactor a) a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hz : ∀ c, 2 ≤ c → ‖run (Z₀ c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c)))
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : Vacua.threshold A a ≤ Fan.Request.level z)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd₁ : 1 ≤ Fan.Request.dim z)
    (hdense : 2^Fan.Request.exponent z ≤ Fan.Request.limit z)
    (hj : J z ≤ dimension z)
    (x : I → Family A (precisionFactor a) z (J z))
    (hn : HasSum (fun i => ∑ t, ‖x i t‖^2) 1)
    (hlen : ∀ i, Within (x i))
    (ht : ∀ i t, x i t ≠ 0 → |PulseSlot.Signed.duration
      (Timed.precision A (precisionFactor a) (Fan.Request.input z)) t| ≤ 1) :
    let B := padded_assembly A a dual T z hj
    let y := fun i => evolveAll A (precisionFactor a) dual z (x i)
    let G := machine A (precisionFactor a) a dual ha₀ T Z₀ Q J z
    let E := fun i => ‖run G (B (x i)) - B (y i)‖^2
    let F := fun i => ‖run (dagger G) (B (y i)) - B (x i)‖^2
    (Summable E ∧ Real.sqrt (∑' i, E i) ≤ Real.exp (-A*Fan.Request.level z)) ∧
      (Summable F ∧ Real.sqrt (∑' i, F i) ≤ Real.exp (-A*Fan.Request.level z)) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Port Full Issued
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Issue a dense, full-padded-alphabet program at exactly the printed dimension.
The only alphabet restriction on input words is the promised Schur width.
Both word lengths satisfy the physical sector bound. -/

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

theorem dimension_fast : Fast dimension := by sorry

theorem padded_machine_certificate (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hT : Fast T) (hZ : Uniform parameters _ Z₀)
    (hb : ∀ c, 2 ≤ c → T c + (Z₀ c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z₀ c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    let W := machineWidth A (precisionFactor a) a dual T
    ∃ (Q : Tape.Loader A (precisionFactor a) a dual),
      Uniform GridPrinter.Request.parameters _ Q ∧ Fast W ∧
      let J := dimension
      let U := machine A (precisionFactor a) a dual ha₀ T Z₀ Q J
      Uniform parameters W U ∧ Uniform parameters W (fun z => dagger (U z)) ∧
      ∀ z, machineThreshold A a ≤ Fan.Request.level z → 1 ≤ Fan.Request.dim z →
      (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z) →
      (Fan.Request.limit z:ℝ) ≤ Real.exp (a*Fan.Request.level z) →
      (Fan.Request.input z).1 ≤ Fan.Request.limit z →
      (Fan.Request.input z).2.1 ≤ Fan.Request.limit z →
      2^Fan.Request.exponent z ≤ Fan.Request.limit z →
      let L := Fan.Request.level z
      (
       let U := machine A (precisionFactor a) a dual ha₀ T Z₀ Q J z
       let K := Fan.Request.limit z
       let L := Fan.Request.level z
       let n := invocations A (precisionFactor a) a dual z
       let Y := Vacua.Print.topRule A (precisionFactor a) a dual + volumeRule * Vacua.Print.spaceFee (registerRule A a) +
         Vacua.Print.overhead A a P
       let F := 12*Y + Series.tariff A (precisionFactor a) a dual*(2*parityRule + Y +
         (2:Polynomial ℕ)*Commands.polynomial A (precisionFactor a) a dual + volumeRule * gateFee (registerRule A a))
       Receipt U (gates A a z) K L n ((2^localBits z)^2) (ClockLift.Request.capacity z)
         (Fan.Request.dim z) Y F (Series.totalPoly A (precisionFactor a) a dual)) ∧
      ∀ (I : Type*) (x : I → Family A (precisionFactor a) z (J z)),
      (∀ i, Within (x i)) →
      HasSum (fun i => ∑ t, ‖x i t‖^2) 1 →
      (∀ i t, x i t ≠ 0 → |PulseSlot.Signed.duration
        (Timed.precision A (precisionFactor a) (Fan.Request.input z)) t| ≤ 1) →
      let B := padded_assembly A a dual T z (le_refl (dimension z))
      let y := fun i => evolveAll A (precisionFactor a) dual z (x i)
      let E := fun i => ‖run (U z) (B (x i)) - B (y i)‖^2
      let R := fun i => ‖run (dagger (U z)) (B (y i)) - B (x i)‖^2
      (Summable E ∧ Real.sqrt (∑' i, E i) ≤ Real.exp (-A*L)) ∧
        (Summable R ∧ Real.sqrt (∑' i, R i) ≤ Real.exp (-A*L)) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Small Uniform Chronology Positive Exact Clock Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Minimal binary capacity for the exact accuracy schedule -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open NandCompiler (zeros)
open SchurCode (pack)

open SmallCycleControl (bits)
variable {n q k L : ℕ}

/-- The smallest exponent whose binary capacity fits the prescribed accuracy. -/
def psExactClock (n q : ℕ) := Nat.clog 2 (32*n*q)

theorem psExactClock_small {α : Type} [Data α] {n' q' : α → ℕ} (hn : Fast n') (hq : Fast q') :
    Small (fun i => psExactClock (n' i) (q' i)) := by sorry

theorem psExactClock_le_iff (n q k : ℕ) : psExactClock n q ≤ k ↔ 32*n*q ≤ 2^k := by sorry

theorem psExactClock_size (n q : ℕ) : 32*n*q ≤ 2^psExactClock n q := by sorry

theorem psExactClock_minimal (h : 32*n*q ≤ 2^k) : 2^psExactClock n q ≤ 2^k := by sorry

theorem psExactClock_least (n q : ℕ) :
    IsLeast {N : ℕ | 32*n*q ≤ N ∧ ∃ k : ℕ, N = 2^k} (2^psExactClock n q) := by sorry

theorem psExactClock_capacity (n : ℕ) (hq : 0<q) : 32*n ≤ 2^psExactClock n q := by sorry

theorem psExactClock_pos (hn : 2≤n) (hq : 0<q) : 0<psExactClock n q := by sorry

theorem psExactClock_dominated (n q : ℕ) : psExactClock n q ≤ psClock n (6*q) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Exact Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Accuracy at the least admissible binary capacity -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open NandCompiler (zeros)
open SchurCode (pack)

open SmallCycleControl (bits)
variable {n q k L : ℕ}

theorem psExactClock_error (hn : 2≤n) (hq : 0<q) :
    let L := psExactClock n q
    2*((↑(4*L:ℕ):ℝ)*(5*(n:ℝ)*COneError.scale L))+(n:ℝ)/((2:ℝ)^L)^2 ≤ 1/(q:ℝ) := by sorry

theorem psExactClock_certificate (hn : 2≤n) (hq : 0<q) :
    let L := psExactClock n q
    0<L ∧ 32*n≤2^L ∧
      2*((↑(4*L:ℕ):ℝ)*(5*(n:ℝ)*COneError.scale L))+(n:ℝ)/((2:ℝ)^L)^2 ≤ 1/(q:ℝ) := by sorry

theorem psExactClock_binary_log (hn : 2≤n) (hq : 10≤q) :
    (psExactClock n q:ℝ) ≤ psClockBinaryFactor*Real.log (2*(n:ℝ)*q) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Flat
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact polynomial for the amplified clean amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

def fisherGain (x : Word w) (p : ℕ) :=
  3*fisherAmplitude x p - 4*fisherAmplitude x p^3

theorem fisherStep_projection {U : UnitaryOn N} {z y : Space N} {r : ℝ}
    (hz : tagProject n N z=z) (hy : tagProject m N y=y)
    (he : tagProject m N (U z) = (r:ℂ) • y)
    (hf : tagProject n N (U.symm y) = (r:ℂ) • z) :
    tagProject m N (SmallAmplify.step U (SmallReflection.phase (vacancy m N) true)
      (SmallReflection.phase (vacancy n N) false) (U z)) =
        ((3*r - 4*r^3:ℝ):ℂ) • y := by sorry

theorem fisherGain_project (hw : 0<w) (p : ℕ) (x : Word w) :
    let N := fisherRoom w p
    let U := run (fisherWave hw p)
    tagProject (w+w+w) N (SmallAmplify.step U (SmallReflection.phase (vacancy (w+w+w) N) true)
      (SmallReflection.phase (vacancy (w+w) N) false)
       (U (basisPad N (fisherKey x)))) = (fisherGain x p:ℂ) • fisherGoal N x := by sorry

theorem fisherKey_inj : Function.Injective (@fisherKey w) := by sorry

theorem fisherGoal_point (h : w+w+w≤N) (x u i : Word w) :
    ⟪sampleTag N (fisherKey u) i, fisherGoal N x⟫_ℂ =
    if u=x ∧ i≤x then Coset.amp (FisherBelow x) else 0 := by sorry

theorem fisherScale_point (hw : 0<w) (p : ℕ) (x u i : Word w) :
    ⟪sampleTag (fisherScaleWidth w p) (fisherKey u) i,
      run (fisherScale hw p) (basisPad (fisherScaleWidth w p) (fisherKey x))⟫_ℂ =
    if u=x ∧ i≤x then (fisherGain x p:ℂ)*Coset.amp (FisherBelow x) else 0 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Clean
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact all-label clean entries for the coherently generated digit -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitStart (raw dst ctl Allowed count)
open UniformDigitPhase (bits)
open UniformDigitCoin (join_eq)

open UniformDigitStart (depth scale allowed_le count_flags)
variable {x f y : Word w} {t : Word p} {c : Bool} {v : ℕ → Bool}

def fisherInput (N : ℕ) (x : Word w) := basisPad N (code (BitVec.ofFin x))

def fisherResult (q : ℕ) (x : Word w) :=
  run (fisherDigit w q) (fisherInput (fisherDigitWidth w q) x)

def fisherCoeff (x : Word w) (q : ℕ) :=
  (fisherGain x (fisherPlaces q):ℂ)*Coset.amp (FisherBelow x)

theorem fisherDigit_point (hw : 0<w) (q : ℕ) (x u i : Word w) :
    ⟪sampleTag (fisherDigitWidth w q) (code (BitVec.ofFin u)) i,
      fisherResult q x⟫_ℂ = if u=x ∧ i≤x then fisherCoeff x q else 0 := by sorry

theorem fisherResult_inner (q : ℕ) (x y : Word w) :
    ⟪fisherResult q x,fisherResult q y⟫_ℂ = if x=y then 1 else 0 := by sorry

theorem fisherOutput_inner (h : w+w≤N) (x y : Word w) :
    ⟪fisherOutput N x,fisherOutput N y⟫_ℂ = if x=y then 1 else 0 := by sorry

theorem fisherMixed (hw : 0<w) (q : ℕ) (x y : Word w) :
    ⟪fisherOutput (fisherDigitWidth w q) x, fisherResult q y⟫_ℂ =
      if x=y then (fisherGain y (fisherPlaces q):ℂ) else 0 := by sorry

end FourierSchur.SmallUniform

end
end
