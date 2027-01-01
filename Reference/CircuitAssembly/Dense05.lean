import Reference.CircuitAssembly.Dense04
import Reference.PulseCircuits.WireRows

-- Main Install Dense05
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Dense pulse assembly with the physical tensor provider selected at the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1400
noncomputable section

/- OriginalAlphabetActiveKeysContraction -/
namespace FourierSchur.OriginalAlphabet.ActiveKeys
variable [engine : FourierSchur.MainInstall.Source]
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
open Device (gatesWith)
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
variable {V : ∀ z, Circuit (widthPlusWith A C a dual M z (W z))}

open HaarPair (PairSpace)
open PulseAddress.Outer (length time)

def digitWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual) (z w j : ℕ)
    (V : Circuit (widthPlusWith A C a dual M z w)) (h : ℕ) :=
  (List.range (All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z)))).flatMap
    (switchedWith A C a dual M Q z w j V h)

theorem contractionWith {F : Tape.Loader A C a true} {θ' : Times A C a true (Fan.Request.input z)}
    (hQ : Supplied F z θ')
    (hr : Commands.Records A C a true (Fan.Request.input z) θ')
    (hs : Select.Controls A C a true (Fan.Request.input z) θ')
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (L : Sector z k) (R : Sector z l)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hD₁ : 1 ≤ Fan.Request.dim z) (hC : 128*(a+1) ≤ C)
    (dist : Haar.Design (dimension z)) (x : States k l (2^groupBits z) (2^localBits z))
    (hd : dist.Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-(C*cut (Fan.Request.level z) countPower*Fan.Request.level z))))
    (hk : k ≤ dimension z * 2^localBits z) (hl : l ≤ dimension z * 2^localBits z)
    (hn : ‖x‖ = 1) (hx : SetZero x)
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (u : Fin dist.n → Bits (M z)) (hu : Function.Injective u)
    (V : Circuit (widthPlusWith A C a true M z w))
    (hv : CapWith A C a true M z w V t he L R dist u)
    (hj : j ≤ dimension z) :
    let r := selected A C (Fan.Request.input z) t h
    let p := sequence (Fan.Request.level z) (Tape.outer A a+1) (a+1) r
    let B := freshWith A C a true M z w t L R
    ‖run (digitWith A C a true M F z w j V h.val) (B x) -
      B (Duhamel.evolve (pulseFlow k l hj) p 1 x)‖ ≤
      p.length * Real.exp (-(Request.target A a-1)*Fan.Request.level z) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

/- PulseSlotVacuaSpace -/
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua
variable [engine : FourierSchur.MainInstall.Source]
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseRoutePlace (transport transport_apply)
open NandCompiler (zeros ket join)
open GridTensorCore (state state_at read read_at)
open Hot (rows)
open PulseCoordinate (Axis)
open scoped Classical
variable {g r c s a b m n κ : ℕ}

open Fan.Request (depth)
open Rack (groupBits localBits)
open ActiveKeys (widthPlusWith Sector)
open Print (memory)
open Interlock.Packet (ClockInput)
open DigitalPulse.Edge.Dispatch.Coordinate (planeWidth)
open Fan (bytes)
open Port (span)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
variable {A C u : ℝ} {dual : Bool} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c + T c)}
variable {z k l : ℕ}

open HaarFinalParam (bits cut)
open PaddedPhysical (countPower)
open HaarLoops (States)
open RationalPair (library)
open ActiveKeys (dimension clockReady)

attribute [local irreducible] Nat.unpair Print.topRule Print.overhead
theorem stackWith [FourierSchur.MainInstall.Fits engine] (A C u : ℝ) (dual : Bool) (hu : 0 ≤ u)
    {P : Polynomial ℕ} (hA : 0 < A) (ha : (HaarFinalParam.power countPower:ℝ) ≤ u) (z : ℕ)
    (hk : (Fan.Request.input z).1 ≤ Fan.Request.limit z)
    (hl : (Fan.Request.input z).2.1 ≤ Fan.Request.limit z)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (u*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (u*Fan.Request.level z))
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    let V := entranceWith A C u dual hu T Z z
    allowanceWith A C u dual T z + V.length + (dagger V).length ≤
      Fan.Request.limit z * (Print.topRule A C u dual +
        Print.volumeRule * Print.spaceFeeWith (Print.registerRule A u) +
        Print.overhead A u P).eval (Fan.Request.level z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua

/- OriginalAlphabetActiveKeysChannel -/
namespace FourierSchur.OriginalAlphabet.ActiveKeys
variable [engine : FourierSchur.MainInstall.Source]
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
open Device (gatesWith)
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

theorem fresh_distWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (w : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (L : Sector z k) (R : Sector z l)
    (x y : States k l (2^groupBits z) (2^localBits z)) :
    ‖freshWith A C a dual M z w t L R x - freshWith A C a dual M z w t L R y‖ = ‖x-y‖ := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysDigitUniform -/
namespace FourierSchur.OriginalAlphabet.ActiveKeys
variable [engine : FourierSchur.MainInstall.Source]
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
open Device (gatesWith)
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
variable {V : ∀ z, Circuit (widthPlusWith A C a dual M z (W z))}

theorem segment_minWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z h o : ℕ) :
    1 ≤ (segmentWith A C a dual M z h o).length := by sorry

theorem switched_lengthWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlusWith A C a dual M z w)) (h o : ℕ) :
    let f := switchWith A C a dual M z w j (flipped dual z o)
    let p := clockCircuit A C a dual Q (Fan.Request.input z)
    let u := segmentWith A C a dual (prefixSize A C a dual) z h o
    (switchedWith A C a dual M Q z w j V h o).length =
      f.length + (V.length + (p.length + u.length + p.length) + V.length) + f.length := by sorry

theorem switched_minWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlusWith A C a dual M z w)) (h o : ℕ) :
    1 ≤ (switchedWith A C a dual M Q z w j V h o).length := by sorry

theorem digit_uniformWith [FourierSchur.MainInstall.FastWidth engine] (hm : Fast M) (hw : Fast W) (hj : Fast J)
    (hq : Uniform GridPrinter.Request.parameters _ Q) (hv : Uniform parameters _ V)
    (hz : Fast Z) (hh : Fast H) :
    Uniform parameters (fun i => widthPlusWith A C a dual M (Z i) (W (Z i)))
      (fun i => digitWith A C a dual M Q (Z i) (W (Z i)) (J (Z i)) (V (Z i)) (H i)) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysRestricted -/
namespace FourierSchur.OriginalAlphabet.ActiveKeys
variable [engine : FourierSchur.MainInstall.Source]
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
open Device (gatesWith)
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

theorem true_digitWith {F : Tape.Loader A C a true} {θ' : Times A C a true (Fan.Request.input z)}
    (hQ : Supplied F z θ')
    (hr : Commands.Records A C a true (Fan.Request.input z) θ')
    (hs : Select.Controls A C a true (Fan.Request.input z) θ')
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (L : Sector z k) (R : Sector z l)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hD₁ : 1 ≤ Fan.Request.dim z) (hC : 128*(a+1) ≤ C)
    (dist : Haar.Design (dimension z)) (x : States k l (2^groupBits z) (2^localBits z))
    (hd : dist.Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-(C*cut (Fan.Request.level z) countPower*Fan.Request.level z))))
    (hk : k ≤ dimension z * 2^localBits z) (hl : l ≤ dimension z * 2^localBits z)
    (hn : ‖x‖ = 1) (hx : SetZero x)
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (u : Fin dist.n → Bits (M z)) (hu : Function.Injective u)
    (V : Circuit (widthPlusWith A C a true M z w))
    (hv : CapWith A C a true M z w V t he L R dist u)
    (hj : j ≤ dimension z) (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z) :
    let y := selected A C (Fan.Request.input z) t h
    let B := freshWith A C a true M z w t L R
    ‖run (digitWith A C a true M F z w j V h.val) (B x) -
      B (QueryPrecision.evolution (restricted k l hj true) (dimension z:ℕ) y x)‖ ≤
      Real.exp (-(Tape.outer A a)*Fan.Request.level z) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysSwap -/
namespace FourierSchur.OriginalAlphabet.ActiveKeys
variable [engine : FourierSchur.MainInstall.Source]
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
open Device (gatesWith)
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

theorem digit_falseWith (A C a : ℝ) (M : ℕ → ℕ) (F : Tape.Loader A C a false)
    (z w j : ℕ) (V : Circuit (widthPlusWith A C a false M z w)) (h : ℕ) :
    digitWith A C a false M F z w j V h = pulseBodyWith A C a false M F z w V h 0 := by sorry

theorem false_digitWith {F : Tape.Loader A C a false} {θ' : Times A C a false (Fan.Request.input z)}
    (hQ : Supplied F z θ')
    (hr : Commands.Records A C a false (Fan.Request.input z) θ')
    (hs : Select.Controls A C a false (Fan.Request.input z) θ')
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (L : Sector z k) (R : Sector z l)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hD₁ : 1 ≤ Fan.Request.dim z) (hC : 128*(a+1) ≤ C)
    (dist : Haar.Design (dimension z)) (x : States k l (2^groupBits z) (2^localBits z))
    (hd : dist.Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-(C*cut (Fan.Request.level z) countPower*Fan.Request.level z))))
    (hk : k ≤ dimension z * 2^localBits z) (hl : l ≤ dimension z * 2^localBits z)
    (hn : ‖x‖ = 1) (hx : SetZero x)
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (u : Fin dist.n → Bits (M z)) (hu : Function.Injective u)
    (V : Circuit (widthPlusWith A C a false M z w))
    (hv : CapWith A C a false M z w V t he L R dist u)
    (hj : j ≤ dimension z) :
    let y := selected A C (Fan.Request.input z) t h
    let B := freshWith A C a false M z w t L R
    ‖run (digitWith A C a false M F z w j V h.val) (B x) -
      B (QueryPrecision.evolution (restricted k l hj false) (dimension z:ℕ) y x)‖ ≤
      Real.exp (-(Tape.outer A a)*Fan.Request.level z) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end
