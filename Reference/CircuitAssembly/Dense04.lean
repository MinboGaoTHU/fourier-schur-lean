import Reference.CircuitAssembly.Dense03
import Reference.PulseCircuits.WireRows
import Reference.PulseCircuits.VacuumCapacity

-- Main Install Dense04
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Dense pulse assembly with the physical tensor provider selected at the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1400
noncomputable section

/- OriginalAlphabetActiveKeysParityUniform -/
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

theorem onWords_uniformWith [FourierSchur.MainInstall.FastWidth engine] (A C a : ℝ) (dual : Bool) (hm : Fast M) (hw : Fast W) (hz : Fast Z)
    {F : ∀ i, Circuit (rawWidth (Z i))} (hf : Uniform parameters _ F) :
    Uniform parameters (fun i => widthPlusWith A C a dual M (Z i) (W (Z i)))
      (fun i => onWordsWith A C a dual M (Z i) (W (Z i)) (F i)) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

/- PulseSlotVacuaPrintRouteRequest -/
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
variable [engine : FourierSchur.MainInstall.Source]
open PulseRoute (widthN)
open DigitalPulse.Edge (ticks)
open OriginalAlphabet.Fan
open OriginalAlphabet.Fan.Request (input depth rank)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits workspaceWith)
open OriginalAlphabet.ClockLift.Request (capacity rounds)
open HaarFinalParam (power degree)
open PaddedPhysical (countPower)
open Polynomial (X eval_X eval_C eval_mul eval_add eval_pow eval_ofNat eval_one)
variable {K p w g b q c r N R : ℕ}

open OriginalAlphabet (designCoefficient)
open OriginalAlphabet.PulseAddress (slope)
open DigitalPulse.Edge.Dispatch.Coordinate.Inline.Rates (addresses)
open OriginalAlphabet.ClockLift.Device (cap)
open OriginalAlphabet.ClockLift.Request (rate rate_pos digit_count capacity_le room rounds_pos)
attribute [local irreducible] Nat.unpair
variable {A a : ℝ} {z : ℕ}

theorem addresses_leWith [FourierSchur.MainInstall.Fits engine] (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Request.level z) (hD : (Request.dim z:ℝ) ≤ Real.exp (a*Request.level z))
    (hK : (Request.limit z:ℝ) ≤ Real.exp (a*Request.level z)) :
    let R₀ := 4*(addressDepth A a z + 1)
    widthN (Request.limit z + Request.slots z*(OriginalAlphabet.ClockLift.Request.capacity z)^2) ≤ R₀ ∧
    groupBits z+2 ≤ R₀ ∧ localBits z+1 ≤ R₀ ∧ ticks (depth A a z) ≤ R₀ ∧
    workspaceWith A a z ≤ (OriginalAlphabet.ClockLift.Request.capacity z)^2*deviceFeeWith R₀ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

/- PulseSlotVacuaBudget -/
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

attribute [local irreducible] Nat.unpair
variable {P : Polynomial ℕ}

theorem gate_countWith (A C u : ℝ) (dual : Bool) (hu : 0 ≤ u) (z : ℕ) :
    (entranceWith A C u dual hu T Z z).length =
      (Print.sampler A C u dual hu z).length + (Print.gaussian A u T Z z).length := by sorry

attribute [local irreducible] Print.samplerRule Print.overhead Print.seedRule Fan.Request.limit Fan.Request.level

end FourierSchur.PulseSlot.Variable.Physical.Vacua

/- OriginalAlphabetActiveKeysSwitched -/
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

def switchWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w j : ℕ) (s : Bool) :
    Circuit (widthPlusWith A C a dual M z w) :=
  if s then onWordsWith A C a dual M z w
    (PulseSlot.Variable.Physical.phase (groupBits z) (localBits z) (Fan.Request.limit z) j) else []

def switchedWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual) (z w j : ℕ)
    (V : Circuit (widthPlusWith A C a dual M z w)) (h o : ℕ) :=
  Interlock.close (switchWith A C a dual M z w j (flipped dual z o))
    (pulseBodyWith A C a dual M Q z w V h o)

theorem switch_uniformWith [FourierSchur.MainInstall.FastWidth engine] (A C a : ℝ) (dual : Bool) (hm : Fast M) (hw : Fast W)
    (hj : Fast J) (hz : Fast Z) (ho : Fast O) :
    Uniform parameters (fun i => widthPlusWith A C a dual M (Z i) (W (Z i)))
      (fun i => switchWith A C a dual M (Z i) (W (Z i)) (J (Z i)) (flipped dual (Z i) (O i))) := by sorry

theorem switched_uniformWith [FourierSchur.MainInstall.FastWidth engine] (hm : Fast M) (hw : Fast W) (hj : Fast J)
    (hq : Uniform GridPrinter.Request.parameters _ Q)
    (hv : Uniform parameters _ V)
    (hz : Fast Z) (hh : Fast H) (ho : Fast O) :
    Uniform parameters (fun i => widthPlusWith A C a dual M (Z i) (W (Z i)))
      (fun i => switchedWith A C a dual M Q (Z i) (W (Z i)) (J (Z i)) (V (Z i)) (H i) (O i)) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysReflection -/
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

theorem switch_freshWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (w : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (L : Sector z k) (R : Sector z l)
    (hj : j ≤ dimension z) (f : Bool) (x : States k l (2^groupBits z) (2^localBits z)) :
    let B := freshWith A C a dual M z w t L R
    run (switchWith A C a dual M z w j f) (B x) =
      if f then B (parity k l (dimension z) (inside hj) x) else B x := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

/- PulseSlotVacuaPrintRouteBudget -/
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
variable [engine : FourierSchur.MainInstall.Source]
open PulseRoute (widthN)
open DigitalPulse.Edge (ticks)
open OriginalAlphabet.Fan
open OriginalAlphabet.Fan.Request (input depth rank)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits workspaceWith)
open OriginalAlphabet.ClockLift.Request (capacity rounds)
open HaarFinalParam (power degree)
open PaddedPhysical (countPower)
open Polynomial (X eval_X eval_C eval_mul eval_add eval_pow eval_ofNat eval_one)
variable {K p w g b q c r N R : ℕ}

open OriginalAlphabet (designCoefficient)
open OriginalAlphabet.PulseAddress (slope)
open DigitalPulse.Edge.Dispatch.Coordinate.Inline.Rates (addresses)
open OriginalAlphabet.ClockLift.Device (cap)
open OriginalAlphabet.ClockLift.Request (rate rate_pos digit_count capacity_le room rounds_pos)
attribute [local irreducible] Nat.unpair
variable {A a : ℝ} {z : ℕ}

open OriginalAlphabet.Fan.Request (slots_pos)
open OriginalAlphabet.ActiveKeys (space)

abbrev workWidthWith (A a : ℝ) (z : ℕ) :=
  space (Request.limit z) (Request.slots z) (groupBits z) (localBits z)
    (OriginalAlphabet.ClockLift.Request.capacity z) (rounds z) (depth A a z) (workspaceWith A a z)

attribute [local irreducible] volumeTerm spaceFeeWith registerRule

theorem product_feeWith {s W V x : ℕ} (L : ℕ) (P Q : Polynomial ℕ)
    (hs : s ≤ V * spaceFeeWith x) (hV : V ≤ W*P.eval L) (hx : Q.eval L = x) :
    s ≤ W*(P * spaceFeeWith Q).eval L := by sorry

theorem work_budgetWith [FourierSchur.MainInstall.Fits engine] (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Request.level z) (hD : (Request.dim z:ℝ) ≤ Real.exp (a*Request.level z))
    (hK : (Request.limit z:ℝ) ≤ Real.exp (a*Request.level z)) :
    workWidthWith A a z ≤ Request.limit z * (volumeRule * spaceFeeWith (registerRule A a)).eval (Request.level z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

/- OriginalAlphabetActiveKeysBranch -/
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

theorem branchWith {F : Tape.Loader A C a true} {θ' : Times A C a true (Fan.Request.input z)}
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
    (o : Fin (All.outer (Tape.outer A a) a true (Tape.request (Fan.Request.input z))))
    (u : Fin dist.n → Bits (M z)) (hu : Function.Injective u)
    (V : Circuit (widthPlusWith A C a true M z w))
    (hv : CapWith A C a true M z w V t he L R dist u)
    (hj : j ≤ dimension z) :
    let r := selected A C (Fan.Request.input z) t h
    let y := PulseAddress.Outer.time (Fan.Request.level z) (Tape.outer A a+1) (a+1) r o.val
    let b := PulseAddress.Outer.label (PulseAddress.Outer.switch (Fan.Request.level z) o.val)
    let B := freshWith A C a true M z w t L R
    ‖run (switchedWith A C a true M F z w j V h.val o.val) (B x) -
      B ((pulseFlow k l hj).P b y x)‖ ≤
      Real.exp (-(Request.target A a-1)*Fan.Request.level z) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

/- PulseSlotVacuaPrintTotal -/
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
variable [engine : FourierSchur.MainInstall.Source]
open PulseRoute (widthN)
open DigitalPulse.Edge (ticks)
open OriginalAlphabet.Fan
open OriginalAlphabet.Fan.Request (input depth rank)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits workspaceWith)
open OriginalAlphabet.ClockLift.Request (capacity rounds)
open HaarFinalParam (power degree)
open PaddedPhysical (countPower)
open Polynomial (X eval_X eval_C eval_mul eval_add eval_pow eval_ofNat eval_one)
variable {K p w g b q c r N R : ℕ}

open OriginalAlphabet (designCoefficient)
open OriginalAlphabet.PulseAddress (slope)
open DigitalPulse.Edge.Dispatch.Coordinate.Inline.Rates (addresses)
open OriginalAlphabet.ClockLift.Device (cap)
open OriginalAlphabet.ClockLift.Request (rate rate_pos digit_count capacity_le room rounds_pos)
attribute [local irreducible] Nat.unpair
variable {A a : ℝ} {z : ℕ}

open Model
open OriginalAlphabet.ActiveKeys (widthPlusWith)
attribute [local irreducible] volumeTerm spaceFeeWith registerRule topRule overhead

theorem tape_widthWith (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) :
    widthPlusWith A C a dual (memory a) z (extra A a T z) =
      topWidth A C a dual z + workWidthWith A a z + extra A a T z := by sorry

theorem total_budgetWith [FourierSchur.MainInstall.Fits engine] (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a)
    {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}
    (hA : 0 < A) (hu : (power countPower:ℝ) ≤ a) (z : ℕ)
    (hk : (input z).1 ≤ Request.limit z) (hl : (input z).2.1 ≤ Request.limit z)
    (hL : 240 ≤ Request.level z) (hd : 1 ≤ Request.dim z)
    (hD : (Request.dim z:ℝ) ≤ Real.exp (a*Request.level z))
    (hK : (Request.limit z:ℝ) ≤ Real.exp (a*Request.level z))
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    let V := (sampler A C a dual ha z).length + (gaussian A a T Z z).length
    widthPlusWith A C a dual (memory a) z (extra A a T z) + V + V ≤
      Request.limit z * (topRule A C a dual + (volumeRule * spaceFeeWith (registerRule A a)) +
      overhead A a P).eval (Request.level z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

/- PulseSlotVacuaCap -/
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

attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size

theorem capWith (A C u : ℝ) (dual : Bool) (hu : 0 ≤ u) (z : ℕ)
    (hL : 240 ≤ Fan.Request.level z) (t : ClockInput A C (Fan.Request.input z))
    (he : Fan.Request.slots z = 2^groupBits z)
    (L : ActiveKeys.Sector z k) (R : ActiveKeys.Sector z l)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ActiveKeys.CapWith A C u dual (memory u) z (Print.extra A u T z)
      (entranceWith A C u dual hu T Z z) t he L R (design u z hL) (key u z hL) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end
