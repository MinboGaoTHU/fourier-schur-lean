import Reference.CircuitAssembly.Dense06
import Reference.AlphabetCircuits.ActiveKeysJoint
import Reference.PulseCircuits.PortIntro

-- Main Install Dense08
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Dense pulse assembly with the physical tensor provider selected at the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1400
noncomputable section

/- OriginalAlphabetActiveKeysBundle -/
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

open PulseSlot.Variable (Sectors occupied)
variable {ι : Type*}

open PulseSlot.Variable.Restrict (Raw act)
open PulseSlot.Signed (duration)
open Retained (State evolution)

def branchInputWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (x : Family A C z j) (i : Index A C z) :=
  encodedWith A C a dual M z w i.1 (Stamp.entry i.2) (Stamp.exitWord i.2) hj hw (x i.1 i.2)

def bundleWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (x : Family A C z j) : Space (widthPlusWith A C a dual M z w + annotations A C z) :=
  clean (widthPlusWith A C a dual M z w) (annotations A C z)
    (∑ i, branchInputWith A C a dual M z w hj hw x i)

theorem stamped_caseWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (x : Family A C z j) (i : Index A C z) :
    (stampsWith A C a dual M z w).Stamped (Stamp.tagWord i.2 i.1)
      (branchInputWith A C a dual M z w hj hw x i) := by sorry

theorem branch_joinWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (x y : Family A C z j) (U : Circuit (widthPlusWith A C a dual M z w)) (δ : ℝ) (hδ : 0 ≤ δ)
    (hx : ∀ i : Index A C z,
      ‖run U (branchInputWith A C a dual M z w hj hw x i) -
        branchInputWith A C a dual M z w hj hw y i‖ ≤ ‖x i.1 i.2‖ * δ) :
    let B := bundleWith A C a dual M z w hj hw
    let G := (stampsWith A C a dual M z w).protect U
    ‖run G (B x) - B y‖ ≤ Real.sqrt (∑ t, ‖x t‖^2) * δ ∧
      ‖run (dagger G) (B y) - B x‖ ≤ Real.sqrt (∑ t, ‖x t‖^2) * δ := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysJoint -/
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

open PulseSlot.Variable (Sectors occupied)
variable {ι : Type*}

open PulseSlot.Variable.Restrict (Raw act)
open PulseSlot.Signed (duration)
open Retained (State evolution)

theorem guarded_boundWith (hQ : Supplied Q z θ)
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
    (V : Circuit (widthPlusWith A C a dual M z w))
    (hv : ∀ t (i : Branches z), CapWith A C a dual M z w V t he (Stamp.entry i) (Stamp.exitWord i) dist u)
    (hj : j ≤ Fan.Request.dim z) (hw : Fan.Request.dim z ≤ dimension z) (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z)
    (hp : coefficient A C+1 ≤ Fan.Request.level z)
    (ht : ∀ t, x t ≠ 0 → |PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t| ≤ 1) :
    let B := bundleWith A C a dual M z w (hj.trans hw) hw
    let y := evolveAll A C dual z x
    let G := guardedWith A C a dual M Q z w j V
    let ε := Real.sqrt (∑ t, ‖x t‖^2) * Real.exp (-A*Fan.Request.level z)
    ‖run G (B x) - B y‖ ≤ ε ∧ ‖run (dagger G) (B y) - B x‖ ≤ ε := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysMeter -/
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

open PulseSlot.Variable (Sectors occupied)
variable {ι : Type*}

open Polynomial (X eval_mul eval_add eval_pow eval_X eval_ofNat eval_one)
attribute [local irreducible] Nat.unpair

theorem annotations_leWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :
    annotations A C z ≤ widthPlusWith A C a dual M z w := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

/- PulseSlotPortMasks -/
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
variable [engine : FourierSchur.MainInstall.Source]
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlusWith Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInputWith bundleWith evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extentWith Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

abbrev spanWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :=
  widthPlusWith A C a dual M z w + annotations A C z

def surfaceWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) (t : Clocks A C z) :
    Space (panel z) →ₗᵢ[ℂ] Space (widthPlusWith A C a dual M z w) :=
  (ReachPad (ActiveKeys.extraWith A C a dual M z w)).comp
    ((ReachPad (ActiveKeys.blank_roomWith A C a dual M z)).comp
      (slot (flat (panel z) (ActiveKeys.spectator A C a dual M z))
        (join (zeros (M z)) (clockReady A C a dual (Fan.Request.input z) t))))

theorem masksWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) (t : Clocks A C z)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (hc : matchesDim z j) (x : Family A C z j) :
    (∑ i : Branches z, branchInputWith A C a dual M z w hj hw x (t,i)) =
    surfaceWith A C a dual M z w t (Model.clean (base z) (flags z) (packet hj hw hc (x t))) := by sorry

theorem isolateWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) (t : Clocks A C z)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (hc : matchesDim z j) (v : SourceSpace z j) :
    ActiveKeys.bundleWith A C a dual M z w hj hw (point t v) =
    Model.clean _ (annotations A C z)
      (surfaceWith A C a dual M z w t (Model.clean (base z) (flags z) (packet hj hw hc v))) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

/- OriginalAlphabetActiveKeysLedger -/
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

open PulseSlot.Variable (Sectors occupied)
variable {ι : Type*}

open Polynomial (X eval_mul eval_add eval_pow eval_X eval_ofNat eval_one)
attribute [local irreducible] Nat.unpair

theorem digital_lengthWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlusWith A C a dual M z w))
    {u : ℕ}
    (hu : ∀ i, (unitWith A C a dual (prefixSize A C a dual) z i).length ≤ u) :
    let f := PulseSlot.Variable.Physical.phase (groupBits z) (localBits z) (Fan.Request.limit z) j
    let p := clockCircuit A C a dual Q (Fan.Request.input z)
    (digitalWith A C a dual M Q z w j V).length ≤
      frames A C a dual z * (2*f.length + 2*V.length + 2*p.length) + Series.steps A C a dual z*u := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

/- PulseSlotPortLift -/
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
variable [engine : FourierSchur.MainInstall.Source]
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlusWith Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInputWith bundleWith evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extentWith Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua.Print (clockSpectator clockSpectator_action clockSpectator_length)
open Retained (Timed.clock)

theorem fitClockWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :
    panel z + ActiveKeys.spectator A C a dual M z ≤ spanWith A C a dual M z w := by sorry

theorem fitPanelWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :
    panel z ≤ spanWith A C a dual M z w := by sorry

theorem fitBaseWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :
    base z ≤ spanWith A C a dual M z w := by sorry

def loadWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (V : Circuit (Retained.Timed.clock A C (Fan.Request.input z))) :
    Circuit (spanWith A C a dual M z w) :=
  Vacua.fill (panel z) (fitClockWith A C a dual M z w) (clockSpectator A C a dual M z V)

theorem load_lengthWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (V : Circuit (Retained.Timed.clock A C (Fan.Request.input z))) :
    (loadWith A C a dual M z w V).length = V.length := by sorry

theorem riseWith (a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    {t : Clocks A C z} {V : Circuit (Retained.Timed.clock A C (Fan.Request.input z))}
    (hv : run V (ket (zeros _)) = ket t) (v : Space (panel z)) :
    run (loadWith A C a dual M z w V) (ReachPad (fitPanelWith A C a dual M z w) v) =
      Model.clean _ (annotations A C z) (surfaceWith A C a dual M z w t v) := by sorry

theorem attachWith (a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    {t : Clocks A C z} {V : Circuit (Retained.Timed.clock A C (Fan.Request.input z))}
    (hv : run V (ket (zeros _)) = ket t)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (hc : matchesDim z j) (v : SourceSpace z j) :
    run (loadWith A C a dual M z w V)
      (ReachPad (fitBaseWith A C a dual M z w) (packet hj hw hc v)) =
    ActiveKeys.bundleWith A C a dual M z w hj hw (point t v) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Main Install Dense09
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Dense pulse assembly with the physical tensor provider selected at the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1400
noncomputable section

/- OriginalAlphabetActiveKeysInvoice -/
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

open PulseSlot.Variable (Sectors occupied)
variable {ι : Type*}

open Polynomial (X eval_mul eval_add eval_pow eval_X eval_ofNat eval_one)
attribute [local irreducible] Nat.unpair

open PulseSlot.Variable.Physical.Vacua.Print (unit_budgetWith volumeRule gateFee registerRule)

theorem raw_chargeWith (M : ℕ → ℕ) (z w : ℕ)
    (V : Circuit (widthPlusWith A C a dual M z w))
    (P : Polynomial ℕ) (hV : widthPlusWith A C a dual M z w + V.length + V.length ≤
      Fan.Request.limit z * P.eval (Fan.Request.level z)) :
    2*V.length ≤ Fan.Request.limit z * P.eval (Fan.Request.level z) ∧
    annotations A C z ≤ Fan.Request.limit z * P.eval (Fan.Request.level z) := by sorry

theorem printed_billWith (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlusWith A C a dual M z w))
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Fan.Request.level z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
 :
    let W := volumeRule * gateFee (registerRule A a)
    let f := PulseSlot.Variable.Physical.phase (groupBits z) (localBits z) (Fan.Request.limit z) j
    let p := clockCircuit A C a dual Q (Fan.Request.input z)
    (guardedWith A C a dual M Q z w j V).length ≤ annotations A C z*12 +
      (frames A C a dual z * (2*f.length + 2*V.length + 2*p.length) + Series.steps A C a dual z*
        (Fan.Request.limit z*W.eval (Fan.Request.level z) + (slots z * Request.rounds z) *
          (trigger (gatesWith A a z)).length)) := by sorry

theorem guarded_feeWith (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlusWith A C a dual M z w))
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
    (hV : widthPlusWith A C a dual M z w + V.length + V.length ≤
      Fan.Request.limit z * P.eval (Fan.Request.level z)) :
    (guardedWith A C a dual M Q z w j V).length ≤
      Fan.Request.limit z * (12*P + Series.tariff A C a dual*(2*parityRule + P +
        (2:Polynomial ℕ)*Commands.polynomial A C a dual + volumeRule * gateFee (registerRule A a))).eval (Fan.Request.level z) +
        invocations A C a dual z * (trigger (gatesWith A a z)).length := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

/- PulseSlotPortDefect -/
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
variable [engine : FourierSchur.MainInstall.Source]
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlusWith Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInputWith bundleWith evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extentWith Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open PulseCompact (defect)
open Retained (Timed.precision)
open PulseSlot.Signed (duration)

theorem row_normWith (a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    {t : Clocks A C z} {V : Circuit (Retained.Timed.clock A C (Fan.Request.input z))}
    (hv : run V (ket (zeros _)) = ket t)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (hc : matchesDim z j) (v : SourceSpace z j) (U : Circuit (spanWith A C a dual M z w)) :
    let F := Interlock.close (loadWith A C a dual M z w V) U
    let x := packet hj hw hc v
    let y := packet hj hw hc
      (Restrict.act dual (PulseSlot.Signed.duration (Retained.Timed.precision A C (Fan.Request.input z)) t) v)
    let h := fitBaseWith A C a dual M z w
    let L := ActiveKeys.bundleWith A C a dual M z w hj hw
    let r := point t v
    let s := evolveAll A C dual z r
    ‖defect F h x y‖ = ‖run U (L r) - L s‖ ∧
    ‖defect (dagger F) h y x‖ = ‖run (dagger U) (L s) - L r‖ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

/- OriginalAlphabetActiveKeysMachine -/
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

abbrev machineWidthWith (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) :=
  allowanceWith A C a dual T z + annotations A C z

def machineWith (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a)
    (T : ℕ → ℕ) (Z₀ : ∀ c, Circuit (2*c + T c)) (Q : Tape.Loader A C a dual) (J : ℕ → ℕ) (z : ℕ) :
    Circuit (machineWidthWith A C a dual T z) :=
  guardedWith A C a dual (Vacua.Print.memory a) Q z (Vacua.Print.extra A a T z) (J z)
    (entranceWith A C a dual ha T Z₀ z)

theorem machine_uniformWith [FourierSchur.MainInstall.FastWidth engine] (ha : 0 ≤ a) (ht : Fast T)
    (hz : Uniform parameters _ Z₀) (hq : Uniform GridPrinter.Request.parameters _ Q) (hj : Fast J) :
    let N := machineWidthWith A C a dual T
    let U := machineWith A C a dual ha T Z₀ Q J
    Fast N ∧ Uniform parameters N U ∧ Uniform parameters N (fun z => dagger (U z)) := by sorry

theorem machine_traceWith (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a)
    (T : ℕ → ℕ) (Z₀ : ∀ c, Circuit (2*c + T c)) (Q : Tape.Loader A C a dual) (J : ℕ → ℕ) (z : ℕ) :
    let U := machineWith A C a dual ha T Z₀ Q J z
    let F := trigger (gatesWith A a z)
    let n := invocations A C a dual z
    Trace F U n ∧ Trace (dagger F) (dagger U) n := by sorry

def assemblyWith (A a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (hj : j ≤ Fan.Request.dim z) (x : Family A (precisionFactor a) z j) :
    Space (machineWidthWith A (precisionFactor a) a dual T z) :=
  bundleWith A (precisionFactor a) a dual (Vacua.Print.memory a) z (Vacua.Print.extra A a T z)
    (hj.trans (has_room z)) (has_room z) x

end FourierSchur.OriginalAlphabet.ActiveKeys

/- PulseSlotPortGenerator -/
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
variable [engine : FourierSchur.MainInstall.Source]
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlusWith Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInputWith bundleWith evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extentWith Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open SmallUniform (indexed uniform_reindex)
open Query.Wire (timeLoad timeWord)
open Retained (weight weight_bound)
open EffectiveLibraryBits EffectiveLibraryTime
variable {W B : ℕ → ℕ}
variable {U : ∀ z, Circuit (spanWith A C a dual M z (W z))}

theorem span_fastWith [FourierSchur.MainInstall.FastWidth engine] (A C a : ℝ) (dual : Bool) (hm : Fast M) (hw : Fast W) :
    Fast (fun z => spanWith A C a dual M z (W z)) := by sorry

def writeWith (A C a : ℝ) (dual : Bool) (M W B : ℕ → ℕ) (z i : ℕ) :=
  loadWith A C a dual M z (W z) (timeLoad (precision A C z) (B z) i)

theorem write_uniformWith [FourierSchur.MainInstall.FastWidth engine] (A C a : ℝ) (dual : Bool) (hm : Fast M) (hw : Fast W) (hb : Fast B) :
    Uniform parameters _ (indexed (writeWith A C a dual M W B)) := by sorry

def rowWith (A C a : ℝ) (dual : Bool) (M W B : ℕ → ℕ)
    (U : ∀ z, Circuit (spanWith A C a dual M z (W z))) (z i : ℕ) :=
  Interlock.close (writeWith A C a dual M W B z i) (U z)

theorem row_uniformWith [FourierSchur.MainInstall.FastWidth engine] (hm : Fast M) (hw : Fast W) (hb : Fast B) (hu : Uniform parameters _ U) :
    let R := rowWith A C a dual M W B U
    Uniform parameters _ (indexed R) ∧
      Uniform parameters _ (indexed (fun z i => dagger (R z i))) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

/- PulseSlotWireMachineSpace -/
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
variable [engine : FourierSchur.MainInstall.Source]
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

def machineWidthWith (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (dual : Bool) (z : ℕ) :=
  ActiveKeys.machineWidthWith (fanAccuracy A r) (Vacua.precisionFactor u) u dual T (fan z)

def machineWorkWith (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (dual : Bool) (z : ℕ) :=
  fanWidthWith A r u T dual z + (2*fanBits A r u z+4)

theorem machine_splitWith (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (dual : Bool) (z : ℕ) :
    dataWidth (sites z) (high z) (low z)+machineWorkWith A r u T dual z =
      machineWidthWith A r u T dual z := by sorry

theorem machineWork_fastWith [FourierSchur.MainInstall.FastWidth engine] (A : ℝ) (r : ℕ) (u : ℝ) (ht : Fast T) (dual : Bool) :
    Fast (machineWorkWith A r u T dual) := by sorry

theorem machineWidth_boundWith (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (dual : Bool) (z : ℕ) :
    machineWidthWith A r u T dual z ≤ 2 * fanWidthWith A r u T dual z := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

/- PulseSlotPortTransport -/
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
variable [engine : FourierSchur.MainInstall.Source]
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlusWith Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInputWith bundleWith evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extentWith Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open SmallUniform (indexed uniform_reindex)
open Query.Wire (timeLoad timeWord)
open Retained (weight weight_bound)
open EffectiveLibraryBits EffectiveLibraryTime
variable {W B : ℕ → ℕ}
variable {U : ∀ z, Circuit (spanWith A C a dual M z (W z))}

open PulseCompact (defect)

theorem translateWith (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (hc : matchesDim z j) (hb : B z ≤ precision A C z) (i : Fin (B z+2)) (v : SourceSpace z j)
    (δ : ℝ)
    (hg : ∀ x : Family A C z j,
      (∀ y, x y ≠ 0 → |Signed.duration (precision A C z) y| ≤ 1) →
      let L := ActiveKeys.bundleWith A C a dual M z (W z) hj hw
      let y := evolveAll A C dual z x
      let ε := Real.sqrt (∑ t, ‖x t‖^2) * δ
      ‖run (U z) (L x) - L y‖ ≤ ε ∧ ‖run (dagger (U z)) (L y) - L x‖ ≤ ε) :
    let F := rowWith A C a dual M W B U z i.val
    let x := packet hj hw hc v
    let y := packet hj hw hc (Restrict.act dual (weight (B z) i) v)
    let h := fitBaseWith A C a dual M z (W z)
    ‖defect F h x y‖ ≤ ‖v‖*δ ∧ ‖defect (dagger F) h y x‖ ≤ ‖v‖*δ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

/- OriginalAlphabetActiveKeysMachineBound -/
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

theorem machine_boundWith (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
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
    let B := assemblyWith A a dual T z hj
    let y := evolveAll A (precisionFactor a) dual z x
    let G := machineWith A (precisionFactor a) a dual ha₀ T Z₀ Q J z
    let ε := Real.sqrt (∑ t, ‖x t‖^2) * Real.exp (-A*Fan.Request.level z)
    ‖run G (B x) - B y‖ ≤ ε ∧ ‖run (dagger G) (B y) - B x‖ ≤ ε := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end
