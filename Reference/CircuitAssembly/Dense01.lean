import Reference.Workspace.Step
import Reference.AlphabetCircuits.ActiveKeysPaidLeft
import Reference.CircuitAssembly.Budget
import Reference.TensorPowers.SegmentBatch
import Reference.TensorPowers.SegmentRoute
import Reference.Interactions.LedgerChosen
import Reference.Workspace.Ledger
import Reference.Uniformity.PositiveVariableMiddleFigureOrder
import Reference.CircuitAssembly.GroverBundle
import Reference.CircuitPrimitives.SmallPrepareCircuit

-- Main Install Dense01
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Dense pulse assembly with the physical tensor provider selected at the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1400
noncomputable section

/- OriginalAlphabetGroupRack -/
namespace FourierSchur.OriginalAlphabet.ClockLift.Rack
variable [engine : FourierSchur.MainInstall.Source]
open Model Control
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan.Request
open Request (capacity capacity_fast rounds rounds_fast population population_fast labels labels_fast
  alphabet alphabet_fast rounds_pos base base_fast)
open GridPrinter.Request (Input)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace)
open Device (gatesWith tapeWidthWith)
variable {A C a : ℝ} {dual flip side : Bool}
variable {z : ℕ} {Z : Request → ℤ} {V : ∀ x, Circuit (Port.size A C a dual x)}

def workspaceWith (A a : ℝ) (z : ℕ) := tapeWidthWith A a z+tapeWidthWith A a z

theorem workspace_fastWith [FourierSchur.MainInstall.FastWidth engine] (A a : ℝ) : Fast (workspaceWith A a) := by sorry

end FourierSchur.OriginalAlphabet.ClockLift.Rack

/- OriginalAlphabetCoherentBound -/
namespace FourierSchur.OriginalAlphabet.Coherent
variable [engine : FourierSchur.MainInstall.Source]
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

open Port (span)
open Fan (bytes)
open BitCircuit (code)
open GridTensorCore (read)

variable {r : ℕ}

open Retained
open GridPrinter.Request (Input)
open Interlock (Packet)
open Interlock.Packet (Times ClockInput)
open PulseAddress.Bank
variable {A C a : ℝ} {dual side : Bool} {x : Input}
variable {θ : Times A C a dual x}

open Fan.Request
open ClockLift.Request (population capacity alphabet)
open Rack (block groupBits localBits)
open Interlock (raw beginAt payload patch atWord)
open Interlock.Packet (Matrices)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
variable {z i : ℕ}

open Device (gatesWith)
open Interlock.Packet (DataState)
variable {θ' : Times A C a dual (Fan.Request.input z)}

open Interlock.Packet (Grid view)
open PulseSlot (GridAmplitudes)
open Dispatch (Pair)
open PulseCoordinate (Axis)

open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open PulseSlot (wavesLeft wavesRight)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed

theorem gateWith (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z)) :
    Request.guaranteed coeff A a z H.1 (gatesWith A a z) := by sorry

end FourierSchur.OriginalAlphabet.Coherent

/- OriginalAlphabetActiveKeysFlow -/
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

def extentWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ) :=
  total (limit z) (groupBits z) (localBits z) (M z) (Fan.Request.count A C a dual z)
    (slots z) (capacity z) (Request.rounds z) (depth A a z) (Rack.workspaceWith A a z)

def unitWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z i : ℕ) : Circuit (extentWith A C a dual M z) :=
  step (limit z) (groupBits z) (localBits z) (M z) (capacity z) (Request.rounds z) (depth A a z)
    (slots_pos z) (Series.atTime A C a dual (Fan.Request.input z) i)
    (Series.label A C a dual (Fan.Request.input z) i) (trigger (gatesWith A a z))

theorem extent_fastWith [FourierSchur.MainInstall.FastWidth engine] (A C a : ℝ) (dual : Bool) (hm : Fast M) : Fast (extentWith A C a dual M) := by sorry

theorem unit_uniformWith [FourierSchur.MainInstall.FastWidth engine] (A C a : ℝ) (dual : Bool) (hm : Fast M) :
    Uniform parameters _ (indexed (unitWith A C a dual M)) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysFull -/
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

theorem unit_lengthWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z i : ℕ) :
    1 ≤ (unitWith A C a dual M z i).length := by sorry

theorem unit_callsWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z i : ℕ) :
    Trace (trigger (gatesWith A a z)) (unitWith A C a dual M z i) (slots z * Request.rounds z) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysUnrestricted -/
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

def enterWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (he : slots z = 2^groupBits z) (u : Bits (M z)) (L : Sector z k) (R : Sector z l)
    (v : Wave k l z) : Space (extentWith A C a dual M z) :=
  signal (c:=depth A a z) (n:=Fan.Request.count A C a dual z)
    L R (capacity z) (Request.rounds z) (Rack.workspaceWith A a z) he u
    (Port.snapshot A C a dual (Fan.Request.input z) t θ) false v

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysInstrument -/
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

theorem instrumentWith (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z)) :
    ∃ h : RowMove.Matrix.inside (limit z) (rank z) (capacity z) (depth A a z) ≤
      RowMove.Matrix.extent (limit z) (rank z) (capacity z) (Request.rounds z)
        (depth A a z) (Rack.workspaceWith A a z),
      rated (w:=localBits z) (Request.room z H.1) (Request.two z H.1)
        (trigger (gatesWith A a z)) h (Request.error A a z) (2^groupBits z) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysPhase -/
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

def packetWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ)
    (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (u : Bits (M z)) (L : Sector z k) (R : Sector z l) (dist : Haar.Design (dimension z))
    (v : States k l (2^groupBits z) (2^localBits z)) (j : Fin dist.n) : Space (extentWith A C a dual M z) :=
  enterWith A C a dual M z θ t he u L R
    ((preparation k l (2^groupBits z) (2^localBits z) dual dist v) j)

def phaseWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ)
    (t : ClockInput A C (Fan.Request.input z))
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (o : Fin (All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z)))) : Circuit (extentWith A C a dual M z) :=
  execute (limit z) (groupBits z) (localBits z) (M z) (capacity z)
    (Request.rounds z) (depth A a z) (slots_pos z)
    (location A C a dual (Fan.Request.input z) h o) (trigger (gatesWith A a z)) (Fan.Request.level z)
    (Request.target A a) a dual (Select.chosenTime A C a dual (Fan.Request.input z) t h o)

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysRealized -/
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

theorem realizedWith (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (u : Bits (M z)) (L : Sector z k) (R : Sector z l)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hD₁ : 1 ≤ Fan.Request.dim z) (hC : 128*(a+1) ≤ C)
    (dist : Haar.Design (dimension z)) (x : I → States k l (2^groupBits z) (2^localBits z))
    (hd : dist.Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-(C*cut (Fan.Request.level z) countPower*Fan.Request.level z))))
    (hk : k ≤ dimension z * 2^localBits z) (hl : l ≤ dimension z * 2^localBits z)
    (hn : HasSum (fun i => ‖x i‖^2) 1) (hx : ∀ i, SetZero (x i))
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (o : Fin (All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z)))) :
    let y := Select.chosenTime A C a dual (Fan.Request.input z) t h o
    let Y := QueryPrecision.evolution (blockHamiltonian k l (dimension z) dual) (dimension z:ℕ) y
    let J := packetWith A C a dual M z θ t he u L R dist
    CircuitBound (phaseWith A C a dual M z t h o) (fun i j => J (x i) j)
      (fun i j => J (Y (x i)) j) (Real.exp (-(Request.target A a)*Fan.Request.level z)) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysSegment -/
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

def sliceWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z h o : ℕ) : Circuit (extentWith A C a dual M z) :=
  (List.range (PulseAddress.total (Fan.Request.level z))).flatMap
    (fun j => unitWith A C a dual M z (base A a dual z h o+j))

def segmentWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z h o : ℕ) : Circuit (extentWith A C a dual M z) :=
  (List.range (Series.repeats A a (Fan.Request.input z))).flatMap (fun _ => sliceWith A C a dual M z h o)

theorem segment_eqWith (M : ℕ → ℕ) (t : ClockInput A C (Fan.Request.input z))
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (o : Fin (All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z)))) (hn : 0 < Series.repeats A a (Fan.Request.input z)) :
    segmentWith A C a dual M z h.val o.val = phaseWith A C a dual M z t h o := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysSegmentUniform -/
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

variable {Z H O : ℕ → ℕ}

theorem slice_uniformWith [FourierSchur.MainInstall.FastWidth engine] (A C a : ℝ) (dual : Bool) (hm : Fast M)
    (hz : Fast Z) (hh : Fast H) (ho : Fast O) :
    Uniform parameters (fun z => extentWith A C a dual M (Z z))
      (fun z => sliceWith A C a dual M (Z z) (H z) (O z)) := by sorry

theorem segment_uniformWith [FourierSchur.MainInstall.FastWidth engine] (A C a : ℝ) (dual : Bool) (hm : Fast M)
    (hz : Fast Z) (hh : Fast H) (ho : Fast O) :
    let U := fun z => segmentWith A C a dual M (Z z) (H z) (O z)
    Uniform parameters (fun z => extentWith A C a dual M (Z z)) U ∧
      Uniform parameters (fun z => extentWith A C a dual M (Z z)) (fun z => dagger (U z)) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Main Tensor Ledger
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Polynomial bound for all local fees at once, including subcalls at length one. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open SchurFront (VariableInput)
open TensorCall (Input Sample controlled exactInput exactOutput)
open ShearGatesWords (Block)
open DigitalPulse.Edge.Binary (matrix result)
open scoped Classical ShearGatesPhysical
variable {m n N i j t l a p d k q : ℕ} {δ η ε : ℝ}
variable {f g h u b : ℕ → ℕ}

open ShearGatesBudget (parameter)
open LabelConversion (digits)
open SmallValid (bits)
open ElementarySize (IsPolynomial const index)
open Segment (rent)

def radix (a p q : ℕ) := parameter a p (cutoff a q)

theorem radix_base (a p q : ℕ) :
    p ≤ radix a p q ∧ scale a q ≤ radix a p q ∧
    2*bits a + 1 ≤ radix a p q ∧ digits q+3 ≤ radix a p q := by sorry

theorem radix_digits (a p q : ℕ) :
    digits (a^2) ≤ radix a p q ∧ digits (6*q) ≤ radix a p q := by sorry

def workFee (k : ℕ) := psClockFrontFee psDecoderFee 327000000 5 (2*k+6)
theorem work_poly : IsPolynomial workFee := by sorry

theorem work_bound (ha : 2 ≤ a) (hl : l ≤ a^2) (p q : ℕ) :
    pvCost l a q ≤ a^2 * (radix a p q + 1) * workFee (radix a p q) := by sorry

def localFee (k : ℕ) := 4*(2*k)+2*(3*((k+1)*workFee k)+16*k)+2*(10^15*k^5)+
  (17*(2*k+(k+k))+1092*(k+1)+58)

theorem local_poly : IsPolynomial localFee := by sorry

theorem local_bound (ha : 2 ≤ a) (hl : l ≤ a^2) (p q : ℕ) :
    bodyCharge l a p q + rent (a^2) a p ≤ a^2 * localFee (radix a p q) := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Finish
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Selective final interval with zero wire and gate surcharge for an empty remainder. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open SchurFront (VariableInput)
open TensorCall (Input Sample controlled exactInput exactOutput)
open ShearGatesWords (Block)
open DigitalPulse.Edge.Binary (matrix result)
open scoped Classical ShearGatesPhysical
variable {m n N i j t l a p d k q : ℕ} {δ η ε : ℝ}
variable {f g h u b : ℕ → ℕ}

namespace Segment
open Tableaux (Word)
open Matrix
open DigitalPulse.Edge.Series.Tests.Factors (act tensor Table multiply mass identity)
open ShearGatesAccuracy (target)
open ShearGatesNumbers (decode)
open scoped Matrix.Norms.L2Operator
variable {o s r : ℕ}

open NandCompiler (join ket join_left join_right left right)
open BitCircuit (code)
open SmallValid (bits)
open LabelConversion (digits)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt)
variable {w z : ℕ} {O S L A P R : ℕ → ℕ}

def finishSpace (u : Bool) (n m : ℕ) := pvSelectWidth u (n+m) n

def finish (u : Bool) (C : Circuit n) (D : Circuit m) : Circuit (finishSpace u n m) :=
  pvSelect u (pvTie C D) C

theorem finish_uniform {v : ℕ → Bool} {C : ∀ i, Circuit (f i)} {D : ∀ i, Circuit (g i)}
    (hv : Fast v) (hc : Uniform parameters f C) (hd : Uniform parameters g D) :
    Uniform parameters (fun i => finishSpace (v i) (f i) (g i))
      (fun i => finish (v i) (C i) (D i)) := by sorry

theorem finish_fast {v : ℕ → Bool} (hv : Fast v) (hf : Fast f) (hg : Fast g) :
    Fast (fun i => finishSpace (v i) (f i) (g i)) := by sorry

theorem finish_cost (u : Bool) (C : Circuit n) (D : Circuit m) :
    finishSpace u n m + (finish u C D).length =
      n + C.length + (if u then m+D.length else 0) := by sorry

theorem finish_action {u : Bool} {ha : 2 ≤ a} {C : Circuit n} {D : Circuit m}
    (h : Walk l p d ha 0 i C δ) (he : u = false → i = l)
    (ht : u = true → Walk l p d ha i l D ε) :
    acts l p d ha (finish u C D) (δ + if u then ε else 0) := by sorry

def lastSize (l s : ℕ) := max 1 (l%s)
def hasRest (l s : ℕ) := decide (0 < l%s)

theorem last_pos (l s : ℕ) : 0 < lastSize l s := by sorry

theorem last_fit (hs : 0 < s) (hl : s ≤ l) :
    l - lastSize l s + lastSize l s ≤ l := by sorry

theorem last_equal (h : hasRest l s = true) : lastSize l s = l%s := by sorry

theorem last_first (h : hasRest l s = true) : l - lastSize l s = l/s*s := by sorry

theorem last_end (h : hasRest l s = false) : l/s*s = l := by sorry

section

variable (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (hl : s ≤ l)

abbrev restSpace (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (hl : s ≤ l) (m : ℕ) :=
  slabSpace hp ha (last_pos l s) (last_fit hs hl) m

def rest (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (hl : s ≤ l) (D : Circuit m) :
    Circuit (restSpace hp ha hs hl m) :=
  slab hp ha (last_pos l s) (last_fit hs hl) D

abbrev stripSpace (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (hl : s ≤ l) (n m : ℕ) :=
  finishSpace (hasRest l s) (bank hp ha hs hl n) (restSpace hp ha hs hl m)

def strip (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (hl : s ≤ l)
    (C : Circuit n) (D : Circuit m) : Circuit (stripSpace hp ha hs hl n m) :=
  finish (hasRest l s) (batch hp ha hs hl C) (rest hp ha hs hl D)

theorem Walk.change_ends {ha : 2 ≤ a} {i' j' : ℕ} {T : Circuit N}
    (h : Walk l p d ha i j T ε) (hi : i = i') (hj : j = j') :
    Walk l p d ha i' j' T ε := by sorry

theorem rest_walk {D : Circuit m} (h : hasRest l s = true)
    (ht : acts (lastSize l s) p d ha D ε) (he : 0 ≤ ε) :
    Walk l p d ha (l/s*s) l (rest hp ha hs hl D) ε := by sorry

theorem strip_acts {C : Circuit n} {D : Circuit m} (hc : acts s p d ha C δ)
    (hδ : 0 ≤ δ) (hd : hasRest l s = true → acts (lastSize l s) p d ha D ε) (he : 0 ≤ ε) :
    acts l p d ha (strip hp ha hs hl C D)
      (((l/s:ℕ):ℝ)*δ + if hasRest l s then ε else 0) := by sorry

theorem strip_cost (C : Circuit n) (D : Circuit m) :
    stripSpace hp ha hs hl n m + (strip hp ha hs hl C D).length ≤
      (l/s)*(n+C.length+rent l a p) +
        if hasRest l s then m+D.length+rent l a p else 0 := by sorry

end

section

variable {hp : ∀ z, 0 < P z} {ha : ∀ z, 2 ≤ A z} {hs : ∀ z, 0 < S z}
    {hl : ∀ z, S z ≤ L z}

theorem last_fast (hL : Fast L) (hS : Fast S) :
    Fast (fun z => lastSize (L z) (S z)) := by sorry

theorem has_fast (hL : Fast L) (hS : Fast S) :
    Fast (fun z => hasRest (L z) (S z)) := by sorry

theorem strip_uniform {C : ∀ z, Circuit (f z)} {D : ∀ z, Circuit (g z)}
    (hL : Fast L) (hA : Fast A) (hP : Fast P) (hS : Fast S)
    (hc : Uniform parameters f C) (hd : Uniform parameters g D) :
    Uniform parameters (fun z => stripSpace (hp z) (ha z) (hs z) (hl z) (f z) (g z))
      (fun z => strip (hp z) (ha z) (hs z) (hl z) (C z) (D z)) := by sorry

theorem strip_fast (hL : Fast L) (hA : Fast A) (hP : Fast P) (hS : Fast S)
    (hf : Fast f) (hg : Fast g) :
    Fast (fun z => stripSpace (hp z) (ha z) (hs z) (hl z) (f z) (g z)) := by sorry

end

open RecursionNode (tensorCalls invoice)
open Recursion (packed)

def part (a s : ℕ) := lastSize (a^2) (first a s)

theorem part_pos (a s : ℕ) : 0 < part a s := by sorry

theorem part_le (ha : 2 ≤ a) (s : ℕ) : part a s ≤ first a s := by sorry

theorem part_fast (ha : Fast f) (hs : Fast g) : Fast (fun z => part (f z) (g z)) := by sorry

theorem combine {v : ℕ → ℝ} (hv : 0 ≤ v 0) {x y : ℝ}
    (hx : x ≤ v s) (hy : hasRest l s = true → y ≤ v (lastSize l s)) :
    (((l/s:ℕ):ℝ)*x + if hasRest l s then y else 0) ≤ packed v s l := by sorry

theorem strip_price (hp : 0 < p) (ha : 2 ≤ a)
    (hs : 0 < s) (hl : s ≤ l) {v : ℕ → ℝ} (hv : 0 ≤ v 0)
    (C : Circuit n) (D : Circuit m)
    (hc : ((n+C.length+rent l a p:ℕ):ℝ) ≤ v s)
    (hd : hasRest l s = true → ((m+D.length+rent l a p:ℕ):ℝ) ≤ v (lastSize l s)) :
    ((stripSpace hp ha hs hl n m + (strip hp ha hs hl C D).length:ℕ):ℝ) ≤ packed v s l := by sorry

theorem strip_error (hp : 0 < p) (ha : 2 ≤ a)
    (hs : 0 < s) (hl : s ≤ l) {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k)
    {C : Circuit n} {D : Circuit m} (hc : acts s p d ha C (v s))
    (hd : hasRest l s = true → acts (lastSize l s) p d ha D (v (lastSize l s))) :
    acts l p d ha (strip hp ha hs hl C D) (packed v s l) := by sorry

open RecursionNode (segmentList fourierList)
theorem first_mem (a : ℕ) (s : ℕ) :
    first a s ∈ segmentList (max 1 s) (a^2) := by sorry

theorem part_mem (a : ℕ) (s : ℕ) (h : hasRest (a^2) (first a s) = true) :
    part a s ∈ segmentList (max 1 s) (a^2) := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Row
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical four-call row with explicit charge, occupation encoding and packed shear. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open SchurFront (VariableInput)
open TensorCall (Input Sample controlled exactInput exactOutput)
open ShearGatesWords (Block)
open DigitalPulse.Edge.Binary (matrix result)
open scoped Classical ShearGatesPhysical
variable {m n N i j t l a p d k q : ℕ} {δ η ε : ℝ}
variable {f g h u b : ℕ → ℕ}

open FourierSchur.Uniform (params)
open SchurSlice (W)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {H L Q P : ℕ → ℕ}

open Shears (shearWidth shear)
open MainCount (Driver)
open ShearGatesBudget (parameter)
open Segment (rent)
variable {τ : ℝ} (F : Shears τ) (D : Driver)
variable {s : ℕ} {S E : ℕ → ℕ}

def rowWidth (B : pvParameter → ℕ) (l : ℕ) (ha : 2 ≤ a) (hp : 0 < p) (d q : ℕ) :=
  bodySpan B l a p q (shearWidth F D ha hp (cutoff_two a q) l d)

def row (U : ∀ x : pvParameter, Circuit (W x.1+B x))
    (hl : 0 < l) (ha : 2 ≤ a) (hp : 0 < p) (d q : ℕ) :
    Circuit (rowWidth F D B l ha hp d q) :=
  body U hl ha p q (shear F D ha hp (cutoff_two a q) l d)

def childFee (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (a q l : ℕ) : ℝ :=
  ((B (l,a,3*q)+(U (l,a,3*q)).length : ℕ) : ℝ)

def reserve (τ : ℝ) (G : ℕ → ℕ) (a p q l : ℕ) : ℝ :=
  ((bodyCharge l a p q + rent (a^2) a p : ℕ):ℝ) +
    (a:ℝ)^τ * (G (parameter a p (cutoff a q)):ℝ)

theorem reserve_nonneg (τ : ℝ) (G : ℕ → ℕ) (a p q l : ℕ) : 0 ≤ reserve τ G a p q l := by sorry

theorem row_charge (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (hl : 0 < l) (ha : 2 ≤ a)
    (hp : 0 < p) (hlt : l ≤ a^2) (hq : 10 ≤ q) (d : ℕ) :
    ((rowWidth F D B l ha hp d q + (row F D U hl ha hp d q).length + rent (a^2) a p:ℕ):ℝ) ≤
      (multiplicity l:ℝ)*childFee U a q l + ((bodyCharge l a p q + rent (a^2) a p : ℕ):ℝ) +
      ((shearWidth F D ha hp (cutoff_two a q) l d +
        (shear F D ha hp (cutoff_two a q) l d).length:ℕ):ℝ) := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Substitute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 8.1 on a square of letters. Each row invokes the chosen short
Fourier circuit four times precisely when its length is at least two. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open FourierSchur.Uniform (params)
open SchurSlice (W)
open MainCount (Driver)
open Segment (stripSpace strip part part_pos part_le first_mem part_mem child_mem rent)
open RecursionNode (tensorCalls segmentList invoice)
open scoped Classical
variable {l a p d q s : ℕ} {τ : ℝ} (F : Shears τ) (D : Driver)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {H P E Q S L : ℕ → ℕ}

def substitution (B : pvParameter → ℕ) (ha : 2 ≤ a) (hp : 0 < p) (d q s : ℕ) :=
  stripSpace hp ha (first_pos ha s) (first_le a s)
    (rowWidth F D B (first a s) ha hp d q) (rowWidth F D B (part a s) ha hp d q)

def substitute (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (ha : 2 ≤ a)
    (hp : 0 < p) (d q s : ℕ) : Circuit (substitution F D B ha hp d q s) :=
  strip hp ha (first_pos ha s) (first_le a s)
    (row F D U (first_pos ha s) ha hp d q) (row F D U (part_pos a s) ha hp d q)

theorem modes_room (a q : ℕ) :
    LinearOccupationSort.bits (MainShearEnd.modes a) ≤ cutoff a q + 1 := by sorry

theorem assemble_error (ha : 2 ≤ a) (hp : 0 < p) (d q s : ℕ)
    {err : ℕ → ℕ → ℝ} (he : ∀ k, 0 ≤ err k k)
    (hr : ∀ k, k ∈ segmentList (max 1 s) (a^2) → ∀ hk : 0 < k, k ≤ a^2 →
      acts k p d ha (row F D U hk ha hp d q) (price err k + 9/(q:ℝ))) :
    acts (a^2) p d ha (substitute F D U ha hp d q s)
      (invoice err (tensorCalls (max 1 s) a) + ordinary (fun _ => 9/(q:ℝ)) a s) := by sorry

theorem assemble_price (U : ∀ x : pvParameter, Circuit (W x.1+B x))
    (ha : 2 ≤ a) (hp : 0 < p) (d q s : ℕ) {fee : ℝ} (hfee : 0 ≤ fee)
    (hr : ∀ k, ∀ hk : 0 < k, k ≤ a^2 →
      ((rowWidth F D B k ha hp d q + (row F D U hk ha hp d q).length + rent (a^2) a p:ℕ):ℝ)
        ≤ (multiplicity k:ℝ) * childFee U a q k + fee) :
    ((substitution F D B ha hp d q s + (substitute F D U ha hp d q s).length:ℕ):ℝ) ≤
      invoice (fun k _ => childFee U a q k) (tensorCalls (max 1 s) a) +
        (((a^2/max 1 s:ℕ):ℝ)+2) * fee := by sorry

end FourierSchur.MainTensor

end
end
