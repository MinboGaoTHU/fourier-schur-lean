import FourierSchur.Workspace.Step
import FourierSchur.AlphabetCircuits.ActiveKeysPaidLeft
import FourierSchur.CircuitAssembly.Budget
import FourierSchur.TensorPowers.SegmentBatch
import FourierSchur.TensorPowers.SegmentRoute
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.Workspace.Ledger
import FourierSchur.Uniformity.PositiveVariableMiddleFigureOrder
import FourierSchur.CircuitAssembly.GroverBundle
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit

-- Main Install Dense01
section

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

theorem workspace_fastWith [FourierSchur.MainInstall.FastWidth engine] (A a : ℝ) : Fast (workspaceWith A a) :=
  fadd (Device.size_fastWith A a) (Device.size_fastWith A a)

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
    Request.guaranteed coeff A a z H.1 (gatesWith A a z) :=
  Request.calibrate coefficients ha hA z H hD _ (Device.solvedWith ha hA z H.1)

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

theorem extent_fastWith [FourierSchur.MainInstall.FastWidth engine] (A C a : ℝ) (dual : Bool) (hm : Fast M) : Fast (extentWith A C a dual M) :=
  total_fast (F:=fun z => trigger (gatesWith A a z)) limit_fast slots_fast Rack.group_fast
    Rack.local_fast rank_fast hm (Fan.Request.count_fast A C a dual) capacity_fast
    Request.rounds_fast (depth_fast A a) (Rack.workspace_fastWith A a) Request.rounds_pos
    (uniform_trigger (Device.printedWith A a))

theorem unit_uniformWith [FourierSchur.MainInstall.FastWidth engine] (A C a : ℝ) (dual : Bool) (hm : Fast M) :
    Uniform parameters _ (indexed (unitWith A C a dual M)) := by
  have h := TMPair.unpair.fst
  have hu := uniform_trigger (Device.printedWith A a)
  have hs := (step_uniform (N:=fun z => Rack.workspaceWith A a z.unpair.1)
    (L:=fun z => Fan.Request.count A C a dual z.unpair.1)
    (W:=fun z => localBits z.unpair.1) (F:=fun z => trigger (gatesWith A a z.unpair.1))
    (I:=Series.readAt A C a dual) (U:=Dynamic.instruction A C a dual)
    (limit_fast.comp h) (slots_fast.comp h) (Rack.group_fast.comp h) (Rack.local_fast.comp h)
    (rank_fast.comp h) (hm.comp h) ((Fan.Request.count_fast A C a dual).comp h)
    (capacity_fast.comp h) (Request.rounds_fast.comp h) ((depth_fast A a).comp h)
    ((Rack.workspace_fastWith A a).comp h) (fun z => slots_pos z.unpair.1)
    (fun z => Request.rounds_pos z.unpair.1) (Series.read_fast A C a dual)
    (uniform_reindex (C:=fun z => trigger (gatesWith A a z)) hu h)
    (fun z => Nat.succ_pos _) (fun z => Dynamic.depth_positive A a z.unpair.1)
    (Dynamic.instruction_fast A C a dual)).2.1
  unfold indexed unitWith extentWith
  unfold Series.readAt Dynamic.instruction at hs
  exact hs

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
    1 ≤ (unitWith A C a dual M z i).length :=
  step_min (k:=limit z) (Nat.succ_pos _) (groupBits z) (localBits z) (M z) (capacity z)
    (Request.rounds z) (depth A a z) (slots_pos z)
    (Series.atTime A C a dual (Fan.Request.input z) i)
    (Series.label A C a dual (Fan.Request.input z) i) (trigger (gatesWith A a z))

theorem unit_callsWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z i : ℕ) :
    Trace (trigger (gatesWith A a z)) (unitWith A C a dual M z i) (slots z * Request.rounds z) :=
  step_trace (limit z) (groupBits z) (localBits z) (M z) (capacity z)
    (Request.rounds z) (depth A a z) (slots_pos z)
    (Series.atTime A C a dual (Fan.Request.input z) i)
    (Series.label A C a dual (Fan.Request.input z) i) (trigger (gatesWith A a z))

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
        (trigger (gatesWith A a z)) h (Request.error A a z) (2^groupBits z) := by
  obtain ⟨h,hu⟩ := Coherent.gateWith ha hA H hD
  have h₁ : 1 ≤ (Fan.Request.level z:ℝ) := by exact_mod_cast (by have hh := H.1; omega : 1 ≤ Fan.Request.level z)
  have hq := DigitalPulse.Edge.fractional (Request.rate_pos ha hA) (PulseSlot.callFactor_two ha)
    h₁ H.2.2.2.1 (Request.room z H.1) (Request.two z H.1) (Request.rounds_pos z)
    (Request.capacity_le z H.1 ha hD) (Request.rounds_le z h₁ ha)
  dsimp only at hq
  rw [Request.digit_count A a z] at hq
  exact ⟨h,hu,rfl,Request.rounds_pos z,hq.2.2.1,hq.2.2.2.2.1⟩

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
      (fun i j => J (Y (x i)) j) (Real.exp (-(Request.target A a)*Fan.Request.level z)) := by
  intro y Y J
  obtain ⟨h₀,hF⟩ := instrumentWith ha hA H hD
  obtain ⟨v,d,hv,hd',hw⟩ := headers hr hs t h o (repeats_pos A a z H.1 hD₁)
  have h₁ : 2^groupBits z =
      Moments.groupCount (limit z) (bits (Fan.Request.level z) countPower (Fan.Request.dim z)) := rfl
  have h₂ : 2^localBits z =
      Moments.groupSize (limit z) (bits (Fan.Request.level z) countPower (Fan.Request.dim z)) := rfl
  have hh := evolution_bound (K:=limit z) (p:=groupBits z) (w:=localBits z)
    (c:=depth A a z) (B:=Fan.Request.count A C a dual z) (q:=Request.rounds z)
    (N:=Rack.workspaceWith A a z) (A:=Request.target A a)
    L R h₁ h₂ dual dist x H.1 ha hD hk hl hn hx H.2.1 hC hd (target_pos hA a)
    H.2.2.1 (depth_eq A a z) (Request.rounds_eq z).symm (trigger (gatesWith A a z)) h₀
    hF hD₁ y (amplitude t h o H.1 hD₁) H.2.2.2.2 v hv he (slots_pos z)
    (location A C a dual (Fan.Request.input z) h o) u
    (Port.snapshot A C a dual (Fan.Request.input z) t θ) d hd' hw
  dsimp only at hh
  unfold J packetWith enterWith phaseWith Y extentWith Request.capacity
  dsimp only [row_dimension,dimension,y]
  unfold prepared at hh
  dsimp only [total, top, Coherent.held, Active.offset, Cell.head] at ⊢
  dsimp only [DigitalPulse.Edge.Dispatch.Coordinate.width, ClockLift.size, y] at hh
  with_reducible exact hh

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
    segmentWith A C a dual M z h.val o.val = phaseWith A C a dual M z t h o := by
  let ρ := Fan.Request.input z
  let y := Select.chosenTime A C a dual ρ t h o
  let L := Fan.Request.level z
  have hp : sliceWith A C a dual M z h.val o.val =
      visit (limit z) (groupBits z) (localBits z) (M z) (capacity z) (Request.rounds z)
        (depth A a z) (slots_pos z) (location A C a dual ρ h o) (trigger (gatesWith A a z)) L dual y := by
    unfold visit sliceWith
    rw [PulseAddress.count]
    apply List.flatMap_congr
    intro j hj
    let i : Fin (PulseAddress.total L) := ⟨j,List.mem_range.mp hj⟩
    have hh := (locate t h o i hn).2
    exact congrArg (fun u => step (limit z) (groupBits z) (localBits z) (M z)
      (capacity z) (Request.rounds z) (depth A a z) (slots_pos z)
      (location A C a dual ρ h o j) u (trigger (gatesWith A a z))) hh
  unfold phaseWith execute segmentWith
  rw [hp]
  rfl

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
      (fun z => sliceWith A C a dual M (Z z) (H z) (O z)) :=
  uniform_range (fun z j => unitWith A C a dual M (Z z) (base A a dual (Z z) (H z) (O z)+j))
    ((extent_fastWith A C a dual hm).comp hz) (PulseAddress.fast_total.comp (Fan.Request.level_fast.comp hz))
    (fun z => Series.expand_length (fun j => unitWith A C a dual M (Z z) (base A a dual (Z z) (H z) (O z)+j)) (PulseAddress.total (Fan.Request.level (Z z))) (fun j => unit_lengthWith A C a dual M (Z z) (base A a dual (Z z) (H z) (O z)+j)))
    (transpose_index (unitWith A C a dual M) (unit_uniformWith A C a dual hm) hz (base_fast A a dual hz hh ho))

theorem segment_uniformWith [FourierSchur.MainInstall.FastWidth engine] (A C a : ℝ) (dual : Bool) (hm : Fast M)
    (hz : Fast Z) (hh : Fast H) (ho : Fast O) :
    let U := fun z => segmentWith A C a dual M (Z z) (H z) (O z)
    Uniform parameters (fun z => extentWith A C a dual M (Z z)) U ∧
      Uniform parameters (fun z => extentWith A C a dual M (Z z)) (fun z => dagger (U z)) := by
  have hs := slice_uniformWith A C a dual hm hz hh ho
  have hlen (z : ℕ) : 1 ≤ (sliceWith A C a dual M (Z z) (H z) (O z)).length :=
    Nat.le_trans (PulseAddress.Bank.total_pos (L:=Fan.Request.level (Z z)) (Nat.succ_pos _))
      (Series.expand_length (fun j => unitWith A C a dual M (Z z) (base A a dual (Z z) (H z) (O z)+j)) (PulseAddress.total (Fan.Request.level (Z z))) (fun j => unit_lengthWith A C a dual M (Z z) (base A a dual (Z z) (H z) (O z)+j)))
  have hp := uniform_range (fun z _ => sliceWith A C a dual M (Z z) (H z) (O z))
    ((extent_fastWith A C a dual hm).comp hz) ((Series.repeat_fast A a).comp (input_fast.comp hz))
    (fun z => Series.expand_length (fun _ => sliceWith A C a dual M (Z z) (H z) (O z)) _ (fun _ => hlen z)) (uniform_reindex hs TMPair.unpair.fst)
  exact ⟨hp,TMAdjoint.uniform_dagger hp⟩

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Main Tensor Ledger
section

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
    2*bits a + 1 ≤ radix a p q ∧ digits q+3 ≤ radix a p q := by
  have hk : 3*scale a q ≤ cutoff a q := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  unfold radix parameter
  unfold scale at hk ⊢
  omega

theorem radix_digits (a p q : ℕ) :
    digits (a^2) ≤ radix a p q ∧ digits (6*q) ≤ radix a p q := by
  have h := radix_base a p q
  constructor
  · apply le_trans _ h.2.2.1
    apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
    have ha : a^2 ≤ (2^bits a)^2 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 2
    rw [pow_succ 2 (2*bits a),mul_comm 2 (bits a),pow_mul]
    have : 0 < (2^bits a)^2 := by positivity
    omega
  · apply le_trans _ h.2.2.2
    apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
    have hq : q+1 ≤ 2^digits q := Nat.le_pow_clog (by decide) _
    rw [pow_add]
    omega

def workFee (k : ℕ) := psClockFrontFee psDecoderFee 327000000 5 (2*k+6)
theorem work_poly : IsPolynomial workFee := by
  obtain ⟨P,hP⟩ := psClockFrontFee_poly psDecoderFee_poly 327000000 5
  unfold workFee
  simp only [← hP]
  exact SmallCost.compose_poly P (((const 2).mul index).add (const 6))

theorem work_bound (ha : 2 ≤ a) (hl : l ≤ a^2) (p q : ℕ) :
    pvCost l a q ≤ a^2 * (radix a p q + 1) * workFee (radix a p q) := by
  apply (psClockFrontFee_bound psDecoderFee 327000000 5 l a (6*q)).trans
  have h := radix_digits a p q
  have h₁ : digits a ≤ radix a p q :=
    (Nat.clog_mono_right 2 (Nat.succ_le_succ
      (by nlinarith : a≤a^2))).trans h.1
  have h₂ : digits l ≤ radix a p q :=
    (Nat.clog_mono_right 2 (Nat.succ_le_succ hl)).trans h.1
  have h₃ : psClock l (6*q) ≤ 2*radix a p q+6 := by
    change digits l + digits (6*q) + 6 ≤ _
    omega
  exact Nat.mul_le_mul (Nat.mul_le_mul hl (Nat.succ_le_succ h₁))
    (poly_monotone (psClockFrontFee_poly psDecoderFee_poly 327000000 5) h₃)

def localFee (k : ℕ) := 4*(2*k)+2*(3*((k+1)*workFee k)+16*k)+2*(10^15*k^5)+
  (17*(2*k+(k+k))+1092*(k+1)+58)

theorem local_poly : IsPolynomial localFee := by
  have hk := index.add (const 1)
  have hh := (const 2).mul index
  have hc := ((const 3).mul (hk.mul work_poly)).add ((const 16).mul index)
  exact ((((const 4).mul hh).add ((const 2).mul hc)).add
    ((const 2).mul ((const (10^15)).mul (index.pow 5)))).add
    ((((const 17).mul (hh.add (index.add index))).add ((const 1092).mul hk)).add (const 58))

theorem local_bound (ha : 2 ≤ a) (hl : l ≤ a^2) (p q : ℕ) :
    bodyCharge l a p q + rent (a^2) a p ≤ a^2 * localFee (radix a p q) := by
  let k := radix a p q
  have hk := radix_base a p q
  have h₁ : 1 ≤ a^2 := by nlinarith
  have h₂ : result a p ≤ 2*(a^2)*k := by
    unfold result
    rw [sq]
    exact Nat.mul_le_mul_left _ hk.1
  have h₃ : bits a ≤ k := by unfold k; omega
  have h₄ : k ≤ a^2 * k := Nat.le_mul_of_pos_left _ h₁
  have h₅ : GateBounds.bits a ≤ a^2*k := h₃.trans h₄
  have h₆ : digits (a^2) ≤ a^2*k := (radix_digits a p q).1.trans h₄
  have h₇ : pvSourceSpan (a^2) a ≤ a^2*k + a^2*k :=
    Nat.add_le_add h₆ (Nat.mul_le_mul_left _ h₃)
  have h₈ : 10^15*(a*a)*scale a q^5 ≤ 10^15*(a^2)*k^5 := by
    rw [sq a]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk.2.1 _)
  have h₉ : 58 ≤ a^2*58 := Nat.le_mul_of_pos_left _ h₁
  unfold bodyCharge rent port pvBypassCharge
  refine (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h₂)
      (Nat.mul_le_mul_left 2 (Nat.add_le_add
        (Nat.mul_le_mul_left 3 (work_bound ha hl p q)) (Nat.mul_le_mul_left 16 h₅))))
        (Nat.mul_le_mul_left 2 h₈))
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17 (Nat.add_le_add h₂ h₇))
      (Nat.mul_le_mul_left 1092 (Nat.add_le_add h₆ h₁))) h₉)).trans_eq ?_
  unfold localFee k
  ring

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Finish
section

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
      (fun i => finish (v i) (C i) (D i)) :=
  pvSelect_uniform hv (pvTie_print hc hd) hc

theorem finish_fast {v : ℕ → Bool} (hv : Fast v) (hf : Fast f) (hg : Fast g) :
    Fast (fun i => finishSpace (v i) (f i) (g i)) :=
  hv.branch (nplus hf hg) hf

theorem finish_cost (u : Bool) (C : Circuit n) (D : Circuit m) :
    finishSpace u n m + (finish u C D).length =
      n + C.length + (if u then m+D.length else 0) := by
  cases u
  · exact (Nat.add_zero _).symm
  · change n+m+(pvTie C D).length = n+C.length + (m+D.length)
    rw [pvTie_length]
    omega

theorem finish_action {u : Bool} {ha : 2 ≤ a} {C : Circuit n} {D : Circuit m}
    (h : Walk l p d ha 0 i C δ) (he : u = false → i = l)
    (ht : u = true → Walk l p d ha i l D ε) :
    acts l p d ha (finish u C D) (δ + if u then ε else 0) := by
  cases u
  · have hi := he rfl
    rw [hi] at h
    simp only [Bool.false_eq_true,if_false,add_zero]
    exact h.complete
  · exact (h.tie (ht rfl)).complete

def lastSize (l s : ℕ) := max 1 (l%s)
def hasRest (l s : ℕ) := decide (0 < l%s)

theorem last_pos (l s : ℕ) : 0 < lastSize l s := le_max_left 1 (l%s)

theorem last_fit (hs : 0 < s) (hl : s ≤ l) :
    l - lastSize l s + lastSize l s ≤ l := by
  have h := Nat.mod_lt l hs
  unfold lastSize
  omega

theorem last_equal (h : hasRest l s = true) : lastSize l s = l%s :=
  max_eq_right (of_decide_eq_true h)

theorem last_first (h : hasRest l s = true) : l - lastSize l s = l/s*s := by
  rw [last_equal h]
  have := Nat.div_add_mod' l s
  omega

theorem last_end (h : hasRest l s = false) : l/s*s = l := by
  have h₁ := Nat.div_add_mod' l s
  have h₂ : ¬ 0 < l%s := of_decide_eq_false h
  omega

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
    Walk l p d ha i' j' T ε := by
  rw [← hi,← hj]
  exact h

theorem rest_walk {D : Circuit m} (h : hasRest l s = true)
    (ht : acts (lastSize l s) p d ha D ε) (he : 0 ≤ ε) :
    Walk l p d ha (l/s*s) l (rest hp ha hs hl D) ε := by
  have hw := walk_slab hp ha (last_pos l s) (last_fit hs hl) ht he
  have h' : l - lastSize l s + lastSize l s = l := by
    rw [last_first h,last_equal h]
    exact Nat.div_add_mod' l s
  unfold rest restSpace
  exact hw.change_ends (last_first h) h'

theorem strip_acts {C : Circuit n} {D : Circuit m} (hc : acts s p d ha C δ)
    (hδ : 0 ≤ δ) (hd : hasRest l s = true → acts (lastSize l s) p d ha D ε) (he : 0 ≤ ε) :
    acts l p d ha (strip hp ha hs hl C D)
      (((l/s:ℕ):ℝ)*δ + if hasRest l s then ε else 0) :=
  finish_action (u:=hasRest l s) (C:=batch hp ha hs hl C) (D:=rest hp ha hs hl D)
    (walk_batch hp ha hs hl hc hδ) last_end
    (fun h => rest_walk hp ha hs hl h (hd h) he)

theorem strip_cost (C : Circuit n) (D : Circuit m) :
    stripSpace hp ha hs hl n m + (strip hp ha hs hl C D).length ≤
      (l/s)*(n+C.length+rent l a p) +
        if hasRest l s then m+D.length+rent l a p else 0 := by
  unfold stripSpace strip
  rw [finish_cost]
  refine Nat.add_le_add (batch_cost hp ha hs hl C).2 ?_
  split
  · exact slab_cost hp ha (last_pos l s) (last_fit hs hl) D
  · exact le_rfl

end

section

variable {hp : ∀ z, 0 < P z} {ha : ∀ z, 2 ≤ A z} {hs : ∀ z, 0 < S z}
    {hl : ∀ z, S z ≤ L z}

theorem last_fast (hL : Fast L) (hS : Fast S) :
    Fast (fun z => lastSize (L z) (S z)) :=
  max_fast (fast_const 1) (TMDiv.nat_mod.comp (hL.pair hS))

theorem has_fast (hL : Fast L) (hS : Fast S) :
    Fast (fun z => hasRest (L z) (S z)) :=
  nat_lt.comp ((fast_const 0).pair (TMDiv.nat_mod.comp (hL.pair hS)))

theorem strip_uniform {C : ∀ z, Circuit (f z)} {D : ∀ z, Circuit (g z)}
    (hL : Fast L) (hA : Fast A) (hP : Fast P) (hS : Fast S)
    (hc : Uniform parameters f C) (hd : Uniform parameters g D) :
    Uniform parameters (fun z => stripSpace (hp z) (ha z) (hs z) (hl z) (f z) (g z))
      (fun z => strip (hp z) (ha z) (hs z) (hl z) (C z) (D z)) := by
  have ht := last_fast hL hS
  exact finish_uniform (has_fast hL hS)
    (batch_uniform (hp:=hp) (ha:=ha) (hs:=hs) (hl:=hl) hL hA hP hS hc)
    (slab_uniform (hp:=hp) (ha:=ha) (hs:=fun z => last_pos (L z) (S z))
      (ho:=fun z => last_fit (hs z) (hl z)) hL hA hP (nat_sub.comp (hL.pair ht)) ht hd)

theorem strip_fast (hL : Fast L) (hA : Fast A) (hP : Fast P) (hS : Fast S)
    (hf : Fast f) (hg : Fast g) :
    Fast (fun z => stripSpace (hp z) (ha z) (hs z) (hl z) (f z) (g z)) := by
  have ht := last_fast hL hS
  exact finish_fast (has_fast hL hS)
    (bank_fast (hp:=hp) (ha:=ha) (hs:=hs) (hl:=hl) hL hA hP hS hf)
    (slab_fast (hp:=hp) (ha:=ha) (hs:=fun z => last_pos (L z) (S z))
      (ho:=fun z => last_fit (hs z) (hl z)) hL hA hP (nat_sub.comp (hL.pair ht)) ht hg)

end

open RecursionNode (tensorCalls invoice)
open Recursion (packed)

def part (a s : ℕ) := lastSize (a^2) (first a s)

theorem part_pos (a s : ℕ) : 0 < part a s := last_pos _ _

theorem part_le (ha : 2 ≤ a) (s : ℕ) : part a s ≤ first a s := by
  have h := Nat.mod_lt (a^2) (first_pos ha s)
  have := first_pos ha s
  unfold part lastSize
  omega

theorem part_fast (ha : Fast f) (hs : Fast g) : Fast (fun z => part (f z) (g z)) := by
  unfold part
  simp only [sq]
  exact last_fast (nprod ha ha) (first_fast ha hs)

theorem combine {v : ℕ → ℝ} (hv : 0 ≤ v 0) {x y : ℝ}
    (hx : x ≤ v s) (hy : hasRest l s = true → y ≤ v (lastSize l s)) :
    (((l/s:ℕ):ℝ)*x + if hasRest l s then y else 0) ≤ packed v s l := by
  unfold packed
  refine add_le_add (mul_le_mul_of_nonneg_left hx (by positivity)) ?_
  split
  · rename_i h
    simpa only [last_equal h] using hy h
  · rename_i h
    have he : l%s = 0 := by
      have hn : ¬ 0 < l%s := by simpa [hasRest] using h
      omega
    rwa [he]

theorem strip_price (hp : 0 < p) (ha : 2 ≤ a)
    (hs : 0 < s) (hl : s ≤ l) {v : ℕ → ℝ} (hv : 0 ≤ v 0)
    (C : Circuit n) (D : Circuit m)
    (hc : ((n+C.length+rent l a p:ℕ):ℝ) ≤ v s)
    (hd : hasRest l s = true → ((m+D.length+rent l a p:ℕ):ℝ) ≤ v (lastSize l s)) :
    ((stripSpace hp ha hs hl n m + (strip hp ha hs hl C D).length:ℕ):ℝ) ≤ packed v s l := by
  refine (Nat.cast_le.mpr (strip_cost hp ha hs hl C D)).trans ?_
  rw [Nat.cast_add,Nat.cast_mul]
  have hj := combine (l:=l) (s:=s) hv hc hd
  by_cases h : hasRest l s = true
  · rw [if_pos h]
    rw [if_pos h] at hj
    exact hj
  · rw [if_neg h,Nat.cast_zero]
    rw [if_neg h] at hj
    exact hj

theorem strip_error (hp : 0 < p) (ha : 2 ≤ a)
    (hs : 0 < s) (hl : s ≤ l) {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k)
    {C : Circuit n} {D : Circuit m} (hc : acts s p d ha C (v s))
    (hd : hasRest l s = true → acts (lastSize l s) p d ha D (v (lastSize l s))) :
    acts l p d ha (strip hp ha hs hl C D) (packed v s l) :=
  acts_mono (strip_acts hp ha hs hl hc (hv _) hd (hv _))
    (combine (hv _) le_rfl (fun _ => le_rfl))

open RecursionNode (segmentList fourierList)
theorem first_mem (a : ℕ) (s : ℕ) :
    first a s ∈ segmentList (max 1 s) (a^2) := by
  rw [segmentList,List.mem_append,List.mem_replicate,List.mem_singleton]
  by_cases h : max 1 s ≤ a^2
  · exact Or.inl ⟨(Nat.div_pos h (le_max_left 1 s)).ne',min_eq_left h⟩
  · rw [first,min_eq_right (lt_of_not_ge h).le]
    exact Or.inr (Nat.mod_eq_of_lt (lt_of_not_ge h)).symm

theorem part_mem (a : ℕ) (s : ℕ) (h : hasRest (a^2) (first a s) = true) :
    part a s ∈ segmentList (max 1 s) (a^2) := by
  rw [part,last_equal h]
  by_cases h' : max 1 s ≤ a^2
  · rw [first,min_eq_left h',segmentList]
    exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
  have hf : first a s = a^2 := min_eq_right (lt_of_not_ge h').le
  rw [hf] at h
  simp [hasRest] at h

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Row
section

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

theorem reserve_nonneg (τ : ℝ) (G : ℕ → ℕ) (a p q l : ℕ) : 0 ≤ reserve τ G a p q l := by
  unfold reserve
  positivity

theorem row_charge (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (hl : 0 < l) (ha : 2 ≤ a)
    (hp : 0 < p) (hlt : l ≤ a^2) (hq : 10 ≤ q) (d : ℕ) :
    ((rowWidth F D B l ha hp d q + (row F D U hl ha hp d q).length + rent (a^2) a p:ℕ):ℝ) ≤
      (multiplicity l:ℝ)*childFee U a q l + ((bodyCharge l a p q + rent (a^2) a p : ℕ):ℝ) +
      ((shearWidth F D ha hp (cutoff_two a q) l d +
        (shear F D ha hp (cutoff_two a q) l d).length:ℕ):ℝ) := by
  have h := body_charge U hl ha p hlt hq (shear F D ha hp (cutoff_two a q) l d)
  have h' := Nat.add_le_add_right h (rent (a^2) a p)
  unfold rowWidth row childFee
  refine (Nat.cast_le.mpr h').trans ?_
  push_cast
  exact le_of_eq (by ring)

end FourierSchur.MainTensor

end
end

-- Main Tensor Substitute
section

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
    LinearOccupationSort.bits (MainShearEnd.modes a) ≤ cutoff a q + 1 := by
  have h₁ : a ≤ 2^SmallValid.bits a := Nat.le_pow_clog (by decide) _
  have h₂ : 3 * scale a q ≤ cutoff a q := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  have h₃ : 2 * SmallValid.bits a + 2 ≤ cutoff a q + 1 := by
    unfold scale at h₂
    omega
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) h₃)
  rw [pow_add,mul_comm 2 (SmallValid.bits a),pow_mul]
  unfold MainShearEnd.modes
  calc
    _ = a^2 * 2^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₁ _)

theorem assemble_error (ha : 2 ≤ a) (hp : 0 < p) (d q s : ℕ)
    {err : ℕ → ℕ → ℝ} (he : ∀ k, 0 ≤ err k k)
    (hr : ∀ k, k ∈ segmentList (max 1 s) (a^2) → ∀ hk : 0 < k, k ≤ a^2 →
      acts k p d ha (row F D U hk ha hp d q) (price err k + 9/(q:ℝ))) :
    acts (a^2) p d ha (substitute F D U ha hp d q s)
      (invoice err (tensorCalls (max 1 s) a) + ordinary (fun _ => 9/(q:ℝ)) a s) := by
  rw [← packed_sum ha]
  refine Segment.strip_error hp ha (first_pos ha s) (first_le a s)
    (v:=fun k => price err k + 9/(q:ℝ)) ?_
    (hr _ (first_mem a s) (first_pos ha s) (first_le a s))
    (fun h => hr _ (part_mem a s h) (part_pos a s) ((part_le ha s).trans (first_le a s)))
  intro k
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (he k)) (by positivity)

theorem assemble_price (U : ∀ x : pvParameter, Circuit (W x.1+B x))
    (ha : 2 ≤ a) (hp : 0 < p) (d q s : ℕ) {fee : ℝ} (hfee : 0 ≤ fee)
    (hr : ∀ k, ∀ hk : 0 < k, k ≤ a^2 →
      ((rowWidth F D B k ha hp d q + (row F D U hk ha hp d q).length + rent (a^2) a p:ℕ):ℝ)
        ≤ (multiplicity k:ℝ) * childFee U a q k + fee) :
    ((substitution F D B ha hp d q s + (substitute F D U ha hp d q s).length:ℕ):ℝ) ≤
      invoice (fun k _ => childFee U a q k) (tensorCalls (max 1 s) a) +
        (((a^2/max 1 s:ℕ):ℝ)+2) * fee := by
  have ho : ordinary (fun _ => fee) a s ≤ (((a^2/max 1 s:ℕ):ℝ)+2) * fee :=
    (ordinary_const ha s hfee).trans_eq (by ring)
  refine le_trans ?_ (add_le_add le_rfl ho)
  rw [← packed_sum ha]
  refine Segment.strip_price hp ha (first_pos ha s) (first_le a s)
    (v:=fun k => price (fun k _ => childFee U a q k) k + fee)
    ?_ (row F D U (first_pos ha s) ha hp d q) (row F D U (part_pos a s) ha hp d q)
    (hr _ (first_pos ha s) (first_le a s))
    (fun _ => hr _ (part_pos a s) ((part_le ha s).trans (first_le a s)))
  rwa [price_zero,zero_add]

end FourierSchur.MainTensor

end
end
