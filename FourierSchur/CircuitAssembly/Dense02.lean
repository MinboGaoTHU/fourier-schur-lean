import FourierSchur.CircuitAssembly.Dense01
import FourierSchur.PulseCircuits.VacuaSockets

-- Main Install Dense02
section

/-! Dense pulse assembly with the physical tensor provider selected at the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1400
noncomputable section

/- OriginalAlphabetActiveKeysSigned -/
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

theorem signedWith (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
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
    CircuitBound (segmentWith A C a dual M z h.val o.val) (fun i j => J (x i) j)
      (fun i j => J (Y (x i)) j) (Real.exp (-(Request.target A a)*Fan.Request.level z)) := by
  rw [segment_eqWith M t h o (repeats_pos A a z H.1 hD₁)]
  exact realizedWith hr hs t he u L R ha hA H hD hD₁ hC dist x hd hk hl hn hx h o

theorem segment_traceWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z h o : ℕ) :
    Trace (trigger (gatesWith A a z)) (segmentWith A C a dual M z h o)
      (Series.repeats A a (Fan.Request.input z) *
        (PulseAddress.total (Fan.Request.level z) * (slots z * Request.rounds z))) := by
  exact Series.trace_range (D:=fun _ => sliceWith A C a dual M z h o)
    (fun _ => Series.trace_range (D:=fun j => unitWith A C a dual M z (base A a dual z h o+j))
      (fun j => unit_callsWith A C a dual M z (base A a dual z h o+j)) _) _

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysPrepare -/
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

def armWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual) (z : ℕ) :
    Circuit (extentWith A C a dual (spectator A C a dual M) z) :=
  load (limit z) (groupBits z) (localBits z) (M z)
    (Commands.size A C a dual (Fan.Request.input z)) (Fan.Request.count A C a dual z)
    (slots z) (capacity z) (Request.rounds z) (depth A a z) (Rack.workspaceWith A a z)
    (clockCircuit A C a dual Q (Fan.Request.input z))

theorem arm_uniformWith [FourierSchur.MainInstall.FastWidth engine] (hm : Fast M)
    (hQ : Uniform GridPrinter.Request.parameters _ Q) :
    Uniform parameters _ (armWith A C a dual M Q) := by
  have hV := Fan.Request.pull input_fast (clock_uniform hQ)
  have hc := depth_fast A a
  have hn := Fan.Request.count_fast A C a dual
  have hm₀ := initial_fast limit_fast Rack.group_fast Rack.local_fast
  have hh := timed_uniform (D:=fun z => prefixSize A C a dual z)
    (P:=fun z => Port.extra A C a dual (Fan.Request.input z))
    hm₀ hm ((Port.cmd_fast A C a dual).comp input_fast)
    ((Port.extra_fast A C a dual).comp input_fast) hV
  have hs := space_fast (F:=fun z => trigger (gatesWith A a z)) limit_fast slots_fast
    Rack.group_fast Rack.local_fast rank_fast capacity_fast Request.rounds_fast hc
    (Rack.workspace_fastWith A a) Request.rounds_pos (uniform_trigger (Device.printedWith A a))
  exact loader_uniform (R:=localBits) (fadd hm₀ (spectator_fast A C a dual hm)) hn
    slots_fast rank_fast hc hs hh

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysPrepared -/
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

def inletWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (u : Bits (M z)) (L : Sector z k) (R : Sector z l) (dist : Haar.Design (dimension z))
    (v : States k l (2^groupBits z) (2^localBits z)) (j : Fin dist.n) :
    Space (extentWith A C a dual (spectator A C a dual M) z) :=
  prepared (c:=depth A a z) (B:=Fan.Request.count A C a dual z)
    L R (capacity z) (Request.rounds z) (Rack.workspaceWith A a z) he
    (join u (clockReady A C a dual (Fan.Request.input z) t))
    (zeros (Port.extra A C a dual (Fan.Request.input z))) dual dist v j

def activeWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (he : slots z = 2^groupBits z) (u : Bits (M z)) (L : Sector z k) (R : Sector z l)
    (dist : Haar.Design (dimension z)) :=
  packetWith A C a dual (spectator A C a dual M) z θ t he
    (join u (clockLoaded A C a dual (Fan.Request.input z) t θ)) L R dist

theorem arm_stateWith (hQ : Supplied Q z θ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (u : Bits (M z)) (L : Sector z k) (R : Sector z l) (dist : Haar.Design (dimension z))
    (v : States k l (2^groupBits z) (2^localBits z)) (j : Fin dist.n) :
    run (armWith A C a dual M Q z) (inletWith A C a dual M z t he u L R dist v j) =
      activeWith A C a dual M z θ t he u L R dist v j := by
  let x := Fan.Request.input z
  have hh := load_signal (m:=M z) (d:=Commands.size A C a dual x) (B:=Fan.Request.count A C a dual z)
    (c:=depth A a z) L R (capacity z) (Request.rounds z) (Rack.workspaceWith A a z) he u
    (clockReady A C a dual x t) (clockLoaded A C a dual x t θ)
    (zeros (Port.extra A C a dual x)) (Port.snapshot A C a dual x t θ)
    (clockCircuit A C a dual Q x) (timer_run Q x θ hQ t) false
    ((preparation k l (2^groupBits z) (2^localBits z) dual dist v) j)
  unfold armWith inletWith prepared activeWith packetWith enterWith extentWith spectator
  dsimp only [x] at hh
  with_reducible exact hh

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysSpectatorKeep -/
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

def layoutKeyWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ) :
    Layout (extentWith A C a dual (spectator A C a dual M) z)
      (extentWith A C a dual (prefixSize A C a dual) z) (M z) :=
  keepKey (limit z) (groupBits z) (localBits z) (M z) (prefixSize A C a dual z)
    (Fan.Request.count A C a dual z) (slots z) (capacity z) (Request.rounds z)
    (depth A a z) (Rack.workspaceWith A a z)

theorem key_uniformWith [FourierSchur.MainInstall.FastWidth engine] (A C a : ℝ) (dual : Bool) (hm : Fast M)
    {Z : ℕ → ℕ} (hz : Fast Z)
    {V : ∀ t, Circuit (extentWith A C a dual (prefixSize A C a dual) (Z t))}
    (hV : Uniform parameters _ V) :
    Uniform parameters (fun t => extentWith A C a dual (spectator A C a dual M) (Z t))
      (fun t => place (layoutKeyWith A C a dual M (Z t)) (V t)) := by
  refine splice_uniform ((initial_fast limit_fast Rack.group_fast Rack.local_fast).comp hz)
    (hm.comp hz) ((extent_fastWith A C a dual (spectator_fast A C a dual hm)).comp hz) ?_ hV
  intro t
  let z := Z t
  exact layout_inserts (Masked.total (limit z) (groupBits z) (localBits z)) (M z)
    (prefixSize A C a dual z) (Fan.Request.count A C a dual z) (slots z)
    (2^localBits z) (depth A a z)
    (space (limit z) (slots z) (groupBits z) (localBits z) (capacity z) (Request.rounds z)
      (depth A a z) (Rack.workspaceWith A a z))

def singleWith (A C a : ℝ) (dual : Bool) (z : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (he : slots z = 2^groupBits z) (L : Sector z k) (R : Sector z l)
    (dist : Haar.Design (dimension z)) :=
  packetWith A C a dual (prefixSize A C a dual) z θ t he
    (clockLoaded A C a dual (Fan.Request.input z) t θ) L R dist

theorem key_slotWith (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (u : Bits (M z)) (L : Sector z k) (R : Sector z l) (dist : Haar.Design (dimension z))
    (v : States k l (2^groupBits z) (2^localBits z)) (j : Fin dist.n) :
    slot (layoutKeyWith A C a dual M z) u (singleWith A C a dual z θ t he L R dist v j) =
      activeWith A C a dual M z θ t he u L R dist v j := by
  unfold layoutKeyWith singleWith activeWith packetWith enterWith
  have hh := keepKey_run (c:=depth A a z) (B:=Fan.Request.count A C a dual z)
    L R (capacity z) (Request.rounds z) (Rack.workspaceWith A a z) he u
    (clockLoaded A C a dual (Fan.Request.input z) t θ)
    (Port.snapshot A C a dual (Fan.Request.input z) t θ) false
    ((preparation k l (2^groupBits z) (2^localBits z) dual dist v) j)
  unfold extentWith spectator prefixSize
  with_reducible exact hh

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysBare -/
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

theorem blank_roomWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ) :
    start (limit z) (groupBits z) (localBits z) (spectator A C a dual M z) ≤
      extentWith A C a dual (spectator A C a dual M) z := by
  exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans
    (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _))
    (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)

def bareWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (L : Sector z k) (R : Sector z l)
    (v : States k l (2^groupBits z) (2^localBits z)) :
    Space (extentWith A C a dual (spectator A C a dual M) z) :=
  ReachPad (blank_roomWith A C a dual M z)
    (slot (flat (Masked.total (limit z) (groupBits z) (localBits z)) (spectator A C a dual M z))
      (join (zeros (M z)) (clockReady A C a dual (Fan.Request.input z) t))
      (Masked.loaded (limit z) (groupBits z) (localBits z) (registerPair L R v)))

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysSpectatorJoin -/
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

def equippedWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual) (z : ℕ)
    (V : Circuit (extentWith A C a dual (prefixSize A C a dual) z)) :=
  Interlock.close (armWith A C a dual M Q z) (place (layoutKeyWith A C a dual M z) V)

theorem arm_slotWith (hQ : Supplied Q z θ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (u : Bits (M z)) (L : Sector z k) (R : Sector z l) (dist : Haar.Design (dimension z))
    (v : States k l (2^groupBits z) (2^localBits z)) (j : Fin dist.n) :
    run (armWith A C a dual M Q z) (inletWith A C a dual M z t he u L R dist v j) =
      slot (layoutKeyWith A C a dual M z) u (singleWith A C a dual z θ t he L R dist v j) := by
  have h₁ := arm_stateWith (M:=M) (z:=z) (θ:=θ) hQ t he u L R dist v j
  have h₂ := key_slotWith (z:=z) (θ:=θ) (M:=M) t he u L R dist v j
  exact h₁.trans h₂.symm

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysSpectatorBound -/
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

theorem equipped_boundWith (hQ : Supplied Q z θ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (L : Sector z k) (R : Sector z l) (dist : Haar.Design (dimension z))
    (u : I → Fin dist.n → Bits (M z)) (hu : ∀ i, Function.Injective (u i))
    (x y : I → States k l (2^groupBits z) (2^localBits z)) (ε : ℝ)
    (V : Circuit (extentWith A C a dual (prefixSize A C a dual) z))
    (hV : let J := singleWith A C a dual z θ t he L R dist
          CircuitBound V (fun i => J (x i)) (fun i => J (y i)) ε) :
    let T := equippedWith A C a dual M Q z V
    let J := fun (i : I) (j : Fin dist.n) => inletWith A C a dual M z t he (u i j) L R dist
    let X := fun (i : I) => ∑ j : Fin dist.n, J i j (x i) j
    let Y := fun (i : I) => ∑ j : Fin dist.n, J i j (y i) j
    let E := fun i => ‖run T (X i) - Y i‖^2
    let E' := fun i => ‖run (dagger T) (Y i) - X i‖^2
    (Summable E ∧ Real.sqrt (∑' i, E i) ≤ ε) ∧
    (Summable E' ∧ Real.sqrt (∑' i, E' i) ≤ ε) := by
  unfold equippedWith
  with_reducible exact (joined_bound (V:=V) (ε:=ε) (armWith A C a dual M Q z) (layoutKeyWith A C a dual M z) u hu
    (fun i => singleWith A C a dual z θ t he L R dist (x i))
    (fun i => singleWith A C a dual z θ t he L R dist (y i))
    (fun i j => inletWith A C a dual M z t he (u i j) L R dist (x i) j)
    (fun i j => inletWith A C a dual M z t he (u i j) L R dist (y i) j)
    (fun i j => arm_slotWith (M:=M) (z:=z) (θ:=θ) hQ t he (u i j) L R dist (x i) j)
    (fun i j => arm_slotWith (M:=M) (z:=z) (θ:=θ) hQ t he (u i j) L R dist (y i) j) hV)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end
