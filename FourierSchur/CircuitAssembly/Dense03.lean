import FourierSchur.CircuitAssembly.Dense02
import FourierSchur.PulseCircuits.WireRows
import FourierSchur.PulseCircuits.VacuaSockets

-- Main Install Dense03
section

/-! Dense pulse assembly with the physical tensor provider selected at the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 261000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1400
noncomputable section

/- OriginalAlphabetActiveKeysClocked -/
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

def clockedWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual) (z h o : ℕ) :=
  equippedWith A C a dual M Q z (segmentWith A C a dual (prefixSize A C a dual) z h o)

theorem clocked_boundWith (hQ : Supplied Q z θ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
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
    (o : Fin (All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z))))
    (u : Fin dist.n → Bits (M z)) (hu : Function.Injective u) :
    let y := Select.chosenTime A C a dual (Fan.Request.input z) t h o
    let Y := QueryPrecision.evolution (blockHamiltonian k l (dimension z) dual) (dimension z:ℕ) y
    let J := fun v => ∑ j : Fin dist.n, inletWith A C a dual M z t he (u j) L R dist v j
    ‖run (clockedWith A C a dual M Q z h.val o.val) (J x) - J (Y x)‖ ≤
      Real.exp (-(Request.target A a)*Fan.Request.level z) := by
  intro y Y J
  have hs' := signedWith (M:=prefixSize A C a dual) (z:=z) (θ:=θ)
    hr hs t he (clockLoaded A C a dual (Fan.Request.input z) t θ) L R
    ha hA H hD hD₁ hC dist (fun _ : Unit => x) hd hk hl
    (by simp [hn]) (fun _ => hx) h o
  have hh := equipped_boundWith (M:=M) (z:=z) (θ:=θ) hQ t he L R dist
    (fun _ : Unit => u) (fun _ => hu) (fun _ => x) (fun _ => Y x)
    (Real.exp (-(Request.target A a)*Fan.Request.level z))
    (segmentWith A C a dual (prefixSize A C a dual) z h.val o.val)
    (by unfold singleWith; with_reducible exact hs')
  refine singleton_error (norm_nonneg _) ?_
  unfold clockedWith J
  with_reducible exact hh.1.2

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysClose -/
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

def widthPlusWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :=
  extentWith A C a dual (spectator A C a dual M) z + w

theorem extraWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :
    extentWith A C a dual (spectator A C a dual M) z ≤ widthPlusWith A C a dual M z w :=
  Nat.le_add_right _ _

def freshWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ) (w : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (L : Sector z k) (R : Sector z l)
    (x : States k l (2^groupBits z) (2^localBits z)) :=
  ReachPad (extraWith A C a dual M z w) (bareWith A C a dual M z t L R x)

def pulseBodyWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual) (z w : ℕ)
    (V : Circuit (widthPlusWith A C a dual M z w)) (h o : ℕ) :=
  Interlock.close V (extendCircuit (extraWith A C a dual M z w) (clockedWith A C a dual M Q z h o))

def CapWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (V : Circuit (widthPlusWith A C a dual M z w)) (t : ClockInput A C (Fan.Request.input z))
    (he : slots z = 2^groupBits z) (L : Sector z k) (R : Sector z l)
    (dist : Haar.Design (dimension z)) (u : Fin dist.n → Bits (M z)) : Prop :=
  ∀ v : States k l (2^groupBits z) (2^localBits z),
    ‖run V (freshWith A C a dual M z w t L R v) -
      ReachPad (extraWith A C a dual M z w)
        (∑ j : Fin dist.n, inletWith A C a dual M z t he (u j) L R dist v j)‖ ≤
      VacuumGrid.prepError (depth A a z) (slots z) (2^localBits z) * ‖v‖

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysBody -/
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

theorem pulseBody_boundWith (hQ : Supplied Q z θ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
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
    (o : Fin (All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z))))
    (u : Fin dist.n → Bits (M z)) (hu : Function.Injective u)
    (V : Circuit (widthPlusWith A C a dual M z w))
    (hv : CapWith A C a dual M z w V t he L R dist u) :
    let y := Select.chosenTime A C a dual (Fan.Request.input z) t h o
    let Y := VacuumGrid.target k l (2^groupBits z) (2^localBits z) dual y
    let B := freshWith A C a dual M z w t L R
    ‖run (pulseBodyWith A C a dual M Q z w V h.val o.val) (B x) - B (Y x)‖ ≤
      Real.exp (-(Request.target A a-1)*Fan.Request.level z) := by
  intro y Y B
  have hr' := cap_price (z:=z) he ha hA H.1 hD
  have hs' := clocked_boundWith (M:=M) (z:=z) (θ:=θ) hQ hr hs t he L R ha hA H hD hD₁ hC
    dist x hd hk hl hn hx h o u hu
  let J := fun v => ∑ j : Fin dist.n, inletWith A C a dual M z t he (u j) L R dist v j
  let δ := Real.exp (-(Request.target A a)*Fan.Request.level z)
  have hcap (v : States k l (2^groupBits z) (2^localBits z)) (hn' : ‖v‖ = 1) :
      ‖run V (B v) - ReachPad (extraWith A C a dual M z w) (J v)‖ ≤ δ :=
    by
      have hh := hv v
      rw [hn',mul_one] at hh
      unfold B J δ
      with_reducible exact hh.trans hr'
  have hy : ‖Y x‖ = 1 := (VacuumGrid.target_norm dual y x).trans hn
  unfold B freshWith pulseBodyWith
  refine le_trans ?_ (relax_three H.1)
  with_reducible refine (two_caps (extraWith A C a dual M z w) V (clockedWith A C a dual M Q z h.val o.val)
    (bareWith A C a dual M z t L R x) (bareWith A C a dual M z t L R (Y x)) (J x) (J (Y x)) ?_ ?_ ?_)
  · unfold B freshWith at hcap
    with_reducible exact hcap x hn
  · unfold B freshWith at hcap
    with_reducible exact hcap (Y x) hy
  unfold J Y VacuumGrid.target y
  with_reducible exact hs'

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysBodyUniform -/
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

variable {Z W H O : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlusWith A C a dual M z (W z))}

theorem widthPlus_fastWith [FourierSchur.MainInstall.FastWidth engine] (A C a : ℝ) (dual : Bool) (hm : Fast M) (hw : Fast W) :
    Fast (fun z => widthPlusWith A C a dual M z (W z)) :=
  fadd (extent_fastWith A C a dual (spectator_fast A C a dual hm)) hw

theorem clocked_uniformWith [FourierSchur.MainInstall.FastWidth engine] (hm : Fast M)
    (hq : Uniform GridPrinter.Request.parameters _ Q)
    (hz : Fast Z) (hh : Fast H) (ho : Fast O) :
    Uniform parameters (fun i => extentWith A C a dual (spectator A C a dual M) (Z i))
      (fun i => clockedWith A C a dual M Q (Z i) (H i) (O i)) := by
  have ha := uniform_reindex (arm_uniformWith hm hq) hz
  have hs := (segment_uniformWith A C a dual (prefix_fast A C a dual) hz hh ho).1
  have he := key_uniformWith A C a dual hm hz hs
  unfold clockedWith equippedWith
  with_reducible exact uniform_close ha he

theorem pulseBody_uniformWith [FourierSchur.MainInstall.FastWidth engine] (hm : Fast M) (hw : Fast W)
    (hq : Uniform GridPrinter.Request.parameters _ Q)
    (hv : Uniform parameters _ V)
    (hz : Fast Z) (hh : Fast H) (ho : Fast O) :
    Uniform parameters (fun i => widthPlusWith A C a dual M (Z i) (W (Z i)))
      (fun i => pulseBodyWith A C a dual M Q (Z i) (W (Z i)) (V (Z i)) (H i) (O i)) := by
  have he := (widthPlus_fastWith A C a dual hm hw).comp hz
  have hs := clocked_uniformWith hm hq hz hh ho
  have hU := PulseSlot.Variable.Physical.extend_uniform he
    (fun i => extraWith A C a dual M (Z i) (W (Z i))) hs
  unfold pulseBodyWith
  with_reducible exact uniform_close (uniform_reindex hv hz) hU

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysParity -/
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

def onWordsWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (F : Circuit (rawWidth z)) : Circuit (widthPlusWith A C a dual M z w) :=
  extendCircuit (extraWith A C a dual M z w)
    (extendCircuit (blank_roomWith A C a dual M z)
      (place (flat (Masked.total (Fan.Request.limit z) (groupBits z) (localBits z)) (spectator A C a dual M z))
        (extendCircuit (wordRoom z) F)))

theorem onWords_lengthWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (F : Circuit (rawWidth z)) : (onWordsWith A C a dual M z w F).length = F.length := by
  rw [onWordsWith,extend_length,extend_length,place_length,extend_length]

theorem onWords_actionWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (w : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (L : Sector z k) (R : Sector z l)
    (hj : j ≤ dimension z) (v : States k l (2^groupBits z) (2^localBits z)) :
    let B := freshWith A C a dual M z w t L R
    run (onWordsWith A C a dual M z w (PulseSlot.Variable.Physical.phase (groupBits z) (localBits z) (Fan.Request.limit z) j)) (B v) =
      B (parity k l (dimension z) (inside hj) v) := by
  intro B
  dsimp only [onWordsWith,B,freshWith,bareWith]
  rw [extend_action,extend_action]
  refine congrArg (ReachPad _) ?_
  refine congrArg (ReachPad _) ?_
  refine Eq.trans (ShuffleLift.slot_run (flat (Masked.total (Fan.Request.limit z) (groupBits z)
    (localBits z)) (spectator A C a dual M z)) _ _ _) ?_
  refine congrArg (ShuffleLift.slot _ _) ?_
  have hh := masked_action (K:=Fan.Request.limit z) (p:=groupBits z) (r:=localBits z) hj L R v
  dsimp only at hh
  exact hh

end FourierSchur.OriginalAlphabet.ActiveKeys

/- PulseSlotVacuaPrintRouteSpace -/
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

open BitCircuit (width)
open DigitalPulse.Arithmetic (Input)
open DigitalPulse.Edge.Binary.Order (inletCount)
open OriginalAlphabet.RowMove.Matrix (rowSize store)
variable {d u : ℕ}

open DigitalPulse.Edge.Dispatch.Coordinate.Inline.Rates (width_mono)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (wires)
open DigitalPulse.Edge.Dispatch (spanAt)
open OriginalAlphabet.ActiveKeys (space)

def spaceFeeWith {X : Type} [CommSemiring X] (R : X) :=
  routerFee R + (deviceFeeWith R + 200*R)

theorem spaceFee_evalWith (P : Polynomial ℕ) (L : ℕ) :
    (spaceFeeWith P).eval L = spaceFeeWith (P.eval L) := by
  simp only [spaceFeeWith,deviceFeeWith_poly,deviceFeeWith_nat,deviceFee,Polynomial.eval_comp,eval_add,eval_mul,eval_pow,eval_ofNat,routerFee_eval]

theorem space_boundWith (hK : 0 < K) (hg : 0 < g) (hb : 2*2^w ≤ b) (hq : 0 < q)
    (h : widthN (K+g*b^2) ≤ R) (hp : p+2 ≤ R) (hw : w+1 ≤ R)
    (hc : 0 < c) (ht : ticks c ≤ R) (hN : N ≤ b^2*deviceFeeWith R) :
    space K g p w b q c N ≤ (K+g*b^2)*spaceFeeWith R := by
  have hb₀ : 0 < b := (by positivity : 0 < 2*2^w).trans_le hb
  have hs := (local_room hg hb h hw hc ht).row_bound hq N
  have hr : spanAt K g K w b q c N ≤ b^2*(deviceFeeWith R + 200*R) := by
    refine ((Nat.sub_le _ _).trans hs).trans ?_
    rw [Nat.mul_add, Nat.mul_left_comm (b^2) 200]
    exact Nat.add_le_add_right hN _
  unfold space OriginalAlphabet.Unpack.bank spaceFeeWith
  rw [Nat.mul_add (K+g*b^2),Nat.add_mul K _ (deviceFeeWith R + 200*R), Nat.mul_assoc g (b^2)]
  exact Nat.add_le_add (room_bound hK hb₀ h hp hw)
    ((Nat.mul_le_mul_left _ hr).trans (Nat.le_add_left _ _))

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

/- PulseSlotVacuaRequest -/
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

abbrev allowanceWith (A C u : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) :=
  widthPlusWith A C u dual (memory u) z (Print.extra A u T z)

theorem room_firstWith (A C u : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) :
    Print.initial A C u dual z ≤ allowanceWith A C u dual T z :=
  (ActiveKeys.blank_roomWith A C u dual (memory u) z).trans
    (ActiveKeys.extraWith A C u dual (memory u) z (Print.extra A u T z))

theorem room_secondWith (A C u : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) :
    Print.initial A C u dual z + reserved A C u dual z + Print.width A u T z ≤
    allowanceWith A C u dual T z := by
  rw [Print.width,Print.axes,← Nat.add_assoc,planeWidth]
  exact Nat.add_le_add_right
    (space_for_plane (Fan.Request.limit z) (groupBits z) (localBits z)
      (ActiveKeys.spectator A C u dual (memory u) z) (Fan.Request.count A C u dual z)
      (Fan.Request.slots z) (Request.capacity z) (Request.rounds z)
      (depth A u z) (Rack.workspaceWith A u z)) _

theorem allowance_fastWith [FourierSchur.MainInstall.FastWidth engine] (A C u : ℝ) (dual : Bool) (ht : Fast T) :
    Fast (allowanceWith A C u dual T) :=
  ActiveKeys.widthPlus_fastWith A C u dual (Print.memory_fast u) (Print.extra_fast A u ht)

def entranceWith (A C u : ℝ) (dual : Bool) (hu : 0 ≤ u) (T : ℕ → ℕ)
    (Z : ∀ c, Circuit (2*c + T c)) (z : ℕ) : Circuit (allowanceWith A C u dual T z) :=
  joint (Print.initial A C u dual z) (reserved A C u dual z) (room_firstWith A C u dual T z)
    (room_secondWith A C u dual T z) (Print.sampler A C u dual hu z) (Print.gaussian A u T Z z)

theorem entrance_uniformWith [FourierSchur.MainInstall.FastWidth engine] (A C u : ℝ) (dual : Bool) (hu : 0 ≤ u) (ht : Fast T)
    (hz : Uniform parameters _ Z) :
    Uniform parameters (allowanceWith A C u dual T) (entranceWith A C u dual hu T Z) ∧
    Uniform parameters (allowanceWith A C u dual T) (fun z => dagger (entranceWith A C u dual hu T Z z)) :=
  joint_uniform (T:=reserved A C u dual)
    (fadd (Print.initial_fast A C u dual) (reserved_fast A C u dual))
    (allowance_fastWith A C u dual ht) (room_firstWith A C u dual T) (room_secondWith A C u dual T)
    (Print.sampler_uniform A C u dual hu).1 (Print.gaussian_uniform A u ht hz).1

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end
