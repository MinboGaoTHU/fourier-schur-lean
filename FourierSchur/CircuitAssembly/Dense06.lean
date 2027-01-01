import FourierSchur.CircuitAssembly.Dense05
import FourierSchur.PulseCircuits.WireRows
import FourierSchur.AlphabetCircuits.ActiveKeysAmplitude

-- Main Install Dense06
section

/-! Dense pulse assembly with the physical tensor provider selected at the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1400
noncomputable section

/- OriginalAlphabetActiveKeysDigital -/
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

def digitalWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlusWith A C a dual M z w)) :=
  (List.range (All.digits A C (Tape.request (Fan.Request.input z)))).flatMap
    (digitWith A C a dual M Q z w j V)

theorem digit_minWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlusWith A C a dual M z w)) (h : ℕ) :
    1 ≤ (digitWith A C a dual M Q z w j V h).length := by
  have ho := All.stride_pos (Tape.outer A a) a dual (Tape.request (Fan.Request.input z))
  rw [All.stride_eq] at ho
  have hh := Nat.pos_of_mul_pos_right ho
  exact Nat.le_trans hh (Series.expand_length _ _ (switched_minWith A C a dual M Q z w j V h))

theorem digital_uniformWith [FourierSchur.MainInstall.FastWidth engine] (hm : Fast M) (hw : Fast W) (hj : Fast J)
    (hq : Uniform GridPrinter.Request.parameters _ Q) (hv : Uniform parameters _ V) :
    let U := fun z => digitalWith A C a dual M Q z (W z) (J z) (V z)
    let N := fun z => widthPlusWith A C a dual M z (W z)
    Fast N ∧ Uniform parameters N U ∧ Uniform parameters N (fun z => dagger (U z)) := by
  intro U N
  have hn := widthPlus_fastWith A C a dual hm hw
  have hU := uniform_range
    (fun z => digitWith A C a dual M Q z (W z) (J z) (V z)) hn
    ((All.digits_fast A C).comp (Tape.request_fast.comp input_fast))
    (fun z => Series.expand_length _ _ (digit_minWith A C a dual M Q z (W z) (J z) (V z)))
    (digit_uniformWith hm hw hj hq hv TMPair.unpair.fst TMPair.unpair.snd)
  exact ⟨hn,hU,TMAdjoint.uniform_dagger hU⟩

end FourierSchur.OriginalAlphabet.ActiveKeys

/- PulseSlotVacuaPrintGateBudget -/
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

open Model Control NandCompiler
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch.Coordinate.Inline
open OriginalAlphabet
open OriginalAlphabet.Port (span)
open HaarDynamics (PulseChoice)
variable {n m : ℕ}

open DigitalPulse.Edge.Echo.Local (trigger)
open OriginalAlphabet.Fan.Request (slots_pos)

attribute [local irreducible] volumeTerm registerRule gateFee

theorem unit_budgetWith (C : ℝ) (dual : Bool) (M : ℕ → ℕ) (z i : ℕ)
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Request.level z) (hD : (Request.dim z:ℝ) ≤ Real.exp (a*Request.level z))
    (hK : (Request.limit z:ℝ) ≤ Real.exp (a*Request.level z)) :
    (ActiveKeys.unitWith A C a dual M z i).length ≤
      Request.limit z * (volumeRule * gateFee (registerRule A a)).eval (Request.level z) +
      (Request.slots z * ClockLift.Request.rounds z) * (trigger (ClockLift.Device.gatesWith A a z)).length := by
  obtain ⟨h,hp,hw,ht,_⟩ := addresses_le hA ha hL hD hK
  have hb : 2*2^localBits z ≤ OriginalAlphabet.ClockLift.Request.capacity z :=
    OriginalAlphabet.ClockLift.Request.room z hL
  have hs := step_price (p:=groupBits z) (M z) (slots_pos z)
    (ClockLift.Series.atTime A C a dual (Request.input z) i)
    (ClockLift.Series.label A C a dual (Request.input z) i) (trigger (ClockLift.Device.gatesWith A a z))
    hb (ClockLift.Request.rounds_pos z) (precision_positive A a z) h hp hw ht
  exact product_gate (Request.level z) volumeRule (registerRule A a) hs
    (volume_bound hL) (register_eval A a z)

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

/- OriginalAlphabetActiveKeysDigitStep -/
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

open Retained (State evolution evolution_norm evolution_zero evolution_add)

theorem digit_stepWith (hQ : Supplied Q z θ)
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
    (u : Fin dist.n → Bits (M z)) (hu : Function.Injective u)
    (V : Circuit (widthPlusWith A C a dual M z w))
    (hv : CapWith A C a dual M z w V t he L R dist u)
    (hj : j ≤ dimension z) (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z) :
    let y := selected A C (Fan.Request.input z) t h
    let B := freshWith A C a dual M z w t L R
    ‖run (digitWith A C a dual M Q z w j V h.val) (B x) -
      B (QueryPrecision.evolution (restricted k l hj dual) (dimension z:ℕ) y x)‖ ≤
      Real.exp (-(Tape.outer A a)*Fan.Request.level z) := by
  cases dual
  · with_reducible exact (false_digitWith (M:=M) (z:=z) (θ':=θ) hQ hr hs t he L R ha hA H hD hD₁ hC
      dist x hd hk hl hn hx h u hu V hv hj)
  · with_reducible exact (true_digitWith (M:=M) (z:=z) (θ':=θ) hQ hr hs t he L R ha hA H hD hD₁ hC
      dist x hd hk hl hn hx h u hu V hv hj hb)

def encodedWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (L : Sector z k) (R : Sector z l)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (x : State k l j (Fan.Request.dim z)) :=
  freshWith A C a dual M z w t L R (pad k l (inside hj) hw x)

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysCounters -/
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

open DigitalPulse.Edge.Guard (both_sides charged)

theorem turned_traceWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlusWith A C a dual M z w)) (h o : ℕ) :
    Trace (trigger (gatesWith A a z)) (switchedWith A C a dual M Q z w j V h o)
      (callsPerSegment A a z) := by
  unfold switchedWith pulseBodyWith clockedWith equippedWith Interlock.close extendCircuit
  exact both_sides _ (both_sides _ (.atWires _ (both_sides _ (.atWires _
    (segment_traceWith A C a dual (prefixSize A C a dual) z h o)))))

theorem digital_traceWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlusWith A C a dual M z w)) :
    let D := digitalWith A C a dual M Q z w j V
    let T := trigger (gatesWith A a z)
    let n := invocations A C a dual z
    Trace T D n ∧ Trace (dagger T) (dagger D) n := by
  intro D T n
  have hh : Trace T D n :=
    Series.trace_range (D:=digitWith A C a dual M Q z w j V)
      (fun h => Series.trace_range (D:=switchedWith A C a dual M Q z w j V h)
        (turned_traceWith A C a dual M Q z w j V h) _) _
  exact ⟨hh,inverted hh⟩

omit engine in
theorem move_pairWith (m b c d : ℕ) :
    m+(b+(c+d+c)+b)+m = 2*m + 2*b + 2*c + d := by ring

theorem switched_countWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlusWith A C a dual M z w)) (h o : ℕ) :
    let p := clockCircuit A C a dual Q (Fan.Request.input z)
    let u := segmentWith A C a dual (prefixSize A C a dual) z h o
    let f := PulseSlot.Variable.Physical.phase (groupBits z) (localBits z) (Fan.Request.limit z) j
    (switchedWith A C a dual M Q z w j V h o).length =
      2*(if flipped dual z o then f.length else 0) + 2*V.length + 2*p.length + u.length := by
  intro p u f
  rw [switched_lengthWith,switchWith]
  unfold p u
  split
  · rw [onWords_lengthWith A C a dual M z w f]
    exact move_pairWith f.length V.length p.length u.length
  rw [List.length_nil]
  ring

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysEncoded -/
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

open Retained (State evolution evolution_norm evolution_zero evolution_add)

theorem encoded_digitWith (hQ : Supplied Q z θ)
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
    (V : Circuit (widthPlusWith A C a dual M z w))
    (hv : CapWith A C a dual M z w V t he L R dist u)
    (hj : j ≤ Fan.Request.dim z) (hw : Fan.Request.dim z ≤ dimension z) (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z) :
    let B := encodedWith A C a dual M z w t L R (hj.trans hw) hw
    let y := angleAt A C (Fan.Request.input z) t h
    ‖run (digitWith A C a dual M Q z w j V h.val) (B x) -
      B (evolution k l j (Fan.Request.dim z) dual y x)‖ ≤
      Real.exp (-(Tape.outer A a)*Fan.Request.level z) := by
  intro B y
  let i := hj.trans hw
  let v := pad k l (inside i) hw x
  have hv' : ‖v‖ = 1 := (pad_norm (inside i) hw x).trans hn
  have hx : SetZero v := pad_setZero i hw x
  obtain ⟨hk,hl⟩ := counts (z:=z) ha H.1 hD hj L R x hn
  have hh := digit_stepWith (M:=M) (z:=z) (θ:=θ) hQ hr hs t he L R ha hA H hD hD₁ hC
    dist v hd hk hl hv' hx h u hu V hv i hb
  dsimp only at hh
  rw [selected_eq] at hh
  have heq := exact_evolution i hw (hD₁.trans hw) dual (Fan.Request.dim z) y x
  unfold v at hh
  unfold B encodedWith OriginalAlphabet.Retained.evolution
  let D := freshWith A C a dual M z w t L R
  have hg := change_target D (run (digitWith A C a dual M Q z w j V h.val) (D (pad k l (inside i) hw x)))
    heq (δ:=Real.exp (-(Tape.outer A a)*Fan.Request.level z))
    (by unfold D y; with_reducible exact hh)
  unfold D i at hg
  with_reducible exact hg

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysCount -/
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

open DigitalPulse.Edge.Guard (both_sides charged)

theorem digital_countWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlusWith A C a dual M z w)) :
    let x := Fan.Request.input z
    let p := clockCircuit A C a dual Q x
    let b := PulseSlot.Variable.Physical.phase (groupBits z) (localBits z) (Fan.Request.limit z) j
    let H := All.digits A C (Tape.request x)
    let O := All.outer (Tape.outer A a) a dual (Tape.request x)
    (digitalWith A C a dual M Q z w j V).length =
      ∑ h ∈ Finset.range H, ∑ o ∈ Finset.range O,
        (2*(if flipped dual z o then b.length else 0) + 2*V.length + 2*p.length +
        Series.repeats A a x * ∑ i ∈ Finset.range (PulseAddress.total (Fan.Request.level z)),
          (unitWith A C a dual (prefixSize A C a dual) z (base A a dual z h o+i)).length) := by
  intro x p b H O
  rw [digitalWith,printed_size]
  refine Finset.sum_congr rfl ?_
  intro h _
  rw [digitWith,printed_size]
  refine Finset.sum_congr rfl ?_
  intro o _
  rw [switched_countWith,segmentWith,printed_size,Finset.sum_const,Finset.card_range,smul_eq_mul,
    sliceWith,printed_size]

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Main Install Dense07
section

/-! Dense pulse assembly with the physical tensor provider selected at the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1400
noncomputable section

/- OriginalAlphabetActiveKeysDecode -/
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

open Retained (State evolution evolution_norm evolution_zero evolution_add)

open PulseSlot.Signed (duration)

theorem digital_unitWith (hQ : Supplied Q z θ)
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
    (V : Circuit (widthPlusWith A C a dual M z w))
    (hv : CapWith A C a dual M z w V t he L R dist u)
    (hj : j ≤ Fan.Request.dim z) (hw : Fan.Request.dim z ≤ dimension z) (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z)
    (hp : coefficient A C+1 ≤ Fan.Request.level z)
    (ht : |PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t| ≤ 1) :
    let B := encodedWith A C a dual M z w t L R (hj.trans hw) hw
    let y := PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t
    ‖run (digitalWith A C a dual M Q z w j V) (B x) -
      B (evolution k l j (Fan.Request.dim z) dual y x)‖ ≤ Real.exp (-A*Fan.Request.level z) := by
  intro B y
  have hh := (request_level (Fan.Request.input z) H.1).1
  have hd' := digital_loss A C a (Fan.Request.input z) H.1 hp
  have heq := read_angles A C (Fan.Request.input z) hh t
  rw [PulseSlot.Signed.decoded _ ht] at heq
  unfold y digitalWith
  rw [← heq]
  refine le_trans ?_ hd'
  with_reducible refine (accumulate_range dual (digitWith A C a dual M Q z w j V)
    B (angleAt A C (Fan.Request.input z) t) _ ?_ x hn)
  intro h v hn'
  have ha' := encoded_digitWith (M:=M) (z:=z) (θ:=θ) hQ hr hs t he L R ha hA H hD hD₁ hC
    dist v hd hn' h u hu V hv hj hw hb
  unfold B
  unfold Fan.Request.level at ha'
  with_reducible exact ha'

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysAmplitude -/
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

open Retained (State evolution evolution_norm evolution_zero evolution_add)

theorem encode_smulWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (w : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (L : Sector z k) (R : Sector z l)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (c : ℂ) (v : State k l j (Fan.Request.dim z)) :
    let B := encodedWith A C a dual M z w t L R hj hw
    B (c • v) = c • B v := by
  intro B
  unfold B encodedWith freshWith bareWith
  rw [map_smul (pad k l (inside hj) hw)]
  refine carry (ReachPad _) c (carry (ReachPad _) c ?_)
  refine carry (ShuffleLift.slot (flat
    (Masked.total (Fan.Request.limit z) (groupBits z) (localBits z)) (spectator A C a dual M z))
    (join (zeros (M z)) (clockReady A C a dual (Fan.Request.input z) t))) c ?_
  exact carry (Masked.loaded _ _ _) c (lift_smul L R c _)

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysComplete -/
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

open Retained (State evolution evolution_norm evolution_zero evolution_add)

theorem digital_boundWith (hQ : Supplied Q z θ)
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
    (V : Circuit (widthPlusWith A C a dual M z w))
    (hv : CapWith A C a dual M z w V t he L R dist u)
    (hj : j ≤ Fan.Request.dim z) (hw : Fan.Request.dim z ≤ dimension z) (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z)
    (hp : coefficient A C+1 ≤ Fan.Request.level z)
    (ht : x ≠ 0 → |PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t| ≤ 1) :
    let B := encodedWith A C a dual M z w t L R (hj.trans hw) hw
    let y := PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t
    let Y := evolution k l j (Fan.Request.dim z) dual y x
    let U := digitalWith A C a dual M Q z w j V
    ‖run U (B x) - B Y‖ ≤ ‖x‖ * Real.exp (-A*Fan.Request.level z) ∧
      ‖run (dagger U) (B Y) - B x‖ ≤ ‖x‖ * Real.exp (-A*Fan.Request.level z) := by
  intro B y Y U
  unfold Y
  with_reducible refine (ampfactor U B ?_ dual y _ x ?_)
  · unfold B
    with_reducible exact encode_smulWith (z:=z) A C a dual M w t L R (hj.trans hw) hw
  intro h₀ v hn
  unfold B y U
  with_reducible exact (digital_unitWith (M:=M) (z:=z) (θ:=θ) hQ hr hs t he L R ha hA H hD hD₁ hC
    dist v hd hn u hu V hv hj hw hb hp (ht h₀))

end FourierSchur.OriginalAlphabet.ActiveKeys

/- PulseSlotWireFanSpace -/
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

def fanWidthWith (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (dual : Bool) (z : ℕ) :=
  Vacua.allowanceWith (fanAccuracy A r) (Vacua.precisionFactor u) u dual T (fan z)

theorem fanWidth_fastWith [FourierSchur.MainInstall.FastWidth engine] (A : ℝ) (r : ℕ) (u : ℝ) (ht : Fast T) (dual : Bool) :
    Fast (fanWidthWith A r u T dual) :=
  (Vacua.allowance_fastWith (fanAccuracy A r) (Vacua.precisionFactor u) u dual ht).comp fan_fast

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

/- OriginalAlphabetActiveKeysShadowMachine -/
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

theorem clock_fitsWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :
    clockAt M z + Timed.clock A C (Fan.Request.input z) ≤ widthPlusWith A C a dual M z w := by
  unfold clockAt
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left (Nat.add_le_add_left (clock_under A C a dual (Fan.Request.input z)) _)
    _).trans ((blank_roomWith A C a dual M z).trans (extraWith A C a dual M z w))

def stampsWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :
    Stamp (widthPlusWith A C a dual M z w) (annotations A C z) :=
  Stamp.plan (b:=digits (groupBits z) (localBits z))
    (Nat.add_pos_left (Nat.succ_pos _) (Fan.Request.limit z)) (Nat.succ_pos _)
    ((wordRoom z).trans (Nat.le_add_right _ _)) (clock_fitsWith A C a dual M z w)

def guardedWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlusWith A C a dual M z w)) :=
  (stampsWith A C a dual M z w).protect (digitalWith A C a dual M Q z w j V)

theorem guarded_traceWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlusWith A C a dual M z w)) :
    let D := guardedWith A C a dual M Q z w j V
    let T := trigger (gatesWith A a z)
    let n := invocations A C a dual z
    Trace T D n ∧ Trace (dagger T) (dagger D) n := by
  have hh := Stamp.protect_trace (stampsWith A C a dual M z w)
    (digital_traceWith A C a dual M Q z w j V).1
  exact ⟨hh,inverted hh⟩

theorem guarded_lengthWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlusWith A C a dual M z w)) :
    (guardedWith A C a dual M Q z w j V).length ≤ annotations A C z*12 +
      (digitalWith A C a dual M Q z w j V).length :=
  Stamp.protect_length _ _

end FourierSchur.OriginalAlphabet.ActiveKeys

/- OriginalAlphabetActiveKeysShadowFull -/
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

theorem stamps_uniformWith [FourierSchur.MainInstall.FastWidth engine] (A C a : ℝ) (dual : Bool) (hm : Fast M) (hw : Fast W) :
    Uniform parameters (fun z => widthPlusWith A C a dual M z (W z)+annotations A C z)
      (fun z => (stampsWith A C a dual M z (W z)).gates) := by
  have hK := fadd limit_fast limit_fast
  have hB := fadd (fadd Rack.group_fast Rack.local_fast) (fast_const 1)
  have hC := (Timed.clock_fast A C).comp input_fast
  have hs := fadd (Masked.total_fast limit_fast Rack.group_fast Rack.local_fast) hm
  have hv := widthPlus_fastWith A C a dual hm hw
  have h := Stamp.plan_uniform (K:=fun z => Fan.Request.limit z+Fan.Request.limit z)
    (B:=fun z => digits (groupBits z) (localBits z)) (S:=clockAt M)
    (C:=fun z => Timed.clock A C (Fan.Request.input z))
    (N:=fun z => widthPlusWith A C a dual M z (W z))
    (fun _ => Nat.add_pos_left (Nat.succ_pos _) _) (fun _ => Nat.succ_pos _)
    (fun z => (wordRoom z).trans (Nat.le_add_right _ _))
    (fun z => clock_fitsWith A C a dual M z (W z)) hK hB hC hs hv
  exact h

def protectedWidthWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :=
  widthPlusWith A C a dual M z w + annotations A C z

theorem guarded_uniformWith [FourierSchur.MainInstall.FastWidth engine] (hm : Fast M) (hw : Fast W) (hj : Fast J)
    (hq : Uniform GridPrinter.Request.parameters _ Q) (hv : Uniform parameters _ V) :
    let U := fun z => guardedWith A C a dual M Q z (W z) (J z) (V z)
    let N := fun z => protectedWidthWith A C a dual M z (W z)
    Fast N ∧ Uniform parameters N U ∧ Uniform parameters N (fun z => dagger (U z)) := by
  intro U N
  obtain ⟨hs,hU,_⟩ := digital_uniformWith hm hw hj hq hv
  have hn := fadd hs (annotations_fast A C)
  have hu := SmallEraseTM.uniform_flat hU (annotations A C) hn
  have hf := uniform_close (stamps_uniformWith A C a dual hm hw) hu
  exact ⟨hn,hf,TMAdjoint.uniform_dagger hf⟩

theorem stamps_freshWith (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (i : Branches z)
    (v : States (occupied i.1.1).card (occupied i.2.1).card (2^groupBits z) (2^localBits z)) :
    (stampsWith A C a dual M z w).Stamped (Stamp.tagWord i t)
      (freshWith A C a dual M z w t (Stamp.entry i) (Stamp.exitWord i) v) := by
  let ρ := Fan.Request.input z
  let h := (blank_roomWith A C a dual M z).trans (extraWith A C a dual M z w)
  have hh := Stamp.capture_frame (K:=Fan.Request.limit z)
    (p:=groupBits z) (w:=localBits z) (c:=Timed.clock A C ρ)
    (Nat.add_pos_left (Nat.succ_pos _) _) (Nat.succ_pos _) (Commands.size A C a dual ρ)
    (clock_under A C a dual ρ) (M z) h (zeros (M z)) (clockReady A C a dual ρ t) i v
  rw [read_clock] at hh
  unfold freshWith bareWith
  rw [ReachPad_comp]
  unfold stampsWith spectator
  dsimp only [ρ,h] at hh
  dsimp only [start,spectator,Masked.total,dataSize,digits,clockAt,annotations,rawWidth] at hh ⊢
  with_reducible exact hh

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end
