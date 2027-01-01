import FourierSchur.Uniformity.PositiveElementaryUniform
import FourierSchur.PulseCircuits.PortIntro
import FourierSchur.Uniformity.PositiveMatrixSign
import FourierSchur.Uniformity.BranchBchRate

-- Pulse Slot Port Full Encoded
section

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
      Real.exp (-(Tape.outer A a)*Fan.Request.level z) := by
  intro B y
  let i := hj
  let v := pad k l (inside i) hw x
  have hv' : ‖v‖ = 1 := (pad_norm (inside i) hw x).trans hn
  have hx : SetZero v := pad_setZero i hw x
  have hh := digit_step (M:=M) (z:=z) (θ:=θ) hQ hr hs t he L R ha hA H hD hD₁ hC
    dist v hd hk hl hv' hx h u hu V hv i hb
  dsimp only at hh
  rw [selected_eq] at hh
  have heq := exact_evolution i hw (hD₁.trans hw) dual (Fan.Request.dim z) y x
  unfold v at hh
  unfold B encoded OriginalAlphabet.Retained.evolution
  let D := fresh A C a dual M z w t L R
  have hg := change_target D (run (digit A C a dual M Q z w j V h.val) (D (pad k l (inside i) hw x)))
    heq (δ:=Real.exp (-(Tape.outer A a)*Fan.Request.level z))
    (by unfold D y; with_reducible exact hh)
  unfold D i at hg
  with_reducible exact hg

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Port Full Decode
section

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
      B (evolution k l j (Fan.Request.dim z) dual y x)‖ ≤ Real.exp (-A*Fan.Request.level z) := by
  intro B y
  have hh := (request_level (Fan.Request.input z) H.1).1
  have hd' := digital_loss A C a (Fan.Request.input z) H.1 hp
  have heq := read_angles A C (Fan.Request.input z) hh t
  rw [PulseSlot.Signed.decoded _ ht] at heq
  unfold y digital
  rw [← heq]
  refine le_trans ?_ hd'
  with_reducible refine (accumulate_range dual (digit A C a dual M Q z w j V)
    B (angleAt A C (Fan.Request.input z) t) _ ?_ x hn)
  intro h v hn'
  have ha' := padded_encoded_digit (M:=M) (z:=z) (θ:=θ) hQ hr hs t he L R ha hA H hD hD₁ hC
    dist v hd hn' h u hu V hv hk hl hj hw hb
  unfold B
  unfold Fan.Request.level at ha'
  with_reducible exact ha'

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Port Full Complete
section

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
      ‖run (dagger U) (B Y) - B x‖ ≤ ‖x‖ * Real.exp (-A*Fan.Request.level z) := by
  intro B y Y U
  unfold Y
  with_reducible refine (ampfactor U B ?_ dual y _ x ?_)
  · unfold B
    with_reducible exact encode_smul (z:=z) A C a dual M w t L R hj hw
  intro h₀ v hn
  unfold B y U
  with_reducible exact (padded_digital_unit (M:=M) (z:=z) (θ:=θ) hQ hr hs t he L R ha hA H hD hD₁ hC
    dist v hd hn u hu V hv (hlen h₀).1 (hlen h₀).2 hj hw hb hp (ht h₀))

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Wire Machine Invoice
section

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
      squares l ≤ sites z * (tableRule * (S true + S false)).eval (height z) := by
  intro b c l S lib
  obtain ⟨g,hg,hf,hr⟩ := same_bill hs (2^low z)
  have hx := clock_limit hA hl
  have hn := payload_limit ha (fan_lower hl) ht hD
  refine ⟨g,hg.trans (bothFees (sites_pos z) hx hn P₀),hf,hr,?_⟩
  rw [show squares l = c*(2^low z)^2 from Visit.parts_weight c (2^low z)]
  exact encounter_bound (P₁:=S) (K:=sites z) (calls:=atFan A r u z)
    hx (fan_tensors A r u z (fan_lower hl) hd)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Port Full Joint
section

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
    ‖run G (B x) - B y‖ ≤ ε ∧ ‖run (dagger G) (B y) - B x‖ ≤ ε := by
  intro B y G ε
  unfold B G guarded ε
  with_reducible refine (branch_join A C a dual M z w hj hw x y
    (digital A C a dual M Q z w j V) _ (Real.exp_pos _).le ?_)
  rintro ⟨t,i⟩
  have ht' : x t i ≠ 0 →
      |PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t| ≤ 1 := by
    intro hh
    apply ht t
    intro hz
    exact hh (by rw [hz]; rfl)
  have hh := padded_digital_bound (M:=M) (z:=z) (θ:=θ) hQ hr hs t he (Stamp.entry i) (Stamp.exitWord i)
    ha hA H hD hD₁ hC dist (x t i) hd u hu V (hv t i) (hlen t i) hj hw hb hp ht'
  dsimp only at hh
  dsimp only [branchInput,y]
  rw [evolveAll_at]
  with_reducible exact hh.1

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Port Full Machine
section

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
    ‖run G (B x) - B y‖ ≤ ε ∧ ‖run (dagger G) (B y) - B x‖ ≤ ε := by
  obtain ⟨θ,hq,hr,hs⟩ := Vacua.provides (z:=z) (Q:=Q) hQ
  obtain ⟨H,hb,hp⟩ := Vacua.ready A a _ hL
  have he := Vacua.full_slots z hdense
  have hstart : 240 ≤ Fan.Request.level z := H.1
  have hv (t : Clocks A (precisionFactor a) z) (i : Branches z) :=
    Vacua.cap A (precisionFactor a) a dual ha₀ z hstart t he (Stamp.entry i) (Stamp.exitWord i) hz
  unfold padded_assembly machine
  with_reducible exact (padded_guarded_bound (Q:=Q) (M:=Vacua.Print.memory a) (z:=z)
    (θ:=θ) (w:=Vacua.Print.extra A a T z)
    hq hr hs he ha hA H hd hd₁ (coefficient_lower a)
    (Vacua.design a z hstart) x (Vacua.design_good a z hstart)
    (Vacua.key a z hstart) (Vacua.key_inj a z hstart)
    (entrance A (precisionFactor a) a dual ha₀ T Z₀ z) hv hj (has_room z) hb hp hlen ht)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Port Full Reference
section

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
      (Summable F ∧ Real.sqrt (∑' i, F i) ≤ Real.exp (-A*Fan.Request.level z)) := by
  intro B y G E F
  let n := fun i => Real.sqrt (∑ t, ‖x i t‖^2)
  have ha' : HasSum (fun i => n i ^ 2) 1 := by
    simp only [n,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    exact hn
  unfold E F
  with_reducible refine (by_reference G (fun i => B (x i)) (fun i => B (y i))
    n _ (Real.exp_pos _).le ha' ?_)
  intro i
  unfold n G B y
  with_reducible exact (padded_machine_bound A a dual ha₀ Q J z hQ hz hA ha hL hd hd₁ hdense hj
    (x i) (hlen i) (ht i))

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Port Full Issued
section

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

theorem dimension_fast : Fast dimension := by
  have h := WalkPrinter.power_fast (fast_const 2) exponent_small
  rw [show dimension = (fun z => 2 ^ Fan.Request.exponent z) from funext dimension_eq]
  exact h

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
        (Summable R ∧ Real.sqrt (∑' i, R i) ≤ Real.exp (-A*L)) := by
  intro W
  obtain ⟨Q,hq,hr⟩ := machine_supplier A (precisionFactor a) a dual
  refine ⟨Q,hq,?_,?_⟩
  · exact (machine_uniform ha₀ hT hZ hq (J:=id) fast_id).1
  intro J U
  have h := (machine_uniform ha₀ hT hZ hq dimension_fast).2
  refine ⟨h.1,h.2,?_⟩
  intro z hL hd hD hK hk hl hdense L
  have hQ := hr z hL hd
  obtain ⟨hl₀,hl₁,hR,ht⟩ := machine_ready hL
  with_reducible refine ⟨machine_accounting A (precisionFactor a) a dual ha₀ Q J z hA ha hl₁ hd
    hD hK hk hl hR ht hQ hb,?_⟩
  intro I x hlen hn ht₁
  with_reducible exact (padded_machine_reference A a dual ha₀ Q J z hQ hz hA ha hl₀ hD hd
    hdense le_rfl x hn hlen ht₁)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Small Uniform Chronology Positive Exact Clock Size
section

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
    Small (fun i => psExactClock (n' i) (q' i)) := by
  have he (k : ℕ) : Nat.clog 2 k = bits (k-1) := by
    change Nat.clog 2 k = Nat.clog 2 (k-1+1)
    cases k <;> simp
  simp only [psExactClock,he]
  exact bits_small.comp
    (nat_sub.comp ((nprod (nprod (fast_const 32) hn) hq).pair (fast_const 1)))

theorem psExactClock_le_iff (n q k : ℕ) : psExactClock n q ≤ k ↔ 32*n*q ≤ 2^k :=
  Nat.clog_le_iff_le_pow (by decide)

theorem psExactClock_size (n q : ℕ) : 32*n*q ≤ 2^psExactClock n q :=
  Nat.le_pow_clog (by decide : 1<2) _

theorem psExactClock_minimal (h : 32*n*q ≤ 2^k) : 2^psExactClock n q ≤ 2^k :=
  Nat.pow_le_pow_right (by decide) ((psExactClock_le_iff n q k).mpr h)

theorem psExactClock_least (n q : ℕ) :
    IsLeast {N : ℕ | 32*n*q ≤ N ∧ ∃ k : ℕ, N = 2^k} (2^psExactClock n q) := by
  refine ⟨⟨psExactClock_size n q,_,rfl⟩,?_⟩
  rintro N ⟨h,k,rfl⟩
  exact psExactClock_minimal h

theorem psExactClock_capacity (n : ℕ) (hq : 0<q) : 32*n ≤ 2^psExactClock n q :=
  (Nat.le_mul_of_pos_right _ hq).trans (psExactClock_size n q)

theorem psExactClock_pos (hn : 2≤n) (hq : 0<q) : 0<psExactClock n q :=
  Nat.clog_pos (by decide) ((show 1 < 32*n by omega).trans_le (Nat.le_mul_of_pos_right _ hq))

theorem psExactClock_dominated (n q : ℕ) : psExactClock n q ≤ psClock n (6*q) := by
  apply (psExactClock_le_iff ..).mpr
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul (by decide : 32≤64)
    (Nat.mul_le_mul (Nat.le_succ n) (show q ≤ 6*q+1 by omega))).trans (psClock_size n (6*q))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Exact Clock
section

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
    2*((↑(4*L:ℕ):ℝ)*(5*(n:ℝ)*COneError.scale L))+(n:ℝ)/((2:ℝ)^L)^2 ≤ 1/(q:ℝ) := by
  let L := psExactClock n q
  let X := (2:ℝ)^L
  have hsize : 32*((n:ℝ)*q) ≤ X := by
    unfold X L
    rw [← mul_assoc]
    exact_mod_cast psExactClock_size n q
  have hx : 2 ≤ X := by
    unfold X L
    exact_mod_cast (show 2 ≤ 32*n by omega).trans (psExactClock_capacity n hq)
  have hx' : 1 ≤ X := by linarith
  have hp : 0 < X := by linarith
  have hl : (L:ℝ) ≤ X := by
    unfold X
    exact_mod_cast (Nat.lt_two_pow_self (n:=L)).le
  have hu : (L:ℝ) ≤ X^4 := hl.trans (le_self_pow₀ hx' (by decide))
  have hb : 41*((n:ℝ)*q) ≤ X^2 := by
    calc
      _ ≤ 64*((n:ℝ)*q) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 2*(32*((n:ℝ)*q)) := by ring
      _ ≤ X*X := mul_le_mul hx hsize (by positivity) hp.le
      _ = X^2 := (sq X).symm

  have he : (40*(L:ℝ)+X^4)*((n:ℝ)*q) ≤ X^6 := by
    calc
      _ ≤ (41*X^4)*((n:ℝ)*q) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = X^4*(41*((n:ℝ)*q)) := by ring
      _ ≤ X^4*X^2 := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = X^6 := by ring
  change 2*((↑(4*L:ℕ):ℝ)*(5*(n:ℝ)*(X⁻¹^6)))+(n:ℝ)/X^2 ≤ 1/(q:ℝ)
  push_cast
  rw [inv_pow]
  field_simp
  nlinarith only [he]

theorem psExactClock_certificate (hn : 2≤n) (hq : 0<q) :
    let L := psExactClock n q
    0<L ∧ 32*n≤2^L ∧
      2*((↑(4*L:ℕ):ℝ)*(5*(n:ℝ)*COneError.scale L))+(n:ℝ)/((2:ℝ)^L)^2 ≤ 1/(q:ℝ) :=
  ⟨psExactClock_pos hn hq,psExactClock_capacity n hq,psExactClock_error hn hq⟩

theorem psExactClock_binary_log (hn : 2≤n) (hq : 10≤q) :
    (psExactClock n q:ℝ) ≤ psClockBinaryFactor*Real.log (2*(n:ℝ)*q) :=
  (Nat.cast_le.mpr (psExactClock_dominated n q)).trans (psClock_binary_log hn hq)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Flat
section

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
        ((3*r - 4*r^3:ℝ):ℂ) • y := by
  simp only [SmallAmplify.step,LinearIsometryEquiv.trans_apply,tagProject_mark,tagProject_reflect,
    he,hf,hz,hy,map_sub,map_smul,LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.apply_symm_apply]
  push_cast
  module

theorem fisherGain_project (hw : 0<w) (p : ℕ) (x : Word w) :
    let N := fisherRoom w p
    let U := run (fisherWave hw p)
    tagProject (w+w+w) N (SmallAmplify.step U (SmallReflection.phase (vacancy (w+w+w) N) true)
      (SmallReflection.phase (vacancy (w+w) N) false)
       (U (basisPad N (fisherKey x)))) = (fisherGain x p:ℂ) • fisherGoal N x := by
  exact fisherStep_projection (tagProject_fixed (code (BitVec.ofFin x)) (fisherMask x))
    (by simp only [fisherGoal,map_smul,map_sum,tagProject_fixed])
    (fisherForward hw p x) (fisherReverse hw p x)

theorem fisherKey_inj : Function.Injective (@fisherKey w) := by
  intro x y h
  exact codeFin_inj _ ((join_eq _ _ _ _).mp h).1

theorem fisherGoal_point (h : w+w+w≤N) (x u i : Word w) :
    ⟪sampleTag N (fisherKey u) i, fisherGoal N x⟫_ℂ =
    if u=x ∧ i≤x then Coset.amp (FisherBelow x) else 0 := by
  simp only [fisherGoal,inner_smul_right,inner_sum,sampleTag_delta h,fisherKey_inj.eq_iff]
  rw [← Finset.sum_subtype (Finset.Iic x) (p:=fun y => y ≤ x) (fun _ => Finset.mem_Iic)
    (fun y => if u=x ∧ i=y then (1:ℂ) else 0)]
  by_cases h : u=x <;> simp [h]

theorem fisherScale_point (hw : 0<w) (p : ℕ) (x u i : Word w) :
    ⟪sampleTag (fisherScaleWidth w p) (fisherKey u) i,
      run (fisherScale hw p) (basisPad (fisherScaleWidth w p) (fisherKey x))⟫_ℂ =
    if u=x ∧ i≤x then (fisherGain x p:ℂ)*Coset.amp (FisherBelow x) else 0 := by
  have h : w+w+w ≤ fisherRoom w p := (fisherDataFit w p).le
  have h₁ : w+w ≤ fisherRoom w p := (Nat.le_add_right _ _).trans h
  have hh (z : Space (fisherRoom w p)) :
      ⟪sampleTag (fisherRoom w p) (fisherKey u) i,z⟫_ℂ =
        ⟪sampleTag (fisherRoom w p) (fisherKey u) i,tagProject (w+w+w) (fisherRoom w p) z⟫_ℂ := by
    rw [sampleTag_inner,sampleTag_inner,tagProject_apply,if_pos (vacancy_sample _ _)]
  unfold fisherScale fisherScaleWidth
  rw [sampleTag,basisPad_grow h,basisPad_grow h₁,boost_run (fisherMirror_sets _)
    (fisherMirror_sets _),LinearIsometry.inner_map_map]
  change ⟪sampleTag (fisherRoom w p) (fisherKey u) i,_⟫_ℂ = _
  rw [hh,Function.iterate_one,fisherGain_project hw p x,inner_smul_right,fisherGoal_point h,
    mul_ite,mul_zero]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Digit Clean
section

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
      fisherResult q x⟫_ℂ = if u=x ∧ i≤x then fisherCoeff x q else 0 := by
  let p := fisherPlaces q
  have h : w+w+w ≤ fisherScaleWidth w p :=
    (fisherDataFit w p).le.trans (Nat.le_add_right _ _)
  have ht : w+w ≤ fisherScaleWidth w p := (Nat.le_add_right _ _).trans h
  have hb : w+w+w ≤ fisherRouteWidth w w := by unfold fisherRouteWidth;omega
  have hh : run (widen (fisherTailFit w q) (fisherRoute hw w))
      (sampleTag (fisherDigitWidth w q) (code (BitVec.ofFin u)) i) =
      sampleTag (fisherDigitWidth w q) (fisherKey u) i :=
    widen_padded _ ((Nat.le_add_right _ _).trans hb) hb
      (fisherRoute_run hw u (code (BitVec.ofFin i)))
  rw [fisherResult,fisherInput,fisherDigit,dif_pos hw,run_append,run_dagger,
    ← LinearIsometryEquiv.inner_map_eq_flip,hh,run_append,fisherHead_run,
    sampleTag,basisPad_eq (h.trans (fisherPeakFit w q)),← ReachPad_comp h (fisherPeakFit w q),
    ← basisPad_eq h,basisPad_eq (ht.trans (fisherPeakFit w q)),← ReachPad_comp ht (fisherPeakFit w q),
    ← basisPad_eq ht,widen_run,LinearIsometry.inner_map_map]
  exact fisherScale_point hw p x u i

theorem fisherResult_inner (q : ℕ) (x y : Word w) :
    ⟪fisherResult q x,fisherResult q y⟫_ℂ = if x=y then 1 else 0 := by
  have h : w ≤ fisherDigitWidth w q := (Nat.le_add_right _ _).trans (fisherDigitFit w q)
  rw [fisherResult,fisherResult,LinearIsometryEquiv.inner_map_map,fisherInput,fisherInput,
    basisPad_delta h]
  simp only [(codeFin_inj w).eq_iff]

theorem fisherOutput_inner (h : w+w≤N) (x y : Word w) :
    ⟪fisherOutput N x,fisherOutput N y⟫_ℂ = if x=y then 1 else 0 := by
  have h₁ (x : Word w) : fisherOutput N x =
      Coset.amp (FisherBelow x) •
        ∑ i : FisherBelow x, sampleTag N (code (BitVec.ofFin x)) i.val := rfl
  rw [h₁,h₁,inner_smul_left,inner_smul_right,Coset.amp_real,← mul_assoc]
  simp only [sum_inner,inner_sum,sampleTag_delta h,(codeFin_inj _).eq_iff]
  by_cases e : x=y
  · subst y
    have : Nonempty (FisherBelow x) := ⟨⟨x,le_rfl⟩⟩
    simp only [true_and,Subtype.val_inj]
    simp [Coset.amp_sq]
  · simp [e]

theorem fisherMixed (hw : 0<w) (q : ℕ) (x y : Word w) :
    ⟪fisherOutput (fisherDigitWidth w q) x, fisherResult q y⟫_ℂ =
      if x=y then (fisherGain y (fisherPlaces q):ℂ) else 0 := by
  change ⟪Coset.amp (FisherBelow x) • ∑ i : FisherBelow x,
    sampleTag (fisherDigitWidth w q) (code (BitVec.ofFin x)) i.val, _⟫_ℂ = _
  rw [inner_smul_left,Coset.amp_real,sum_inner]
  simp only [fisherDigit_point hw]
  by_cases e : x=y
  · subst y
    have : Nonempty (FisherBelow x) := ⟨⟨x,le_rfl⟩⟩
    simp only [true_and, (fun i : FisherBelow x => show i.val ≤ x from i.property),if_true,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,fisherCoeff]
    conv_rhs => rw [← mul_one (fisherGain x (fisherPlaces q):ℂ),← Coset.amp_sq (FisherBelow x)]
    ring
  · simp [e]

end FourierSchur.SmallUniform

end
end
