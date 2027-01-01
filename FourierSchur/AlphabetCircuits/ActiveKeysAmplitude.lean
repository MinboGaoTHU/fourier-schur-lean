import FourierSchur.PulseCircuits.WireRows
import FourierSchur.PulseCircuits.VacuaSockets
import FourierSchur.AlphabetCircuits.FanRequest
import FourierSchur.PulseCircuits.VacuumCapacity
import FourierSchur.MainResults.TransformDefinitions

-- Original Alphabet Active Keys Amplitude
section

/-! The gate list and its inverse work on arbitrary amplitudes, including zero amplitudes on invalid clock strings. -/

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

theorem lift_smul {p r K : ℕ} (L : Frame p r K k) (R : Frame p r K l)
    (c : ℂ) (v : States k l (2^p) (2^r)) :
    registerPair L R (c • v) = c • registerPair L R v :=
  map_smul (padData L R) c v

theorem carry {n m : ℕ} (F : Space n →ₗᵢ[ℂ] Space m) (c : ℂ)
    {x y : Space n} (h : x = c • y) : F x = c • F y := by rw [h,map_smul]

theorem encode_smul (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (w : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (L : Sector z k) (R : Sector z l)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (c : ℂ) (v : State k l j (Fan.Request.dim z)) :
    let B := encoded A C a dual M z w t L R hj hw
    B (c • v) = c • B v := by
  intro B
  unfold B encoded fresh bare
  rw [map_smul (pad k l (inside hj) hw)]
  refine carry (ReachPad _) c (carry (ReachPad _) c ?_)
  refine carry (ShuffleLift.slot (flat
    (Masked.total (Fan.Request.limit z) (groupBits z) (localBits z)) (spectator A C a dual M z))
    (join (zeros (M z)) (clockReady A C a dual (Fan.Request.input z) t))) c ?_
  exact carry (Masked.loaded _ _ _) c (lift_smul L R c _)

theorem ampfactor {n d : ℕ} (U : Circuit n) (B : State k l j d → Space n)
    (hB : ∀ c : ℂ, ∀ v, B (c • v) = c • B v) (dual : Bool) (t δ : ℝ)
    (x : State k l j d) (hu : x ≠ 0 → ∀ v, ‖v‖ = 1 →
      ‖run U (B v) - B (evolution k l j d dual t v)‖ ≤ δ) :
    let y := evolution k l j d dual t x
    ‖run U (B x) - B y‖ ≤ ‖x‖ * δ ∧
      ‖run (dagger U) (B y) - B x‖ ≤ ‖x‖ * δ := by
  intro y
  rw [Interlock.opposite]
  apply and_self_iff.mpr
  unfold y
  by_cases hz : x = 0
  · have h₀ : B 0 = 0 := by simpa only [zero_smul] using hB 0 x
    simp [hz,h₀]
  let c := (‖x‖:ℂ)⁻¹
  have hc : ‖c‖ = ‖x‖⁻¹ := by
    rw [show c = (‖x‖:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  have hn : ‖c • x‖ = 1 := by rw [norm_smul,hc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hh := hu hz _ hn
  rw [hB,map_smul,map_smul,hB,← smul_sub,norm_smul,hc] at hh
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hz)).mp hh

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Complete
section

/-! A complete physical command stream and adjoint, with signed duration on the original alphabet and arbitrary spectators. -/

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

theorem digital_bound (hQ : Supplied Q z θ)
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
    (hj : j ≤ Fan.Request.dim z) (hw : Fan.Request.dim z ≤ dimension z) (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z)
    (hp : coefficient A C+1 ≤ Fan.Request.level z)
    (ht : x ≠ 0 → |PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t| ≤ 1) :
    let B := encoded A C a dual M z w t L R (hj.trans hw) hw
    let y := PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t
    let Y := evolution k l j (Fan.Request.dim z) dual y x
    let U := digital A C a dual M Q z w j V
    ‖run U (B x) - B Y‖ ≤ ‖x‖ * Real.exp (-A*Fan.Request.level z) ∧
      ‖run (dagger U) (B Y) - B x‖ ≤ ‖x‖ * Real.exp (-A*Fan.Request.level z) := by
  intro B y Y U
  unfold Y
  with_reducible refine (ampfactor U B ?_ dual y _ x ?_)
  · unfold B
    with_reducible exact encode_smul (z:=z) A C a dual M w t L R (hj.trans hw) hw
  intro h₀ v hn
  unfold B y U
  with_reducible exact (digital_unit (M:=M) (z:=z) (θ:=θ) hQ hr hs t he L R ha hA H hD hD₁ hC
    dist v hd hn u hu V hv hj hw hb hp (ht h₀))

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Vacua Program
section

/-! Compose the binary command tape, actual design walk and parallel Gaussian initializer with every signed time digit. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua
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
open ActiveKeys (widthPlus Sector)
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

open Retained (State evolution coefficient)
open ActiveKeys (encoded digital)
variable {Q : Tape.Loader A C u dual} {J : ℕ → ℕ} {j : ℕ}
attribute [local irreducible] Nat.unpair

def program (A C u : ℝ) (dual : Bool) (hu : 0 ≤ u) (T : ℕ → ℕ)
    (Z : ∀ c, Circuit (2*c + T c)) (Q : Tape.Loader A C u dual) (J : ℕ → ℕ)
    (z : ℕ) : Circuit (allowance A C u dual T z) :=
  digital A C u dual (memory u) Q z (Print.extra A u T z) (J z)
    (entrance A C u dual hu T Z z)

theorem generated (hu : 0 ≤ u) (ht : Fast T) (hz : Uniform parameters _ Z)
    (hq : Uniform GridPrinter.Request.parameters _ Q) (hj : Fast J) :
    let U := program A C u dual hu T Z Q J
    Fast (allowance A C u dual T) ∧
    Uniform parameters (allowance A C u dual T) U ∧
    Uniform parameters (allowance A C u dual T) (fun z => dagger (U z)) :=
  ActiveKeys.digital_uniform (M:=memory u) (W:=Print.extra A u T)
    (V:=entrance A C u dual hu T Z) (Print.memory_fast u) (Print.extra_fast A u ht) hj hq
    (entrance_uniform A C u dual hu ht hz).1

theorem has_room (z : ℕ) : Fan.Request.dim z ≤ dimension z :=
  RawShuffle.space_ready (request_dim z)

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Original Alphabet Active Keys Shadow
section

/-! A reversible mark of a basis sector records each clock bit and each inactive letter. It reads the source without modifying any of its wires. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range controlNot triple controlledNot_run triple_action)
open scoped Classical
open NandCompiler (join zeros ket left right join_left join_right bits_ext separate)
open GridPrinter (fadd fmul)
open Control (place flat place_length)
open EffectiveLibraryBinary (nat_lt nat_sub)
open DigitalPulse.Edge.Binary (cnot_uniform)
variable {n m k p r : ℕ}

structure Stamp (n m : ℕ) where
  positive : 0 < m
  source : Fin m → Fin n
  guard : Fin m → Fin n
  mask : Fin m → Bool
  diff : ∀ i, source i ≠ guard i

namespace Stamp
variable (D : Stamp n m)

def value (x : Bits n) : Bits m := fun i =>
  if D.mask i && x (D.guard i) then false else x (D.source i)

def idx (t : ℕ) : Fin m := ⟨t%m,Nat.mod_lt _ D.positive⟩
def fromWire (i : Fin m) := left n m (D.source i)
def onWire (i : Fin m) := left n m (D.guard i)

theorem diff₁ (i : Fin m) : D.fromWire i ≠ D.onWire i := by
  intro h
  exact D.diff i (NandCompiler.left_inj n m h)

def direct (i : Fin m) : Circuit (n+m) :=
  [controlNot (D.fromWire i) (right n m i) (separate n m _ _)]

def cancel (i : Fin m) : Circuit (n+m) :=
  triple (D.fromWire i) (D.onWire i) (right n m i)
    (D.diff₁ i) (separate n m _ _) (separate n m _ _)

def letter (i : Fin m) := D.direct i ++ if D.mask i then D.cancel i else []
def gates := (List.range m).flatMap (fun t => D.letter (D.idx t))

theorem positive_length (i : Fin m) : 1 ≤ (D.letter i).length := by
  rw [letter,List.length_append]
  exact Nat.le_add_right _ _

theorem short (i : Fin m) : (D.letter i).length ≤ 6 := by
  rw [letter]
  split <;> simp [direct,cancel,triple]

theorem length : D.gates.length ≤ m*6 := by
  rw [gates,printed_size]
  exact (Finset.sum_le_sum (fun i _ => D.short (D.idx i))).trans_eq (by simp)

theorem join_update (x : Bits n) (s : Bits m) (i : Fin m) (a : Bool) :
    Function.update (join x s) (right n m i) a = join x (Function.update s i a) := by
  apply bits_ext
  · intro j
    rw [Function.update_of_ne (separate n m j i),join_left,join_left]
  intro j
  by_cases e : j = i
  · subst j; rw [Function.update_self,join_right,Function.update_self]
  rw [Function.update_of_ne (show right n m j ≠ right n m i from fun h' => e (NandCompiler.right_inj n m h')),join_right,join_right,Function.update_of_ne e]

theorem letter_run (x : Bits n) (s : Bits m) (i : Fin m) (h : s i = false) :
    run (D.letter i) (ket (join x s)) =
      ket (join x (Function.update s i (D.value x i))) := by
  erw [letter,run_append,direct,controlledNot_run,join_right,h,Bool.false_xor,fromWire,
    join_left,join_update]
  cases hm : D.mask i
  · rw [if_neg (by decide : false ≠ true),idle_state,value,hm]
    rfl
  erw [if_pos rfl,cancel,triple_action,join_right,Function.update_self,fromWire,onWire,
    join_left,join_left,join_update,Function.update_idem,value,hm]
  cases x (D.source i) <;> cases x (D.guard i) <;> rfl
def portion (x : Bits n) (t : ℕ) : Bits m := fun i => if i.val < t then D.value x i else false

theorem partial_run (x : Bits n) (t : ℕ) (ht : t ≤ m) :
    run ((List.range t).flatMap (fun i => D.letter (D.idx i))) (ket (join x (zeros m))) =
      ket (join x (D.portion x t)) := by
  induction t with
  | zero =>
    have hh : D.portion x 0 = zeros m := funext fun i => if_neg (Nat.not_lt_zero _)
    rw [List.range_zero,List.flatMap_nil,idle_state,hh]
  | succ t ih =>
    have he : (D.idx t).val = t := Nat.mod_eq_of_lt ht
    have hb : D.portion x t (D.idx t) = false := if_neg (by omega)
    have h' : Function.update (D.portion x t) (D.idx t) (D.value x (D.idx t)) =
        D.portion x (t+1) := by
      funext i
      by_cases h : i = D.idx t
      · subst i; rw [Function.update_self,portion,if_pos (by omega)]
      rw [Function.update_of_ne h]
      have hh : i.val ≠ t := fun e => h (Fin.ext (e.trans he.symm))
      unfold portion
      split_ifs <;> first | rfl | omega
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,run_append,
      ih (Nat.le_of_succ_le ht),D.letter_run x _ _ hb,h']

theorem action (x : Bits n) :
    run D.gates (ket (join x (zeros m))) = ket (join x (D.value x)) := by
  have hh : D.portion x m = D.value x := funext fun i => if_pos i.isLt
  rw [gates,D.partial_run x m le_rfl,hh]
end Stamp

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Vacua Dense
section

/-! The dense regime has exactly one physical slot per group, and a fixed threshold suffices simultaneously for all words and clock inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua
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
open ActiveKeys (widthPlus Sector)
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

open Retained (State evolution coefficient)
open ActiveKeys (encoded digital)
variable {Q : Tape.Loader A C u dual} {J : ℕ → ℕ} {j : ℕ}
attribute [local irreducible] Nat.unpair

open HaarFinalParam (power)
open Retained (Timed.precision)
open Fan.Request (exponent)

theorem full_slots (z : ℕ) (h : 2^Fan.Request.exponent z ≤ Fan.Request.limit z) :
    Fan.Request.slots z = 2^groupBits z := by
  rw [Fan.Request.slots,if_neg (Nat.not_lt.mpr h)]
  rfl

def threshold (A u : ℝ) :=
  max (PulseGrid.evolutionThreshold u (Request.target A u))
    (max ((2*OriginalAlphabet.bill (Tape.outer A u) u)^2)
      (coefficient A (designCoefficient u) + 1))

theorem ready (A u : ℝ) (L : ℕ) (hl : threshold A u ≤ L) :
    PulseGrid.evolutionReady u (Request.target A u) L ∧
    (2*OriginalAlphabet.bill (Tape.outer A u) u)^2 ≤ L ∧
    coefficient A (designCoefficient u) + 1 ≤ L := by
  rw [threshold,max_le_iff,max_le_iff] at hl
  exact ⟨(PulseGrid.evolution_bounds u (Request.target A u) L).mp hl.1,hl.2⟩

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Original Alphabet Active Keys Shadow Uniform
section

/-! Binary generation of the copy and conditional cancellation gates, using the address of each output bit. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range controlNot triple controlledNot_run triple_action)
open scoped Classical
open NandCompiler (join zeros ket left right join_left join_right bits_ext separate)
open GridPrinter (fadd fmul)
open Control (place flat place_length)
open EffectiveLibraryBinary (nat_lt nat_sub)
open DigitalPulse.Edge.Binary (cnot_uniform)
variable {n m k p r : ℕ}

namespace Stamp
variable {M N : ℕ → ℕ} {D : ∀ z, Stamp (N z) (M z)}

theorem uniform (hn : Fast N) (hm : Fast M)
    (hsrc : ∀ {Z : ℕ → ℕ} (_ : Fast Z) {i : ∀ t, Fin (M (Z t))} (_ : Fast (fun t => (i t).val)),
      Fast (fun t => ((D (Z t)).source (i t)).val))
    (hguard : ∀ {Z : ℕ → ℕ} (_ : Fast Z) {i : ∀ t, Fin (M (Z t))} (_ : Fast (fun t => (i t).val)),
      Fast (fun t => ((D (Z t)).guard (i t)).val))
    (hmask : ∀ {Z : ℕ → ℕ} (_ : Fast Z) {i : ∀ t, Fin (M (Z t))} (_ : Fast (fun t => (i t).val)),
      Fast (fun t => (D (Z t)).mask (i t))) :
    Uniform parameters (fun z => N z+M z) (fun z => (D z).gates) := by
  refine uniform_range (fun z i => (D z).letter ((D z).idx i)) (fadd hn hm) hm
    (fun z => ClockLift.Series.expand_length _ _ (fun i => (D z).positive_length ((D z).idx i))) ?_
  let d := fun x : ℕ => D x.unpair.1
  let i := fun x : ℕ => (d x).idx x.unpair.2
  have h := TMPair.unpair.fst
  have hi : Fast (fun x => (i x).val) := PulseAddress.fmod TMPair.unpair.snd (hm.comp h)
  have hw := (fadd hn hm).comp h
  have hf := hsrc h (i:=i) hi
  have ht := hguard h (i:=i) hi
  have hb := hmask h (i:=i) hi
  have hr : Fast (fun x => (right (N x.unpair.1) _ (i x)).val) := fadd (hn.comp h) hi
  have h₁ := cnot_uniform (i:=fun x => (d x).fromWire (i x))
    (j:=fun x => right (N x.unpair.1) _ (i x)) hw hf hr (fun _ => separate _ _ _ _)
  have h₂ := SmallUniform.uniform_triple (i:=fun x => (d x).fromWire (i x))
    (j:=fun x => (d x).onWire (i x)) (k:=fun x => right (N x.unpair.1) _ (i x))
    hw hf ht hr (fun x => (d x).diff₁ (i x)) (fun _ => separate _ _ _ _) (fun _ => separate _ _ _ _)
  exact TMAdjoint.uniform_append h₁ (PulseAddress.guard_uniform hb hw h₂)
end Stamp

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Vacua Action
section

/-! The printed list on the original alphabet, through the signed digit loop, with the actual sampler and every physical Gaussian slot. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua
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
open ActiveKeys (widthPlus Sector)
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

open Retained (State evolution coefficient)
open ActiveKeys (encoded digital)
variable {Q : Tape.Loader A C u dual} {J : ℕ → ℕ} {j : ℕ}
attribute [local irreducible] Nat.unpair

open HaarFinalParam (power)
open Retained (Timed.precision)
open Fan.Request (exponent)

abbrev precisionFactor (u : ℝ) : ℝ := designCoefficient u
def block (A u : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (t : ClockInput A (precisionFactor u) (Fan.Request.input z))
    (L : ActiveKeys.Sector z k) (R : ActiveKeys.Sector z l) (hj : j ≤ Fan.Request.dim z) :=
  encoded A (precisionFactor u) u dual (memory u) z (Print.extra A u T z) t L R
    (hj.trans (has_room z)) (has_room z)

attribute [local irreducible] Fan.Request.input Fan.Request.limit Fan.Request.level Rack.localBits Rack.groupBits Fan.Request.dim
theorem action (A u : ℝ) (dual : Bool) (hu : 0 ≤ u)
    (Q : Tape.Loader A (precisionFactor u) u dual) (J : ℕ → ℕ) (z : ℕ)
    (hQ : Provides Q z)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c)))
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ u)
    (hL : threshold A u ≤ Fan.Request.level z)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (u*Fan.Request.level z))
    (hd₁ : 1 ≤ Fan.Request.dim z) (he : Fan.Request.slots z = 2^groupBits z)
    (t : ClockInput A (precisionFactor u) (Fan.Request.input z))
    (L : ActiveKeys.Sector z k) (R : ActiveKeys.Sector z l)
    (hj : J z ≤ Fan.Request.dim z) (x : State k l (J z) (Fan.Request.dim z))
    (ht : x ≠ 0 → |PulseSlot.Signed.duration
      (Retained.Timed.precision A (precisionFactor u) (Fan.Request.input z)) t| ≤ 1) :
    let B := block A u dual T z t L R hj
    let y := PulseSlot.Signed.duration (Retained.Timed.precision A (precisionFactor u) (Fan.Request.input z)) t
    let Y := evolution k l (J z) (Fan.Request.dim z) dual y x
    let U := program A (precisionFactor u) u dual hu T Z Q J z
    ‖run U (B x) - B Y‖ ≤ ‖x‖ * Real.exp (-A*Fan.Request.level z) ∧
    ‖run (dagger U) (B Y) - B x‖ ≤ ‖x‖ * Real.exp (-A*Fan.Request.level z) := by
  obtain ⟨θ,hq,hr,hs⟩ := hQ
  obtain ⟨H,hb,hp⟩ := ready A u _ hL
  have hstart : 240 ≤ Fan.Request.level z := H.1
  have hv := cap A (precisionFactor u) u dual hu z hstart t he L R hz
  unfold block program
  with_reducible exact (ActiveKeys.digital_bound (Q:=Q) (M:=memory u) (z:=z) (θ:=θ) (w:=Print.extra A u T z)
    hq hr hs t he L R ha hA H hd hd₁ (coefficient_lower u)
    (design u z hstart) x (design_good u z hstart) (key u z hstart) (key_inj u z hstart)
    (entrance A (precisionFactor u) u dual hu T Z z) hv hj (has_room z) hb hp ht)

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Original Alphabet Active Keys Shadow Address
section

/-! In a bank of contiguous little-endian letters the last bit is occupancy. The clock starts at a separate known offset. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range controlNot triple controlledNot_run triple_action)
open scoped Classical
open NandCompiler (join zeros ket left right join_left join_right bits_ext separate)
open GridPrinter (fadd fmul)
open Control (place flat place_length)
open EffectiveLibraryBinary (nat_lt nat_sub)
open DigitalPulse.Edge.Binary (cnot_uniform)
variable {n m k p r : ℕ}

open PulseAddress (fdiv fmod)
variable {b c s : ℕ}

namespace Stamp

def top (b i : ℕ) := i/(b+1)*(b+1) + b

theorem top_lt {i : ℕ} (hi : i < k*(b+1)) : top b i < k*(b+1) := by
  have ht : i/(b+1) < k := (Nat.div_lt_iff_lt_mul (Nat.succ_pos b)).mpr hi
  have hh := Nat.mul_le_mul_right (b+1) ht
  change (i/(b+1)+1)*(b+1) ≤ _ at hh
  rw [Nat.add_mul,one_mul] at hh
  unfold top
  omega

def whereFrom (r s i : ℕ) := if i < r then i else s+(i-r)
def latch (r b s i : ℕ) :=
  if i < r then (if i < top b i then top b i else s) else 0
def turn (r b i : ℕ) := if i < r then decide (i < top b i) else false

def plan (hk : 0 < k) (hc : 0 < c) (hs : k*(b+1) ≤ s) (hn : s+c ≤ n) :
    Stamp n (k*(b+1)+c) where
  positive := Nat.add_pos_right _ hc
  source i := ⟨whereFrom (k*(b+1)) s i.val, by unfold whereFrom; split <;> omega⟩
  guard i := ⟨latch (k*(b+1)) b s i.val, by
    unfold latch
    split
    · rename_i h
      have := top_lt h
      split <;> omega
    omega⟩
  mask i := turn (k*(b+1)) b i.val
  diff i := by
    intro e
    have ee := congrArg Fin.val e
    simp only [whereFrom,latch] at ee
    have hr : 0 < k*(b+1) := Nat.mul_pos hk (Nat.succ_pos b)
    split_ifs at ee <;> omega

theorem clock (hk : 0 < k) (hc : 0 < c) (hs : k*(b+1) ≤ s) (hn : s+c ≤ n)
    (x : Bits n) (i : Fin c) :
    (plan hk hc hs hn).value x (right (k*(b+1)) c i) = x ⟨s+i.val,by omega⟩ := by
  have he : ¬ (right (k*(b+1)) c i).val < k*(b+1) := Nat.not_lt.mpr (Nat.le_add_right _ _)
  have hm : (plan hk hc hs hn).mask (right _ _ i) = false := if_neg he
  rw [value,hm,Bool.false_and,if_neg (by decide : false ≠ true)]
  apply congrArg x
  apply Fin.ext
  change whereFrom _ _ (k*(b+1)+i.val) = _
  rw [whereFrom,if_neg (by omega : ¬ k*(b+1)+i.val < k*(b+1)),Nat.add_sub_cancel_left]
end Stamp

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Vacua Together
section

/-! One gate machine for all binary requests, all signed times and both orientations in the dense regime. The only circuit input is the common single-coordinate preparation. -/
set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua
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
open ActiveKeys (widthPlus Sector)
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

open Retained (State evolution coefficient)
open ActiveKeys (encoded digital)
variable {Q : Tape.Loader A C u dual} {J : ℕ → ℕ} {j : ℕ}
attribute [local irreducible] Nat.unpair

open HaarFinalParam (power)
open Retained (Timed.precision)
open Fan.Request (exponent)
attribute [local irreducible] Fan.Request.input Fan.Request.limit Fan.Request.level Rack.localBits Rack.groupBits Fan.Request.dim

theorem dense_generated (A u : ℝ) (dual : Bool) (hA : 0 < A) (ha : (power countPower:ℝ) ≤ u)
    (ht : Fast T) (hz : Uniform parameters _ Z)
    (he : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c)))
    (hj : Fast J) :
    let C := precisionFactor u
    let W := allowance A C u dual T
    ∃ U : ∀ z, Circuit (W z), Fast W ∧ Uniform parameters W U ∧
      Uniform parameters W (fun z => dagger (U z)) ∧
      ∀ z, 240 ≤ (Fan.Request.input z).2.2.1 → threshold A u ≤ Fan.Request.level z →
        (Fan.Request.dim z:ℝ) ≤ Real.exp (u*Fan.Request.level z) → 1 ≤ Fan.Request.dim z →
        2^Fan.Request.exponent z ≤ Fan.Request.limit z →
        ∀ {k l : ℕ} (t : ClockInput A C (Fan.Request.input z))
          (L : ActiveKeys.Sector z k) (R : ActiveKeys.Sector z l)
          (h : J z ≤ Fan.Request.dim z) (x : State k l (J z) (Fan.Request.dim z)),
          (x ≠ 0 → |PulseSlot.Signed.duration (Retained.Timed.precision A C (Fan.Request.input z)) t| ≤ 1) →
          let B := block A u dual T z t L R h
          let y := PulseSlot.Signed.duration (Retained.Timed.precision A C (Fan.Request.input z)) t
          let Y := evolution k l (J z) (Fan.Request.dim z) dual y x
          ‖run (U z) (B x) - B Y‖ ≤ ‖x‖ * Real.exp (-A*Fan.Request.level z) ∧
          ‖run (dagger (U z)) (B Y) - B x‖ ≤ ‖x‖ * Real.exp (-A*Fan.Request.level z) := by
  intro C W
  have hu : 0 ≤ u := le_trans (Nat.cast_nonneg _) ha
  obtain ⟨Q,hq,hw⟩ := supplier A C u dual
  obtain ⟨hf,h₁,h₂⟩ := generated hu ht hz hq hj
  with_reducible refine ⟨program A C u dual hu T Z Q J,hf,h₁,h₂,?_⟩
  intro z hl hL hd hd₁ hk k l t L R h x hy
  with_reducible exact action A u dual hu Q J z (hw z hl hd₁).1 he hA ha hL hd hd₁ (full_slots z hk) t L R h x hy

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Original Alphabet Active Keys Shadow Print
section

/-! The source and control wires of every copy gate are obtained by unsigned arithmetic. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range controlNot triple controlledNot_run triple_action)
open scoped Classical
open NandCompiler (join zeros ket left right join_left join_right bits_ext separate)
open GridPrinter (fadd fmul)
open Control (place flat place_length)
open EffectiveLibraryBinary (nat_lt nat_sub)
open DigitalPulse.Edge.Binary (cnot_uniform)
variable {n m k p r : ℕ}

open PulseAddress (fdiv fmod)
variable {b c s : ℕ}

namespace Stamp
variable {K B S C N I : ℕ → ℕ}

theorem top_fast (hb : Fast B) (hi : Fast I) :
    Fast (fun z => top (B z) (I z)) := by
  have h := fadd hb (fast_const 1)
  exact fadd (fmul (fdiv hi h) h) hb

theorem plan_uniform (hk : ∀ z, 0 < K z) (hc : ∀ z, 0 < C z)
    (hs : ∀ z, K z*(B z+1) ≤ S z) (hn : ∀ z, S z+C z ≤ N z)
    (hK : Fast K) (hB : Fast B) (hC : Fast C) (hS : Fast S) (hN : Fast N) :
    Uniform parameters (fun z => N z + (K z*(B z+1)+C z))
      (fun z => (plan (hk z) (hc z) (hs z) (hn z)).gates) := by
  have hr := fmul hK (fadd hB (fast_const 1))
  apply uniform hN (fadd hr hC)
  · intro Z hz i hi
    have hu := hr.comp hz
    exact A2TM.choose (nat_lt.comp (hi.pair hu)) hi
      (fadd (hS.comp hz) (nat_sub.comp (hi.pair hu)))
  · intro Z hz i hi
    have ht := top_fast (hB.comp hz) hi
    exact A2TM.choose (nat_lt.comp (hi.pair (hr.comp hz)))
      (A2TM.choose (nat_lt.comp (hi.pair ht)) ht (hS.comp hz)) (fast_const 0)
  · intro Z hz i hi
    exact A2TM.choose (nat_lt.comp (hi.pair (hr.comp hz)))
      (nat_lt.comp (hi.pair (top_fast (hB.comp hz) hi))) (fast_const false)
end Stamp

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Wire Fan
section

/-! One public fan request for all sectors and retained digits of a masked query. The sector lengths and the row number are not inputs to the fan geometry. -/
set_option autoImplicit false
set_option maxHeartbeats 190000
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

def fanInput (z : ℕ) : Input := (0,0,height z,ambient z,cutoff z)
def fan (z : ℕ) := Fan.Request.ask (fanInput z) (sites z-1) 0

theorem fanInput_fast : Fast fanInput :=
  (fast_const 0).pair ((fast_const 0).pair (height_fast.pair (ambient_fast.pair cutoff_fast)))
theorem ask_fast {X : ℕ → Input} (hx : Fast X) (hj : Fast J) (hi : Fast I) :
    Fast (fun z => Fan.Request.ask (X z) (J z) (I z)) := by
  unfold Fan.Request.ask
  exact pair_nat (pair_nat (PulseAddress.Binary.key_fast.comp hx) hj) hi

theorem fan_fast : Fast fan :=
  ask_fast fanInput_fast (RawShuffle.difference sites_fast (fast_const 1)) (fast_const 0)

theorem fan_input (z : ℕ) : Fan.Request.input (fan z) = fanInput z :=
  (Fan.Request.asked _ _ _).1
theorem fan_limit (z : ℕ) : Fan.Request.limit (fan z) = sites z :=
  (Fan.Request.asked _ _ _).2.1.trans (Nat.sub_add_cancel (sites_pos z))
theorem fan_index (z : ℕ) : (fan z).unpair.2 = 0 :=
  (Fan.Request.asked _ _ _).2.2
theorem fan_dim (z : ℕ) : Fan.Request.dim (fan z) = ambient z := by
  rw [Fan.Request.dim,fan_input]
  rfl
theorem fan_level (z : ℕ) : Fan.Request.level (fan z) = height z := by
  rw [Fan.Request.level,fan_input]
  exact Tape.level (show 1 ≤ height z from Nat.succ_pos _)
theorem fan_cutoff (z : ℕ) : (Fan.Request.input (fan z)).2.2.2.2 = cutoff z := by
  rw [fan_input]
  rfl

theorem fan_exponent (z : ℕ) : Fan.Request.exponent (fan z) = field z.unpair.1 := by
  rw [Fan.Request.exponent,fan_level,fan_dim]
  rfl
theorem fan_local (z : ℕ) : Rack.localBits (fan z) = low z := by
  rw [Rack.localBits,fan_limit,fan_exponent]
  rfl
theorem fan_group (z : ℕ) : Rack.groupBits (fan z) = high z := by
  rw [Rack.groupBits,fan_exponent,fan_local]
  rfl
theorem fan_key (hL : 1 ≤ L) (hk : 0 < K) (hj : j ≤ D) :
    fan (Nat.pair (key (0,0,K,D,L-1)) j) = Fan.Request.ask (0,0,L,D,j) (K-1) 0 := by
  obtain ⟨eL,eD,eK,ej⟩ := unpack_key hL hk hj
  unfold fan fanInput
  rw [eL,eD,eK,ej]

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Active Keys Shadow Read
section

/-! Bitwise correctness of the occupation latch on the specified ordered lane representation. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range controlNot triple controlledNot_run triple_action)
open scoped Classical
open NandCompiler (join zeros ket left right join_left join_right bits_ext separate)
open GridPrinter (fadd fmul)
open Control (place flat place_length)
open EffectiveLibraryBinary (nat_lt nat_sub)
open DigitalPulse.Edge.Binary (cnot_uniform)
variable {n m k p r : ℕ}

open PulseAddress (fdiv fmod)
variable {b c s : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseSlot.Variable.Physical (digits lane low words)
open PulseSlot.Variable (Frame registerPair Initial mark label marked)
open PulseSlot.Variable.Physical.Masked (source_left source_right)
open BitCircuit (code)
variable {K w : ℕ}

namespace Stamp

def take {a : ℕ} (h : a ≤ n) (x : Bits n) : Bits a := fun i => x (Fin.castLE h i)

def cleared (y : Bits (b+1)) : Bits (b+1) := fun d =>
  if decide (d.val < b) && y (Fin.last b) then false else y d

theorem top_at (i : Fin k) (d : Fin (b+1)) :
    top b (rows k (b+1) ⟨i,d⟩).val = (rows k (b+1) ⟨i,Fin.last b⟩).val := by
  change (d.val + (b+1)*i.val)/(b+1)*(b+1) + b = b + (b+1)*i.val
  rw [Nat.add_mul_div_left _ _ (Nat.succ_pos _),Nat.div_eq_of_lt d.isLt,zero_add,mul_comm,add_comm]

theorem read_lane (hk : 0 < k) (hc : 0 < c) (hs : k*(b+1) ≤ s) (hn : s+c ≤ n)
    (x : Bits n) (i : Fin k) :
    let D := plan hk hc hs hn
    let a := rows k (b+1)
    let p := hs.trans ((Nat.le_add_right s c).trans hn)
    read a (D.value x ∘ left _ _) i = cleared (read a (take p x) i) := by
  intro D a p
  funext d
  let r := a ⟨i,d⟩
  let t := a ⟨i,Fin.last b⟩
  let y := left (k*(b+1)) c r
  have hy : y.val < k*(b+1) := r.isLt
  have he : top b y.val = t.val := top_at i d
  have ht : y.val < t.val ↔ d.val < b := by
    change d.val + (b+1)*i.val < b + (b+1)*i.val ↔ _
    omega
  have hv : D.source y = Fin.castLE p r := Fin.ext (if_pos hy)
  have hm : D.mask y = decide (d.val < b) := by
    change turn _ _ y.val = _
    simp only [turn,if_pos hy,he,ht]
  change D.value x y = if decide (d.val < b) && x (Fin.castLE p t) then false else x (Fin.castLE p r)
  rw [value,hv,hm]
  by_cases hd : d.val < b
  · have hg : D.guard y = Fin.castLE p t := by
      apply Fin.ext
      change latch _ _ _ y.val = t.val
      rw [latch,if_pos hy,he,if_pos (ht.mpr hd)]
    rw [hg]
  simp [hd]

theorem cleared_field (x : Bits b) (o : Bool) :
    cleared (join x (fun _ : Fin 1 => o)) =
      join (if o then zeros b else x) (fun _ : Fin 1 => o) := by
  have he : Fin.last b = right b 1 0 := Fin.ext (by change b = b+0; rfl)
  apply bits_ext
  · intro i
    have hi : (left b 1 i).val < b := i.isLt
    rw [cleared,he,join_right,join_left,join_left]
    cases o <;> simp [hi,zeros]
  intro i
  have hi : ¬(right b 1 i).val < b := Nat.not_lt.mpr (Nat.le_add_right _ _)
  rw [cleared,join_right,join_right]
  simp [hi]
end Stamp

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Wire Fan Time
section

/-! The auxiliary signed clock has enough fractional places to hold the selected retained digit, including the value −1. -/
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

def fanAccuracy (A : ℝ) (r : ℕ) := budget A r+1+1
def fanBits (A : ℝ) (r : ℕ) (u : ℝ) (z : ℕ) :=
  Retained.Timed.precision (fanAccuracy A r) (Vacua.precisionFactor u) (Fan.Request.input (fan z))

theorem fanBits_fast (A : ℝ) (r : ℕ) (u : ℝ) : Fast (fanBits A r u) :=
  (Retained.Timed.precision_fast _ _).comp (Fan.Request.input_fast.comp fan_fast)

theorem fanBits_eq (A : ℝ) (r : ℕ) (u : ℝ) (z : ℕ) :
    fanBits A r u z = timePrecision (height z) (fanAccuracy A r) (Vacua.precisionFactor u) := by
  rw [fanBits,fan_input]
  rfl

theorem fanBits_room (hu : 0 ≤ u) (A : ℝ) (r z : ℕ) :
    supplyBits A r z ≤ fanBits A r u z := by
  rw [fanBits_eq]
  unfold supplyBits timePrecision QueryPrecision.bits fanAccuracy
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  apply Nat.ceil_mono
  have hp : 128*(u+1) ≤ Vacua.precisionFactor u := coefficient_lower u
  linarith

theorem fanBits_strict (hA : 0 ≤ A) (hu : 0 ≤ u) (r z : ℕ) :
    precision A r z < fanBits A r u z :=
  (precision_lt hA r z).trans_le (fanBits_room hu A r z)

def fanLoad (A : ℝ) (r : ℕ) (u : ℝ) (z i : ℕ) :=
  timeLoad (fanBits A r u z) (supplyBits A r z) i

theorem fanLoad_uniform (A : ℝ) (r : ℕ) (u : ℝ) :
    Generation.Uniform parameters _ (SmallUniform.indexed (fanLoad A r u)) :=
  indexed_load (fanBits_fast A r u) (supplyBits_fast A r)

theorem fanLoad_run (A : ℝ) (r : ℕ) (u : ℝ) (z i : ℕ) :
    run (fanLoad A r u z i) (ket (zeros _)) =
      ket (timeWord (fanBits A r u z) (supplyBits A r z) i) := load_run _ _ _

theorem fanLoad_word (hu : 0 ≤ u) (A : ℝ) (r z : ℕ) (i : Fin (supplyBits A r z+2)) :
    Signed.duration (fanBits A r u z) (timeWord (fanBits A r u z) (supplyBits A r z) i.val) =
      Retained.weight (supplyBits A r z) i :=
  duration_weight (fanBits_room hu A r z) i

theorem fanLoad_cost (A : ℝ) (r : ℕ) (u : ℝ) (z i : ℕ) :
    (fanLoad A r u z i).length ≤ 2*fanBits A r u z+4 := load_length _ _ _

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Active Keys Shadow Labels
section

/-! The physical control and copy operation computes precisely the inactive letters and occupancy bits of each sector. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range controlNot triple controlledNot_run triple_action)
open scoped Classical
open NandCompiler (join zeros ket left right join_left join_right bits_ext separate)
open GridPrinter (fadd fmul)
open Control (place flat place_length)
open EffectiveLibraryBinary (nat_lt nat_sub)
open DigitalPulse.Edge.Binary (cnot_uniform)
variable {n m k p r : ℕ}

open PulseAddress (fdiv fmod)
variable {b c s : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseSlot.Variable.Physical (digits lane low words)
open PulseSlot.Variable (Frame registerPair Initial mark label marked)
open PulseSlot.Variable.Physical.Masked (source_left source_right)
open BitCircuit (code)
variable {K w : ℕ}

namespace Stamp

theorem low_zero (p w : ℕ) :
    code (0 : PulseSlot.Variable.CharAt p w) ∘ low p w = zeros (digits p w) := by
  apply BinaryQFT.number_injective
  rw [FlagFourier.number_zero]
  exact (VacuumGrid.number_rename (PulseSlot.Variable.letter_width p w).symm
    (code (0 : PulseSlot.Variable.CharAt p w))).trans (PulseGrid.number_fin _)

theorem clear_lane (x : Initial p w K) (i : Fin K) : cleared (lane x i) = lane (mark x) i := by
  change cleared (join (code (x.2 i) ∘ low p w) (fun _ : Fin 1 => x.1 i)) =
    join (code (if x.1 i then (0 : PulseSlot.Variable.CharAt p w) else x.2 i) ∘ low p w)
      (fun _ : Fin 1 => x.1 i)
  rw [cleared_field]
  cases x.1 i
  · rfl
  simp only [if_true,low_zero]

theorem label_bits (hk : 0 < K+K) (hc : 0 < c) (hs : (K+K)*(digits p w+1) ≤ s)
    (hn : s+c ≤ n) (x : Bits n) (y : PulseSlot.Variable.Pair p w K)
    (h : take (hs.trans ((Nat.le_add_right s c).trans hn)) x = words y) :
    (plan hk hc hs hn).value x ∘ left _ _ = words (mark y.1,mark y.2) := by
  apply (read (rows (K+K) (digits p w+1))).injective
  funext i
  have hh := read_lane hk hc hs hn x i
  dsimp only at hh
  rw [h] at hh
  refine hh.trans ?_
  obtain ⟨i,rfl⟩ := (flat K K).surjective i
  cases i with
  | inl i =>
    exact (congrArg cleared (source_left y i)).trans
      ((clear_lane y.1 i).trans (source_left (mark y.1,mark y.2) i).symm)
  | inr i =>
    exact (congrArg cleared (source_right y i)).trans
      ((clear_lane y.2 i).trans (source_right (mark y.1,mark y.2) i).symm)

theorem both (hk : 0 < K+K) (hc : 0 < c) (hs : (K+K)*(digits p w+1) ≤ s)
    (hn : s+c ≤ n) (x : Bits n) (y : PulseSlot.Variable.Pair p w K) (t : Bits c)
    (h : take (hs.trans ((Nat.le_add_right s c).trans hn)) x = words y)
    (ht : ∀ i : Fin c, x ⟨s+i.val,by omega⟩ = t i) :
    (plan hk hc hs hn).value x = join (words (mark y.1,mark y.2)) t := by
  apply bits_ext
  · intro i
    erw [join_left]
    exact congrFun (label_bits hk hc hs hn x y h) i
  intro i
  erw [clock,join_right]
  exact ht i
end Stamp

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Wire Fan Space
section

/-! Exact splitting of the generated dense device into the ordered query packet and its extra work wires. -/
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

def fanWidth (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (dual : Bool) (z : ℕ) :=
  Vacua.allowance (fanAccuracy A r) (Vacua.precisionFactor u) u dual T (fan z)
def fanData (z : ℕ) := dataWidth (sites z) (high z) (low z)
def fanWork (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (dual : Bool) (z : ℕ) :=
  fanWidth A r u T dual z - fanData z

theorem fanWidth_fast (A : ℝ) (r : ℕ) (u : ℝ) (ht : Fast T) (dual : Bool) :
    Fast (fanWidth A r u T dual) :=
  (Vacua.allowance_fast (fanAccuracy A r) (Vacua.precisionFactor u) u dual ht).comp fan_fast
theorem fanData_fast : Fast fanData := data_fast sites_fast high_fast low_fast
theorem fanWork_fast (A : ℝ) (r : ℕ) (u : ℝ) (ht : Fast T) (dual : Bool) :
    Fast (fanWork A r u T dual) :=
  RawShuffle.difference (fanWidth_fast A r u ht dual) fanData_fast

theorem raw_fan (z : ℕ) : ActiveKeys.rawWidth (fan z) = fanData z := by
  rw [ActiveKeys.rawWidth,fan_limit,fan_group,fan_local]
  rfl

theorem room_raw (A C u : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) :
    ActiveKeys.rawWidth z ≤ Vacua.allowance A C u dual T z :=
  (ActiveKeys.wordRoom z).trans ((Nat.le_add_right _ _).trans (Vacua.room_first A C u dual T z))

theorem fanData_le (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (dual : Bool) (z : ℕ) :
    fanData z ≤ fanWidth A r u T dual z := by
  rw [← raw_fan]
  exact room_raw (fanAccuracy A r) (Vacua.precisionFactor u) u dual T (fan z)

theorem fan_split (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (dual : Bool) (z : ℕ) :
    dataWidth (sites z) (high z) (low z)+fanWork A r u T dual z =
      fanWidth A r u T dual z := Nat.add_sub_of_le (fanData_le A r u T dual z)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Active Keys Shadow Bits
section

/-! The copied sector information remains available through intervening scratch wires and arbitrary zero-extension. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range controlNot triple controlledNot_run triple_action)
open scoped Classical
open NandCompiler (join zeros ket left right join_left join_right bits_ext separate)
open GridPrinter (fadd fmul)
open Control (place flat place_length)
open EffectiveLibraryBinary (nat_lt nat_sub)
open DigitalPulse.Edge.Binary (cnot_uniform)
variable {n m k p r : ℕ}

open PulseAddress (fdiv fmod)
variable {b c s : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseSlot.Variable.Physical (digits lane low words)
open PulseSlot.Variable (Frame registerPair Initial mark label marked)
open PulseSlot.Variable.Physical.Masked (source_left source_right)
open BitCircuit (code)
variable {K w : ℕ}

namespace Stamp
open PulseSlot.Variable.Physical
open ShuffleLift (slot slot_ket)
open NandCompiler (clean_ket)

def Stamped (D : Stamp n m) (r : Bits m) (v : Space n) : Prop :=
  run D.gates (clean n m v) = slot (flat n m) r v

theorem Stamped.smul {D : Stamp n m} {r : Bits m} {v : Space n} (h : D.Stamped r v)
    (a : ℂ) : D.Stamped r (a • v) := by
  unfold Stamped at *
  rw [map_smul,map_smul,map_smul,h]

theorem Stamped.sum {ι : Type} [Fintype ι] {D : Stamp n m} {r : Bits m} {v : ι → Space n}
    (h : ∀ i, D.Stamped r (v i)) : D.Stamped r (∑ i, v i) := by
  unfold Stamped
  rw [map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => h i

theorem basis {D : Stamp n m} {r : Bits m} (x : Bits n) (h : D.value x = r) :
    D.Stamped r (ket x) := by
  rw [Stamped,clean_ket,D.action,h,slot_ket]
  rfl

def extend {a : ℕ} (N : ℕ) (x : Bits a) : Bits N :=
  fun i => if hi : i.val < a then x ⟨i,hi⟩ else false

theorem extend_left {d : ℕ} (h : k+m ≤ n) (e : d ≤ k) (x : Bits k) (y : Bits m) :
    take (e.trans ((Nat.le_add_right _ m).trans h)) (extend n (join x y)) = take e x := by
  funext i
  unfold take extend
  rw [dif_pos (by simp only [Fin.val_castLE]; omega)]
  exact join_left x y (Fin.castLE e i)

theorem extend_mid {d : ℕ} (h : k+(m+c) ≤ n) (e : d ≤ c)
    (x : Bits k) (y : Bits m) (z : Bits c) (i : Fin d) :
    extend n (join x (join y z)) ⟨k+m+i.val,by omega⟩ = take e z i := by
  unfold extend take
  rw [dif_pos (by dsimp; omega)]
  have he : (⟨k+m+i.val,by omega⟩ : Fin (k+(m+c))) =
      right k (m+c) (right m c (Fin.castLE e i)) := by
    apply Fin.ext
    exact Nat.add_assoc k m i.val
  rw [he,join_right,join_right]

theorem capture (hk : 0 < K+K) (hc : 0 < c)
    (d : ℕ) (hd : c ≤ d) (m : ℕ) (hn : Masked.total K p w + (m+d) ≤ n)
    (u : Bits m) (z : Bits d) (y : PulseSlot.Variable.Pair p w K) :
    let s := Masked.total K p w + m
    let hs : (K+K)*(digits p w+1) ≤ s := (Nat.le_add_right _ ((K+K)*1)).trans (Nat.le_add_right _ _)
    let h : s+c ≤ n := by unfold s; omega
    let x := join (Masked.ready y) (join u z)
    (plan hk hc hs h).Stamped (join (words (mark y.1,mark y.2)) (take hd z))
      (ReachPad hn (ket x)) := by
  intro s hs h x
  erw [ReachPad_ket]
  refine basis (extend n x) (both hk hc hs h _ y _ ?_ ?_)
  · have he := extend_left hn (show (K+K)*(digits p w+1) ≤ Masked.total K p w from
      Nat.le_add_right _ ((K+K)*1)) (Masked.ready y) (join u z)
    refine he.trans ?_
    exact funext fun i => join_left (words y) (zeros ((K+K)*1)) i
  intro i
  exact extend_mid hn hd (Masked.ready y) u z i

end Stamp

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Wire Fan Rows
section

/-! Reindex the signed digit machines by the physical key before relocating their common dimension. Relocation changes neither the gates nor the ledger. -/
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

def byRow (F : ℕ → ℕ) (x : ℕ) := Nat.pair (F x.unpair.1) x.unpair.2

theorem byRow_fast (hf : Fast I) : Fast (byRow I) :=
  pair_nat (hf.comp TMPair.unpair.fst) TMPair.unpair.snd

theorem indexed_reindex {F : ∀ z, ℕ → Circuit (J z)}
    (hf : Generation.Uniform parameters _ (indexed F)) (hi : Fast I) :
    Generation.Uniform parameters _ (indexed (fun z => F (I z))) := by
  have h := uniform_reindex hf (byRow_fast hi)
  have e₁ : (fun k => (byRow I k).unpair.1) = fun k => I k.unpair.1 := by
    funext k; rw [byRow,Nat.unpair_pair]
  have e₂ : (fun k => (byRow I k).unpair.2) = fun k : ℕ => k.unpair.2 := by
    funext k; rw [byRow,Nat.unpair_pair]
  change Generation.Uniform parameters (fun k => J ((fun k => (byRow I k).unpair.1) k))
    (fun k => F ((fun k => (byRow I k).unpair.1) k) ((fun k => (byRow I k).unpair.2) k)) at h
  rw [e₁,e₂] at h
  exact h

theorem relocated_indexed {F : ∀ z, ℕ → Circuit (I z)}
    (e : ∀ z, I z = J z) (hf : Generation.Uniform parameters _ (indexed F)) :
    Generation.Uniform parameters _ (indexed (fun z i => relocate (e z) (F z i))) :=
  relocate_uniform (M:=fun z => I z.unpair.1) (N:=fun z => J z.unpair.1)
    (fun z => e z.unpair.1) (indexed F) hf

theorem relocated_length (e : n = m) (V : Circuit n) :
    (relocate e V).length = V.length := by subst m; rfl

abbrev fanMachine (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) :=
  ∀ dual x, ℕ → Circuit (Vacua.allowance (fanAccuracy A r) (Vacua.precisionFactor u) u dual T x)

def fanRow (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ)
    (V : fanMachine A r u T) (dual : Bool) (z i : ℕ) :
    Circuit (dataWidth (sites z) (high z) (low z)+fanWork A r u T dual z) :=
  relocate (fan_split A r u T dual z).symm (V dual (fan z) i)

theorem fanRow_length (V : fanMachine A r u T) (dual : Bool) (z i : ℕ) :
    (fanRow A r u T V dual z i).length = (V dual (fan z) i).length :=
  relocated_length _ _

theorem fanRow_uniform {V : fanMachine A r u T}
    (hv : Generation.Uniform parameters _ (indexed (V dual))) :
    Generation.Uniform parameters _ (indexed (fanRow A r u T V dual)) :=
  relocated_indexed (I:=fanWidth A r u T dual)
    (J:=fun z => dataWidth (sites z) (high z) (low z)+fanWork A r u T dual z)
    (F:=fun z => V dual (fan z)) (fun z => (fan_split A r u T dual z).symm)
    (indexed_reindex hv fan_fast)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Active Keys Shadow Mass
section

/-! A single physical copy and its inverse ensure an exact sum of squared errors over all sectors, independent of how the inner program acts off its promise space. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range controlNot triple controlledNot_run triple_action)
open scoped Classical
open NandCompiler (join zeros ket left right join_left join_right bits_ext separate)
open GridPrinter (fadd fmul)
open Control (place flat place_length)
open EffectiveLibraryBinary (nat_lt nat_sub)
open DigitalPulse.Edge.Binary (cnot_uniform)
variable {n m k p r : ℕ}

namespace Stamp

def protect (D : Stamp n m) (U : Circuit n) :=
  Interlock.close D.gates (place (flat n m) U)

theorem protect_bound {ι : Type} [Fintype ι] (D : Stamp n m) (U : Circuit n)
    (u : ι → Bits m) (hu : Function.Injective u)
    (x y : ι → Space n)
    (hx : ∀ i, D.Stamped (u i) (x i)) (hy : ∀ i, D.Stamped (u i) (y i)) :
    let X := clean n m (∑ i, x i)
    let Y := clean n m (∑ i, y i)
    let E := ∑ i, ‖run U (x i) - y i‖^2
    ‖run (D.protect U) X-Y‖^2 = E ∧ ‖run (dagger (D.protect U)) Y-X‖^2 = E := by
  intro X Y E
  let e := (Fintype.equivFin ι).symm
  have hh := close_mass (V:=U) D.gates (flat n m) (u ∘ e) (hu.comp e.injective)
    (x ∘ e) (y ∘ e) (fun i => clean n m (x (e i))) (fun i => clean n m (y (e i)))
    (fun i => hx (e i)) (fun i => hy (e i))
  dsimp only [Function.comp_apply] at hh
  unfold X Y E protect
  rw [map_sum (clean n m),map_sum (clean n m),← e.sum_comp (fun i => clean n m (x i)),
    ← e.sum_comp (fun i => clean n m (y i)),← e.sum_comp (fun i => ‖run U (x i) - y i‖^2)]
  exact hh

theorem protect_length (D : Stamp n m) (U : Circuit n) :
    (D.protect U).length ≤ m*12 + U.length := by
  rw [protect,Interlock.close,List.length_append,List.length_append,dagger_cost,place_length]
  have hh := D.length
  omega

theorem protect_trace {q : ℕ} (D : Stamp n m) {U : Circuit n} {T : Circuit k}
    (h : DigitalPulse.Edge.Guard.Trace T U q) : DigitalPulse.Edge.Guard.Trace T (D.protect U) q :=
  DigitalPulse.Edge.Guard.both_sides _ (.atWires _ h)

end Stamp

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Shadow Frame
section

/-! Explicitly distinguish the two masks and the inactive source letters, while leaving their superpositions coherent. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range controlNot triple controlledNot_run triple_action)
open scoped Classical
open NandCompiler (join zeros ket left right join_left join_right bits_ext separate)
open GridPrinter (fadd fmul)
open Control (place flat place_length)
open EffectiveLibraryBinary (nat_lt nat_sub)
open DigitalPulse.Edge.Binary (cnot_uniform)
variable {n m k p r : ℕ}

open PulseAddress (fdiv fmod)
variable {b c s : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseSlot.Variable.Physical (digits lane low words)
open PulseSlot.Variable (Frame registerPair Initial mark label marked)
open PulseSlot.Variable.Physical.Masked (source_left source_right)
open BitCircuit (code)
variable {K w : ℕ}

open PulseSlot.Variable.Physical
open PulseSlot.Variable (Sectors paired occupied)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open ShuffleLift (slot slot_ket)

namespace Stamp

def tagWord (i : Sectors p w K) (t : Bits c) := join (words (PulseSlot.Variable.label i.1,PulseSlot.Variable.label i.2)) t

theorem tag_injective (K p w c : ℕ) :
    Function.Injective (fun x : Bits c × Sectors p w K => tagWord x.2 x.1) := by
  rintro ⟨t,i⟩ ⟨v,j⟩ h
  apply Prod.ext
  · funext d
    exact (join_right _ t d).symm.trans ((congrFun h (right _ _ d)).trans (join_right _ v d))
  apply PulseSlot.Variable.marks_inj p w K
  funext d
  obtain ⟨d,rfl⟩ := (wires K p w).surjective d
  change (code (PulseSlot.Variable.label i.1,PulseSlot.Variable.label i.2) ∘ wires K p w) d =
    (code (PulseSlot.Variable.label j.1,PulseSlot.Variable.label j.2) ∘ wires K p w) d
  rw [PulseSlot.Variable.Physical.order,PulseSlot.Variable.Physical.order]
  exact (join_left _ t d).symm.trans ((congrFun h (left _ _ d)).trans (join_left _ v d))

def entry (i : Sectors p w K) := Frame.sites i.1.1 i.1.2
def exitWord (i : Sectors p w K) := Frame.sites i.2.1 i.2.2

theorem capture_frame (hk : 0 < K+K) (hc : 0 < c)
    (d : ℕ) (hd : c ≤ d) (m : ℕ) (hn : Masked.total K p w + (m+d) ≤ n)
    (u : Bits m) (z : Bits d) (i : Sectors p w K)
    (v : States (occupied i.1.1).card (occupied i.2.1).card (2^p) (2^w)) :
    let s := Masked.total K p w + m
    let hs : (K+K)*(digits p w+1) ≤ s := (Nat.le_add_right _ ((K+K)*1)).trans (Nat.le_add_right _ _)
    let h : s+c ≤ n := by unfold s; omega
    let x := Masked.loaded K p w (registerPair (entry i) (exitWord i) v)
    (plan hk hc hs h).Stamped (tagWord i (take hd z))
      (ReachPad hn (slot (flat (Masked.total K p w) (m+d)) (join u z) x)) := by
  intro s hs h x
  unfold x registerPair
  unfold Masked.total at *
  erw [map_sum,map_sum,map_sum]
  apply Stamped.sum
  intro a
  rw [map_smul (Masked.loaded K p w), map_smul (ShuffleLift.slot _ _),map_smul (ReachPad _)]
  apply Stamped.smul
  rw [Masked.loaded_ket]
  erw [slot_ket]
  have hh := capture hk hc d hd m hn u z (paired (entry i) (exitWord i) a)
  have h₁ : mark (paired (entry i) (exitWord i) a).1 = PulseSlot.Variable.label i.1 := marked i.1 _
  have h₂ : mark (paired (entry i) (exitWord i) a).2 = PulseSlot.Variable.label i.2 := marked i.2 _
  dsimp only at hh
  rw [h₁,h₂] at hh
  exact hh

end Stamp

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Shadow Machine
section

/-! The extra output is exactly one masked word-pair and the external clock. All other wires are excluded. -/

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

def annotations (A C : ℝ) (z : ℕ) := rawWidth z + Timed.clock A C (Fan.Request.input z)

def clockAt (M : ℕ → ℕ) (z : ℕ) :=
  Masked.total (Fan.Request.limit z) (groupBits z) (localBits z) + M z

theorem clock_under (A C a : ℝ) (dual : Bool) (ρ : Input) :
    Timed.clock A C ρ ≤ Commands.size A C a dual ρ :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)

theorem read_clock (A C a : ℝ) (dual : Bool) (ρ : Input) (t : ClockInput A C ρ) :
    Stamp.take (clock_under A C a dual ρ) (clockReady A C a dual ρ t) = t := by
  funext i
  let n := Tape.work A C a dual ρ
  let R := NandCompiler.join (zeros (Opening.width a ρ)) (zeros n)
  let b := Commands.extra A C a dual ρ
  let y := join t R
  let f := join y (zeros n)
  have hh := NandCompiler.join_left f (zeros b) (NandCompiler.left _ n
    (NandCompiler.left _ (Opening.width a ρ+n) i))
  exact hh.trans ((NandCompiler.join_left y (zeros n) _).trans (NandCompiler.join_left t R i))

theorem clock_fits (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :
    clockAt M z + Timed.clock A C (Fan.Request.input z) ≤ widthPlus A C a dual M z w := by
  unfold clockAt
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left (Nat.add_le_add_left (clock_under A C a dual (Fan.Request.input z)) _)
    _).trans ((blank_room A C a dual M z).trans (extra A C a dual M z w))

def stamps (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :
    Stamp (widthPlus A C a dual M z w) (annotations A C z) :=
  Stamp.plan (b:=digits (groupBits z) (localBits z))
    (Nat.add_pos_left (Nat.succ_pos _) (Fan.Request.limit z)) (Nat.succ_pos _)
    ((wordRoom z).trans (Nat.le_add_right _ _)) (clock_fits A C a dual M z w)

def guarded (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlus A C a dual M z w)) :=
  (stamps A C a dual M z w).protect (digital A C a dual M Q z w j V)

theorem guarded_trace (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlus A C a dual M z w)) :
    let D := guarded A C a dual M Q z w j V
    let T := trigger (gates A a z)
    let n := invocations A C a dual z
    Trace T D n ∧ Trace (dagger T) (dagger D) n := by
  have hh := Stamp.protect_trace (stamps A C a dual M z w)
    (digital_trace A C a dual M Q z w j V).1
  exact ⟨hh,inverted hh⟩

theorem guarded_length (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z w j : ℕ) (V : Circuit (widthPlus A C a dual M z w)) :
    (guarded A C a dual M Q z w j V).length ≤ annotations A C z*12 +
      (digital A C a dual M Q z w j V).length :=
  Stamp.protect_length _ _

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Shadow Error
section

/-! No factor counting the number of sectors enters the error estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range controlNot triple controlledNot_run triple_action)
open scoped Classical
open NandCompiler (join zeros ket left right join_left join_right bits_ext separate)
open GridPrinter (fadd fmul)
open Control (place flat place_length)
open EffectiveLibraryBinary (nat_lt nat_sub)
open DigitalPulse.Edge.Binary (cnot_uniform)
variable {n m k p r : ℕ}

namespace Stamp

theorem protect_estimate {ι : Type} [Fintype ι] (D : Stamp n m) (U : Circuit n)
    (u : ι → Bits m) (hu : Function.Injective u)
    (x y : ι → Space n)
    (hx : ∀ i, D.Stamped (u i) (x i)) (hy : ∀ i, D.Stamped (u i) (y i))
    (b : ι → ℝ) {δ : ℝ} (hd : 0 ≤ δ)
    (he : ∀ i, ‖run U (x i)-y i‖ ≤ b i * δ) :
    let X := clean n m (∑ i, x i)
    let Y := clean n m (∑ i, y i)
    let E := Real.sqrt (∑ i, b i ^ 2) * δ
    ‖run (D.protect U) X-Y‖ ≤ E ∧ ‖run (dagger (D.protect U)) Y-X‖ ≤ E := by
  intro X Y E
  have h : ∑ i, ‖run U (x i) - y i‖^2 ≤ E^2 := by
    unfold E
    rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (b i))),Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (he i) _
  obtain ⟨hf,hb⟩ := D.protect_bound U u hu x y hx hy
  have hE : 0 ≤ E := mul_nonneg (Real.sqrt_nonneg _) hd
  exact ⟨(sq_le_sq₀ (norm_nonneg _) hE).mp (hf.trans_le h),
    (sq_le_sq₀ (norm_nonneg _) hE).mp (hb.trans_le h)⟩
end Stamp

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Shadow Full
section

/-! The same binary machine prints the full schedule sandwiched between the sector copy and its inverse. -/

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

theorem annotations_fast (A C : ℝ) : Fast (annotations A C) :=
  fadd raw_fast ((Timed.clock_fast A C).comp input_fast)

theorem stamps_uniform (A C a : ℝ) (dual : Bool) (hm : Fast M) (hw : Fast W) :
    Uniform parameters (fun z => widthPlus A C a dual M z (W z)+annotations A C z)
      (fun z => (stamps A C a dual M z (W z)).gates) := by
  have hK := fadd limit_fast limit_fast
  have hB := fadd (fadd Rack.group_fast Rack.local_fast) (fast_const 1)
  have hC := (Timed.clock_fast A C).comp input_fast
  have hs := fadd (Masked.total_fast limit_fast Rack.group_fast Rack.local_fast) hm
  have hv := widthPlus_fast A C a dual hm hw
  have h := Stamp.plan_uniform (K:=fun z => Fan.Request.limit z+Fan.Request.limit z)
    (B:=fun z => digits (groupBits z) (localBits z)) (S:=clockAt M)
    (C:=fun z => Timed.clock A C (Fan.Request.input z))
    (N:=fun z => widthPlus A C a dual M z (W z))
    (fun _ => Nat.add_pos_left (Nat.succ_pos _) _) (fun _ => Nat.succ_pos _)
    (fun z => (wordRoom z).trans (Nat.le_add_right _ _))
    (fun z => clock_fits A C a dual M z (W z)) hK hB hC hs hv
  exact h

def protectedWidth (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :=
  widthPlus A C a dual M z w + annotations A C z

theorem guarded_uniform (hm : Fast M) (hw : Fast W) (hj : Fast J)
    (hq : Uniform GridPrinter.Request.parameters _ Q) (hv : Uniform parameters _ V) :
    let U := fun z => guarded A C a dual M Q z (W z) (J z) (V z)
    let N := fun z => protectedWidth A C a dual M z (W z)
    Fast N ∧ Uniform parameters N U ∧ Uniform parameters N (fun z => dagger (U z)) := by
  intro U N
  obtain ⟨hs,hU,_⟩ := digital_uniform hm hw hj hq hv
  have hn := fadd hs (annotations_fast A C)
  have hu := SmallEraseTM.uniform_flat hU (annotations A C) hn
  have hf := uniform_close (stamps_uniform A C a dual hm hw) hu
  exact ⟨hn,hf,TMAdjoint.uniform_dagger hf⟩

abbrev Branches (z : ℕ) := Sectors (groupBits z) (localBits z) (Fan.Request.limit z)

theorem stamps_fresh (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (i : Branches z)
    (v : States (occupied i.1.1).card (occupied i.2.1).card (2^groupBits z) (2^localBits z)) :
    (stamps A C a dual M z w).Stamped (Stamp.tagWord i t)
      (fresh A C a dual M z w t (Stamp.entry i) (Stamp.exitWord i) v) := by
  let ρ := Fan.Request.input z
  let h := (blank_room A C a dual M z).trans (extra A C a dual M z w)
  have hh := Stamp.capture_frame (K:=Fan.Request.limit z)
    (p:=groupBits z) (w:=localBits z) (c:=Timed.clock A C ρ)
    (Nat.add_pos_left (Nat.succ_pos _) _) (Nat.succ_pos _) (Commands.size A C a dual ρ)
    (clock_under A C a dual ρ) (M z) h (zeros (M z)) (clockReady A C a dual ρ t) i v
  rw [read_clock] at hh
  unfold fresh bare
  rw [ReachPad_comp]
  unfold stamps spectator
  dsimp only [ρ,h] at hh
  dsimp only [start,spectator,Masked.total,dataSize,digits,clockAt,annotations,rawWidth] at hh ⊢
  with_reducible exact hh

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Bundle
section

/-! All original masked inputs and signed digital clock strings are combined as one physical state, with no assumption of fixed occupancy. -/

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

abbrev Clocks (A C : ℝ) (z : ℕ) := ClockInput A C (Fan.Request.input z)
abbrev SourceSpace (z j : ℕ) :=
  Raw (groupBits z) (localBits z) (Fan.Request.limit z) j (Fan.Request.dim z)
abbrev Family (A C : ℝ) (z j : ℕ) := Clocks A C z → SourceSpace z j
abbrev Index (A C : ℝ) (z : ℕ) := Clocks A C z × Branches z

def branchInput (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (x : Family A C z j) (i : Index A C z) :=
  encoded A C a dual M z w i.1 (Stamp.entry i.2) (Stamp.exitWord i.2) hj hw (x i.1 i.2)

def bundle (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (x : Family A C z j) : Space (widthPlus A C a dual M z w + annotations A C z) :=
  clean (widthPlus A C a dual M z w) (annotations A C z)
    (∑ i, branchInput A C a dual M z w hj hw x i)

def evolveAll (A C : ℝ) (dual : Bool) (z : ℕ) (x : Family A C z j) : Family A C z j :=
  fun t => act dual (PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t) (x t)

theorem stamped_case (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (x : Family A C z j) (i : Index A C z) :
    (stamps A C a dual M z w).Stamped (Stamp.tagWord i.2 i.1)
      (branchInput A C a dual M z w hj hw x i) :=
  stamps_fresh A C a dual M z w i.1 i.2 _

theorem branch_energy (x : Family A C z j) :
    ∑ i : Index A C z, ‖x i.1 i.2‖^2 = ∑ t, ‖x t‖^2 := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun t _ => (PiLp.norm_sq_eq_of_L2 _ (x t)).symm

theorem branch_join (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (x y : Family A C z j) (U : Circuit (widthPlus A C a dual M z w)) (δ : ℝ) (hδ : 0 ≤ δ)
    (hx : ∀ i : Index A C z,
      ‖run U (branchInput A C a dual M z w hj hw x i) -
        branchInput A C a dual M z w hj hw y i‖ ≤ ‖x i.1 i.2‖ * δ) :
    let B := bundle A C a dual M z w hj hw
    let G := (stamps A C a dual M z w).protect U
    ‖run G (B x) - B y‖ ≤ Real.sqrt (∑ t, ‖x t‖^2) * δ ∧
      ‖run (dagger G) (B y) - B x‖ ≤ Real.sqrt (∑ t, ‖x t‖^2) * δ := by
  intro B G
  rw [← branch_energy]
  unfold B bundle G
  let u : Index A C z → Bits (annotations A C z) := fun i => Stamp.tagWord i.2 i.1
  have hu : Function.Injective u := Stamp.tag_injective (Fan.Request.limit z) (groupBits z)
    (localBits z) (Timed.clock A C (Fan.Request.input z))
  with_reducible exact (Stamp.protect_estimate (stamps A C a dual M z w) U u hu
    (branchInput A C a dual M z w hj hw x) (branchInput A C a dual M z w hj hw y)
    (stamped_case A C a dual M z w hj hw x) (stamped_case A C a dual M z w hj hw y)
    (fun i => ‖x i.1 i.2‖) hδ hx)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end
