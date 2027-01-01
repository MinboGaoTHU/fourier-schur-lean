import FourierSchur.Uniformity.PositiveElementaryUniform
import FourierSchur.PulseCircuits.PortFullEncoded
import FourierSchur.PulseCircuits.PortWideBound
import FourierSchur.PulseCircuits.BankJoinCert
import FourierSchur.PulseCircuits.PortIntro
import FourierSchur.PulseGeneration.BookFineOutside
import FourierSchur.Hecke.BasisChange
import FourierSchur.MainResults.PhysicalImplementation

-- Pulse Slot Sparse Cap Seed Time Request
section

/-! The generated request already carries sufficient precision for padded time. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model OriginalAlphabet OriginalAlphabet.Retained
open BitCircuit (code)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open scoped Classical Real
variable {k l s d p w K L : ℕ} {A C a x y : ℝ}

open ActiveKeys (Clocks Stamp)
open OriginalAlphabet.ClockLift
open Vacua (precisionFactor)
open DigitalPulse.Edge.Directory.Connect.Clock.Wave (calibrated)
open scoped InnerProductSpace
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
  Fan.Request.slots Fan.Request.depth Rack.groupBits Rack.localBits
  ActiveKeys.encoded ActiveKeys.fresh seedStart SparseFees.sparseStamp ActiveKeys.stamps
variable {z j : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {I : Type*}

theorem requestClock_precision (A C : ℝ) (hL : 240 ≤ Fan.Request.level z) :
    Timed.precision A C (Fan.Request.input z) = timePrecision (Fan.Request.level z) A C := by
  have he : Fan.Request.level z = (Fan.Request.input z).2.2.1 :=
    (ActiveKeys.request_level (Fan.Request.input z) hL).2
  rw [he]
  rfl

theorem requestClock_room (ha₀ : 0 ≤ a) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Fan.Request.level z)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd₁ : 1 ≤ Fan.Request.dim z) (hs : s = 2^Fan.Request.exponent z) :
    1 ≤ s ∧ (s:ℝ) ≤ Real.exp (precisionFactor a * Fan.Request.level z) ∧
      (Fan.Request.dim z:ℝ) ≤ Real.exp (precisionFactor a * Fan.Request.level z) := by
  obtain ⟨hw,_,hu⟩ := HaarFinalParam.padded_size hL ha hd
  have hl : Fan.Request.dim z ≤ s := by rw [hs]; exact hw
  have he : (s:ℝ) ≤ Real.exp (precisionFactor a * Fan.Request.level z) := by
    have hn : a+1 ≤ precisionFactor a := by
      change a+1 ≤ (designCoefficient a:ℝ)
      linarith [coefficient_lower a]
    rw [hs]
    exact hu.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)))
  exact ⟨hd₁.trans hl,he,(Nat.cast_le.mpr hl).trans he⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Digital Pulse Edge TM Book Fine Builtin
section

/-! Substitute the physical controlled tensor power implementation and its uniform printer. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseCompact (clockWord)
open HaarDynamics (PulseChoice)
open PulseSlot (header)
open PulseSparseRotate (digitalError)
open PulseSparseSample (wordGate DataState)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot.Variable.Physical
open PulseSlot.Variable ( Pair paired paired_inj)

namespace Basis
open PulseSlot.Variable (Frame Letter gated both both_entry pair_full on_frame in_frame CharAt)
open PulseGrid (pair_at pairedCircuit letterCircuit letter_chosen idle_entry)
open PulseSparseBridge (Words raw)
open PulseSparseSample (action_run)
open HaarDynamics (chosen)
open Masked (loaded)

open Masked.Link (data scratch matchWidth)

open PulseSparseSample (slice)
open PulseSparseBridge (project)

open PulseSparseBridge (Compared Growth tail project_small decompose act_small project_inner)
open PulseSparseRotate (coordinateStage stage_gap)
open PulseSparseSample (words_tail words_project words_norm)
open PulseSparsePlace (rowWidth)
variable {M₁ B₂ τ₁ : ℕ}

open PulseSparseSample (sum_charges)
open PulseGrid (CoherentBound coherent_add)
open Finset (range)
universe ν

open HaarLoops (States)
open HaarDynamics (chosen)
open HaarTail (groupedPulse capacity)
open PulseSparseSample (comparison atStep rotatedData grouped prefix_drift prefix_guard start_error end_error)
open PulseGrid (initialGrid samplePrepared clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prep_clock)
open Dispatch.Coordinate.Inline (Valid)
open HaarFinalParam (cut power)
open PulseCompact.Program.Expanded (Represents)
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type ν} {L' J' D' : ℕ} {a' A' C' : ℝ}

open PulseSparseSample (overallError)
open HaarDynamics (chosen_regime chosen_nonzero chosen_count)

open PulseGrid (quality quality_pos traceTimes traceLabels traceTimes_bound orbit_reference)
open PaddedPhysical (countPower smallPower orbit orbit_norm SetZero schedule_budget)

open PaddedPhysical (orbit_end blockHamiltonian)
open PulseGrid (circuit_append circuit_idle)

open PaddedPhysical (repetitions)

open HaarTail (guardedBlock groupProduct groupedPulse_good)
open PulseSlot.Variable.Flex (size_pos)
open PulseCompact (defect groupCost)
variable {t₀ δ₀ : ℝ}

namespace Wide
set_option maxHeartbeats 1500000
def direct (k p q c a : ℕ) (y : PulseChoice) (C : Circuit (2*c+a))
    (hb : 2 ≤ b) (hm : 1 ≤ m) :=
  step k p b q c a y C hm (Deploy.room hb c) (Deploy.table hb c)

open PulseAddress (fdiv fmod)
open ClockLift.Stripe (first last)
variable {A₁ D₀ H₀ B₁ Q₁ J₁ : ℕ → ℕ} {R' : ℕ → Bool}
variable {F₁ : ∀ z, Circuit (J₁ z)}
variable (hm : Fast M) (hk : Fast K) (hp : Fast P)
variable (hb : Fast B₁) (hq : Fast Q₁) (hc : Fast C) (hj : Fast J₁)
variable (hm₁ : ∀ z, 1 ≤ M z) (hq₁ : ∀ z, 1 ≤ Q₁ z)
variable (hf : Generation.Uniform parameters _ F₁)
variable {U₀ : ∀ z, Circuit (2*C z + A₁ z)}
variable (ha : Fast A₁) (hc₀ : ∀ z, 0 < C z)
variable (hu : Uniform parameters _ U₀)
variable {Y₁ : ℕ → PulseChoice}
variable (hy : Fast (fun z => (Y₁ z).1)) (hv : Fast (fun z => (Y₁ z).2.1))
variable (hr : Fast (fun z => (Y₁ z).2.2.1)) (hk₁ : ∀ z, 0 < K z)
include hk₁ hy hv hm hk hp hb hq hc hj hm₁ hq₁ hf ha hc₀ hr hu

omit hj hf in
theorem direct_uniform (hb₁ : ∀ z, 2 ≤ B₁ z) :
    let W₁ := fun z => total 2 (M z) (K z) (P z) (B₁ z) (Q₁ z) (C z) (A₁ z)
      (Deploy.wires (hb₁ z) (C z))
    let V₁ := fun z => direct (K z) (P z) (Q₁ z) (C z) (A₁ z) (Y₁ z) (U₀ z)
      (hb₁ z) (hm₁ z)
    Fast W₁ ∧ Uniform parameters W₁ V₁ ∧ Uniform parameters W₁ (fun z => dagger (V₁ z)) := by
  obtain ⟨ht,hf',_⟩ := Deploy.raw_uniform hb₁ hb hc
  exact step_uniform (Y₁:=Y₁) hm hk hp hb hq hc ht hm₁ hq₁ hf' ha hc₀ hu hy hv hr hk₁
    (fun z => Deploy.room (hb₁ z) (C z))

end Wide

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Pulse Slot Port Wide Issued
section

/-! Print the sparse full-alphabet calculation. The two budgets, the report and
the reference-system estimate all describe the same circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

open Query.Wire (seedMemory seedCap seedCap_budget)
open Vacua.Print (samplerRule)

open Computability
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Fan.Request (limit_fast input_fast exponent_small)
open SmallUniform (uniform_reindex uniform_range)
variable {R₀ H O : ℕ → ℕ}
variable {V₀ : ∀ z, Circuit (sparseExtent A C a₀ dual M₀ T z)}

open ActiveKeys (Stamp clockReady)
open Query.Wire (sparseInlet)

open Query.Wire (sparseDim sparseDim_room sparseFamily sparseBundle)
open Digit.Book (evolveAll wide_machine_reference)
open Vacua (precisionFactor)

theorem sparse_dimension_fast : Fast sparseDim := by
  have he : sparseDim = ActiveKeys.dimension := by
    funext z
    rw [sparseDim,pow_zero,mul_one,ActiveKeys.dimension_eq]
  rw [he]
  exact ActiveKeys.dimension_fast

theorem padded_machine_certificate (A : ℝ) (dual : Bool)
    (ha₀ : 0 ≤ a₀) (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a₀)
    (ht : Fast T) (hg : Uniform parameters _ Z)
    (hZ : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → calibrated c (T c) (Z c)) :
    let W := machineWidth A (precisionFactor a₀) a₀ dual T
    ∃ (Q : Tape.Loader A (precisionFactor a₀) a₀ dual) (X E S B D : Polynomial ℕ),
      Uniform GridPrinter.Request.parameters _ Q ∧ Fast W ∧
      (∀ z, ActiveKeys.machineThreshold A a₀ ≤ Fan.Request.level z → 1 ≤ Fan.Request.dim z →
        Tape.Runs A (precisionFactor a₀) a₀ dual (Fan.Request.input z) (Q (Fan.Request.input z))) ∧
      let U := machine A (precisionFactor a₀) a₀ dual ha₀ T Z Q sparseDim
      Uniform parameters W U ∧ Uniform parameters W (fun z => dagger (U z)) ∧
      ∀ z, ActiveKeys.machineThreshold A a₀ ≤ Fan.Request.level z → 1 ≤ Fan.Request.dim z →
        (Fan.Request.input z).1 ≤ Fan.Request.limit z →
        (Fan.Request.input z).2.1 ≤ Fan.Request.limit z →
        (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z) →
        (Fan.Request.limit z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z) →
        ∀ hs : Fan.Request.limit z < 2 ^ Fan.Request.exponent z,
        let F := box A a₀ z
        let n := invocations A (precisionFactor a₀) a₀ dual z
        let g := Fan.Request.limit z * E.eval (Fan.Request.level z)
        (PulseSlot.Visit.budget F 0 (U z) n g ∧
          PulseSlot.Visit.budget (dagger F) 0 (dagger (U z)) n g ∧
          Report F (U z) (capacity z) n (Fan.Request.limit z)
            (Fan.Request.level z) (Fan.Request.dim z) X E S B D ) ∧
        ∀ (I : Type*) (x : I → sparseFamily A (precisionFactor a₀) z (sparseDim z)),
          HasSum (fun i => ∑ t, ‖x i t‖^2) 1 →
          (∀ i t, x i t ≠ 0 → |PulseSlot.Signed.duration
            (Retained.Timed.precision A (precisionFactor a₀) (Fan.Request.input z)) t| ≤ 1) →
          let B₀ := sparseBundle A (precisionFactor a₀) a₀ dual T z (le_refl (sparseDim z)) (sparseDim_room hs)
          let y := fun i => evolveAll A (precisionFactor a₀) dual z (x i)
          let E₀ := fun i => ‖run (U z) (B₀ (x i)) - B₀ (y i)‖^2
          let R₀ := fun i => ‖run (dagger (U z)) (B₀ (y i)) - B₀ (x i)‖^2
          (Summable E₀ ∧ Real.sqrt (∑' i, E₀ i) ≤ Real.exp (-A*Fan.Request.level z)) ∧
            (Summable R₀ ∧ Real.sqrt (∑' i, R₀ i) ≤ Real.exp (-A*Fan.Request.level z)) := by
  intro W
  obtain ⟨Q,X,E,S,B,D,hq,hw,hr,hh⟩ := machine_certificate A (precisionFactor a₀) dual ha₀ hA ha ht hg hZ
  obtain ⟨hf,hi,h⟩ := hh sparseDim sparse_dimension_fast
  refine ⟨Q,X,E,S,B,D,hq,hw,hr,?_⟩
  intro U
  refine ⟨hf,hi,?_⟩
  intro z hL hd hk hl hD hK hs F n g
  refine ⟨h z hL hd hk hl hD hK hs,?_⟩
  intro I x hn ht₁
  unfold U
  with_reducible exact (wide_machine_reference A a₀ dual ha₀ Q sparseDim z (hr z hL hd)
    hz hA ha (ActiveKeys.machine_ready hL).1 hD hd hs le_rfl x hn ht₁)

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Digital Pulse Edge TM Book Fine Metric
section

/-! Sparse projection is invisible beyond the physical capacity. Underfilling it costs only the discarded norm. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseCompact (clockWord)
open HaarDynamics (PulseChoice)
open PulseSlot (header)
open PulseSparseRotate (digitalError)
open PulseSparseSample (wordGate DataState)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot.Variable.Physical
open PulseSlot.Variable ( Pair paired paired_inj)

namespace Basis
open PulseSlot.Variable (Frame Letter gated both both_entry pair_full on_frame in_frame CharAt)
open PulseGrid (pair_at pairedCircuit letterCircuit letter_chosen idle_entry)
open PulseSparseBridge (Words raw)
open PulseSparseSample (action_run)
open HaarDynamics (chosen)
open Masked (loaded)

open Masked.Link (data scratch matchWidth)

open PulseSparseSample (slice)
open PulseSparseBridge (project)

open PulseSparseBridge (Compared Growth tail project_small decompose act_small project_inner)
open PulseSparseRotate (coordinateStage stage_gap)
open PulseSparseSample (words_tail words_project words_norm)
open PulseSparsePlace (rowWidth)
variable {M₁ B₂ τ₁ : ℕ}

open PulseSparseSample (sum_charges)
open PulseGrid (CoherentBound coherent_add)
open Finset (range)
universe ν

open HaarLoops (States)
open HaarDynamics (chosen)
open HaarTail (groupedPulse capacity)
open PulseSparseSample (comparison atStep rotatedData grouped prefix_drift prefix_guard start_error end_error)
open PulseGrid (initialGrid samplePrepared clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prep_clock)
open Dispatch.Coordinate.Inline (Valid)
open HaarFinalParam (cut power)
open PulseCompact.Program.Expanded (Represents)
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type ν} {L' J' D' : ℕ} {a' A' C' : ℝ}

open PulseSparseSample (overallError)
open HaarDynamics (chosen_regime chosen_nonzero chosen_count)

open PulseGrid (quality quality_pos traceTimes traceLabels traceTimes_bound orbit_reference)
open PaddedPhysical (countPower smallPower orbit orbit_norm SetZero schedule_budget)

open PaddedPhysical (orbit_end blockHamiltonian)
open PulseGrid (circuit_append circuit_idle)

open PaddedPhysical (repetitions)

open HaarTail (guardedBlock groupProduct groupedPulse_good)
open PulseSlot.Variable.Flex (size_pos)
open PulseCompact (defect groupCost)
variable {t₀ δ₀ : ℝ}

namespace Wide
set_option maxHeartbeats 1500000

theorem storage_clean (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (x : Vec p l l₁ (2*c)) :
    store m b q N a P C z f g (PulseSparseBridge.project m x) = store m b q N a P C z f g x := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [store_sub,projected_norm]
  apply norm_eq_zero.mpr
  ext i
  by_cases hi : fits m i <;> simp [PulseSparseBridge.project_apply,hi]

theorem storage_loss (m b q N a r : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (x : Vec p l l₁ (2*c)) :
    let E := store m b q N a P C z f g
    ‖E x - E (PulseSparseBridge.project r x)‖ ≤ tail r x := by
  intro E
  unfold E
  rw [store_sub,projected_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (PulseSparseBridge.decompose m (x - PulseSparseBridge.project r x))

theorem backward (U : Circuit n) (x z : Space n) :
    ‖run (dagger U) z - x‖ = ‖run U x - z‖ := by
  rw [run_dagger,← (run U).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
end Wide

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Pulse Slot Sparse Cap Seed Time Spec
section

/-! A single binary request selects the printed dimension and the gates.
The resource certificates and the real-time error refer to this same output. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model OriginalAlphabet OriginalAlphabet.Retained
open BitCircuit (code)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open scoped Classical Real
variable {k l s d p w K L : ℕ} {A C a x y : ℝ}

open ActiveKeys (Clocks Stamp)
open OriginalAlphabet.ClockLift
open Vacua (precisionFactor)
open DigitalPulse.Edge.Directory.Connect.Clock.Wave (calibrated)
open scoped InnerProductSpace
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
  Fan.Request.slots Fan.Request.depth Fan.Request.exponent Rack.groupBits Rack.localBits
  ActiveKeys.encoded ActiveKeys.fresh seedStart SparseFees.sparseStamp ActiveKeys.stamps
variable {z j : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {I : Type*}

open Model.Generation (Uniform)
open SmallEraseTM (parameters)
open EffectiveLibraryBits (Fast)
open Digit.Unified (select Generated)
open ActiveKeys (invocations)
open Vacua.Print (volumeRule registerRule gateFee)
open ClockLift.Request (capacity)
open Rack (localBits)
open Series (tariff totalPoly)
open Device (gates)
open SparseFees (box)
open Fan.Request (level limit dim exponent)
variable {dual : Bool} {P X E S B D : Polynomial ℕ}

def sparseMark (z : ℕ) : Bool := decide (Fan.Request.limit z < 2 ^ Fan.Request.exponent z)

theorem sparseMark_fast : Fast sparseMark :=
  EffectiveLibraryBinary.nat_lt.comp (Fan.Request.limit_fast.pair
    (A2TMSqrt.power Fan.Request.exponent_small))

def requestedClock (A a : ℝ) (z : ℕ) :=
  Timed.precision (A+1) (precisionFactor a) (Fan.Request.input z)

universe u
def timedAccuracy {q n : ℕ} (A : ℝ) (L : ℕ) (dual : Bool)
    (allow : paddedInputs q p w K s d → Prop)
    (B₀ : paddedInputs q p w K s d → Space n) (G : Circuit n) : Prop :=
  ∀ (R : Type u) (Y : R → Bits (2*q+4) → ℝ) (v : R → paddedInputs q p w K s d),
    retainedTimes Y v → HasSum (fun i => ∑ t, ‖v i t‖^2) 1 → (∀ i, allow (v i)) →
    let u := fun i t => paddedAction dual (Y i t) (v i t)
    let E₀ := fun i => ‖run G (B₀ (v i)) - B₀ (u i)‖^2
    let F₀ := fun i => ‖run (dagger G) (B₀ (u i)) - B₀ (v i)‖^2
    (Summable E₀ ∧ Real.sqrt (∑' i, E₀ i) ≤ Real.exp (-A*L)) ∧
      (Summable F₀ ∧ Real.sqrt (∑' i, F₀ i) ≤ Real.exp (-A*L))

def wideOutput (A a : ℝ) (dual : Bool) (T : ℕ → ℕ)
    (X E S B D : Polynomial ℕ) (z : ℕ) (V : Σ n, Circuit n) : Prop :=
  ∀ hs : Fan.Request.limit z < 2 ^ Fan.Request.exponent z,
    ∃ U : Circuit (SparseFees.machineWidth (A+1) (precisionFactor a) a dual T z),
      V = ⟨_,U⟩ ∧
      let F := box (A+1) a z
      let n := invocations (A+1) (precisionFactor a) a dual z
      let g := Fan.Request.limit z * E.eval (Fan.Request.level z)
      (PulseSlot.Visit.budget F 0 U n g ∧ PulseSlot.Visit.budget (dagger F) 0 (dagger U) n g ∧
        SparseFees.Report F U (ClockLift.Request.capacity z) n (Fan.Request.limit z)
          (Fan.Request.level z) (Fan.Request.dim z) X E S B D) ∧
      timedAccuracy.{u} (q:=requestedClock A a z)
        (p:=Fan.Request.exponent z) (w:=0) (K:=Fan.Request.limit z)
        (s:=sparseDim z) (d:=Fan.Request.dim z) A (Fan.Request.level z) dual (fun _ => True)
        (sparseBundle (A+1) (precisionFactor a) a dual T z le_rfl (sparseDim_room hs)) U

inductive denseOutput (A a : ℝ) (dual : Bool) (T : ℕ → ℕ)
    (P : Polynomial ℕ) (z : ℕ) (V : Σ n, Circuit n) : Prop where
  | issue (ha₀ : 0 ≤ a) (Z : ∀ c, Circuit (2*c+T c)) (Q : Tape.Loader (A+1) (precisionFactor a) a dual)
      (selected : 2^Fan.Request.exponent z ≤ Fan.Request.limit z →
        V = ⟨_,ActiveKeys.machine (A+1) (precisionFactor a) a dual ha₀ T Z Q ActiveKeys.dimension z⟩)
      (certified :
    2^Fan.Request.exponent z ≤ Fan.Request.limit z →
    (
      let U := ActiveKeys.machine (A+1) (precisionFactor a) a dual ha₀ T Z Q ActiveKeys.dimension z
      let K := Fan.Request.limit z
      let L := Fan.Request.level z
      let N := invocations (A+1) (precisionFactor a) a dual z
      let Y := Vacua.Print.topRule (A+1) (precisionFactor a) a dual + volumeRule * Vacua.Print.spaceFee (registerRule (A+1) a) +
        Vacua.Print.overhead (A+1) a P
      let F := 12*Y + Series.tariff (A+1) (precisionFactor a) a dual*(2*ActiveKeys.parityRule + Y +
        (2:Polynomial ℕ)*Commands.polynomial (A+1) (precisionFactor a) a dual + volumeRule * gateFee (registerRule (A+1) a))
      ActiveKeys.Receipt U (ClockLift.Device.gates (A+1) a z) K L N ((2^localBits z)^2) (ClockLift.Request.capacity z)
        (Fan.Request.dim z) Y F (Series.totalPoly (A+1) (precisionFactor a) a dual)) ∧
      timedAccuracy.{u} (q:=requestedClock A a z)
        (p:=Rack.groupBits z) (w:=Rack.localBits z) (K:=Fan.Request.limit z)
        (s:=ActiveKeys.dimension z) (d:=Fan.Request.dim z) A (Fan.Request.level z) dual
        (ActiveKeys.Within (A:=A+1) (C:=precisionFactor a) (z:=z) (j:=ActiveKeys.dimension z))
        (ActiveKeys.padded_assembly (A+1) a dual T z le_rfl)
        (ActiveKeys.machine (A+1) (precisionFactor a) a dual ha₀ T Z Q ActiveKeys.dimension z)) :
      denseOutput A a dual T P z V

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Digital Pulse Edge TM Book Fine Physical
section

/-! The printed circuit and its actual reverse on arbitrary input. The only sparsity loss is the original input tail. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseCompact (clockWord)
open HaarDynamics (PulseChoice)
open PulseSlot (header)
open PulseSparseRotate (digitalError)
open PulseSparseSample (wordGate DataState)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot.Variable.Physical
open PulseSlot.Variable ( Pair paired paired_inj)

namespace Basis
open PulseSlot.Variable (Frame Letter gated both both_entry pair_full on_frame in_frame CharAt)
open PulseGrid (pair_at pairedCircuit letterCircuit letter_chosen idle_entry)
open PulseSparseBridge (Words raw)
open PulseSparseSample (action_run)
open HaarDynamics (chosen)
open Masked (loaded)

open Masked.Link (data scratch matchWidth)

open PulseSparseSample (slice)
open PulseSparseBridge (project)

open PulseSparseBridge (Compared Growth tail project_small decompose act_small project_inner)
open PulseSparseRotate (coordinateStage stage_gap)
open PulseSparseSample (words_tail words_project words_norm)
open PulseSparsePlace (rowWidth)
variable {M₁ B₂ τ₁ : ℕ}

open PulseSparseSample (sum_charges)
open PulseGrid (CoherentBound coherent_add)
open Finset (range)
universe ν

open HaarLoops (States)
open HaarDynamics (chosen)
open HaarTail (groupedPulse capacity)
open PulseSparseSample (comparison atStep rotatedData grouped prefix_drift prefix_guard start_error end_error)
open PulseGrid (initialGrid samplePrepared clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prep_clock)
open Dispatch.Coordinate.Inline (Valid)
open HaarFinalParam (cut power)
open PulseCompact.Program.Expanded (Represents)
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type ν} {L' J' D' : ℕ} {a' A' C' : ℝ}

open PulseSparseSample (overallError)
open HaarDynamics (chosen_regime chosen_nonzero chosen_count)

open PulseGrid (quality quality_pos traceTimes traceLabels traceTimes_bound orbit_reference)
open PaddedPhysical (countPower smallPower orbit orbit_norm SetZero schedule_budget)

open PaddedPhysical (orbit_end blockHamiltonian)
open PulseGrid (circuit_append circuit_idle)

open PaddedPhysical (repetitions)

open HaarTail (guardedBlock groupProduct groupedPulse_good)
open PulseSlot.Variable.Flex (size_pos)
open PulseCompact (defect groupCost)
variable {t₀ δ₀ : ℝ}

namespace Wide
set_option maxHeartbeats 1500000
theorem promise_physical

    (hk : 0 < k) (hm : k ≤ m) (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (hb : 2 ≤ b) (hq : 0 < q₀) (hA : 0 < A') (ha : 2 ≤ a') (hL : 1 ≤ C')
    (hu : 7*((A'+2+4*a'+2)/Real.log 2+4) ≤ C')
    (he : (b:ℝ) ≤ Real.exp (a'*C')) (hq' : (q₀:ℝ) ≤ Real.exp (a'*C'))
    (dual : Bool) (y : PulseChoice) (hu' : |t₀| ≤ 1)
    (v : HaarPulse.Pulse.W l l₁ (2^p) 1)
    (hv : Promise l l₁ (show 2*1 ≤ b from hb) (chosen 1 ⟨p,rfl⟩ dual y)
      q₀ (Deploy.fractionAt (Arithmetic.digits A' a' C')) t₀ v)
    (P : Circuit (gridBits 1 1 (2*Arithmetic.digits A' a' C')))
    (C : Circuit (2*Arithmetic.digits A' a' C'+a))
    (hP : Gaussian (Arithmetic.digits A' a' C') P)
    (hC : calibrated (Arithmetic.digits A' a' C') a C) :
    let d := Arithmetic.digits A' a' C'
    let U := direct k p q₀ d a y C hb (hk.trans_le hm)
    let E := store m b q₀ (Deploy.wires hb d) a P C (Fine.fill (header dual y (clockWord (ticks d) t₀))) f g
    let w := ((chosen 1 ⟨p,rfl⟩ dual y).groupH l l₁).U t₀ v
    let x := readWave P y v
    let z := readWave P y w
    let ρ := 2 * tail (m-k) x + ‖v‖ * chargePrice m p d A' C'
    ‖run U (E x) - E z‖ ≤ ρ ∧ ‖run (dagger U) (E z) - E x‖ ≤ ρ := by
  intro d U E w x z ρ
  rw [backward,and_self]
  have hr := Nat.sub_add_cancel hm
  have hs := promise_square hk hm f g hb hq hA ha hL hu he hq' (Deploy.room hb d)
    (Deploy.table hb d) (direct_valid hb d) dual y hu' v hv P C hP hC (le_of_eq hr)
  dsimp only at hs
  rw [hr,storage_clean] at hs
  have he : ‖run U (E (PulseSparseBridge.project (m-k) x)) - E z‖ ≤
      tail (m-k) x + ‖v‖ * chargePrice m p d A' C' := by
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (chargePrice_nonneg m p d A' C')))).mp
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hs
  rw [← dist_eq_norm]
  refine (dist_triangle _ (run U (E (PulseSparseBridge.project (m-k) x))) _).trans ?_
  rw [dist_eq_norm,dist_eq_norm]
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact (add_le_add (storage_loss _ _ _ _ _ _ _ _ _ _ _ x) he).trans_eq
    (by unfold ρ; ring)
end Wide

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Pulse Slot Sparse Cap Seed Time Dense
section

/-! Algorithm 7.1 with a real retained time and external references
in the dense regime. Different reference labels need not have distinct time codes. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model OriginalAlphabet OriginalAlphabet.Retained
open BitCircuit (code)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open scoped Classical Real
variable {k l s d p w K L : ℕ} {A C a x y : ℝ}

open ActiveKeys (Clocks Stamp)
open OriginalAlphabet.ClockLift
open Vacua (precisionFactor)
open DigitalPulse.Edge.Directory.Connect.Clock.Wave (calibrated)
open scoped InnerProductSpace
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
  Fan.Request.slots Fan.Request.depth Fan.Request.exponent Rack.groupBits Rack.localBits
  ActiveKeys.encoded ActiveKeys.fresh seedStart SparseFees.sparseStamp ActiveKeys.stamps
variable {z j : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {I : Type*}

attribute [local irreducible] sparseExtent sparsePort sparseWidth sparseData SparseFees.machine
  SparseFees.labels sparseBundle ActiveKeys.machine ActiveKeys.extent
  ActiveKeys.bundle Commands.size
universe u

theorem dense_real_reference (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader (A+1) (precisionFactor a) a dual) (z : ℕ)
    (hQ : Tape.Runs (A+1) (precisionFactor a) a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hz : ∀ c, 2 ≤ c → calibrated c (T c) (Z c))
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : Vacua.threshold (A+1) a ≤ Fan.Request.level z)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd₁ : 1 ≤ Fan.Request.dim z)
    (hs : 2^Fan.Request.exponent z ≤ Fan.Request.limit z)
    : timedAccuracy.{u} (q:=requestedClock A a z)
        (p:=Rack.groupBits z) (w:=Rack.localBits z) (K:=Fan.Request.limit z)
        (s:=ActiveKeys.dimension z) (d:=Fan.Request.dim z) A (Fan.Request.level z) dual
        (ActiveKeys.Within (A:=A+1) (C:=precisionFactor a) (z:=z) (j:=ActiveKeys.dimension z))
        (ActiveKeys.padded_assembly (A+1) a dual T z le_rfl) (ActiveKeys.machine (A+1) (precisionFactor a) a dual ha₀ T Z Q ActiveKeys.dimension z) := by
  intro R Y v hy hn hlen
  have h₀ : 240 ≤ Fan.Request.level z := (Vacua.ready (A+1) a _ hL).1.1
  have hsize : ActiveKeys.dimension z = 2^Fan.Request.exponent z := ActiveKeys.dimension_eq z
  obtain ⟨h₁,h₂,h₃⟩ := requestClock_room ha₀ ha h₀ hd hd₁ hsize
  have hp := requestClock_precision (A+1) (precisionFactor a) h₀
  have hb := denseBundle_distance (j:=ActiveKeys.dimension z) (A+1) (precisionFactor a) a dual (Vacua.Print.memory a) z
      (Vacua.Print.extra (A+1) a T z) le_rfl (Vacua.has_room z)
  refine paddedReference (n:=ActiveKeys.machineWidth (A+1) (precisionFactor a) a dual T z) (p:=Rack.groupBits z) (w:=Rack.localBits z) (K:=Fan.Request.limit z) A dual h₀ h₁ hd₁ h₂ h₃ hp
    (ActiveKeys.padded_assembly (A+1) a dual T z (le_refl (ActiveKeys.dimension z)))
    (ActiveKeys.machine (A+1) (precisionFactor a) a dual ha₀ T Z Q ActiveKeys.dimension z) hb Y v hy hn ?_
  intro i ht
  have he := ActiveKeys.padded_machine_bound (Z₀:=Z) (A+1) a dual ha₀ Q ActiveKeys.dimension z
    hQ hz (by linarith) ha hL hd hd₁ hs le_rfl (v i) (hlen i) ht
  exact he.1

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Sparse Cap Seed Time Select
section

/-! Binary regime selection and a direct request from physical parameters. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model OriginalAlphabet OriginalAlphabet.Retained
open BitCircuit (code)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open scoped Classical Real
variable {k l s d p w K L : ℕ} {A C a x y : ℝ}

open ActiveKeys (Clocks Stamp)
open OriginalAlphabet.ClockLift
open Vacua (precisionFactor)
open DigitalPulse.Edge.Directory.Connect.Clock.Wave (calibrated)
open scoped InnerProductSpace
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
  Fan.Request.slots Fan.Request.depth Fan.Request.exponent Rack.groupBits Rack.localBits
  ActiveKeys.encoded ActiveKeys.fresh seedStart SparseFees.sparseStamp ActiveKeys.stamps
variable {z j : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {I : Type*}

open Model.Generation (Uniform)
open SmallEraseTM (parameters)
open EffectiveLibraryBits (Fast)
open Digit.Unified (select Generated)
open ActiveKeys (invocations)
open Vacua.Print (volumeRule registerRule gateFee)
open ClockLift.Request (capacity)
open Rack (localBits)
open Series (tariff totalPoly)
open Device (gates)
open SparseFees (box)
open Fan.Request (level limit dim exponent)
variable {dual : Bool} {P X E S B D : Polynomial ℕ}

variable {W U : ℕ → ℕ} {F : ∀ z, Circuit (W z)} {H : ∀ z, Circuit (U z)}

def timedSelect (F : ∀ z, Circuit (W z)) (H : ∀ z, Circuit (U z)) (z : ℕ) :
    Σ n, Circuit n := select (sparseMark z) (F z) (H z)

theorem timedSelect_sparse (F : ∀ z, Circuit (W z)) (H : ∀ z, Circuit (U z))
    (hs : Fan.Request.limit z < 2 ^ Fan.Request.exponent z) :
    timedSelect F H z = ⟨_,F z⟩ := by
  rw [timedSelect,sparseMark,decide_eq_true hs]
  rfl

theorem timedSelect_dense (F : ∀ z, Circuit (W z)) (H : ∀ z, Circuit (U z))
    (hs : 2 ^ Fan.Request.exponent z ≤ Fan.Request.limit z) :
    timedSelect F H z = ⟨_,H z⟩ := by
  rw [timedSelect,sparseMark,decide_eq_false (not_lt.mpr hs)]
  rfl

theorem timedSelect_generated (hw : Fast W) (hu : Fast U)
    (hf : Uniform parameters W F) (hh : Uniform parameters U H) :
    Generated (timedSelect F H) := by
  have h := Digit.Unified.select_uniform sparseMark_fast hw hu hf hh
  exact ⟨Digit.Unified.select_fast sparseMark_fast hw hu F H,h,TMAdjoint.uniform_dagger h⟩

def timedRequest (L K d : ℕ) :=
  Fan.Request.ask (0,0,L,d,0) (K-1) 0

theorem timedRequest_fast {L K d : ℕ → ℕ} (hl : Fast L) (hk : Fast K) (hd : Fast d) :
    Fast (fun z => timedRequest (L z) (K z) (d z)) :=
  ask_fast ((EffectiveLibraryBits.fast_const 0).pair ((EffectiveLibraryBits.fast_const 0).pair
    (hl.pair (hd.pair (EffectiveLibraryBits.fast_const 0)))))
    (RawShuffle.difference hk (EffectiveLibraryBits.fast_const 1)) (EffectiveLibraryBits.fast_const 0)

theorem timedRequest_unpack (hl : 1 ≤ L) (hk : 1 ≤ K) (d : ℕ) :
    let z := timedRequest L K d
    Fan.Request.level z = L ∧ Fan.Request.limit z = K ∧ Fan.Request.dim z = d ∧
    (Fan.Request.input z).1 = 0 ∧ (Fan.Request.input z).2.1 = 0 ∧
    Fan.Request.exponent z = HaarFinalParam.bits L countPower d := by
  intro z
  obtain ⟨he,hu,_⟩ := Fan.Request.asked (0,0,L,d,0) (K-1) 0
  have hl' : Fan.Request.level z = L := by
    unfold z Fan.Request.level timedRequest
    rw [he,Tape.level hl]
  have hd' : Fan.Request.dim z = d := by
    unfold z Fan.Request.dim timedRequest
    rw [he]
  refine ⟨hl',hu.trans (Nat.sub_add_cancel hk),hd',?_,?_,?_⟩
  · exact congrArg Prod.fst he
  · exact congrArg (fun x => x.2.1) he
  · unfold Fan.Request.exponent
    rw [hl',hd']

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Sparse Cap Seed Time Wide
section

/-! Algorithm 7.1 with a real retained time and external references
in the sparse regime. Different reference labels need not have distinct time codes. -/
set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model OriginalAlphabet OriginalAlphabet.Retained
open BitCircuit (code)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open scoped Classical Real
variable {k l s d p w K L : ℕ} {A C a x y : ℝ}

open ActiveKeys (Clocks Stamp)
open OriginalAlphabet.ClockLift
open Vacua (precisionFactor)
open DigitalPulse.Edge.Directory.Connect.Clock.Wave (calibrated)
open scoped InnerProductSpace
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
  Fan.Request.slots Fan.Request.depth Fan.Request.exponent Rack.groupBits Rack.localBits
  ActiveKeys.encoded ActiveKeys.fresh seedStart SparseFees.sparseStamp ActiveKeys.stamps
variable {z j : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {I : Type*}

attribute [local irreducible] sparseExtent sparsePort sparseWidth sparseData SparseFees.machine
  SparseFees.labels sparseBundle ActiveKeys.machine ActiveKeys.padded_assembly ActiveKeys.extent
  ActiveKeys.bundle Commands.size
universe u

theorem wide_real_reference (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader (A+1) (precisionFactor a) a dual) (z : ℕ)
    (hQ : Tape.Runs (A+1) (precisionFactor a) a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hz : ∀ c, 2 ≤ c → calibrated c (T c) (Z c))
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : Vacua.threshold (A+1) a ≤ Fan.Request.level z)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd₁ : 1 ≤ Fan.Request.dim z)
    (hs : Fan.Request.limit z < 2^Fan.Request.exponent z)
    : timedAccuracy.{u} (q:=requestedClock A a z)
        (p:=Fan.Request.exponent z) (w:=0) (K:=Fan.Request.limit z)
        (s:=sparseDim z) (d:=Fan.Request.dim z) A (Fan.Request.level z) dual (fun _ => True)
        (sparseBundle (A+1) (precisionFactor a) a dual T z le_rfl (sparseDim_room hs)) (SparseFees.machine (A+1) (precisionFactor a) a dual ha₀ T Z Q sparseDim z) := by
  intro R Y v hy hn _
  have h₀ : 240 ≤ Fan.Request.level z := (Vacua.ready (A+1) a _ hL).1.1
  have hsize : sparseDim z = 2^Fan.Request.exponent z := by simp only [sparseDim,pow_zero,mul_one]
  obtain ⟨h₁,h₂,h₃⟩ := requestClock_room ha₀ ha h₀ hd hd₁ hsize
  have hp := requestClock_precision (A+1) (precisionFactor a) h₀
  have hb := sparseBundle_distance (j:=sparseDim z) (A+1) (precisionFactor a) a dual T z le_rfl
      (sparseDim_room hs) (sparseFits_of_limit hs _)
  refine paddedReference (n:=SparseFees.machineWidth (A+1) (precisionFactor a) a dual T z) (p:=Fan.Request.exponent z) (w:=0) (K:=Fan.Request.limit z) A dual h₀ h₁ hd₁ h₂ h₃ hp
    (sparseBundle (A+1) (precisionFactor a) a dual T z (le_refl (sparseDim z)) (sparseDim_room hs))
    (SparseFees.machine (A+1) (precisionFactor a) a dual ha₀ T Z Q sparseDim z) hb Y v hy hn ?_
  intro i ht
  have he := Digit.Book.wide_machine_bound (Z:=Z) (A+1) a dual ha₀ Q sparseDim z
    hQ hz (by linarith) ha hL hd hd₁ hs le_rfl (v i) ht
  exact he.1

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Bank Join Unit
section

/-! Apply the uniformly generated bank at every length on the common script.
The retained control acts on a block only after obtaining its own paid ticket. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLength
open Model QuerySegmentsSession QuerySegmentsBank QueryPulseThreshold
open QueryPhysical (Library)
open PhaseLogCalls (Inside Query)
open PhaseLogResult (program)
open PhaseLogRetained (scale)
open PulseSlot.Variable.Physical.Digit.Unified
variable {M d w D t L r n p : ℕ} {a h : ℝ} {lib : Library} {G R : Polynomial ℕ}
    {V : ℕ → Σ n, Circuit n}

def SectorBills (lib : Library) (M d w D L r t : ℕ) (a h : ℝ) (G : ℕ)
    (l : List Query) [Nonempty (Fin d)] : Prop :=
  ∀ k : Fin (M+1), 0 < k.val →
    InteractionLayerPrice.Paid lib (fun x : UnitInput M d w => small k.val (encoded 1 (extend x.val) k))
      (fun x => small k.val (applied (l.map (scale (-h))) (extend x.val) k))
      (bill M L r t a l) (bill M L r t a l) (InteractionLayerPrice.peak M D G)
      (l.length * Real.exp (-(a+4)*L))

theorem ready_sectors [Nonempty (Fin d)] (ha : 0 ≤ a)
    (hl : threshold (a+4+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r) (hd : 0 < d) (hdD : d ≤ D)
    (hs : Certified lib V a r growthRate L M D G R)
    (ht : 2 ≤ t) (hG : G.eval L ≤ L^t) (hi : Inside (-1) (program n p (-1))) :
    ∃ ys : Schedule M d w L r a, Valid D (program n p (-1)) ys ∧
      (Paid D t (program n p (-1)) ys →
        SectorBills lib M d w D L r t a h (G.eval L) (program n p (-1))) := by
  by_cases hm : 0 < M
  · have hb := hs.bank hm (ratio_pos M D) (ratio_room M (hd.trans_le hdD)) hd hdD
    unfold SectorBills
    exact charged_sectors (w:=w) (n:=n) (p:=p) (h:=h) (t:=t) ha hl hM hMD hw hD hh hb
      (PulseSlot.Variable.Physical.Digit.charge a r L) ht hG hi
  refine ⟨fun _ _ => [],?_,?_⟩
  · intro k hk
    omega
  · intro _ k hk
    omega

theorem ready_change [Nonempty (Fin d)] {l : List Query} (hd : 2 ≤ d)
    (hl : 4 ≤ L) (hM : (M:ℝ) ≤ Real.exp L) (hdD : d ≤ D)
    (hcount : l.length ≤ L^3)
    (hs : Certified lib V a r growthRate L M D G R)
    (hu : SectorBills lib M d w D L r t a h (G.eval L) l)
    (he : Close (result (M:=M) (w:=w) (d:=d) (by omega) (l.map (scale (-h))))
      (basis (by omega) (Real.exp (-Real.pi*h))) 0 (Real.exp (-(a+1)*L))) :
    AppendPort.Change M d w (by omega) (Real.exp (-Real.pi*h))
      (directPrice M d (bill M L r t a l + bill M L r t a l * (ratio M D ^ 3 * R.eval L)))
      (Real.exp (-a*L)) := by
  have hp := hs.priced _ (ratio_pos M D) (ratio_room M (by omega : 0 < D))
  unfold SectorBills at hu
  apply RectEncoder.weaken (direct hd _ (by positivity)
    (fun k hk => QueryPhysical.both ((hu k hk).close hp)) he) le_rfl
  exact aggregate_error hl hM hcount a

end FourierSchur.InteractionLayerLength

end
end
