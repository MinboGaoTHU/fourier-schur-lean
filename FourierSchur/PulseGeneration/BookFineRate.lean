import FourierSchur.PulseGeneration.BookFineColumn
import FourierSchur.PulseCircuits.SparseCapSeedTimeRequest
import FourierSchur.Gaussian.RowCircuit

-- Digital Pulse Edge TM Book Fine Rate
section

/-! The Gaussian preparation loss fits within the same exponential budget as the digital pulse at the chosen grid depth. -/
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

theorem prep_charge (hA : 0 < A') (ha : 2 ≤ a') (hL : 1 ≤ C') :
    20 * prepError (Arithmetic.digits A' a' C') 1 1 ≤ Real.exp (-A'*C') := by
  let d := Arithmetic.digits A' a' C'
  have h := PulseGrid.spacing_bits d
  rw [div_eq_mul_inv] at h
  have hr := (Arithmetic.bits_control hA ha hL).2.2
  have ht : 1200 ≤ Real.exp ((2+4*a'+2)*C') := by
    have h₀ : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    have h₁ : (1200:ℝ) ≤ 2^12 := by norm_num
    refine h₁.trans ((pow_le_pow_left₀ (by norm_num) h₀ _).trans ?_)
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    have he : (12:ℝ) ≤ (2+4*a'+2)*C' :=
      le_trans (by linarith : (12:ℝ) ≤ 2+4*a'+2) (le_mul_of_one_le_right (by linarith) hL)
    simpa using he
  calc
    _ ≤ 1200 * ((2:ℝ)^d)⁻¹ := by
      unfold prepError
      rw [PulseGrid.axes]
      norm_num
      unfold d at h ⊢
      linarith only [h]
    _ ≤ Real.exp ((2+4*a'+2)*C') * Real.exp (-(A'+2+4*a'+2)*C') :=
      mul_le_mul ht hr (by positivity) (Real.exp_pos _).le
    _ = Real.exp (-A'*C') := by rw [← Real.exp_add]; congr 1; ring

theorem charge_exp (hA : 0 < A') (ha : 2 ≤ a') (hL : 1 ≤ C')
    (hg : ((2^p:ℕ):ℝ) ≤ Real.exp (a'*C')) (hm : (m:ℝ) ≤ Real.exp (a'*C')) :
    chargePrice m p (Arithmetic.digits A' a' C') A' C' ≤ Real.exp (-(A'-a'-1)*C') := by
  have h₁ := mul_le_mul_of_nonneg_right hg (Real.exp_pos (-A'*C')).le
  have h₂ := mul_le_mul_of_nonneg_left (prep_charge hA ha hL) (Nat.cast_nonneg (α:=ℝ) m)
  have h₃ := mul_le_mul_of_nonneg_right hm (Real.exp_pos (-A'*C')).le
  have ht : 2 ≤ Real.exp C' := by linarith only [hL,Real.add_one_le_exp C']
  calc
    _ ≤ 2 * (Real.exp (a'*C') * Real.exp (-A'*C')) := by
      unfold chargePrice
      linarith only [h₁,h₂,h₃]
    _ ≤ Real.exp C' * (Real.exp (a'*C') * Real.exp (-A'*C')) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
end Wide

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Pulse Slot Sparse Cap Seed Time Issue
section

/-! Both regimes share one loader, one signed precision and one binary selector. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 12000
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
attribute [local irreducible] sparseExtent sparsePort sparseWidth sparseData SparseFees.machine
  SparseFees.labels sparseBundle ActiveKeys.machine ActiveKeys.padded_assembly ActiveKeys.extent
  ActiveKeys.bundle Commands.size ActiveKeys.Receipt SparseFees.Report
universe u

theorem timedProgram_issue (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (ht : Fast T) (hg : Uniform parameters _ Z)
    (hZ : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → calibrated c (T c) (Z c)) :
    ∃ (V : ℕ → Σ n, Circuit n) (X E S B D : Polynomial ℕ),
      timedProgram.{u} A a dual T P V X E S B D := by
  have hA' : 0 < A+1 := by linarith
  obtain ⟨Q,X,E,S,B,D,hq,hw,hr,hh⟩ :=
    SparseFees.machine_certificate (A+1) (precisionFactor a) dual ha₀ hA' ha ht hg hZ
  obtain ⟨hs,_,h⟩ := hh sparseDim SparseFees.sparse_dimension_fast
  obtain ⟨hu,hf,_⟩ := ActiveKeys.machine_uniform ha₀ ht hg hq ActiveKeys.dimension_fast
  let V₁ := SparseFees.machine (A+1) (precisionFactor a) a dual ha₀ T Z Q sparseDim
  let V₂ := ActiveKeys.machine (A+1) (precisionFactor a) a dual ha₀ T Z Q ActiveKeys.dimension
  refine ⟨timedSelect V₁ V₂,X,E,S,B,D,timedSelect_generated hw hu hs hf,?_⟩
  intro z hL hd hk hl hD hK
  have hQ := hr z hL hd
  have h₀ := (ActiveKeys.machine_ready hL).1
  constructor
  · intro hw'
    refine ⟨V₁ z,timedSelect_sparse V₁ V₂ hw',?_,?_⟩
    · exact h z hL hd hk hl hD hK hw'
    · exact wide_real_reference (Z:=Z) A a dual ha₀ Q z hQ hz hA ha h₀ hD hd hw'
  · exact denseOutput.issue ha₀ Z Q (fun hd' => timedSelect_dense V₁ V₂ hd')
      (timedDenseOutput (P:=P) (Z:=Z) A a dual ha₀ Q z hA ha hL hd hD hK hk hl hQ hZ hz)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Digital Pulse Edge TM Book Fine Coordinates
section

/-! Fix the mathematical oscillator coordinates for the sparse representation. The choice plays no part in generating physical gates. -/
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

theorem depth_ge (hA : 0 < A') (ha : 2 ≤ a') (hL : 1 ≤ C') : 2 ≤ Arithmetic.digits A' a' C' := by
  have he : 2 < Real.exp (a'*C') := by
    have hn : 2 ≤ a'*C' := ha.trans (le_mul_of_one_le_right (by linarith only [ha]) hL)
    linarith only [hn,Real.add_one_le_exp (a'*C')]
  obtain ⟨hd,hd',_⟩ := Arithmetic.bits_control hA ha hL
  by_contra! hh
  rw [show Arithmetic.digits A' a' C' = 1 by omega,pow_one] at hd'
  exact (not_lt.mpr hd') he

def coordinate (d : ℕ) : Circuit (gridBits 1 1 (2*d)) :=
  if h : 2 ≤ d then Classical.choose (PulseSparseBridge.gaussian h) else []

theorem coordinate_ok (hd : 2 ≤ d) : Gaussian d (coordinate d) := by
  rw [coordinate,dif_pos hd]
  exact Classical.choose_spec (PulseSparseBridge.gaussian hd)

theorem paid (hA : 0 < A') (ha : 2 ≤ a') (hL : 1 ≤ C')
    (hg : ((2^p:ℕ):ℝ) ≤ Real.exp (a'*C')) (hm : (m:ℝ) ≤ Real.exp (a'*C')) :
    chargePrice m p (Arithmetic.digits (A'+a'+1) a' C') (A'+a'+1) C' ≤ Real.exp (-A'*C') := by
  have h : 0 < A'+a'+1 := by linarith
  exact (charge_exp h ha hL hg hm).trans_eq (by congr 2; ring)

end Wide

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Pulse Slot Sparse Cap Seed Time Goal
section

/-! Algorithm 7.1, for arbitrary real retained times and arbitrary reference
dimension. The Gaussian preparation is generated jointly with its workspace.
The gate string selected on the binary request carries both cost and error. -/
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
attribute [local irreducible] sparseExtent sparsePort sparseWidth sparseData SparseFees.machine
  SparseFees.labels sparseBundle ActiveKeys.machine ActiveKeys.padded_assembly ActiveKeys.extent
  ActiveKeys.bundle Commands.size ActiveKeys.Receipt SparseFees.Report
universe u

theorem algorithm7_1 (A a : ℝ) (dual : Bool) (hA : 0 < A) :
    ∃ (b : ℝ) (T : ℕ → ℕ) (V : ℕ → Σ n, Circuit n)
      (P X E S B D : Polynomial ℕ) (L₀ : ℕ),
      a ≤ b ∧ Fast T ∧ timedProgram.{u} A b dual T P V X E S B D ∧
      (∀ (L K d : ℕ → ℕ), Fast L → Fast K → Fast d →
        Generated (fun z => V (timedRequest (L z) (K z) (d z)))) ∧
      ∀ L K d : ℕ, L₀ ≤ L → 1 ≤ K → 1 ≤ d →
        (d:ℝ) ≤ Real.exp (a*L) → (K:ℝ) ≤ Real.exp (a*L) →
        let z := timedRequest L K d
        Fan.Request.level z = L ∧ Fan.Request.limit z = K ∧ Fan.Request.dim z = d ∧
        Fan.Request.exponent z = HaarFinalParam.bits L countPower d ∧
        wideOutput.{u} A b dual T X E S B D z (V z) ∧ denseOutput.{u} A b dual T P z (V z) := by
  let b := max a (power countPower:ℝ)
  have hab : a ≤ b := le_max_left _ _
  have hb : (power countPower:ℝ) ≤ b := le_max_right _ _
  have hb₀ : 0 ≤ b := (Nat.cast_nonneg _).trans hb
  obtain ⟨T,P,Z,ht,hg,_,hz⟩ := DiscreteGaussianSpec.gaussian
  obtain ⟨V,X,E,S,B,D,hv⟩ := timedProgram_issue.{u} A b dual hb₀ hA hb ht hg
    (P:=P) (fun c hc => (hz c hc).1) (fun c hc => (hz c hc).2)
  refine ⟨b,T,V,P,X,E,S,B,D,ActiveKeys.machineThreshold (A+1) b,hab,ht,hv,?_,?_⟩
  · intro L K d hl hk hd
    exact timedRequest_generated hv.1 hl hk hd
  intro L K d hL hk hd hD hK z
  have hl : 1 ≤ L := le_trans (by decide : 1 ≤ 240) (ActiveKeys.machine_ready hL).2.1
  obtain ⟨hl',hk',hd',_,_,he⟩ := timedRequest_unpack hl hk d
  have hle := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg L))
  exact ⟨hl',hk',hd',he,timedProgram_apply hv hL hk hd (hD.trans hle) (hK.trans hle)⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Digital Pulse Edge TM Book Fine Device
section

/-! The complete sparse physical pulse with the fixed signed Gaussian and controlled tensor-power compilers. -/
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

open DiscreteGaussianSpec (prepare_both)
open DiscreteGaussianGrowth (aux aux_fast)

def deviceWidth (m k p q d : ℕ) (hb : 2 ≤ b) :=
  total 2 m k p b q d (aux d) (Deploy.wires hb d)

def device (k p q d : ℕ) (y : PulseChoice) (hb : 2 ≤ b) (hm : 1 ≤ m) :
    Circuit (deviceWidth m k p q d hb) :=
  direct k p q d (aux d) y (DiscreteGaussianSpec.prepare d) hb hm

theorem ready (hd : 2 ≤ d) : calibrated d (aux d) (DiscreteGaussianSpec.prepare d) :=
  (prepare_both d hd).2.1

variable {B₁ Q₁ : ℕ → ℕ} {Y₁ : ℕ → PulseChoice}
variable (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast B₁) (hq : Fast Q₁) (hc : Fast C)
variable (hm₁ : ∀ z, 1 ≤ M z) (hq₁ : ∀ z, 1 ≤ Q₁ z) (hc₀ : ∀ z, 0 < C z)
variable (hy : Fast (fun z => (Y₁ z).1)) (hv : Fast (fun z => (Y₁ z).2.1))
variable (hr : Fast (fun z => (Y₁ z).2.2.1)) (hk₁ : ∀ z, 0 < K z)
include hm hk hp hb hq hc hm₁ hq₁ hc₀ hy hv hr hk₁

theorem generated (hb₁ : ∀ z, 2 ≤ B₁ z) :
    let W₁ := fun z => deviceWidth (M z) (K z) (P z) (Q₁ z) (C z) (hb₁ z)
    let V₁ := fun z => device (K z) (P z) (Q₁ z) (C z) (Y₁ z) (hb₁ z) (hm₁ z)
    Fast W₁ ∧ Uniform parameters W₁ V₁ ∧ Uniform parameters W₁ (fun z => dagger (V₁ z)) := by
  have hC := SmallUniform.uniform_reindex DiscreteGaussianSpec.generated.1 hc
  exact direct_uniform (Y₁:=Y₁) hm hk hp hb hq hc hm₁ hq₁ (aux_fast.comp hc) hc₀ hC hy hv hr hk₁ hb₁

end Wide
end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fine Code
section

/-! One binary decoder and gate printer for all dimensions, capacities, grid depths, choices and repetition counts. -/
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
set_option maxHeartbeats 260000

open DiscreteGaussianSpec (prepare_both)
open DiscreteGaussianGrowth (aux aux_fast)

namespace Binary

abbrev Input := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × PulseChoice

def key (x : Input) :=
  let a := Nat.pair x.1.1 x.1.2
  let b := Nat.pair x.2.1.1 x.2.1.2
  let c := Nat.pair x.2.2.1.1 x.2.2.1.2
  let y := x.2.2.2
  let f := Nat.pair y.1.toNat y.2.1.toNat
  let g := Nat.pair y.2.2.1.toNat y.2.2.2.toNat
  Nat.pair (Nat.pair a b) (Nat.pair c (Nat.pair f g))

def parse (z : ℕ) : Input :=
  let a := z.unpair.1.unpair.1.unpair
  let b := z.unpair.1.unpair.2.unpair
  let c := z.unpair.2.unpair.1.unpair
  let f := z.unpair.2.unpair.2.unpair.1.unpair
  let g := z.unpair.2.unpair.2.unpair.2.unpair
  (a,b,c,decide (f.1=1),decide (f.2=1),decide (g.1=1),decide (g.2=1))

theorem decode (x : Input) : parse (key x) = x := by
  rcases x with ⟨a,b,c,e,d,r,s⟩
  simp only [parse,key,Nat.unpair_pair,Prod.mk.eta]
  cases e <;> cases d <;> cases r <;> cases s <;> simp

theorem parse_fast : Fast parse := by
  have hl := TMPair.unpair.comp TMPair.unpair.fst
  have hr := TMPair.unpair.comp TMPair.unpair.snd
  have hf := TMPair.unpair.comp hr.snd
  have hu := TMPair.unpair.comp hf.fst
  have hv := TMPair.unpair.comp hf.snd
  have hp := (TMPair.unpair.comp hl.fst).pair ((TMPair.unpair.comp hl.snd).pair
    ((TMPair.unpair.comp hr.fst).pair ((nat_eq.comp (hu.fst.pair (fast_const 1))).pair
      ((nat_eq.comp (hu.snd.pair (fast_const 1))).pair
      ((nat_eq.comp (hv.fst.pair (fast_const 1))).pair (nat_eq.comp (hv.snd.pair (fast_const 1))))))))
  exact hp

def size (x : Input) :=
  deviceWidth (x.1.1+1) (x.1.2+1) x.2.1.1 (x.2.2.1.1+1) (x.2.2.1.2+2)
    (Nat.le_add_left 2 x.2.1.2)

def program (x : Input) : Circuit (size x) :=
  device (x.1.2+1) x.2.1.1 (x.2.2.1.1+1) (x.2.2.1.2+2) x.2.2.2
    (Nat.le_add_left 2 x.2.1.2) (Nat.le_add_left 1 x.1.1)

theorem printed :
    Fast (fun z => size (parse z)) ∧
    Uniform parameters _ (fun z => program (parse z)) ∧
    Uniform parameters _ (fun z => dagger (program (parse z))) := by
  have h := parse_fast
  have ht := h.snd.snd.snd
  exact generated (Y₁:=fun z => (parse z).2.2.2) (fadd h.fst.fst (fast_const 1))
    (fadd h.fst.snd (fast_const 1)) h.snd.fst.fst (fadd h.snd.fst.snd (fast_const 2))
    (fadd h.snd.snd.fst.fst (fast_const 1)) (fadd h.snd.snd.fst.snd (fast_const 2))
    (fun _ => Nat.le_add_left _ _) (fun _ => Nat.le_add_left _ _) (fun _ => Nat.succ_pos _)
    ht.fst ht.snd.fst ht.snd.snd.fst (fun _ => Nat.succ_pos _) (fun _ => Nat.le_add_left _ _)
end Binary
end Wide
end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fine Encoded
section

/-! The binary key for a valid parameter tuple decodes to the exact physical circuit, with no hidden basis or time oracle. -/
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

open DiscreteGaussianSpec (prepare_both)
open DiscreteGaussianGrowth (aux aux_fast)

namespace Binary

def request (m k p b q d : ℕ) (y : PulseChoice) : Input :=
  ((m-1,k-1),(p,b-2),(q-1,d-2),y)

def index (m k p b q d : ℕ) (y : PulseChoice) := key (request m k p b q d y)

theorem issued (hm : 1 ≤ m) (hk : 1 ≤ k) (hb : 2 ≤ b) (hq : 1 ≤ q₀)
    (hd : 2 ≤ d) (p : ℕ) (y : PulseChoice) :
    let z := index m k p b q₀ d y
    size (parse z) = deviceWidth m k p q₀ d hb ∧
      HEq (program (parse z)) (device k p q₀ d y hb hm) := by
  obtain ⟨m',hm'⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨k',hk'⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨b',hb'⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨q',hq'⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨d',hd'⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm] at hm' hk' hb' hq' hd'
  subst m k b q₀ d
  dsimp only [index]
  rw [decode]
  simp only [request,Nat.add_sub_cancel]
  exact ⟨rfl,HEq.rfl⟩
end Binary
end Wide
end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end
