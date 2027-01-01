import FourierSchur.PulseGeneration.BookPulseStep
import FourierSchur.PulseCircuits.VacuaSparseWrap
import FourierSchur.PulseCircuits.WireSparseAddress
import FourierSchur.AlphabetCircuits.ActiveKeysPaidLeft

-- Digital Pulse Edge TM Book Series Quadrature
section

/-! A time-ordered list preserves the incoming and outgoing tail in the squared error recurrence. -/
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

theorem sequence_squared {n N : ℕ} (U : Fin n → Circuit N) (A : Space N)
    (X : ℕ → Space N) (t e : ℕ → ℝ) (d : ℝ)
    (hd : 0 ≤ d) (ht : ∀ j, 0 ≤ t j) (he : ∀ j < n, 0 ≤ e j)
    (h₀ : ‖A-X 0‖ ^ 2 + t 0 ^ 2 ≤ d ^ 2)
    (hstep : ∀ j : Fin n, ‖run (U j) (X j.val) - X (j.val+1)‖^2 + t (j.val+1)^2 ≤
      (t j.val + e j.val)^2) :
    let W := (List.finRange n).flatMap U
    let L := d + ∑ j ∈ range n, e j
    t n ≤ L ∧ ‖run W A - X n‖ ^ 2 ≤ (n+1:ℝ) * (L^2-t n^2) := by
  induction n with
  | zero =>
    change t 0 ≤ d + ∑ j ∈ range 0, e j ∧ ‖A-X 0‖ ^ 2 ≤
      ((0:ℕ)+1:ℝ)*((d + ∑ j ∈ range 0, e j)^2-t 0^2)
    simp only [Finset.range_zero,Finset.sum_empty,add_zero,Nat.cast_zero,zero_add,one_mul]
    exact ⟨(sq_le_sq₀ (ht _) hd).mp ((le_add_of_nonneg_left (sq_nonneg _)).trans h₀),
      (le_sub_iff_add_le).mpr h₀⟩
  | succ n ih =>
    let W := (List.finRange n).flatMap (fun j => U j.castSucc)
    have hu : (List.finRange (n+1)).flatMap U = W ++ U (Fin.last n) := by
      rw [List.finRange_succ_last,List.flatMap_append,List.flatMap_map]
      simp [W,Function.comp_def]
    have hs := ih (fun j => U j.castSucc) (fun j hj => he j (by omega))
      (fun j => hstep j.castSucc)
    have hq := PulseSparseBridge.budget_step (by positivity : 0 ≤ (n+1:ℝ)) (ht n)
      (he n (by omega)) hs.1 hs.2 (hstep (Fin.last n))
    have hy : ‖run (U (Fin.last n)) (run W A) - X (n+1)‖ ≤
        ‖run W A - X n‖ + ‖run (U (Fin.last n)) (X n) - X (n+1)‖ := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (run (U (Fin.last n)) (X n)) _).trans_eq ?_
      rw [← map_sub,LinearIsometryEquiv.norm_map]
    dsimp only
    rw [hu,run_append,Finset.sum_range_succ,← add_assoc d,Nat.cast_succ]
    exact ⟨hq.1,(pow_le_pow_left₀ (norm_nonneg _) hy 2).trans hq.2⟩

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Series Triangle
section

/-! The first and last encodings are vacuum states. The intermediate times need no exact truncation. -/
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

theorem sequence_error {n N : ℕ} (U : Fin n → Circuit N) (A B : Space N)
    (X : ℕ → Space N) (t e : ℕ → ℝ) (d b : ℝ)
    (hd : 0 ≤ d) (hb : 0 ≤ b) (ht : ∀ j, 0 ≤ t j) (he : ∀ j < n, 0 ≤ e j)
    (h₀ : ‖A-X 0‖ ^ 2 + t 0 ^ 2 ≤ d ^ 2)
    (hstep : ∀ j : Fin n, ‖run (U j) (X j.val) - X (j.val+1)‖^2 + t (j.val+1)^2 ≤
      (t j.val + e j.val)^2)
    (h₁ : ‖B-X n‖ ^ 2 + t n ^ 2 ≤ b ^ 2) :
    ‖run ((List.finRange n).flatMap U) A - B‖ ≤ Real.sqrt (n+1)*(d + ∑ j ∈ range n, e j) + b := by
  obtain ⟨hu,hv⟩ := sequence_squared U A X t e d hd ht he h₀ hstep
  refine (norm_sub_le_norm_sub_add_norm_sub _ (X n) _).trans (add_le_add ?_ ?_)
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ((ht _).trans hu))).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact hv.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity))
  rw [norm_sub_rev]
  exact (sq_le_sq₀ (norm_nonneg _) hb).mp ((le_add_of_nonneg_right (sq_nonneg _)).trans h₁)

def penalty (m c : ℕ) : ℝ := 2 * (m * (10 * prepError c 1 1))

theorem penalty_nonneg (m c : ℕ) : 0 ≤ penalty m c := by
  unfold penalty prepError Grid.spacing
  positivity

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Series Error
section

/-! Cumulative physical error against arbitrary trajectories, for a single printed circuit at every length. -/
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

def loss (k : ℕ) (f : PulseSparsePlace.rowWidth l m B₂ κ τ₁ ≤ M₁)
    (g : PulseSparsePlace.rowWidth l₁ m B₂ κ τ₁ ≤ N) (U : Circuit M₁) (V : Circuit N)
    (P : Circuit (gridBits 1 1 κ)) (dual : Bool) (y : PulseChoice) (s : BitVec (τ₁+2))
    (x w : Vec p l l₁ κ) :=
  digitalError k f g U V P dual y s
    (PulseSparseSample.words (wordGate p l l₁ y) x)
    (PulseSparseSample.words (wordGate p l l₁ y) w)

theorem series_error
    (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c) (hm : k ≤ m) (hn : n*k ≤ m)
    (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (n*span c)) (dual : Bool) (y : ℕ → PulseChoice) (s : ℕ → ℝ)
    (hs : ∀ i < n, PulseCompact.clock c (s i) = s i)
    (hz : ∀ i : Fin n, GridTensorCore.read (Hot.rows n (span c)) z i =
      BitCircuit.code (header dual (y i.val) (clockWord c (s i.val))))
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hC : calibrated c a C)
    (v w : DataState p l l₁) (x : ℕ → Vec p l l₁ (2*c)) :
    let d := padding b c N
    let E := store m b q₀ N a P C z f g
    let U := series k p b q₀ c a y C (hk.trans_le hm) n h T
    let A := reference m k b q₀ c (branch h T)
    let F := refBound hk hm f.le b q₀ c d
    let G := refBound hk hm g.le b q₀ c d
    ‖run U (E (PulseSparseBridge.vacuum (2*c) v)) - E (PulseSparseBridge.vacuum (2*c) w)‖ ≤
      Real.sqrt (n+1)*(‖PulseSparseBridge.vacuum (2*c) v - x 0‖ +
        ∑ j ∈ range n, (loss k F G A A P dual (y j) (clockWord (ticks c) (s j))
          (x j) (x (j+1)) + penalty m c * ‖x j‖)) + ‖PulseSparseBridge.vacuum (2*c) w - x n‖ := by
  intro d E U A F G
  let J := fun i : Fin n => step k p b q₀ c a (y i.val) C (hk.trans_le hm) i h T
  let X := fun j => E (PulseSparseBridge.project (j*k) (x j))
  let t := fun j => tail (j*k) (x j)
  let e := fun j => loss k F G A A P dual (y j) (clockWord (ticks c) (s j))
    (x j) (x (j+1)) + penalty m c * ‖x j‖
  refine sequence_error J _ _ X t e _ _ (norm_nonneg _) (norm_nonneg _) (fun _ => norm_nonneg _)
    (fun j _ => add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (penalty_nonneg _ _) (norm_nonneg _)))
    (distance_vacuum m b q₀ N a P C z f g (x 0) v (show 0*k ≤ m by simp)).le ?_
    (distance_vacuum m b q₀ N a P C z f g (x n) w hn).le
  intro i
  have hr : i.val*k + k ≤ m := (Nat.succ_mul _ _).symm.trans_le
    ((Nat.mul_le_mul_right k i.isLt).trans hn)
  unfold X t e
  rw [Nat.succ_mul i.val k,← add_assoc (tail (i.val*k) (x i.val))]
  exact step_charge hk hb hq hc hm i h T z dual (y i.val) (s i.val) (hs _ i.isLt) (hz i)
    f g P C hP hC (x i.val) (x (i.val+1)) hr

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Series Coherent
section

/-! Coherent multistep bound for arbitrary external reference systems and grouped comparison states. -/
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

open PulseSparseSample (as_norm dominate scale)
theorem sample_contraction (P : Circuit (gridBits 1 1 (2*c)))
    (x : HaarPulse.Pulse.W l l₁ (2^p) 1) :
    ‖PulseSparseSample.sample P l l₁ p false x‖ ≤ ‖x‖ := by
  rw [PulseSparseSample.sample,PulseSparseSample.fromCells,LinearIsometry.norm_map]
  exact PulseGrid.encodeBasis_norm _ _ _

theorem series_coherent
    (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c) (hm : k ≤ m) (hn : n*k ≤ m)
    (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (n*span c)) (dual : Bool) (y : ℕ → PulseChoice) (s : ℕ → ℝ)
    (hs : ∀ i < n, PulseCompact.clock c (s i) = s i)
    (hz : ∀ i : Fin n, GridTensorCore.read (Hot.rows n (span c)) z i =
      BitCircuit.code (header dual (y i.val) (clockWord c (s i.val))))
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hC : calibrated c a C)
    {I : Type ν} {d₁ : ℕ} (v w : I → Fin d₁ → DataState p l l₁)
    (x t : ℕ → I → Fin d₁ → HaarPulse.Pulse.W l l₁ (2^p) 1)
    (ε η : ℝ) (α δ γ β : ℕ → ℝ)
    (hx : ∀ j < n, CoherentBound (fun i q => x j i q) 1)
    (hε : CoherentBound (fun i q => PulseSparseBridge.vacuum (2*c) (v i q) -
      PulseSparseSample.sample P l l₁ p false (x 0 i q)) ε)
    (hη : CoherentBound (fun i q => PulseSparseBridge.vacuum (2*c) (w i q) -
      PulseSparseSample.sample P l l₁ p false (x n i q)) η)
    (hα : ∀ j < n, CoherentBound (fun i q => PulseSparseSample.drift p l l₁ (2*c) (y j) (x j i q)) (α j))
    (hγ : ∀ j < n, CoherentBound (fun i q => PulseSparseSample.wave (2*c) p l l₁ (y j) (t j i q) -
      PulseSparseSample.wave (2*c) p l l₁ (y j) (x (j+1) i q)) (γ j))
    (hβ : ∀ j < n, CoherentBound (fun i q => PulseSparseSample.drift p l l₁ (2*c) (y j)
      (x (j+1) i q)) (β j)) :
    let d := padding b c N
    let E := store m b q₀ N a P C z f g
    let U := series k p b q₀ c a y C (hk.trans_le hm) n h T
    let A := reference m k b q₀ c (branch h T)
    let F := refBound hk hm f.le b q₀ c d
    let G := refBound hk hm g.le b q₀ c d
    (∀ j < n, CoherentBound (fun i q => PulseSparseSample.comparison p k F G A A dual (y j)
      (clockWord (ticks c) (s j)) (x j i q) (t j i q)) (δ j)) →
    CoherentBound (fun i q => ‖run U (E (PulseSparseBridge.vacuum (2*c) (v i q))) -
      E (PulseSparseBridge.vacuum (2*c) (w i q))‖)
      (Real.sqrt (n+1)*(ε + ∑ j ∈ range n, (α j + δ j + γ j + β j + penalty m c)) + η) := by
  intro d E U A F G hδ
  let costs := fun j i q => PulseSparseSample.drift p l l₁ (2*c) (y j) (x j i q) +
    PulseSparseSample.comparison p k F G A A dual (y j) (clockWord (ticks c) (s j)) (x j i q) (t j i q) +
    ‖PulseSparseSample.wave (2*c) p l l₁ (y j) (t j i q) -
      PulseSparseSample.wave (2*c) p l l₁ (y j) (x (j+1) i q)‖ +
    PulseSparseSample.drift p l l₁ (2*c) (y j) (x (j+1) i q) + penalty m c * ‖x j i q‖
  have hb' (j : ℕ) (hj : j < n) : CoherentBound (fun i q => penalty m c * ‖x j i q‖) (penalty m c) := by
    simpa only [mul_one] using PulseSparseSample.scale (as_norm (hx j hj)) (penalty_nonneg m c)
  have hcost := sum_charges n costs (fun j => α j + δ j + γ j + β j + penalty m c)
    (fun j hj => coherent_add (coherent_add (coherent_add (coherent_add (hα j hj) (hδ j hj))
      (as_norm (hγ j hj))) (hβ j hj)) (hb' j hj))
  refine dominate (coherent_add (PulseSparseSample.scale (coherent_add (as_norm hε) hcost)
    (Real.sqrt_nonneg (↑n + 1))) (as_norm hη)) ?_
  intro i q
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine (series_error hk hb hq hc hm hn h T z dual y s hs hz f g P C hP hC (v i q) (w i q)
    (fun j => PulseSparseSample.sample P l l₁ p false (x j i q))).trans ?_
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Real.sqrt_nonneg _)) le_rfl
  apply Finset.sum_le_sum
  intro j _
  exact add_le_add (PulseSparseSample.local_error (by omega : 0 < 2*c) k F G A A P dual (y j)
    (clockWord (ticks c) (s j)) (x j i q) (t j i q) (x (j+1) i q))
    (mul_le_mul_of_nonneg_left (sample_contraction P _) (penalty_nonneg _ _))

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Series Stability
section

/-! The actual continuous evolution has unit coherent norm at every intermediate time. -/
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

theorem intermediate (dual : Bool) (dist : Haar.Design (2^p*1)) (x : I → States l l₁ (2^p) 1)
    (y : ℕ → PulseChoice) (time : ℕ → ℝ) (hx : HasSum (fun i => ‖x i‖^2) 1) (j : ℕ) :
    CoherentBound (fun i z => atStep dual dist x y time j i z) 1 := by
  have hu (i : I) : ∑ z, ‖atStep dual dist x y time j i z‖ ^ 2 = ‖x i‖ ^ 2 := by
    rw [← PulseGrid.rotated_sq dual dist (x i)]
    apply Finset.sum_congr rfl
    intro z _
    rw [atStep,pulseState_z,HaarPulse.Pulse.run_norm,LinearIsometry.norm_map,HaarLoops.initial_norm]
  simp only [CoherentBound,hu]
  exact ⟨hx.summable,by rw [hx.tsum_eq,Real.sqrt_one]⟩

theorem to_vector {n M : ℕ} {δ : ℝ} {v : I → Fin n → Space M}
    (h : CoherentBound (fun i z => ‖v i z‖) δ) : CoherentBound v δ :=
  PulseSparseSample.dominate h (fun _ _ => (Real.norm_of_nonneg (norm_nonneg _)).ge)

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Series Reference
section

/-! A true-time comparison of the full physical list, including Haar averaging and every reference branch. -/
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

set_option maxHeartbeats 1750000 in
theorem against_reference (hk : 0 < k)
    (hg : 2^p = Moments.groupCount k (HaarFinalParam.bits L' J' D'))
    (hr : 1 = Moments.groupSize k (HaarFinalParam.bits L' J' D'))
    (hL : 240 ≤ L') (ha : (power J':ℝ) ≤ a')
    (hl : 80*(a'+1)+1 ≤ L') (hD : (D':ℝ) ≤ Real.exp (a'*L'))
    (hC : 128*(a'+1) ≤ C') (hA : 0 < A') (hA' : Real.exp (A'+1+4*(a'+1)) ≤ L')
    (h : Idle.input (capacity 1 L' J') (clockDepth a' A' L' J') ≤ N)
    (T : Circuit N) (ht : Valid (capacity_two hL J' (r:=1)) (clockDepth a' A' L' J') T
      ((2:ℝ)^clockDepth a' A' L' J')⁻¹)
    (hk' : k < 2^p) (hm : k ≤ m) (hn : n*k ≤ m) (hh : n ≤ HaarFinalParam.cap L' J')
    (z : Bits (n*span (clockDepth a' A' L' J'))) (dual : Bool) (y : ℕ → PulseChoice)
    (time s : ℕ → ℝ) (ht' : ∀ i < n, |time i| ≤ HaarFinalParam.duration L' J')
    (hs : ∀ i < n, Represents (clockDepth a' A' L' J') (s i) (time i))
    (hz : ∀ i : Fin n, GridTensorCore.read (Hot.rows n (span (clockDepth a' A' L' J'))) z i =
      BitCircuit.code (header dual (y i.val) (clockWord (clockDepth a' A' L' J') (s i.val))))
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*clockDepth a' A' L' J')))
    (C : Circuit (2*clockDepth a' A' L' J'+a))
    (hP : Gaussian (clockDepth a' A' L' J') P) (hprep : calibrated (clockDepth a' A' L' J') a C)
    (dist : Haar.Design (2^p*1)) (x w : I → States l l₁ (2^p) 1)
    (hd : letI : NeZero (2^p*1) := chosen_nonzero hg hr
          dist.Good (4*cut L' J') (Real.exp (-(C'*cut L' J'*L'))))
    (hx : HasSum (fun i => ‖x i‖^2) 1) (hw : HasSum (fun i => ‖w i‖^2) 1)
    (η : ℝ) (hη : CoherentBound (fun i u =>
      initialGrid (2*clockDepth a' A' L' J') l l₁ (2^p) 1 false (atStep dual dist x y time n i u) -
      samplePrepared (2*clockDepth a' A' L' J') l l₁ (2^p) 1 false dual dist (w i) u) η) :
    let d := clockDepth a' A' L' J'
    let q := repeats L' (HaarFinalParam.degree J')
    let b := capacity 1 L' J'
    let E := fun (v : States l l₁ (2^p) 1) u =>
      store m b q N a P C z f g (PulseSparseBridge.vacuum (2*d) (rotatedData dual dist v u))
    let U := series k p b q d a y C (hk.trans_le hm) n h T
    let ε := Real.exp (-(A'*L'))
    CoherentBound (fun i u => run U (E (x i) u) - E (w i) u)
      (overallError n ε η (fun _ => (2:ℝ)^p * ε + penalty m d)) := by
  intro d q b E U ε
  have hk₀ : l ≤ 2^p*1*1 := by simpa using f.le.trans hk'.le
  have hl₀ : l₁ ≤ 2^p*1*1 := by simpa using g.le.trans hk'.le
  let v := atStep dual dist x y time
  let t := fun j i u => grouped p l l₁ L' J' dual (y j) (time j) (v j i u)
  have hs' := prep_clock hL ha hA hD hg hr
  have dr (j : ℕ) (hj : j ≤ n) (q : PulseChoice) :=
    prefix_drift (h:=j) hg hr dual dist x y time hL ha hD (hj.trans hh) hk₀ hl₀ hx
      (fun i hi => ht' i (hi.trans_le hj)) q hA
  have hq : 0 < q := repeats_pos (by exact_mod_cast (by omega : 1 ≤ L') : (1:ℝ) ≤ L') _
  have hc : 0 < d := Nat.lt_of_lt_of_le (by decide : 0 < 2) (clock_bounds hL ha hA).1
  have he : Real.exp (A'+4*(a'+1)) ≤ L' :=
    (Real.exp_le_exp.mpr (by linarith : A'+4*(a'+1) ≤ A'+1+4*(a'+1))).trans hA'
  have H := series_coherent hk (capacity_two hL J' (r:=1)) hq hc hm hn h T z dual y s
    (fun j hj => (hs j hj).2) hz f g P C hP hprep
    (fun i u => rotatedData dual dist (x i) u) (fun i u => rotatedData dual dist (w i) u)
    v t ε (ε+η) (fun _ => ε) (fun _ => (2:ℝ)^p * ε) (fun _ => 2*ε) (fun _ => ε)
    (fun j _ => intermediate dual dist x y time hx j) (start_error hP dual dist x y time hx hs')
    (end_error hP dual dist w y time hw hs' (v n) hη)
    (fun j hj => dr j hj.le (y j))
    (fun j hj => prefix_guard (h:=j) (2*d) hg hr dual dist x y time hL ha hD
      (hj.le.trans hh) hk₀ hl₀ hx (fun i hi => ht' i (hi.trans hj)) hl hC hd he)
    (fun j hj => dr (j+1) hj (y j))
    (fun j hj => protocol hk hg hr hL ha hl hD hC hA hA' h T ht hm f.le g.le dual dist x y time hd
      (hj.le.trans hh) hk₀ hl₀ hx (fun i hi => ht' i (hi.trans hj)) (s j) (hs j hj))
  have e' : ε + (2:ℝ)^p * ε + 2*ε + ε + penalty m d =
      4*ε + ((2:ℝ)^p * ε + penalty m d) := by ring
  simp only [e'] at H
  exact to_vector H

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Series Penalty
section

/-! Absorbing the bank approximation into the per-step budget for every admissible sparse length. -/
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

theorem axis_price (c p : ℕ) :
    (2:ℝ)^p * prepError c 1 1 = prepError c (2^p) 1 := by
  rw [prepError,prepError,PulseGrid.axes,PulseGrid.axes]
  push_cast
  ring

theorem enough_labels
    (hg : 2^p = Moments.groupCount k (HaarFinalParam.bits L' J' D'))
    (hr : 1 = Moments.groupSize k (HaarFinalParam.bits L' J' D'))
    (hL : 240 ≤ L') (ha : (power J':ℝ) ≤ a') (hD : (D':ℝ) ≤ Real.exp (a'*L')) :
    20 * (HaarFinalParam.cap L' J'+1) ≤ 2^p := by
  have he := (chosen_regime hL ha hD hg hr).1
  rw [mul_one] at he
  refine le_trans ?_ he
  unfold cut
  have h₁ : 5 ≤ L'^2 := by nlinarith
  have h₂ : HaarFinalParam.cap L' J'+1 ≤ HaarFinalParam.cap L' J'+L'+2 := by omega
  nlinarith [Nat.mul_le_mul h₂ h₁]

theorem penalty_le (hk' : k < 2^p) (hm : m ≤ (HaarFinalParam.cap L' J'+1)*k)
    (hg : 2^p = Moments.groupCount k (HaarFinalParam.bits L' J' D'))
    (hr : 1 = Moments.groupSize k (HaarFinalParam.bits L' J' D'))
    (hL : 240 ≤ L') (ha : (power J':ℝ) ≤ a') (hD : (D':ℝ) ≤ Real.exp (a'*L'))
    (hA : 0 < A') :
    penalty m (clockDepth a' A' L' J') ≤ (2:ℝ)^p * Real.exp (-(A'*L')) := by
  have h₁ := enough_labels hg hr hL ha hD
  have h₂ : 20*m ≤ 2^p * 2^p := by
    refine (Nat.mul_le_mul_left 20 hm).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul h₁ hk'.le
  have h₃ : (20:ℝ)*m ≤ (2:ℝ)^p*2^p := by exact_mod_cast h₂
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (prep_clock hL ha hA hD hg hr) (by positivity))
  rw [← axis_price,← mul_assoc]
  unfold penalty
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₃ ?_)
  · exact le_of_eq (by ring)
  · unfold prepError Grid.spacing
    positivity

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Series Budget
section

/-! The available exponential margin pays for both the row comparison and the physical bank. -/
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

open HaarFinalParam (cap bits)
open Finset (sum_le_sum mem_range sum_const card_range)
theorem root_room (hL : 240 ≤ L') (h : n ≤ cap L' J') (hs : (2*J')^2 ≤ L') :
    8*Real.sqrt (n+1) ≤ Real.exp L' := by
  have ht : (n:ℝ) ≤ Real.exp L' := by
    refine (Nat.cast_le.mpr h).trans ?_
    rw [cap,Nat.cast_pow]
    exact PaddedTime.power_exp (by omega) hs
  have he : 240 ≤ Real.exp L' := by
    linarith [Real.add_one_le_exp L',show (240:ℝ) ≤ L' by exact_mod_cast hL]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith

theorem absorb_prices {G H E : ℝ} (hG : 1 ≤ G) (hH : 1 ≤ H) (he : 0 ≤ E)
    (h : (n:ℝ) ≤ H) (hs : 8*Real.sqrt (n+1) ≤ Real.exp L')
    {δ : ℕ → ℝ} (hd : ∀ j < n, δ j ≤ 2*(G * E)) :
    Real.sqrt (n+1)*(E + ∑ j ∈ range n, (4*E + δ j)) + E ≤
      Real.exp L' * (H*(G*E)) := by
  have hge := le_mul_of_one_le_left he hG
  have hge' := he.trans hge
  have hhe := le_mul_of_one_le_left hge' hH
  have hsum : ∑ j ∈ range n, (4*E + δ j) ≤ 6*(H*(G*E)) := by
    refine (sum_le_sum (f:=fun j => 4*E + δ j) (g:=fun _ => 6*(G*E))
      (s:=range n) (fun j hj => by linarith [hd j (mem_range.mp hj)])).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right h hge']
  have hroot : 1 ≤ Real.sqrt (n+1) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simp)
  have haux := le_mul_of_one_le_left (hge'.trans hhe) hroot
  have hsum' : E + ∑ j ∈ range n, (4*E + δ j) ≤ 7*(H*(G*E)) := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (hge'.trans hhe))
  linarith [mul_le_mul_of_nonneg_left hsum' (Real.sqrt_nonneg (↑n+1))]

theorem total_budget (hg : 2^p = Moments.groupCount k (bits L' J' D'))
    (hr : 1 = Moments.groupSize k (bits L' J' D'))
    (hL : 240 ≤ L') (ha : (power J':ℝ) ≤ a') (hD : (D':ℝ) ≤ Real.exp (a'*L'))
    (hA : 0 < A') (he : Real.exp (quality A' a' J' + 4*(a'+1)) ≤ L')
    (hh : n ≤ cap L' J') {δ : ℕ → ℝ}
    (hd : ∀ j < n, δ j ≤ 2*((2:ℝ)^p * Real.exp (-(quality A' a' J'*L')))) :
    overallError n (Real.exp (-(quality A' a' J'*L'))) (Real.exp (-A'*L')) δ ≤
      2*Real.exp (-A'*L') := by
  have hg' : (2:ℝ)^p ≤ Real.exp ((a'+1)*L') := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,mul_one] using
      (chosen_regime hL ha hD hg hr).2.1
  have ha' : 0 ≤ a' := (Nat.cast_nonneg (power J')).trans ha
  have hp : (n:ℝ) ≤ Real.exp ((J':ℝ)*L') := by
    rw [Real.exp_nat_mul]
    refine (Nat.cast_le.mpr hh).trans ?_
    rw [cap,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp L']) J'
  have hs := root_room hL hh (PulseSparseSample.power_room ha hA he)
  have h₁ := absorb_prices (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ (a'+1)*L'))
    (Real.one_le_exp_iff.mpr (by positivity)) (Real.exp_pos (-(quality A' a' J'*L'))).le hp hs
    (fun j hj => (hd j hj).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg' (Real.exp_pos _).le) (by norm_num : (0:ℝ) ≤ 2)))
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add] at h₁
  rw [show (L':ℝ) + (J'*L' + ((a'+1)*L' + -(quality A' a' J'*L'))) = -A'*L' by unfold quality; ring] at h₁
  unfold overallError
  linarith

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Pulse Slot Vacua Sparse Norm
section

/-! Exact norm transfer in both directions of the physical sparse segment,
including the retained seed and an arbitrary reference system. -/
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary
open Model Model.Generation Control
open NandCompiler (join ket zeros)
open SmallEraseTM (parameters uniform_flat)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet
open OriginalAlphabet.Port (span)
open PulseCompact (gridBits beside)
open PulseSlot.Variable (registerPair)
open PulseSlot.Variable.Physical
open PulseSparse (Modes)
open PulseSparseSample (slice DataState)
open RoutingRecord (Word)
open Compress (weight)
open scoped Classical
variable {p k l l₁ c m n b q N a d h κ : ℕ}

open HaarLoops (States)
open PulseGrid (CoherentBound coherent_mono rotated)
open PulseSparseSample (rotatedData)
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
universe ν
variable {I : Type ν}

def signal (m b q N a : ℕ) (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (x : States l l₁ (2^p) 1) :
    Space (total n m k p b q c a N) :=
  arm m k b q a N z (Masked.loaded k p 0 (registerPair f g x))

theorem backward (U : Circuit n) (x y : Space n) :
    ‖run (dagger U) y-x‖ = ‖run U x-y‖ := by
  rw [run_dagger, ← LinearIsometryEquiv.norm_map (run U) (_-_),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]

theorem wrapped_norm (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (x y : States l l₁ (2^p) 1)
    (V : Circuit (total n m k p b q c a N)) :
    let W := wrapped n m k p b q c a N V
    let F := signal m b q N a z f g
    let E := fun v : States l l₁ (2^p) 1 =>
      store m b q N a P C z f g (PulseSparseBridge.vacuum (2*c) v.val)
    ‖run W (F x) - F y‖ = ‖run V (E x) - E y‖ := by
  intro W F E
  have h := (Interlock.closed (initBook n m k p b q c a N) V (F x) (E y)).1
  unfold F E signal at h
  rw [enter_states m b q N a P C z f g x,leave_states] at h
  exact h

theorem wrapped_coherent (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c)))
    (C : Circuit (2*c+a)) (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) {r : ℕ} (x y : I → Fin r → States l l₁ (2^p) 1)
    (V : Circuit (total n m k p b q c a N)) {ε : ℝ}
    (hv : let E := fun v : States l l₁ (2^p) 1 =>
            store m b q N a P C z f g (PulseSparseBridge.vacuum (2*c) v.val)
          CoherentBound (fun i u => run V (E (x i u)) - E (y i u)) ε) :
    let W := wrapped n m k p b q c a N V
    let F := signal m b q N a z f g
    CoherentBound (fun i u => run W (F (x i u)) - F (y i u)) ε ∧
      CoherentBound (fun i u => run (dagger W) (F (y i u)) - F (x i u)) ε := by
  intro W F
  have h : CoherentBound (fun i u => run W (F (x i u)) - F (y i u)) ε :=
    coherent_mono hv (fun i u => (wrapped_norm m b q N a P C z f g (x i u) (y i u) V).le) le_rfl
  exact ⟨h, coherent_mono h (fun i u => (backward W (F (x i u)) (F (y i u))).le) le_rfl⟩

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary

end
end

-- Digital Pulse Edge TM Book Series Orbit
section

/-! One physical quartic orbit from the original clocked schedule with the full coherent error bound. -/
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

set_option maxHeartbeats 2200000 in
theorem orbit_step
    (hk : 0 < k) (hk' : k < 2^p)
    (hg : 2^p = Moments.groupCount k (HaarFinalParam.bits L' countPower D'))
    (hr : 1 = Moments.groupSize k (HaarFinalParam.bits L' countPower D'))
    (hL : 240 ≤ L') (ha : (power countPower:ℝ) ≤ a')
    (hl : 80*(a'+1)+1 ≤ L') (hD : (D':ℝ) ≤ Real.exp (a'*L'))
    (hC : 128*(a'+1) ≤ C') (hA : 0 < A')
    (hA' : Real.exp (quality A' a' countPower + 1 + 4*(a'+1)) ≤ L')
    (hc : c = clockDepth a' (quality A' a' countPower) L' countPower)
    (h : Idle.input (capacity 1 L' countPower) c ≤ N)
    (T : Circuit N) (ht : Valid (capacity_two hL countPower (r:=1)) c T ((2:ℝ)^c)⁻¹)
    (hm : k ≤ m) (hn : n*k ≤ m) (hm' : m ≤ (HaarFinalParam.cap L' countPower+1)*k)
    (dual : Bool) (y : ℝ) (hn' : n = (PaddedPhysical.schedule L' dual y).length)
    (z : Bits (n*span c)) (s : ℕ → ℝ) (σ : ℝ)
    (hσ : |σ| ≤ ((L':ℝ)^(smallPower A' (a'+1)))⁻¹)
    (hs : ∀ i < n, Represents c (s i) (traceTimes L' dual y σ i))
    (hz : ∀ i : Fin n, GridTensorCore.read (Hot.rows n (span c)) z i =
      BitCircuit.code (header dual (traceLabels L' dual y i.val) (clockWord c (s i.val))))
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hprep : calibrated c a C)
    (dist : Haar.Design (2^p*1)) (x : I → States l l₁ (2^p) 1)
    (hd : letI : NeZero (2^p*1) := chosen_nonzero hg hr
          dist.Good (4*cut L' countPower) (Real.exp (-(C'*cut L' countPower*L'))))
    (hx : ∀ i, SetZero (x i)) (hv : HasSum (fun i => ‖x i‖^2) 1) :
    let q := repeats L' (HaarFinalParam.degree countPower)
    let b := capacity 1 L' countPower
    let E := fun (v : States l l₁ (2^p) 1) u =>
      store m b q N a P C z f g (PulseSparseBridge.vacuum (2*c) (rotatedData dual dist v u))
    let U := series k p b q c a (traceLabels L' dual y) C (hk.trans_le hm) n h T
    CoherentBound (fun i u => run U (E (x i) u) - E (orbit dual y (x i) (σ^4)) u)
      (2 * Real.exp (-A'*L')) := by
  subst c n
  intro q b E U
  let n := (PaddedPhysical.schedule L' dual y).length
  let c := clockDepth a' (quality A' a' countPower) L' countPower
  have hh : n ≤ HaarFinalParam.cap L' countPower := (schedule_budget hL dual y).1
  have hk₀ : l ≤ 2^p*1*1 := by simpa using f.le.trans hk'.le
  have hl₀ : l₁ ≤ 2^p*1*1 := by simpa using g.le.trans hk'.le
  let w := fun i => orbit dual y (x i) (σ^4)
  have hw : HasSum (fun i => ‖w i‖^2) 1 := by simpa only [w,orbit_norm] using hv
  have hη := orbit_reference (k:=l) (l:=l₁) (A:=A') (2*c) false hg hr dual dist x hx hv
    hL ha hl hD hC hd hk₀ hl₀ y σ hσ
  have hv' := against_reference hk hg hr hL ha hl hD hC (quality_pos hA ha) hA' h T ht
    hk' hm hn hh z dual (traceLabels L' dual y) (traceTimes L' dual y σ) s
    (fun i _ => traceTimes_bound hL hσ dual y i) hs hz f g P C hP hprep dist x w hd hv hw
    (Real.exp (-A'*L')) hη
  have he : Real.exp (quality A' a' countPower + 4*(a'+1)) ≤ L' :=
    (Real.exp_le_exp.mpr (by linarith :
      quality A' a' countPower + 4*(a'+1) ≤ quality A' a' countPower + 1 + 4*(a'+1))).trans hA'
  refine ⟨hv'.1,hv'.2.trans (total_budget hg hr hL ha hD hA he hh ?_)⟩
  intro j _
  rw [two_mul]
  exact add_le_add le_rfl (penalty_le hk' hm' hg hr hL ha hD (quality_pos hA ha))

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Series Multiple
section

/-! Coherent repetitions of an unchanged printed word on any fixed physical encoding. -/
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

theorem replicate_run (U : Circuit N) (S : ℕ → I → Fin n → Space N)
    (r : ℕ) (ε : ℝ) (he : ∀ j < r, CoherentBound (fun i z => run U (S j i z) - S (j+1) i z) ε) :
    CoherentBound (fun i z => run (List.replicate r U).flatten (S 0 i z) - S r i z) (r*ε) := by
  induction r with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact circuit_idle (S 0)
  | succ r ih =>
    rw [Nat.cast_succ,add_mul,one_mul,List.replicate_succ',List.flatten_append,List.flatten_cons,
      List.flatten_nil,List.append_nil]
    exact circuit_append (C:=(List.replicate r U).flatten) (D:=U) (x:=S 0) (y:=S r) (w:=S (r+1))
      (ih (fun j hj => he j (by omega))) (he r (by omega))

theorem repeated (dual : Bool) (y : ℝ) (r : ℕ) (hr : 0 < r) (U : Circuit N)
    (E : States l l₁ (2^p) 1 → Fin n → Space N) (x : I → States l l₁ (2^p) 1)
    (hx : ∀ i, SetZero (x i)) (hn : HasSum (fun i => ‖x i‖^2) 1)
    (ε : ℝ) (he : ∀ v : I → States l l₁ (2^p) 1, (∀ i, SetZero (v i)) →
      HasSum (fun i => ‖v i‖^2) 1 →
      CoherentBound (fun i z => run U (E (v i) z) -
        E (orbit dual y (v i) (PaddedTime.scale y r ^ 4)) z) ε) :
    CoherentBound (fun i z => run (List.replicate r U).flatten (E (x i) z) -
      E (QueryPrecision.evolution (blockHamiltonian l l₁ (2^p*1) dual) (2^p*1:ℕ) y (x i)) z)
      (r*ε) := by
  let f := fun v : States l l₁ (2^p) 1 => orbit dual y v (PaddedTime.scale y r ^ 4)
  let v := fun j i => f^[j] (x i)
  have hv (j : ℕ) (i : I) : SetZero (v j i) ∧ ‖v j i‖ = ‖x i‖ := by
    induction j with
    | zero => exact ⟨hx i,rfl⟩
    | succ j ih =>
      have hq : v (j+1) i = f (v j i) := Function.iterate_succ_apply' f j (x i)
      rw [hq]
      exact ⟨ih.1.orbit _ _ _,(orbit_norm _ _ _ _).trans ih.2⟩
  let S := fun j i z => E (v j i) z
  have hs (j : ℕ) (_ : j < r) :
      CoherentBound (fun i z => run U (S j i z) - S (j+1) i z) ε := by
    have hnorm : HasSum (fun i => ‖v j i‖^2) 1 := by
      simpa only [fun i => (hv j i).2] using hn
    have hS : S (j+1) = fun i z => E (f (v j i)) z := by
      funext i z
      simp only [S,v,Function.iterate_succ_apply']
    rw [hS]
    exact he (v j) (fun i => (hv j i).1) hnorm
  have hh := replicate_run U S r ε hs
  have hend (i : I) : v r i =
      QueryPrecision.evolution (blockHamiltonian l l₁ (2^p*1) dual) (2^p*1:ℕ) y (x i) :=
    orbit_end dual y r hr (x i)
  have hS : S r = fun i z => E
      (QueryPrecision.evolution (blockHamiltonian l l₁ (2^p*1) dual) (2^p*1:ℕ) y (x i)) z := by
    funext i z
    unfold S
    rw [hend]
  rw [hS] at hh
  exact hh

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Series Repeat
section

/-! Repeated physical sparse words implement the actual block-Hamiltonian evolution in the rotated reference frame. -/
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

set_option maxHeartbeats 1800000 in
theorem orbit_repeat
    (hk : 0 < k) (hk' : k < 2^p)
    (hg : 2^p = Moments.groupCount k (HaarFinalParam.bits L' countPower D'))
    (hr : 1 = Moments.groupSize k (HaarFinalParam.bits L' countPower D'))
    (hL : 240 ≤ L') (ha : (power countPower:ℝ) ≤ a')
    (hl : 80*(a'+1)+1 ≤ L') (hD : (D':ℝ) ≤ Real.exp (a'*L'))
    (hC : 128*(a'+1) ≤ C') (hA : 0 < A')
    (hA' : Real.exp (quality A' a' countPower + 1 + 4*(a'+1)) ≤ L')
    (hc : c = clockDepth a' (quality A' a' countPower) L' countPower)
    (h : Idle.input (capacity 1 L' countPower) c ≤ N)
    (T : Circuit N) (ht : Valid (capacity_two hL countPower (r:=1)) c T ((2:ℝ)^c)⁻¹)
    (hm : k ≤ m) (hn : n*k ≤ m) (hm' : m ≤ (HaarFinalParam.cap L' countPower+1)*k)
    (dual : Bool) (y : ℝ) (hn' : n = (PaddedPhysical.schedule L' dual y).length)
    (z : Bits (n*span c)) (s : ℕ → ℝ) (R : ℕ) (hR : 0 < R)
    (hσ : |PaddedTime.scale y R| ≤ ((L':ℝ)^(smallPower A' (a'+1)))⁻¹)
    (hs : ∀ i < n, Represents c (s i) (traceTimes L' dual y (PaddedTime.scale y R) i))
    (hz : ∀ i : Fin n, GridTensorCore.read (Hot.rows n (span c)) z i =
      BitCircuit.code (header dual (traceLabels L' dual y i.val) (clockWord c (s i.val))))
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hprep : calibrated c a C)
    (dist : Haar.Design (2^p*1)) (x : I → States l l₁ (2^p) 1)
    (hd : letI : NeZero (2^p*1) := chosen_nonzero hg hr
          dist.Good (4*cut L' countPower) (Real.exp (-(C'*cut L' countPower*L'))))
    (hx : ∀ i, SetZero (x i)) (hv : HasSum (fun i => ‖x i‖^2) 1) :
    let q := repeats L' (HaarFinalParam.degree countPower)
    let b := capacity 1 L' countPower
    let E := fun (v : States l l₁ (2^p) 1) u =>
      store m b q N a P C z f g (PulseSparseBridge.vacuum (2*c) (rotatedData dual dist v u))
    let U := series k p b q c a (traceLabels L' dual y) C (hk.trans_le hm) n h T
    CoherentBound (fun i u => run (List.replicate R U).flatten (E (x i) u) -
      E (QueryPrecision.evolution (blockHamiltonian l l₁ (2^p*1) dual) (2^p*1:ℕ) y (x i)) u)
      (R * (2 * Real.exp (-A'*L'))) := by
  intro q b E U
  refine repeated dual y R hR U E x hx hv _ ?_
  intro v hx' hv'
  exact orbit_step hk hk' hg hr hL ha hl hD hC hA hA' hc h T ht hm hn hm' dual y hn' z s
    (PaddedTime.scale y R) hσ hs hz f g P C hP hprep dist v hd hx' hv'

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Series Address
section

/-! The computed address sequence agrees pointwise with the physical schedule at either sign. -/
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

def segment (k p b q c a : ℕ) (L : ℕ) (A a₀ : ℝ)
    (C : Circuit (2*c+a)) (hm : 1 ≤ m) (n : ℕ) (h : Idle.input b c ≤ N) (T : Circuit N) :=
  (List.replicate (repetitions L (A+1) a₀)
    (series k p b q c a (PulseAddress.choice L) C hm n h T)).flatten

theorem series_addresses (k p b q c a : ℕ) (L : ℕ) (dual : Bool) (y : ℝ)
    (C : Circuit (2*c+a)) (hm : 1 ≤ m) (n : ℕ) (hn : n = PulseAddress.total L)
    (h : Idle.input b c ≤ N) (T : Circuit N) :
    series k p b q c a (traceLabels L dual y) C hm n h T =
      series k p b q c a (PulseAddress.choice L) C hm n h T := by
  unfold series
  apply congrArg ((List.finRange n).flatMap)
  funext i
  rw [PulseAddress.trace_choice dual y (i.isLt.trans_eq hn)]

theorem size_upper (L : ℕ) (dual : Bool) (y : ℝ) (hL : 240 ≤ L) :
    PulseAddress.total L ≤ HaarFinalParam.cap L countPower := by
  rw [← PulseAddress.count L dual y]
  exact (schedule_budget hL dual y).1

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Series Scaled
section

/-! The exact printed schedule and fixed subdivision meet the target exponential tolerance. -/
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

set_option maxHeartbeats 2100000 in
theorem segment_error
    (hk : 0 < k) (hk' : k < 2^p)
    (hg : 2^p = Moments.groupCount k (HaarFinalParam.bits L' countPower D'))
    (hr : 1 = Moments.groupSize k (HaarFinalParam.bits L' countPower D'))
    (hL : 240 ≤ L') (ha : (power countPower:ℝ) ≤ a')
    (hl : 80*(a'+1)+1 ≤ L') (hD : (D':ℝ) ≤ Real.exp (a'*L'))
    (hC : 128*(a'+1) ≤ C') (hA : 0 < A')
    (hA' : Real.exp (quality ((A'+1)+1) a' countPower + 1 + 4*(a'+1)) ≤ L')
    (hc : c = clockDepth a' (quality ((A'+1)+1) a' countPower) L' countPower)
    (h : Idle.input (capacity 1 L' countPower) c ≤ N)
    (T : Circuit N) (ht : Valid (capacity_two hL countPower (r:=1)) c T ((2:ℝ)^c)⁻¹)
    (hm : k ≤ m) (hn : m = n*k)
    (dual : Bool) (y : ℝ) (hn' : n = PulseAddress.total L')
    (hD₁ : 1 ≤ D') (hy : |y| ≤ (((2^p)*1:ℕ):ℝ)/D')
    (hsub : (2*(countPower+4+smallPower ((A'+1)+1) (a'+1)*4))^2 ≤ L')
    (z : Bits (n*span c)) (s : ℕ → ℝ)
    (hs : ∀ i < n, Represents c (s i) (traceTimes L' dual y (PaddedTime.scale y (repetitions L' (A'+1) a')) i))
    (hz : ∀ i : Fin n, GridTensorCore.read (Hot.rows n (span c)) z i =
      BitCircuit.code (header dual (PulseAddress.choice L' i.val) (clockWord c (s i.val))))
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hprep : calibrated c a C)
    (dist : Haar.Design (2^p*1)) (x : I → States l l₁ (2^p) 1)
    (hd : letI : NeZero (2^p*1) := chosen_nonzero hg hr
          dist.Good (4*cut L' countPower) (Real.exp (-(C'*cut L' countPower*L'))))
    (hx : ∀ i, SetZero (x i)) (hv : HasSum (fun i => ‖x i‖^2) 1) :
    let q := repeats L' (HaarFinalParam.degree countPower)
    let b := capacity 1 L' countPower
    let E := fun (v : States l l₁ (2^p) 1) u =>
      store m b q N a P C z f g (PulseSparseBridge.vacuum (2*c) (rotatedData dual dist v u))
    let U := segment k p b q c a L' A' a' C (hk.trans_le hm) n h T
    CoherentBound (fun i u => run U (E (x i) u) -
      E (QueryPrecision.evolution (blockHamiltonian l l₁ (2^p*1) dual) (2^p*1:ℕ) y (x i)) u)
      (Real.exp (-A'*L')) := by
  intro q b E U
  have hgr : (2^p)*1 = 2^HaarFinalParam.bits L' countPower D' := by
    rw [hg,hr,Moments.group_partition]
  have hR := PaddedTime.fixed_subdivision hL hD₁ hgr (smallPower ((A'+1)+1) (a'+1))
  let R := repetitions L' (A'+1) a'
  have hs₀ : |PaddedTime.scale y R| ≤ ((L':ℝ)^(smallPower ((A'+1)+1) (a'+1)))⁻¹ :=
    (hR.2 y hy).1
  have hh : m ≤ (HaarFinalParam.cap L' countPower + 1)*k := by
    rw [hn,hn']
    exact Nat.mul_le_mul_right k ((size_upper L' dual y hL).trans (Nat.le_succ _))
  have hz₀ (i : Fin n) : GridTensorCore.read (Hot.rows n (span c)) z i =
      BitCircuit.code (header dual (traceLabels L' dual y i.val) (clockWord c (s i.val))) := by
    rw [PulseAddress.trace_choice dual y (i.isLt.trans_eq hn')]
    exact hz i
  have hU := orbit_repeat (A':=(A'+1)+1) hk hk' hg hr hL ha hl hD hC (by linarith) hA' hc h T ht
    hm hn.ge hh dual y (hn'.trans (PulseAddress.count L' dual y).symm) z s R hR.1 hs₀ hs hz₀
    f g P C hP hprep dist x hd hx hv
  dsimp only at hU
  rw [series_addresses _ _ _ _ _ _ _ dual y _ _ _ hn' _ _] at hU
  exact ⟨hU.1,hU.2.trans (HaarTail.groupLoop_budget hL A' a' hsub)⟩

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Series Complete
section

/-! Forward and reverse physical segments on clean masked registers with no ideal Gaussian parameter. -/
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

set_option maxHeartbeats 1800000 in
theorem complete
    (hk : 0 < k) (hk' : k < 2^p)
    (hg : 2^p = Moments.groupCount k (HaarFinalParam.bits L' countPower D'))
    (hr : 1 = Moments.groupSize k (HaarFinalParam.bits L' countPower D'))
    (hL : 240 ≤ L') (ha : (power countPower:ℝ) ≤ a')
    (hl : 80*(a'+1)+1 ≤ L') (hD : (D':ℝ) ≤ Real.exp (a'*L'))
    (hC : 128*(a'+1) ≤ C') (hA : 0 < A')
    (hA' : Real.exp (quality ((A'+1)+1) a' countPower + 1 + 4*(a'+1)) ≤ L')
    (hc : c = clockDepth a' (quality ((A'+1)+1) a' countPower) L' countPower)
    (h : Idle.input (capacity 1 L' countPower) c ≤ N)
    (T : Circuit N) (ht : Valid (capacity_two hL countPower (r:=1)) c T ((2:ℝ)^c)⁻¹)
    (hm : k ≤ m) (hn : m = n*k)
    (dual : Bool) (y : ℝ) (hn' : n = PulseAddress.total L')
    (hD₁ : 1 ≤ D') (hy : |y| ≤ (((2^p)*1:ℕ):ℝ)/D')
    (hsub : (2*(countPower+4+smallPower ((A'+1)+1) (a'+1)*4))^2 ≤ L')
    (z : Bits (n*span c)) (s : ℕ → ℝ)
    (hs : ∀ i < n, Represents c (s i) (traceTimes L' dual y (PaddedTime.scale y (repetitions L' (A'+1) a')) i))
    (hz : ∀ i : Fin n, GridTensorCore.read (Hot.rows n (span c)) z i =
      BitCircuit.code (header dual (PulseAddress.choice L' i.val) (clockWord c (s i.val))))
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (C : Circuit (2*c+a)) (hprep : calibrated c a C)
    (dist : Haar.Design (2^p*1)) (x : I → States l l₁ (2^p) 1)
    (hd : letI : NeZero (2^p*1) := chosen_nonzero hg hr
          dist.Good (4*cut L' countPower) (Real.exp (-(C'*cut L' countPower*L'))))
    (hx : ∀ i, SetZero (x i)) (hv : HasSum (fun i => ‖x i‖^2) 1) :
    let q := repeats L' (HaarFinalParam.degree countPower)
    let b := capacity 1 L' countPower
    let U := segment k p b q c a L' A' a' C (hk.trans_le hm) n h T
    let W := SparseBoundary.wrapped n m k p b q c a N U
    let E := fun (v : States l l₁ (2^p) 1) u =>
      SparseBoundary.signal m b q N a z f g (PulseGrid.rotated dual dist v u)
    let Y := fun i => QueryPrecision.evolution (blockHamiltonian l l₁ (2^p*1) dual)
      (2^p*1:ℕ) y (x i)
    let ε := Real.exp (-A'*L')
    PulseGrid.CircuitBound W (fun i => E (x i)) (fun i => E (Y i)) ε ∧
      PulseGrid.CircuitBound (dagger W) (fun i => E (Y i)) (fun i => E (x i)) ε := by
  intro q b U W E Y ε
  have hc₀ : 2 ≤ c := by
    rw [hc]
    exact (clock_bounds hL ha (quality_pos (by linarith only [hA]) ha)).1
  obtain ⟨P,hP⟩ := PulseSparseBridge.gaussian hc₀
  have hw := segment_error hk hk' hg hr hL ha hl hD hC hA hA' hc h T ht hm hn dual y hn'
    hD₁ hy hsub z s hs hz f g P C hP hprep dist x hd hx hv
  exact SparseBoundary.wrapped_coherent m b q N a P C z f g
    (fun i => PulseGrid.rotated dual dist (x i)) (fun i => PulseGrid.rotated dual dist (Y i))
    U (ε:=ε) hw

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Series Builtin
section

/-! The built-in child table supplies all recursive correctness and width hypotheses. -/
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

set_option maxHeartbeats 1800000 in
theorem complete_builtin
    (hk : 0 < k) (hk' : k < 2^p)
    (hg : 2^p = Moments.groupCount k (HaarFinalParam.bits L' countPower D'))
    (hr : 1 = Moments.groupSize k (HaarFinalParam.bits L' countPower D'))
    (hL : 240 ≤ L') (ha : (power countPower:ℝ) ≤ a')
    (hl : 80*(a'+1)+1 ≤ L') (hD : (D':ℝ) ≤ Real.exp (a'*L'))
    (hC : 128*(a'+1) ≤ C') (hA : 0 < A')
    (hA' : Real.exp (quality ((A'+1)+1) a' countPower + 1 + 4*(a'+1)) ≤ L')
    (hc : c = clockDepth a' (quality ((A'+1)+1) a' countPower) L' countPower)
    (hm : k ≤ m) (hn : m = n*k)
    (dual : Bool) (y : ℝ) (hn' : n = PulseAddress.total L')
    (hD₁ : 1 ≤ D') (hy : |y| ≤ (((2^p)*1:ℕ):ℝ)/D')
    (hsub : (2*(countPower+4+smallPower ((A'+1)+1) (a'+1)*4))^2 ≤ L')
    (z : Bits (n*span c)) (s : ℕ → ℝ)
    (hs : ∀ i < n, Represents c (s i) (traceTimes L' dual y (PaddedTime.scale y (repetitions L' (A'+1) a')) i))
    (hz : ∀ i : Fin n, GridTensorCore.read (Hot.rows n (span c)) z i =
      BitCircuit.code (header dual (PulseAddress.choice L' i.val) (clockWord c (s i.val))))
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (C : Circuit (2*c+a)) (hprep : calibrated c a C)
    (dist : Haar.Design (2^p*1)) (x : I → States l l₁ (2^p) 1)
    (hd : letI : NeZero (2^p*1) := chosen_nonzero hg hr
          dist.Good (4*cut L' countPower) (Real.exp (-(C'*cut L' countPower*L'))))
    (hx : ∀ i, SetZero (x i)) (hv : HasSum (fun i => ‖x i‖^2) 1) :
    let q := repeats L' (HaarFinalParam.degree countPower)
    let b := capacity 1 L' countPower
    let h₂ := capacity_two hL countPower (r:=1)
    let N := Deploy.wires h₂ c
    let U := segment k p b q c a L' A' a' C (hk.trans_le hm) n (Deploy.room h₂ c) (Deploy.table h₂ c)
    let W := SparseBoundary.wrapped n m k p b q c a N U
    let E := fun (v : States l l₁ (2^p) 1) u =>
      SparseBoundary.signal m b q N a z f g (PulseGrid.rotated dual dist v u)
    let Y := fun i => QueryPrecision.evolution (blockHamiltonian l l₁ (2^p*1) dual)
      (2^p*1:ℕ) y (x i)
    let ε := Real.exp (-A'*L')
    PulseGrid.CircuitBound W (fun i => E (x i)) (fun i => E (Y i)) ε ∧
      PulseGrid.CircuitBound (dagger W) (fun i => E (Y i)) (fun i => E (x i)) ε := by
  have h₂ := capacity_two hL countPower (r:=1)
  exact complete hk hk' hg hr hL ha hl hD hC hA hA' hc (Deploy.room h₂ c) (Deploy.table h₂ c)
    (direct_valid h₂ c) hm hn dual y hn' hD₁ hy hsub z s hs hz f g C hprep dist x hd hx hv

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Pulse Slot Port Sparse Read
section

/-! Decode each address of the sparse command register with its actual, shortened clock word. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Book
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Retained PulseAddress.Bank
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open Query.Wire
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open Interlock.Packet (ClockInput Times)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
open Fan.Request (level limit exponent depth slots)
open PaddedPhysical (countPower blockHamiltonian SetZero)
open PulseGrid (traceTimes CircuitBound)
open PulseCompact.Program.Expanded (Represents)
open HaarFinalParam (bits power cut)
open HaarLoops (States)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
variable {A C a : ℝ} {dual : Bool} {z k l : ℕ} {T M : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}
variable {θ : Times A C a dual (Fan.Request.input z)}

theorem group (hs : Fan.Request.limit z < 2^Fan.Request.exponent z) :
    2^Fan.Request.exponent z = Moments.groupCount (Fan.Request.limit z) (Fan.Request.exponent z) := by
  have h := Moments.group_partition (Fan.Request.limit z) (Fan.Request.exponent z)
  rw [Moments.sparse_group_size hs.le,mul_one] at h
  exact h.symm

theorem bank (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z)) (h : sparseDigit A C z) (o : sparseOuter A a dual z) :
    let y := Select.chosenTime A C a dual (Fan.Request.input z) t h o
    let c := depth A a z
    let v := PaddedTime.scale y (sparseRepeats A a z)
    ∃ s : ℕ → ℝ, (∀ i < sparseCount z, Represents c (s i) (traceTimes (Fan.Request.level z) dual y v i)) ∧
      ∀ i : Fin (sparseCount z), read (Hot.rows (sparseCount z) (span c)) (sparseBank θ t h o) i =
        code (PulseSlot.header dual (sparseChoice z i.val) (PulseCompact.clockWord c (s i.val))) := by
  intro y c v
  let f := fun i : Fin (sparseCount z) =>
    Select.take A C a dual (Fan.Request.input z) t θ (All.address h o i)
  refine ⟨fun i => if hi : i < sparseCount z then f ⟨i,hi⟩ else 0,?_,?_⟩
  · intro i hi
    simp only [dif_pos hi]
    exact ActiveKeys.represents hr hs t h o ⟨i,hi⟩
  intro i
  simp only [dif_pos i.isLt, sparseChoice_trace dual y i]
  exact (sparseBank_read θ t h o i).trans (Port.header_at hr t h o i)

end FourierSchur.PulseSlot.Variable.Physical.Digit.Book

end
end
