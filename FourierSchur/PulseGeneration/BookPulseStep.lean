import FourierSchur.PulseGeneration.BookTapeView
import FourierSchur.SparsePulses.SampleFull
import FourierSchur.AlphabetCircuits.InterlockApplication
import FourierSchur.PulseGeneration.PathSwitch
import FourierSchur.PulseGeneration.RouteInsertRateDense
import FourierSchur.AlphabetCircuits.ActiveKeysPaidLeft

-- Digital Pulse Edge TM Book Pulse Step
section

/-! A sparse clocked pulse with the whole masked query operation and a fixed external register. -/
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

abbrev depth (m k b q c N : ℕ) := trail m k b q c (padding b c N)
abbrev total (n m k p b q c a N : ℕ) :=
  width n m k p c (b^2) (depth m k b q c N) (occupiedWidth c a)

def processor (k p b q c a : ℕ) (y : PulseChoice) (C : Circuit (2*c+a)) (hm : 1 ≤ m) (i : Fin n)
    (h : Idle.input b c ≤ N) (T : Circuit N) :
    Circuit (space n m k p c (b^2) (depth m k b q c N) (occupiedWidth c a)) :=
  pulse (Unpack.raw k (p+1) 0) n m k p c (b^2) (trail m k b q c (padding b c N))
    a y.2.2.1 C (engine (Unpack.raw k (p+1) 0) k p b q c hm i (branch h T))

def step (k p b q c a : ℕ) (y : PulseChoice) (C : Circuit (2*c+a)) (hm : 1 ≤ m) (i : Fin n)
    (h : Idle.input b c ≤ N) (T : Circuit N) : Circuit (total n m k p b q c a N) :=
  switched n m k p c (b^2) (depth m k b q c N) (occupiedWidth c a) y (processor k p b q c a y C hm i h T)

def store (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (x : Vec p l l₁ (2*c)) :
    Space (total n m k p b q c a N) :=
  park m (b^2) (depth m k b q c N) a P C z f g x

theorem projected_norm (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (x : Vec p l l₁ (2*c)) :
    ‖store m b q N a P C z f g x‖ = ‖PulseSparseBridge.project m x‖ := by
  let y : PulseChoice := default
  let d := depth m k b q c N
  rw [← (path n m k p c (b^2) d (occupiedWidth c a) y).norm_map]
  unfold store d
  rw [opened_park,SmallCycleControl.tagged,LinearIsometry.norm_map]
  have he := view_inj m (b^2) d a P C z f g y
  have hx : write (view m (b^2) d a P C z f g y) (PulseSparseSample.words (wordGate p l l₁ y) x) =
      write (view m (b^2) d a P C z f g y)
        (PulseSparseSample.words (wordGate p l l₁ y) (PulseSparseBridge.project m x)) := by
    rw [write_eq,write_eq,words_project,PulseSparseBridge.project_eq (project_small _ _)]
  rw [hx,write_norm he (gate_small _ _ _),words_norm]

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Step Error
section

/-! Error of the physical entangled step including both the query transform and its inverse. -/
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

theorem step_error
    (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (n*span c)) (dual : Bool) (y : PulseChoice) (sample : ℝ)
    (hs : PulseCompact.clock c sample = sample)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code (header dual y (clockWord c sample)))
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hC : calibrated c a C)
    {x w : Vec p l l₁ (2*c)} (hx : Small r x) (hr : r+k ≤ m) (hw : Small m w) :
    let d := padding b c N
    let E := store m b q₀ N a P C z f g
    let U := step k p b q₀ c a y C (hk.trans_le hm) i h T
    let A := reference m k b q₀ c (branch h T)
    let F := PulseSparseSample.words (wordGate p l l₁ y)
    let G := digitalError k (refBound hk hm f.le b q₀ c d)
      (refBound hk hm g.le b q₀ c d) A A P dual y (clockWord (ticks c) sample)
    ‖run U (E x) - E w‖ ≤ 2 * (m * (10 * prepError c 1 1)) * ‖F x‖ + G (F x) (F w) := by
  intro d E U A F G
  unfold E U step store
  rw [switched_error]
  have hx' : Small r (F x) := by
    have hx'' := gate_small r y x
    rw [PulseSparseBridge.project_eq hx] at hx''
    exact hx''
  have hw' : Small m (F w) := by
    have hw'' := gate_small m y w
    rw [PulseSparseBridge.project_eq hw] at hw''
    exact hw''
  exact oriented hk hb hq hc hm i h T z dual y sample hs hz f g P C hP hC hx' hr hw'

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Step Charge
section

/-! Squared per-pulse error with the tail carried separately and no support assumption on input. -/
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

theorem step_charge
    (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (n*span c)) (dual : Bool) (y : PulseChoice) (sample : ℝ)
    (hs : PulseCompact.clock c sample = sample)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code (header dual y (clockWord c sample)))
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hC : calibrated c a C)
    (x w : Vec p l l₁ (2*c)) (hr : r+k ≤ m) :
    let d := padding b c N
    let E := store m b q₀ N a P C z f g
    let U := step k p b q₀ c a y C (hk.trans_le hm) i h T
    let A := reference m k b q₀ c (branch h T)
    let F := PulseSparseSample.words (wordGate p l l₁ y)
    let G := digitalError k (refBound hk hm f.le b q₀ c d)
      (refBound hk hm g.le b q₀ c d) A A P dual y (clockWord (ticks c) sample)
    ‖run U (E (PulseSparseBridge.project r x)) - E (PulseSparseBridge.project (r+k) w)‖ ^ 2 +
      tail (r+k) w ^ 2 ≤
      (tail r x + G (F x) (F w) + 2 * (m * (10 * prepError c 1 1)) * ‖x‖)^2 := by
  intro d E U A F G
  have he := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (bank_close m P y.2.2.1 C hP hC).zero
  have hu := step_error hk hb hq hc hm i h T z dual y sample hs hz f g P C hP hC
    (project_small r x) hr ((project_small (r+k) w).mono hr)
  exact charge k (refBound hk hm f.le b q₀ c d) (refBound hk hm g.le b q₀ c d)
    A A P dual y (clockWord (ticks c) sample) r x w _ _ (norm_nonneg _) he hu

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Head Address
section

/-! Computing both block transpositions from binary gate-list parameters and a single side bit. -/
set_option autoImplicit false
set_option maxHeartbeats 130000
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

open PulseAddress (fdiv fmod)
open ClockLift.Stripe (first last)
variable {A₁ D₀ H₀ B₁ Q₁ J₁ : ℕ → ℕ} {R' : ℕ → Bool}

variable (hn : Fast N₀) (hm : Fast M) (hk : Fast K) (hp : Fast P)
variable (hc : Fast C) (hd : Fast D₀) (hh : Fast H₀) (ha : Fast A₁)
variable {Y₁ : ℕ → PulseChoice}

def lowAddr (k p : ℕ) (side : Bool) (j : ℕ) :=
  if side then Interlock.address (Masked.total k p 0 + 0) (ports k p) (ports k p) j
  else Interlock.address (Masked.total k p 0 + 0) 0 (ports k p) j

def highAddr (m k p b : ℕ) (side : Bool) (j : ℕ) :=
  if side then Interlock.address (Masked.total k p 0 + offset m k p b) 0 (ports k p) j
  else Interlock.address (Masked.total k p 0 + offset m k p b) (ports k p) (ports k p) j

theorem low_eq (n m k p c d h b : ℕ) (side : Bool) (i : Fin (width n m k p c d h b)) :
    lowAddr k p side i.val = ((wireLow n m k p c d h b side).symm i).val := by
  cases side <;> rfl

theorem high_eq (n m k p c d h b : ℕ) (side : Bool) (i : Fin (width n m k p c d h b)) :
    highAddr m k p b side i.val = ((wireHigh n m k p c d h b side).symm i).val := by
  cases side <;> rfl

include hk hp in
theorem ports_fast : Fast (fun z => ports (K z) (P z)) :=
  fmul hk (fadd (fadd (fadd hp (fast_const 1)) (fast_const 0)) (fast_const 1))

include hk hp in
theorem low_fast (hr : Fast R') :
    Fast (fun z : ℕ × ℕ => lowAddr (K z.1) (P z.1) (R' z.1) z.2) := by
  unfold lowAddr
  have hs := fadd (Masked.total_fast hk hp (fast_const 0)) (fast_const 0)
  have hw := ports_fast hk hp
  have result := (hr.comp (fast_id (α:=ℕ × ℕ)).fst).branch (Interlock.cross_fast hs hw hw)
    (Interlock.cross_fast hs (fast_const 0) hw)
  refine Eq.mp (congrArg (fun f : ℕ × ℕ → ℕ => Fast f) ?_) result
  funext z
  dsimp only

include hm hk hp ha in
theorem offset_fast : Fast (fun z => offset (M z) (K z) (P z) (A₁ z)) :=
  fadd (Feed.room_fast hm hk hp ha) (fadd (fmul hm ha) (fast_const 0))

include hm hk hp ha in
theorem high_fast (hr : Fast R') :
    Fast (fun z : ℕ × ℕ => highAddr (M z.1) (K z.1) (P z.1) (A₁ z.1) (R' z.1) z.2) := by
  unfold highAddr
  have hs := fadd (Masked.total_fast hk hp (fast_const 0)) (offset_fast hm hk hp ha)
  have hw := ports_fast hk hp
  have result := (hr.comp (fast_id (α:=ℕ × ℕ)).fst).branch (Interlock.cross_fast hs (fast_const 0) hw)
    (Interlock.cross_fast hs hw hw)
  refine Eq.mp (congrArg (fun f : ℕ × ℕ → ℕ => Fast f) ?_) result
  funext z
  dsimp only

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Head TM
section

/-! Uniform generation of both independently oriented word registers on the full processor. -/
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

open PulseAddress (fdiv fmod)
open ClockLift.Stripe (first last)
variable {A₁ D₀ H₀ B₁ Q₁ J₁ : ℕ → ℕ} {R' : ℕ → Bool}

variable (hn : Fast N₀) (hm : Fast M) (hk : Fast K) (hp : Fast P)
variable (hc : Fast C) (hd : Fast D₀) (hh : Fast H₀) (ha : Fast A₁)
variable {Y₁ : ℕ → PulseChoice}

include hn hm hk hp hc hd hh ha
theorem space_fast : Fast (fun z => space (N₀ z) (M z) (K z) (P z) (C z) (D₀ z) (H₀ z) (A₁ z)) :=
  area_fast (ports_fast hk hp) hn hm hk hp hc hd hh ha

theorem width_fast : Fast (fun z => width (N₀ z) (M z) (K z) (P z) (C z) (D₀ z) (H₀ z) (A₁ z)) :=
  fadd (Masked.total_fast hk hp (fast_const 0)) (space_fast hn hm hk hp hc hd hh ha)

theorem enclosed_uniform (hr : Fast R')
    {D : ∀ z, Circuit (space (N₀ z) (M z) (K z) (P z) (C z) (D₀ z) (H₀ z) (A₁ z))}
    (hD : Uniform parameters _ D) :
    Uniform parameters _ (fun z => enclosed (N₀ z) (M z) (K z) (P z) (C z)
      (D₀ z) (H₀ z) (A₁ z) (R' z) (D z)) := by
  have hw := width_fast hn hm hk hp hc hd hh ha
  have h₀ := RowMove.beside_uniform (Masked.total_fast hk hp (fast_const 0))
    (space_fast hn hm hk hp hc hd hh ha) hD
  have h₁ := ClockLift.Stripe.uniform
    (fun z => (wireHigh (N₀ z) (M z) (K z) (P z) (C z) (D₀ z) (H₀ z) (A₁ z) (R' z)).symm)
    (fun z => highAddr (M z) (K z) (P z) (A₁ z) (R' z))
    (high_fast hm hk hp ha hr) (fun z => high_eq _ _ _ _ _ _ _ _ _) hw h₀
  exact ClockLift.Stripe.uniform
    (fun z => (wireLow (N₀ z) (M z) (K z) (P z) (C z) (D₀ z) (H₀ z) (A₁ z) (R' z)).symm)
    (fun z => lowAddr (K z) (P z) (R' z))
    (low_fast hk hp hr) (fun z => low_eq _ _ _ _ _ _ _ _ _) hw h₁

theorem switched_uniform (hk₀ : ∀ z, 0 < K z)
    (hy : Fast (fun z => (Y₁ z).1)) (hv : Fast (fun z => (Y₁ z).2.1))
    {D : ∀ z, Circuit (space (N₀ z) (M z) (K z) (P z) (C z) (D₀ z) (H₀ z) (A₁ z))}
    (hD : Uniform parameters _ D) :
    Uniform parameters _ (fun z => switched (N₀ z) (M z) (K z) (P z) (C z)
      (D₀ z) (H₀ z) (A₁ z) (Y₁ z) (D z)) := by
  have hw := width_fast hn hm hk hp hc hd hh ha
  have h₀ := SmallEraseTM.uniform_flat (Masked.Link.head_uniform hk₀ hk hp (fast_const 0) hv hy) _ hw
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append h₀
    (enclosed_uniform hn hm hk hp hc hd hh ha hy hD)) (TMAdjoint.uniform_dagger h₀)

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Step TM
section

/-! A single binary generator for the full sparse clocked step, with any uniformly printable child. -/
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

open PulseAddress (fdiv fmod)
open ClockLift.Stripe (first last)
variable {A₁ D₀ H₀ B₁ Q₁ J₁ : ℕ → ℕ} {R' : ℕ → Bool}
variable {I₁ : ∀ z, Fin (N₀ z)} {F₁ : ∀ z, Circuit (J₁ z)}
variable (hn : Fast N₀) (hm : Fast M) (hk : Fast K) (hp : Fast P)
variable (hb : Fast B₁) (hq : Fast Q₁) (hc : Fast C) (hj : Fast J₁)
variable (hm₁ : ∀ z, 1 ≤ M z) (hq₁ : ∀ z, 1 ≤ Q₁ z)
variable (hi : Fast (fun z => (I₁ z).val)) (hf : Generation.Uniform parameters _ F₁)
variable {U₀ : ∀ z, Circuit (2*C z + A₁ z)}
variable (ha : Fast A₁) (hc₀ : ∀ z, 0 < C z)
variable (hu : Uniform parameters _ U₀)
variable {Y₁ : ℕ → PulseChoice}
variable (hy : Fast (fun z => (Y₁ z).1)) (hv : Fast (fun z => (Y₁ z).2.1))
variable (hr : Fast (fun z => (Y₁ z).2.2.1)) (hk₁ : ∀ z, 0 < K z)
include hk₁ hy hv hn hm hk hp hb hq hc hj hm₁ hq₁ hi hf ha hc₀ hr hu

theorem step_uniform (h : ∀ z, Idle.input (B₁ z) (C z) ≤ J₁ z) :
    let W₁ := fun z => total (N₀ z) (M z) (K z) (P z) (B₁ z) (Q₁ z) (C z) (A₁ z) (J₁ z)
    let V₁ := fun z => step (K z) (P z) (B₁ z) (Q₁ z) (C z) (A₁ z) (Y₁ z) (U₀ z)
      (hm₁ z) (I₁ z) (h z) (F₁ z)
    Fast W₁ ∧ Uniform parameters W₁ V₁ ∧ Uniform parameters W₁ (fun z => dagger (V₁ z)) := by
  obtain ⟨ht,hf',_⟩ := Idle.compiled (Idle.input_fast hb hc) hj h hf
  have hj' := fadd ht ht
  have hg := Echo.Local.uniform_trigger hf'
  have hw : Fast (fun _ : ℕ => (0:ℕ)) := fast_const 0
  have hr' : Fast (fun _ : ℕ => (2:ℕ)^(0:ℕ)) := fast_const 1
  have hs' := ActiveKeys.span_fast hk hm hw hr' hb hq hc hj' hq₁ hg
  have hd : Fast (fun z => (B₁ z)^2) := by simp only [sq]; exact fmul hb hb
  have hw' := occupiedWidth_fast hc ha
  have hs := ports_fast hk hp
  have hD := pulse_uniform hs hn hm hk hp hc hd (fmul hm hs') ha hm₁ hc₀ hr hu
    (engine_issued hs hn hm hk hp hb hq hc hj' hm₁ hq₁ hi hg)
  have hU := switched_uniform (Y₁:=Y₁) hn hm hk hp hc hd (fmul hm hs') hw' hk₁ hy hv hD.2.1
  exact ⟨width_fast hn hm hk hp hc hd (fmul hm hs') hw',hU,TMAdjoint.uniform_dagger hU⟩

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Step Builtin
section

/-! Unconditional instantiation of the child printer by the built-in physical tensor-power implementation. -/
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

def direct (k p q c a : ℕ) (y : PulseChoice) (C : Circuit (2*c+a))
    (hb : 2 ≤ b) (hm : 1 ≤ m) (i : Fin n) :=
  step k p b q c a y C hm i (Deploy.room hb c) (Deploy.table hb c)

open PulseAddress (fdiv fmod)
open ClockLift.Stripe (first last)
variable {A₁ D₀ H₀ B₁ Q₁ J₁ : ℕ → ℕ} {R' : ℕ → Bool}
variable {I₁ : ∀ z, Fin (N₀ z)} {F₁ : ∀ z, Circuit (J₁ z)}
variable (hn : Fast N₀) (hm : Fast M) (hk : Fast K) (hp : Fast P)
variable (hb : Fast B₁) (hq : Fast Q₁) (hc : Fast C) (hj : Fast J₁)
variable (hm₁ : ∀ z, 1 ≤ M z) (hq₁ : ∀ z, 1 ≤ Q₁ z)
variable (hi : Fast (fun z => (I₁ z).val)) (hf : Generation.Uniform parameters _ F₁)
variable {U₀ : ∀ z, Circuit (2*C z + A₁ z)}
variable (ha : Fast A₁) (hc₀ : ∀ z, 0 < C z)
variable (hu : Uniform parameters _ U₀)
variable {Y₁ : ℕ → PulseChoice}
variable (hy : Fast (fun z => (Y₁ z).1)) (hv : Fast (fun z => (Y₁ z).2.1))
variable (hr : Fast (fun z => (Y₁ z).2.2.1)) (hk₁ : ∀ z, 0 < K z)
include hk₁ hy hv hn hm hk hp hb hq hc hj hm₁ hq₁ hi hf ha hc₀ hr hu

omit hj hf in
theorem direct_uniform (hb₁ : ∀ z, 2 ≤ B₁ z) :
    let W₁ := fun z => total (N₀ z) (M z) (K z) (P z) (B₁ z) (Q₁ z) (C z) (A₁ z)
      (Deploy.wires (hb₁ z) (C z))
    let V₁ := fun z => direct (K z) (P z) (Q₁ z) (C z) (A₁ z) (Y₁ z) (U₀ z)
      (hb₁ z) (hm₁ z) (I₁ z)
    Fast W₁ ∧ Uniform parameters W₁ V₁ ∧ Uniform parameters W₁ (fun z => dagger (V₁ z)) := by
  obtain ⟨ht,hf',_⟩ := Deploy.raw_uniform hb₁ hb hc
  exact step_uniform (Y₁:=Y₁) hn hm hk hp hb hq hc ht hm₁ hq₁ hi hf' ha hc₀ hu hy hv hr hk₁
    (fun z => Deploy.room (hb₁ z) (C z))

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Step Calls
section

/-! Mask changes add a linear number of gates and no further recursive invocations. -/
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

variable {R₁ : ℕ}

theorem switch_trace (y : PulseChoice) {U : Circuit (space n m k p c d h b)} {F : Circuit N}
    (hU : Trace F U j) : Trace F (switched n m k p c d h b y U) j :=
  Guard.both_sides _ (Trace.permute _ (Trace.permute _ (Trace.atWires _ hU)))

theorem switch_cost (y : PulseChoice) (U : Circuit (space n m k p c d h b)) :
    (switched n m k p c d h b y U).length ≤ U.length + 2*k*(p+20) := by
  have ht : Masked.cost p y.2.1 ≤ p+14 := by unfold Masked.cost; split <;> omega
  have hh := Nat.mul_le_mul_left k ht
  simp only [switched,List.length_append,dagger_cost,expose,place_length,Masked.Link.head_price,
    enclosed,relabel_length,PulseCompact.beside_length]
  nlinarith only [hh]

theorem step_cost (hm : 1 ≤ m) (i : Fin n) (hb : 2 ≤ b)
    (hq : 0 < q₀) (hc : 0 < c) (h₁ : Nat.clog 2 (k+b^2+1) ≤ R₁)
    (h₂ : widthN (k+m*b^2) ≤ R₁) (hp : p+2 ≤ R₁) (ht : ticks c ≤ R₁)
    (hw : occupiedWidth c a ≤ R₁) (hs : span c ≤ R₁)
    (h : Idle.input b c ≤ N) (T : Circuit N) (y : PulseChoice) (C : Circuit (2*c+a)) :
    let V := step k p b q₀ c a y C hm i h T
    let U := branch h T
    Trace U V (m*q₀) ∧ Trace (dagger U) (dagger V) (m*q₀) ∧
      V.length ≤ (k+m*b^2)*ledger.eval R₁ + m*q₀*(b^2*allowance R₁ + 900*T.length) +
        2*(m*(4*(C.length + 2 + ((2*c)^2 + 3*(2*c) + 2)))) + 2*k*(p+20) ∧
      (dagger V).length = V.length := by
  intro V U
  obtain ⟨he,_,hg,_⟩ := Wave.accounting (ports k p) hm i hb hq hc h₁ h₂ hp ht hw hs h T y.2.2.1 C
  have hU : Trace U (processor k p b q₀ c a y C hm i h T) (m*q₀) := he
  have hV := switch_trace y hU
  exact ⟨hV,Guard.inverted hV,(switch_cost y (processor k p b q₀ c a y C hm i h T)).trans
    (Nat.add_le_add_right hg _),dagger_cost _⟩

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Storage Metric
section

/-! Norm and distance of the fixed physical encoding, including the vacuum and the discarded modes. -/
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

open PulseSparseBridge (vacuum_small)
variable {v₁ : DataState p l l₁}

theorem write_sub (E : EntryMap p l l₁ κ m N) (x w : Vec p l l₁ κ) :
    write E (x-w) = write E x - write E w := by
  unfold write
  simp only [PiLp.sub_apply,sub_smul,Finset.sum_sub_distrib]

theorem store_sub (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (x w : Vec p l l₁ (2*c)) :
    store m b q N a P C z f g x - store m b q N a P C z f g w =
      store m b q N a P C z f g (x-w) := by
  let y : PulseChoice := default
  apply (path n m k p c (b^2) (depth m k b q c N) (occupiedWidth c a) y).injective
  rw [map_sub,store,store,store,opened_park,opened_park,opened_park]
  unfold SmallCycleControl.tagged
  rw [← map_sub,← write_sub,PulseSparseSample.words_sub]

theorem difference_small {x w : Vec p l l₁ κ} (hx : Small m x) (hw : Small m w) : Small m (x-w) := by
  intro i hi
  by_contra hj
  have ha : x i = 0 := by by_contra h; exact hj (hx i h)
  have hb : w i = 0 := by by_contra h; exact hj (hw i h)
  simp [ha,hb] at hi

theorem distance (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) {x w : Vec p l l₁ (2*c)} (hx : Small m x) (hw : Small m w) :
    let E := store m b q N a P C z f g
    ‖E x - E w‖ = ‖x-w‖ := by
  intro E
  unfold E
  rw [store_sub,projected_norm,PulseSparseBridge.project_eq (difference_small hx hw)]

theorem distance_vacuum (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (x : Vec p l l₁ (2*c)) (v : DataState p l l₁) (hr : r ≤ m) :
    let E := store m b q N a P C z f g
    let u := PulseSparseBridge.vacuum (2*c) v
    ‖E u - E (PulseSparseBridge.project r x)‖ ^ 2 + tail r x ^ 2 = ‖u - x‖ ^ 2 := by
  intro E u
  have hv := (vacuum_small (2*c) v).mono (Nat.zero_le r)
  unfold E u
  rw [distance _ _ _ _ _ _ _ _ _ _ (hv.mono hr) ((project_small _ _).mono hr)]
  rw [norm_sub_rev,norm_sub_rev (PulseSparseBridge.vacuum (2*c) v) x,
    norm_sub_sq (𝕜:=ℂ),norm_sub_sq (𝕜:=ℂ),project_inner _ hv]
  linarith only [PulseSparseBridge.decompose r x]

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Pulse Slot Vacua Sparse
section

/-! A sparse oscillator vacuum has no occupied payload, even when the
single-coordinate preparation has auxiliary wires and nonzero error.
The directory's sentinel addresses are handled separately. -/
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

theorem vacuum_slice (κ : ℕ) (v : DataState p l l₁) (u : Modes p (4*κ)) :
    slice (PulseSparseBridge.vacuum κ v) u = if u = 0 then v else 0 := by
  apply PiLp.ext
  intro i
  by_cases hu : u = 0 <;> simp [slice,PulseSparseBridge.vacuum,hu]

theorem register_zero (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁) :
    register f g 0 = 0 := by simp [register]

theorem store_vacuum (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (v : DataState p l l₁) :
    store m b q N a P C z f g (PulseSparseBridge.vacuum (2*c) v) =
      insert m k (b^2) (depth m k b q c N) z (fun _ => zeros (occupiedWidth c a))
        (Masked.loaded k p 0 (register f g v)) := by
  rw [store,park,PulseSparseBridge.project_eq
    ((PulseSparseBridge.vacuum_small _ _).mono (Nat.zero_le _)), Finset.sum_eq_single 0]
  · rw [vacuum_slice,if_pos rfl,Finset.sum_eq_single (fun _ => zeros _)]
    · simp [weight,zero_weight]
    · intro y _ hy
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
      have hh : weight (placedWeight c a P C) (0 : Modes p (4*(2*c))) y = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) ((zero_weight c a P C _).trans (if_neg hj))
      rw [hh,zero_smul]
    simp
  · intro u _ hu
    refine Finset.sum_eq_zero fun y _ => ?_
    erw [vacuum_slice,if_neg hu,register_zero,insert,map_zero,map_zero,smul_zero]
  simp

theorem store_states (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (v : HaarLoops.States l l₁ (2^p) 1) :
    store m b q N a P C z f g (PulseSparseBridge.vacuum (2*c) v.val) =
      insert m k (b^2) (depth m k b q c N) z (fun _ => zeros (occupiedWidth c a))
        (Masked.loaded k p 0 (registerPair f g v)) :=
  store_vacuum m b q N a P C z f g v.val

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary

end
end

-- Digital Pulse Edge TM Book Series
section

/-! Ordered list of physical steps indexed by their clock cells. -/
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

def series (k p b q c a : ℕ) (y : ℕ → PulseChoice) (C : Circuit (2*c+a)) (hm : 1 ≤ m)
    (n : ℕ) (h : Idle.input b c ≤ N) (T : Circuit N) : Circuit (total n m k p b q c a N) :=
  (List.finRange n).flatMap (fun i => step k p b q c a (y i.val) C hm i h T)

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Pulse Slot Vacua Sparse Header
section

/-! The address of a sentinel is exactly the one high bit in each table
row. All payload, status and scratch bits in the table are initially zero. -/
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

open GroupFlat (glue words)
open PulseSparse (blank support bitsWord)
open NandCompiler (zeros)
open SmallUniform (flatWidth)

theorem blank_rows (m p b : ℕ) :
    let v := fun _ : Word p => bitsWord (zeros b)
    PulseSparse.rows m v (support v) = fun _ => PulseSparse.blank p b := by
  intro v
  have hv : support v = ∅ := by simp [v,word_zero,support]
  funext i
  simp [PulseSparse.rows,hv]

theorem blank_bits (m p b j : ℕ) :
    imageBits (fun _ : Fin m => PulseSparse.blank p b) false j =
      if j < m*(p+1) then decide (p = j % (p+1)) else false := by
  unfold imageBits
  rw [glue]
  split
  · rename_i h
    rw [GroupFlat.words,dif_pos h]
    exact Nat.testBit_two_pow
  simp [glue,GroupFlat.words,PulseSparse.blank]

theorem header (m p b j : ℕ) :
    glue (size m p b) (imageBits (fun _ : Fin m => PulseSparse.blank p b) false)
        (fun _ => false) j = true ↔
      j < m*(p+1) ∧ p = j % (p+1) := by
  rw [glue,blank_bits,size]
  split_ifs <;> (try simp) <;> omega

theorem state_head (s w t : ℕ) (f : ℕ → Bool) (i : Fin (GroupFlat.width s w t)) :
    GroupFlat.state s w t (fun _ => false) f (fun _ => false) i = true ↔
      s ≤ i.val ∧ i.val-s < w ∧ f (i.val-s) = true := by
  unfold GroupFlat.state GroupFlat.cell GroupFlat.front GroupFlat.get
  by_cases hs : i.val < s
  · rw [if_pos (by omega),if_pos hs]
    simp [Nat.not_le.mpr hs]
  by_cases ht : i.val-s < w
  · rw [if_pos (by omega),if_neg hs,if_pos ht]
    simp [ht,Nat.le_of_not_gt hs]
  rw [if_neg hs,if_neg ht]
  simp [ht]

def position (s p r : ℕ) := s + r*(p+1) + p

theorem high_iff (s p m j : ℕ) :
    (s ≤ j ∧ j-s < m*(p+1) ∧ p = (j-s) % (p+1)) ↔
      ∃ i < m, j = position s p i := by
  constructor
  · rintro ⟨hs,hj,hp⟩
    refine ⟨(j-s)/(p+1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos p)).mpr hj, ?_⟩
    have hx := Nat.div_add_mod (j-s) (p+1)
    rw [Nat.mul_comm] at hx
    unfold position
    omega
  rintro ⟨i,hi,rfl⟩
  unfold position
  rw [Nat.add_assoc, Nat.add_sub_cancel_left,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt
    (Nat.lt_succ_self p)]
  have h := Nat.mul_le_mul_right (p+1) hi
  rw [Nat.succ_mul] at h
  omega

theorem stowed_high (m k p b : ℕ) (j : Fin (Feed.room m k p b)) :
    stowed m k (zeros (ports k p)) (fun _ => zeros b) j = true ↔
      ∃ i < m, j.val = position (ports k p) p i := by
  dsimp only [stowed]
  erw [blank_rows,spread_zeros,state_head,header,← high_iff]
  unfold Feed.half size
  omega

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary

end
end

-- Pulse Slot Wire Sparse Rows
section

/-! The Turing machine enumerates the chronological steps in increasing clock order. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation SmallUniform EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open DigitalPulse.Edge DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open HaarDynamics (PulseChoice)
open scoped Classical Real
variable {n m k p b c q a j : ℕ} {N M K P B C Q A J : ℕ → ℕ}
variable {U : ∀ z, Circuit (2*C z + A z)} {F : ∀ z, Circuit (J z)}
variable {Y : ℕ → ℕ → PulseChoice}

theorem sparseStep_nonempty (hk : 0 < k) (y : PulseChoice) (u : Circuit (2*c+a)) (hm : 1 ≤ m)
    (i : Fin n) (h : Idle.input b c ≤ j) (f : Circuit j) :
    0 < (Basis.step k p b q c a y u hm i h f).length := by
  unfold Basis.step Basis.switched Basis.expose
  simp only [List.length_append, Control.place_length, Masked.Link.head_price]
  omega

def sparseRows (hn : ∀ z, 0 < N z) (hm : ∀ z, 1 ≤ M z)
    (h : ∀ z, Idle.input (B z) (C z) ≤ J z) (K P Q : ℕ → ℕ)
    (Y : ℕ → ℕ → PulseChoice) (U : ∀ z, Circuit (2*C z + A z))
    (F : ∀ z, Circuit (J z)) (z i : ℕ) :=
  Basis.step (K z) (P z) (B z) (Q z) (C z) (A z) (Y z i) (U z)
    (hm z) (PulseAddress.Bank.slot hn z i) (h z) (F z)

theorem sparseRows_series (hn : ∀ z, 0 < N z) (hm : ∀ z, 1 ≤ M z)
    (h : ∀ z, Idle.input (B z) (C z) ≤ J z) :
    SmallUniform.rows (sparseRows hn hm h K P Q Y U F) N = fun z =>
      Basis.series (K z) (P z) (B z) (Q z) (C z) (A z) (Y z) (U z) (hm z) (N z)
        (h z) (F z) := by
  funext z
  have hr : (List.finRange (N z)).map Fin.val = List.range (N z) := by
    apply List.ext_getElem <;> simp
  rw [SmallUniform.rows, ← hr, List.flatMap_map, Basis.series]
  apply List.flatMap_congr
  intro i _
  have he : PulseAddress.Bank.slot hn z i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [sparseRows, he]

theorem sparseRows_charge (hn : ∀ z, 0 < N z) (hm : ∀ z, 1 ≤ M z)
    (h : ∀ z, Idle.input (B z) (C z) ≤ J z) (hk : ∀ z, 0 < K z) (z : ℕ) :
    N z ≤ (SmallUniform.rows (sparseRows hn hm h K P Q Y U F) N z).length := by
  rw [sparseRows_series]
  let D := fun i : Fin (N z) => Basis.step (K z) (P z) (B z) (Q z) (C z) (A z)
    (Y z i.val) (U z) (hm z) i (h z) (F z)
  have aux (l : List (Fin (N z))) : l.length ≤ (l.flatMap D).length := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons i l ih =>
      have hd : 0 < (D i).length := sparseStep_nonempty (hk z) _ _ _ _ _ _
      rw [List.flatMap_cons, List.length_cons, List.length_append]
      omega
  simpa only [List.length_finRange, D, Basis.series] using aux (List.finRange (N z))

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Vacua Sparse Sentinels
section

/-! Reversible initialization of the m sentinel addresses using exactly
m gates. The command and all other blocks are left untouched. -/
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

open SmallUniform (bitNot not_run)
open Toffoli (flipAt flip_same flip_other)

theorem feed_bound (m k p b : ℕ) :
    ports k p + m*(p+1) ≤ Feed.room m k p b := by
  unfold Feed.room GroupFlat.width SmallUniform.flatWidth Feed.half size
  change Feed.ports k p + m*(p+1) ≤ _
  omega

def pin (m k p b j : ℕ) : Fin (Feed.room m k p b) :=
  ⟨position (ports k p) p j % Feed.room m k p b,
    Nat.mod_lt _ (lt_of_lt_of_le (by decide : 0 < (3:ℕ)) (SmallUniform.flat_minimum _ _ _))⟩

theorem pin_at (k p b : ℕ) {i : ℕ} (hi : i < m) :
    (pin m k p b i).val = position (ports k p) p i := by
  apply Nat.mod_eq_of_lt
  refine lt_of_lt_of_le ?_ (feed_bound _ _ _ _)
  have h := Nat.mul_le_mul_right (p+1) hi
  rw [Nat.succ_mul] at h
  unfold position
  omega

def paint (m k p b r : ℕ) : Circuit (Feed.room m k p b) :=
  (List.range r).flatMap fun j => [bitNot (pin m k p b j)]

def headBits (m k p b r : ℕ) : Bits (Feed.room m k p b) :=
  fun j => decide (∃ i < r, j.val = position (ports k p) p i)

theorem at_head (m k p b r : ℕ) (j : Fin (Feed.room m k p b)) :
    headBits m k p b r j = true ↔ ∃ i < r, j.val = position (ports k p) p i := by
  simp only [headBits,decide_eq_true_eq]

theorem paint_update (k p b : ℕ) {r : ℕ} (hr : r < m) :
    flipAt (pin m k p b r) (headBits m k p b r) = headBits m k p b (r+1) := by
  funext j
  by_cases hj : j = pin m k p b r
  · subst j
    have h : headBits m k p b r (pin m k p b r) = false := by
      rw [← Bool.not_eq_true,at_head,pin_at k p b hr]
      rintro ⟨i,hi,he⟩
      have h := Nat.mul_lt_mul_of_pos_right hi (show 0 < p+1 by omega)
      unfold position at he
      omega
    rw [flip_same,h,Bool.not_false,eq_comm,at_head,pin_at k p b hr]
    exact ⟨r,Nat.lt_succ_self _,rfl⟩
  rw [flip_other hj,Bool.eq_iff_iff,at_head,at_head]
  constructor
  · rintro ⟨i,hi,hi'⟩
    exact ⟨i,Nat.lt_succ_of_lt hi,hi'⟩
  rintro ⟨i,hi,hi'⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
  · subst i
    exact False.elim (hj (Fin.ext (hi'.trans (pin_at k p b hr).symm)))
  exact ⟨i,h,hi'⟩

theorem paint_action (k p b : ℕ) {r : ℕ} (hr : r ≤ m) :
    run (paint m k p b r) (ket (zeros _)) = ket (headBits m k p b r) := by
  induction r with
  | zero =>
    have h : headBits m k p b 0 = zeros _ := by funext j; simp [headBits,zeros]
    rw [h]; rfl
  | succ r ih =>
    have h : paint m k p b (r+1) = paint m k p b r ++ [bitNot (pin m k p b r)] := by
      simp [paint,List.range_succ]
    rw [h,run_append,ih (by omega),not_run,paint_update k p b hr]

theorem table_action (m k p b : ℕ) :
    run (paint m k p b m) (ket (zeros _)) =
      ket (stowed m k (zeros (ports k p)) (fun _ => zeros b)) := by
  rw [paint_action k p b (le_refl m)]
  apply congrArg ket
  funext j
  exact Bool.eq_iff_iff.mpr ((at_head m k p b m j).trans (stowed_high m k p b j).symm)

theorem paint_length (m k p b r : ℕ) : (paint m k p b r).length = r := by
  simp [paint]

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary

end
end

-- Pulse Slot Wire Sparse Uniform
section

/-! Uniformity of the actual list of sparse pulses and its adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation SmallUniform EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open DigitalPulse.Edge DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open HaarDynamics (PulseChoice)
open scoped Classical Real
variable {n m k p b c q a j : ℕ} {N M K P B C Q A J : ℕ → ℕ}
variable {U : ∀ z, Circuit (2*C z + A z)} {F : ∀ z, Circuit (J z)}
variable {Y : ℕ → ℕ → PulseChoice}

theorem sparse_series_uniform
    (hn : Fast N) (hm : Fast M) (hk : Fast K) (hp : Fast P)
    (hb : Fast B) (hq : Fast Q) (hc : Fast C) (hj : Fast J)
    (hn₀ : ∀ z, 0 < N z) (hm₁ : ∀ z, 1 ≤ M z) (hq₁ : ∀ z, 1 ≤ Q z)
    (hk₁ : ∀ z, 0 < K z) (hc₀ : ∀ z, 0 < C z)
    (hf : Uniform parameters _ F) (ha : Fast A) (hu : Uniform parameters _ U)
    (hy : Fast (fun t : ℕ × ℕ => Y t.1 t.2))
    (h : ∀ z, Idle.input (B z) (C z) ≤ J z) :
    let W := fun z => Basis.total (N z) (M z) (K z) (P z) (B z) (Q z) (C z) (A z) (J z)
    let V := fun z => Basis.series (K z) (P z) (B z) (Q z) (C z) (A z) (Y z) (U z) (hm₁ z)
      (N z) (h z) (F z)
    Fast W ∧ Uniform parameters W V ∧ Uniform parameters W (fun z => dagger (V z)) := by
  intro W V
  have hx := TMPair.unpair.fst
  have ht := TMPair.unpair.snd
  let I := fun z : ℕ => PulseAddress.Bank.slot hn₀ z.unpair.1 z.unpair.2
  have hi : Fast (fun z => (I z).val) := PulseAddress.fmod ht (hn.comp hx)
  have hy' := hy.comp TMPair.unpair
  obtain ⟨hw, hd, _⟩ := Basis.step_uniform
    (I₁:=I) (Y₁:=fun z => Y z.unpair.1 z.unpair.2)
    (hn.comp hx) (hm.comp hx) (hk.comp hx) (hp.comp hx)
    (hb.comp hx) (hq.comp hx) (hc.comp hx) (hj.comp hx)
    (fun z => hm₁ z.unpair.1) (fun z => hq₁ z.unpair.1)
    hi (uniform_reindex hf hx) (ha.comp hx) (fun z => hc₀ z.unpair.1)
    (uniform_reindex hu hx) hy'.fst hy'.snd.fst hy'.snd.snd.fst
    (fun z => hk₁ z.unpair.1) (fun z => h z.unpair.1)
  have hW : Fast W := by
    change Fast (fun z : ℕ => W z.unpair.1) at hw
    have ha' := hw.comp (Hot.Actual.pair_nat (fast_id (α:=ℕ)) (fast_const 0))
    simpa only [Nat.unpair_pair] using ha'
  have hV : Uniform parameters W V := by
    change Uniform parameters W (fun z => Basis.series (K z) (P z) (B z) (Q z)
      (C z) (A z) (Y z) (U z) (hm₁ z) (N z) (h z) (F z))
    rw [← sparseRows_series hn₀ hm₁ h]
    exact SmallUniform.uniform_range _ hW hn (sparseRows_charge hn₀ hm₁ h hk₁) hd
  exact ⟨hW,hV,TMAdjoint.uniform_dagger hV⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Vacua Sparse Dock
section

/-! Physical placement. The masked data and the external clock survive
both preparation and its adjoint, for arbitrary coherent data. -/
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

open GridFlagAux (turn place_ket pack_turn)
open ShuffleLift (slot slot_ket)
open NandCompiler (expand clean_ket)

def free (m k d h b : ℕ) (z : Bits (n*span c)) : Bits (space n m k p c d h b) :=
  join (zeros (Feed.room m k p b)) (initialRight m k p d h b (zeros (ports k p)) z)

theorem free_zero (n m k p c d h b : ℕ) :
    free (p:=p) m k d h b (zeros (n*span c)) = zeros _ := by
  dsimp only [free,initialRight,Clock.blank,plate,Clock.clock]
  erw [load_blank]
  repeat' erw [FlagFourier.join_zero]

def boot (n m k p c d h b : ℕ) : Circuit (width n m k p c d h b) :=
  beside (Masked.total k p 0)
    (place (flat _ (rail (ports k p) n m k p c d h b)) (paint m k p b m))

theorem boot_length (n m k p c d h b : ℕ) : (boot n m k p c d h b).length = m := by
  erw [boot,PulseCompact.beside_length,place_length,paint_length]

theorem slot_side {V : Circuit b} {x y : Bits b} (hv : run V (ket x) = ket y)
    (v : Space n) :
    run (beside n V) (slot (flat n b) x v) = slot (flat n b) y v := by
  rw [← NandCompiler.expand v]
  simp only [map_sum,map_smul,slot_ket]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
  have h := place_ket (GridFlagAux.turn (flat n b)) i x y V hv
  rw [pack_turn,pack_turn] at h
  exact h

theorem zero_slot (v : Space n) (a : ℕ) :
    slot (flat n a) (zeros a) v = Model.clean n a v := by
  rw [← NandCompiler.expand v]
  simp only [map_sum,map_smul,slot_ket,clean_ket]
  rfl

theorem boot_insert (m k d h b : ℕ) (z : Bits (n*span c)) (v : Space (Masked.total k p 0)) :
    run (boot n m k p c d h b) (slot (flat (Masked.total k p 0) _)
      (free (p:=p) m k d h b z) v) = insert m k d h z (fun _ => zeros b) v := by
  have hs := place_ket (flat _ (rail (ports k p) n m k p c d h b))
    (initialRight m k p d h b (zeros (ports k p)) z) _ _ _ (table_action m k p b)
  exact slot_side hs v

theorem boot_action (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (v : DataState p l l₁) :
    run (boot n m k p c (b^2) (depth m k b q c N) (occupiedWidth c a))
      (slot (flat (Masked.total k p 0) _)
        (free (p:=p) m k (b^2) (depth m k b q c N) (occupiedWidth c a) z)
        (Masked.loaded k p 0 (register f g v))) =
      store m b q N a P C z f g (PulseSparseBridge.vacuum (2*c) v) := by
  rw [store_vacuum]
  exact boot_insert _ _ _ _ _ _ _

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary

end
end

-- Pulse Slot Wire Sparse Series
section

/-! Physical sparse bank on the canonical binary fan request. Every clock cell uses the built-in tensor-word printer. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation SmallUniform EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open DigitalPulse.Edge DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open HaarDynamics (PulseChoice)
open scoped Classical Real
variable {n m k p b c q a j : ℕ} {N M K P B C Q A J : ℕ → ℕ}
variable {U : ∀ z, Circuit (2*C z + A z)} {F : ∀ z, Circuit (J z)}
variable {Y : ℕ → ℕ → PulseChoice}

open DigitalPulse.Edge.Series.Tests.Factors
open OriginalAlphabet.ClockLift
variable {T : ℕ → ℕ} {G : ∀ c, Circuit (2*c + T c)}

def sparseCount (z : ℕ) := PulseAddress.total (Fan.Request.level z)

def sparseChoice (z i : ℕ) := PulseAddress.choice (Fan.Request.level z) i

def sparseWidth (A a : ℝ) (T : ℕ → ℕ) (z : ℕ) :=
  Basis.total (sparseCount z) (Fan.Request.slots z) (Fan.Request.limit z) (Fan.Request.exponent z) (ClockLift.Request.capacity z)
    (ClockLift.Request.rounds z) (Fan.Request.depth A a z) (T (Fan.Request.depth A a z)) (Device.tapeWidth A a z)

def sparseSeries (A a : ℝ) (T : ℕ → ℕ) (G : ∀ c, Circuit (2*c + T c))
    (z : ℕ) : Circuit (sparseWidth A a T z) :=
  Basis.series (Fan.Request.limit z) (Fan.Request.exponent z) (ClockLift.Request.capacity z) (ClockLift.Request.rounds z)
    (Fan.Request.depth A a z) (T (Fan.Request.depth A a z)) (sparseChoice z) (G (Fan.Request.depth A a z))
    (Fan.Request.slots_pos z) (sparseCount z)
    (Deploy.room (Device.cap z) (Fan.Request.depth A a z)) (Device.gates A a z)

theorem sparseCount_fast : Fast sparseCount :=
  PulseAddress.fast_total.comp Fan.Request.level_fast

theorem sparseCount_pos (z : ℕ) : 0 < sparseCount z :=
  PulseAddress.Bank.total_pos (Nat.succ_pos _)

theorem sparse_slots {z : ℕ} (hs : Fan.Request.limit z < 2 ^ Fan.Request.exponent z) :
    Fan.Request.slots z = sparseCount z * Fan.Request.limit z := if_pos hs

theorem sparseChoice_aux (hL : Fast N) (g : ℕ → ℕ → PulseChoice)
    (hg : Fast (fun t : ℕ × ℕ => g t.1 t.2)) : Fast (fun t : ℕ × ℕ => g (N t.1) t.2) := by
  have h := fast_id (α:=ℕ × ℕ)
  have hR : Fast (fun t : ℕ × ℕ => (N t.1,t.2)) :=
    (hL.comp h.fst).pair h.snd
  exact hg.comp hR

theorem sparseChoice_fast : Fast (fun t : ℕ × ℕ => sparseChoice t.1 t.2) :=
  sparseChoice_aux Fan.Request.level_fast PulseAddress.choice PulseAddress.fast_choice

theorem sparseSeries_lower (A a : ℝ) (T : ℕ → ℕ) (G : ∀ c, Circuit (2*c + T c)) (z : ℕ) :
    sparseCount z ≤ (sparseSeries A a T G z).length := by
  have ht := sparseRows_charge (C:=Fan.Request.depth A a) (K:=Fan.Request.limit) (P:=Fan.Request.exponent) (Q:=ClockLift.Request.rounds)
    (B:=ClockLift.Request.capacity) (J:=Device.tapeWidth A a) (Y:=sparseChoice)
    (A:=fun z => T (Fan.Request.depth A a z)) (U:=fun z => G (Fan.Request.depth A a z)) (F:=Device.gates A a)
    sparseCount_pos Fan.Request.slots_pos (fun z => Deploy.room (Device.cap z) (Fan.Request.depth A a z))
    (fun _ => Nat.succ_pos _) z
  rw [sparseRows_series (C:=Fan.Request.depth A a) (K:=Fan.Request.limit)
    (P:=Fan.Request.exponent) (Q:=ClockLift.Request.rounds)
    (B:=ClockLift.Request.capacity) (J:=Device.tapeWidth A a) (Y:=sparseChoice)
    (A:=fun z => T (Fan.Request.depth A a z)) (U:=fun z => G (Fan.Request.depth A a z))
    (F:=Device.gates A a) sparseCount_pos Fan.Request.slots_pos
    (fun z => Deploy.room (Device.cap z) (Fan.Request.depth A a z))] at ht
  exact ht

theorem sparseSeries_uniform (A a : ℝ) (ht : Fast T) (hg : Uniform parameters _ G) :
    Fast (sparseWidth A a T) ∧ Uniform parameters _ (sparseSeries A a T G) ∧
      Uniform parameters _ (fun z => dagger (sparseSeries A a T G z)) := by
  unfold sparseSeries sparseWidth
  have hc := Fan.Request.depth_fast A a
  exact sparse_series_uniform (Y:=sparseChoice) (U:=fun z => G (Fan.Request.depth A a z)) (F:=Device.gates A a)
    sparseCount_fast Fan.Request.slots_fast Fan.Request.limit_fast Fan.Request.exponent_small.binary
    ClockLift.Request.capacity_fast ClockLift.Request.rounds_fast hc (Device.size_fast A a)
    sparseCount_pos Fan.Request.slots_pos ClockLift.Request.rounds_pos (fun _ => Nat.succ_pos _)
    (Dynamic.depth_positive A a) (Device.printed A a) (ht.comp hc) (uniform_reindex hg hc)
    sparseChoice_fast (fun z => Deploy.room (Device.cap z) (Fan.Request.depth A a z))

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Vacua Sparse TM
section

/-! One binary generator emits the sentinel initializer and its adjoint.
The number of rows equals the output gate count, which covers enumeration
in Definition 2.1, including when the row count is zero. -/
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

open GridPrinter (fadd fmul)
open PulseAddress (fmod)
open SmallUniform (uniform_not uniform_range)
variable {M K P B L C D H : ℕ → ℕ}

theorem table_uniform (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast B) :
    Uniform parameters _ (fun z => paint (M z) (K z) (P z) (B z) (M z)) := by
  have hw := Feed.room_fast hm hk hp hb
  let J := fun z j => pin (M z) (K z) (P z) (B z) j
  have hi : Fast (fun z : ℕ => (J z.unpair.1 z.unpair.2).val) :=
    fmod (fadd (fadd ((Feed.ports_fast hk hp).comp TMPair.unpair.fst)
      (fmul TMPair.unpair.snd ((fadd hp (fast_const 1)).comp TMPair.unpair.fst)))
      (hp.comp TMPair.unpair.fst)) (hw.comp TMPair.unpair.fst)
  exact uniform_range (fun z j => [SmallUniform.bitNot (J z j)]) hw hm
    (fun z => (paint_length (M z) (K z) (P z) (B z) (M z)).ge)
    (uniform_not (i:=fun z => J z.unpair.1 z.unpair.2) (hw.comp TMPair.unpair.fst) hi)

theorem boot_uniform (hn : Fast L) (hm : Fast M) (hk : Fast K) (hp : Fast P)
    (hc : Fast C) (hd : Fast D) (hh : Fast H) (hb : Fast B) :
    let U := fun z => boot (L z) (M z) (K z) (P z) (C z) (D z) (H z) (B z)
    Uniform parameters _ U ∧ Uniform parameters _ (fun z => dagger (U z)) := by
  have hw := space_fast hn hm hk hp hc hd hh hb
  have hV := uniform_flat (table_uniform hm hk hp hb)
    (fun z => rail (ports (K z) (P z)) (L z) (M z) (K z) (P z) (C z) (D z) (H z) (B z)) hw
  have hU := RowMove.beside_uniform (Masked.total_fast hk hp (fast_const 0)) hw hV
  exact ⟨hU,TMAdjoint.uniform_dagger hU⟩

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary

end
end

-- Pulse Slot Wire Sparse Segment
section

/-! The repeated physical segment uses one generated clock bank throughout. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation SmallUniform EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open DigitalPulse.Edge DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open HaarDynamics (PulseChoice)
open scoped Classical Real
variable {n m k p b c q a j : ℕ} {N M K P B C Q A J : ℕ → ℕ}
variable {U : ∀ z, Circuit (2*C z + A z)} {F : ∀ z, Circuit (J z)}
variable {Y : ℕ → ℕ → PulseChoice}

open OriginalAlphabet.ClockLift
variable {T : ℕ → ℕ} {G : ∀ c, Circuit (2*c + T c)}

def sparseRepeats (A a : ℝ) (z : ℕ) := ClockLift.Series.repeats A a (Fan.Request.input z)

def sparseSegment (A a : ℝ) (T : ℕ → ℕ) (G : ∀ c, Circuit (2*c + T c))
    (z : ℕ) : Circuit (sparseWidth A a T z) :=
  (List.replicate (sparseRepeats A a z) (sparseSeries A a T G z)).flatten

theorem sparseRepeats_pos (A a : ℝ) (z : ℕ) : 1 ≤ sparseRepeats A a z :=
  pow_pos (show 0 < Fan.Request.level z from Nat.succ_pos _) _

theorem sparseRepeats_fast (A a : ℝ) : Fast (sparseRepeats A a) :=
  (ClockLift.Series.repeat_fast A a).comp Fan.Request.input_fast

theorem sparseSegment_rows (A a : ℝ) (T : ℕ → ℕ) (G : ∀ c, Circuit (2*c + T c)) :
    sparseSegment A a T G =
      SmallUniform.rows (fun z _ => sparseSeries A a T G z) (sparseRepeats A a) := by
  funext z
  simp only [sparseSegment, SmallUniform.rows, List.flatMap_def, List.map_const',
    List.length_range]

theorem sparseSegment_length (A a : ℝ) (T : ℕ → ℕ) (G : ∀ c, Circuit (2*c + T c)) (z : ℕ) :
    (sparseSegment A a T G z).length =
      sparseRepeats A a z * (sparseSeries A a T G z).length := by
  simp only [sparseSegment,List.length_flatten,List.map_replicate,List.sum_replicate,smul_eq_mul]

theorem sparseSegment_lower (A a : ℝ) (T : ℕ → ℕ) (G : ∀ c, Circuit (2*c + T c)) (z : ℕ) :
    sparseRepeats A a z ≤ (sparseSegment A a T G z).length := by
  rw [sparseSegment_length]
  exact Nat.le_mul_of_pos_right _ ((sparseCount_pos z).trans_le (sparseSeries_lower A a T G z))

theorem sparseSegment_uniform (A a : ℝ) (ht : Fast T) (hg : Uniform parameters _ G) :
    Fast (sparseWidth A a T) ∧ Uniform parameters _ (sparseSegment A a T G) ∧
      Uniform parameters _ (fun z => dagger (sparseSegment A a T G z)) := by
  obtain ⟨hw,hs,_⟩ := sparseSeries_uniform A a ht hg
  have hu : Uniform parameters _ (sparseSegment A a T G) := by
    rw [sparseSegment_rows]
    refine SmallUniform.uniform_range _ hw (sparseRepeats_fast A a) ?_ (uniform_reindex hs TMPair.unpair.fst)
    rw [← sparseSegment_rows]
    exact sparseSegment_lower A a T G
  exact ⟨hw,hu,TMAdjoint.uniform_dagger hu⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Vacua Sparse Wires
section

/-! Identify the nonzero clock segment. The same register suffices for
each external clock value and for coherent superpositions. -/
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

open Interlock (Writes)
open ShuffleLift (slot)

abbrev atClock (m k p b : ℕ) :=
  Feed.room m k p b + (m*b + ports k p)

theorem clock_room (n m k p c d h b : ℕ) :
    atClock m k p b + n*span c ≤ space n m k p c d h b := by
  unfold atClock space area rail Clock.width
  have ht := top_room (ports k p) n m c
  unfold Clock.start at ht
  omega

theorem free_writes (n m k p c d h b : ℕ) :
    Writes (atClock m k p b)
      (free (n:=n) (p:=p) (c:=c) m k d h b) := by
  have h₁ := (Writes.refl (n*span c)).prepend (zeros (ports k p))
  rw [Nat.add_zero] at h₁
  have h₂ := h₁.append le_rfl (zeros (m*Clock.digits c))
  have h₃ := h₂.append (Nat.le_add_right _ _) (zeros (m*(span c+Clock.digits c)))
  have h₄ := h₃.append (by omega) (zeros 1)
  have h₅ := h₄.append (by omega) (zeros (m*ClockLift.Cell.head 1 c))
  have h₆ := h₅.append (by omega) (Connect.load k m p d h (zeros _) (zeros _))
  exact (h₆.prepend (zeros (m*b))).prepend (zeros (Feed.room m k p b))

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary

end
end

-- Pulse Slot Vacua Sparse Uniform
section

/-! Reuse the width of the issued sparse step. Neither its internal
scratch parameters nor the gate count of a subroutine have to be
recomputed by the boundary generator. -/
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

open GridPrinter (fadd fmul)
variable {M K P B L C A Q J : ℕ → ℕ}

def initBook (n m k p b q c a N : ℕ) : Circuit (total n m k p b q c a N) :=
  boot n m k p c (b^2) (depth m k b q c N) (occupiedWidth c a)

theorem initBook_length (n m k p b q c a N : ℕ) :
    let V := initBook n m k p b q c a N
    V.length = m ∧ (dagger V).length = m := by
  intro V
  rw [dagger_cost]
  exact ⟨boot_length _ _ _ _ _ _ _ _,boot_length _ _ _ _ _ _ _ _⟩

theorem suffix_fast {X Y : ℕ → ℕ} (hx : Fast X) (hy : Fast (fun z => X z + Y z)) : Fast Y := by
  have ht := RawShuffle.difference hy hx
  simp only [Nat.add_sub_cancel_left] at ht
  exact ht

theorem initBook_uniform (hm : Fast M) (hk : Fast K) (hp : Fast P) (hc : Fast C) (ha : Fast A)
    (ht : Fast (fun z => total (L z) (M z) (K z) (P z) (B z) (Q z) (C z) (A z) (J z))) :
    let U := fun z => initBook (L z) (M z) (K z) (P z) (B z) (Q z) (C z) (A z) (J z)
    Uniform parameters _ U ∧ Uniform parameters _ (fun z => dagger (U z)) := by
  have hk' := Masked.total_fast hk hp (fast_const 0)
  have hw := suffix_fast (Y:=fun z => space (L z) (M z) (K z) (P z) (C z) ((B z)^2)
    (depth (M z) (K z) (B z) (Q z) (C z) (J z)) (occupiedWidth (C z) (A z))) hk' ht
  have hV := uniform_flat (table_uniform hm hk hp (occupiedWidth_fast hc ha))
    (fun z => rail (ports (K z) (P z)) (L z) (M z) (K z) (P z) (C z) ((B z)^2)
      (depth (M z) (K z) (B z) (Q z) (C z) (J z)) (occupiedWidth (C z) (A z))) hw
  have hU := RowMove.beside_uniform hk' hw hV
  exact ⟨hU,TMAdjoint.uniform_dagger hU⟩

theorem atClock_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast B) :
    Fast (fun z => atClock (M z) (K z) (P z) (B z)) :=
  fadd (Feed.room_fast hm hk hp hb) (fadd (fmul hm hb) (Feed.ports_fast hk hp))

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary

end
end

-- Pulse Slot Vacua Sparse States
section

/-! Exact forward and inverse boundary maps. In this representation
the approximation in a coordinate pulse incurs no additional charge
at either boundary, for any auxiliary width. -/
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

open ShuffleLift (slot)

abbrev residue (n m k p b q c a N : ℕ) :=
  space n m k p c (b^2) (depth m k b q c N) (occupiedWidth c a)

def arm (m k b q a N : ℕ) (z : Bits (n*span c)) (v : Space (Masked.total k p 0)) :
    Space (total n m k p b q c a N) :=
  slot (flat (Masked.total k p 0) _)
    (free (p:=p) m k (b^2) (depth m k b q c N) (occupiedWidth c a) z) v

theorem arm_zero (n m k p b q c a N : ℕ) (v : Space (Masked.total k p 0)) :
    arm (p:=p) m k b q a N (zeros (n*span c)) v =
      Model.clean _ (residue n m k p b q c a N) v := by
  erw [arm,free_zero,zero_slot]

theorem enter (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (v : DataState p l l₁) :
    run (initBook n m k p b q c a N)
      (arm m k b q a N z (Masked.loaded k p 0 (register f g v))) =
      store m b q N a P C z f g (PulseSparseBridge.vacuum (2*c) v) :=
  boot_action m b q N a P C z f g v

theorem leave (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (v : DataState p l l₁) :
    run (dagger (initBook n m k p b q c a N))
      (store m b q N a P C z f g (PulseSparseBridge.vacuum (2*c) v)) =
      arm m k b q a N z (Masked.loaded k p 0 (register f g v)) := by
  rw [← enter,run_dagger,LinearIsometryEquiv.symm_apply_apply]

theorem enter_states (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (v : HaarLoops.States l l₁ (2^p) 1) :
    run (initBook n m k p b q c a N)
      (arm m k b q a N z (Masked.loaded k p 0 (registerPair f g v))) =
      store m b q N a P C z f g (PulseSparseBridge.vacuum (2*c) v.val) :=
  enter m b q N a P C z f g v.val

theorem leave_states (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (v : HaarLoops.States l l₁ (2^p) 1) :
    run (dagger (initBook n m k p b q c a N))
      (store m b q N a P C z f g (PulseSparseBridge.vacuum (2*c) v.val)) =
      arm m k b q a N z (Masked.loaded k p 0 (registerPair f g v)) :=
  leave m b q N a P C z f g v.val

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary

end
end

-- Pulse Slot Wire Sparse Layout
section

/-! Exact wiring for selecting one complete block of the physical clock into the sparse bank. No copying gates. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation SmallUniform EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open HaarDynamics (PulseChoice)
open scoped Classical Real
variable {n m k p b c q a j : ℕ} {d w s t r l g e : ℕ}

open OriginalAlphabet.ClockLift
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet.Port (span)
open NandCompiler (ket zeros join)
open Control (flat place pack)
open ShuffleLift (slot slot_ket)
open PulseCompact (beside)
open OriginalAlphabet.Retained
variable {T M H O Z : ℕ → ℕ} {A C a₁ : ℝ} {dual : Bool} {z : ℕ}
variable {G : ∀ c, Circuit (2*c + T c)}

def sparseExchange (n s t r : ℕ) : Equiv.Perm (Fin n) :=
  if h : t+r ≤ s ∧ s+r ≤ n then
    { toFun := fun i => ⟨Interlock.address s t r i.val, by unfold Interlock.address; split_ifs <;> omega⟩
      invFun := fun i => ⟨Interlock.address s t r i.val, by unfold Interlock.address; split_ifs <;> omega⟩
      left_inv := fun i => Fin.ext (Interlock.restore h.1 i.val)
      right_inv := fun i => Fin.ext (Interlock.restore h.1 i.val) }
  else Equiv.refl _

def sparseJoin (d e w t s r : ℕ) : Layout (d+e+w) (d+w) e :=
  (ActiveKeys.appendLayout (flat d e) w).trans (sparseExchange (d+e+w) (d+e+s) (d+t) r)

def sparseData (z : ℕ) := Masked.total (Fan.Request.limit z) (Fan.Request.exponent z) 0

def sparseResidue (A a : ℝ) (T : ℕ → ℕ) (z : ℕ) :=
  Basis.SparseBoundary.residue (sparseCount z) (Fan.Request.slots z) (Fan.Request.limit z)
    (Fan.Request.exponent z) (ClockLift.Request.capacity z) (ClockLift.Request.rounds z)
    (Fan.Request.depth A a z) (T (Fan.Request.depth A a z)) (Device.tapeWidth A a z)

def sparseClock (A a : ℝ) (T : ℕ → ℕ) (z : ℕ) :=
  Basis.SparseBoundary.atClock (Fan.Request.slots z) (Fan.Request.limit z)
    (Fan.Request.exponent z) (occupiedWidth (Fan.Request.depth A a z) (T (Fan.Request.depth A a z)))

def sparseBlock (A a : ℝ) (z : ℕ) := sparseCount z * span (Fan.Request.depth A a z)

def sparseBase (A a : ℝ) (dual : Bool) (z h o : ℕ) :=
  (h*All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z))+o)*sparseBlock A a z

def sparsePort (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ) :=
  M z + Port.size A C a dual (Fan.Request.input z)

def sparseExtent (A C a : ℝ) (dual : Bool) (M T : ℕ → ℕ) (z : ℕ) :=
  sparseData z + sparsePort A C a dual M z + sparseResidue A a T z

def sparseLayout (A C a : ℝ) (dual : Bool) (M T : ℕ → ℕ) (z h o : ℕ) :
    Layout (sparseExtent A C a dual M T z) (sparseWidth A a T z) (sparsePort A C a dual M z) :=
  sparseJoin (sparseData z) (sparsePort A C a dual M z) (sparseResidue A a T z)
    (M z + (Fan.Request.prefixSize A C a dual z + sparseBase A a dual z h o))
    (sparseClock A a T z) (sparseBlock A a z)

def sparseArm (A C a : ℝ) (dual : Bool) (M T : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z : ℕ) : Circuit (sparseExtent A C a dual M T z) :=
  place (flat _ (sparseResidue A a T z)) (beside (sparseData z) (beside (M z)
    (ActiveKeys.clockCircuit A C a dual Q (Fan.Request.input z))))

def sparseClocked (A C a : ℝ) (dual : Bool) (M T : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z h o : ℕ) (V : Circuit (sparseWidth A a T z)) : Circuit (sparseExtent A C a dual M T z) :=
  Interlock.close (sparseArm A C a dual M T Q z) (place (sparseLayout A C a dual M T z h o) V)

def sparseInlet (A C a : ℝ) (dual : Bool) (M T : ℕ → ℕ) (z : ℕ) (u : Bits (M z))
    (t : Bits (Timed.clock A C (Fan.Request.input z))) (x : Space (sparseData z)) :
    Space (sparseExtent A C a dual M T z) :=
  Model.clean _ (sparseResidue A a T z) (slot (flat _ (sparsePort A C a dual M z))
    (join u (join (ActiveKeys.clockReady A C a dual (Fan.Request.input z) t)
      (zeros (Port.extra A C a dual (Fan.Request.input z))))) x)

def sparseState (A a : ℝ) (T : ℕ → ℕ) (z : ℕ) (bank : Bits (sparseBlock A a z))
    (x : Space (sparseData z)) : Space (sparseWidth A a T z) :=
  Basis.SparseBoundary.arm (p:=Fan.Request.exponent z) (n:=sparseCount z)
    (c:=Fan.Request.depth A a z) (Fan.Request.slots z) (Fan.Request.limit z)
    (ClockLift.Request.capacity z) (ClockLift.Request.rounds z) (T (Fan.Request.depth A a z))
    (Device.tapeWidth A a z) bank x

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end
