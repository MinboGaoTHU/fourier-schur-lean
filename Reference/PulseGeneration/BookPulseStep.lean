import Reference.PulseGeneration.BookTapeView
import Reference.SparsePulses.SampleFull
import Reference.AlphabetCircuits.InterlockApplication
import Reference.PulseGeneration.PathSwitch
import Reference.PulseGeneration.RouteInsertRateDense
import Reference.AlphabetCircuits.ActiveKeysPaidLeft

-- Digital Pulse Edge TM Book Pulse Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖store m b q N a P C z f g x‖ = ‖PulseSparseBridge.project m x‖ := by sorry

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Step Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖run U (E x) - E w‖ ≤ 2 * (m * (10 * prepError c 1 1)) * ‖F x‖ + G (F x) (F w) := by sorry

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Step Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (tail r x + G (F x) (F w) + 2 * (m * (10 * prepError c 1 1)) * ‖x‖)^2 := by sorry

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Head Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    lowAddr k p side i.val = ((wireLow n m k p c d h b side).symm i).val := by sorry

theorem high_eq (n m k p c d h b : ℕ) (side : Bool) (i : Fin (width n m k p c d h b)) :
    highAddr m k p b side i.val = ((wireHigh n m k p c d h b side).symm i).val := by sorry

include hk hp in
theorem ports_fast : Fast (fun z => ports (K z) (P z)) := by sorry

include hk hp in
theorem low_fast (hr : Fast R') :
    Fast (fun z : ℕ × ℕ => lowAddr (K z.1) (P z.1) (R' z.1) z.2) := by sorry

include hm hk hp ha in
theorem offset_fast : Fast (fun z => offset (M z) (K z) (P z) (A₁ z)) := by sorry

include hm hk hp ha in
theorem high_fast (hr : Fast R') :
    Fast (fun z : ℕ × ℕ => highAddr (M z.1) (K z.1) (P z.1) (A₁ z.1) (R' z.1) z.2) := by sorry

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Head TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem space_fast : Fast (fun z => space (N₀ z) (M z) (K z) (P z) (C z) (D₀ z) (H₀ z) (A₁ z)) := by sorry

theorem width_fast : Fast (fun z => width (N₀ z) (M z) (K z) (P z) (C z) (D₀ z) (H₀ z) (A₁ z)) := by sorry

theorem enclosed_uniform (hr : Fast R')
    {D : ∀ z, Circuit (space (N₀ z) (M z) (K z) (P z) (C z) (D₀ z) (H₀ z) (A₁ z))}
    (hD : Uniform parameters _ D) :
    Uniform parameters _ (fun z => enclosed (N₀ z) (M z) (K z) (P z) (C z)
      (D₀ z) (H₀ z) (A₁ z) (R' z) (D z)) := by sorry

theorem switched_uniform (hk₀ : ∀ z, 0 < K z)
    (hy : Fast (fun z => (Y₁ z).1)) (hv : Fast (fun z => (Y₁ z).2.1))
    {D : ∀ z, Circuit (space (N₀ z) (M z) (K z) (P z) (C z) (D₀ z) (H₀ z) (A₁ z))}
    (hD : Uniform parameters _ D) :
    Uniform parameters _ (fun z => switched (N₀ z) (M z) (K z) (P z) (C z)
      (D₀ z) (H₀ z) (A₁ z) (Y₁ z) (D z)) := by sorry

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Step TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast W₁ ∧ Uniform parameters W₁ V₁ ∧ Uniform parameters W₁ (fun z => dagger (V₁ z)) := by sorry

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Step Builtin
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast W₁ ∧ Uniform parameters W₁ V₁ ∧ Uniform parameters W₁ (fun z => dagger (V₁ z)) := by sorry

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Step Calls
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (hU : Trace F U j) : Trace F (switched n m k p c d h b y U) j := by sorry

theorem switch_cost (y : PulseChoice) (U : Circuit (space n m k p c d h b)) :
    (switched n m k p c d h b y U).length ≤ U.length + 2*k*(p+20) := by sorry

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
      (dagger V).length = V.length := by sorry

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Storage Metric
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    write E (x-w) = write E x - write E w := by sorry

theorem store_sub (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (x w : Vec p l l₁ (2*c)) :
    store m b q N a P C z f g x - store m b q N a P C z f g w =
      store m b q N a P C z f g (x-w) := by sorry

theorem difference_small {x w : Vec p l l₁ κ} (hx : Small m x) (hw : Small m w) : Small m (x-w) := by sorry

theorem distance (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) {x w : Vec p l l₁ (2*c)} (hx : Small m x) (hw : Small m w) :
    let E := store m b q N a P C z f g
    ‖E x - E w‖ = ‖x-w‖ := by sorry

theorem distance_vacuum (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (x : Vec p l l₁ (2*c)) (v : DataState p l l₁) (hr : r ≤ m) :
    let E := store m b q N a P C z f g
    let u := PulseSparseBridge.vacuum (2*c) v
    ‖E u - E (PulseSparseBridge.project r x)‖ ^ 2 + tail r x ^ 2 = ‖u - x‖ ^ 2 := by sorry

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Pulse Slot Vacua Sparse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    slice (PulseSparseBridge.vacuum κ v) u = if u = 0 then v else 0 := by sorry

theorem register_zero (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁) :
    register f g 0 = 0 := by sorry

theorem store_vacuum (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (v : DataState p l l₁) :
    store m b q N a P C z f g (PulseSparseBridge.vacuum (2*c) v) =
      insert m k (b^2) (depth m k b q c N) z (fun _ => zeros (occupiedWidth c a))
        (Masked.loaded k p 0 (register f g v)) := by sorry

theorem store_states (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (v : HaarLoops.States l l₁ (2^p) 1) :
    store m b q N a P C z f g (PulseSparseBridge.vacuum (2*c) v.val) =
      insert m k (b^2) (depth m k b q c N) z (fun _ => zeros (occupiedWidth c a))
        (Masked.loaded k p 0 (registerPair f g v)) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary

end
end

-- Digital Pulse Edge TM Book Series
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    PulseSparse.rows m v (support v) = fun _ => PulseSparse.blank p b := by sorry

theorem blank_bits (m p b j : ℕ) :
    imageBits (fun _ : Fin m => PulseSparse.blank p b) false j =
      if j < m*(p+1) then decide (p = j % (p+1)) else false := by sorry

theorem header (m p b j : ℕ) :
    glue (size m p b) (imageBits (fun _ : Fin m => PulseSparse.blank p b) false)
        (fun _ => false) j = true ↔
      j < m*(p+1) ∧ p = j % (p+1) := by sorry

theorem state_head (s w t : ℕ) (f : ℕ → Bool) (i : Fin (GroupFlat.width s w t)) :
    GroupFlat.state s w t (fun _ => false) f (fun _ => false) i = true ↔
      s ≤ i.val ∧ i.val-s < w ∧ f (i.val-s) = true := by sorry

def position (s p r : ℕ) := s + r*(p+1) + p

theorem high_iff (s p m j : ℕ) :
    (s ≤ j ∧ j-s < m*(p+1) ∧ p = (j-s) % (p+1)) ↔
      ∃ i < m, j = position s p i := by sorry

theorem stowed_high (m k p b : ℕ) (j : Fin (Feed.room m k p b)) :
    stowed m k (zeros (ports k p)) (fun _ => zeros b) j = true ↔
      ∃ i < m, j.val = position (ports k p) p i := by sorry

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary

end
end

-- Pulse Slot Wire Sparse Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    0 < (Basis.step k p b q c a y u hm i h f).length := by sorry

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
        (h z) (F z) := by sorry

theorem sparseRows_charge (hn : ∀ z, 0 < N z) (hm : ∀ z, 1 ≤ M z)
    (h : ∀ z, Idle.input (B z) (C z) ≤ J z) (hk : ∀ z, 0 < K z) (z : ℕ) :
    N z ≤ (SmallUniform.rows (sparseRows hn hm h K P Q Y U F) N z).length := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Vacua Sparse Sentinels
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ports k p + m*(p+1) ≤ Feed.room m k p b := by sorry

def pin (m k p b j : ℕ) : Fin (Feed.room m k p b) :=
  ⟨position (ports k p) p j % Feed.room m k p b,
    Nat.mod_lt _ (lt_of_lt_of_le (by decide : 0 < (3:ℕ)) (SmallUniform.flat_minimum _ _ _))⟩

theorem pin_at (k p b : ℕ) {i : ℕ} (hi : i < m) :
    (pin m k p b i).val = position (ports k p) p i := by sorry

def paint (m k p b r : ℕ) : Circuit (Feed.room m k p b) :=
  (List.range r).flatMap fun j => [bitNot (pin m k p b j)]

def headBits (m k p b r : ℕ) : Bits (Feed.room m k p b) :=
  fun j => decide (∃ i < r, j.val = position (ports k p) p i)

theorem at_head (m k p b r : ℕ) (j : Fin (Feed.room m k p b)) :
    headBits m k p b r j = true ↔ ∃ i < r, j.val = position (ports k p) p i := by sorry

theorem paint_update (k p b : ℕ) {r : ℕ} (hr : r < m) :
    flipAt (pin m k p b r) (headBits m k p b r) = headBits m k p b (r+1) := by sorry

theorem paint_action (k p b : ℕ) {r : ℕ} (hr : r ≤ m) :
    run (paint m k p b r) (ket (zeros _)) = ket (headBits m k p b r) := by sorry

theorem table_action (m k p b : ℕ) :
    run (paint m k p b m) (ket (zeros _)) =
      ket (stowed m k (zeros (ports k p)) (fun _ => zeros b)) := by sorry

theorem paint_length (m k p b r : ℕ) : (paint m k p b r).length = r := by sorry

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary

end
end

-- Pulse Slot Wire Sparse Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast W ∧ Uniform parameters W V ∧ Uniform parameters W (fun z => dagger (V z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Vacua Sparse Dock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    free (p:=p) m k d h b (zeros (n*span c)) = zeros _ := by sorry

def boot (n m k p c d h b : ℕ) : Circuit (width n m k p c d h b) :=
  beside (Masked.total k p 0)
    (place (flat _ (rail (ports k p) n m k p c d h b)) (paint m k p b m))

theorem boot_length (n m k p c d h b : ℕ) : (boot n m k p c d h b).length = m := by sorry

theorem slot_side {V : Circuit b} {x y : Bits b} (hv : run V (ket x) = ket y)
    (v : Space n) :
    run (beside n V) (slot (flat n b) x v) = slot (flat n b) y v := by sorry

theorem zero_slot (v : Space n) (a : ℕ) :
    slot (flat n a) (zeros a) v = Model.clean n a v := by sorry

theorem boot_insert (m k d h b : ℕ) (z : Bits (n*span c)) (v : Space (Masked.total k p 0)) :
    run (boot n m k p c d h b) (slot (flat (Masked.total k p 0) _)
      (free (p:=p) m k d h b z) v) = insert m k d h z (fun _ => zeros b) v := by sorry

theorem boot_action (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (v : DataState p l l₁) :
    run (boot n m k p c (b^2) (depth m k b q c N) (occupiedWidth c a))
      (slot (flat (Masked.total k p 0) _)
        (free (p:=p) m k (b^2) (depth m k b q c N) (occupiedWidth c a) z)
        (Masked.loaded k p 0 (register f g v))) =
      store m b q N a P C z f g (PulseSparseBridge.vacuum (2*c) v) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary

end
end

-- Pulse Slot Wire Sparse Series
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem sparseCount_fast : Fast sparseCount := by sorry

theorem sparseCount_pos (z : ℕ) : 0 < sparseCount z := by sorry

theorem sparse_slots {z : ℕ} (hs : Fan.Request.limit z < 2 ^ Fan.Request.exponent z) :
    Fan.Request.slots z = sparseCount z * Fan.Request.limit z := by sorry

theorem sparseChoice_aux (hL : Fast N) (g : ℕ → ℕ → PulseChoice)
    (hg : Fast (fun t : ℕ × ℕ => g t.1 t.2)) : Fast (fun t : ℕ × ℕ => g (N t.1) t.2) := by sorry

theorem sparseChoice_fast : Fast (fun t : ℕ × ℕ => sparseChoice t.1 t.2) := by sorry

theorem sparseSeries_lower (A a : ℝ) (T : ℕ → ℕ) (G : ∀ c, Circuit (2*c + T c)) (z : ℕ) :
    sparseCount z ≤ (sparseSeries A a T G z).length := by sorry

theorem sparseSeries_uniform (A a : ℝ) (ht : Fast T) (hg : Uniform parameters _ G) :
    Fast (sparseWidth A a T) ∧ Uniform parameters _ (sparseSeries A a T G) ∧
      Uniform parameters _ (fun z => dagger (sparseSeries A a T G z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Vacua Sparse TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Uniform parameters _ (fun z => paint (M z) (K z) (P z) (B z) (M z)) := by sorry

theorem boot_uniform (hn : Fast L) (hm : Fast M) (hk : Fast K) (hp : Fast P)
    (hc : Fast C) (hd : Fast D) (hh : Fast H) (hb : Fast B) :
    let U := fun z => boot (L z) (M z) (K z) (P z) (C z) (D z) (H z) (B z)
    Uniform parameters _ U ∧ Uniform parameters _ (fun z => dagger (U z)) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary

end
end

-- Pulse Slot Wire Sparse Segment
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem sparseRepeats_pos (A a : ℝ) (z : ℕ) : 1 ≤ sparseRepeats A a z := by sorry

theorem sparseRepeats_fast (A a : ℝ) : Fast (sparseRepeats A a) := by sorry

theorem sparseSegment_rows (A a : ℝ) (T : ℕ → ℕ) (G : ∀ c, Circuit (2*c + T c)) :
    sparseSegment A a T G =
      SmallUniform.rows (fun z _ => sparseSeries A a T G z) (sparseRepeats A a) := by sorry

theorem sparseSegment_length (A a : ℝ) (T : ℕ → ℕ) (G : ∀ c, Circuit (2*c + T c)) (z : ℕ) :
    (sparseSegment A a T G z).length =
      sparseRepeats A a z * (sparseSeries A a T G z).length := by sorry

theorem sparseSegment_lower (A a : ℝ) (T : ℕ → ℕ) (G : ∀ c, Circuit (2*c + T c)) (z : ℕ) :
    sparseRepeats A a z ≤ (sparseSegment A a T G z).length := by sorry

theorem sparseSegment_uniform (A a : ℝ) (ht : Fast T) (hg : Uniform parameters _ G) :
    Fast (sparseWidth A a T) ∧ Uniform parameters _ (sparseSegment A a T G) ∧
      Uniform parameters _ (fun z => dagger (sparseSegment A a T G z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Vacua Sparse Wires
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    atClock m k p b + n*span c ≤ space n m k p c d h b := by sorry

theorem free_writes (n m k p c d h b : ℕ) :
    Writes (atClock m k p b)
      (free (n:=n) (p:=p) (c:=c) m k d h b) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary

end
end

-- Pulse Slot Vacua Sparse Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    V.length = m ∧ (dagger V).length = m := by sorry

theorem suffix_fast {X Y : ℕ → ℕ} (hx : Fast X) (hy : Fast (fun z => X z + Y z)) : Fast Y := by sorry

theorem initBook_uniform (hm : Fast M) (hk : Fast K) (hp : Fast P) (hc : Fast C) (ha : Fast A)
    (ht : Fast (fun z => total (L z) (M z) (K z) (P z) (B z) (Q z) (C z) (A z) (J z))) :
    let U := fun z => initBook (L z) (M z) (K z) (P z) (B z) (Q z) (C z) (A z) (J z)
    Uniform parameters _ U ∧ Uniform parameters _ (fun z => dagger (U z)) := by sorry

theorem atClock_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast B) :
    Fast (fun z => atClock (M z) (K z) (P z) (B z)) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary

end
end

-- Pulse Slot Vacua Sparse States
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      Model.clean _ (residue n m k p b q c a N) v := by sorry

theorem enter (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (v : DataState p l l₁) :
    run (initBook n m k p b q c a N)
      (arm m k b q a N z (Masked.loaded k p 0 (register f g v))) =
      store m b q N a P C z f g (PulseSparseBridge.vacuum (2*c) v) := by sorry

theorem leave (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (v : DataState p l l₁) :
    run (dagger (initBook n m k p b q c a N))
      (store m b q N a P C z f g (PulseSparseBridge.vacuum (2*c) v)) =
      arm m k b q a N z (Masked.loaded k p 0 (register f g v)) := by sorry

theorem enter_states (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (v : HaarLoops.States l l₁ (2^p) 1) :
    run (initBook n m k p b q c a N)
      (arm m k b q a N z (Masked.loaded k p 0 (registerPair f g v))) =
      store m b q N a P C z f g (PulseSparseBridge.vacuum (2*c) v.val) := by sorry

theorem leave_states (m b q N a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (v : HaarLoops.States l l₁ (2^p) 1) :
    run (dagger (initBook n m k p b q c a N))
      (store m b q N a P C z f g (PulseSparseBridge.vacuum (2*c) v.val)) =
      arm m k b q a N z (Masked.loaded k p 0 (registerPair f g v)) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary

end
end

-- Pulse Slot Wire Sparse Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
