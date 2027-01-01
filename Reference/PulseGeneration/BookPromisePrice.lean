import Reference.PulseCircuits.VacuaSparseOrbit
import Reference.TensorPowers.Action

-- Digital Pulse Edge TM Book Promise Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single sparse pulse combines all digital group errors with the actual four-axis coordinate preparation and its inverse. -/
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

def chargePrice (m p d : ℕ) (A L : ℝ) :=
  ((2^p:ℕ):ℝ)*Real.exp (-A*L) + 2*(m*(10*prepError d 1 1))

theorem chargePrice_nonneg (m p d : ℕ) (A L : ℝ) : 0 ≤ chargePrice m p d A L := by sorry

set_option maxHeartbeats 1400000 in
theorem promise_delta
    (hk : 0 < k) (hm : k ≤ m) (hf : l ≤ k) (hg : l₁ ≤ k)
    (hb : 2 ≤ b) (hq : 0 < q₀) (hA : 0 < A') (ha : 2 ≤ a') (hL : 1 ≤ C')
    (hu : 7*((A'+2+4*a'+2)/Real.log 2+4) ≤ C')
    (he : (b:ℝ) ≤ Real.exp (a'*C')) (hq' : (q₀:ℝ) ≤ Real.exp (a'*C'))
    (h : Idle.input b (Arithmetic.digits A' a' C') ≤ N)
    (T : Circuit N) (ht : Valid hb (Arithmetic.digits A' a' C') T
      ((2:ℝ)^Arithmetic.digits A' a' C')⁻¹)
    (dual : Bool) (y : PulseChoice) (hu' : |t₀| ≤ 1)
    (v : HaarPulse.Pulse.W l l₁ (2^p) 1)
    (hv : Promise l l₁ (show 2*1 ≤ b from hb) (chosen 1 ⟨p,rfl⟩ dual y)
      q₀ (Deploy.fractionAt (Arithmetic.digits A' a' C')) t₀ v)
    (P : Circuit (gridBits 1 1 (2*Arithmetic.digits A' a' C'))) :
    let d := Arithmetic.digits A' a' C'
    let e := padding b d N
    let f := refBound hk hm hf b q₀ d e
    let g := refBound hk hm hg b q₀ d e
    let R := reference m k b q₀ d (branch h T)
    let op := chosen 1 ⟨p,rfl⟩ dual y
    let w := (op.groupH l l₁).U t₀ v
    let F := PulseSparseSample.words (wordGate p l l₁ y)
    let J := digitalError (m:=referenceSize k m) (B:=b^2) (κ:=2*d) (τ:=ticks d) (k:=l) (l:=l₁)
      k f g R R P dual y (clockWord (ticks d) t₀)
    J (F (readWave P y v)) (F (readWave P y w)) + 2 * (m * (10 * prepError d 1 1)) * ‖readWave P y v‖ ≤
      ‖v‖ * chargePrice m p d A' C' := by sorry

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fine Signals
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The general pulse retains all 2c+4 fractional digits. A single fan-out copies them into all matrix ports. -/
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

namespace Fine
open ClockLift (carry pre bits data data_at arrays)
open NandCompiler (clean_ket)
open GridTensorCore (read_at)

theorem fits (c : ℕ) : span (ticks c) ≤ 2*span c := by sorry

def fill (a : Header (ticks c)) : Bits (2*span c) :=
  fun j => if hj : j.val < span (ticks c) then bits a ⟨j.val,hj⟩ else false

theorem filled (a : Header (ticks c)) (j : Fin (span (ticks c))) :
    fill a (Fin.castLE (fits c) j) = bits a j := by sorry

def addr (s c r : ℕ) (j : Fin m) (i : Fin (span (ticks c)+r)) :
    Fin (pre s 2 m c r) :=
  Sum.elim (fun k => NandCompiler.left _ _ (NandCompiler.right s (2*span c) (Fin.castLE (fits c) k)))
    (Fan.fromGrid s 2 (span c) j)
    ((finSumFinEquiv : Fin (span (ticks c)) ⊕ Fin r ≃ _).symm i)

def bus (s m c r : ℕ) (i : Fin (m*(span (ticks c)+r))) :
    Fin (carry (pre s 2 m c r) m (span c+r)) :=
  let pos := (Hot.rows m (span (ticks c)+r)).symm i
  NandCompiler.left _ _ (NandCompiler.left _ _ (addr s c r pos.1 pos.2))

def latch (x : Bits s) (z : Bits (2*span c)) (u : Fin m → Bits r) :
    Bits (carry (pre s 2 m c r) m (span c+r)) :=
  join (join (join (join x z) (ClockLift.bundle u)) (zeros (m*(span c+r)))) (zeros 1)

theorem bus_word (x : Bits s) (a : Header (ticks c)) (u : Fin m → Bits r) :
    latch x (fill a) u ∘ bus s m c r = data a u := by sorry

end Fine

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fine Receipt
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The full-precision release has an explicit action and a static number of CNOTs. -/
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

namespace Fine
open ClockLift (carry pre bits data data_at arrays)
open NandCompiler (clean_ket)
open GridTensorCore (read_at)

def release (s c r : ℕ) (hm : 1 ≤ m) :=
  Port.program (ClockLift.positive hm c r) (bus s m c r)

theorem release_cost (s c r : ℕ) (hm : 1 ≤ m) :
    (release s c r hm).length = m*(span (ticks c)+r) := by sorry

def retained (v : Bits s) (z : Bits (2*span c)) (u : Fin m → Planes r (2*c)) :
    Bits (ClockLift.Active.offset s 2 m r c) := latch v z (arrays u)

theorem retained_eq (v w : Bits s) (z : Bits (2*span c)) (u u' : Fin m → Planes r (2*c)) :
    retained v z u = retained w z u' ↔ v = w ∧ u = u' := by sorry

theorem receipt (hm : 1 ≤ m) (v : Bits s) (a : Header (ticks c)) (u : Fin m → Planes r (2*c)) :
    run (release s c (bytes r (2*c)) hm) (withPort v (fill a) u) =
      slot (flat (ClockLift.Active.offset s 2 m r c) (m*ClockLift.Cell.head r c))
        (data a (arrays u)) (ket (retained v (fill a) u)) := by sorry

end Fine

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fine Index
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Addresses are arithmetic in the row and the contiguous bit index, independent of the retained time. -/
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

namespace Fine
open ClockLift (carry pre bits data data_at arrays)
open NandCompiler (clean_ket)
open GridTensorCore (read_at)

theorem addr_val (s c r : ℕ) (j : Fin m) (i : Fin (span (ticks c)+r)) :
    (addr s c r j i).val =
      if i.val < span (ticks c) then s+i.val else
        s+2*span c+(i.val-span (ticks c)+r*j.val) := by sorry

def position (s c r i : ℕ) :=
  let h := span (ticks c)
  let n := h+r
  if i%n < h then s+i%n else s+2*span c+(i%n-h+r*(i/n))

theorem bus_val (s c r : ℕ) (i : Fin (m*(span (ticks c)+r))) :
    (bus s m c r i).val = position s c r i.val := by sorry

theorem position_fast (hs : Fast S₀) (hc : Fast C) (hr : Fast R₀) (hi : Fast I) :
    Fast (fun z => position (S₀ z) (C z) (R₀ z) (I z)) := by sorry

end Fine

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Small Uniform Chronology Multiset Copy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exactly one CNOT for every retained letter bit -/
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join ket zeros)
open SchurVariableSlice (Sorted W src dst)
open SchurFront (VariableInput)
open GateBounds hiding bits
open Tableaux (FourierLabel Perm Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open Control GridFlagAux ShuffleLift
open SmallValid (bits)
open SchurControl (carry)
open SchurVariable (R padKey)
open scoped Classical InnerProductSpace
variable {n m N w k t p q a b d i j z : ℕ} {v : ℕ → Bool} {δ : ℝ}
variable {X Y Z : ℕ → ℕ} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
open LabelConversion (digits)
open SchurPad (Digit raw full state)
open DecodeWiring (Slot)
variable {D E : ℕ → ℕ} {J U : ℕ → ℕ → ℕ} {rev : Bool} {P : Pairs n}
open SchurTrim (Label)
open SchurPadBack (amp padded reg plain)
open SchurPadLabel (extend)
variable {F : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {ε : ℝ}

open ShuffleRow (Row Contents)
open Coset (amp symmetric fullJ)
open SchurBack (UnitInput)
variable {ψ : Row n d}

section
open NandCompiler (left right join_left join_right bits_ext separate)
open Toffoli

def msCopyStep (hw : 0<w) (j : ℕ) : Circuit (w+w) :=
  let i := positiveClamp hw j
  [controlNot (left w w i) (right w w i) (separate w w i i)]

def msCopy (hw : 0<w) : Circuit (w+w) := (List.range w).flatMap (msCopyStep hw)

theorem msCopy_length (hw : 0<w) : (msCopy hw).length = w := by sorry

theorem msCopyGate_print (hf : Fast f) (hg : Fast g) (hw : ∀ i, 0<f i) :
    Uniform parameters (fun i => f i+f i) (fun i => msCopyStep (hw i) (g i)) := by sorry

theorem msCopy_print (hf : Fast f) (hw : ∀ i, 0<f i) :
    Uniform parameters (fun i => f i+f i) (fun i => msCopy (hw i)) := by sorry

def msCopyPart (x : Bits w) (j : ℕ) : Bits (w+w) :=
  join x (fun i => if i.val<j then x i else false)

theorem msCopyStep_run (hw : 0<w) (x : Bits w) (j : Fin w) :
    run (msCopyStep hw j.val) (ket (msCopyPart x j.val)) =
      ket (msCopyPart x (j.val+1)) := by sorry

theorem msCopy_run (hw : 0<w) (x : Bits w) :
    run (msCopy hw) (ReachPad (Nat.le_add_right w w) (ket x)) =
      ReachPad (le_refl (w+w)) (ket (join x x)) := by sorry

end

def msPacket (ψ : Row n d) (μ : Contents n d) : Row n d := EuclideanSpace.single μ (ψ μ)

theorem msPacket_val (ψ : Row n d) (μ ν : Contents n d) :
    msPacket ψ μ ν = if ν=μ then ψ μ else 0 := by sorry

theorem msPacket_norm (ψ : Row n d) :
    ∑ μ, ‖msPacket ψ μ‖^2 = ‖ψ‖^2 := by sorry

theorem msPacket_start (ψ : Row n d) (μ : Contents n d) :
    msStart (msPacket ψ μ) = ψ μ • ket (msRaw μ.val) := by sorry

abbrev msPairWidth (n d : ℕ) := digitLength n d + digitLength n d

def msDouble (ψ : Row n d) : Space (msPairWidth n d) :=
  SchurControl.store (msKeys n d) (fun μ => msStart (msPacket ψ μ))

def msSaved (ψ : Row n d) : Space (msPairWidth n d) :=
  SchurControl.store (msKeys n d) (fun μ => msFinish (msPacket ψ μ))

theorem msCopy_packet (hw : 0<digitLength n d) (ψ : Row n d) :
    run (msCopy hw) (ReachPad (Nat.le_add_right _ _) (msStart ψ)) =
      ReachPad (le_refl (msPairWidth n d)) (msDouble ψ) := by sorry

theorem msJoint_packet (hd : 2≤d) (hq : 0<q) (ψ : Row n d) :
    ‖run (carry (digitLength n d) (msAll n d q))
      (ReachPad (Nat.add_le_add_left (msAll_fit n d q) _) (msDouble ψ)) -
     ReachPad (Nat.add_le_add_left (msAll_fit n d q) _) (msSaved ψ)‖ ≤ 1/(q:ℝ)*‖ψ‖ := by sorry

def msPositiveWidth (n d q : ℕ) :=
  msPairWidth n d + (digitLength n d + msShuffleWidth n d q)

def msPositive (hw : 0<digitLength n d) (q : ℕ) : Circuit (msPositiveWidth n d q) :=
  pvTie (msCopy hw) (carry (digitLength n d) (msAll n d q))

theorem msPositiveFit (n d q : ℕ) : msPairWidth n d ≤ msPositiveWidth n d q := by sorry

theorem msPositive_run (hw : 0<digitLength n d) (hd : 2≤d) (hq : 0<q) (ψ : Row n d) :
    ‖run (msPositive hw q)
      (ReachPad ((Nat.le_add_right ..).trans (msPositiveFit n d q)) (msStart ψ)) -
      ReachPad (msPositiveFit n d q) (msSaved ψ)‖ ≤ 1/(q:ℝ)*‖ψ‖ := by sorry

def msRetainWidth (n d q : ℕ) :=
  pvSelectWidth (decide (n=0)) (msPairWidth n d) (msPositiveWidth (max 1 n) d q)

theorem msWord_pos (hn : 0<n) (hd : 2≤d) : 0<digitLength n d := by sorry

def msRetain (n : ℕ) (hd : 2≤d) (q : ℕ) : Circuit (msRetainWidth n d q) :=
  pvSelect (decide (n=0)) ([] : Circuit (msPairWidth n d))
    (msPositive (msWord_pos (le_max_left 1 n) hd) q)

theorem msRetainOut (n d q : ℕ) : msPairWidth n d ≤ msRetainWidth n d q := by sorry

theorem msRetainIn (n d q : ℕ) : digitLength n d ≤ msRetainWidth n d q := by sorry

theorem msSaved_zero (ψ : Row 0 d) :
    ReachPad (Nat.le_add_right (digitLength 0 d) (digitLength 0 d)) (msStart ψ) =
      ReachPad (le_refl (msPairWidth 0 d)) (msSaved ψ) := by sorry

def msRetainActs (ψ : Row n d) (q : ℕ) (C : Circuit N) :=
  ∃ h : msPairWidth n d ≤ N,
    ‖run C (ReachPad ((Nat.le_add_right ..).trans h) (msStart ψ)) -
      ReachPad h (msSaved ψ)‖ ≤ 1/(q:ℝ)*‖ψ‖

theorem msRetainActs_select (ψ : Row n d) (q : ℕ) (t : Bool) (A : Circuit k) (D : Circuit m)
    (hA : t=true → msRetainActs ψ q A) (hD : t=false → msRetainActs ψ q D) :
    msRetainActs ψ q (pvSelect t A D) := by sorry

theorem msRetain_acts (hd : 2≤d) (hq : 0<q) (ψ : Row n d) :
    msRetainActs ψ q (msRetain n hd q) := by sorry

theorem msRetain_run (hd : 2≤d) (hq : 0<q) (ψ : Row n d) :
    ‖run (msRetain n hd q) (ReachPad (msRetainIn n d q) (msStart ψ)) -
      ReachPad (msRetainOut n d q) (msSaved ψ)‖ ≤ 1/(q:ℝ)*‖ψ‖ := by sorry

theorem msRetain_reverse (hd : 2≤d) (hq : 0<q) (ψ : Row n d) :
    ‖run (dagger (msRetain n hd q)) (ReachPad (msRetainOut n d q) (msSaved ψ)) -
      ReachPad (msRetainIn n d q) (msStart ψ)‖ ≤ 1/(q:ℝ)*‖ψ‖ := by sorry

theorem msRetainWidth_fast (hf : Fast f) (hg : Fast g) (hh : Fast h) :
    Fast (fun j => msRetainWidth (f j) (g j) (h j)) := by sorry

theorem msRetain_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hd : ∀ i, 2≤g i) :
    Uniform parameters (fun j => msRetainWidth (f j) (g j) (h j))
      (fun j => msRetain (f j) (hd j) (h j)) := by sorry

theorem msRetain_reverse_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hd : ∀ i, 2≤g i) :
    Uniform parameters (fun j => msRetainWidth (f j) (g j) (h j))
      (fun j => dagger (msRetain (f j) (hd j) (h j))) := by sorry

theorem msPositive_bound (hw : 0<digitLength n d) (hd : 2≤d) (q : ℕ) :
    msPositiveWidth n d q + (msPositive hw q).length ≤
      10000000004*cosetFrontScale n d (2*q) := by sorry

theorem msRetain_bound (n : ℕ) (hd : 2≤d) (q : ℕ) :
    msRetainWidth n d q + (msRetain n hd q).length ≤
      10000000004*cosetFrontScale n d (2*q) := by sorry

end FourierSchur.SmallUniform

end
end

-- Digital Pulse Edge TM Book Fine Printer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The full-precision command release is uniformly printed on binary requests. -/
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

namespace Fine
open ClockLift (carry pre bits data data_at arrays)
open NandCompiler (clean_ket)
open GridTensorCore (read_at)

theorem release_uniform (hs : Fast S₀) (hm : Fast M) (hc : Fast C) (hr : Fast R₀)
    (hm₁ : ∀ z, 1 ≤ M z) :
    Generation.Uniform parameters
      (fun z => carry (pre (S₀ z) 2 (M z) (C z) (R₀ z)) (M z) (span (C z)+R₀ z) +
        M z*(span (ticks (C z))+R₀ z))
      (fun z => release (S₀ z) (C z) (R₀ z) (hm₁ z)) := by sorry

end Fine

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fine Engine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sparse routing with the exact long clock. Both layers of the stable sorting network preserve the input and its untouched word. -/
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

namespace Precise
open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated amp)
open PulseCompact (gridBits)
open scoped ComplexConjugate

def engine (s k p b q c : ℕ) (hm : 1 ≤ m) (F : Circuit (N+1)) :
    Circuit (width s 2 m k p c (b^2) (trail m k b q c N)) :=
  Coherent.stage k k (p+1) 0 b q c (Fine.release s c (bytes 1 (2*c)) hm) F

def inspectStage (s k p b q c N : ℕ) (hm : 1 ≤ m) :
    Circuit (width s 2 m k p c (b^2) (trail m k b q c N)) :=
  Coherent.observe k k (p+1) 0 b q c N (Fine.release s c (bytes 1 (2*c)) hm)
def sample (b q N : ℕ) (a : Header (ticks c)) (δ : State p (4*(2*c)) m k) (D : SlotMap m c) :=
  Coherent.rows (Nat.le_refl k) b q N (keys δ) (source δ.data.1) a (payload D)

def rowEmbed (b q N : ℕ) (v : Bits s) (z : Bits (2*span c))
    (δ : State p (4*(2*c)) m k) (D : SlotMap m c) (J : Space (m*Dispatch.frame k m k 0 b q c N)) :=
  Coherent.flag k b q c N (keys δ) (source δ.data.1) (Fine.retained v z (payload D)) J

theorem measured (b q : ℕ) (hm : 1 ≤ m) (F : Circuit (N+1))
    (v : Bits s) (z : Bits (2*span c)) (a : Header (ticks c))
    (hz : z = Fine.fill a)
    (δ : State p (4*(2*c)) m k) (D : SlotMap m c) :
    let U := engine s k p b q c hm F
    let E := inspectStage s k p b q c N hm
    let x := sorted (b^2) (trail m k b q c N) v z δ D
    let t := sample b q N a δ D
    let T := rowEmbed b q N v z δ D
    run E x = T t ∧ run E (run U x) = T (run (batch m k b q c F) t) := by sorry

theorem diagonal (b q : ℕ) (hm : 1 ≤ m) (F : Circuit (N+1))
    (v w : Bits s) (z : Bits (2*span c)) (a : Header (ticks c))
    (hz : z = Fine.fill a)
    (x y : State p (4*(2*c)) m k) (D E : SlotMap m c) :
    let L := trail m k b q c N
    ⟪sorted (b^2) L v z x D,run (engine s k p b q c hm F) (sorted (b^2) L w z y E)⟫_ℂ =
      if recorded b x = recorded b y then
        if v = w ∧ D = E then ⟪sample b q N a x D,run (batch m k b q c F) (sample b q N a y E)⟫_ℂ
          else 0
      else 0 := by sorry

end Precise

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end
