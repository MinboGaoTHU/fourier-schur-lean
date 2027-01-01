import Reference.AlphabetCircuits.ActiveKeysJoint
import Reference.PulseGeneration.BookFineTape
import Reference.CollectiveSwaps.One

-- Digital Pulse Edge TM Book Fine Costs
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Account for actual controlled sublists and the ordinary gate overhead in each direction of the emitted sparse pulse. -/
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
variable {R₁ : ℕ}

theorem device_cost  (hm : 1 ≤ m) (hb : 2 ≤ b)
    (hq : 0 < q₀) (hc : 0 < c) (h₁ : Nat.clog 2 (k+b^2+1) ≤ R₁)
    (h₂ : widthN (k+m*b^2) ≤ R₁) (hp : p+2 ≤ R₁) (ht : ticks c ≤ R₁)
    (hw : occupiedWidth c (aux c) ≤ R₁) (hs : span c ≤ R₁)
    (y : PulseChoice) :
    let V := device k p q₀ c y hb hm
    let T := Deploy.table hb c
    let U := branch (Deploy.room hb c) T
    Trace U V (m*q₀) ∧ Trace (dagger U) (dagger V) (m*q₀) ∧
      V.length ≤ (k+m*b^2)*ledger.eval R₁ + m*q₀*(b^2*allowance R₁ + 900*T.length) +
        2*(m*(4*((DiscreteGaussianSpec.prepare c).length + 2 + ((2*c)^2 + 3*(2*c) + 2)))) + 2*k*(p+20) ∧
      (dagger V).length = V.length := by sorry

def upkeepAt (m k p b q d : ℕ) (y : PulseChoice) :=
  Dispatch.charge k m k (p+1) 0 b q d +
    2 * ((Feed.circuit m k p (occupiedWidth d (aux d))).length +
      (allGates m d (aux d) y.2.2.1 (DiscreteGaussianSpec.prepare d)).length) + 2*k*(p+20)

theorem receipt (k p q d : ℕ) (y : PulseChoice) (hb : 2 ≤ b) (hm : 1 ≤ m) :
    let F := branch (Deploy.room hb d) (Deploy.table hb d)
    SparseFees.Recorded F (device k p q d y hb hm) b (m*q) (upkeepAt m k p b q d y) := by sorry

end Wide
end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fine Full
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Saturating the address space suffices for every source, including a completely occupied book. -/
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
open PulseSparseRotate (tensor rowKernel_conjugate amp_orthogonal)
open PulseSparseBridge (digitBits column Gaussian)
open OriginalAlphabet.VacuumGrid (prepError)
set_option maxHeartbeats 900000
theorem enough_all (hg : 2^p ≤ m) (i : State p u m k) :
    blocked (sheet i) = false := by sorry

theorem small_all (hg : 2^p ≤ m) (x : Vec p l l₁ κ) : Small m x := by sorry

theorem full_first (hg : 2^p ≤ m) (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (2*span c)) (u₀ : Header (ticks c))
    (hz : z = Fine.fill u₀)
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (C : Circuit (2*c+a)) :
    let d := padding b c N
    let E := directView m (b^2) (trail m k b q₀ c d) a P C z f g
    let U := engine (Unpack.raw k (p+1) 0) k p b q₀ c (hk.trans_le hm) (branch h T)
    let h₀ := refBound hk hm f.le b q₀ c d
    let V := reference m k b q₀ c (branch h T)
    let W := rowChange l (referenceSize k m) (b^2) (ticks c) P r
    let J := projection (Unpack.raw k (p+1) 0) 2 m k p c (b^2) (trail m k b q₀ c d) a P r C U
    evaluates 0 E J (PulseSparseBridge.ordinary p l₁ k h₀ (rotated h₀ W V) u₀) := by sorry

theorem full_second (hg : 2^p ≤ m) (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (2*span c)) (u₀ : Header (ticks c))
    (hz : z = Fine.fill u₀)
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (C : Circuit (2*c+a)) :
    let d := padding b c N
    let E := swapView m (b^2) (trail m k b q₀ c d) a P C z f g
    let U := engine (Unpack.raw k (p+1) 0) k p b q₀ c (hk.trans_le hm) (branch h T)
    let h₀ := refBound hk hm g.le b q₀ c d
    let V := reference m k b q₀ c (branch h T)
    let W := rowChange l₁ (referenceSize k m) (b^2) (ticks c) P r
    let J := projection (Unpack.raw k (p+1) 0) 2 m k p c (b^2) (trail m k b q₀ c d) a P r C U
    evaluates 0 E J (PulseSparseBridge.other p l k h₀ (rotated h₀ W V) u₀) := by sorry

end Precise

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Exterior Dual Solitary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The one-copy exterior register has exactly two modes. Its Hodge
operation on the physical auxiliary letter is a sign followed by X. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Sparse
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeWidth field_read fields)
open ExteriorJoin (timeBits headBits title wide board embed SwapAction repeatGate tariff)
open ExteriorMask (ctrl mask double)
open ElementaryFixed (quant)
open Toffoli (flipAt)
variable {b q t : ℕ}

def singleSet (x : Modes 1) : Group 1 := fun _ => {x}

theorem single_middle (x : Modes 1) : middle (singleSet x) := by sorry

theorem single_opposite (x : Modes 1) :
    opposite (singleSet (changeMode x)) = singleSet x := by sorry

theorem single_scale (x : Modes 1) :
    scale (singleSet x) = if x.val.testBit 0 then (-1:ℂ) else 1 := by sorry

theorem single_woven (f : Vector k 1) (u : Letters k 1) (x : Modes 1) :
    woven k 1 f (u,solitary x) = f (u,singleSet x) := by sorry

theorem panel_ket (i : Fin n) (v : Bits n) :
    run (panel i) (ket v) = (if v i then (-1:ℂ) else 1) • ket (flipAt i v) := by sorry

theorem flip_right (v : Bits n) (y : Bits m) (i : Fin m) :
    flipAt (right n m i) (join v y) = join v (flipAt i y) := by sorry

def extendBits (_h : n ≤ m) (v : Bits n) : Bits m :=
  fun i => if hi : i.val < n then v ⟨i.val,hi⟩ else false

theorem extend_at (h : n ≤ m) (v : Bits n) (i : Fin n) :
    extendBits h v (i.castLE h) = v i := by sorry

theorem flip_extend (h : n ≤ m) (v : Bits n) (i : Fin n) :
    flipAt (i.castLE h) (extendBits h v) = extendBits h (flipAt i v) := by sorry

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Digital Pulse Edge TM Book Fine Full Gap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Whole-domain comparison in the complete group table, without a sparse input hypothesis. -/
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
open PulseSparseRotate (tensor rowKernel_conjugate amp_orthogonal)
open PulseSparseBridge (digitBits column Gaussian)
open OriginalAlphabet.VacuumGrid (prepError)
set_option maxHeartbeats 900000
theorem full_directView_gap (hg : 2^p ≤ m) (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (2*span c)) (u₀ : Header (ticks c))
    (hz : z = Fine.fill u₀)
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (j : Bool) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hC : calibrated c a C) {x y : Vec p l l₁ (2*c)}
    :
    let d := padding b c N
    let E := directView m (b^2) (trail m k b q₀ c d) a P C z f g
    let U := engine (Unpack.raw k (p+1) 0) k p b q₀ c (hk.trans_le hm) (branch h T)
    let h₀ := refBound hk hm f.le b q₀ c d
    let V := reference m k b q₀ c (branch h T)
    let W := rowChange l (referenceSize k m) (b^2) (ticks c) P j
    let G := pulse (Unpack.raw k (p+1) 0) 2 m k p c (b^2) (trail m k b q₀ c d) a j C U
    ‖run G (write E x) - write E y‖ ≤
      2 * (m * (10 * prepError c 1 1)) * ‖x‖ +
      gap (PulseSparseBridge.ordinary p l₁ k h₀ (rotated h₀ W V) u₀) x y := by sorry

theorem full_swapView_gap (hg : 2^p ≤ m) (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (2*span c)) (u₀ : Header (ticks c))
    (hz : z = Fine.fill u₀)
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (j : Bool) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hC : calibrated c a C) {x y : Vec p l l₁ (2*c)}
    :
    let d := padding b c N
    let E := swapView m (b^2) (trail m k b q₀ c d) a P C z f g
    let U := engine (Unpack.raw k (p+1) 0) k p b q₀ c (hk.trans_le hm) (branch h T)
    let h₀ := refBound hk hm g.le b q₀ c d
    let V := reference m k b q₀ c (branch h T)
    let W := rowChange l₁ (referenceSize k m) (b^2) (ticks c) P j
    let G := pulse (Unpack.raw k (p+1) 0) 2 m k p c (b^2) (trail m k b q₀ c d) a j C U
    ‖run G (write E x) - write E y‖ ≤
      2 * (m * (10 * prepError c 1 1)) * ‖x‖ +
      gap (PulseSparseBridge.other p l k h₀ (rotated h₀ W V) u₀) x y := by sorry

open PulseSparseRotate (digitalError)
open HaarDynamics (PulseChoice)
open PulseSlot (header)
open PulseCompact (clockWord)
set_option maxHeartbeats 1750000 in
theorem full_oriented (hg : 2^p ≤ m) (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (2*span c)) (dual : Bool) (y : PulseChoice) (sample : ℝ)
    (hz : z = Fine.fill (header dual y (clockWord (ticks c) sample)))
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hC : calibrated c a C)
    {x w : Vec p l l₁ (2*c)} :
    let d := padding b c N
    let E := view m (b^2) (trail m k b q₀ c d) a P C z f g y
    let U := pulse (Unpack.raw k (p+1) 0) 2 m k p c (b^2) (trail m k b q₀ c d)
      a y.2.2.1 C (engine (Unpack.raw k (p+1) 0) k p b q₀ c (hk.trans_le hm) (branch h T))
    let A := reference m k b q₀ c (branch h T)
    ‖run U (write E x) - write E w‖ ≤ 2 * (m * (10 * prepError c 1 1)) * ‖x‖ +
      digitalError k (refBound hk hm f.le b q₀ c d)
        (refBound hk hm g.le b q₀ c d) A A P dual y (clockWord (ticks c) sample) x w := by sorry

end Precise

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Exterior Dual One Wire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An exact check of the phase and of all spectator bits in a physical
one-copy input to the retained oracle. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Sparse
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeWidth field_read fields)
open ExteriorJoin (timeBits headBits title wide board embed SwapAction repeatGate tariff)
open ExteriorMask (ctrl mask double)
open ElementaryFixed (quant)
open Toffoli (flipAt)
variable {b q t : ℕ}

def packedWord (hN : nativeWidth p K b ≤ w+1) (hb : 1+1 ≤ b)
    (z : ElementaryFixed.W p) (u : Letters k 1) (x : Modes 1) :=
  extendBits (Nat.add_le_add_left hN (headBits p K))
    (ExteriorJoin.toCall K (by omega) hb z u (solitary x))

theorem packed_at (hN : nativeWidth p K b ≤ w+1) (hK : 0<K) (hb : 1+1 ≤ b)
    (z : ElementaryFixed.W p) (u : Letters k 1) (x : Modes 1) :
    packedWord hN hb z u x (wire hN hK hb) = x.val.testBit 0 := by sorry

theorem packed_flip (hN : nativeWidth p K b ≤ w+1) (hK : 0<K) (hb : 1+1 ≤ b)
    (z : ElementaryFixed.W p) (u : Letters k 1) (x : Modes 1) :
    flipAt (wire hN hK hb) (packedWord hN hb z u x) =
      packedWord hN hb z u (changeMode x) := by sorry

def written (hN : nativeWidth p K b ≤ w+1) (hk : k≤K) (hK : 0<K) (hb : 1+1 ≤ b)
    (z : ElementaryFixed.W p) (f : Vector k 1) :=
  board hN hk (show 1*1 ≤ K from hK) (by omega) z (embed hb false f)

theorem written_words (hN : nativeWidth p K b ≤ w+1) (hk : k≤K) (hK : 0<K) (hb : 1+1 ≤ b)
    (z : ElementaryFixed.W p) (f : Vector k 1) :
    written hN hk hK hb z f = ∑ u, ∑ x, f (u,singleSet x) • ket (packedWord hN hb z u x) := by sorry

theorem panel_written (hN : nativeWidth p K b ≤ w+1) (hk : k≤K) (hK : 0<K) (hb : 1+1 ≤ b)
    (z : ElementaryFixed.W p) (f : Vector k 1) :
    run (panel (wire hN hK hb)) (written hN hk hK hb z f) =
      written hN hk hK hb z (unstar f) := by sorry

theorem opening_written (hN : nativeWidth p K b ≤ w+1) (hk : k≤K) (hK : 0<K) (hb : 1+1 ≤ b)
    (z : ElementaryFixed.W p) (f : Vector k 1) (dual : Bool) :
    run (opening dual (wire hN hK hb)) (written hN hk hK hb z f) =
      board hN hk (show 1*1 ≤ K from hK) (by omega) z (embed hb dual f) := by sorry

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Digital Pulse Edge TM Book Fine Full Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! At a saturated address table the digital pulse covers every vector satisfying the paper’s group promise. -/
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
theorem full_error (hg : 2^p ≤ m)
    (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (2*span c)) (dual : Bool) (y : PulseChoice) (sample : ℝ)
    (hz : z = Fine.fill (header dual y (clockWord (ticks c) sample)))
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hC : calibrated c a C)
    {x w : Vec p l l₁ (2*c)} :
    let d := padding b c N
    let E := store m b q₀ N a P C z f g
    let U := step k p b q₀ c a y C (hk.trans_le hm) h T
    let A := reference m k b q₀ c (branch h T)
    let F := PulseSparseSample.words (wordGate p l l₁ y)
    let G := digitalError k (refBound hk hm f.le b q₀ c d)
      (refBound hk hm g.le b q₀ c d) A A P dual y (clockWord (ticks c) sample)
    ‖run U (E x) - E w‖ ≤ 2 * (m * (10 * prepError c 1 1)) * ‖F x‖ + G (F x) (F w) := by sorry

theorem full_promise (hg : 2^p ≤ m)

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
    ‖run U (E x) - E z‖ ≤ ‖v‖ * chargePrice m p d A' C' := by sorry

end Wide
end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Exterior Dual Row Test
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A retained positive-swap oracle yields both exterior pulses, including
the true time, for all masked lengths at once. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Sparse
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeWidth field_read fields)
open ExteriorJoin (timeBits headBits title wide board embed SwapAction repeatGate tariff)
open ExteriorMask (ctrl mask double)
open ElementaryFixed (quant)
open Toffoli (flipAt)
variable {b q t : ℕ}

variable {U : Circuit (w+1)} {ε y : ℝ} {f : Vector k 1}

def image (hN : nativeWidth p K b ≤ w+1) (hk : k≤K) (hK : 0<K) (hb : 1+1 ≤ b)
    (y : ℝ) (f : Vector k 1) :=
  pin (wire hN hK hb) (written hN hk hK hb (quant p y) f)

theorem padJoint_norm {l d j : ℕ} (e : Fin j ↪ Fin d) (v : HaarPair.Joint k l j) :
    ‖padJoint k l e v‖ = ‖v‖ := by sorry

theorem image_norm (hN : nativeWidth p K b ≤ w+1) (hk : k≤K) (hK : 0<K)
    (hb : 1+1 ≤ b) (hf : supported f) (y : ℝ) :
    ‖image hN hk hK hb y f‖ = ‖f‖ := by sorry

theorem routine_action (hu : SwapAction U p K b ε)
    (hN : nativeWidth p K b ≤ w+1) (hk : k≤K) (hK : 0<K) (hb : 1+1 ≤ b)
    (hy : |y| ≤ 1) (hf : supported f) (hd : dataWidth b f) (dual : Bool) :
    let a := wire hN hK hb
    let F := anchored a (routine p K b dual U a)
    let X := image hN hk hK hb y f
    let Y := image hN hk hK hb y (pulse k 1 dual y f)
    ‖run F X - Y‖ ≤ tariff p K b ε * ‖X‖ ∧ ‖run (dagger F) Y - X‖ ≤ tariff p K b ε * ‖X‖ := by sorry

end Sparse
end FourierSchur.ExteriorDual

end
end
