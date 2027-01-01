import FourierSchur.AlphabetCircuits.ActiveKeysJoint
import FourierSchur.PulseGeneration.BookFineTape
import FourierSchur.CollectiveSwaps.One

-- Digital Pulse Edge TM Book Fine Costs
section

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
      (dagger V).length = V.length := by
  exact step_cost hm hb hq hc h₁ h₂ hp ht hw hs (Deploy.room hb c) (Deploy.table hb c) y
    (DiscreteGaussianSpec.prepare c)

def upkeepAt (m k p b q d : ℕ) (y : PulseChoice) :=
  Dispatch.charge k m k (p+1) 0 b q d +
    2 * ((Feed.circuit m k p (occupiedWidth d (aux d))).length +
      (allGates m d (aux d) y.2.2.1 (DiscreteGaussianSpec.prepare d)).length) + 2*k*(p+20)

theorem receipt (k p q d : ℕ) (y : PulseChoice) (hb : 2 ≤ b) (hm : 1 ≤ m) :
    let F := branch (Deploy.room hb d) (Deploy.table hb d)
    SparseFees.Recorded F (device k p q d y hb hm) b (m*q) (upkeepAt m k p b q d y) := by
  intro F
  let C := DiscreteGaussianSpec.prepare d
  let X := processor k p b q d (aux d) y C hm (Deploy.room hb d) (Deploy.table hb d)
  have ht := processor_trace k p b q d (aux d) y C hm (Deploy.room hb d) (Deploy.table hb d)
  refine SparseFees.record b (switch_trace y ht) ((switch_cost y X).trans ?_)
  have h : X.length = Dispatch.charge k m k (p+1) 0 b q d + m*q*F.length +
      2 * ((Feed.circuit m k p (occupiedWidth d (aux d))).length +
        (allGates m d (aux d) y.2.2.1 C).length) := by
    unfold X processor
    erw [list_length,precise_price]
  rw [h]
  unfold upkeepAt C
  exact le_of_eq (by ring)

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
    blocked (sheet i) = false := by
  apply decide_eq_false
  apply Nat.not_lt.mpr
  exact le_trans (Finset.card_le_univ _) (by simpa only [Word,Fintype.card_fin] using hg)

theorem small_all (hg : 2^p ≤ m) (x : Vec p l l₁ κ) : Small m x := by
  intro i _
  exact le_trans (Finset.card_le_univ _) (by simpa only [Word,Fintype.card_fin] using hg)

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
    evaluates 0 E J (PulseSparseBridge.ordinary p l₁ k h₀ (rotated h₀ W V) u₀) := by
  intro d E U h₀ V W J y x hy hx _
  unfold E J directView U d
  rw [projection_value (s:=Unpack.raw k (p+1) 0) hk hb hq hc hm h T (other g x.2.2) (other g y.2.2) z u₀ hz
    (PulseSlot.Variable.Flex.direct f g x hx) (PulseSlot.Variable.Flex.direct f g y hy)
    f x.2.1 y.2.1 rfl rfl (enough_all hg _) P r C]
  unfold PulseSparseBridge.ordinary
  by_cases h₁ : other g x.2.2 = other g y.2.2
  · rw [if_pos h₁,if_pos ((other_iff g _ _).mp h₁)]
    rfl
  rw [if_neg h₁,if_neg (mt (other_iff g _ _).mpr h₁)]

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
    evaluates 0 E J (PulseSparseBridge.other p l k h₀ (rotated h₀ W V) u₀) := by
  intro d E U h₀ V W J y x hy hx _
  unfold E J swapView U d
  rw [projection_value (s:=Unpack.raw k (p+1) 0) hk hb hq hc hm h T (other f x.2.1) (other f y.2.1) z u₀ hz
    (PulseSlot.Variable.Flex.reversed f g x hx) (PulseSlot.Variable.Flex.reversed f g y hy)
    g x.2.2 y.2.2 rfl rfl (enough_all hg _) P r C]
  unfold PulseSparseBridge.other
  by_cases h₁ : other f x.2.1 = other f y.2.1
  · rw [if_pos h₁,if_pos ((other_iff f _ _).mp h₁)]
    rfl
  rw [if_neg h₁,if_neg (mt (other_iff f _ _).mpr h₁)]

end Precise

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Exterior Dual Solitary
section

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

theorem single_middle (x : Modes 1) : middle (singleSet x) := fun _ =>
  Finset.card_singleton _

theorem single_opposite (x : Modes 1) :
    opposite (singleSet (changeMode x)) = singleSet x := by
  funext i
  ext j
  change j ∈ ({changeMode x} : Finset (Modes 1))ᶜ ↔ j ∈ ({x} : Finset (Modes 1))
  simp only [Finset.mem_compl,Finset.mem_singleton]
  fin_cases x <;> fin_cases j <;> decide

theorem single_scale (x : Modes 1) :
    scale (singleSet x) = if x.val.testBit 0 then (-1:ℂ) else 1 := by
  simp only [scale,singleSet,Transfer.signAll,Finset.prod_singleton,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,pow_one]
  fin_cases x <;> simp

theorem single_woven (f : Vector k 1) (u : Letters k 1) (x : Modes 1) :
    woven k 1 f (u,solitary x) = f (u,singleSet x) := by
  let e : Orders 1 := fun _ => 1
  have he : solitary x = flatten (permRows (singleSet x) (single_middle x) e) := by
    funext j
    obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective j
    have ha : sortedRows (singleSet x) (single_middle x) i a = x :=
      Finset.mem_singleton.mp
        ((sorted_onto _ (single_middle x) i _).mp ⟨a,rfl⟩)
    simp only [flatten,Equiv.symm_apply_apply]
    exact ha.symm
  rw [he,woven_perm]
  simp [orderAmplitude,rowScale,rowSign,e]

theorem panel_ket (i : Fin n) (v : Bits n) :
    run (panel i) (ket v) = (if v i then (-1:ℂ) else 1) • ket (flipAt i v) := by
  have h : run [mark i] (ket v) = (if v i then (-1:ℂ) else 1) • ket v :=
    DyadicFlag.sign_on _ _ _ _ _
  rw [panel,run_append,h,map_smul,not_run]

theorem flip_right (v : Bits n) (y : Bits m) (i : Fin m) :
    flipAt (right n m i) (join v y) = join v (flipAt i y) := by
  funext j
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin m ≃ _).surjective j
  cases j with
  | inl j =>
    have h : left n m j ≠ right n m i := fun e =>
      Sum.inl_ne_inr (finSumFinEquiv.injective e)
    change flipAt _ _ (left _ _ j) = join _ _ (left _ _ j)
    rw [flipAt,Function.update_of_ne h,join_left,join_left]
  | inr j =>
    change flipAt _ _ (right _ _ j) = join _ _ (right _ _ j)
    by_cases h : j = i
    · subst j
      rw [flipAt,Function.update_self,join_right,join_right,flipAt,Function.update_self]
    have he : right n m j ≠ right n m i := fun e =>
      h (Sum.inr.inj (finSumFinEquiv.injective e))
    rw [flipAt,Function.update_of_ne he,join_right,join_right,flipAt,Function.update_of_ne h]

def extendBits (_h : n ≤ m) (v : Bits n) : Bits m :=
  fun i => if hi : i.val < n then v ⟨i.val,hi⟩ else false

theorem extend_at (h : n ≤ m) (v : Bits n) (i : Fin n) :
    extendBits h v (i.castLE h) = v i := by simp [extendBits]

theorem flip_extend (h : n ≤ m) (v : Bits n) (i : Fin n) :
    flipAt (i.castLE h) (extendBits h v) = extendBits h (flipAt i v) := by
  funext j
  by_cases hj : j = i.castLE h
  · subst j
    rw [flipAt,Function.update_self,extend_at,extend_at,flipAt,Function.update_self]
  rw [flipAt,Function.update_of_ne hj]
  unfold extendBits
  split
  · rename_i hj'
    have he : (⟨j.val,hj'⟩ : Fin n) ≠ i := fun e => hj (congrArg (Fin.castLE h) e)
    rw [flipAt,Function.update_of_ne he]
  rfl

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Digital Pulse Edge TM Book Fine Full Gap
section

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
      gap (PulseSparseBridge.ordinary p l₁ k h₀ (rotated h₀ W V) u₀) x y := by
  intro d E U h₀ V W G
  exact readout_gap (directView_inj m (b^2) (trail m k b q₀ c d) a P C z f g)
    (full_first hg hk hb hq hc hm h T z u₀ hz f g P j C) (pulse_close P j C hP hC U) (small_all hg x) (Nat.le_refl _) (small_all hg y)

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
      gap (PulseSparseBridge.other p l k h₀ (rotated h₀ W V) u₀) x y := by
  intro d E U h₀ V W G
  exact readout_gap (swapView_inj m (b^2) (trail m k b q₀ c d) a P C z f g)
    (full_second hg hk hb hq hc hm h T z u₀ hz f g P j C) (pulse_close P j C hP hC U) (small_all hg x) (Nat.le_refl _) (small_all hg y)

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
        (refBound hk hm g.le b q₀ c d) A A P dual y (clockWord (ticks c) sample) x w := by
  intro d E U A
  rw [digitalError,← PulseSparseRotate.stage_gap]
  unfold E view PulseSparseRotate.stage
  split
  · exact full_swapView_gap hg hk hb hq hc hm h T z _ hz f g P y.2.2.1 C hP hC
  exact full_directView_gap hg hk hb hq hc hm h T z _ hz f g P y.2.2.1 C hP hC

end Precise

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Exterior Dual One Wire
section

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
    packedWord hN hb z u x (wire hN hK hb) = x.val.testBit 0 := by
  rw [packedWord,wire,extend_at,ExteriorJoin.toCall,ExteriorJoin.active,nativeCode,
    probe]
  erw [join_right,join_right]
  exact fields_at hK hb u x

theorem packed_flip (hN : nativeWidth p K b ≤ w+1) (hK : 0<K) (hb : 1+1 ≤ b)
    (z : ElementaryFixed.W p) (u : Letters k 1) (x : Modes 1) :
    flipAt (wire hN hK hb) (packedWord hN hb z u x) =
      packedWord hN hb z u (changeMode x) := by
  unfold packedWord wire
  rw [flip_extend]
  apply congrArg _
  unfold ExteriorJoin.toCall ExteriorJoin.active nativeCode probe
  erw [flip_right,flip_right]
  exact congrArg (fun v => join _ (join _ v)) (fields_change hK hb u x)

def written (hN : nativeWidth p K b ≤ w+1) (hk : k≤K) (hK : 0<K) (hb : 1+1 ≤ b)
    (z : ElementaryFixed.W p) (f : Vector k 1) :=
  board hN hk (show 1*1 ≤ K from hK) (by omega) z (embed hb false f)

theorem written_words (hN : nativeWidth p K b ≤ w+1) (hk : k≤K) (hK : 0<K) (hb : 1+1 ≤ b)
    (z : ElementaryFixed.W p) (f : Vector k 1) :
    written hN hk hK hb z f = ∑ u, ∑ x, f (u,singleSet x) • ket (packedWord hN hb z u x) := by
  let e : Modes 1 ≃ Long 1 := {
    toFun := solitary
    invFun := fun y => y ⟨0,by decide⟩
    left_inv := fun _ => rfl
    right_inv := fun y => by funext i; exact congrArg y (Fin.ext (by change 0 = i.val;omega)) }
  rw [written,← ExteriorJoin.prepared_board]
  change ReachPad _ (ExteriorJoin.prepared hk _ _ z
    (padJoint _ _ (Fin.castLEEmb hb) (woven k 1 f))) = _
  rw [ExteriorJoin.prepared_pad,map_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul,ReachPad_ket]
  exact congrArg (fun c : ℂ => c • ket (packedWord hN hb z u x)) (single_woven f u x)

theorem panel_written (hN : nativeWidth p K b ≤ w+1) (hk : k≤K) (hK : 0<K) (hb : 1+1 ≤ b)
    (z : ElementaryFixed.W p) (f : Vector k 1) :
    run (panel (wire hN hK hb)) (written hN hk hK hb z f) =
      written hN hk hK hb z (unstar f) := by
  rw [written_words,written_words,map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_sum]
  conv_rhs => rw [← Equiv.sum_comp changeMode]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul,panel_ket,packed_at,packed_flip,smul_smul,mul_comm]
  have hu : unstar f (u,singleSet (changeMode x)) =
      (if x.val.testBit 0 then (-1:ℂ) else 1) * f (u,singleSet x) := by
    change scale (opposite (singleSet (changeMode x))) *
      f (u,opposite (singleSet (changeMode x))) = _
    rw [single_opposite,single_scale]
  rw [hu]

theorem opening_written (hN : nativeWidth p K b ≤ w+1) (hk : k≤K) (hK : 0<K) (hb : 1+1 ≤ b)
    (z : ElementaryFixed.W p) (f : Vector k 1) (dual : Bool) :
    run (opening dual (wire hN hK hb)) (written hN hk hK hb z f) =
      board hN hk (show 1*1 ≤ K from hK) (by omega) z (embed hb dual f) := by
  cases dual
  · rfl
  exact panel_written hN hk hK hb z f

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Digital Pulse Edge TM Book Fine Full Step
section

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
    ‖run U (E x) - E w‖ ≤ 2 * (m * (10 * prepError c 1 1)) * ‖F x‖ + G (F x) (F w) := by
  intro d E U A F G
  unfold E U step store
  rw [switched_error]
  exact Precise.full_oriented (x:=F x) (w:=F w) hg hk hb hq hc hm h T z dual y sample hz f g P C hP hC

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
    ‖run U (E x) - E z‖ ≤ ‖v‖ * chargePrice m p d A' C' := by
  intro d U E w x z
  have hd := depth_ge hA ha hL
  have hc := Nat.lt_of_lt_of_le (by decide : 0 < 2) hd
  have hs := full_error (x:=x) (w:=z) hg hk hb hq hc hm (Deploy.room hb d) (Deploy.table hb d) _
    dual y t₀ rfl f g P C hP hC
  dsimp only at hs
  rw [PulseSparseSample.words_norm,add_comm (2 * (m * (10 * prepError d 1 1)) * ‖x‖)] at hs
  exact hs.trans (promise_delta hk hm f.le g.le hb hq hA ha hL hu he hq'
    (Deploy.room hb d) (Deploy.table hb d) (direct_valid hb d) dual y hu' v hv P)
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
    ‖padJoint k l e v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  symm
  refine Fintype.sum_of_injective _ (pairWords k l e).injective _ _ ?_ ?_
  · intro x h
    rw [padJoint_out _ _ _ h,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  · rintro ⟨a,c⟩
    exact congrArg (fun z : ℂ => ‖z‖^2) (padJoint_read e v a c).symm

theorem image_norm (hN : nativeWidth p K b ≤ w+1) (hk : k≤K) (hK : 0<K)
    (hb : 1+1 ≤ b) (hf : supported f) (y : ℝ) :
    ‖image hN hk hK hb y f‖ = ‖f‖ := by
  rw [image,LinearIsometryEquiv.norm_map,written,LinearIsometry.norm_map]
  exact (padJoint_norm (alphabet hb) (woven k 1 f)).trans (woven_norm f hf)

theorem routine_action (hu : SwapAction U p K b ε)
    (hN : nativeWidth p K b ≤ w+1) (hk : k≤K) (hK : 0<K) (hb : 1+1 ≤ b)
    (hy : |y| ≤ 1) (hf : supported f) (hd : dataWidth b f) (dual : Bool) :
    let a := wire hN hK hb
    let F := anchored a (routine p K b dual U a)
    let X := image hN hk hK hb y f
    let Y := image hN hk hK hb y (pulse k 1 dual y f)
    ‖run F X - Y‖ ≤ tariff p K b ε * ‖X‖ ∧ ‖run (dagger F) Y - X‖ ≤ tariff p K b ε * ‖X‖ := by
  intro a F X Y
  rw [reverse_distance,and_self]
  unfold X Y F a
  rw [image_norm _ _ _ _ hf,image,image,anchor_run,← map_sub,
    LinearIsometryEquiv.norm_map,routine,run_append,run_append,run_dagger]
  rw [← (run (opening dual (wire hN hK hb))).norm_map (_-_),
    map_sub,LinearIsometryEquiv.apply_symm_apply,opening_written,opening_written]
  refine (ExteriorJoin.repeated_error hu hN hk hK (by omega) hy hb (by decide)
    (by omega) le_rfl (by rw [Nat.mul_one]) hf hd dual).trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by positivity))) (norm_nonneg _)

end Sparse
end FourierSchur.ExteriorDual

end
end
