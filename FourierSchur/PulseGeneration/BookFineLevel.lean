import FourierSchur.PulseGeneration.BookFineFullPhysical
import FourierSchur.AlphabetCircuits.CoherentBound

-- Digital Pulse Edge TM Book Fine Level
section

/-! The exact gate list is generated on the binary input level L. Its grid depth is linear in L and both orientations meet the requested error. -/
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

theorem issued_at {L : ℕ} (hA : 0 < A') (ha : 2 ≤ a') (hL : threshold A' a' ≤ L)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (p : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q₀) (y : PulseChoice) :
    let d := Arithmetic.digits (tune A' a'+a'+1) a' L
    let z := Binary.raw m k p b q₀ L y
    Binary.dimension A' a' z = deviceWidth m k p q₀ d hb ∧
    HEq (Binary.emitted A' a' z) (device k p q₀ d y hb hm) := by
  have h : 0 < tune A' a'+a'+1 := by linarith only [hA,ha,covered A' a']
  have hd := depth_ge h ha (threshold_valid hL).1
  intro d z
  unfold Binary.emitted Binary.dimension z
  rw [Binary.extract]
  exact Binary.issued hm hk hb hq hd p y

open scoped Real
theorem algorithm7_2 {L : ℕ}

    (hk : 0 < k) (hm : k ≤ m) (f : I → PulseSlot.Variable.Frame p 0 k l) (g : I → PulseSlot.Variable.Frame p 0 k l₁)
    (hb : 2 ≤ b) (hq : 0 < q₀) (hA : 0 < A') (ha : 2 ≤ a') (hL : threshold A' a' ≤ L)
    (he : (b:ℝ) ≤ Real.exp (a'*L)) (hq' : (q₀:ℝ) ≤ Real.exp (a'*L))
    (hg : ((2^p:ℕ):ℝ) ≤ Real.exp (a'*L)) (hm₁ : (m:ℝ) ≤ Real.exp (a'*L))
    (dual : I → Bool) (y : I → PulseChoice) (u : PulseChoice)
    (hy : ∀ i, (y i).1 = u.1 ∧ (y i).2.1 = u.2.1 ∧ (y i).2.2.1 = u.2.2.1)
    (t : I → ℝ) (hu' : ∀ i, |t i| ≤ 1)
    (v : I → HaarPulse.Pulse.W l l₁ (2^p) 1)
    (hs : HasSum (fun i => ‖v i‖^2) 1)
    (hv : ∀ i, Promise l l₁ (show 2*1 ≤ b from hb) (chosen 1 ⟨p,rfl⟩ (dual i) (y i))
      q₀ (Deploy.fractionAt (Arithmetic.digits (tune A' a'+a'+1) a' L)) (t i) (v i))
    (hx : 2^p ≤ m ∨ ∀ i, Small (m-k) (samples (Arithmetic.digits (tune A' a'+a'+1) a' L) (y i) (v i))) :
    let d := Arithmetic.digits (tune A' a'+a'+1) a' L
    let U := device k p q₀ d u hb (hk.trans_le hm)
    let E := fun i => tape m q₀ d hb (f i) (g i) (dual i) (y i) (t i)
    let w := fun i => ((chosen 1 ⟨p,rfl⟩ (dual i) (y i)).groupH l l₁).U (t i) (v i)
    let ρ := Real.exp (-A'*L)
    let D := fun i => ‖run U (E i (v i)) - E i (w i)‖^2
    let J := fun i => ‖run (dagger U) (E i (w i)) - E i (v i)‖^2
    let i := Binary.raw m k p b q₀ L u
    let F := branch (Deploy.room hb d) (Deploy.table hb d)
    d = slope A' a' * L ∧ Fast (Binary.dimension A' a') ∧
    Uniform parameters _ (Binary.emitted A' a') ∧
    Uniform parameters _ (fun z => dagger (Binary.emitted A' a' z)) ∧
    Binary.dimension A' a' i = deviceWidth m k p q₀ d hb ∧
    HEq (Binary.emitted A' a' i) U ∧
    SparseFees.Recorded F U b (m*q₀) (upkeepAt m k p b q₀ d u) ∧
    (Summable D ∧ √(∑' i, D i) ≤ ρ) ∧ (Summable J ∧ √(∑' i, J i) ≤ ρ) := by
  obtain ⟨hl,hu⟩ := threshold_valid hL
  have hbnd := covered A' a'
  have hi := issued_at hA ha hL (hk.trans_le hm) hk p hb hq u
  have h := allocated hk hm f g hb hq (hA.trans_le hbnd) ha hl hu he hq' hg hm₁ dual y u hy t hu' v hs hv hx
  have hh : Real.exp (-(tune A' a') * L) ≤ Real.exp (-A'*L) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hbnd) (Nat.cast_nonneg _))
  intro d U E w ρ D J i F
  have hu := Binary.uniform A' a'
  exact ⟨aligned A' a' L,hu.1,hu.2.1,hu.2.2,hi.1,hi.2,receipt k p q₀ d u hb (hk.trans_le hm),
    ⟨h.1.1,h.1.2.trans hh⟩,⟨h.2.1,h.2.2.trans hh⟩⟩
end Wide
end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fine Standalone
section

/-! A standalone binary request uses just K, s, b, q, L and the basis choices. The compiler computes the entire address space from s. -/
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

namespace Standalone

def request (k s b q L : ℕ) (y : PulseChoice) :=
  Binary.key ((k,s),(b,q),(L,0),y)

def schedule (z : ℕ) :=
  let x := Binary.parse z
  Binary.raw (max x.1.1 x.1.2) x.1.1 (Nat.clog 2 x.1.2) x.2.1.1 x.2.1.2 x.2.2.1.1 x.2.2.2

theorem unfolds (k p b q L : ℕ) (y : PulseChoice) :
    schedule (request k (2^p) b q L y) = Binary.raw (max k (2^p)) k p b q L y := by
  simp only [schedule,request,Binary.decode,Nat.clog_pow _ _ (by decide : 1 < 2)]

theorem schedule_fast : Fast schedule := by
  have h := Binary.parse_fast
  have hm : Fast (fun z => max (Binary.parse z).1.1 (Binary.parse z).1.2) := by
    simp only [max_def]
    exact A2TM.choose (EffectiveLibraryBinary.nat_le.comp h.fst) h.fst.snd h.fst.fst
  have ha := (nat_sub.comp (hm.pair (fast_const 1))).pair
    (nat_sub.comp (h.fst.fst.pair (fast_const 1)))
  have hb := (Hot.Actual.fast_clog.comp h.fst.snd).pair
    (nat_sub.comp (h.snd.fst.fst.pair (fast_const 2)))
  have hc := (nat_sub.comp (h.snd.fst.snd.pair (fast_const 1))).pair h.snd.snd.fst.fst
  have ht := Binary.key_fast.comp (ha.pair (hb.pair (hc.pair h.snd.snd.snd)))
  exact ht

def size (A a : ℝ) (z : ℕ) := Binary.dimension A a (schedule z)
def gates (A a : ℝ) (z : ℕ) : Circuit (size A a z) := Binary.emitted A a (schedule z)

theorem printer (A a : ℝ) :
    Fast (size A a) ∧ Uniform parameters _ (gates A a) ∧
      Uniform parameters _ (fun z => dagger (gates A a z)) :=
  ⟨(Binary.uniform A a).1.comp schedule_fast,
    SmallUniform.uniform_reindex (Binary.uniform A a).2.1 schedule_fast,
    SmallUniform.uniform_reindex (Binary.uniform A a).2.2 schedule_fast⟩

theorem delivered {L : ℕ} (hA : 0 < A') (ha : 2 ≤ a') (hL : threshold A' a' ≤ L)
    (hk : 1 ≤ k) (p : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q₀) (y : PulseChoice) :
    let d := Arithmetic.digits (tune A' a'+a'+1) a' L
    let z := request k (2^p) b q₀ L y
    size A' a' z = deviceWidth (max k (2^p)) k p q₀ d hb ∧
    HEq (gates A' a' z) (device k p q₀ d y hb (hk.trans (le_max_left k (2^p)))) := by
  intro d z
  unfold gates size z
  rw [unfolds]
  exact issued_at hA ha hL (hk.trans (le_max_left k (2^p))) hk p hb hq y
end Standalone
end Wide
end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fine Complete
section

/-! Independent Algorithm 7.2 with r = 1. The only support promise is the stated group length and rounded matrix bound. -/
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
open scoped Real
namespace Standalone

theorem physical {L : ℕ}

    (hk : 0 < k) (f : I → PulseSlot.Variable.Frame p 0 k l) (g : I → PulseSlot.Variable.Frame p 0 k l₁)
    (hb : 2 ≤ b) (hq : 0 < q₀) (hA : 0 < A') (ha : 2 ≤ a') (hL : threshold A' a' ≤ L)
    (he : (b:ℝ) ≤ Real.exp (a'*L)) (hq' : (q₀:ℝ) ≤ Real.exp (a'*L))
    (hg : ((2^p:ℕ):ℝ) ≤ Real.exp (a'*L)) (hk₁ : (k:ℝ) ≤ Real.exp (a'*L))
    (dual : I → Bool) (y : I → PulseChoice) (u : PulseChoice)
    (hy : ∀ i, (y i).1 = u.1 ∧ (y i).2.1 = u.2.1 ∧ (y i).2.2.1 = u.2.2.1)
    (t : I → ℝ) (hu' : ∀ i, |t i| ≤ 1)
    (v : I → HaarPulse.Pulse.W l l₁ (2^p) 1)
    (hs : HasSum (fun i => ‖v i‖^2) 1)
    (hv : ∀ i, Promise l l₁ (show 2*1 ≤ b from hb) (chosen 1 ⟨p,rfl⟩ (dual i) (y i))
      q₀ (Deploy.fractionAt (Arithmetic.digits (tune A' a'+a'+1) a' L)) (t i) (v i)) :
    let m := max k (2^p)
    let d := Arithmetic.digits (tune A' a'+a'+1) a' L
    let U := device k p q₀ d u hb (hk.trans_le (le_max_left k (2^p)))
    let E := fun i => tape m q₀ d hb (f i) (g i) (dual i) (y i) (t i)
    let w := fun i => ((chosen 1 ⟨p,rfl⟩ (dual i) (y i)).groupH l l₁).U (t i) (v i)
    let ρ := Real.exp (-A'*L)
    let D := fun i => ‖run U (E i (v i)) - E i (w i)‖^2
    let J := fun i => ‖run (dagger U) (E i (w i)) - E i (v i)‖^2
    let i := request k (2^p) b q₀ L u
    let F := branch (Deploy.room hb d) (Deploy.table hb d)
    d = slope A' a' * L ∧ Fast (size A' a') ∧
    Uniform parameters _ (gates A' a') ∧
    Uniform parameters _ (fun z => dagger (gates A' a' z)) ∧
    size A' a' i = deviceWidth m k p q₀ d hb ∧
    HEq (gates A' a' i) U ∧
    SparseFees.Recorded F U b (m*q₀) (upkeepAt m k p b q₀ d u) ∧
    (Summable D ∧ √(∑' i, D i) ≤ ρ) ∧ (Summable J ∧ √(∑' i, J i) ≤ ρ) := by
  have hm : ((max k (2^p):ℕ):ℝ) ≤ Real.exp (a'*L) := by
    rw [Nat.cast_max]
    exact max_le hk₁ hg
  have hi := delivered hA ha hL hk p hb hq u
  have h := algorithm7_2 hk (le_max_left k (2^p)) f g hb hq hA ha hL he hq' hg hm
    dual y u hy t hu' v hs hv (Or.inl (le_max_right _ _))
  have ht := printer A' a'
  intro m d U E w ρ D J i F
  exact ⟨h.1,ht.1,ht.2.1,ht.2.2,hi.1,hi.2,h.2.2.2.2.2.2⟩

end Standalone
end Wide
end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fine Dense
section

/-! Use the same integral calibration for every group size 2ʷ. The binary grouped pulse compiler reads the precision level directly. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

variable {S T J P B' Q : ℕ → ℕ} {A₀ : ℕ → Bool}

open scoped Real
universe v

open Directory.Connect.Clock.Wave.Basis.Wide (slope tune covered depth_ge aligned threshold threshold_valid)
namespace Level
variable {j : ℕ}

def convert (A C : ℝ) (z : ℕ) :=
  let t := z.unpair
  let s := t.1.unpair
  let r := s.2.unpair
  let f := r.1.unpair
  Nat.pair (Nat.pair s.1 (Nat.pair (Nat.pair f.1 (slope A C * f.2)) r.2)) t.2

theorem convert_fast (A C : ℝ) : Fast (convert A C) := by
  have ht := TMPair.unpair
  have hs := TMPair.unpair.comp ht.fst
  have hr := TMPair.unpair.comp hs.snd
  have hf := TMPair.unpair.comp hr.fst
  have h := pair_nat hf.fst (fmul (fast_const (slope A C)) hf.snd)
  have hu := pair_nat (pair_nat hs.fst (pair_nat h hr.snd)) ht.snd
  exact hu

theorem rewrite_key (A C : ℝ) (k l K p w b q j : ℕ) (a u m : Bool) :
    convert A C (BinaryKey.key k l K p w b q j a u m) =
      BinaryKey.key k l K p w b q (Arithmetic.digits (tune A C+C+1) C j) a u m := by
  simp only [convert,BinaryKey.key,Standalone.key,Echo.Explicit.Request.name,
    Binary.Requests.index,Arithmetic.key,Nat.unpair_pair,aligned]

def size (A C : ℝ) (z : ℕ) := BinaryKey.width (convert A C z)
def gates (A C : ℝ) (z : ℕ) : Circuit (size A C z) := BinaryKey.program (convert A C z)

theorem uniform (A C : ℝ) :
    Fast (size A C) ∧ Uniform parameters _ (gates A C) ∧
      Uniform parameters _ (fun z => dagger (gates A C z)) :=
  ⟨BinaryKey.printed.1.comp (convert_fast A C),
    SmallUniform.uniform_reindex BinaryKey.printed.2.1 (convert_fast A C),
    SmallUniform.uniform_reindex BinaryKey.printed.2.2 (convert_fast A C)⟩

theorem applies (hA : 0 < A) (hc : 2 ≤ C) (hj : Directory.Connect.Clock.Wave.Basis.Wide.threshold A C ≤ j)
    (k l K : ℕ) (hr : 2*2^w ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (p : ℕ) (a u m : Bool) :
    let d := Arithmetic.digits (tune A C+C+1) C j
    let z := BinaryKey.key k l K p w b q j a u m
    size A C z = area k l K p w q d hb ∧
    HEq (gates A C z) (full k l K p w q d hb a u m) ∧
    HEq (dagger (gates A C z)) (dagger (full k l K p w q d hb a u m)) := by
  intro d z
  have h : 0 < tune A C+C+1 := by linarith only [hA,hc,covered A C]
  have hd : 0 < d := (Arithmetic.bits_control h hc (threshold_valid hj).1).1
  unfold gates size z
  rw [rewrite_key]
  exact BinaryKey.identifies k l K hr hb hq hd p a u m

end Level
end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Book Fine Dense Rate
section

/-! Both coordinate changes are exact on the specified pulse basis. The entire compiler, its adjoint, three call traces and physical length are retained. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

variable {S T J P B' Q : ℕ → ℕ} {A₀ : ℕ → Bool}

open scoped Real
universe v

open Directory.Connect.Clock.Wave.Basis.Wide (slope tune covered depth_ge aligned threshold threshold_valid)
namespace Level
variable {j : ℕ}

theorem loss_bound_exp (A C : ℝ) (h : ((2^p:ℕ):ℝ) ≤ Real.exp (C*j)) :
    ((2^p:ℕ):ℝ) * Real.exp (-(tune A C+C+1)*j) ≤ Real.exp (-A*j) := by
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [covered A C]) (Nat.cast_nonneg _)

theorem common_basis {I : Type v} {κ : ℕ} (m : Bool) {x z : I → W k l g r}
    (hx : HasSum (fun i => ‖x i‖^2) 1) {ρ : ℝ} (hd : 0 ≤ δ) (he : δ ≤ ρ) :
    √(∑' i, (estimate κ δ m m (x i) (z i))^2) ≤ ρ := by
  simp only [estimate_same,mul_pow,tsum_mul_right,hx.tsum_eq,one_mul,Real.sqrt_sq hd]
  exact he

def Compiled (k l K p w q j : ℕ) (hb : 2 ≤ b) (a m : Bool) (A C : ℝ) :=
  let d := Arithmetic.digits (tune A C+C+1) C j
  let z := BinaryKey.key k l K p w b q j a m m
  let V := full k l K p w q d hb a m m
  d = slope A C * j ∧ Fast (size A C) ∧ Uniform parameters _ (gates A C) ∧
    Uniform parameters _ (fun i => dagger (gates A C i)) ∧
    size A C z = area k l K p w q d hb ∧ HEq (gates A C z) V ∧
    HEq (dagger (gates A C z)) (dagger V) ∧ Issued k l K p w q d hb a m m

theorem compile (hA : 0 < A) (hc : 2 ≤ C) (hj : Directory.Connect.Clock.Wave.Basis.Wide.threshold A C ≤ j)
    (k l K : ℕ) (hr : 2*2^w ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (p : ℕ) (a m : Bool) (h : Issued k l K p w q (Arithmetic.digits (tune A C+C+1) C j) hb a m m) :
    Compiled k l K p w q j hb a m A C := by
  have he := applies hA hc hj k l K hr hb hq p a m m
  have hu := uniform A C
  exact ⟨aligned A C j,hu.1,hu.2.1,hu.2.2,he.1,he.2.1,he.2.2,h⟩

end Level
end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Book Fine Dense Left
section

/-! Fully generated grouped pulse on the first word, for general group size, with exponential error on the retained reference. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

variable {S T J P B' Q : ℕ → ℕ} {A₀ : ℕ → Bool}

open scoped Real
universe v

open Directory.Connect.Clock.Wave.Basis.Wide (slope tune covered depth_ge aligned threshold threshold_valid)
namespace Level
variable {j : ℕ}
theorem physicalLeft (hk : k ≤ K) (hl₁ : l ≤ K) (hK : 0 < K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ C) (hj : Directory.Connect.Clock.Wave.Basis.Wide.threshold A C ≤ j)
    (hg : ((2^p:ℕ):ℝ) ≤ Real.exp (C*j))
    (he : (b:ℝ) ≤ Real.exp (C*j)) (hq' : (q:ℝ) ≤ Real.exp (C*j))
    {I : Type v} (dual : I → Bool) (y : I → PulseChoice) (t : I → ℝ) (a m : Bool)
    (hy : ∀ i, (y i).1 = false) (ha : ∀ i, (y i).2.1 = a)
    (hm : ∀ i, (chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)).momentum = m)
    (ht : ∀ i, |t i| ≤ 1)
    (x : I → W k l (2^p) (2^w)) (hx : HasSum (fun i => ‖x i‖^2) 1)
    (hv : ∀ i, Promise k l hr (chosen (2^w) ⟨p,rfl⟩ (dual i) (y i))
      q (Deploy.fractionAt (Arithmetic.digits (tune A C+C+1) C j)) (t i) (x i)) :
    let d := Arithmetic.digits (tune A C+C+1) C j
    let op := fun i => chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)
    let V := full k l K p w q d hb a m m
    let H := fun i => PulseSlot.header (dual i) (y i) (clockWord (ticks d) (t i))
    let z := fun i => ((op i).groupH k l).U (t i) (x i)
    let src := fun i => sampleLeft K b q d (extra hb d) (H i) m (x i)
    let out := fun i => sampleLeft K b q d (extra hb d) (H i) m (z i)
    let η := Real.exp (-A*j)
    let ef := fun i => ‖run V (src i) - out i‖^2
    let er := fun i => ‖run (dagger V) (out i) - src i‖^2
    Compiled k l K p w q j hb a m A C ∧
      (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by
  obtain ⟨hl,hu⟩ := threshold_valid hj
  have h : 0 < tune A C+C+1 := by linarith only [hA,hc,covered A C]
  have hs := algorithmLeft hk hl₁ hK hr hb hq h hc hl hu he hq' dual y t a m m hy ha hm ht
    x hx.summable hv
  have hu' := compile hA hc hj k l K hr hb hq p a m hs.1
  intro d op V H z src out η ef er
  have hv' := common_basis (x:=x) (z:=z) (κ:=2*d) (δ:=((2^p:ℕ):ℝ)*Real.exp (-(tune A C+C+1)*j)) m hx (by positivity) (loss_bound_exp A C hg)
  exact ⟨hu',⟨hs.2.2.1.1,hs.2.2.1.2.trans hv'⟩,⟨hs.2.2.2.1,hs.2.2.2.2.trans hv'⟩⟩
end Level
end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Book Fine Dense Right
section

/-! Fully generated grouped pulse on the second word, for general group size, with exponential error on the retained reference. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

variable {S T J P B' Q : ℕ → ℕ} {A₀ : ℕ → Bool}

open scoped Real
universe v

open Directory.Connect.Clock.Wave.Basis.Wide (slope tune covered depth_ge aligned threshold threshold_valid)
namespace Level
variable {j : ℕ}
theorem physicalRight (hk : k ≤ K) (hl₁ : l ≤ K) (hK : 0 < K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ C) (hj : Directory.Connect.Clock.Wave.Basis.Wide.threshold A C ≤ j)
    (hg : ((2^p:ℕ):ℝ) ≤ Real.exp (C*j))
    (he : (b:ℝ) ≤ Real.exp (C*j)) (hq' : (q:ℝ) ≤ Real.exp (C*j))
    {I : Type v} (dual : I → Bool) (y : I → PulseChoice) (t : I → ℝ) (a m : Bool)
    (hy : ∀ i, (y i).1 = true) (ha : ∀ i, (y i).2.1 = a)
    (hm : ∀ i, (chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)).momentum = m)
    (ht : ∀ i, |t i| ≤ 1)
    (x : I → W k l (2^p) (2^w)) (hx : HasSum (fun i => ‖x i‖^2) 1)
    (hv : ∀ i, Promise k l hr (chosen (2^w) ⟨p,rfl⟩ (dual i) (y i))
      q (Deploy.fractionAt (Arithmetic.digits (tune A C+C+1) C j)) (t i) (x i)) :
    let d := Arithmetic.digits (tune A C+C+1) C j
    let op := fun i => chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)
    let V := full l k K p w q d hb a m m
    let H := fun i => PulseSlot.header (dual i) (y i) (clockWord (ticks d) (t i))
    let z := fun i => ((op i).groupH k l).U (t i) (x i)
    let src := fun i => sampleRight K b q d (extra hb d) (H i) m (x i)
    let out := fun i => sampleRight K b q d (extra hb d) (H i) m (z i)
    let η := Real.exp (-A*j)
    let ef := fun i => ‖run V (src i) - out i‖^2
    let er := fun i => ‖run (dagger V) (out i) - src i‖^2
    Compiled l k K p w q j hb a m A C ∧
      (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by
  obtain ⟨hl,hu⟩ := threshold_valid hj
  have h : 0 < tune A C+C+1 := by linarith only [hA,hc,covered A C]
  have hs := algorithmRight hk hl₁ hK hr hb hq h hc hl hu he hq' dual y t a m m hy ha hm ht
    x hx.summable hv
  have hu' := compile hA hc hj l k K hr hb hq p a m hs.1
  intro d op V H z src out η ef er
  have hv' := common_basis (x:=x) (z:=z) (κ:=2*d) (δ:=((2^p:ℕ):ℝ)*Real.exp (-(tune A C+C+1)*j)) m hx (by positivity) (loss_bound_exp A C hg)
  exact ⟨hu',⟨hs.2.2.1.1,hs.2.2.1.2.trans hv'⟩,⟨hs.2.2.2.1,hs.2.2.2.2.trans hv'⟩⟩
end Level
end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end
