import FourierSchur.PulseCircuits.SparseCapSeedTimeRequest
import FourierSchur.Uniformity.PositiveElementaryUniform
import FourierSchur.Hecke.BasisChange
import FourierSchur.Interactions.CollectiveSimulation
import FourierSchur.Uniformity.PositiveVariableMiddleFigureOrder

-- Digital Pulse Edge TM Book Fine Column
section

/-! Sum physical errors against a reference of arbitrary dimension. Keep the full norm of the input outside the sparse budget. -/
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

open scoped Real

theorem tail_readWave (P : Circuit (gridBits 1 1 κ)) (y : PulseChoice)
    (x : HaarPulse.Pulse.W l l₁ (2^p) 1) (r : ℕ) :
    tail r (readWave P y x) ≤ ‖x‖ := by
  refine le_trans ?_ (readWave_bound P y x)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (PulseSparseBridge.decompose r _)

theorem charge_pair {v u w : I → ℝ} (hd : 0 ≤ δ₀) (hv : Summable (fun i => (v i)^2))
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ v i) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 2*u i + v i*δ₀) :
    Summable (fun i => (w i)^2) ∧
      √(∑' i, (w i)^2) ≤ 2 * √(∑' i, (u i)^2) + √(∑' i, (v i)^2) * δ₀ := by
  have h₀ : Summable (fun i => (u i)^2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun i => pow_le_pow_left₀ (hu i).1 (hu i).2 2) hv
  have h₁ : CoherentBound (fun i (_ : Fin 1) => 2*u i) (2 * √(∑' i, (u i)^2)) := by
    have hx := compare_reference (v:=u) (D:=fun i => 2*u i) (ε:=2)
      (by norm_num) h₀ (fun i => ⟨mul_nonneg (by norm_num) (hu i).1,le_of_eq (mul_comm _ _)⟩)
    simpa [CoherentBound,Real.norm_eq_abs,mul_comm,mul_pow] using hx
  have h₂ : CoherentBound (fun i (_ : Fin 1) => v i*δ₀) (√(∑' i, (v i)^2) * δ₀) := by
    have hx := compare_reference (v:=v) (D:=fun i => v i*δ₀) hd hv
      (fun i => ⟨mul_nonneg ((hu i).1.trans (hu i).2) hd,le_rfl⟩)
    simpa [CoherentBound,Real.norm_eq_abs,mul_pow] using hx
  have h₃ := PulseGrid.coherent_mono (g:=fun i (_ : Fin 1) => w i)
    (coherent_add h₁ h₂) (fun i _ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hw i).1,Real.norm_eq_abs]
      exact (hw i).2.trans (le_abs_self _)) le_rfl
  simpa [CoherentBound,Real.norm_eq_abs] using h₃

end Wide

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Pulse Slot Sparse Cap Seed Time Program
section

/-! The actual gate lists and a binary uniformity certificate for all
physical parameters. A rate parameter only sets the requested accuracy. -/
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

universe u

def timedProgram (A a : ℝ) (dual : Bool) (T : ℕ → ℕ) (P : Polynomial ℕ)
    (V : ℕ → Σ n, Circuit n) (X E S B D : Polynomial ℕ) : Prop :=
  Generated V ∧
  ∀ z, ActiveKeys.machineThreshold (A+1) a ≤ Fan.Request.level z → 1 ≤ Fan.Request.dim z →
    (Fan.Request.input z).1 ≤ Fan.Request.limit z →
    (Fan.Request.input z).2.1 ≤ Fan.Request.limit z →
    (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z) →
    (Fan.Request.limit z:ℝ) ≤ Real.exp (a*Fan.Request.level z) →
    wideOutput.{u} A a dual T X E S B D z (V z) ∧ denseOutput.{u} A a dual T P z (V z)

theorem timedRequest_generated {V : ℕ → Σ n, Circuit n} (hv : Generated V)
    {L K d : ℕ → ℕ} (hl : Fast L) (hk : Fast K) (hd : Fast d) :
    Generated (fun z => V (timedRequest (L z) (K z) (d z))) := by
  have h := timedRequest_fast hl hk hd
  exact ⟨hv.1.comp h,SmallUniform.uniform_reindex hv.2.1 h,SmallUniform.uniform_reindex hv.2.2 h⟩

theorem timedProgram_apply {V : ℕ → Σ n, Circuit n}
    (hv : timedProgram.{u} A a dual T P V X E S B D)
    (hL : ActiveKeys.machineThreshold (A+1) a ≤ L) (hk : 1 ≤ K) (hd : 1 ≤ d)
    (hD : (d:ℝ) ≤ Real.exp (a*L)) (hK : (K:ℝ) ≤ Real.exp (a*L)) :
    let z := timedRequest L K d
    wideOutput.{u} A a dual T X E S B D z (V z) ∧ denseOutput.{u} A a dual T P z (V z) := by
  intro z
  have hl : 1 ≤ L := le_trans (by decide : 1 ≤ 240) (ActiveKeys.machine_ready hL).2.1
  obtain ⟨hl',hk',hd',he,hf,_⟩ := timedRequest_unpack hl hk d
  unfold z
  refine hv.2 _ (hl'.symm ▸ hL) ?_ ?_ ?_ ?_ ?_
  · rw [hd']; exact hd
  · rw [he]; exact Nat.zero_le _
  · rw [hf]; exact Nat.zero_le _
  · rw [hd',hl']; exact hD
  · rw [hk',hl']; exact hK

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Bank Join Lengths
section

/-! Supply the full bank and all sector charges for a common program;
the additional cost of directly controlling one block per length is
kept explicit in the direct construction. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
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
variable {a : ℝ}

theorem lengths (ha : 0 ≤ a) (r : ℕ) :
    ∃ V G R, Published a r growthRate V G R (pool a r growthRate) ∧
    ∃ l₀ t₀ : ℕ, 4 < t₀ ∧ ∀ L ≥ l₀,
      Wide V (pool a r growthRate) a r growthRate G R L t₀ ∧
      ∃ n p : ℕ, Odd p ∧ (program n p (-1)).length ≤ L^3 ∧ Inside (-1) (program n p (-1)) ∧
      ∀ {M d w D : ℕ} [Nonempty (Fin d)] {h : ℝ},
      ∀ hd : 2 ≤ d, d ≤ D → (M:ℝ) ≤ Real.exp L → M ≤ D^2 → w ≤ D → (D:ℝ) ≤ Real.exp L →
      (-1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r) →
      ∀ t, t₀ ≤ t →
      ∃ ys : Schedule M d w L r a, Valid D (program n p (-1)) ys ∧
      ∀ z < t, (∀ k : Fin (M+1), 0 < k.val → ∀ q ∈ program n p (-1), ∀ y ∈ ys k q,
        InteractionLayerPrice.Active (carrier k.val d) (UnitInput M d w)
          (bitsAt a r L) M D (M*L^z) y) →
        SectorBills (pool a r growthRate M D L) M d w D L r t a h (G.eval L) (program n p (-1)) ∧
        AppendPort.Change M d w (by omega) (Real.exp (-Real.pi*h))
          (directPrice M d (bill M L r t a (program n p (-1)) +
            bill M L r t a (program n p (-1)) * (ratio M D ^ 3 * R.eval L)))
          (Real.exp (-a*L)) := by
  obtain ⟨V,G,R,hp,_,l₀,t₀,ht₀,hr⟩ := ready_supply ha r
  obtain ⟨B,hB,hs⟩ := common_script (show 0 ≤ a+1 by linarith)
  refine ⟨V,G,R,hp,max l₀ ⌈B⌉₊,t₀,ht₀,?_⟩
  intro L hl
  obtain ⟨hL,hB'⟩ := max_le_iff.mp hl
  have hwide := (hr L hL).1
  obtain ⟨hT,_,hG,hR,hcert⟩ := hwide
  have h4 := (base hT).1
  obtain ⟨n,p,ho,hcnt,hi,he⟩ := hs L (by omega) ((Nat.le_ceil _).trans (Nat.cast_le.mpr hB'))
  refine ⟨(hr L hL).1,n,p,ho,hcnt,hi,?_⟩
  intro M d w D hd0 h hd hdD hM hMD hw hD hh t ht
  have hc := hcert M D (by omega) hD hM
  have hGt := hG.trans (Nat.pow_le_pow_right (show 1 ≤ L by omega) ht)
  obtain ⟨ys,hy,hu⟩ := ready_sectors ha hT hM hMD hw hD hh
    (by omega : 0 < d) hdD hc (by omega : 2 ≤ t) hGt hi
  refine ⟨ys,hy,?_⟩
  intro z hz hact
  have billed := hu (paid_of_active hT hM (by omega) hz hact)
  exact ⟨billed,ready_change hd h4 hM hdD hcnt hc billed
    (he (w:=w) hd hM ((Nat.cast_le.mpr hdD).trans hD) h ⟨hh.1,hh.2.1⟩)⟩

end FourierSchur.InteractionLayerLength

end
end

-- Pulse Slot Wire Final Call Ledger
section

/-! Both chronological charges in a native slot can be read directly as
calls of (2.7). No rearrangement, enlargement, or replacement of a gate. -/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model QueryPhysical
open DigitalPulse.Edge.Series.Tests.Factors
open HaarFinalParam (power)
open PaddedPhysical (countPower)
variable {n b d M D L r k K j G g : ℕ} {F : Circuit n} {A a ε δ : ℝ} {l : List ℕ}

/-- The index b of each occurrence is the dimension of its matrix and letter. -/
def tensorLibrary (d : ℕ) (δ : ℝ) : Library :=
  fun _ b F => TensorOccurrence b d F δ

theorem tensor_bill (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (h : Billed (pool A r a M D L) F g l) :
    Billed (tensorLibrary (tensorDepth A r a L) (Real.exp (-tensorRate A r a*L))) F g l :=
  transfer_bill (fun _ _ _ hc => tensor_occurrence hA ha hc) h

theorem tensor_record (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (h : recorded (pool A r a M D L) F b K j D G ε l) :
    recorded (tensorLibrary (tensorDepth A r a L) (Real.exp (-tensorRate A r a*L)))
      F b K j D G ε l :=
  transfer_record (fun _ _ _ hc => tensor_occurrence hA ha hc) le_rfl h

theorem call_count (h : Billed (tensorLibrary d δ) F g l) : 4*l.length ≤ squares l := by
  induction h with
  | gates c => simp [squares]
  | call hc =>
    obtain ⟨hb,_⟩ := hc
    simpa [squares] using Nat.pow_le_pow_left hb 2
  | seq _ _ ih hj =>
    rw [List.length_append,Nat.mul_add,squares_append]
    exact Nat.add_le_add ih hj

/-- The exponent and the coefficient of the matrix bit bound are fixed
before the slot parameters. Here k is the constant rescaling of the level. -/
theorem tensor_records (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a) (r : ℕ) (hk : 1 ≤ k) :
    ∃ (A' : ℝ) (s : ℕ), 0 < A' ∧ ∀ L : ℕ, 1 ≤ L → ∃ d : ℕ,
      Deploy.fractionAt d + 3 ≤ s*L ∧
      ∀ {M D n b K j G : ℕ} {F : Circuit n} {ε : ℝ} {l : List ℕ},
        recorded (pool A r a M D (k*L)) F b K j D G ε l →
        recorded (tensorLibrary d (Real.exp (-A'*L))) F b K j D G ε l ∧
        4*l.length ≤ K*G := by
  obtain ⟨α,s,hα,h⟩ := tensor_calls hA ha r
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨α*k,s*k,mul_pos hα hk',?_⟩
  intro L hL
  obtain ⟨d,hb,hw⟩ := h (k*L) (Nat.mul_pos hk hL)
  refine ⟨d,by rw [Nat.mul_assoc]; exact hb,?_⟩
  intro M D n b K j G F ε l hr
  have hi : Includes (pool A r a M D (k*L)) (tensorLibrary d (Real.exp (-(α*k)*L))) := by
    intro t a₀ U hu
    unfold tensorLibrary
    rw [neg_mul, mul_assoc,← Nat.cast_mul,← neg_mul]
    exact hw M D t a₀ U hu
  have hv := transfer_record hi le_rfl hr
  refine ⟨hv,?_⟩
  obtain ⟨_,_,⟨_,_,hf,_⟩,hs,_⟩ := hv
  exact (call_count hf).trans hs

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Digital Pulse Edge TM Book Fine Coherent
section

/-! Keep the dual bit, sign and signed clock in superposition with arbitrary reference amplitudes. Both directions use a single gate list. -/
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
open scoped Real

theorem same_direct (k p q c a : ℕ) (y z : PulseChoice) (C : Circuit (2*c+a))
    (hb : 2 ≤ b) (hm : 1 ≤ m)
    (hs : y.1 = z.1) (ho : y.2.1 = z.2.1) (hg : y.2.2.1 = z.2.2.1) :
    direct k p q c a y C hb hm = direct k p q c a z C hb hm := by
  unfold direct step switched expose processor
  rw [hs,ho,hg]

theorem reference_physical

    (hk : 0 < k) (hm : k ≤ m) (f : I → PulseSlot.Variable.Frame p 0 k l) (g : I → PulseSlot.Variable.Frame p 0 k l₁)
    (hb : 2 ≤ b) (hq : 0 < q₀) (hA : 0 < A') (ha : 2 ≤ a') (hL : 1 ≤ C')
    (hu : 7*((A'+2+4*a'+2)/Real.log 2+4) ≤ C')
    (he : (b:ℝ) ≤ Real.exp (a'*C')) (hq' : (q₀:ℝ) ≤ Real.exp (a'*C'))
    (dual : I → Bool) (y : I → PulseChoice) (u : PulseChoice)
    (hy : ∀ i, (y i).1 = u.1 ∧ (y i).2.1 = u.2.1 ∧ (y i).2.2.1 = u.2.2.1)
    (t : I → ℝ) (hu' : ∀ i, |t i| ≤ 1)
    (v : I → HaarPulse.Pulse.W l l₁ (2^p) 1)
    (hs : Summable (fun i => ‖v i‖^2))
    (hv : ∀ i, Promise l l₁ (show 2*1 ≤ b from hb) (chosen 1 ⟨p,rfl⟩ (dual i) (y i))
      q₀ (Deploy.fractionAt (Arithmetic.digits A' a' C')) (t i) (v i))
    (P : Circuit (gridBits 1 1 (2*Arithmetic.digits A' a' C')))
    (C : Circuit (2*Arithmetic.digits A' a' C'+a))
    (hP : Gaussian (Arithmetic.digits A' a' C') P)
    (hC : calibrated (Arithmetic.digits A' a' C') a C) :
    let d := Arithmetic.digits A' a' C'
    let U := direct k p q₀ d a u C hb (hk.trans_le hm)
    let E := fun i => store m b q₀ (Deploy.wires hb d) a P C
      (Fine.fill (header (dual i) (y i) (clockWord (ticks d) (t i)))) (f i) (g i)
    let w := fun i => ((chosen 1 ⟨p,rfl⟩ (dual i) (y i)).groupH l l₁).U (t i) (v i)
    let x := fun i => readWave P (y i) (v i)
    let z := fun i => readWave P (y i) (w i)
    let ρ := 2 * √(∑' i, tail (m-k) (x i)^2) + √(∑' i, ‖v i‖^2) * chargePrice m p d A' C'
    let D := fun i => ‖run U (E i (x i)) - E i (z i)‖^2
    let J := fun i => ‖run (dagger U) (E i (z i)) - E i (x i)‖^2
    (Summable D ∧ √(∑' i, D i) ≤ ρ) ∧ (Summable J ∧ √(∑' i, J i) ≤ ρ) := by
  intro d U E w x z ρ D J
  have he' (i : I) :
      ‖run U (E i (x i)) - E i (z i)‖ ≤ 2 * tail (m-k) (x i) + ‖v i‖ * chargePrice m p d A' C' := by
    have h := promise_physical hk hm (f i) (g i) hb hq hA ha hL hu he hq' (dual i) (y i) (hu' i)
      (v i) (hv i) P C hP hC
    dsimp only at h
    rw [same_direct _ _ _ _ _ _ u _ hb _ (hy i).1 (hy i).2.1 (hy i).2.2] at h
    exact h.1
  have hj : J = D := funext fun i => by unfold J D; rw [backward]
  rw [hj,and_self]
  exact charge_pair (u:=fun i => tail (m-k) (x i)) (w:=fun i => ‖run U (E i (x i)) - E i (z i)‖)
    (chargePrice_nonneg m p d A' C') hs (fun i => ⟨norm_nonneg _,tail_readWave P (y i) (v i) _⟩)
    (fun i => ⟨norm_nonneg _,he' i⟩)

end Wide

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Pulse Slot Sparse Cap Seed Time Price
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

theorem timedDensePrice (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader A (precisionFactor a) a dual) (z : ℕ)
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hk : (Fan.Request.input z).1 ≤ Fan.Request.limit z)
    (hl : (Fan.Request.input z).2.1 ≤ Fan.Request.limit z)
    (hR : RationalPair.library.constant ≤ Fan.Request.level z)
    (ht : 80*(a+1)+1 ≤ Fan.Request.level z)
    (hq : Tape.Runs A (precisionFactor a) a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    let U := ActiveKeys.machine A (precisionFactor a) a dual ha₀ T Z Q ActiveKeys.dimension z
    let K := Fan.Request.limit z
    let L := Fan.Request.level z
    let N := invocations A (precisionFactor a) a dual z
    let Y := Vacua.Print.topRule A (precisionFactor a) a dual + volumeRule * Vacua.Print.spaceFee (registerRule A a) +
      Vacua.Print.overhead A a P
    let F := 12*Y + Series.tariff A (precisionFactor a) a dual*(2*ActiveKeys.parityRule + Y +
      (2:Polynomial ℕ)*Commands.polynomial A (precisionFactor a) a dual + volumeRule * gateFee (registerRule A a))
    ActiveKeys.Receipt U (ClockLift.Device.gates A a z) K L N ((2^localBits z)^2) (ClockLift.Request.capacity z)
      (Fan.Request.dim z) Y F (Series.totalPoly A (precisionFactor a) a dual) := by
  with_reducible exact (ActiveKeys.machine_accounting (P:=P) (Z₀:=Z) A (precisionFactor a) a dual
    ha₀ Q ActiveKeys.dimension z hA ha hL hd hD hK hk hl hR ht hq hb)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Port Exact Theorem
section

/-! Proposition 7.1 with explicit level scaling and gate-count exponents.
The bill and both operator error estimates refer to the same generated list. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation QueryPhysical
open Query.Wire (nativeWorks nativeWidth nativeStep_iff nativeState native_norm dictionary dictionary_state)
open OriginalAlphabet
open PulseRoutePlace (transport)
open PulseCompact (defect)
open ElementaryFixed (quant)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n b j K D L r M : ℕ} {δ A a : ℝ}
variable {F : Circuit n} {I : Type*}

open HaarFinalParam (power)
open PaddedPhysical (countPower)

open EffectiveLibraryBits EffectiveLibraryTime

theorem collective_interactions (A C : ℝ) (hA : 0 < A) :
    ∃ (V : ℕ → Σ n, Circuit n) (a : ℝ) (q b₀ L₀ e : ℕ),
      (power countPower:ℝ) ≤ a ∧ 0 < q ∧ Generated V ∧
      (∀ (H S D₀ J : ℕ → ℕ), Fast H → Fast S → Fast D₀ → Fast J →
        Generated (fun i => V (request (q*H i) (S i) (D₀ i) (J i)))) ∧
      ∀ L K j D : ℕ, L₀ ≤ L → 0 < K → 0 < j → j ≤ D →
        (K:ℝ) ≤ Real.exp (C*L) → (D:ℝ) ≤ Real.exp (C*L) →
        let z := request (q*L) K D j
        let lib := pool A 10 a K D (q*L)
        let U := (V z).2
        let calls := callsAt A 10 a z
        (V z).1 ≤ K*L^e ∧
        (∃ g ≤ K*L^e, Billed lib U g calls ∧ Billed lib (dagger U) g calls) ∧
        squares calls ≤ K*L^e ∧
        (∀ m ∈ calls, (m:ℝ) ≤ max 1 ((K:ℝ)/D)*(L:ℝ)^e) ∧
        RealAction U (b₀*L) K j D (Real.exp (-A*L)) := by
  let a := max 1 (power countPower:ℝ)
  have ha : (power countPower:ℝ) ≤ a := le_max_right _ _
  obtain ⟨V,G,R,L₀,e,hp,hw,hh⟩ := proposition_7_1 A C 10 hA ha (le_max_left _ _)
  refine ⟨V,a,scale C,bitsAt A 10 (scale C),L₀,e,ha,Nat.succ_pos _,hp.generated,hw,?_⟩
  intro L K j D hl hk hj hjd hK hD z lib U calls
  obtain ⟨hbits,hg,hrec,he⟩ := hh L K j D hl hk hj hjd hK hD
  obtain ⟨_,hsize,⟨g,hg',hf,hi⟩,hs,hm⟩ := hrec
  have h := Nat.mul_le_mul_left K hg
  refine ⟨hsize.trans h,⟨g,hg'.trans h,hf,hi⟩,hs.trans h,?_,?_⟩
  · intro m hmem
    refine (hm m hmem).trans (mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one (le_max_left _ _)))
    exact_mod_cast hg
  · rw [← hbits]
    exact he

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Main Tensor Trigger
section

/-! Both orientations of a controlled row use the same uniformly generated tensor circuit and its spare bank. The allowance doubles for the spare bank. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open SchurFront (VariableInput)
open TensorCall (Input Sample controlled exactInput exactOutput)
open ShearGatesWords (Block)
open DigitalPulse.Edge.Binary (matrix result)
open scoped Classical ShearGatesPhysical
variable {m n N i j t l a p d k q : ℕ} {δ η ε : ℝ}
variable {f g h u b : ℕ → ℕ}

open DigitalPulse.Edge.Echo (twin)
open DigitalPulse.Edge.Echo.Local (trigger)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open PulseSlot.Variable.Physical.Digit.Unified (occurrence_of_trigger TensorOccurrence)

theorem controlled_bill {ha : 2 ≤ a} {T : Circuit N}
    (h : acts (a^2) (fractionAt d+3) (fractionAt d) ha T δ) (he : 2*δ ≤ ε) :
    TensorOccurrence a d (trigger T) ε ∧ TensorOccurrence a d (dagger (trigger T)) ε ∧
      (trigger T).length ≤ 30*T.length ∧ (dagger (trigger T)).length ≤ 30*T.length := by
  have hv := valid h
  have hb := (DigitalPulse.Edge.Echo.Local.trigger_bound T).2
  exact ⟨occurrence_of_trigger hv he ⟨rfl,Or.inl PulseSlot.Visit.Block.base⟩,
    occurrence_of_trigger hv he ⟨rfl,Or.inr PulseSlot.Visit.Block.base⟩,hb,(pvDagger_length _).trans_le hb⟩

theorem controlled_uniform {T : ∀ z, Circuit (f z)} (ht : Uniform parameters f T) :
    Uniform parameters (fun z => f z+f z+1) (fun z => trigger (T z)) ∧
    Uniform parameters (fun z => f z+f z+1) (fun z => dagger (trigger (T z))) ∧
    ∀ z, PulseSparsePlace.Controls (twin (T z)) (trigger (T z)) :=
  let h := DigitalPulse.Edge.Echo.Local.compiler ht
  ⟨h.2.1,h.2.2.1,fun z => (h.2.2.2 z).1⟩

end FourierSchur.MainTensor

end
end

-- Digital Pulse Edge TM Book Fine Calls
section

/-! The full signed clock uses fewer gates than the short-clock fan. Each sparse slot still makes exactly q controlled calls. -/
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
variable {R₁ : ℕ}

theorem precise_price (s k p b q c : ℕ) (hm : 1 ≤ m) (F : Circuit (N+1)) :
    (Precise.engine s k p b q c hm F).length =
      Dispatch.charge k m k (p+1) 0 b q c + m*q*F.length := by
  unfold Precise.engine Coherent.stage Dispatch.charge
  rw [Window.count_gates,ClockLift.Cell.price,Fine.release_cost]
  simp only [Nat.mul_add,Dispatch.face,pow_zero]
  omega

theorem processor_trace (k p b q c a : ℕ) (y : PulseChoice) (C : Circuit (2*c+a))
    (hm : 1 ≤ m) (h : Idle.input b c ≤ N) (T : Circuit N) :
    Trace (branch h T) (processor k p b q c a y C hm h T) (m*q) := by
  let s := Unpack.raw k (p+1) 0
  let U := branch h T
  have hu := ClockLift.Cell.calls coeff (ClockLift.Active.offset s 2 m 1 c)
    m k (2^widthN (k+m)) (2^(0+1)) 1 b q c (Fine.release s c (bytes 1 (2*c)) hm) U
  have hs : Trace U (Precise.engine s k p b q c hm U) (m*q) :=
    Window.trace (p+1) (GroupRows.enough k m k 0 b q c (padding b c N)) hu
  exact pulse_trace y.2.2.1 C hs

theorem processor_price (k p b q c a : ℕ) (y : PulseChoice) (C : Circuit (2*c+a))
    (hm : 1 ≤ m) (h : Idle.input b c ≤ N) (T : Circuit N) :
    (processor k p b q c a y C hm h T).length ≤
    (sparse (ports k p) k p b q c a y.2.2.1 C hm (⟨0,by decide⟩ : Fin 2) h T).length := by
  let s := ports k p
  let V := Precise.engine s k p b q c hm (branch h T)
  have h₁ := list_length (s:=s) (n:=2) (m:=m) (k:=k) (p:=p)
    (d:=b^2) (h:=trail m k b q c (padding b c N)) y.2.2.1 C V
  have h₂ := sparse_length s k p b q c a y.2.2.1 C hm (⟨0,by decide⟩ : Fin 2) h T
  refine h₁.le.trans (le_trans ?_ h₂.ge)
  refine Nat.add_le_add_right ?_ _
  exact (precise_price _ _ _ _ _ _ hm _).le.trans
    (Nat.add_le_add_right (Nat.le_add_right _ _) _)

theorem step_cost (hm : 1 ≤ m) (hb : 2 ≤ b)
    (hq : 0 < q₀) (hc : 0 < c) (h₁ : Nat.clog 2 (k+b^2+1) ≤ R₁)
    (h₂ : widthN (k+m*b^2) ≤ R₁) (hp : p+2 ≤ R₁) (ht : ticks c ≤ R₁)
    (hw : occupiedWidth c a ≤ R₁) (hs : span c ≤ R₁)
    (h : Idle.input b c ≤ N) (T : Circuit N) (y : PulseChoice) (C : Circuit (2*c+a)) :
    let V := step k p b q₀ c a y C hm h T
    let U := branch h T
    Trace U V (m*q₀) ∧ Trace (dagger U) (dagger V) (m*q₀) ∧
      V.length ≤ (k+m*b^2)*ledger.eval R₁ + m*q₀*(b^2*allowance R₁ + 900*T.length) +
        2*(m*(4*(C.length + 2 + ((2*c)^2 + 3*(2*c) + 2)))) + 2*k*(p+20) ∧
      (dagger V).length = V.length := by
  intro V U
  have hU := processor_trace k p b q₀ c a y C hm h T
  have hV := switch_trace y hU
  have hg := (Wave.accounting (ports k p) hm (⟨0,by decide⟩ : Fin 2) hb hq hc h₁ h₂ hp ht hw hs h T y.2.2.1 C).2.2.1
  exact ⟨hV,Guard.inverted hV,(switch_cost y (processor k p b q₀ c a y C hm h T)).trans
    (Nat.add_le_add_right ((processor_price _ _ _ _ _ _ _ _ _ _ _).trans hg) _),dagger_cost _⟩
end Wide

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Pulse Slot Sparse Cap Seed Time Certified
section

/-! Both regimes share one loader, one signed precision and one binary selector. -/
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

theorem timedDenseOutput (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader (A+1) (precisionFactor a) a dual) (z : ℕ)
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : ActiveKeys.machineThreshold (A+1) a ≤ Fan.Request.level z)
    (hd : 1 ≤ Fan.Request.dim z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hk : (Fan.Request.input z).1 ≤ Fan.Request.limit z)
    (hl : (Fan.Request.input z).2.1 ≤ Fan.Request.limit z)
    (hQ : Tape.Runs (A+1) (precisionFactor a) a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hZ : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → calibrated c (T c) (Z c)) :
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
        (ActiveKeys.machine (A+1) (precisionFactor a) a dual ha₀ T Z Q ActiveKeys.dimension z) := by
  intro hd'
  obtain ⟨h₀,h₁,hR,hT⟩ := ActiveKeys.machine_ready hL
  have hA' : 0 < A+1 := by linarith
  with_reducible exact ⟨timedDensePrice (P:=P) (Z:=Z) (A+1) a dual ha₀ Q z hA' ha h₁ hd hD hK hk hl hR hT hQ hZ,
    dense_real_reference.{u} (Z:=Z) A a dual ha₀ Q z hQ hz hA ha h₀ hD hd hd'⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Port Exact Tensor
section

/-! Proposition 7.1 with a transcript consisting solely of certified controlled
tensor powers. The same list counts the adjoint and all cleanup. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation QueryPhysical
open Query.Wire (nativeWorks nativeWidth nativeStep_iff nativeState native_norm dictionary dictionary_state)
open OriginalAlphabet
open PulseRoutePlace (transport)
open PulseCompact (defect)
open ElementaryFixed (quant)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n b j K D L r M : ℕ} {δ A a : ℝ}
variable {F : Circuit n} {I : Type*}

open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Series.Tests.Factors

def tensors (d : ℕ) (δ : ℝ) : Library :=
  fun _ b F => TensorOccurrence b d F δ

theorem tensor_powers (A C : ℝ) (hA : 0 < A) :
    ∃ (V : ℕ → Σ n, Circuit n) (A' : ℝ) (q b₀ s L₀ e : ℕ),
      0 < A' ∧ 0 < q ∧ Generated V ∧
      (∀ (H S D₀ J : ℕ → ℕ), Fast H → Fast S → Fast D₀ → Fast J →
        Generated (fun i => V (request (q*H i) (S i) (D₀ i) (J i)))) ∧
      ∀ L ≥ L₀, ∃ d, Deploy.fractionAt d + 3 ≤ s*L ∧
      ∀ K j D : ℕ, 0 < K → 0 < j → j ≤ D →
        (K:ℝ) ≤ Real.exp (C*L) → (D:ℝ) ≤ Real.exp (C*L) →
        let z := request (q*L) K D j
        let lib := tensors d (Real.exp (-A'*L))
        let U := (V z).2
        (V z).1 ≤ K*L^e ∧ RealAction U (b₀*L) K j D (Real.exp (-A*L)) ∧
        ∃ (g : ℕ) (calls : List ℕ), g ≤ K*L^e ∧
          Billed lib U g calls ∧ Billed lib (dagger U) g calls ∧
          squares calls ≤ K*L^e ∧
          ∀ m ∈ calls, (m:ℝ) ≤ max 1 ((K:ℝ)/D)*(L:ℝ)^e := by
  obtain ⟨V,a,q,b₀,L₀,e,ha,hq,hg,hf,hh⟩ := collective_interactions A C hA
  obtain ⟨B,s,hB,h⟩ := tensor_calls hA.le ha 10
  refine ⟨V,B*q,q,b₀,s*q,max 1 L₀,e,by positivity,hq,hg,hf,?_⟩
  intro L hl
  obtain ⟨h1,h2⟩ := max_le_iff.mp hl
  obtain ⟨d,hs,hd⟩ := h (q*L) (Nat.mul_pos hq h1)
  refine ⟨d,by rwa [Nat.mul_assoc],?_⟩
  intro K j D hk hj hjd hK hD z lib U
  obtain ⟨hw,⟨g,hg',hu,hi⟩,hsq,hm,hr⟩ := hh L K j D h2 hk hj hjd hK hD
  have ht : Includes (pool A 10 a K D (q*L)) lib := by
    intro n b F hF
    unfold lib tensors
    rw [neg_mul, mul_assoc,← Nat.cast_mul,← neg_mul]
    exact hd K D n b F hF
  exact ⟨hw,hr,g,_,hg',transfer_bill ht hu,transfer_bill ht hi,hsq,hm⟩

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end
