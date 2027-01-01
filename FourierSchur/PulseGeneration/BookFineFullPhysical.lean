import FourierSchur.PulseGeneration.BookFineCosts

-- Digital Pulse Edge TM Book Fine Full Physical
section

/-! The same binary device for arbitrary reference states, including a completely occupied data book. -/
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

theorem full_inputs (hall : 2^p ≤ m)

    (hk : 0 < k) (hm : k ≤ m) (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (hb : 2 ≤ b) (hq : 0 < q₀) (hA : 0 < A') (ha : 2 ≤ a') (hL : 1 ≤ C')
    (hu : 7*((A'+a'+1+2+4*a'+2)/Real.log 2+4) ≤ C')
    (he : (b:ℝ) ≤ Real.exp (a'*C')) (hq' : (q₀:ℝ) ≤ Real.exp (a'*C'))
    (hg : ((2^p:ℕ):ℝ) ≤ Real.exp (a'*C')) (hm₁ : (m:ℝ) ≤ Real.exp (a'*C'))
    (dual : Bool) (y : PulseChoice) (hu' : |t₀| ≤ 1)
    (v : HaarPulse.Pulse.W l l₁ (2^p) 1)
    (hv : Promise l l₁ (show 2*1 ≤ b from hb) (chosen 1 ⟨p,rfl⟩ dual y)
      q₀ (Deploy.fractionAt (Arithmetic.digits (A'+a'+1) a' C')) t₀ v)
    :
    let d := Arithmetic.digits (A'+a'+1) a' C'
    let U := device k p q₀ d y hb (hk.trans_le hm)
    let E := tape m q₀ d hb f g dual y t₀
    let w := ((chosen 1 ⟨p,rfl⟩ dual y).groupH l l₁).U t₀ v
    let ε := ‖v‖ * Real.exp (-A' * C')
    ‖run U (E v) - E w‖ ≤ ε ∧ ‖run (dagger U) (E w) - E v‖ ≤ ε := by
  intro d U E w ε
  rw [backward,and_self]
  have hx' : 0 < A'+a'+1 := by linarith
  have hd := depth_ge hx' ha hL
  have hs := full_promise hall hk hm f g hb hq hx' ha hL hu he hq' dual y hu' v hv
    (coordinate d) (DiscreteGaussianSpec.prepare d) (coordinate_ok hd) (ready hd)
  exact hs.trans (mul_le_mul_of_nonneg_left
    (paid hA ha hL hg hm₁) (norm_nonneg _))

open scoped Real

theorem full_references (hall : 2^p ≤ m)

    (hk : 0 < k) (hm : k ≤ m) (f : I → PulseSlot.Variable.Frame p 0 k l) (g : I → PulseSlot.Variable.Frame p 0 k l₁)
    (hb : 2 ≤ b) (hq : 0 < q₀) (hA : 0 < A') (ha : 2 ≤ a') (hL : 1 ≤ C')
    (hu : 7*((A'+a'+1+2+4*a'+2)/Real.log 2+4) ≤ C')
    (he : (b:ℝ) ≤ Real.exp (a'*C')) (hq' : (q₀:ℝ) ≤ Real.exp (a'*C'))
    (hg : ((2^p:ℕ):ℝ) ≤ Real.exp (a'*C')) (hm₁ : (m:ℝ) ≤ Real.exp (a'*C'))
    (dual : I → Bool) (y : I → PulseChoice) (u : PulseChoice)
    (hy : ∀ i, (y i).1 = u.1 ∧ (y i).2.1 = u.2.1 ∧ (y i).2.2.1 = u.2.2.1)
    (t : I → ℝ) (hu' : ∀ i, |t i| ≤ 1)
    (v : I → HaarPulse.Pulse.W l l₁ (2^p) 1)
    (hs : Summable (fun i => ‖v i‖^2))
    (hv : ∀ i, Promise l l₁ (show 2*1 ≤ b from hb) (chosen 1 ⟨p,rfl⟩ (dual i) (y i))
      q₀ (Deploy.fractionAt (Arithmetic.digits (A'+a'+1) a' C')) (t i) (v i)) :
    let d := Arithmetic.digits (A'+a'+1) a' C'
    let U := device k p q₀ d u hb (hk.trans_le hm)
    let E := fun i => tape m q₀ d hb (f i) (g i) (dual i) (y i) (t i)
    let w := fun i => ((chosen 1 ⟨p,rfl⟩ (dual i) (y i)).groupH l l₁).U (t i) (v i)
    let ρ := √(∑' i, ‖v i‖^2) * Real.exp (-A'*C')
    let D := fun i => ‖run U (E i (v i)) - E i (w i)‖^2
    let J := fun i => ‖run (dagger U) (E i (w i)) - E i (v i)‖^2
    (Summable D ∧ √(∑' i, D i) ≤ ρ) ∧ (Summable J ∧ √(∑' i, J i) ≤ ρ) := by
  intro d U E w ρ D J
  have h (i : I) :
      ‖run U (E i (v i)) - E i (w i)‖ ≤ ‖v i‖ * Real.exp (-A'*C') := by
    have ht := full_inputs hall hk hm (f i) (g i) hb hq hA ha hL hu he hq' hg hm₁
      (dual i) (y i) (hu' i) (v i) (hv i)
    dsimp only at ht
    unfold device at ht
    rw [same_direct _ _ _ _ _ _ u _ hb _ (hy i).1 (hy i).2.1 (hy i).2.2] at ht
    exact ht.1
  have hj : J = D := funext fun i => by unfold J D; rw [backward]
  rw [hj,and_self]
  exact compare_reference (v:=fun i => ‖v i‖) (D:=fun i => ‖run U (E i (v i)) - E i (w i)‖)
    (Real.exp_pos _).le hs (fun i => ⟨norm_nonneg _,h i⟩)

end Wide
end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Exterior Dual Bidirectional
section

/-! No assumption on norms along the trajectory: at every ideal step
each exterior state is replaced by the corresponding unitary pulse.
The auxiliary wires can be entangled with all the other rows. -/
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

theorem pulse_norm_both (dual : Bool) (y : ℝ) (f : Vector k 1) :
    ‖pulse k 1 dual y f‖ = ‖f‖ := by
  cases dual
  · exact pulse_norm y f
  exact dual_pulse_norm (by decide) y f

abbrev capacity (p b w : ℕ) := headBits p (b*b)+w

def changes (hN : nativeWidth p (b*b) b ≤ w+1) (hb : 1+1 ≤ b) (dual : Bool)
    (i : Fin m) (X Y : RowSpace m (capacity p b w)) := ∀ j,
  ∃ k : ℕ, ∃ hk : k ≤ b*b, ∃ y : ℝ, ∃ v : Vector k 1, |y| ≤ 1 ∧
    supported v ∧ dataWidth b v ∧
    split (part i (capacity p b w)) X j = image hN hk (square_pos hb) hb y v ∧
    split (part i (capacity p b w)) Y j = image hN hk (square_pos hb) hb y (pulse k 1 dual y v)

theorem changes_norm (hN : nativeWidth p (b*b) b ≤ w+1) (hb : 1+1 ≤ b) (dual : Bool)
    {i : Fin m} {X Y : RowSpace m (capacity p b w)}
    (h : changes hN hb dual i X Y) : ‖Y‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (split (part i (capacity p b w))).norm_map Y,
      ← (split (part i (capacity p b w))).norm_map X,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨k,hk,y,v,_,hv,_,hx,hy⟩ := h j
  rw [hx,hy,image_norm _ _ _ _ hv,image_norm _ _ _ _ (pulse_degree _ _ hv),pulse_norm_both]

theorem changes_bound (hu : SwapAction U p (b*b) b ε)
    (hN : nativeWidth p (b*b) b ≤ w+1) (hb : 1+1 ≤ b) (dual : Bool)
    {i : Fin m} {X Y : RowSpace m (capacity p b w)}
    (h : changes hN hb dual i X Y) :
    let a := wire hN (square_pos hb) hb
    SliceBound (anchored a (routine p (b*b) b dual U a)) (tariff p (b*b) b ε) i X Y := by
  intro a j
  obtain ⟨k,hk,y,v,hy,hv,hd,hx,hz⟩ := h j
  rw [hx,hz]
  exact (routine_action hu hN hk (square_pos hb) hb hy hv hd dual).1

set_option maxHeartbeats 1800000 in
theorem dispatch_error (dual : Bool) (hu : SwapAction U p (b*b) b ε) (he : 0≤ε)
    (hN : nativeWidth p (b*b) b ≤ w+1) (hb : 1+1 ≤ b)
    (a : Frame q 1 (t*K) K) (X : ℕ → RowSpace (t*K) (capacity p b w))
    (h : ∀ i : Fin (t*K), changes hN hb dual i (X i.val) (X (i.val+1))) :
    let F := dispatch t K q p b dual U hN hb
    let v := encodeFrame a (capacity p b w) (X 0)
    let z := encodeFrame a (capacity p b w) (X (t*K))
    let E := ((t*K:ℕ):ℝ) * (tariff p (b*b) b ε * ‖v‖)
    ‖run F v - z‖ ≤ E ∧ ‖run (dagger F) z - v‖ ≤ E := by
  intro F v z E
  let Y := fun j => X (min j (t*K))
  have hn (j : ℕ) (hj : j ≤ t*K) : ‖X j‖ = ‖X 0‖ := by
    induction j with
    | zero => rfl
    | succ j ih => exact (changes_norm _ _ _ (h ⟨j,hj⟩)).trans (ih (by omega))
  have hm : ∀ j, ‖Y j‖ ≤ ‖X 0‖ := fun j => (hn _ (min_le_right _ _)).le
  let r := wire hN (square_pos hb) hb
  have hδ : 0 ≤ tariff p (b*b) b ε := by unfold tariff; positivity
  have herr := process_error a (anchored r (routine p (b*b) b dual U r))
    Y hδ ‖X 0‖ hm (fun i => by
      unfold Y
      rw [min_eq_left i.isLt.le,min_eq_left (show i.val+1 ≤ t*K from i.isLt)]
      exact changes_bound hu hN hb dual (h i))
  simp only [Y,Nat.zero_min,min_self] at herr
  unfold E v F dispatch stage z
  rw [LinearIsometry.norm_map]
  exact herr

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Digital Pulse Edge TM Book Fine Allocated
section

/-! Complete group allocation or sparse storage with room for the next word. The same exponential tolerance holds on a normalized reference. -/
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

theorem normalized {v y z : I → ℝ} {e : ℝ}
    (hv : HasSum (fun i => (v i)^2) 1)
    (h : let r := √(∑' i, (v i)^2) * e
      (Summable y ∧ √(∑' i, y i) ≤ r) ∧ (Summable z ∧ √(∑' i, z i) ≤ r)) :
    (Summable y ∧ √(∑' i, y i) ≤ e) ∧ (Summable z ∧ √(∑' i, z i) ≤ e) := by
  simpa [hv.tsum_eq] using h

theorem allocated

    (hk : 0 < k) (hm : k ≤ m) (f : I → PulseSlot.Variable.Frame p 0 k l) (g : I → PulseSlot.Variable.Frame p 0 k l₁)
    (hb : 2 ≤ b) (hq : 0 < q₀) (hA : 0 < A') (ha : 2 ≤ a') (hL : 1 ≤ C')
    (hu : 7*((A'+a'+1+2+4*a'+2)/Real.log 2+4) ≤ C')
    (he : (b:ℝ) ≤ Real.exp (a'*C')) (hq' : (q₀:ℝ) ≤ Real.exp (a'*C'))
    (hg : ((2^p:ℕ):ℝ) ≤ Real.exp (a'*C')) (hm₁ : (m:ℝ) ≤ Real.exp (a'*C'))
    (dual : I → Bool) (y : I → PulseChoice) (u : PulseChoice)
    (hy : ∀ i, (y i).1 = u.1 ∧ (y i).2.1 = u.2.1 ∧ (y i).2.2.1 = u.2.2.1)
    (t : I → ℝ) (hu' : ∀ i, |t i| ≤ 1)
    (v : I → HaarPulse.Pulse.W l l₁ (2^p) 1)
    (hs : HasSum (fun i => ‖v i‖^2) 1)
    (hv : ∀ i, Promise l l₁ (show 2*1 ≤ b from hb) (chosen 1 ⟨p,rfl⟩ (dual i) (y i))
      q₀ (Deploy.fractionAt (Arithmetic.digits (A'+a'+1) a' C')) (t i) (v i))
    (hx : 2^p ≤ m ∨ ∀ i, Small (m-k) (samples (Arithmetic.digits (A'+a'+1) a' C') (y i) (v i))) :
    let d := Arithmetic.digits (A'+a'+1) a' C'
    let U := device k p q₀ d u hb (hk.trans_le hm)
    let E := fun i => tape m q₀ d hb (f i) (g i) (dual i) (y i) (t i)
    let w := fun i => ((chosen 1 ⟨p,rfl⟩ (dual i) (y i)).groupH l l₁).U (t i) (v i)
    let ρ := Real.exp (-A'*C')
    let D := fun i => ‖run U (E i (v i)) - E i (w i)‖^2
    let J := fun i => ‖run (dagger U) (E i (w i)) - E i (v i)‖^2
    (Summable D ∧ √(∑' i, D i) ≤ ρ) ∧ (Summable J ∧ √(∑' i, J i) ≤ ρ) := by
  rcases hx with hall | hx
  · have h := full_references hall hk hm f g hb hq hA ha hL hu he hq' hg hm₁ dual y u hy t hu'
      v hs.summable hv
    have hh := normalized (v:=fun i => ‖v i‖) (e:=Real.exp (-A'*C')) hs h
    exact hh
  exact represented hk hm f g hb hq hA ha hL hu he hq' hg hm₁ dual y u hy t hu' v hs hv hx

end Wide
end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fine Algorithm
section

/-! Algorithm 7.2 on a one-letter group alphabet. A single binary printer emits the forward and reverse circuits, including the controlled calls in the receipt. -/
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
theorem algorithm

    (hk : 0 < k) (hm : k ≤ m) (f : I → PulseSlot.Variable.Frame p 0 k l) (g : I → PulseSlot.Variable.Frame p 0 k l₁)
    (hb : 2 ≤ b) (hq : 0 < q₀) (hA : 0 < A') (ha : 2 ≤ a') (hL : 1 ≤ C')
    (hu : 7*((A'+a'+1+2+4*a'+2)/Real.log 2+4) ≤ C')
    (he : (b:ℝ) ≤ Real.exp (a'*C')) (hq' : (q₀:ℝ) ≤ Real.exp (a'*C'))
    (hg : ((2^p:ℕ):ℝ) ≤ Real.exp (a'*C')) (hm₁ : (m:ℝ) ≤ Real.exp (a'*C'))
    (dual : I → Bool) (y : I → PulseChoice) (u : PulseChoice)
    (hy : ∀ i, (y i).1 = u.1 ∧ (y i).2.1 = u.2.1 ∧ (y i).2.2.1 = u.2.2.1)
    (t : I → ℝ) (hu' : ∀ i, |t i| ≤ 1)
    (v : I → HaarPulse.Pulse.W l l₁ (2^p) 1)
    (hs : HasSum (fun i => ‖v i‖^2) 1)
    (hv : ∀ i, Promise l l₁ (show 2*1 ≤ b from hb) (chosen 1 ⟨p,rfl⟩ (dual i) (y i))
      q₀ (Deploy.fractionAt (Arithmetic.digits (A'+a'+1) a' C')) (t i) (v i))
    (hx : 2^p ≤ m ∨ ∀ i, Small (m-k) (samples (Arithmetic.digits (A'+a'+1) a' C') (y i) (v i))) :
    let d := Arithmetic.digits (A'+a'+1) a' C'
    let U := device k p q₀ d u hb (hk.trans_le hm)
    let E := fun i => tape m q₀ d hb (f i) (g i) (dual i) (y i) (t i)
    let w := fun i => ((chosen 1 ⟨p,rfl⟩ (dual i) (y i)).groupH l l₁).U (t i) (v i)
    let ρ := Real.exp (-A'*C')
    let D := fun i => ‖run U (E i (v i)) - E i (w i)‖^2
    let J := fun i => ‖run (dagger U) (E i (w i)) - E i (v i)‖^2
    let i := Binary.index m k p b q₀ d u
    let F := branch (Deploy.room hb d) (Deploy.table hb d)
    Fast (fun z => Binary.size (Binary.parse z)) ∧
    Uniform parameters _ (fun z => Binary.program (Binary.parse z)) ∧
    Uniform parameters _ (fun z => dagger (Binary.program (Binary.parse z))) ∧
    Binary.size (Binary.parse i) = deviceWidth m k p q₀ d hb ∧
    HEq (Binary.program (Binary.parse i)) U ∧
    SparseFees.Recorded F U b (m*q₀) (upkeepAt m k p b q₀ d u) ∧
    (Summable D ∧ √(∑' i, D i) ≤ ρ) ∧ (Summable J ∧ √(∑' i, J i) ≤ ρ) := by
  have h' : 0 < A'+a'+1 := by linarith
  have hi := Binary.issued (hk.trans_le hm) hk hb hq (depth_ge h' ha hL) p u
  have h := allocated hk hm f g hb hq hA ha hL hu he hq' hg hm₁ dual y u hy t hu' v hs hv hx
  intro d U E w ρ D J i F
  exact ⟨Binary.printed.1,Binary.printed.2.1,Binary.printed.2.2,hi.1,hi.2,
    receipt k p q₀ d u hb (hk.trans_le hm),h⟩

end Wide
end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fine Scale
section

/-! Choose a natural linear grid depth once. Its binary evaluation uses only multiplication by that fixed natural, even for arbitrary real target exponents. -/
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

def slope (A a : ℝ) : ℕ := ⌈(A+5*a+5)/Real.log 2⌉₊

def tune (A a : ℝ) := (slope A a : ℝ) * Real.log 2 - 5*a - 5

theorem covered (A a : ℝ) : A ≤ tune A a := by
  have h := (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp
    (Nat.le_ceil ((A+5*a+5)/Real.log 2))
  unfold tune slope
  linarith only [h]

theorem slope_eq (A a : ℝ) :
    (tune A a+a+1+2+4*a+2)/Real.log 2 = (slope A a:ℝ) := by
  apply (div_eq_iff (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne').mpr
  unfold tune
  ring

theorem aligned (A a : ℝ) (L : ℕ) :
    Arithmetic.digits (tune A a+a+1) a L = slope A a * L := by
  unfold Arithmetic.digits DigitalPulse.precision
  rw [mul_div_right_comm,slope_eq,← Nat.cast_mul,Nat.ceil_natCast]

def threshold (A a : ℝ) := 7*(slope A a+4)

theorem threshold_valid {L : ℕ} (h : threshold A' a' ≤ L) :
    1 ≤ (L:ℝ) ∧ 7*((tune A' a'+a'+1+2+4*a'+2)/Real.log 2+4) ≤ (L:ℝ) := by
  rw [slope_eq]
  unfold threshold at h
  constructor
  · exact_mod_cast (by omega : 1 ≤ L)
  exact_mod_cast h

theorem depth_fast {H : ℕ → ℕ} (A a : ℝ) (hH : Fast H) :
    Fast (fun z => Arithmetic.digits (tune A a+a+1) a (H z)) := by
  simp only [aligned]
  exact fmul (fast_const _) hH

end Wide
end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fine Reindex
section

/-! Feed the uniform compiler by binary precision level, without supplying a rounded real grid depth. -/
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
set_option maxHeartbeats 370000

open DiscreteGaussianSpec (prepare_both)
open DiscreteGaussianGrowth (aux aux_fast)

namespace Binary

theorem flag_fast : Fast (fun x : Bool => x.toNat) := by
  have h : (fun x : Bool => x.toNat) = fun x => if x then 1 else 0 := by
    funext x
    cases x <;> rfl
  rw [h]
  exact (fast_id (α:=Bool)).branch (fast_const (1:ℕ)) (fast_const (0:ℕ))

theorem key_fast : Fast key := by
  have h := fast_id (α:=Input)
  have a := TMPair.pair.comp h.fst
  have b := TMPair.pair.comp h.snd.fst
  have c := TMPair.pair.comp h.snd.snd.fst
  have y := h.snd.snd.snd
  have f := TMPair.pair.comp ((flag_fast.comp y.fst).pair (flag_fast.comp y.snd.fst))
  have g := TMPair.pair.comp ((flag_fast.comp y.snd.snd.fst).pair (flag_fast.comp y.snd.snd.snd))
  have u := TMPair.pair.comp (a.pair b)
  have v := TMPair.pair.comp (c.pair (TMPair.pair.comp (f.pair g)))
  have hs := TMPair.pair.comp (u.pair v)
  exact hs

def level (A a : ℝ) (z : ℕ) :=
  let x := parse z
  key (x.1,x.2.1,(x.2.2.1.1,slope A a*x.2.2.1.2-2),x.2.2.2)

theorem level_fast (A a : ℝ) : Fast (level A a) := by
  have h := parse_fast
  have hd := nat_sub.comp ((fmul (fast_const (slope A a)) h.snd.snd.fst.snd).pair (fast_const 2))
  have ht := h.snd.snd.fst.fst.pair hd
  have hu := key_fast.comp (h.fst.pair (h.snd.fst.pair (ht.pair h.snd.snd.snd)))
  exact hu

def raw (m k p b q L : ℕ) (y : PulseChoice) :=
  key ((m-1,k-1),(p,b-2),(q-1,L),y)

theorem extract (A a : ℝ) (m k p b q L : ℕ) (y : PulseChoice) :
    level A a (raw m k p b q L y) =
      index m k p b q (Arithmetic.digits (tune A a+a+1) a L) y := by
  rw [level,raw,decode,aligned]
  rfl

def dimension (A a : ℝ) (z : ℕ) := size (parse (level A a z))
def emitted (A a : ℝ) (z : ℕ) : Circuit (dimension A a z) := program (parse (level A a z))

theorem uniform (A a : ℝ) :
    Fast (dimension A a) ∧ Uniform parameters _ (emitted A a) ∧
      Uniform parameters _ (fun z => dagger (emitted A a z)) :=
  ⟨printed.1.comp (level_fast A a),SmallUniform.uniform_reindex printed.2.1 (level_fast A a),
    SmallUniform.uniform_reindex printed.2.2 (level_fast A a)⟩
end Binary
end Wide
end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end
