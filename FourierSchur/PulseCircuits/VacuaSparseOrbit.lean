import FourierSchur.PulseGeneration.BookSeriesQuadrature
import FourierSchur.PulseGeneration.RouteInsertRateDense

-- Pulse Slot Vacua Sparse Orbit
section

/-! A repeated physical segment with exact sparse initialization and
cleanup. Both directions act on the masked register and the retained
clock using the same squared reference estimate. -/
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

open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open HaarTail (capacity)
open PulseGrid (CircuitBound quality traceTimes traceLabels clockDepth)
open HaarDynamics (chosen_nonzero)
open HaarFinalParam (cut power)
open Dispatch.Coordinate.Inline (Valid)
open PulseCompact.Program.Expanded (Represents)
open PulseCompact (clockWord)
open PulseSlot (header)
open PaddedPhysical (countPower smallPower SetZero blockHamiltonian)
open PulseSparseBridge (Gaussian)
variable {L' D' : ℕ} {a' A' C' : ℝ}

set_option maxHeartbeats 1500000 in
theorem wrapped_orbit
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
      BitCircuit.code (PulseSlot.header dual (traceLabels L' dual y i.val) (clockWord c (s i.val))))
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hprep : calibrated c a C)
    (dist : Haar.Design (2^p*1)) (x : I → States l l₁ (2^p) 1)
    (hd : letI : NeZero (2^p*1) := chosen_nonzero hg hr
          dist.Good (4*cut L' countPower) (Real.exp (-(C'*cut L' countPower*L'))))
    (hx : ∀ i, SetZero (x i)) (hv : HasSum (fun i => ‖x i‖^2) 1) :
    let q := repeats L' (HaarFinalParam.degree countPower)
    let b := capacity 1 L' countPower
    let U := series k p b q c a (traceLabels L' dual y) C (hk.trans_le hm) n h T
    let W := wrapped n m k p b q c a N (List.replicate R U).flatten
    let E := fun (v : States l l₁ (2^p) 1) u =>
      signal m b q N a z f g (PulseGrid.rotated dual dist v u)
    let Y := fun i => QueryPrecision.evolution (blockHamiltonian l l₁ (2^p*1) dual)
      (2^p*1:ℕ) y (x i)
    let ε := R * (2 * Real.exp (-A'*L'))
    CircuitBound W (fun i => E (x i)) (fun i => E (Y i)) ε ∧
      CircuitBound (dagger W) (fun i => E (Y i)) (fun i => E (x i)) ε := by
  intro q b U W E Y ε
  have hv' := orbit_repeat hk hk' hg hr hL ha hl hD hC hA hA' hc h T ht hm hn hm' dual y hn'
    z s R hR hσ hs hz f g P C hP hprep dist x hd hx hv
  exact wrapped_coherent m b q N a P C z f g (fun i => PulseGrid.rotated dual dist (x i))
    (fun i => PulseGrid.rotated dual dist (Y i)) (List.replicate R U).flatten (ε:=ε) hv'

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary

end
end

-- Pulse Slot Vacua Sparse Mass
section

/-! Putting orthogonal seed words next to the masked input. Their
superposition is measured by one physical norm, with no factor for
the number of choices. -/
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

open ActiveKeys (collect branch_mass)
open PulseGrid (CircuitBound)
variable {D σ r : ℕ}

theorem seed_mass {V : Circuit n} {x y : I → Fin r → Space n} {ε : ℝ}
    (hv : CircuitBound V x y ε)
    (e : Layout D n σ) (u : I → Fin r → Bits σ) (hu : ∀ i, Function.Injective (u i)) :
    let W := place e V
    let X := fun i => collect e (u i) (x i)
    let Y := fun i => collect e (u i) (y i)
    let F := fun i => ‖run W (X i) - Y i‖^2
    let G := fun i => ‖run (dagger W) (Y i) - X i‖^2
    (Summable F ∧ Real.sqrt (∑' i, F i) ≤ ε) ∧
      (Summable G ∧ Real.sqrt (∑' i, G i) ≤ ε) ∧
      ∀ i, ‖run W (X i) - Y i‖ ≤ ε ∧ ‖run (dagger W) (Y i) - X i‖ ≤ ε := by
  intro W X Y F G
  have he : G = F := by funext i; unfold G F; rw [backward]
  rw [he]
  have h : Summable F ∧ Real.sqrt (∑' i, F i) ≤ ε :=
    ActiveKeys.spectator_bound e u hu hv
  refine ⟨h,h,fun i => ?_⟩
  rw [backward,and_self,← Real.sqrt_sq (norm_nonneg _)]
  exact (Real.sqrt_le_sqrt (h.1.le_tsum i (fun _ _ => sq_nonneg _))).trans h.2

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary

end
end

-- Pulse Slot Vacua Sparse Segment
section

/-! The physical segment on an arbitrary retained seed layout, with
the two full output norms and the reference-system squared-norm bound. -/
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

open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open HaarTail (capacity)
open PulseGrid (CircuitBound quality traceTimes traceLabels clockDepth)
open HaarDynamics (chosen_nonzero)
open HaarFinalParam (cut power)
open Dispatch.Coordinate.Inline (Valid)
open PulseCompact.Program.Expanded (Represents)
open PulseCompact (clockWord)
open PulseSlot (header)
open PaddedPhysical (countPower smallPower SetZero blockHamiltonian)
open PulseSparseBridge (Gaussian)
variable {L' D' : ℕ} {a' A' C' : ℝ}

set_option maxHeartbeats 1500000 in
theorem wrapped_segment {D σ : ℕ}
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
      BitCircuit.code (PulseSlot.header dual (traceLabels L' dual y i.val) (clockWord c (s i.val))))
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hprep : calibrated c a C)
    (dist : Haar.Design (2^p*1)) (x : I → States l l₁ (2^p) 1)
    (hd : letI : NeZero (2^p*1) := chosen_nonzero hg hr
          dist.Good (4*cut L' countPower) (Real.exp (-(C'*cut L' countPower*L'))))
    (hx : ∀ i, SetZero (x i)) (hv : HasSum (fun i => ‖x i‖^2) 1) :
    let q := repeats L' (HaarFinalParam.degree countPower)
    let b := capacity 1 L' countPower
    ∀ (e : Layout D (total n m k p b q c a N) σ)
      (u : I → Fin dist.n → Bits σ), (∀ i, Function.Injective (u i)) →
    let U := series k p b q c a (traceLabels L' dual y) C (hk.trans_le hm) n h T
    let W := wrapped n m k p b q c a N (List.replicate R U).flatten
    let E := fun (v : States l l₁ (2^p) 1) u =>
      signal m b q N a z f g (PulseGrid.rotated dual dist v u)
    let Y := fun i => QueryPrecision.evolution (blockHamiltonian l l₁ (2^p*1) dual)
      (2^p*1:ℕ) y (x i)
    let ε := R * (2 * Real.exp (-A'*L'))
    let F := place e W
    let X := fun i => ActiveKeys.collect e (u i) (E (x i))
    let Z := fun i => ActiveKeys.collect e (u i) (E (Y i))
    let J := fun i => ‖run F (X i) - Z i‖^2
    let H := fun i => ‖run (dagger F) (Z i) - X i‖^2
    (Summable J ∧ Real.sqrt (∑' i, J i) ≤ ε) ∧
      (Summable H ∧ Real.sqrt (∑' i, H i) ≤ ε) ∧
      ∀ i, ‖run F (X i) - Z i‖ ≤ ε ∧ ‖run (dagger F) (Z i) - X i‖ ≤ ε := by
  intro q b e u hu
  have hv' := wrapped_orbit hk hk' hg hr hL ha hl hD hC hA hA' hc h T ht hm hn hm' dual y hn'
    z s R hR hσ hs hz f g P C hP hprep dist x hd hx hv
  exact seed_mass hv'.1 e u hu

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary

end
end

-- Digital Pulse Edge TM Book Promise Row
section

/-! The two promises of Algorithm 7.2 imply the single-row estimate along every partial product, with independent b, q and t. -/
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

set_option maxHeartbeats 1100000 in
theorem promise_row (hk : l ≤ k) (hl : l₁ ≤ k)
    (hr : 2*1 ≤ b) (hb : 2 ≤ b) (e : totalWidth k 1 b κ τ₁ ≤ N) (U : Circuit N)
    (hu : CellWorks hr hb e U (2^p) q₀ δ₀)
    (dual : Bool) (y : PulseChoice) (ht : |t₀| ≤ 1) (hδ : 0 ≤ δ₀)
    (v : HaarPulse.Pulse.W l l₁ (2^p) 1)
    (hv : Promise l l₁ hr (chosen 1 ⟨p,rfl⟩ dual y) q₀ (frac κ τ₁) t₀ v)
    (j : Fin (2^p)) (as : List (Fin (2^p))) :
    let op := chosen 1 ⟨p,rfl⟩ dual y
    let P := guardedBlock l l₁ op b t₀
    (groupCost (g:=2^p) (r:=1) hr hb e U ⟨p,rfl⟩ j dual y hk hl t₀ (groupProduct P as v))^2 ≤
      (‖v‖*δ₀)^2 := by
  intro op P
  have h := row_prefix (k:=l) (l:=l₁) ⟨p,rfl⟩ hk hl hr hb e U hu dual y ht hδ j as v
  obtain ⟨_,h₀⟩ := (admissible_iff (k:=l) (l:=l₁) hr op q₀ (frac κ τ₁) t₀ v).mp
    ((promise_iff (k:=l) (l:=l₁) hr op q₀ (frac κ τ₁) t₀ v).mp hv)
  have hz (a : Fin (2^p)) : ‖lost l l₁ hr op q₀ (frac κ τ₁) t₀ a v‖ = 0 :=
    (norm_eq_zero (E:=PulseCoordinate.Waves (States l l₁ (2^p) 1) (2^p) 1)).mpr (h₀ a)
  have hh : DigitalPulse.Edge.rowBound l l₁ hr op q₀ (frac κ τ₁) t₀ δ₀ v = ‖v‖ * δ₀ := by
    simp only [DigitalPulse.Edge.rowBound,hz,Finset.sum_const_zero,mul_zero,add_zero]
  exact h.trans_eq (congrArg (fun a => a^2) hh)

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Promise Mass
section

/-! A single promised input may be used in the coherent reference scan. -/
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

theorem promise_singleton
    (hk : l ≤ k) (hl : l₁ ≤ k)
    (hr : 2*1 ≤ b) (hb : 2 ≤ b) (e : totalWidth k 1 b κ τ₁ ≤ N) (U : Circuit N)
    (hu : CellWorks hr hb e U (2^p) q₀ δ₀)
    (dual : Bool) (y : PulseChoice) (ht : |t₀| ≤ 1) (hδ : 0 ≤ δ₀)
    (v : HaarPulse.Pulse.W l l₁ (2^p) 1)
    (hv : Promise l l₁ hr (chosen 1 ⟨p,rfl⟩ dual y) q₀ (frac κ τ₁) t₀ v)
    (j : Fin (2^p)) (as : List (Fin (2^p))) :
    let op := chosen 1 ⟨p,rfl⟩ dual y
    let P := guardedBlock l l₁ op b t₀
    let r := fun _ : Unit => ∑ _ : Fin 1,
      (groupCost (g:=2^p) (r:=1) hr hb e U ⟨p,rfl⟩ j dual y hk hl t₀ (groupProduct P as v))^2
    Summable r ∧ Real.sqrt (∑' i, r i) ≤ ‖v‖*δ₀ := by
  intro op P r
  refine ⟨(hasSum_fintype r).summable,Real.sqrt_le_iff.mpr ⟨mul_nonneg (norm_nonneg _) hδ,?_⟩⟩
  simpa only [r,Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_smul,
    tsum_fintype,Fintype.card_unit] using promise_row hk hl hr hb e U hu dual y ht hδ v hv j as

theorem promise_scan {x : ℝ} (hx : 0 ≤ x)
    (h : CoherentBound (fun _ : Unit => fun _ : Fin 1 => x) δ₀) : x ≤ δ₀ := by
  simpa only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Fintype.card_unit,one_smul,Real.norm_eq_abs,abs_of_nonneg hx,Real.sqrt_sq hx] using h.2

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Promise Scan
section

/-! A sparse-coordinate pulse under precisely the length and padded norm promises. Both word choices have the same error. -/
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

set_option maxHeartbeats 2600000 in
theorem promise_reference (hm : 0 < m)
    (hk : l ≤ k) (hl : l₁ ≤ k)
    (hr : 2*1 ≤ b) (hb : 2 ≤ b) (e : totalWidth k 1 b κ τ₁ ≤ N) (U : Circuit N)
    (hu : CellWorks hr hb e U (2^p) q₀ δ₀)
    (dual : Bool) (y : PulseChoice) (ht : |t₀| ≤ 1) (hδ : 0 ≤ δ₀)
    (v : HaarPulse.Pulse.W l l₁ (2^p) 1)
    (hv : Promise l l₁ hr (chosen 1 ⟨p,rfl⟩ dual y) q₀ (frac κ τ₁) t₀ v)
    (f : PulseSparsePlace.rowWidth l m (b^2) κ τ₁ ≤ M₁) (g : PulseSparsePlace.rowWidth l₁ m (b^2) κ τ₁ ≤ B₂)
    (X : Circuit M₁) (Y : Circuit B₂)
    (hf : faithful (k:=l) (m:=m) (w:=0) hr hb e U f X) (hf' : noCross f X)
    (hg : faithful (k:=l₁) (m:=m) (w:=0) hr hb e U g Y) (hg' : noCross g Y) :
    let op := chosen 1 ⟨p,rfl⟩ dual y
    let z := (op.groupH l l₁).U t₀ v
    comparison (m:=m) (B:=b^2) (κ:=κ) (τ:=τ₁) (k:=l) (l:=l₁)
      p k f g X Y dual y (clockWord τ₁ t₀) v z ≤ (2^p:ℕ)*(‖v‖*δ₀) := by
  intro op z
  have hov := ((admissible_iff (k:=l) (l:=l₁) hr op q₀ (frac κ τ₁) t₀ v).mp
    ((promise_iff (k:=l) (l:=l₁) hr op q₀ (frac κ τ₁) t₀ v).mp hv)).1
  unfold z
  rw [← groupedPulse_good op b t₀ v hov]
  refine promise_scan (Real.sqrt_nonneg _) ?_
  have hc := promise_singleton hk hl hr hb e U hu dual y ht hδ v hv
  cases hy : y.1
  · obtain ⟨B,_,hB⟩ := PulseSparsePlace.control X
    simp only [PulseSlot.compareLeft (k:=l) (l:=l₁) (p:=p) (b:=b) (κ:=κ) (m:=m) (τ:=τ₁)
      k f g X Y B hB ⟨p,rfl⟩ dual y hy]
    have hBase := PulseSlot.scanLeft (k:=l) (l:=l₁) (p:=p) (τ:=τ₁) (b:=b) (m:=m) (κ:=κ)
      (K:=k) (I:=Unit) (d:=1) (N:=N) (M:=M₁)
    dsimp only [Nat.pow_zero] at hBase
    have hR := hBase
      hm hk hl hr hb e U f X hf B hB hf' ⟨p,rfl⟩ dual y hy
      (fun _ : Unit => fun _ : Fin 1 => v) t₀ (‖v‖*δ₀)
    dsimp only [PulseSlot.sparseLeft,op] at hR ⊢
    dsimp only [RoutingRecord.Word] at hc hR
    apply hR
    intro j as
    specialize hc j as
    exact hc
  · obtain ⟨B,_,hB⟩ := PulseSparsePlace.control Y
    simp only [PulseSlot.compareRight (k:=l) (l:=l₁) (p:=p) (b:=b) (κ:=κ) (m:=m) (τ:=τ₁)
      k f g X Y B hB ⟨p,rfl⟩ dual y hy]
    have hBase := PulseSlot.scanRight (k:=l) (l:=l₁) (p:=p) (τ:=τ₁) (b:=b) (m:=m) (κ:=κ)
      (K:=k) (I:=Unit) (d:=1) (N:=N) (M:=B₂)
    dsimp only [Nat.pow_zero] at hBase
    have hR := hBase
      hm hk hl hr hb e U g Y hg B hB hg' ⟨p,rfl⟩ dual y hy
      (fun _ : Unit => fun _ : Fin 1 => v) t₀ (‖v‖*δ₀)
    dsimp only [PulseSlot.sparseRight,op] at hR ⊢
    dsimp only [RoutingRecord.Word] at hc hR
    apply hR
    intro j as
    specialize hc j as
    exact hc

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Promise Calibrated
section

/-! Apply the promised sparse scan to the printed matrix processor and any valid recursive subroutine. -/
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

set_option maxHeartbeats 1600000 in
theorem promise_charged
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
      q₀ (Deploy.fractionAt (Arithmetic.digits A' a' C')) t₀ v) :
    let d := Arithmetic.digits A' a' C'
    let e := padding b d N
    let f := refBound hk hm hf b q₀ d e
    let g := refBound hk hm hg b q₀ d e
    let R := reference m k b q₀ d (branch h T)
    let op := chosen 1 ⟨p,rfl⟩ dual y
    let w := (op.groupH l l₁).U t₀ v
    comparison (m:=referenceSize k m) (B:=b^2) (κ:=2*d) (τ:=ticks d) (k:=l) (l:=l₁)
      p k f g R R dual y (clockWord (ticks d) t₀) v w ≤
      (2^p:ℕ)*(‖v‖*Real.exp (-A'*C')) := by
  intro d e f g R op w
  have hr : 2*1 ≤ b := hb
  obtain ⟨E,hE⟩ := calibration k (2^p) hr hb hk hq hA ha hL hu he hq' h T ht
  have hw := physical_room (cellOrder k 1 b d).symm E
  have hx := matched_all hk hm hf hb (branch h T) E hw
  have hy := matched_all hk hm hg hb (branch h T) E hw
  refine promise_reference (size_pos k m) hf hg hr hb hw (core k b q₀ d (branch h T) E) hE.gates
    dual y hu' (Real.exp_pos _).le v ?_ f g R R hx.1 hx.2 hy.1 hy.2
  rw [frac,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact hv

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Promise Coordinates
section

/-! A stand-alone pulse uses the coordinate basis of its chosen field on both sides. There is no change-of-grid loss in this convention. -/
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

open PulseSparseSample (words words_turn wave fromCells turn_fromCells)
open PulseSparseRotate (turn)

def readWave (P : Circuit (gridBits 1 1 κ)) (y : PulseChoice)
    (v : HaarPulse.Pulse.W l l₁ (2^p) 1) : Vec p l l₁ κ :=
  PulseSparseSample.sample P l l₁ p y.2.2.1 v

theorem readWave_bound (P : Circuit (gridBits 1 1 κ)) (y : PulseChoice)
    (v : HaarPulse.Pulse.W l l₁ (2^p) 1) : ‖readWave P y v‖ ≤ ‖v‖ := by
  rw [readWave,PulseSparseSample.sample,LinearIsometry.norm_map]
  exact PulseGrid.encodeBasis_norm _ _ _

theorem readWave_exact (P : Circuit (gridBits 1 1 κ)) (y : PulseChoice)
    (v : HaarPulse.Pulse.W l l₁ (2^p) 1) :
    PulseSparseRotate.turn P y.2.2.1 (PulseSparseSample.words (wordGate p l l₁ y) (readWave P y v)) =
      PulseSparseSample.wave κ p l l₁ y v := by
  rw [words_turn,readWave,PulseSparseSample.sample,turn_fromCells]
  rfl

theorem readWave_error (k : ℕ)
    (f : PulseSparsePlace.rowWidth l m (b^2) κ τ₁ ≤ M₁)
    (g : PulseSparsePlace.rowWidth l₁ m (b^2) κ τ₁ ≤ B₂)
    (X : Circuit M₁) (Y : Circuit B₂)
    (P : Circuit (gridBits 1 1 κ)) (dual : Bool) (y : PulseChoice)
    (s : BitVec (τ₁+2)) (v w : HaarPulse.Pulse.W l l₁ (2^p) 1) :
    let F := PulseSparseSample.words (wordGate p l l₁ y)
    digitalError (m:=m) (B:=b^2) (κ:=κ) (τ:=τ₁) (k:=l) (l:=l₁)
      k f g X Y P dual y s (F (readWave P y v)) (F (readWave P y w)) =
    comparison (m:=m) (B:=b^2) (κ:=κ) (τ:=τ₁) (k:=l) (l:=l₁)
      p k f g X Y dual y s v w := by
  simp only [digitalError,readWave_exact,comparison]

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end
