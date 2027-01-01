import FourierSchur.PulseCircuits.PaddedClock
import FourierSchur.PulseCircuits.VariableScan
import FourierSchur.PulseGeneration.Trace
import FourierSchur.PulseCircuits.VariableVacuum

-- Pulse Sparse Sample Empty
section

/-! # Empty word pairs, including the vanishing capacity case -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

open HaarLoops (States initial)
open HaarPulse.Pulse (family)
open HaarDynamics HaarFinalParam
open HaarTail (groupedPulse)
open PulseGrid (clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prepError prep_clock)
open scoped Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type*} {L c D h d : ℕ} {a A C ε : ℝ}

open PulseGrid (initialGrid samplePrepared)
universe ι

open PulseGrid (quality quality_pos traceTimes traceLabels traceTimes_bound orbit_reference
  repetition repetition_length repeat_reference)
open PaddedPhysical (countPower smallPower orbit orbit_norm SetZero schedule_budget orbit_end)
set_option maxHeartbeats 1900000

open PulseGrid (pairBits jointData)
open PaddedPhysical (blockHamiltonian repetitions)
open OriginalAlphabet (seededData)
open HaarTail (groupLoop_budget)

open OriginalAlphabet (designCoefficient bill timePrecision)
open OriginalAlphabet.Retained (State coefficient correct digits_linear front)
open OriginalAlphabet.VacuumGrid (rawBits)
open PulseSlot.Signed (signed_controls digits decoded query)
open PulseGrid (call_accuracy range_weight callExponent real_alphabet)
open PulseSlot (scalePoly scaled_price)
variable {j price ω : ℕ} {P : ℝ}
open HaarPair (ops first second left right)
open Tableaux WordCasimir
open Collective (swapSum contractSum)
open PaddedPhysical (blockEntry kills_absent)
open OriginalAlphabet (interaction)
variable {s : ℕ}

theorem empty_left (l s D : ℕ) (i j : Fin s) : ops 0 l s D false i j = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change left i j x.val = 0
  ext ⟨a,b⟩
  change vec 0 s (E 0 i j (first b x.val)) a = 0
  rw [kills_absent _ i j (fun _ _ z => Fin.elim0 z),map_zero]
  rfl

theorem empty_right (k s D : ℕ) (i j : Fin s) : ops k 0 s D true i j = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change right i j x.val = 0
  ext ⟨a,b⟩
  change vec 0 s (E 0 i j (second a x.val)) b = 0
  rw [kills_absent _ i j (fun _ _ z => Fin.elim0 z),map_zero]
  rfl

theorem interaction_empty (h : k = 0 ∨ l = 0) (j D : ℕ) (dual : Bool) :
    interaction k l j D dual = 0 := by
  rcases h with rfl|rfl <;>
    simp [interaction,swapSum,contractSum,empty_left,empty_right]

theorem block_empty (h : k = 0 ∨ l = 0) (s : ℕ) (dual : Bool) :
    blockHamiltonian k l s dual = 0 := by
  rcases h with rfl|rfl <;>
    simp [blockHamiltonian,blockEntry,swapSum,contractSum,empty_left,empty_right]

theorem idle_defect (x : Model.Space m) :
    defect [] le_rfl x x = 0 := sub_self _

theorem specific_empty (h : k = 0 ∨ l = 0) (j D : ℕ) (dual : Bool) (x : ℝ)
    (price : ℕ) (hε : 0 ≤ ε) :
    PulseSlot.specific k l j D dual x price ε := by
  refine ⟨_,le_rfl,[],Nat.zero_le _,fun v _ => ?_⟩
  simp only [QueryPrecision.evolution,ModeDecomposition.rotation,
    interaction_empty h,smul_zero,NormedSpace.exp_zero,one_apply_eq_self,
    idle_defect,norm_zero]
  exact hε

theorem finite_empty (h : k = 0 ∨ l = 0)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (A C : ℝ) (price : ℕ) (dual : Bool) (y : ℝ) :
    finiteTrajectory.{ι} hg hr k l A C price dual y := by
  refine ⟨_,le_rfl,[],Nat.zero_le _,?_⟩
  intro I dist x _ _ _ Y
  simp only [Y,QueryPrecision.evolution,ModeDecomposition.rotation,
    block_empty h,smul_zero,NormedSpace.exp_zero,one_apply_eq_self,
    idle_defect]
  have hz := PulseGrid.coherent_zero I dist.n (Model.Space (pairBits k l (2^p) 1))
  exact ⟨hz.1,hz.2.trans (Real.exp_pos _).le⟩

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Variable Penalty
section

/-! Eliminate the intermediate scan error hypothesis with the matrix tails of the original vector. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open DigitalPulse DigitalPulse.Edge
open DigitalPulse.Edge.Guard (Trace Certified)
open PulseGrid
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {j₀ q : ℕ} {R₀ : Circuit j₀} {δ t : ℝ}

def budget (hr : 2*(2^w) ≤ b) (op : Pulse (2^p) (2^w)) (q j : ℕ)
    (t δ : ℝ) (x : Bundle p w K) :=
  rowBound x.k x.l hr op q j t δ x.state

theorem budget_nonneg (hr : 2*(2^w) ≤ b) (op : Pulse (2^p) (2^w)) (q j : ℕ)
    (t : ℝ) (hδ : 0 ≤ δ) (x : Bundle p w K) :
    0 ≤ budget hr op q j t δ x :=
  row_nonneg (k:=x.k) (l:=x.l) hr op q j t hδ x.state

theorem charge_bound (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (hu : CellWorks hr hb hw U (2^p) q δ) (dual : Bool) (y : PulseChoice)
    (ht : |t| ≤ 1) (hδ : 0 ≤ δ) (a : Word p) (L : List (Word p)) (x : Bundle p w K) :
    let op := chosen (g:=2^p) (2^w) ⟨p,rfl⟩ dual y
    (charge hr hb hw U ⟨p,rfl⟩ dual y t t a L x)^2 ≤
      (budget hr op q (frac κ τ) t δ x)^2 := by
  intro op
  exact row_prefix (g:=2^p) ⟨p,rfl⟩ x.c.le x.d.le hr hb hw U hu dual y ht hδ a L x.state

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Physical Scan
section

/-! One physical width, workspace, matrix and list of marked calls for all
masks. The bound is on the total defect including the workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open DigitalPulse DigitalPulse.Edge
open DigitalPulse.Edge.Guard (Trace Certified)
open PulseGrid
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {j₀ q : ℕ} {R₀ : Circuit j₀} {δ t : ℝ}

variable {q₀ : ℕ}

theorem physical_scan (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (hu : CellWorks hr hb hw U (2^p) q δ) (tr : Trace R₀ U q₀)
    (dual : Bool) (y : PulseChoice) (ht : |t| ≤ 1) (hδ : 0 ≤ δ) :
    let op := chosen (g:=2^p) (2^w) ⟨p,rfl⟩ dual y
    let f := initial (p:=p) (w:=w) (K:=K) κ y.2.2.1
    ∃ M, ∃ e : Width K p w κ ≤ M, ∃ C : Circuit M,
      C.length ≤ 2*walshCost K p y + price K p w b κ τ U.length ∧
      Trace R₀ C (2^p*q₀) ∧
      ∀ x : Bundle p w K, ‖defect C e (f x) (f (evolve op t x))‖ ≤
        totalBound x.k x.l hr op q (frac κ τ) t δ x.state := by
  intro op f
  have H := dense.{0} (p:=p) hr hb hw U tr ⟨p,rfl⟩ dual y t t
  obtain ⟨M,e,V,hV,tv,hv⟩ := Certified.pointwise H
    (budget hr op q (frac κ τ) t δ) (budget_nonneg hr op q (frac κ τ) t hδ)
    (charge_bound hr hb hw U hu dual y ht hδ)
  obtain ⟨B,hB,he⟩ := basis K p w κ dual y
  refine ⟨M,e,wrap e B V,?_,Guard.both_sides _ tv,?_⟩
  · rw [wrap_length]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hB) hV
  intro x
  exact (basis_error dual y t b e V B he x).trans (add_le_add (hv x) le_rfl)

end FourierSchur.PulseSlot.Variable

end
end
