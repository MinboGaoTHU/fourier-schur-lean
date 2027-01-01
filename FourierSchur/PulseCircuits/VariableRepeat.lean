import FourierSchur.PulseCircuits.VariableScan
import FourierSchur.SparsePulses.SampleFull
import FourierSchur.PulseCircuits.PaddedClock
import FourierSchur.PulseCircuits.TapePrinted
import FourierSchur.AlphabetCircuits.HotControl
import FourierSchur.PulseGeneration.EdgePhysical
import FourierSchur.CircuitPrimitives.SmallUniformBlockAddress

-- Pulse Slot Variable Repeat
section

/-! Actual repetition of one physical word, including the four-power
time scale, the seeded state and the approximation of its final orbit. -/
set_option autoImplicit false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open PulseSlot.Visit (budget)
open PulseGrid
open Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature PaddedPhysical
open Model (run Circuit)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}
variable {y u : ℝ}

universe ι
variable {p w : ℕ}
variable {N price : ℕ}

variable {o q a₀ : ℕ} {T : Circuit o}

theorem finite_trajectory
    (hg : (2^p) = Moments.groupCount K (bits L countPower D))
    (hr : (2^w) = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD₁ : 1 ≤ D) (dual d : Bool) (y : ℝ) (hy : |y| ≤ (((2^p)*(2^w):ℕ):ℝ)/D)
    (hs : (2*(countPower+4+smallPower ((A+1)+1) (a+1)*4))^2 ≤ L)
    (hf : let m := (schedule L dual y).length
          let t := traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1) a))
          m ≤ cap L countPower → (∀ i < m, |t i| ≤ duration L countPower) →
          Variable.word.{ι} T a₀ q hg hr a ((A+1)+1) C m price dual d (traceLabels L dual y) t) :
    Variable.path.{ι} T a₀ (repetitions L (A+1) a * (OriginalAlphabet.PulseAddress.total L*q)) hg hr a A C price dual d y := by
  let n := repetitions L (A+1) a
  let u := PaddedTime.scale y n
  let κ := wordBits a ((A+1)+1) L
  let m := (schedule L dual y).length
  have hgr : (2^p)*(2^w) = 2^bits L countPower D := by rw [hg,hr,Moments.group_partition]
  have hN := PaddedTime.fixed_subdivision hL hD₁ hgr (smallPower ((A+1)+1) (a+1))
  have hu : |u| ≤ ((L:ℝ)^(smallPower ((A+1)+1) (a+1)))⁻¹ := (hN.2 y hy).1
  have ht : ∀ i < m, |traceTimes L dual y u i| ≤ duration L countPower :=
    fun i _ => traceTimes_bound hL hu dual y i
  obtain ⟨M,e,V,hV,hv⟩ := hf (schedule_budget hL dual y).1 ht
  refine ⟨M,e,repetition V n,?_,?_⟩
  · rw [← OriginalAlphabet.PulseAddress.count L dual y]
    have hb := Visit.repeat_count hV n
    rw [← mul_assoc n m price] at hb
    exact hb.mono (Nat.mul_le_mul_right price (schedule_count hL (A+1) a dual y))
  intro k l c₁ c₂ I dist x hd hk hk' hx hn Y
  let op := chosen (2^w) (chosen_count hg) dual
  have h₁ (w₁ : I → States k l (2^p) (2^w)) (hw : ∀ i, SetZero (w₁ i)) (hn' : HasSum (fun i => ‖w₁ i‖^2) 1) :
      CoherentBound (fun i z => defect V e
        (seeded c₁ c₂ κ d dual dist (w₁ i) z)
        (seeded c₁ c₂ κ d dual dist (orbit dual y (w₁ i) (u^4)) z))
        (2*Real.exp (-((A+1)+1)*L)) := by
    let v := fun i => pulseState (k:=k) (l:=l) (g:=(2^p)) (r:=(2^w)) dual dist (w₁ i)
      (op ∘ traceLabels L dual y) (traceTimes L dual y u) m
    have h₀ := hv c₁ c₂ dist w₁ hd hk hk' hn'
    have hfirst := orbit_reference (k:=k) (l:=l) (A:=(A+1)+1) κ d hg hr dual dist w₁ hw hn' hL ha hl
      hD hC hd hk hk' y u hu
    have h₂ : CoherentBound (fun i z => initial κ d (framed c₁ c₂ (v i z)) -
        seeded c₁ c₂ κ d dual dist (orbit dual y (w₁ i) (u^4)) z)
        (Real.exp (-((A+1)+1)*L)) := by
      simp only [CoherentBound,seeded,layout_distance]
      exact hfirst
    rw [two_mul (Real.exp (-((A+1)+1)*L))]
    exact defect_trans (I:=I) (n:=dist.n) V e
      (fun i z => seeded c₁ c₂ κ d dual dist (w₁ i) z)
      (fun i z => initial κ d (framed c₁ c₂ (v i z)))
      (fun i z => seeded c₁ c₂ κ d dual dist (orbit dual y (w₁ i) (u^4)) z)
      h₀ h₂
  have h₂ := seeded_repeat c₁ c₂ κ d dual dist V e y n hN.1 x hx hn h₁
  exact ⟨h₂.1,h₂.2.trans (groupLoop_budget hL A a hs)⟩

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Scale
section

/-! Passing from the normalized coherent estimate to arbitrary magnitudes
in the individual sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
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

open NandCompiler PulseGrid

open Control (flat)
open GridFlagAux (turn)
open Visit (budget)

variable {q a₀ s B : ℕ} {Z : Circuit s} {ε : ℝ}
open PaddedPhysical (SetZero)
open OriginalAlphabet.VacuumGrid (target)
open scoped Real

theorem scale_active {dual : Bool} {y : ℝ}
    {V : Circuit M} (h : width (Pair p w K) ≤ M)
    (c : Frame p w K k) (f : Frame p w K l) (x : States k l (2^p) (2^w)) (hx : SetZero x)
    (unit : x ≠ 0 → ∀ v : States k l (2^p) (2^w), SetZero v → ‖v‖ = 1 →
      ‖defect V h (padData c f v) (padData c f (target k l (2^p) (2^w) dual y v))‖ ≤ ε) :
    ‖defect V h (padData c f x) (padData c f (target k l (2^p) (2^w) dual y x))‖ ≤ ‖x‖*ε := by
  by_cases hz : x = 0
  · simp [defect,hz]
  let t := (‖x‖:ℂ)⁻¹
  have ht : ‖t‖ = ‖x‖⁻¹ := by
    rw [show t = (‖x‖:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  have hu : ‖t • x‖ = 1 := by rw [norm_smul,ht,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hb := unit hz _ (SetZero.smul hx t) hu
  simp only [defect,map_smul,← smul_sub,norm_smul,ht] at hb
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hz)).mp hb

theorem pointwise_block {dual : Bool} {y : ℝ} (hf : cleanBlock.{0} Z a₀ q K p w B dual y ε) :
    ∃ M, ∃ h : width (Pair p w K) ≤ M, ∃ V : Circuit M, budget Z a₀ V q B ∧
    ∀ x : AllWords p w K, withinCapacity x → ∀ i,
      ‖defect V h (wordPart i (x i)) (wordPart i (moved dual y x i))‖ ≤ ‖x i‖*ε := by
  obtain ⟨M,h,V,hV,he⟩ := hf
  refine ⟨M,h,V,hV,?_⟩
  intro x hx i
  let c : Frame p w K (occupied i.1.1).card := .sites i.1.1 i.1.2
  let f : Frame p w K (occupied i.2.1).card := .sites i.2.1 i.2.2
  apply scale_active (dual:=dual) (y:=y) h c f (x i) (hx i).1
  intro hz v hv hn
  obtain ⟨hk,hl⟩ := (hx i).2 hz
  have h₀ := (he c f (fun _ : Unit => v) hk hl (fun _ => hv) (by simp [hn])).2
  rw [tsum_fintype,Fintype.sum_unique,Real.sqrt_sq (norm_nonneg _)] at h₀
  exact h₀

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Tensor
section

/-! A shared tensor processor, active length independent, for the complete
chronological word. The price is computed before choosing both masks. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open PulseSlot.Visit (solved copied)
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarFinalParam HaarQuadrature
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical OriginalAlphabet OriginalAlphabet.VacuumGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}
variable {k l j : ℕ} {C x : ℝ}

variable {o : ℕ} {T : Circuit o}

variable {p w : ℕ}

def pulsePrice (K p w L : ℕ) (a A : ℝ) :=
  let τ := clockDepth a (quality ((A+1)+1) a countPower) L countPower
  let b := HaarTail.capacity (2^w) L countPower
  let n := ⌈guardedCost (K+b^2) (Price (2^w) b (repeats L (degree countPower)) τ τ 0)⌉₊
  perStep K p w L countPower (2*τ) τ n

theorem dense_from_tensor (hg : (2^p) = Moments.groupCount K (bits L countPower D))
    (hr : (2^w) = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hD₁ : 1 ≤ D)
    (hs : solved T (2^w) L a A) (hC : 128*(a+1) ≤ C)
    (dual grid : Bool) (y : ℝ) (hy : |y| ≤ (((2^p)*(2^w):ℕ):ℝ)/D)
    (sample : ℕ → ℝ) (hsample : ∀ j < (PaddedPhysical.schedule L dual y).length,
       PulseCompact.Program.Resolution (clockDepth a (quality ((A+1)+1) a countPower) L countPower)
         (sample j) (traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1) a)) j)) :
    Variable.path.{ι} T 1 (copied L (2^p) a A) hg hr a A C
      (pulsePrice K p w L a A) dual grid y := by
  have hL := H.1
  let A' := quality ((A+1)+1) a countPower
  have hp : 0 < A' := quality_pos (by linarith) ha
  have hex : Real.exp (A'+4*(a+1)) ≤ L :=
    (Real.exp_le_exp.mpr (by linarith)).trans H.2.2.1
  obtain ⟨N,hw,U,hu,hwork⟩ := Visit.pick_tensor hg hr ha hA H hD hs
  have hprog : PulseCompact.Program.achieved.{ι} hg hr (capacity_room (2^w) H.1 countPower)
      (capacity_two H.1 countPower) hw U (quality ((A+1)+1) a countPower) C := PulseCompact.Program.achieve.{ι} hg hr hL ha H.2.1 hD hC hp H.2.2.1 hw hwork
  refine Variable.finite_trajectory.{ι} (q:=(2^p)*repeats L (degree countPower)) hg hr hL ha H.2.1 hD hC hD₁ dual grid y hy H.2.2.2.2 ?_
  intro h t hh ht
  let seq := traceLabels L dual y
  obtain ⟨M,e,V,hV,tV,hv⟩ := dense_track.{ι} hg hr hL ha H.2.1 hD hC hp hex hw U (.call (T:=U))
    hprog dual grid seq t hh ht sample hsample
  refine ⟨M,e,V,?_,?_⟩
  · exact in_word hu tV hV
  intro k l c₁ c₂ I dist z hd hk' hl' hx op v X
  have Hx := hv c₁ c₂ dist z hd hk' hl' hx
  exact ⟨Hx.1,Hx.2.trans (track_budget hg hr hL ha hD hh ((A+1)+1))⟩

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Together
section

/-! The cleaned block, simultaneous in both active masks, for arbitrary
magnitudes. The time digit and masks may later be entangled with a reference. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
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

open NandCompiler PulseGrid

open Control (flat)
open GridFlagAux (turn)
open Visit (budget)

variable {q a₀ s B : ℕ} {Z : Circuit s} {ε : ℝ}
open PaddedPhysical (SetZero)
open OriginalAlphabet.VacuumGrid (target)
open scoped Real

theorem together_block {dual : Bool} {y : ℝ} (hε : 0 ≤ ε)
    (hf : cleanBlock.{0} Z a₀ q K p w B dual y ε) :
    ∃ N, ∃ e : width (Pair p w K) ≤ N, ∃ U : Circuit N,
      budget Z a₀ U q (2*saveCost p w K+B) ∧
      ∀ x : AllWords p w K, withinCapacity x →
        ‖defect U e (collect x) (collect (moved dual y x))‖ ≤ ‖collect x‖*ε := by
  obtain ⟨M,h,V,hV,he⟩ := pointwise_block hf
  obtain ⟨N,e,U,hU,hu⟩ := words_error h hV
  refine ⟨N,e,U,hU,?_⟩
  intro x hx
  rw [← Real.sqrt_sq (norm_nonneg _),hu]
  have ha := (DigitalPulse.Edge.compare_reference
    (D:=fun i => ‖defect V h (wordPart i (x i)) (wordPart i (moved dual y x i))‖)
    (v:=fun i => ‖x i‖) hε (hasSum_fintype _).summable
    (fun i => ⟨norm_nonneg _,he x hx i⟩)).2
  simp only [tsum_fintype,← collect_square,Real.sqrt_sq (norm_nonneg _)] at ha
  exact ha

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Clocks
section

/-! The same processor before any mask, both directions of the uniformly
generated clock service, and the genuine output state for every time digit. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open PulseSlot.Padded
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

open OriginalAlphabet.PulseAddress (accuracy)
open SmallEraseTM (parameters)
variable {B₀ : ℝ} {dual : Bool} {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Digit.width B₀ a z)}

open PulseSlot.Visit (copied solved choose_tensor)
theorem generated_dense {σ : ℝ} (hσ : Rank.omega < σ) (ha : (power countPower:ℝ) ≤ a)
    (hA : 0 < A) (dual : Bool) :
    let A₀ := Playback.level A a
    let R := OriginalAlphabet.PulseAddress.Digit.width (A+1+1+1) a
    ∃ Q : ∀ z, Circuit (R z),
    Generation.Uniform parameters R Q ∧
    Generation.Uniform parameters R (fun z => dagger (Q z)) ∧
    Playback.Bank A₀ (a+1) (A+1+1+1) a dual Q ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K p w D L : ℕ) (hg : 2^p = Moments.groupCount K (bits L countPower D))
      (hr : 2^w = Moments.groupSize K (bits L countPower D)),
      ready a A₀ L → 1 ≤ D → (D:ℝ) ≤ Real.exp (a*L) →
      let b := HaarTail.capacity (2^w) L countPower
      let P := fourierPrice b L B σ (directFourier b L a (A₀+1+1+1) F s) E
      let A₁ := A₀+1+1+1
      ∃ o, ∃ T : Circuit o, (T.length:ℝ) ≤ P ∧ solved T (2^w) L a A₁ ∧
      ∀ j : Fin (timePrecision L A₀ (a+1)+2),
        let y := Retained.weight _ j * (((2^p)*(2^w):ℕ):ℝ) / D
        (∃ sample, Playback.record 0 0 K D L A₀ (A+1+1+1) a dual Q j y sample) ∧
        Variable.path.{ι} T 1 (copied L (2^p) a A₁) hg hr a A₁ (designCoefficient a)
          (pulsePrice K p w L a A₁) dual false y := by
  intro A₀ R
  have h₀ := hA.trans_le (Playback.level_large A a)
  obtain ⟨Q,hQ,hQ',Hq⟩ := Playback.bank A₀ (a+1) (A+1+1+1) a dual
  refine ⟨Q,hQ,hQ',Hq,?_⟩
  have hp : 0 < A₀+1+1+1 := by linarith
  obtain ⟨B,E,hB,H⟩ := tensor_from_fourier hσ ha hp
  obtain ⟨F,s,hF,H'⟩ := direct_fourier ha hp
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro K p w D L hg hr ht hd hD b P A₁
  have he := (evolution_bounds _ _ _).mp (max_le_iff.mp ht).1
  have hL := he.1
  have ht' := H K (2^p) (2^w) D L hg hr he hD _
    (H' b L (DigitalPulse.capacity_two hL countPower) (by omega))
  obtain ⟨o,T,hT,hs⟩ := choose_tensor ht' hL
  refine ⟨o,T,hT,hs,?_⟩
  intro j y
  have hy := PaddedTime.rescale (Retained.weight_bound _ j) (2^p*2^w) D
  obtain ⟨sample,hrecord⟩ := Playback.physical_record Hq (Playback.level_exact A a)
    (size_eq hg hr) hL hd 0 0 K j
  exact ⟨⟨sample,hrecord⟩,dense_from_tensor.{ι} hg hr ha hp he hD hd hs
    (coefficient_lower a) dual false y hy sample (fun i hi => (hrecord i hi).2.2.2.1)⟩

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Retained
section

/-! A single controlled list on the actual retained time and the full
masked input family. The error includes cleanup and arbitrary references. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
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

open NandCompiler PulseGrid

open Control (flat)
open GridFlagAux (turn)
open Visit (budget)

variable {q a₀ s B : ℕ} {Z : Circuit s} {ε : ℝ}
open PaddedPhysical (SetZero)
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open scoped Real

open Control
open Retained (value front coherent_reference input)
variable {D L d : ℕ} {A a : ℝ}

universe ι
def atTime (Z : Circuit s) (a₀ q K p w D L B : ℕ) (dual : Bool) (A a : ℝ) : Prop :=
  let b := timePrecision L A (a+1)
  ∃ M, ∃ hw : width (Pair p w K) ≤ M, ∃ U : Circuit (b+2+M),
    budget Z (a₀+1) U ((b+2)*q) ((b+2)*(22*(2*saveCost p w K+B))) ∧
    ∀ {I : Type ι} (x : I → Bits (b+2) → ℝ) (v : I → Bits (b+2) → inputs p w K),
      (∀ i u, v i u ≠ 0 → |x i u| ≤ 1 ∧ Retained.bits b (x i u) = u) →
      HasSum (fun i => ∑ u, ‖v i u‖^2) 1 →
      let f := encodeWords (p:=p) (w:=w) (K:=K)
      let w' := fun i u => action D dual (x i u) (v i u)
      let err := fun i => ‖defect U (Nat.add_le_add_left hw (b+2))
        (input f (v i)) (input f (w' i))‖^2
      Summable err ∧ √(∑' i,err i) ≤ Real.exp (-A*L)

theorem join_digits (hd : 1 ≤ D) (hL : 240 ≤ L) (e : 2^p*2^w = 2^d)
    (hs : ((2^p*2^w:ℕ):ℝ) ≤ Real.exp ((a+1)*L)) (dual : Bool)
    (hc : Retained.coefficient A (a+1) ≤ L)
    (hb : ∀ j : Fin (timePrecision L A (a+1)+2),
      let z := Retained.weight _ j * ((2^p*2^w:ℕ):ℝ)/D
      cleanBlock.{0} Z a₀ q K p w B dual z (Real.exp (-(A+1+1)*L))) :
    atTime.{ι} Z a₀ q K p w D L B dual A a := by
  unfold atTime
  intro b
  let f := encodeWords (p:=p) (w:=w) (K:=K)
  obtain ⟨M,hw,U,hU,hu⟩ := Visit.printed_digits (R:=Z) (a:=a₀) (q:=q)
    (B:=2*saveCost p w K+B) (δ:=Real.exp (-(A+1+1)*L)) b f
    (action D dual) (action_zero D dual) (action_add D dual) (action_norm D dual)
    (Real.exp_pos _).le (by
      intro j
      obtain ⟨M,h,V,hV,hv⟩ := together_block (Real.exp_pos _).le (hb j)
      refine ⟨M,h,V,hV,?_⟩
      intro v
      have h₀ := hv (wordsAt v) (allowed v)
      rw [show ‖collect (wordsAt v)‖ = ‖v‖ from encodeWords_norm v] at h₀
      exact h₀)
  refine ⟨M,hw,U,hU,?_⟩
  intro I x v hx hn g w' err
  apply coherent_reference g hw U v w' (Real.exp_pos _).le hn
  intro i u ψ hψ
  exact adjust_time hd hL e hs dual A hw u (v i u) (x i u) (hx i u) _
    ((hu u (v i u) ψ hψ).trans
      (mul_le_mul_of_nonneg_left (Retained.bits_charge hL hc) (norm_nonneg _)))

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Timed
section

/-! A single physical tensor circuit, the actual clock program and cleaned
masked blocks on each signed digit, with all call multiplicities retained. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open PulseSlot.Padded
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

open OriginalAlphabet.PulseAddress (accuracy)
open SmallEraseTM (parameters)
variable {B₀ : ℝ} {dual : Bool} {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Digit.width B₀ a z)}

open PulseSlot.Visit (copied solved choose_tensor)
theorem clean_digits {σ : ℝ} (hσ : Rank.omega < σ) (ha : (power countPower:ℝ) ≤ a)
    (hA : 0 < A) (dual : Bool) :
    let A₀ := Playback.level A a
    let R := OriginalAlphabet.PulseAddress.Digit.width (A+1+1+1) a
    ∃ Q : ∀ z, Circuit (R z),
    Generation.Uniform parameters R Q ∧
    Generation.Uniform parameters R (fun z => dagger (Q z)) ∧
    Playback.Bank A₀ (a+1) (A+1+1+1) a dual Q ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K p w D L : ℕ) (_hg : 2^p = Moments.groupCount K (bits L countPower D))
      (_hr : 2^w = Moments.groupSize K (bits L countPower D)),
      ready a A₀ L → 1 ≤ D → (D:ℝ) ≤ Real.exp (a*L) →
      let b := HaarTail.capacity (2^w) L countPower
      let P := fourierPrice b L B σ (directFourier b L a (A₀+1+1+1) F s) E
      let A₁ := A₀+1+1+1
      ∃ o, ∃ T : Circuit o, (T.length:ℝ) ≤ P ∧ solved T (2^w) L a A₁ ∧
      ∀ j : Fin (timePrecision L A₀ (a+1)+2),
        let y := Retained.weight _ j * (((2^p)*(2^w):ℕ):ℝ) / D
        (∃ sample, Playback.record 0 0 K D L A₀ (A+1+1+1) a dual Q j y sample) ∧
        cleanBlock.{ι} T 1 (copied L (2^p) a A₁) K p w
          (blockCost K (2^p) (2^w) L D (pulsePrice K p w L a A₁) a (A₀+1+1))
          dual y (Real.exp (-(A₀+1+1)*L)) := by
  intro A₀ R
  obtain ⟨Q,hQ,hQ',Hq,F,B,s,E,hF,hB,H⟩ := generated_dense.{ι} hσ ha hA dual
  refine ⟨Q,hQ,hQ',Hq,F,B,s,E,hF,hB,?_⟩
  intro K p w D L hg hr ht hd hD b P A₁
  obtain ⟨o,T,hT,hs,hj⟩ := H K p w D L hg hr ht hd hD
  refine ⟨o,T,hT,hs,?_⟩
  intro j y
  have h₀ : 0 < A₀ := hA.trans_le (Playback.level_large A a)
  have hL := ((evolution_bounds _ _ _).mp (max_le_iff.mp ht).1).1
  exact ⟨(hj j).1,Variable.finite_block.{ι} (A:=A₀+1+1) hg hr hL ha (by linarith)
    hD dual y (hj j).2⟩

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable At Scale
section

/-! Physical time |y| ≤ s/D, with data and clocks entangled. Error on
uncomputing the full list is measured on precisely the same branches. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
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

open NandCompiler PulseGrid

open Control (flat)
open GridFlagAux (turn)
open Visit (budget)

variable {q a₀ s B : ℕ} {Z : Circuit s} {ε : ℝ}
open PaddedPhysical (SetZero)
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open scoped Real

open Control
open Retained (value front coherent_reference input)
variable {D L d : ℕ} {A a : ℝ}

universe ι
def evolveAt (dual : Bool) (y : ℝ) (x : inputs p w K) : inputs p w K :=
  ⟨WithLp.toLp 2 (fun i => Padded.runAt _ _ (2^p*2^w) dual y (x.val i)),by
    intro i hi
    change Padded.runAt _ _ _ dual y (x.val i) = 0
    rw [x.property i hi]
    apply Subtype.ext
    simp [Padded.runAt]⟩

theorem normalize_time (hd : 1 ≤ D) (dual : Bool) (y : ℝ) (x : inputs p w K) :
    action D dual (y*D/((2^p*2^w:ℕ):ℝ)) x = evolveAt dual y x := by
  apply Subtype.ext
  apply PiLp.ext
  exact fun i => Padded.normalized (by positivity) hd dual y (x.val i)

def calls (q L : ℕ) (A a : ℝ) := (timePrecision L A (a+1)+2)*q

def ordinaryGates (K p w L B : ℕ) (A a : ℝ) :=
  (timePrecision L A (a+1)+2)*(22*(2*saveCost p w K+B))

def atScale (Z : Circuit s) (a₀ q K p w D L B : ℕ) (dual : Bool) (A a : ℝ) : Prop :=
  let b := timePrecision L A (a+1)
  let q' := calls q L A a
  let cost := ordinaryGates K p w L B A a
  let S : ℝ := ((2^p*2^w:ℕ):ℝ)
  ∃ M, ∃ hw : width (Pair p w K) ≤ M, ∃ U : Circuit (b+2+M),
    budget Z (a₀+1) U q' cost ∧ budget (dagger Z) (a₀+1) (dagger U) q' cost ∧
    U.length ≤ cost + q'*(22^(a₀+1)*Z.length) ∧ (dagger U).length = U.length ∧
    ∀ {I : Type ι} (y : I → Bits (b+2) → ℝ) (v : I → Bits (b+2) → inputs p w K),
      (∀ i u, v i u ≠ 0 → |y i u| ≤ S/D ∧ Retained.bits b (y i u*D/S) = u) →
      HasSum (fun i => ∑ u, ‖v i u‖^2) 1 →
      let f := encodeWords (p:=p) (w:=w) (K:=K)
      let w' := fun i u => evolveAt dual (y i u) (v i u)
      let e := Nat.add_le_add_left hw (b+2)
      let ef := fun i => ‖defect U e (input f (v i)) (input f (w' i))‖^2
      let er := fun i => ‖defect (dagger U) e (input f (w' i)) (input f (v i))‖^2
      (Summable ef ∧ √(∑' i,ef i) ≤ Real.exp (-A*L)) ∧
      (Summable er ∧ √(∑' i,er i) ≤ Real.exp (-A*L))

theorem physical_time {dual : Bool} (hd : 1 ≤ D) (h : atTime.{ι} Z a₀ q K p w D L B dual A a) :
    atScale.{ι} Z a₀ q K p w D L B dual A a := by
  obtain ⟨M,hw,U,hU,hu⟩ := h
  unfold atScale
  intro b q' cost S
  obtain ⟨c,hc,tc⟩ := hU
  refine ⟨M,hw,U,⟨c,hc,tc⟩,⟨c,hc,Visit.tiles_dagger tc⟩,
    (Visit.total_price tc).trans (Nat.add_le_add_right hc _),dagger_cost _,?_⟩
  intro I y v hy hn f w' e ef er
  have hs : 0 < S := by unfold S; positivity
  have hnorm (i : I) (u : Bits (b+2)) (h : v i u ≠ 0) :
      |y i u * D/S| ≤ 1 ∧ Retained.bits b (y i u * D/S) = u := by
    refine ⟨?_,(hy i u h).2⟩
    rw [abs_div,abs_mul,Nat.abs_cast,abs_of_pos hs,div_le_iff₀ hs,one_mul]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < D)).mp (hy i u h).1
  have herr := hu (fun i u => y i u * D/S) v hnorm hn
  have he : er = ef := by
    funext i
    exact congrArg (fun t : ℝ => t^2) (DigitalPulse.Edge.reverse_defect e U (input f (v i)) (input f (w' i)))
  rw [he]
  have heq (i : I) (u : Bits (b+2)) :
      action D dual (y i u * D/S) (v i u) = w' i u := normalize_time hd dual _ _
  simp only [heq] at herr
  exact ⟨herr,herr⟩

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Physical Time
section

/-! Dense allocation of Algorithm 7.1. The time is retained and controlled
coherently with the two active masks, spare data and external references. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open PulseSlot.Padded
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

open OriginalAlphabet.PulseAddress (accuracy)
open SmallEraseTM (parameters)
variable {B₀ : ℝ} {dual : Bool} {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Digit.width B₀ a z)}

open PulseSlot.Visit (copied solved choose_tensor)
theorem dense_time {σ : ℝ} (hσ : Rank.omega < σ) (ha : (power countPower:ℝ) ≤ a)
    (hA : 0 < A) (dual : Bool) :
    let A₀ := Playback.level A a
    let R := OriginalAlphabet.PulseAddress.Digit.width (A+1+1+1) a
    ∃ Q : ∀ z, Circuit (R z),
    Generation.Uniform parameters R Q ∧
    Generation.Uniform parameters R (fun z => dagger (Q z)) ∧
    Playback.Bank A₀ (a+1) (A+1+1+1) a dual Q ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K p w D L : ℕ) (_hg : 2^p = Moments.groupCount K (bits L countPower D))
      (_hr : 2^w = Moments.groupSize K (bits L countPower D)),
      ready a A₀ L → 1 ≤ D → (D:ℝ) ≤ Real.exp (a*L) →
      let b := HaarTail.capacity (2^w) L countPower
      let P := fourierPrice b L B σ (directFourier b L a (A₀+1+1+1) F s) E
      let A₁ := A₀+1+1+1
      ∃ o, ∃ T : Circuit o, (T.length:ℝ) ≤ P ∧ solved T (2^w) L a A₁ ∧
      (∀ j : Fin (timePrecision L A₀ (a+1)+2),
        let y := Retained.weight _ j * (((2^p)*(2^w):ℕ):ℝ) / D
        ∃ sample, Playback.record 0 0 K D L A₀ (A+1+1+1) a dual Q j y sample) ∧
      atTime.{ι} T 1 (copied L (2^p) a A₁) K p w D L
        (blockCost K (2^p) (2^w) L D (pulsePrice K p w L a A₁) a (A₀+1+1))
        dual A₀ a := by
  intro A₀ R
  obtain ⟨Q,hQ,hQ',Hq,F,B,s,E,hF,hB,H⟩ := clean_digits.{0} hσ ha hA dual
  refine ⟨Q,hQ,hQ',Hq,F,B,s,E,hF,hB,?_⟩
  intro K p w D L hg hr ht hd hD b P A₁
  obtain ⟨o,T,hT,hs,hj⟩ := H K p w D L hg hr ht hd hD
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  have hL := ((evolution_bounds _ _ _).mp h₁).1
  have hs₀ : ((2^p*2^w:ℕ):ℝ) ≤ Real.exp ((a+1)*L) := by
    rw [size_eq hg hr]
    exact (padded_size hL ha hD).2.2
  exact ⟨o,T,hT,hs,fun j => (hj j).1,join_digits.{ι} hd hL (size_eq hg hr) hs₀ dual h₂
    (fun j => (hj j).2)⟩

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Measured
section

/-! Both signs of the padded block generator at the algorithm's physical
time scale, including the two levels of controls on the same tensor device. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open PulseSlot.Padded
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

open OriginalAlphabet.PulseAddress (accuracy)
open SmallEraseTM (parameters)
variable {B₀ : ℝ} {dual : Bool} {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Digit.width B₀ a z)}

open PulseSlot.Visit (copied solved choose_tensor)
theorem measured_blocks {σ : ℝ} (hσ : Rank.omega < σ) (ha : (power countPower:ℝ) ≤ a)
    (hA : 0 < A) (dual : Bool) :
    let A₀ := Playback.level A a
    let R := OriginalAlphabet.PulseAddress.Digit.width (A+1+1+1) a
    ∃ Q : ∀ z, Circuit (R z),
    Generation.Uniform parameters R Q ∧
    Generation.Uniform parameters R (fun z => dagger (Q z)) ∧
    Playback.Bank A₀ (a+1) (A+1+1+1) a dual Q ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K p w D L : ℕ) (_hg : 2^p = Moments.groupCount K (bits L countPower D))
      (_hr : 2^w = Moments.groupSize K (bits L countPower D)),
      ready a A₀ L → 1 ≤ D → (D:ℝ) ≤ Real.exp (a*L) →
      let b := HaarTail.capacity (2^w) L countPower
      let P := fourierPrice b L B σ (directFourier b L a (A₀+1+1+1) F s) E
      let A₁ := A₀+1+1+1
      ∃ o, ∃ T : Circuit o, (T.length:ℝ) ≤ P ∧ solved T (2^w) L a A₁ ∧
      (∀ j : Fin (timePrecision L A₀ (a+1)+2),
        let y := Retained.weight _ j * (((2^p)*(2^w):ℕ):ℝ) / D
        ∃ sample, Playback.record 0 0 K D L A₀ (A+1+1+1) a dual Q j y sample) ∧
      atScale.{ι} T 1 (copied L (2^p) a A₁) K p w D L
        (blockCost K (2^p) (2^w) L D (pulsePrice K p w L a A₁) a (A₀+1+1))
        dual A₀ a := by
  intro A₀ R
  obtain ⟨Q,hQ,hQ',Hq,F,B,s,E,hF,hB,H⟩ := dense_time.{ι} hσ ha hA dual
  refine ⟨Q,hQ,hQ',Hq,F,B,s,E,hF,hB,?_⟩
  intro K p w D L hg hr ht hd hD
  obtain ⟨o,T,hT,hs,hj,hc⟩ := H K p w D L hg hr ht hd hD
  exact ⟨o,T,hT,hs,hj,physical_time hd hc⟩

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Weights
section

/-! A uniform polynomial and one fixed precision exponent for the sum
of squared tensor dimensions on the masked dense allocation. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 11000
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

open NandCompiler PulseGrid

open Control (flat)
open GridFlagAux (turn)
open Visit (budget)

variable {q a₀ s B : ℕ} {Z : Circuit s} {ε : ℝ}
open PaddedPhysical (SetZero)
open OriginalAlphabet OriginalAlphabet.VacuumGrid HaarFinalParam DigitalPulse
open scoped Real

open Control
open Retained (value front coherent_reference input)
variable {D L d : ℕ} {A a : ℝ}

open PaddedPhysical (countPower)
open Visit (copied)
variable {g r : ℕ}
def sizePoly (n d : ℕ) : Polynomial ℕ :=
  let X := (Polynomial.X : Polynomial ℕ)
  X^2*(176*X^n*(2*X^d)*(X^d)^2)

def weightsPoly (a A : ℝ) := sizePoly (blockDegree a (A+1+1)) (degree countPower)

theorem size_eval (n d L : ℕ) :
    (sizePoly n d).eval L = L^2*(176*L^n*repeats L d*(L^d)^2) := by
  simp only [sizePoly,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_ofNat,exact_repeats]

theorem copied_le (hL : 240 ≤ L) (g : ℕ) (a A : ℝ) :
    copied L g a (A+1+1+1) ≤
      L^blockDegree a (A+1+1) * controlled g (repeats L (degree countPower)) := by
  have ht := PaddedPhysical.schedule_count hL (A+1+1+1+1) a false 0
  rw [PulseAddress.count] at ht
  rw [copied,← mul_assoc]
  have hc : g ≤ 22*g := by omega
  exact Nat.mul_le_mul ht (Nat.mul_le_mul_right _ hc)

theorem count_aux {u f b n z : ℕ} (hx : u ≤ L*L)
    (ha : f ≤ n) (ht : n*b^2 ≤ K*z) :
    u*f*b^2 ≤ K*(L^2*z) := by
  rw [Nat.mul_assoc,sq L,Nat.mul_left_comm K (L*L)]
  exact Nat.mul_le_mul hx ((Nat.mul_le_mul_right _ ha).trans ht)

theorem count_price (a A : ℝ) (L : ℕ) :
    (weightsPoly a A).eval L =
      L^2*(176*L^blockDegree a (A+1+1)*repeats L (degree countPower)*(L^degree countPower)^2) := by
  exact size_eval (blockDegree a (A+1+1)) (degree countPower) L

theorem digit_weight (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D)) (hd : 2^bits L countPower D ≤ K)
    (hL : 240 ≤ L) (hc : Retained.coefficient A (a+1) ≤ L) :
    calls (copied L g a (A+1+1+1)) L A a * (HaarTail.capacity r L countPower)^2 ≤
      K*(weightsPoly a A).eval L := by
  have hx := (Retained.digits_linear (Nat.le_trans (by decide : 1 ≤ 240) hL) A (a+1)).trans
    (Nat.mul_le_mul_right L hc)
  have ht := row_weight hg hr hd (L^blockDegree a (A+1+1)) (repeats L (degree countPower))
  rw [count_price]
  exact count_aux hx (copied_le hL g a A) ht

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Invoice
section

/-! Equation (7.1) for the retained-time dense block. In particular the
same list of dimensions bills the executed circuit and its adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 11000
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

open NandCompiler PulseGrid

open Control (flat)
open GridFlagAux (turn)
open Visit (budget)

variable {q a₀ s B : ℕ} {Z : Circuit s} {ε : ℝ}
open PaddedPhysical (SetZero)
open OriginalAlphabet OriginalAlphabet.VacuumGrid HaarFinalParam DigitalPulse
open scoped Real

open Control
open Retained (value front coherent_reference input)
variable {D L d : ℕ} {A a : ℝ}

open PaddedPhysical (countPower)
open Visit (copied)
variable {g r : ℕ}

open QueryPhysical (squares Billed)
def dimensions (L g r : ℕ) (a A : ℝ) :=
  List.replicate (calls (copied L g a (A+1+1+1)) L A a) (HaarTail.capacity r L countPower)

def prices (K L D g r : ℕ) (a A : ℝ) :=
  let v := dimensions L g r a A
  squares v ≤ K*(weightsPoly a A).eval L ∧
  (∀ b ∈ v, (b:ℝ) ≤ max 1 ((K:ℝ)/D)*alphabetPolynomial.eval L) ∧
  v.length * Real.exp (-callExponent A a (weightsPoly a A)*L) ≤ Real.exp (-A*L)

theorem invoice (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D)) (hd : 2^bits L countPower D ≤ K)
    (hL : 240 ≤ L) (hc : Retained.coefficient A (a+1) ≤ L)
    (ha : (power countPower:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hK : (K:ℝ) ≤ Real.exp (a*L)) (hd₁ : 1 ≤ D) :
    prices K L D g r a A := by
  let _ : NeZero r := ⟨by rw [hr,Moments.groupSize]; positivity⟩
  have hw := digit_weight hg hr hd hL hc
  have hz := largest hr (padded_size hL ha hD).1
  have hb : D*HaarTail.capacity r L countPower ≤ max D K*alphabetPolynomial.eval L := by
    rw [eval_alphabet]
    refine hz.trans_eq ?_
    rw [mul_comm 4 (max D K),mul_assoc]
    rfl
  unfold prices dimensions
  simp only [Visit.parts_weight,List.mem_replicate,List.length_replicate]
  refine ⟨hw,?_,call_accuracy _ _ (by omega : 1 ≤ L) hK
    ((by decide : 1 ≤ 2).trans (capacity_two hL countPower)) hw⟩
  intro b he
  rw [he.2]
  exact real_alphabet hd₁ hb

theorem charged (r : ℕ) {V : Circuit N}
    (hV : Visit.budget Z 2 V (calls (copied L g a (A+1+1+1)) L A a) B) :
    let lib := Visit.parts Z (HaarTail.capacity r L countPower) 2
    let v := dimensions L g r a A
    ∃ u ≤ B, Billed lib V u v ∧ Billed lib (dagger V) u v := by
  obtain ⟨u,hu,h⟩ := hV
  exact ⟨u,hu,Visit.both_paid _ h⟩

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Dense Bound
section

/-! Dense, fully coherent, retained signed-time evolution on the extended
alphabet. The forward and inverse gates carry the same (7.1) list. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open PulseSlot.Padded
open Model BitCircuit Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open QueryPhysical (Billed)
open Retained (front fixed_digits value coherent_reference input)

open OriginalAlphabet.PulseAddress (accuracy)
open SmallEraseTM (parameters)
variable {B₀ : ℝ} {dual : Bool} {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Digit.width B₀ a z)}

open PulseSlot.Visit (copied solved choose_tensor)

variable {w : ℕ}
def executed {o : ℕ} (Z : Circuit o) (K p w D L B : ℕ) (dual : Bool) (A a : ℝ) : Prop :=
  let b := timePrecision L A (a+1)
  let v := dimensions L (2^p) (2^w) a A
  let lib := Visit.parts Z (HaarTail.capacity (2^w) L countPower) 2
  let cost := ordinaryGates K p w L B A a
  let S : ℝ := ((2^p*2^w:ℕ):ℝ)
  ∃ M, ∃ hw : width (Pair p w K) ≤ M, ∃ U : Circuit (b+2+M),
    (∃ u ≤ cost, Billed lib U u v ∧ Billed lib (dagger U) u v) ∧
    U.length ≤ cost + v.length*(22^2*Z.length) ∧ (dagger U).length = U.length ∧
    ∀ {I : Type ι} (y : I → Bits (b+2) → ℝ) (v : I → Bits (b+2) → inputs p w K),
      (∀ i u, v i u ≠ 0 → |y i u| ≤ S/D ∧ Retained.bits b (y i u*D/S) = u) →
      HasSum (fun i => ∑ u, ‖v i u‖^2) 1 →
      let f := encodeWords (p:=p) (w:=w) (K:=K)
      let w' := fun i u => evolveAt dual (y i u) (v i u)
      let e := Nat.add_le_add_left hw (b+2)
      let ef := fun i => ‖defect U e (input f (v i)) (input f (w' i))‖^2
      let er := fun i => ‖defect (dagger U) e (input f (w' i)) (input f (v i))‖^2
      (Summable ef ∧ √(∑' i,ef i) ≤ Real.exp (-A*L)) ∧
      (Summable er ∧ √(∑' i,er i) ≤ Real.exp (-A*L))

theorem dense_bound {σ : ℝ} (hσ : Rank.omega < σ) (ha : (power countPower:ℝ) ≤ a)
    (hA : 0 < A) (dual : Bool) :
    let A₀ := Playback.level A a
    let R := OriginalAlphabet.PulseAddress.Digit.width (A+1+1+1) a
    ∃ Q : ∀ z, Circuit (R z),
    Generation.Uniform parameters R Q ∧
    Generation.Uniform parameters R (fun z => dagger (Q z)) ∧
    Playback.Bank A₀ (a+1) (A+1+1+1) a dual Q ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K p w D L : ℕ) (_hg : 2^p = Moments.groupCount K (bits L countPower D))
      (_hr : 2^w = Moments.groupSize K (bits L countPower D)),
      ready a A₀ L → 1 ≤ D → (D:ℝ) ≤ Real.exp (a*L) →
      2^bits L countPower D ≤ K → (K:ℝ) ≤ Real.exp (a*L) →
      let b := HaarTail.capacity (2^w) L countPower
      let P := fourierPrice b L B σ (directFourier b L a (A₀+1+1+1) F s) E
      let A₁ := A₀+1+1+1
      ∃ o, ∃ T : Circuit o, (T.length:ℝ) ≤ P ∧ solved T (2^w) L a A₁ ∧
      (∀ j : Fin (timePrecision L A₀ (a+1)+2),
        let y := Retained.weight _ j * (((2^p)*(2^w):ℕ):ℝ) / D
        ∃ sample, Playback.record 0 0 K D L A₀ (A+1+1+1) a dual Q j y sample) ∧
      prices K L D (2^p) (2^w) a A₀ ∧
      executed.{ι} T K p w D L
        (blockCost K (2^p) (2^w) L D (pulsePrice K p w L a A₁) a (A₀+1+1))
        dual A₀ a := by
  intro A₀ R
  obtain ⟨Q,hQ,hQ',Hq,F,B,s,E,hF,hB,H⟩ := measured_blocks.{ι} hσ ha hA dual
  refine ⟨Q,hQ,hQ',Hq,F,B,s,E,hF,hB,?_⟩
  intro K p w D L hg hr ht hd hD hk hK
  obtain ⟨o,T,hT,hs,hj,hc⟩ := H K p w D L hg hr ht hd hD
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  have hL := ((evolution_bounds _ _ _).mp h₁).1
  refine ⟨o,T,hT,hs,hj,invoice hg hr hk hL h₂ ha hD hK hd,?_⟩
  obtain ⟨M,hw,U,hU,_,hcost,hlen,he⟩ := hc
  refine ⟨M,hw,U,charged (2^w) hU,?_,hlen,he⟩
  rw [dimensions,List.length_replicate]
  exact hcost

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Polynomial
section

/-! Gate polynomial of the entire repeated word, with the tensor sublists
removed from the ordinary gate count. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseGrid HaarFinalParam HaarDynamics
open scoped Classical
variable {K k l p w g r b d m κ τ R N L D c : ℕ} {a A : ℝ}

open PaddedPhysical (countPower)
open OriginalAlphabet OriginalAlphabet.VacuumGrid

theorem exponents (hg : 2^p = Moments.groupCount K (bits L c D))
    (hr : 2^w = Moments.groupSize K (bits L c D)) :
    p = bits L c D - Moments.groupBits K (bits L c D) ∧
    w = Moments.groupBits K (bits L c D) ∧ p+w = bits L c D := by
  have h₁ : p = bits L c D - Moments.groupBits K (bits L c D) :=
    Nat.pow_right_injective (by decide : 1 < 2) hg
  have h₂ : w = Moments.groupBits K (bits L c D) :=
    Nat.pow_right_injective (by decide : 1 < 2) hr
  exact ⟨h₁,h₂,by rw [h₁,h₂]; exact Nat.sub_add_cancel (min_le_left _ _)⟩

theorem whole_free (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (ht : blockThreshold a A ≤ L)
    (hd : 2^bits L countPower D ≤ K) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hK : (K:ℝ) ≤ Real.exp (a*L)) :
    blockCost K (2^p) (2^w) L D (pulsePrice K p w L a (A+1)) a A ≤
      22*(K*(chargePolynomial a A).eval L) := by
  let t := oscillatorDepth L a A
  have hu := (evolution_bounds _ _ _).mp (max_le_iff.mp ht).1
  obtain ⟨hb,hk,_,ht',hT⟩ := size_parameters ha (by linarith : 0 < A+1) hu hD hK
  have hL := hu.1
  have h₀ : 1 ≤ K := (show 1 ≤ 2^bits L countPower D from Nat.one_le_pow _ _ (by decide)).trans hd
  have hw := walk_bound (le_refl K) (le_refl K) h₀ ha hD hL (max_le_iff.mp ht).2 hu.2.1
  have hP := prep_bound hg hr hd (show t+3 ≤ L^2 by
    have hv : 6*(t+3) ≤ L^2 := ht'
    omega)
  have hf := free_charge hg hr hd hL hb hk (show 2*t ≤ L^2 from hT)
  obtain ⟨hp,hW,_⟩ := exponents hg hr
  have hpulse : pulsePrice K p w L a (A+1) ≤ 22*(K*gateAllowance (denseScale countPower L)) := by
    subst p w
    exact hf
  rw [eval_charge]
  exact aggregate ((design_bound K L D a).trans (Nat.mul_le_mul_left 22 hw)) hP hpulse

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Ordinary
section

/-! A K-linear ordinary gate estimate on the same signed clock, with
copies of both sector labels, and an extra control charged on every gate. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseGrid HaarFinalParam HaarDynamics
open scoped Classical
variable {K k l p w g r b d m κ τ R N L D c : ℕ} {a A : ℝ}

open PaddedPhysical (countPower)
open OriginalAlphabet OriginalAlphabet.VacuumGrid
def multiplier (P : Polynomial ℕ) : Polynomial ℕ :=
  let X := (Polynomial.X : Polynomial ℕ)
  X^2*(22*(2*(5000*(X^2+2))+22*P))

def gatePolyMasked (a A : ℝ) := multiplier (chargePolynomial a (A+1+1))

theorem clock_aggregate {v j t : ℕ} {P : Polynomial ℕ}
    (hv : v ≤ L^2) (hj : j ≤ K*(5000*(L^2+2))) (ht : t ≤ 22*(K*P.eval L)) :
    v*(22*(2*j+t)) ≤ K*(multiplier P).eval L := by
  refine (Nat.mul_le_mul hv (Nat.mul_le_mul_left 22
    (Nat.add_le_add (Nat.mul_le_mul_left 2 hj) ht))).trans_eq ?_
  simp only [multiplier,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_ofNat]
  ring

def blockOrdinary (K p w L D : ℕ) (a A : ℝ) :=
  blockCost K (2^p) (2^w) L D (pulsePrice K p w L a (A+1+1+1)) a (A+1+1)

theorem clock_ordinary (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (ht : Padded.ready a A L)
    (hc : RationalPair.library.constant ≤ L)
    (hd : 2^bits L countPower D ≤ K) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hK : (K:ℝ) ≤ Real.exp (a*L)) :
    ordinaryGates K p w L (blockOrdinary K p w L D a A) A a ≤ K*(gatePolyMasked a A).eval L := by
  obtain ⟨he,hu⟩ := max_le_iff.mp ht
  have hr₀ := (evolution_bounds _ _ _).mp he
  have hL : 1 ≤ L := (by decide : 1 ≤ 240).trans hr₀.1
  have hx : timePrecision L A (a+1) + 2 ≤ L^2 :=
    (Retained.digits_linear hL A (a+1)).trans ((Nat.mul_le_mul_right L hu).trans_eq (sq L).symm)
  have hb := (size_parameters ha (by linarith : 0 < A+1+1+1) hr₀ hD hK).1
  have hlabel := label_bound (K:=K) ((exponents hg hr).2.2.trans_le hb)
  have hblock := whole_free hg hr ha (by linarith : 0 < A+1+1) (max_le he hc) hd hD hK
  exact clock_aggregate hx hlabel hblock

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Algorithm Dense
section

/-! Algorithm 7.1 on the extended alphabet, dense case. Both (7.1) bounds,
the fixed precision exponent and the K-linear ordinary gate estimate are
for the retained-time list itself, for both signs and the full direct sum. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open PulseSlot.Padded
open Model BitCircuit Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open QueryPhysical (Billed)
open Retained (front fixed_digits value coherent_reference input)

open OriginalAlphabet.PulseAddress (accuracy)
open SmallEraseTM (parameters)
variable {B₀ : ℝ} {dual : Bool} {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Digit.width B₀ a z)}

open PulseSlot.Visit (copied solved choose_tensor)

variable {w : ℕ}

def denseThreshold (a A : ℝ) :=
  max (max (evolutionThreshold a (A+1+1+1)) (Retained.coefficient A (a+1))) RationalPair.library.constant

theorem dense_algorithm_7_1 {σ : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) (dual : Bool) :
    let a := max C (power countPower:ℝ)
    let A₀ := Playback.level A a
    let R := OriginalAlphabet.PulseAddress.Digit.width (A+1+1+1) a
    ∃ Q : ∀ z, Circuit (R z),
    Generation.Uniform parameters R Q ∧
    Generation.Uniform parameters R (fun z => dagger (Q z)) ∧
    Playback.Bank A₀ (a+1) (A+1+1+1) a dual Q ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K p w D L : ℕ) (_hg : 2^p = Moments.groupCount K (bits L countPower D))
      (_hr : 2^w = Moments.groupSize K (bits L countPower D)),
      denseThreshold a A₀ ≤ L → 1 ≤ D → (D:ℝ) ≤ Real.exp (C*L) →
      2^bits L countPower D ≤ K → (K:ℝ) ≤ Real.exp (C*L) →
      let b := HaarTail.capacity (2^w) L countPower
      let P := fourierPrice b L B σ (directFourier b L a (A₀+1+1+1) F s) E
      let A₁ := A₀+1+1+1
      ∃ o, ∃ T : Circuit o, (T.length:ℝ) ≤ P ∧ solved T (2^w) L a A₁ ∧
      (∀ j : Fin (timePrecision L A₀ (a+1)+2),
        let y := Retained.weight _ j * (((2^p)*(2^w):ℕ):ℝ) / D
        ∃ sample, Playback.record 0 0 K D L A₀ (A+1+1+1) a dual Q j y sample) ∧
      prices K L D (2^p) (2^w) a A₀ ∧
      ordinaryGates K p w L (blockOrdinary K p w L D a A₀) A₀ a ≤ K*(gatePolyMasked a A₀).eval L ∧
      executed.{ι} T K p w D L (blockOrdinary K p w L D a A₀) dual A₀ a := by
  intro a A₀ R
  have ha : (power countPower:ℝ) ≤ a := le_max_right ..
  have h₀ : 0 < A₀ := hA.trans_le (Playback.level_large A a)
  obtain ⟨Q,hQ,hQ',Hq,F,B,s,E,hF,hB,H⟩ := dense_bound.{ι} hσ ha hA dual
  refine ⟨Q,hQ,hQ',Hq,F,B,s,E,hF,hB,?_⟩
  intro K p w D L hg hr ht hd hD hk hK
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  have hc : Real.exp (C*L) ≤ Real.exp (a*L) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _))
  obtain ⟨o,T,hT,hs,hj,hp,he⟩ := H K p w D L hg hr h₁ hd (hD.trans hc) hk (hK.trans hc)
  exact ⟨o,T,hT,hs,hj,hp,clock_ordinary hg hr ha h₀ h₁ h₂ hk (hD.trans hc) (hK.trans hc),he⟩

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Restrict Parity
section

/-! The phase test for contraction is controlled by the occupied-site
mask, including when unused letters have arbitrary nonzero values. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open NandCompiler

theorem letter_phase (h : j ≤ 2^p*2^w) (hj : 1 ≤ j) :
    ∃ C : Circuit (width (CharAt p w)), C.length ≤ (p+w+1)*(4*(p+w+1)^4) ∧
      Letter (p:=p) (w:=w) C (Matrix.diagonal (sign (inside h))) := by
  obtain ⟨C,hC,hc⟩ := threshold_phase (width (CharAt p w)) j hj
  refine ⟨C,hC.trans_eq (by rw [Variable.letter_width]),?_⟩
  intro x y
  rw [hc,number_fin]
  have hi : Function.Injective (code (A:=CharAt p w)) := fun _ _ he => Encoding.inj he
  by_cases hy : y = x
  · subst y
    simp only [Matrix.diagonal_apply_eq,OriginalAlphabet.sign,inside_range]
    by_cases ht : j ≤ x.val <;> simp [ket,ht,show (x.val < j) ↔ ¬ j ≤ x.val by omega]
  rw [Matrix.diagonal_apply_ne _ hy]
  simp [ket,hi.eq_iff,hy]

def fee (K p w : ℕ) := 22*K*((p+w+1)*(4*(p+w+1)^4))

theorem masked_phase (K : ℕ) (h : j ≤ 2^p*2^w) (hj : 1 ≤ j) :
    ∃ G : Circuit (width (Pair p w K)), G.length ≤ fee K p w ∧
      ∀ {k l : ℕ} (c : Frame p w K k) (f : Frame p w K l) (v : States k l (2^p) (2^w)),
        run G (registerPair c f v) =
          registerPair c f (parity k l (2^p*2^w) (inside h) v) := by
  obtain ⟨A,ha,hA⟩ := letter_phase h hj
  have hb : Letter (p:=p) (w:=w) [] 1 := fun x y => idle_entry x y
  obtain ⟨C,hC,hc⟩ := gate K (2*(2^p*2^w)) A
  obtain ⟨D,hD,hd⟩ := gate K (2*(2^p*2^w)) []
  refine ⟨both C D,?_,fun c f v => change_pair c f hA hb hc hd v⟩
  rw [both,append_cost,Control.place_length,Control.place_length]
  refine (Nat.add_le_add hC hD).trans ?_
  simp only [List.length_nil,mul_zero,add_zero,fee]
  rw [← mul_assoc,mul_comm K 22]
  exact Nat.mul_le_mul_left _ ha

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Physical Ordered
section

/-! Each letter carries its occupied bit as the most significant wire.
A single larger threshold tests both occupancy and the alphabet cut. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

def high (v : Bool) : Fin 2 := ⟨v.toNat,by cases v <;> decide⟩

def merge (x : Initial p w K) (i : Fin K) : Fin (2*(2*(2^p*2^w))) :=
  finProdFinEquiv (high (x.1 i),x.2 i)

def digits (p w : ℕ) := p+w+1
theorem digits_eq (p w : ℕ) : 2*(2^p*2^w) = 2^(digits p w) := by
  rw [digits,pow_succ',pow_add]

def limit (p w j : ℕ) := 2*(2^p*2^w)+j

def words (x : Pair p w K) : Bits (dataSize K K (digits p w)) :=
  (pairIndex K K (digits_eq p w)).symm (merge x.1,merge x.2)

theorem merged (x : Initial p w K) (i : Fin K) :
    (merge x i).val = (x.2 i).val + (2*(2^p*2^w))*(x.1 i).toNat := rfl

theorem limit_lt (h : j ≤ 2^p*2^w) : limit p w j < 2^(digits p w+1) := by
  rw [limit,pow_succ,← digits_eq]
  have hp : 0 < 2^p*2^w := by positivity
  omega

def scalar (j a : ℕ) : ℂ := if j ≤ a then -1 else 1

theorem threshold (h : j ≤ 2^p*2^w) (x : Initial p w K) (i : Fin K) :
    scalar (limit p w j) (merge x i).val =
      if x.1 i then OriginalAlphabet.sign (inside h) (x.2 i) else 1 := by
  rw [scalar,merged]
  simp only [OriginalAlphabet.sign,inside_range,limit]
  have hi := (x.2 i).isLt
  cases x.1 i <;> simp only [Bool.toNat_false,Bool.toNat_true,mul_zero,mul_one,add_zero,
    Bool.false_eq_true,if_false,if_true] <;> split_ifs <;> first | rfl | omega

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Slot
section

/-! Wire equivalence for a contiguous letter with a high mask bit. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open Control (pack flat)
open BinaryQFT (number number_injective)

def low (p w : ℕ) : Fin (digits p w) ≃ Fin (width (CharAt p w)) :=
  finCongr (Variable.letter_width p w).symm

def lane (x : Initial p w K) (i : Fin K) : Bits (digits p w+1) :=
  pack (flat (digits p w) 1) (code (x.1 i)) (code (x.2 i) ∘ low p w)

theorem lane_number (x : Initial p w K) (i : Fin K) :
    number (lane x i) = (merge x i).val := by
  have hl : number (code (x.2 i) ∘ low p w) = (x.2 i).val :=
    (VacuumGrid.number_rename (Variable.letter_width p w).symm (code (x.2 i))).trans (number_fin _)
  rw [lane,MPSCoordinates.number_pair,hl,← digits_eq,merged]
  change _ + _ * number (fun _ : Fin 1 => x.1 i) = _
  rw [BinaryQFT.number_cons]
  simp [BinaryQFT.number]

def side (K p w : ℕ) :
    Fin K × Fin (digits p w+1) ≃ Fin (width (Initial p w K)) :=
  let f := (flat (digits p w) 1).symm.trans ((Equiv.sumComm _ _).trans
    (Equiv.sumCongr (Equiv.refl _) (low p w)))
  (Equiv.prodCongr (Equiv.refl _) f).trans ((Equiv.prodSumDistrib _ _ _).trans
    ((Equiv.sumCongr (loc (Fin K) 1) (loc (Fin K) _)).trans finSumFinEquiv))

theorem side_read (x : Initial p w K) (i : Fin K) (z : Fin (digits p w+1)) :
    code x (side K p w (i,z)) = lane x i z := by
  change Fin.append (code x.1) (code x.2) _ = _
  obtain ⟨t,rfl⟩ := (flat (digits p w) 1).surjective z
  cases t with
  | inl a =>
    have he : side K p w (i,flat (digits p w) 1 (.inl a)) =
        Fin.natAdd (width (Bits K)) (loc (Fin K) _ (i,low p w a)) := by
      simp only [side,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_apply,Equiv.symm_apply_apply]
      rfl
    rw [he,Fin.append_right,code_loc,lane,Control.pack_left]
    rfl
  | inr a =>
    have he : side K p w (i,flat (digits p w) 1 (.inr a)) =
        Fin.castAdd (width (Source p w K)) (loc (Fin K) _ (i,a)) := by
      simp only [side,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_apply,Equiv.symm_apply_apply]
      rfl
    rw [he,Fin.append_left,lane,Control.pack_right]
    exact code_loc x.1 i a

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Wires
section

/-! Explicit exchange between the abstract BitCircuit ordering and
the contiguous binary registers consumed by the threshold printer. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

def wires (K p w : ℕ) :
    Fin (dataSize K K (digits p w)) ≃ Fin (width (Pair p w K)) :=
  (dataWires K K (digits p w)).symm.trans ((Equiv.sigmaEquivProd _ _).trans
    ((Equiv.sumProdDistrib _ _ _).trans
      ((Equiv.sumCongr (side K p w) (side K p w)).trans finSumFinEquiv)))

theorem order (x : Pair p w K) : code x ∘ wires K p w = words x := by
  apply (pairIndex K K (digits_eq p w)).injective
  rw [words,Equiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    rw [pairIndex_left]
    apply Fin.ext
    rw [letterIndex_val,← lane_number]
    congr 1
    funext a
    rw [read_at,Function.comp_apply]
    have hh : wires K p w (dataWires K K (digits p w) ⟨.inl i,a⟩) =
        Fin.castAdd (width (Initial p w K)) (side K p w (i,a)) := by
      simp only [wires,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [hh]
    change Fin.append (code x.1) (code x.2) _ = _
    rw [Fin.append_left,side_read]
  · funext i
    rw [pairIndex_right]
    apply Fin.ext
    rw [letterIndex_val,← lane_number]
    congr 1
    funext a
    rw [read_at,Function.comp_apply]
    have hh : wires K p w (dataWires K K (digits p w) ⟨.inr i,a⟩) =
        Fin.natAdd (width (Initial p w K)) (side K p w (i,a)) := by
      simp only [wires,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [hh]
    change Fin.append (code x.1) (code x.2) _ = _
    rw [Fin.append_right,side_read]

theorem words_full (p w K : ℕ) : Function.Surjective (words (p:=p) (w:=w) (K:=K)) := by
  intro u
  obtain ⟨x,hx⟩ := pair_full p w K (u ∘ (wires K p w).symm)
  exact ⟨x,by rw [← order,hx]; funext i; simp⟩

end FourierSchur.PulseSlot.Variable.Physical

end
end
