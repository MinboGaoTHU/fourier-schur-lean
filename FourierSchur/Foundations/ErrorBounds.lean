import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

-- Errors
section

/-! Clean-workspace error, hybrid arguments, direct sums and channel estimates.
The space of allowed inputs is itself the domain of a linear isometry. This
retains the entire ancilla state and makes restriction to a promise subspace
explicit. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Errors
open ContinuousLinearMap

variable {E F H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- ι includes the initialization of all workspace, and v includes the
required final workspace. The physical circuit acts on the ambient space. -/
def Implements (u : H ≃ₗᵢ[ℂ] H) (ι v : E →ₗᵢ[ℂ] H) (δ : ℝ) : Prop :=
  ∀ x, ‖x‖ = 1 → ‖u (ι x) - v x‖ ≤ δ

theorem implements_iff_norm (u : H ≃ₗᵢ[ℂ] H) (ι v : E →ₗᵢ[ℂ] H)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Implements u ι v δ ↔
      ‖(u.toLinearIsometry.comp ι).toContinuousLinearMap - v.toContinuousLinearMap‖ ≤ δ := by
  constructor
  · intro h
    exact opNorm_le_of_unit_norm hδ h
  · intro h x hx
    have k := le_of_opNorm_le _ h x
    rw [hx, mul_one] at k
    exact k

/-- Reversal starts on the ideal image, even for inexact implementations. -/
theorem implements_inverse (u : H ≃ₗᵢ[ℂ] H) (ι v : E →ₗᵢ[ℂ] H) (δ : ℝ) :
    Implements u ι v δ ↔ Implements u.symm v ι δ := by
  have e (x : E) : ‖u.symm (v x) - ι x‖ = ‖u (ι x) - v x‖ := by
    rw [← u.norm_map (u.symm (v x) - ι x), map_sub, u.apply_symm_apply, norm_sub_rev]
  simp only [Implements, e]

/-- One hybrid step. The local discrepancy is evaluated only on the ideal
trajectory, while the actual gate must be a contraction on the whole space. -/
theorem hybrid (u v : F →L[ℂ] H) (a b : E →L[ℂ] F) (hu : ‖u‖ ≤ 1) :
    ‖u.comp a - v.comp b‖ ≤ ‖a - b‖ + ‖(u - v).comp b‖ := by
  have he : u.comp a - v.comp b = u.comp (a - b) + (u - v).comp b := by
    rw [comp_sub, sub_comp]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (opNorm_comp_le u _).trans ((mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans_eq
    (one_mul _))

/-- Equation (A.1) for any number of gates, on the sequence of promised states.
The initial map may include the zero-ancilla embedding. -/
theorem telescoping (u v : ℕ → H →L[ℂ] H) (a b : ℕ → E →L[ℂ] H)
    (δ : ℕ → ℝ) (n : ℕ) (h₀ : a 0 = b 0)
    (ha : ∀ i < n, a (i+1) = (u i).comp (a i))
    (hb : ∀ i < n, b (i+1) = (v i).comp (b i))
    (hu : ∀ i < n, ‖u i‖ ≤ 1)
    (hδ : ∀ i < n, ‖(u i - v i).comp (b i)‖ ≤ δ i) :
    ‖a n - b n‖ ≤ ∑ i ∈ Finset.range n, δ i := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    rw [ha n (Nat.lt_succ_self _), hb n (Nat.lt_succ_self _), Finset.sum_range_succ]
    refine (hybrid _ _ _ _ (hu n (Nat.lt_succ_self _))).trans
      (add_le_add (ih ?_ ?_ ?_ ?_) (hδ n (Nat.lt_succ_self _)))
    · exact fun i hi => ha i (Nat.lt_succ_of_lt hi)
    · exact fun i hi => hb i (Nat.lt_succ_of_lt hi)
    · exact fun i hi => hu i (Nat.lt_succ_of_lt hi)
    · exact fun i hi => hδ i (Nat.lt_succ_of_lt hi)

/-- Equation (A.2). No spectral hypothesis on the cutoff is needed. -/
theorem exceptional (a b : F →L[ℂ] H) (π : F →L[ℂ] F) (v : E →L[ℂ] F)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖(a - b).comp v‖ ≤ ‖(a - b).comp (π.comp v)‖ +
      2 * ‖(ContinuousLinearMap.id ℂ F - π).comp v‖ := by
  have h : (a - b).comp v = (a - b).comp (π.comp v) +
      (a - b).comp ((ContinuousLinearMap.id ℂ F - π).comp v) := by
    rw [sub_comp (ContinuousLinearMap.id ℂ F), id_comp, comp_sub]
    abel
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  apply (opNorm_comp_le _ _).trans
  exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _)

section Reference
variable {ι : Type*} [Fintype ι]

abbrev Register (ι E : Type*) := PiLp 2 (fun _ : ι => E)

def blockLinear (t : ι → E →L[ℂ] F) : Register ι E →ₗ[ℂ] Register ι F where
  toFun x := WithLp.toLp 2 (fun i => t i (x i))
  map_add' x y := by ext i; exact map_add (t i) (x i) (y i)
  map_smul' c x := by ext i; exact map_smul (t i) c (x i)

theorem block_bound (t : ι → E →L[ℂ] F) {d : ℝ} (hd : 0 ≤ d) (ht : ∀ i, ‖t i‖ ≤ d)
    (x : Register ι E) : ‖blockLinear t x‖ ≤ d * ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _)), mul_pow,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))).mpr
    ((t i).le_of_opNorm_le (ht i) (x i))

/-- The retained classical label is a coherent direct sum in the ℓ² norm. -/
def block (t : ι → E →L[ℂ] F) : Register ι E →L[ℂ] Register ι F :=
  (blockLinear t).mkContinuous (∑ i, ‖t i‖)
    (block_bound t (by positivity) fun i =>
      Finset.single_le_sum (f := fun j => ‖t j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i))

theorem block_apply (t : ι → E →L[ℂ] F) (x : Register ι E) (i : ι) :
    block t x i = t i (x i) := by rfl

theorem block_norm_le_iff (t : ι → E →L[ℂ] F) {d : ℝ} (hd : 0 ≤ d) :
    ‖block t‖ ≤ d ↔ ∀ i, ‖t i‖ ≤ d := by
  classical
  constructor
  · intro h i
    apply opNorm_le_bound _ hd
    intro x
    have he : block t (PiLp.single 2 i x) = PiLp.single 2 i (t i x) := by
      ext j
      rw [block_apply, PiLp.single_apply, PiLp.single_apply]
      by_cases hj : j = i
      · simp [hj]
      · simp [hj]
    have hx := le_of_opNorm_le _ h (PiLp.single 2 i x)
    rwa [he, PiLp.norm_single, PiLp.norm_single] at hx
  · intro h
    exact opNorm_le_bound _ hd (block_bound t hd h)

theorem block_sub (t s : ι → E →L[ℂ] F) :
    block t - block s = block (fun i => t i - s i) := by
  ext x i
  rfl

theorem reference_norm (ι : Type*) [Fintype ι] [Nonempty ι] (t : E →L[ℂ] F) :
    ‖block (fun _ : ι => t)‖ = ‖t‖ := by
  apply le_antisymm
  · exact (block_norm_le_iff _ (norm_nonneg _)).mpr fun _ => le_rfl
  · exact (block_norm_le_iff (fun _ : ι => t) (norm_nonneg (block (fun _ : ι => t)))).mp le_rfl (Classical.arbitrary ι)

end Reference

section Channels

variable [CompleteSpace E] [CompleteSpace F]

/-- Observable action of an isometry in the Heisenberg picture. -/
def pull (u : E →L[ℂ] F) (x : F →L[ℂ] F) : E →L[ℂ] E :=
  (adjoint u).comp (x.comp u)

theorem pull_error (u v : E →L[ℂ] F) (x : F →L[ℂ] F)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    ‖pull u x - pull v x‖ ≤ 2 * ‖u - v‖ := by
  have h1 : ‖adjoint u‖ ≤ 1 := (adjoint.norm_map u).trans_le hu
  have h2 : ‖x.comp v‖ ≤ 1 := (opNorm_comp_le _ _).trans
    ((mul_le_mul hx hv (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  apply (hybrid (adjoint u) (adjoint v) (x.comp u) (x.comp v) h1).trans
  rw [← comp_sub, ← map_sub, two_mul]
  apply add_le_add
  · exact (opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans_eq (one_mul _))
  · apply (opNorm_comp_le _ _).trans
    rw [adjoint.norm_map]
    exact (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq (mul_one _)

/-- Diamond distance of the induced channels in the dual norm definition:
the completely bounded operator norm on observables, taking all finite
reference dimensions. The test observable need not be self-adjoint. -/
def diamondDistance (u v : E →L[ℂ] F) : ℝ :=
  sSup {d : ℝ | ∃ (r : ℕ) (x : Register (Fin r) F →L[ℂ] Register (Fin r) F), ‖x‖ ≤ 1 ∧
    d = ‖pull (block (fun _ : Fin r => u)) x - pull (block (fun _ : Fin r => v)) x‖}

set_option maxHeartbeats 1000000 in
/-- Lemma A.11, using trace/operator duality in the definition of the norm. -/
theorem induced_channel_error (u v : E →ₗᵢ[ℂ] F) {δ : ℝ}
    (h : ‖u.toContinuousLinearMap - v.toContinuousLinearMap‖ ≤ δ) :
    diamondDistance u.toContinuousLinearMap v.toContinuousLinearMap ≤ 2 * δ := by
  unfold diamondDistance
  apply csSup_le
  · exact ⟨_, 1, ContinuousLinearMap.id ℂ (Register (Fin 1) F),
      ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := Register (Fin 1) F), rfl⟩
  · rintro _ ⟨r, x, hx, rfl⟩
    let U := fun _ : Fin r => u.toContinuousLinearMap
    let V := fun _ : Fin r => v.toContinuousLinearMap
    have hu := (block_norm_le_iff U zero_le_one).mpr fun _ => u.norm_toContinuousLinearMap_le
    have hv := (block_norm_le_iff V zero_le_one).mpr fun _ => v.norm_toContinuousLinearMap_le
    apply (pull_error (block U) (block V) x hu hv hx).trans
    rw [block_sub]
    exact mul_le_mul_of_nonneg_left
      ((block_norm_le_iff (fun i => U i - V i) ((norm_nonneg _).trans h)).mpr fun _ => h) (by norm_num)

end Channels

section Synthesis
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The SU embedding for synthesis with the phase retained on flag zero. -/
def flagged (u : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks u 0 0 uᴴ

theorem flagged_special_unitary (u : Matrix ι ι ℂ)
    (hl : uᴴ * u = 1) (hr : u * uᴴ = 1) :
    (flagged u)ᴴ * flagged u = 1 ∧ (flagged u).det = 1 := by
  constructor
  · simp [flagged, fromBlocks_conjTranspose, fromBlocks_multiply, hl, hr, fromBlocks_one]
  · rw [flagged, det_fromBlocks_zero₂₁, ← det_mul, hr, det_one]

omit [DecidableEq ι] in
theorem flagged_zero (u : Matrix ι ι ℂ) (x : ι → ℂ) :
    flagged u *ᵥ Sum.elim x 0 = Sum.elim (u *ᵥ x) 0 := by
  rw [flagged, fromBlocks_mulVec]
  have h : (Sum.elim x (0 : ι → ℂ)) ∘ (Sum.inr : ι → ι ⊕ ι) = 0 := rfl
  have g : (Sum.elim x (0 : ι → ℂ)) ∘ (Sum.inl : ι → ι ⊕ ι) = x := rfl
  simp [g, h]

/-- Synthesis errors are on the ideal states with flags initialized. -/
theorem synthesis_error (u v : ℕ → H →L[ℂ] H) (a b : ℕ → E →L[ℂ] H)
    (δ : ℝ) (n : ℕ) (hn : 0 < n) (h₀ : a 0 = b 0)
    (ha : ∀ i < n, a (i+1) = (u i).comp (a i))
    (hb : ∀ i < n, b (i+1) = (v i).comp (b i))
    (hu : ∀ i < n, ‖u i‖ ≤ 1)
    (hδ : ∀ i < n, ‖(u i - v i).comp (b i)‖ ≤ δ / n) :
    ‖a n - b n‖ ≤ δ := by
  apply (telescoping u v a b (fun _ => δ / n) n h₀ ha hb hu hδ).trans_eq
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn']

end Synthesis

section Amplification

open Real
open scoped InnerProductSpace

/-- The input reflection conjugated by preparation, with the sign fixed to
be positive on the prepared ray. -/
def rayReflection (v x : H) : H := (2 * ⟪v, x⟫_ℂ) • v - x

def superposition (a b : H) (θ : ℝ) : H :=
  (sin θ : ℂ) • a + (cos θ : ℂ) • b

def amplificationRound (a b : H) (θ : ℝ) (s : H →ₗ[ℂ] H) : H → H :=
  rayReflection (superposition a b θ) ∘ s

theorem round_action (a b : H) (θ t : ℝ) (s : H →ₗ[ℂ] H)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    (hs : s a = -a) (ht : s b = b) :
    amplificationRound a b θ s (superposition a b t) = superposition a b (t + 2*θ) := by
  have hba : ⟪b, a⟫_ℂ = 0 := by rw [← inner_conj_symm, hab, map_zero]
  have haa : ⟪a, a⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, ha]; norm_num
  have hbb : ⟪b, b⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hb]; norm_num
  have e : 1 = (sin θ : ℂ) ^ 2 + (cos θ : ℂ) ^ 2 := by
    exact_mod_cast (sin_sq_add_cos_sq θ).symm
  simp only [amplificationRound, Function.comp_apply, rayReflection, superposition,
    map_add, map_smul, hs, ht, smul_neg, inner_add_left, inner_add_right, inner_neg_right,
    inner_smul_left, inner_smul_right, haa, hab, hba, hbb, Complex.conj_ofReal,
    sin_add, cos_add, sin_two_mul, cos_two_mul']
  push_cast at e ⊢
  match_scalars
  · linear_combination Complex.sin t * e
  · linear_combination -Complex.cos t * e

/-- The global sign is fixed, as witnessed by both coefficients after r rounds. -/
theorem amplitude_amplification (a b : H) (θ : ℝ) (s : H →ₗ[ℂ] H)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    (hs : s a = -a) (ht : s b = b) (r : ℕ) :
    (amplificationRound a b θ s)^[r] (superposition a b θ) =
      superposition a b ((2*(r:ℝ) + 1)*θ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, round_action a b θ _ s ha hb hab hs ht]
    push_cast
    congr 1
    ring

theorem conjugate_reflection (u : H ≃ₗᵢ[ℂ] H) (v x : H) :
    u (rayReflection v (u.symm x)) = rayReflection (u v) x := by
  have h : ⟪v, u.symm x⟫_ℂ = ⟪u v, x⟫_ℂ := by
    rw [← u.inner_map_map v (u.symm x), u.apply_symm_apply]
  rw [rayReflection, rayReflection, map_sub, map_smul, u.apply_symm_apply, h]

inductive Pulse where
  | prepare | unprepare | input | success
deriving DecidableEq

def applyPulse (u : H ≃ₗᵢ[ℂ] H) (v : H) (s : H →ₗ[ℂ] H) (x : H) : Pulse → H
  | .prepare => u x
  | .unprepare => u.symm x
  | .input => rayReflection v x
  | .success => s x

def amplificationProgram : ℕ → List Pulse
  | 0 => [.prepare]
  | n+1 => amplificationProgram n ++ [.success, .unprepare, .input, .prepare]

theorem program_correct (u : H ≃ₗᵢ[ℂ] H) (v a b : H) (θ : ℝ) (s : H →ₗ[ℂ] H)
    (hv : u v = superposition a b θ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫_ℂ = 0) (hs : s a = -a) (ht : s b = b) (r : ℕ) :
    (amplificationProgram r).foldl (applyPulse u v s) v =
      superposition a b ((2 * (r:ℝ) + 1)*θ) := by
  rw [← amplitude_amplification a b θ s ha hb hab hs ht r]
  induction r with
  | zero => exact hv
  | succ r ih =>
    rw [amplificationProgram, List.foldl_append, ih, Function.iterate_succ_apply']
    simp only [List.foldl_cons, List.foldl_nil, applyPulse, conjugate_reflection, hv]
    rfl

theorem program_cost (r : ℕ) :
    (amplificationProgram r).count .prepare + (amplificationProgram r).count .unprepare =
    2*r+1 ∧
    (amplificationProgram r).count .input + (amplificationProgram r).count .success = 2*r := by
  induction r with
  | zero => decide
  | succ r ih => simp [amplificationProgram, List.count_append]; omega

end Amplification

section ContinuousFourier

open Real MeasureTheory FourierTransform SchwartzMap
open scoped InnerProductSpace

/-- Frequency change from cycles to radians. -/
def radians : ℝ ≃L[ℝ] ℝ where
  toFun ξ := ξ / (2 * π)
  invFun ξ := ξ * (2 * π)
  left_inv x := div_mul_cancel₀ x (by positivity)
  right_inv x := mul_div_cancel_right₀ x (by positivity)
  map_add' _ _ := add_div _ _ _
  map_smul' c x := by simp [mul_div_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def radianDilation (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    𝓢(ℝ, F) ≃ₗ[ℂ] 𝓢(ℝ, F) where
  toFun f := (√(2 * π))⁻¹ • compCLMOfContinuousLinearEquiv ℂ radians f
  invFun f := √(2 * π) • compCLMOfContinuousLinearEquiv ℂ radians.symm f
  map_add' f g := by rw [map_add, smul_add]
  map_smul' c f := by rw [map_smul, smul_comm]; rfl
  left_inv f := by
    ext x
    change √(2 * π) • ((√(2 * π))⁻¹ • f (radians (radians.symm x))) = f x
    rw [ContinuousLinearEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  right_inv f := by
    ext x
    change (√(2 * π))⁻¹ • (√(2 * π) • f (radians.symm (radians x))) = f x
    rw [ContinuousLinearEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

theorem dilation_norm (f : 𝓢(ℝ, F)) :
    ‖(radianDilation F f).toLp 2‖ = ‖f.toLp 2‖ := by
  simp_rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_toL2_toL2_eq]
  have h : ∫ x, ⟪radianDilation F f x, radianDilation F f x⟫_ℂ = ∫ x, ⟪f x, f x⟫_ℂ := by
    let a := √(2 * π)
    have ha : a ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
    have hb : a ≠ 0 := by unfold a; positivity
    change (∫ x : ℝ, ⟪a⁻¹ • f (x/(2*π)), a⁻¹ • f (x/(2*π))⟫_ℂ) = _
    rw [Measure.integral_comp_div (fun x => ⟪a⁻¹ • f x, a⁻¹ • f x⟫_ℂ) (2 * π)]
    simp_rw [inner_smul_left_eq_smul, inner_smul_right_eq_smul, integral_smul]
    rw [abs_of_pos (by positivity), ← ha, smul_smul, smul_smul, sq, mul_assoc a a,
      mul_inv_cancel₀ hb, mul_one, mul_inv_cancel₀ hb, one_smul]
  rw [h]

variable [CompleteSpace F]

def radianFourier (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] :
    𝓢(ℝ, F) ≃ₗ[ℂ] 𝓢(ℝ, F) :=
  (fourierEquiv ℂ 𝓢(ℝ, F)).trans (radianDilation F)

theorem radian_norm (f : 𝓢(ℝ, F)) :
    ‖(radianFourier F f).toLp 2‖ = ‖f.toLp 2‖ :=
  (dilation_norm (𝓕 f)).trans (norm_fourier_toL2_eq f)

def radianUnitary (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] :
    Lp (α := ℝ) F 2 ≃ₗᵢ[ℂ] Lp (α := ℝ) F 2 :=
  (radianFourier F).extendOfIsometry
    (toLpCLM ℂ (E := ℝ) F 2 volume) (toLpCLM ℂ (E := ℝ) F 2 volume)
    (denseRange_toLpCLM ENNReal.ofNat_ne_top) (denseRange_toLpCLM ENNReal.ofNat_ne_top)
    radian_norm

set_option maxHeartbeats 700000 in
theorem radianUnitary_eq (f : 𝓢(ℝ, F)) :
    radianUnitary F (f.toLp 2) = (radianFourier F f).toLp 2 := by
  apply LinearMap.extendOfNorm_eq
  · exact SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  use 1
  intro g
  rw [one_mul]
  exact (radian_norm g).le

theorem radian_value (f : 𝓢(ℝ, F)) (ξ : ℝ) :
    radianFourier F f ξ = (√(2 * π))⁻¹ • 𝓕 (f : ℝ → F) (ξ / (2*π)) := by rfl

theorem radian_integral (f : 𝓢(ℝ, F)) (ξ : ℝ) :
    radianFourier F f ξ = (√(2*π))⁻¹ •
      ∫ x : ℝ, Complex.exp (-Complex.I * x * ξ) • f x := by
  rw [radian_value, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  congr 2
  push_cast
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem radian_of_derivative (f : 𝓢(ℝ, F)) (ξ : ℝ) :
    radianFourier F (derivCLM ℂ F f) ξ = (Complex.I * ξ) • radianFourier F f ξ := by
  rw [radian_value, radian_value]
  have hd : (derivCLM ℂ F f : ℝ → F) = deriv (f : ℝ → F) := rfl
  have hi : Integrable (deriv (f : ℝ → F)) := (derivCLM ℂ F f).integrable
  rw [hd, Real.fourier_deriv f.integrable f.differentiable hi]
  have h : 2 * (π : ℂ) * Complex.I * ↑(ξ / (2*π)) = Complex.I * ξ := by
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  dsimp only
  rw [h, smul_comm]

/-- Multiplication by the real spatial coordinate. -/
def coordinate (f : 𝓢(ℝ, F)) : 𝓢(ℝ, F) := smulLeftCLM F (fun x : ℝ => x) f

omit [CompleteSpace F] in
theorem coordinate_apply (f : 𝓢(ℝ, F)) (x : ℝ) : coordinate f x = x • f x :=
  smulLeftCLM_apply_apply Function.HasTemperateGrowth.id' f x

theorem derivative_of_radian (f : 𝓢(ℝ, F)) (ξ : ℝ) :
    deriv (radianFourier F f) ξ = (-Complex.I) • radianFourier F (coordinate f) ξ := by
  have hi : Integrable (fun x : ℝ => x • f x) := by
    simpa only [coordinate_apply] using
      (show Integrable (fun x => coordinate f x) from (coordinate f).integrable)
  have he : (fun x : ℝ => (-2 * (π:ℂ) * Complex.I * x) • f x) =
      ((-2 * (π:ℂ) * Complex.I) • coordinate f : 𝓢(ℝ, F)) := by
    funext x
    rw [smul_apply, coordinate_apply, mul_smul, Complex.coe_smul]
  have hg := Real.hasDerivAt_fourier f.integrable hi (ξ / (2*π))
  rw [he, ← SchwartzMap.fourier_coe ((-2 * (π:ℂ) * Complex.I) • coordinate f), fourier_smul] at hg
  have ha := (HasDerivAt.scomp ξ hg ((hasDerivAt_id' ξ).div_const (2*π))).const_smul
    (√(2*π))⁻¹
  apply ha.deriv.trans
  change (√(2*π))⁻¹ • ((1 / (2*π)) • ((-2 * (π:ℂ) * Complex.I) •
    𝓕 (coordinate f) (ξ / (2*π)))) =
    (-Complex.I) • ((√(2*π))⁻¹ • 𝓕 (coordinate f) (ξ / (2*π)))
  rw [← Complex.coe_smul (1 / (2*π)), smul_smul, smul_comm (√(2*π))⁻¹]
  have h : ((↑(1 / (2*π) : ℝ) : ℂ) * (-2 * π * Complex.I)) = -Complex.I := by
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  rw [h]

end ContinuousFourier

section Binary

open Real
/-- Positive phase in the exact binary transform on p bits. -/
def phase (p j k : ℕ) : ℂ :=
  Complex.exp (2 * (π:ℂ) * Complex.I * j * k / (2:ℂ)^p)

def kernel (p j k : ℕ) : ℂ :=
  phase p j k / (Real.sqrt 2 : ℂ)^p

/-- Each nonterminal gate acts on the retained bit and one output bit. -/
def twiddle : ℕ → ℕ → ℕ → ℂ
  | 0, _, _ => 1
  | p+1, b, k => phase (p+2) b (k%2) * twiddle p b (k/2)

theorem twiddle_eq (p b k : ℕ) (hk : k < 2^p) :
    twiddle p b k = phase (p+1) b k := by
  induction p generalizing k with
  | zero =>
    have h : k = 0 := by simp at hk; exact hk
    simp [h, twiddle, phase]
  | succ p ih =>
    have h : k / 2 < 2 ^ p := by rw [pow_succ] at hk; omega
    rw [twiddle, ih _ h, phase, phase, phase, ← Complex.exp_add]
    have he : (k:ℂ) = ↑(k%2) + 2 * ↑(k/2) := by exact_mod_cast (Nat.mod_add_div k 2).symm
    congr 1
    rw [he, pow_succ _ (p+1)]
    field_simp

/-- Column recursion. The least significant input bit b is left alone by
the p-bit transform, then controls p phases and a Hadamard with output c.
The placement of c at the top accounts for the final wire permutation. -/
theorem kernel_succ (p j k b c : ℕ) (hk : k < 2^p) :
    kernel (p+1) (2*j+b) (k+2^p*c) =
      kernel p j k * twiddle p b k * ((-1:ℂ)^(b*c) / Real.sqrt 2) := by
  rw [twiddle_eq p b k hk, kernel, kernel, phase, phase, phase]
  have he : 2 * (π:ℂ) * Complex.I * ↑(2*j+b) * ↑(k+2^p*c) / (2:ℂ)^(p+1) =
      2 * (π:ℂ) * Complex.I * j * k / (2:ℂ)^p +
      2 * (π:ℂ) * Complex.I * b * k / (2:ℂ)^(p+1) +
      ↑(b*c) * ((π:ℂ) * Complex.I) + ↑(j*c) * (2 * (π:ℂ) * Complex.I) := by
    push_cast
    rw [pow_succ]
    field_simp
    ring
  rw [he, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_add,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I, Complex.exp_add, pow_succ]
  simp only [mul_one, div_eq_mul_inv, mul_inv_rev]
  ring

def binaryGates : ℕ → ℕ
  | 0 => 0
  | p+1 => binaryGates p + p + 1

theorem quadratic_gates (p : ℕ) : binaryGates p ≤ p^2 := by
  induction p with
  | zero => simp [binaryGates]
  | succ p ih => rw [binaryGates]; nlinarith

def positiveQFT (p : ℕ) (x : ZMod (2^p) → ℂ) : ZMod (2^p) → ℂ :=
  ((Real.sqrt 2 : ℂ)^p) • ZMod.dft.symm x

def negativeQFT (p : ℕ) (x : ZMod (2^p) → ℂ) : ZMod (2^p) → ℂ :=
  ((Real.sqrt 2 : ℂ)^p)⁻¹ • ZMod.dft x

theorem binary_inverse (p : ℕ) (x : ZMod (2^p) → ℂ) :
    negativeQFT p (positiveQFT p x) = x ∧ positiveQFT p (negativeQFT p x) = x := by
  have h : ((Real.sqrt 2 : ℂ)^p) ≠ 0 := by
    exact pow_ne_zero _ (by exact_mod_cast (show Real.sqrt 2 ≠ 0 by positivity))
  simp [negativeQFT, positiveQFT, smul_smul, h]

theorem binary_kernel (p : ℕ) (x : ZMod (2^p) → ℂ) (k : ZMod (2^p)) :
    positiveQFT p x k = ∑ j : ZMod (2^p), kernel p j.val k.val * x j := by
  have h : ((2^p : ℕ):ℂ) = (Real.sqrt 2 : ℂ)^p * (Real.sqrt 2 : ℂ)^p := by
    rw [← sq, ← pow_mul, mul_comm p, pow_mul]
    push_cast
    have h2 : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    rw [h2]
  rw [positiveQFT, Pi.smul_apply, ZMod.invDFT_apply, h, smul_smul]
  have hn : ((Real.sqrt 2 : ℂ)^p) ≠ 0 := by
    exact pow_ne_zero _ (by exact_mod_cast (show Real.sqrt 2 ≠ 0 by positivity))
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : ZMod.stdAddChar (j * k) = phase p j.val k.val := by
    have hk : j * k = ((j.val * k.val : ℕ) : ZMod (2^p)) := by simp
    rw [hk, ZMod.stdAddChar_apply, ZMod.toCircle_natCast, phase]
    push_cast
    ring_nf
  rw [he, kernel, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
  ring

theorem negative_kernel (p : ℕ) (x : ZMod (2^p) → ℂ) (k : ZMod (2^p)) :
    negativeQFT p x k = ∑ j : ZMod (2^p),
      (Complex.exp (-(2 * (π:ℂ) * Complex.I * j.val * k.val / (2:ℂ)^p)) /
        (Real.sqrt 2 : ℂ)^p) * x j := by
  rw [negativeQFT, Pi.smul_apply, ZMod.dft_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have e : -(j * k) = ((-((j.val * k.val : ℕ) : ℤ) : ℤ) : ZMod (2^p)) := by simp
  rw [e, ZMod.stdAddChar_coe, smul_eq_mul, smul_eq_mul]
  push_cast
  ring_nf

/-- Center both grid axes at the midpoint. For p+1 bits this takes only
a parity phase on either side and a retained global sign. -/
theorem centered_kernel (p j k : ℕ) :
    Complex.exp (2 * (π:ℂ) * Complex.I * ((j:ℂ) - 2^p) * ((k:ℂ) - 2^p) /
      (2:ℂ)^(p+1)) / (Real.sqrt 2 : ℂ)^(p+1) =
    ((-1:ℂ)^j) * kernel (p+1) j k * ((-1:ℂ)^k) * ((-1:ℂ)^(2^p : ℕ)) := by
  have h : 2 * (π:ℂ) * Complex.I * ((j:ℂ) - 2^p) * ((k:ℂ) - 2^p) / (2:ℂ)^(p+1) =
      (j:ℂ) * (-(π * Complex.I)) + 2 * π * Complex.I * j * k / (2:ℂ)^(p+1) +
      (k:ℂ) * (-(π * Complex.I)) + ((2^p : ℕ):ℂ) * (π * Complex.I) := by
    push_cast
    rw [pow_succ]
    field_simp
    ring
  rw [h, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul,
    Complex.exp_nat_mul (-(π * Complex.I)) k, Complex.exp_nat_mul,
    Complex.exp_neg_pi_mul_I, Complex.exp_pi_mul_I, kernel, phase]
  ring

/-- A radix-two circuit syntax. The inner circuit acts on the p high bits.
Next a row of p two-wire controlled phases uses the outstanding low bit.
One Hadamard changes that bit into the high output bit. The other outputs
are lower in significance. This is an output wire convention. -/
inductive Radix : ℕ → Type where
  | empty : Radix 0
  | layer {p : ℕ} (inner : Radix p) (angles : Fin p → ℝ) : Radix (p+1)

def Radix.gates : {p : ℕ} → Radix p → ℕ
  | _, .empty => 0
  | p+1, .layer u _ => u.gates + p + 1

/-- Diagonal entries of the row of two-wire phases. -/
def rowEntry : (p : ℕ) → (Fin p → ℝ) → ℕ → ℕ → ℂ
  | 0, _, _, _ => 1
  | p+1, θ, b, k =>
    Complex.exp (θ 0 * Complex.I * b * (k%2 : ℕ)) *
    rowEntry p (fun i => θ i.succ) b (k/2)

/-- For specified input and output, the preserved wires uniquely determine
the digits between the inner circuit and this layer's Hadamard. -/
def Radix.entry : {p : ℕ} → Radix p → ℕ → ℕ → ℂ
  | _, .empty, _, _ => 1
  | p+1, .layer u θ, j, k =>
    u.entry (j/2) (k%2^p) * rowEntry p θ (j%2) (k%2^p) *
      ((-1:ℂ)^((j%2)*(k/2^p)) / Real.sqrt 2)

def dyadicAngles : (p : ℕ) → Fin p → ℝ
  | 0 => Fin.elim0
  | p+1 => Fin.cons (2 * π / 2^(p+2)) (dyadicAngles p)

def radixQFT : (p : ℕ) → Radix p
  | 0 => .empty
  | p+1 => .layer (radixQFT p) (dyadicAngles p)

theorem dyadic_row (p b k : ℕ) : rowEntry p (dyadicAngles p) b k = twiddle p b k := by
  induction p generalizing k with
  | zero => rfl
  | succ p ih =>
    rw [rowEntry, twiddle, dyadicAngles]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [ih, phase]
    push_cast
    ring_nf

theorem radix_entry (p j k : ℕ) (hj : j < 2^p) (hk : k < 2^p) :
    (radixQFT p).entry j k = kernel p j k := by
  induction p generalizing j k with
  | zero =>
    simp at hj hk
    simp [radixQFT, Radix.entry, kernel, phase, hj, hk]
  | succ p ih =>
    have he : 0 < (2:ℕ)^p := by positivity
    have hm := Nat.mod_lt k he
    have hd : j / 2 < 2 ^ p := by rw [pow_succ] at hj; omega
    rw [radixQFT, Radix.entry, ih _ _ hd hm, dyadic_row,
      ← kernel_succ p (j/2) (k%2^p) (j%2) (k/2^p) hm, Nat.div_add_mod, Nat.mod_add_div]

theorem radix_cost (p : ℕ) : (radixQFT p).gates ≤ p^2 := by
  have h : (radixQFT p).gates = binaryGates p := by
    induction p with
    | zero => rfl
    | succ p ih => rw [radixQFT, Radix.gates, binaryGates, ih]
  exact h.trans_le (quadratic_gates p)

theorem radix_implementation (p : ℕ) :
    ∃ c : Radix p, c.gates ≤ p^2 ∧ ∀ (x : ZMod (2^p) → ℂ) (k : ZMod (2^p)),
      (∑ j : ZMod (2^p), c.entry j.val k.val * x j) = positiveQFT p x k := by
  refine ⟨radixQFT p, radix_cost p, fun x k => ?_⟩
  rw [binary_kernel]
  apply Finset.sum_congr rfl
  intro j _
  rw [radix_entry p _ _ j.val_lt k.val_lt]

end Binary

section CosetDigits

open Equiv
variable {n : ℕ}

/-- Reinsert the last image p by the contiguous cycle from p to n.
On earlier letters we skip p, preserving the relative order. -/
def insertDigit (d : Fin (n+1) × Perm (Fin n)) : Perm (Fin (n+1)) :=
  ((finSuccEquiv' (Fin.last n)).trans (optionCongr d.2)).trans (finSuccEquiv' d.1).symm

theorem insertDigit_last (d : Fin (n+1) × Perm (Fin n)) :
    insertDigit d (Fin.last n) = d.1 := by
  simp [insertDigit]

theorem insertDigit_castSucc (d : Fin (n+1) × Perm (Fin n)) (i : Fin n) :
    insertDigit d i.castSucc = d.1.succAbove (d.2 i) := by
  simp [insertDigit, finSuccEquiv'_last_apply_castSucc]

theorem insertDigit_bijective (n : ℕ) : Function.Bijective (insertDigit (n := n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨p, σ⟩ ⟨q, τ⟩ h
    have hp : p = q := by
      simpa only [insertDigit_last] using DFunLike.congr_fun h (Fin.last n)
    subst q
    congr 1
    apply Equiv.ext
    intro i
    have hi := DFunLike.congr_fun h i.castSucc
    simp only [insertDigit_castSucc, Fin.succAbove_right_inj] at hi
    exact hi
  · exact Fintype.card_congr Equiv.Perm.decomposeFin.symm

def removeDigit (n : ℕ) : Perm (Fin (n+1)) ≃ Fin (n+1) × Perm (Fin n) :=
  (Equiv.ofBijective insertDigit (insertDigit_bijective n)).symm

theorem removeDigit_spec (g : Perm (Fin (n+1))) :
    (removeDigit n g).1 = g (Fin.last n) ∧
      ∀ i : Fin n, g i.castSucc = (g (Fin.last n)).succAbove ((removeDigit n g).2 i) := by
  have h : insertDigit (removeDigit n g) = g := (removeDigit n).symm_apply_apply g
  have hl := insertDigit_last (removeDigit n g)
  rw [h] at hl
  refine ⟨hl.symm, fun i => ?_⟩
  have hi := insertDigit_castSucc (removeDigit n g) i
  rw [h, ← hl] at hi
  exact hi

end CosetDigits

end FourierSchur.Errors

end
end

-- Grid
section

/-! Finite Gaussian grids, Sections E.1–E.3. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Finset AddChar ZMod
open scoped ComplexConjugate Real
namespace FourierSchur.Grid

section Discrete
variable {N : ℕ} [NeZero N]

/-- The root-of-unity sum with the sign convention of the positive DFT. -/
theorem character_sum (x : ZMod N) :
    ∑ m : ZMod N, stdAddChar (x * m) = if x = 0 then (N : ℂ) else 0 := by
  split_ifs with hx
  · simp [hx, ZMod.card]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N hx)

/-- Exact count readout in E.2. The factor 1/N includes the normalization of
both the uniform register and the positive DFT. -/
theorem count_readout (u v : ZMod N) :
    (N : ℂ)⁻¹ * ∑ m : ZMod N, stdAddChar (m*v) * stdAddChar (-(m*u)) =
      if v = u then 1 else 0 := by
  have h (m : ZMod N) : m*v + -(m*u) = (v-u)*m := by ring
  simp only [← map_add_eq_mul, h, character_sum, sub_eq_zero]
  split
  · exact inv_mul_cancel₀ (NeZero.ne _)
  · exact mul_zero _

/-- Symmetric representatives. At even N the values range from -N/2 through N/2-1. -/
def signed (i : ZMod N) : ℤ := if i.val < N/2 then i.val else (i.val : ℤ) - N

theorem signed_cast (i : ZMod N) : (signed i : ZMod N) = i := by
  unfold signed
  split <;> simp

def spacing (N : ℕ) : ℝ := √(2 * π / N)
def center (i : ZMod N) : ℝ := ((signed i : ℝ) + 1/2) * spacing N
def gridDFT (i j : ZMod N) : ℂ :=
  (Real.sqrt N : ℂ)⁻¹ * Complex.exp ((-(center i * center j) : ℝ) * Complex.I)

def phase (i : ZMod N) : ℂ :=
  Complex.exp (((-2 * π / N * ((signed i : ℝ)/2 + 1/8)) : ℝ) * Complex.I)

/-- The centered DFT really differs from an ordinary binary DFT by input/output
diagonal phases, including the half-cell offset. -/
theorem gridDFT_factor (i j : ZMod N) :
    gridDFT i j = (Real.sqrt N : ℂ)⁻¹ * (phase i * phase j * stdAddChar (-(i*j))) := by
  have hs : spacing N ^ 2 = 2 * π / N := Real.sq_sqrt (by positivity)
  have hc : center i * center j =
      ((signed i : ℝ) + 1/2) * ((signed j : ℝ) + 1/2) * (2 * π / N) := by
    rw [← hs]
    unfold center
    ring
  have hz : -(i*j) = ((-(signed i * signed j) : ℤ) : ZMod N) := by
    push_cast
    rw [signed_cast, signed_cast]
  unfold gridDFT phase
  rw [hz, stdAddChar_coe, ← Complex.exp_add, ← Complex.exp_add, hc]
  congr 2
  push_cast
  ring

omit [NeZero N] in
theorem phase_unit (i : ZMod N) : conj (phase i) * phase i = 1 := by
  rw [Complex.conj_mul']
  rw [phase, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_pow]

theorem conjugate_char (x : ZMod N) : conj (stdAddChar x) = stdAddChar (-x) := by
  rw [stdAddChar_apply, stdAddChar_apply, map_neg_eq_inv, Circle.coe_inv_eq_conj]

/-- Column orthogonality with normalization, including phases. -/
theorem gridDFT_columns (j k : ZMod N) :
    ∑ i : ZMod N, conj (gridDFT i j) * gridDFT i k = if j = k then 1 else 0 := by
  have hs : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
  have h (i : ZMod N) : conj (gridDFT i j) * gridDFT i k =
      (conj (phase j) * phase k) * (N : ℂ)⁻¹ * stdAddChar ((j-k)*i) := by
    rw [gridDFT_factor, gridDFT_factor]
    simp only [map_mul, map_inv₀, Complex.conj_ofReal, conjugate_char, neg_neg]
    calc
      _ = (conj (phase j) * phase k) * ((Real.sqrt N : ℂ) ^ 2)⁻¹ *
          (conj (phase i) * phase i) * (stdAddChar (i*j) * stdAddChar (-(i*k))) := by
            rw [← inv_pow]
            ring
      _ = _ := by
        rw [hs, phase_unit, mul_one, ← map_add_eq_mul, show i*j + -(i*k) = (j-k)*i by ring]
  simp only [h, ← Finset.mul_sum, character_sum, sub_eq_zero]
  split_ifs with hj
  · subst k
    rw [phase_unit, one_mul, inv_mul_cancel₀ (NeZero.ne _)]
  · exact mul_zero _

omit [NeZero N] in
theorem gridDFT_symmetric (i j : ZMod N) : gridDFT i j = gridDFT j i := by
  unfold gridDFT
  rw [mul_comm (center i)]

theorem gridDFT_rows (j k : ZMod N) :
    ∑ i : ZMod N, conj (gridDFT j i) * gridDFT k i = if j = k then 1 else 0 := by
  simpa only [gridDFT_symmetric j, gridDFT_symmetric k] using gridDFT_columns j k

end Discrete

section Averages
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a h : ℝ} {f : ℝ → E}

def cell (h : ℝ) (j : ℤ) : Set ℝ := Set.Ioc (j*h) (j*h+h)
def encode (h : ℝ) (f : ℝ → E) (j : ℤ) : E :=
  (√h)⁻¹ • ∫ x in cell h j, f x

theorem interval_volume (a : ℝ) (hh : 0 < h) :
    volume.real (Set.Ioc a (a+h)) = h := by
  rw [Real.volume_real_Ioc, add_sub_cancel_left, max_eq_left hh.le]

theorem cells_disjoint (hh : 0 < h) {j k : ℤ} (hne : j ≠ k) :
    Disjoint (cell h j) (cell h k) := by
  have aux {u v : ℤ} (hu : u < v) : Disjoint (cell h u) (cell h v) := by
    have ht : (u:ℝ) + 1 ≤ (v:ℝ) := by exact_mod_cast Int.add_one_le_of_lt hu
    apply Set.Ioc_disjoint_Ioc_of_le
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right ht hh.le
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact aux hlt
  · exact (aux hgt).symm

omit [NormedSpace ℝ E] in
/-- Cauchy inequality for integral averages, proved by integrating the square
of the fluctuation in the scalar norm. -/
theorem norm_integral_sq (hh : 0 < h) (hf : IntegrableOn f (Set.Ioc a (a+h)))
    (hf2 : IntegrableOn (fun x => ‖f x‖ ^ 2) (Set.Ioc a (a+h))) :
    (∫ x in Set.Ioc a (a+h), ‖f x‖) ^ 2 ≤ h * ∫ x in Set.Ioc a (a+h), ‖f x‖ ^ 2 := by
  let S := Set.Ioc a (a+h)
  let A := ∫ x in S, ‖f x‖
  have hc : IntegrableOn (fun _ : ℝ => A ^ 2) S := integrableOn_const measure_Ioc_lt_top.ne
  have hu : 0 ≤ ∫ x in S, (h^2 * ‖f x‖^2 - (2*h*A) * ‖f x‖) + A^2 := by
    apply integral_nonneg
    intro x
    change 0 ≤ h^2 * ‖f x‖^2 - (2*h*A)*‖f x‖ + A^2
    nlinarith only [sq_nonneg (h*‖f x‖ - A)]
  have hb := hf2.const_mul (h^2)
  have hl := hf.norm.const_mul (2*h*A)
  have hd : IntegrableOn (fun x => h^2 * ‖f x‖^2 - (2*h*A)*‖f x‖) S := hb.sub hl
  rw [integral_add hd hc, integral_sub hb hl,
    integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul,
    show volume.real S = h from interval_volume a hh] at hu
  apply le_of_mul_le_mul_left _ hh
  change h * A^2 ≤ h * (h * ∫ x in S, ‖f x‖^2)
  change 0 ≤ h^2 * (∫ x in S, ‖f x‖^2) - (2*h*A)*A + h*A^2 at hu
  linarith only [hu]

theorem encode_cell_bound (hh : 0 < h) (hf : MemLp f 2 volume) (j : ℤ) :
    ‖encode h f j‖^2 ≤ ∫ x in cell h j, ‖f x‖^2 := by
  have hs : IntegrableOn f (cell h j) := by
    unfold cell
    exact (hf.restrict _).integrable (by norm_num)
  have hi : Integrable (fun x => ‖f x‖^2) := by
    apply MemLp.integrable_norm_pow (p := 2) _ (by decide)
    simpa using hf
  rw [encode, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow,
    inv_pow, Real.sq_sqrt hh.le, inv_mul_le_iff₀ hh]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans
    (norm_integral_sq hh hs hi.integrableOn)

/-- E.1. The squared norm of the grid samples never exceeds that of the input
for *any* finite selection of integer grid points, including the centered box. -/
theorem encode_contraction (hh : 0 < h) (hf : MemLp f 2 volume) (t : Finset ℤ) :
    ∑ j ∈ t, ‖encode h f j‖^2 ≤ ∫ x, ‖f x‖^2 := by
  have hi : Integrable (fun x => ‖f x‖^2) := by
    apply MemLp.integrable_norm_pow (p := 2) _ (by decide)
    simpa using hf
  refine (sum_le_sum (fun j _ => encode_cell_bound hh hf j)).trans ?_
  rw [← integral_biUnion_finset t (s := cell h) (fun _ _ => measurableSet_Ioc)
    (fun _ _ _ _ => cells_disjoint hh) (fun _ _ => hi.integrableOn)]
  exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun x => sq_nonneg _)

end Averages

section Projection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {a h : ℝ} {f g : ℝ → E}

/-- Variation across any single cell, including a half-open endpoint. -/
theorem variation (hg : Continuous g) (hd : ∀ x, HasDerivAt f (g x) x)
    {x y : ℝ} (hx : x ∈ Set.Ioc a (a+h)) (hy : y ∈ Set.Ioc a (a+h)) :
    ‖f x - f y‖ ≤ ∫ z in Set.Ioc a (a+h), ‖g z‖ := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hg.intervalIntegrable y x)]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  refine setIntegral_mono_set (hg.norm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
  exact Filter.Eventually.of_forall (Set.Ioc_subset_Ioc (le_min hy.1.le hx.1.le)
    (max_le hy.2 hx.2))

def average (h : ℝ) (f : ℝ → E) (j : ℤ) : E := h⁻¹ • ∫ x in cell h j, f x

theorem variation_average (hh : 0 < h) (hg : Continuous g) (hd : ∀ x, HasDerivAt f (g x) x)
    {j : ℤ} {x : ℝ} (hx : x ∈ cell h j) :
    ‖f x - average h f j‖ ≤ ∫ z in cell h j, ‖g z‖ := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt)
  have he : h • (f x - average h f j) = ∫ y in cell h j, f x - f y := by
    have ha : IntegrableOn (fun _ => f x) (cell h j) volume := integrableOn_const measure_Ioc_lt_top.ne
    have hb : IntegrableOn f (cell h j) volume := hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [integral_sub ha hb, setIntegral_const,
      show volume.real (cell h j) = h from interval_volume _ hh, smul_sub,
      average, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
  have hb := norm_setIntegral_le_of_norm_le_const (f := fun y => f x - f y)
    (s := cell h j) (μ := volume) measure_Ioc_lt_top (fun _ hy => variation hg hd hx hy)
  rw [← he, norm_smul, Real.norm_eq_abs, abs_of_pos hh,
    show volume.real (cell h j) = h from interval_volume _ hh, mul_comm _ h] at hb
  exact le_of_mul_le_mul_left hb hh

theorem projection_cell (hh : 0 < h) (hg : Continuous g) (hd : ∀ x, HasDerivAt f (g x) x)
    (j : ℤ) :
    (∫ x in cell h j, ‖f x - average h f j‖^2) ≤ h^2 * ∫ z in cell h j, ‖g z‖^2 := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt)
  have hu : Continuous (fun x => ‖f x - average h f j‖^2) :=
    (hf.sub continuous_const).norm.pow 2
  have hb := norm_integral_sq (a := (j:ℝ)*h) hh
    (hg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    ((hg.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  refine (setIntegral_mono_on (hu.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
    (fun _ hx => pow_le_pow_left₀ (norm_nonneg _) (variation_average hh hg hd hx) 2)).trans ?_
  rw [setIntegral_const, interval_volume _ hh, smul_eq_mul, sq h, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb hh.le

omit [CompleteSpace E] in
/-- Exterior truncation contribution to (E.1). -/
theorem exterior {S : Set ℝ} (hs : MeasurableSet S) {r : ℝ} (hr : 0 < r)
    (hout : ∀ x ∈ S, r ≤ |x|) (hf : Integrable (fun x => ‖f x‖ ^ 2))
    (hxf : Integrable (fun x => ‖x • f x‖ ^ 2)) :
    (∫ x in S, ‖f x‖^2) ≤ (∫ x, ‖x • f x‖^2) / r^2 := by
  rw [le_div_iff₀ (by positivity), mul_comm, ← integral_const_mul]
  refine (setIntegral_mono_on (hf.const_mul _).integrableOn hxf.integrableOn hs ?_).trans
    (setIntegral_le_integral hxf (Filter.Eventually.of_forall fun x => sq_nonneg _))
  intro x hx
  simp only [norm_smul, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (hout x hx) 2) (sq_nonneg _)

end Projection

section FullProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {h : ℝ} {f g : ℝ → E}

def box (h : ℝ) (t : Finset ℤ) : Set ℝ := ⋃ i ∈ t, cell h i

def reconstruct (h : ℝ) (t : Finset ℤ) (f : ℝ → E) (x : ℝ) : E :=
  ∑ i ∈ t, (cell h i).indicator (fun _ => average h f i) x

omit [CompleteSpace E] in
theorem reconstruct_on (hh : 0 < h) {t : Finset ℤ} {i : ℤ} (hi : i ∈ t)
    {x : ℝ} (hx : x ∈ cell h i) :
    reconstruct h t f x = average h f i := by
  unfold reconstruct
  rw [sum_eq_single_of_mem i hi, Set.indicator_of_mem hx]
  intro j _ hji
  exact Set.indicator_of_notMem (fun hj => Set.disjoint_left.mp (cells_disjoint hh hji) hj hx) _

omit [CompleteSpace E] in
theorem reconstruct_out {t : Finset ℤ} {x : ℝ} (hx : x ∉ box h t) :
    reconstruct h t f x = 0 := by
  apply sum_eq_zero
  intro i hi
  exact Set.indicator_of_notMem (fun hxi => hx (Set.mem_iUnion₂.mpr ⟨i,hi,hxi⟩)) _

/-- Inside the centered interval of radius m·h, choose the cell by ceiling.
The strict left endpoint agrees with the half-open partition. -/
theorem centered_exterior (hh : 0 < h) (m : ℕ) {x : ℝ}
    (hx : x ∉ box h (Finset.Ico (-(m:ℤ)) (m:ℤ))) : (m:ℝ) * h ≤ |x| := by
  by_contra! hlt
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hlt
  rw [← neg_mul] at h₁
  have h₃ := (lt_div_iff₀ hh).mpr h₁
  have h₄ := (div_lt_iff₀ hh).mpr h₂
  have h₅ : -(m:ℤ) < ⌈x/h⌉ := Int.lt_ceil.mpr (by simpa using h₃)
  have h₆ : ⌈x/h⌉ ≤ (m:ℤ) := Int.ceil_le.mpr (by simpa using h₄.le)
  apply hx
  refine Set.mem_iUnion₂.mpr ⟨⌈x/h⌉ - 1, Finset.mem_Ico.mpr (by omega), ?_⟩
  unfold cell
  rw [Set.mem_Ioc, Int.cast_sub, Int.cast_one]
  constructor
  · apply (lt_div_iff₀ hh).mp
    linarith [Int.ceil_lt_add_one (x/h)]
  · have ht := (div_le_iff₀ hh).mp (Int.le_ceil (x/h))
    linarith

/-- The second summand of (E.1), in squared form for the exact piecewise
reconstruction. The first term is the derivative expense inside the box and
the second is the discarded tail. -/
theorem reconstruction_error (hh : 0 < h) (m : ℕ) (hπ : (m:ℝ) * h = π / h)
    (hg : Continuous g) (hd : ∀ x, HasDerivAt f (g x) x)
    (hf : Integrable (fun x => ‖f x‖^2)) (hg2 : Integrable (fun x => ‖g x‖^2))
    (hxf : Integrable (fun x => ‖x • f x‖^2)) :
    (∫ x, ‖f x - reconstruct h (Finset.Ico (-(m:ℤ)) (m:ℤ)) f x‖^2)
      ≤ h^2 * (∫ x, ‖g x‖^2) + (∫ x, ‖x • f x‖^2) / (π/h)^2 := by
  let t := Finset.Ico (-(m:ℤ)) (m:ℤ)
  let S := box h t
  let e := fun x => ‖f x - reconstruct h t f x‖^2
  have hs : MeasurableSet S := MeasurableSet.biUnion t.countable_toSet (fun i _ => measurableSet_Ioc)
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt)
  have he (i : ℤ) (hi : i ∈ t) :
      Set.EqOn e (fun x => ‖f x - average h f i‖^2) (cell h i) := by
    intro x hx
    dsimp [e]
    rw [reconstruct_on hh hi hx]
  have hi (i : ℤ) (hit : i ∈ t) : IntegrableOn e (cell h i) := by
    rw [integrableOn_congr_fun (he i hit) measurableSet_Ioc]
    exact ((hc.sub continuous_const).norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have ho : Set.EqOn e (fun x => ‖f x‖^2) Sᶜ := by
    intro x hx
    dsimp [e]
    rw [reconstruct_out (show x ∉ box h t from hx), sub_zero]
  have hI : Integrable e := by
    rw [← integrableOn_univ, ← Set.union_compl_self S, integrableOn_union]
    exact ⟨integrableOn_finset_iUnion.mpr hi, (integrableOn_congr_fun ho hs.compl).mpr hf.integrableOn⟩
  rw [← integral_add_compl hs hI]
  apply add_le_add
  · change (∫ x in ⋃ i ∈ t, cell h i, e x) ≤ _
    rw [integral_biUnion_finset t (s := cell h) (fun _ _ => measurableSet_Ioc)
      (fun _ _ _ _ => cells_disjoint hh) hi]
    have hu (i : ℤ) (hit : i ∈ t) :
        (∫ x in cell h i, e x) ≤ h^2 * ∫ x in cell h i, ‖g x‖^2 := by
      rw [setIntegral_congr_fun (s := cell h i) measurableSet_Ioc (he i hit)]
      exact projection_cell hh hg hd i
    refine (sum_le_sum hu).trans ?_
    rw [← mul_sum, ← integral_biUnion_finset t (s := cell h) (fun _ _ => measurableSet_Ioc)
      (fun _ _ _ _ => cells_disjoint hh) (fun _ _ => hg2.integrableOn)]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hg2 (Filter.Eventually.of_forall fun _ => sq_nonneg _)) (sq_nonneg _)
  · rw [setIntegral_congr_fun hs.compl ho]
    exact exterior hs.compl (by positivity) (fun x hx => hπ ▸ centered_exterior hh m hx) hf hxf

end FullProjection

section FourierCell

/-- Exact oscillatory integral over a symmetric interval. -/
theorem sinc_interval (w h : ℝ) :
    (∫ t in -(h/2)..(h/2), Complex.exp (↑(t*w) * Complex.I)) =
      (h:ℂ) * Real.sinc (h*w/2) := by
  by_cases hw : w = 0
  · subst w
    simp [intervalIntegral.integral_const]
  rw [intervalIntegral.integral_comp_mul_right (fun x : ℝ => Complex.exp (x * Complex.I)) hw,
    neg_mul, show h / 2 * w = h*w/2 by ring, integral_exp_mul_I_eq_sinc, Complex.real_smul]
  push_cast
  have hn : (w:ℂ) ≠ 0 := by exact_mod_cast hw
  field_simp

/-- Exact Fourier integral of the indicator of a single cell. -/
theorem sinc_cell (ξ : ℝ) {h : ℝ} (hh : 0 < h) (j : ℤ) :
    (∫ x in cell h j, Complex.exp (↑(x * -ξ) * Complex.I)) =
      Complex.exp (↑((((j:ℝ)+1/2)*h)* -ξ) * Complex.I) *
        (h * (Real.sinc (h*ξ/2) : ℂ)) := by
  let c := ((j:ℝ)+1/2)*h
  let K := fun (x : ℝ) => Complex.exp (↑(x * -ξ) * Complex.I)
  have he : (∫ x in cell h j, K x) = ∫ t in -(h/2)..(h/2), K (t+c) := by
    rw [intervalIntegral.integral_comp_add_right,
        show -(h/2)+c = (j:ℝ)*h by unfold c; ring,
        show h/2+c = (j:ℝ)*h+h by unfold c; ring,
        intervalIntegral.integral_of_le (by linarith)]
    rfl
  have hk (t : ℝ) : K (t+c) = K c * K t := by
    unfold K
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  change (∫ x in cell h j, K x) = K c * _
  rw [he]
  simp_rw [hk]
  rw [intervalIntegral.integral_const_mul, show (∫ t in -(h/2)..(h/2), K t) =
    (h:ℂ) * Real.sinc (h*(-ξ)/2) from sinc_interval (-ξ) h,
    mul_neg, neg_div, Real.sinc_neg]

theorem sinc_lower {x : ℝ} (hx : |x| ≤ π/2) : 2/π ≤ Real.sinc x := by
  have h : Real.sinc |x| = Real.sinc x := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.sinc_neg]
  rw [← h]
  rcases (abs_nonneg x).eq_or_lt with h₀ | h₀
  · rw [← h₀, Real.sinc_zero]
    exact (div_le_iff₀ Real.pi_pos).mpr (by simpa using Real.two_le_pi)
  rw [Real.sinc_of_ne_zero h₀.ne', le_div_iff₀ h₀]
  exact Real.mul_le_sin h₀.le hx

theorem sinc_error {x : ℝ} (hx : |x| ≤ π/2) : |1 - Real.sinc x| ≤ |x| := by
  by_cases hz : x = 0
  · simp [hz]
  rw [Real.sinc_of_ne_zero hz, ← div_self hz, ← sub_div, abs_div,
    div_le_iff₀ (abs_pos.mpr hz)]
  have hp : |x| ≤ 6 := by linarith [Real.pi_le_four]
  exact (Real.abs_sub_sin_le x).trans (by nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg |x|)])

end FourierCell

section ExactFourier
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- Fourier convention used in E.1. -/
def transform (f : ℝ → V) (ξ : ℝ) : V :=
  (Real.sqrt (2*π) : ℂ)⁻¹ • ∫ x, Complex.exp (↑(x * -ξ) * Complex.I) • f x

/-- Exact finite summation, with no approximation of integrals by samples. -/
theorem transform_reconstruct (f : ℝ → V) (t : Finset ℤ) {h : ℝ} (hh : 0 < h) (ξ : ℝ) :
    transform (reconstruct h t f) ξ =
      (Real.sqrt (2*π) : ℂ)⁻¹ • ∑ j ∈ t,
        (Complex.exp (↑((((j:ℝ)+1/2)*h)* -ξ) * Complex.I) *
         (h * (Real.sinc (h*ξ/2) : ℂ))) • average h f j := by
  let K := fun x : ℝ => Complex.exp (↑(x * -ξ) * Complex.I)
  let q := fun j : ℤ => fun x : ℝ => K x • average h f j
  let b := fun j : ℤ => (cell h j).indicator (q j)
  have hi (j : ℤ) (_hj : j ∈ t) : Integrable (b j) := by
    have hq : Continuous (q j) := by unfold q K; fun_prop
    exact (integrable_indicator_iff measurableSet_Ioc).mpr
      (hq.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hsum (x : ℝ) : K x • reconstruct h t f x = ∑ j ∈ t, b j x := by
    unfold reconstruct
    rw [smul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hx : x ∈ cell h j
    · simp only [b, q, Set.indicator_of_mem hx]
    · simp only [b, Set.indicator_of_notMem hx, smul_zero]
  unfold transform
  congr 1
  change (∫ x, K x • reconstruct h t f x) = _
  simp_rw [hsum]
  rw [integral_finsetSum t hi]
  refine sum_congr rfl fun j _ => ?_
  unfold b
  rw [integral_indicator (show MeasurableSet (cell h j) from measurableSet_Ioc)]
  unfold q K
  rw [integral_smul_const, sinc_cell ξ hh]

variable {N : ℕ} [NeZero N]

theorem spacing_pos (N : ℕ) [NeZero N] : 0 < spacing N := by
  unfold spacing
  have hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne _)
  positivity

theorem spacing_normalize (N : ℕ) [NeZero N] :
    (Real.sqrt (spacing N) : ℂ) * (Real.sqrt (2*π) : ℂ)⁻¹ =
      (Real.sqrt N : ℂ)⁻¹ * (Real.sqrt (spacing N) : ℂ)⁻¹ := by
  suffices h : √(spacing N) * (√(2*π))⁻¹ = (√(N:ℝ))⁻¹ * (√(spacing N))⁻¹ by
    exact_mod_cast h
  have hs := spacing_pos N
  field_simp
  rw [Real.sq_sqrt hs.le]
  unfold spacing
  rw [Real.sqrt_div (by positivity)]

/-- The exact sinc identity used to compare DEf with EFf. The set of cells
is the image of the signed residue system. -/
theorem sample_identity (f : ℝ → V) (i : ZMod N) :
    (Real.sqrt (spacing N) : ℂ) • transform
      (reconstruct (spacing N) (univ.image (signed (N := N))) f) (center i)
    = (Real.sinc (spacing N * center i / 2) : ℂ) •
        ∑ j : ZMod N, gridDFT i j • encode (spacing N) f (signed j) := by
  have hs := spacing_pos N
  have hi : Function.Injective (signed (N := N)) := by
    intro j k hjk
    simpa only [signed_cast] using congrArg (fun z : ℤ => (z : ZMod N)) hjk
  rw [transform_reconstruct f _ hs, sum_image hi.injOn, smul_smul, spacing_normalize,
    smul_sum, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  have ht : (((signed j:ℝ)+1/2)*spacing N)* -center i = -(center i * center j) := by
    change center j * -center i = _
    ring
  rw [ht, gridDFT, encode, average, ← Complex.coe_smul, ← Complex.coe_smul]
  simp only [smul_smul, Complex.ofReal_inv]
  congr 1
  have hn : (spacing N:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp

end ExactFourier

section Comparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {h : ℝ} {f g : ℝ → E}

/-- Removing the sinc by using the moment of the comparison function. -/
theorem remove_sinc (a b c : E) {x : ℝ} (hx : |x| ≤ π/2) :
    ‖a - b‖^2 ≤ 12 * (‖Real.sinc x • a - c‖^2 + ‖c-b‖^2 + |x|^2 * ‖b‖^2) := by
  have ht := sinc_lower hx
  have hl : 1/2 ≤ Real.sinc x :=
    le_trans ((le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])) ht
  have ha : (1/2) * ‖a-b‖ ≤ ‖Real.sinc x • (a-b)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < Real.sinc x)]
    exact mul_le_mul_of_nonneg_right hl (norm_nonneg _)
  have hb : ‖b - Real.sinc x • b‖ ≤ |x| * ‖b‖ := by
    rw [show b - Real.sinc x • b = (1 - Real.sinc x) • b by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (sinc_error hx) (norm_nonneg _)
  rw [smul_sub] at ha
  have hc : 1/2 * ‖a-b‖ ≤ ‖Real.sinc x • a - c‖ + ‖c-b‖ + |x| * ‖b‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (Real.sinc x • a) b (Real.sinc x • b),
      norm_sub_le_norm_sub_add_norm_sub (Real.sinc x • a) c b]
  have hd (r s t : ℝ) : (r+s+t)^2 ≤ 3*(r^2+s^2+t^2) := by
    linarith [sq_nonneg (r-s), sq_nonneg (r-t), sq_nonneg (s-t)]
  rw [← mul_pow]
  linarith [(pow_le_pow_left₀ (by positivity) hc 2).trans (hd _ _ _)]

theorem weighted_encode (hh : 0 < h) (hf : MemLp f 2 volume)
    (hxf : Integrable (fun x => ‖x • f x‖^2)) (j : ℤ) :
    (((j:ℝ)+1/2)*h)^2 * ‖encode h f j‖^2 ≤
    2 * (∫ x in cell h j, ‖x • f x‖^2) + h^2 * ∫ x in cell h j, ‖f x‖^2 := by
  let c := ((j:ℝ)+1/2)*h
  have hi : Integrable (fun x => ‖f x‖^2) := by
    apply MemLp.integrable_norm_pow (p := 2) _ (by decide)
    simpa using hf
  refine (mul_le_mul_of_nonneg_left (encode_cell_bound hh hf j) (sq_nonneg _)).trans ?_
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hxf.const_mul 2).integrableOn) ((hi.const_mul (h^2)).integrableOn)]
  refine setIntegral_mono_on (hi.const_mul _).integrableOn
    (((hxf.const_mul 2).add (hi.const_mul (h^2))).integrableOn) measurableSet_Ioc ?_
  intro x hx
  have hc : c^2 ≤ 2*x^2 + h^2 := by
    have h₁ : c-x ≤ h/2 := by unfold c; linarith [hx.1]
    have h₂ : -(h/2) ≤ c-x := by unfold c; linarith [hx.2]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂), sq_nonneg (c-2*x)]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  unfold c at hc
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖f x‖)]

variable [CompleteSpace E]

theorem sample_error (hh : 0 < h) (hg : Continuous g) (hd : ∀ x, HasDerivAt f (g x) x)
    (j : ℤ) :
    ‖√h • f (((j:ℝ)+1/2)*h) - encode h f j‖^2 ≤
      h^2 * ∫ x in cell h j, ‖g x‖^2 := by
  have hs : √h • average h f j = encode h f j := by
    unfold average encode
    rw [smul_smul, show √h * h⁻¹ = (√h)⁻¹ by field_simp; rw [Real.sq_sqrt hh.le]]
  have hx : ((j:ℝ)+1/2)*h ∈ cell h j := by
    unfold cell
    rw [Set.mem_Ioc]
    constructor <;> linarith
  have hb := norm_integral_sq (a := (j:ℝ)*h) hh
    (hg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    ((hg.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  rw [← hs, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    mul_pow, Real.sq_sqrt hh.le, sq h, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) (variation_average hh hg hd hx) 2).trans hb) hh.le

end Comparison

section FourierEstimate

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
variable {N : ℕ} [NeZero N]

/-- Sampled DFT appearing on the left of E.1. -/
def DE (f : ℝ → V) (i : ZMod N) : V :=
  ∑ j : ZMod N, gridDFT i j • encode (spacing N) f (signed j)

/-- Piecewise constant truncation on the signed residue system. -/
def projected (N : ℕ) [NeZero N] (f : ℝ → V) : ℝ → V :=
  reconstruct (spacing N) (univ.image (signed (N := N))) f

omit [CompleteSpace V] in
theorem encode_difference {F G : ℝ → V} (hF : MemLp F 2 volume) (hG : MemLp G 2 volume)
    (h : ℝ) (j : ℤ) : encode h G j - encode h F j = encode h (G-F) j := by
  have hF' : IntegrableOn F (cell h j) volume := by
    unfold cell
    exact (hF.restrict _).integrable (by norm_num)
  have hG' : IntegrableOn G (cell h j) volume := by
    unfold cell
    exact (hG.restrict _).integrable (by norm_num)
  unfold encode
  rw [← smul_sub, ← integral_sub hG' hF']
  rfl

/-- One-frequency form of the DFT error estimate, retaining the precise
moment, derivative and Plancherel terms to be summed over the box. -/
theorem fourier_cell_bound (f : ℝ → V) (i : ZMod N)
    (hi : |spacing N * center i / 2| ≤ π/2)
    (hF : MemLp (transform f) 2 volume)
    (hG : MemLp (transform (projected N f)) 2 volume)
    (hm : Integrable (fun x => ‖x • transform f x‖^2))
    {d : ℝ → V} (hd : Continuous d)
    (hD : ∀ x, HasDerivAt (transform (projected N f)) (d x) x) :
    let h := spacing N
    let S := cell h (signed i)
    let F := transform f
    let G := transform (projected N f)
    ‖DE f i - encode h F (signed i)‖^2 ≤
      12 * (h^2 * (∫ x in S, ‖d x‖^2) + (∫ x in S, ‖(G-F) x‖^2) +
        (h/2)^2 * (2 * (∫ x in S, ‖x • F x‖^2) + h^2 * (∫ x in S, ‖F x‖^2))) := by
  intro h S F G
  have hh := spacing_pos N
  have ht : Real.sinc (spacing N * center i / 2) • DE f i =
      √h • G (center i) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul]
    exact (sample_identity f i).symm
  apply (remove_sinc (DE f i) (encode h F (signed i)) (encode h G (signed i)) hi).trans
  rw [ht, encode_difference (F := F) (G := G) hF hG, sq_abs,
    show (spacing N * center i / 2)^2 = (h/2)^2 * (center i)^2 by unfold h; ring,
    mul_assoc ((h / 2)^2)]
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by norm_num)
  · exact sample_error hh hd hD (signed i)
  · exact encode_cell_bound hh (hG.sub hF) (signed i)
  · exact mul_le_mul_of_nonneg_left (weighted_encode hh hF hm (signed i)) (sq_nonneg _)

theorem signed_integral_sum {f : ℝ → ℝ} (hf : Integrable f) (hp : ∀ x, 0 ≤ f x)
    (N : ℕ) [NeZero N] :
    ∑ i : ZMod N, (∫ x in cell (spacing N) (signed i), f x) ≤ ∫ x, f x := by
  have hi : Function.Injective (signed (N := N)) := by
    intro j k hjk
    simpa only [signed_cast] using congrArg (fun z : ℤ => (z : ZMod N)) hjk
  rw [← integral_biUnion_finset univ (s := fun i : ZMod N => cell (spacing N) (signed i))
    (fun _ _ => measurableSet_Ioc) (fun _ _ _ _ h => cells_disjoint (spacing_pos N) (hi.ne h))
    (fun _ _ => hf.integrableOn)]
  exact setIntegral_le_integral hf (Filter.Eventually.of_forall hp)

theorem centered_sinc_window (i : ZMod N) (hN : Even N) :
    |spacing N * center i / 2| ≤ π/2 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne N))
  have h : spacing N^2 = 2*π/N := Real.sq_sqrt (by positivity)
  have hb : |(signed i : ℝ) + 1/2| ≤ (N:ℝ)/2 := by
    have hi := ZMod.val_lt i
    obtain ⟨m,hm⟩ := hN
    have hz : -(N:ℤ) ≤ 2*signed i + 1 ∧ 2*signed i + 1 ≤ (N:ℤ) := by
      unfold signed
      split <;> omega
    have hr : -(N:ℝ) ≤ 2*(signed i:ℝ) + 1 ∧ 2*(signed i:ℝ) + 1 ≤ (N:ℝ) := by
      exact_mod_cast hz
    rw [abs_le]
    constructor <;> linarith
  rw [show spacing N * center i / 2 = ((signed i:ℝ)+1/2) * (π / N) by
    unfold center
    rw [show spacing N * (((signed i:ℝ) + 1/2) * spacing N) =
      ((signed i:ℝ)+1/2) * spacing N^2 by ring, h]
    ring, abs_mul, abs_of_pos (by positivity : 0 < π / (N:ℝ))]
  exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ π / (N:ℝ))).trans_eq
    (by field_simp)

/-- First summand of E.1 in squared form, expressed entirely in continuous
energies. This stage does not invoke a Fourier normalization theorem. -/
theorem discrete_error (N : ℕ) [NeZero N] (hN : Even N) (f : ℝ → V)
    (hF : MemLp (transform f) 2 volume)
    (hG : MemLp (transform (projected N f)) 2 volume)
    (hm : Integrable (fun x => ‖x • transform f x‖^2))
    {d : ℝ → V} (hd : Continuous d) (hd2 : Integrable (fun x => ‖d x‖^2))
    (hD : ∀ x, HasDerivAt (transform (projected N f)) (d x) x) :
    let h := spacing N
    let F := transform f
    let G := transform (projected N f)
    (∑ i : ZMod N, ‖DE f i - encode h F (signed i)‖^2) ≤
      12 * (h^2 * (∫ x, ‖d x‖^2) + (∫ x, ‖(G-F) x‖^2) +
        (h/2)^2 * (2 * (∫ x, ‖x • F x‖^2) + h^2 * (∫ x, ‖F x‖^2))) := by
  intro h F G
  have hf : Integrable (fun x => ‖F x‖^2) := by
    apply MemLp.integrable_norm_pow (p := 2) _ (by decide)
    simpa using hF
  have hg : Integrable (fun x => ‖(G-F) x‖^2) := by
    apply MemLp.integrable_norm_pow (p := 2) _ (by decide)
    simpa using hG.sub hF
  refine (sum_le_sum (s := univ) (fun i _ =>
    fourier_cell_bound f i (centered_sinc_window i hN) hF hG hm hd hD)).trans ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (signed_integral_sum hd2 (fun _ => sq_nonneg _) N) (sq_nonneg _)
  · exact signed_integral_sum hg (fun _ => sq_nonneg _) N
  · refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_left (signed_integral_sum hm (fun _ => sq_nonneg _) N) (by norm_num)
    · exact mul_le_mul_of_nonneg_left (signed_integral_sum hf (fun _ => sq_nonneg _) N) (sq_nonneg _)

end FourierEstimate

section BoxEnergy
variable {N : ℕ} [NeZero N]

theorem signed_image (hN : Even N) :
    univ.image (signed (N := N)) = Finset.Ico (-((N/2:ℕ):ℤ)) ((N/2:ℕ):ℤ) := by
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    have hi := ZMod.val_lt i
    obtain ⟨m,hm⟩ := hN
    rw [Finset.mem_Ico]
    unfold signed
    split <;> omega
  · have hi : Function.Injective (signed (N := N)) := by
      intro j k hjk
      simpa only [signed_cast] using congrArg (fun z : ℤ => (z : ZMod N)) hjk
    rw [Finset.card_image_of_injective _ hi, card_univ, ZMod.card, Int.card_Ico]
    omega

theorem spacing_radius (hN : Even N) : ((N/2:ℕ):ℝ) * spacing N = π / spacing N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne N))
  have h : spacing N^2 = 2*π/N := Real.sq_sqrt (by positivity)
  have hm : ((N/2:ℕ):ℝ) * 2 = (N:ℝ) := by
    obtain ⟨m,hm⟩ := hN
    exact_mod_cast (show N / 2 * 2 = N by omega)
  rw [eq_div_iff (spacing_pos N).ne', mul_assoc, ← sq, h, ← mul_div_assoc, ← mul_assoc, hm]
  field_simp

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : ℝ → V}

/-- The truncated first moment is bounded without regularity assumptions. -/
theorem projected_moment (N : ℕ) [NeZero N] (hf : MemLp f 2 volume)
    (hm : Integrable (fun x => ‖x • f x‖^2)) :
    (∫ x, ‖x • projected N f x‖^2) ≤
      4 * (∫ x, ‖x • f x‖^2) + 3 * spacing N^2 * (∫ x, ‖f x‖^2) := by
  let h := spacing N
  let t := univ.image (signed (N := N))
  let S := box h t
  let e := fun x => ‖x • projected N f x‖^2
  have hh : 0 < h := spacing_pos N
  have hi : Integrable (fun x => ‖f x‖^2) := by
    apply MemLp.integrable_norm_pow (p := 2) _ (by decide)
    simpa using hf
  have hs : MeasurableSet S := MeasurableSet.biUnion t.countable_toSet (fun i _ => measurableSet_Ioc)
  have he (i : ℤ) (hit : i ∈ t) : Set.EqOn e (fun x => ‖x • average h f i‖^2) (cell h i) := by
    intro x hx
    change ‖x • reconstruct h t f x‖^2 = _
    rw [reconstruct_on hh hit hx]
  have hint (i : ℤ) (hit : i ∈ t) : IntegrableOn e (cell h i) := by
    rw [integrableOn_congr_fun (he i hit) measurableSet_Ioc]
    have hc : Continuous (fun x : ℝ => ‖x • average h f i‖^2) := by fun_prop
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hout : Set.EqOn e (fun _ => 0) Sᶜ := by
    intro x hx
    change ‖x • reconstruct h t f x‖^2 = 0
    rw [reconstruct_out (show x ∉ box h t from hx), smul_zero, norm_zero, zero_pow (by decide)]
  have hI : Integrable e := by
    rw [← integrableOn_univ, ← Set.union_compl_self S, integrableOn_union]
    exact ⟨integrableOn_finset_iUnion.mpr hint,
      (integrableOn_congr_fun hout hs.compl).mpr (integrable_zero _ _ _).integrableOn⟩
  rw [← integral_add_compl hs hI, setIntegral_congr_fun hs.compl hout, integral_zero, add_zero]
  change (∫ x in ⋃ i ∈ t, cell h i, e x) ≤ _
  rw [integral_biUnion_finset t (s := cell h) (fun _ _ => measurableSet_Ioc)
    (fun _ _ _ _ => cells_disjoint hh) hint]
  have hpoint (i : ℤ) (hit : i ∈ t) : (∫ x in cell h i, e x) ≤
      4 * (∫ x in cell h i, ‖x • f x‖^2) + 3 * h^2 * (∫ x in cell h i, ‖f x‖^2) := by
    let c := ((i:ℝ)+1/2)*h
    let K := (2*c^2+h^2) * ‖average h f i‖^2
    have hbound (x : ℝ) (hx : x ∈ cell h i) : e x ≤ K := by
      rw [he i hit hx]
      change ‖x • average h f i‖^2 ≤ K
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      unfold K
      have ha : c-x ≤ h/2 := by unfold c; linarith [hx.1]
      have hb : -(h/2) ≤ c-x := by unfold c; linarith [hx.2]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb), sq_nonneg (x-2*c)]
    have hk : (∫ x in cell h i, e x) ≤ (2*c^2+h^2) * ‖encode h f i‖^2 := by
      have hn : IntegrableOn (fun _ => K) (cell h i) volume := integrableOn_const measure_Ioc_lt_top.ne
      refine (setIntegral_mono_on (hint i hit) hn measurableSet_Ioc hbound).trans_eq ?_
      have hsm : √h • average h f i = encode h f i := by
        unfold average encode
        rw [smul_smul, show √h * h⁻¹ = (√h)⁻¹ by field_simp; rw [Real.sq_sqrt hh.le]]
      rw [setIntegral_const, show volume.real (cell h i) = h from interval_volume _ hh,
        smul_eq_mul, ← hsm, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        mul_pow (√h), Real.sq_sqrt hh.le]
      unfold K
      ring
    unfold c at hk
    linarith only [hk, weighted_encode hh hf hm i,
      mul_le_mul_of_nonneg_left (encode_cell_bound hh hf i) (sq_nonneg h)]
  refine (sum_le_sum hpoint).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← integral_biUnion_finset t (s := cell h)
    (fun _ _ => measurableSet_Ioc) (fun _ _ _ _ => cells_disjoint hh) (fun _ _ => hm.integrableOn),
    ← integral_biUnion_finset t (s := cell h) (fun _ _ => measurableSet_Ioc)
      (fun _ _ _ _ => cells_disjoint hh) (fun _ _ => hi.integrableOn)]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hm (Filter.Eventually.of_forall fun _ => sq_nonneg _)) (by norm_num))
    (mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)) (by positivity))

end BoxEnergy

section GridEstimate

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

def energy (f : ℝ → V) : ℝ := ∫ x, ‖f x‖^2
def moment (f : ℝ → V) : ℝ := ∫ x, ‖x • f x‖^2

/-- E.1 in squared form. The explicit analytic premises are the Plancherel
identities with angular frequency normalization, including multiplication
and differentiation, and the integrability hypotheses for applying them.
The grid approximation estimates are proved for every even grid of size ≥16. -/
theorem finite_grid_estimate (N : ℕ) [NeZero N] (hN : Even N) (hsize : 16 ≤ N)
    {f g d : ℝ → V} (hf : MemLp f 2 volume)
    (hf' : Continuous g) (hfg : ∀ x, HasDerivAt f (g x) x)
    (hg : Integrable (fun x => ‖g x‖^2))
    (hxf : Integrable (fun x => ‖x • f x‖^2))
    (hF : MemLp (transform f) 2 volume)
    (hG : MemLp (transform (projected N f)) 2 volume)
    (hm : Integrable (fun x => ‖x • transform f x‖^2))
    (hd : Continuous d) (hd2 : Integrable (fun x => ‖d x‖^2))
    (hD : ∀ x, HasDerivAt (transform (projected N f)) (d x) x)
    (p₁ : energy (transform f) = energy f)
    (p₂ : energy (transform (projected N f) - transform f) = energy (f - projected N f))
    (p₃ : moment (transform f) = energy g)
    (p₄ : energy d = moment (projected N f)) :
    (∑ i : ZMod N, ‖DE f i - encode (spacing N) (transform f) (signed i)‖^2)
      + energy (f - projected N f) ≤
        64 * spacing N^2 * (energy f + moment f + energy g) := by
  let h := spacing N
  have hh : 0 < h := spacing_pos N
  have hs : h^2 ≤ 1 := by
    have hn : (16:ℝ) ≤ N := by exact_mod_cast hsize
    have he : h^2 = 2*π/N := Real.sq_sqrt (by positivity)
    rw [he, div_le_iff₀ (by linarith : 0 < (N:ℝ))]
    linarith [Real.pi_le_four]
  have hf2 : Integrable (fun x => ‖f x‖^2) := by
    apply MemLp.integrable_norm_pow (p := 2) _ (by decide)
    simpa using hf
  have hn₁ : 0 ≤ energy f := integral_nonneg (fun _ => sq_nonneg _)
  have hn₂ : 0 ≤ moment f := integral_nonneg (fun _ => sq_nonneg _)
  have hn₃ : 0 ≤ energy g := integral_nonneg (fun _ => sq_nonneg _)
  have hproj : energy (f - projected N f) ≤ h^2 * (energy g + moment f) := by
    have h₁ := reconstruction_error hh (N/2) (spacing_radius hN) hf' hfg hf2 hg hxf
    unfold energy projected moment
    rw [signed_image hN]
    refine h₁.trans ?_
    rw [mul_add]
    refine add_le_add le_rfl ?_
    rw [div_pow, div_div_eq_mul_div, div_le_iff₀ (by positivity : 0 < π^2)]
    have hπ : 1 ≤ π^2 := by nlinarith [Real.two_le_pi]
    exact (mul_comm _ _).le.trans (le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) hn₂) hπ)
  have hmo : moment (projected N f) ≤ 4 * moment f + 3 * energy f := by
    refine (projected_moment N hf hxf).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (show 3*h^2 ≤ 3 by linarith) hn₁)
  have hb := discrete_error N hN f hF hG hm hd hd2 hD
  dsimp only at hb
  simp only [energy, moment] at p₁ p₂ p₃ p₄
  rw [p₁, p₂, p₃, p₄] at hb
  have hm' := mul_le_mul_of_nonneg_left hmo (sq_nonneg h)
  have hs' := mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg h) hn₁)
  simp only [energy, moment, h] at hn₁ hn₂ hn₃ hproj hm' hs' ⊢
  linarith only [hb, hproj, hm', hs', mul_nonneg (sq_nonneg (spacing N)) hn₁,
    mul_nonneg (sq_nonneg (spacing N)) hn₂, mul_nonneg (sq_nonneg (spacing N)) hn₃]

end GridEstimate

section Occupation

variable {a : ℕ}

/-- Dyadic routing. At scale J this many slots suffice even on a coherent
superposition of occupation arrays. The input is indexed by all a² cells. -/
theorem scale_slots (u : Fin a × Fin a → ℕ) (hu : ∑ i, u i ≤ a^2) (J : ℕ)
    (hJ : 0 < J) :
    (univ.filter (fun i => J < 2*(u i + 1) ∧ u i + 1 ≤ J)).card ≤ 4*a^2 / J := by
  let t := univ.filter (fun i => J < 2*(u i + 1) ∧ u i + 1 ≤ J)
  apply (Nat.le_div_iff_mul_le hJ).2
  calc
    t.card * J = ∑ _i ∈ t, J := by simp
    _ ≤ ∑ i ∈ t, 2*(u i+1) := sum_le_sum (fun _ hi => (mem_filter.mp hi).2.1.le)
    _ ≤ ∑ i, 2*(u i+1) := sum_le_sum_of_subset (subset_univ _)
    _ = 2 * ((∑ i, u i) + a^2) := by rw [← mul_sum, sum_add_distrib]; simp [sq]
    _ ≤ _ := by omega

/-- Summed scale cost without any factor depending on the number of arrays. -/
theorem routing_cost (u : Fin a × Fin a → ℕ) (hu : ∑ i, u i ≤ a^2)
    (T : Finset ℕ) (hT : ∀ J ∈ T, 0 < J) (c : ℕ) :
    ∑ J ∈ T, (univ.filter (fun i => J < 2*(u i+1) ∧ u i+1 ≤ J)).card * J * c
      ≤ T.card * (4*a^2*c) := by
  rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
  exact sum_le_sum fun J hJ => Nat.mul_le_mul_right c
    ((Nat.le_div_iff_mul_le (hT J hJ)).mp (scale_slots u hu J (hT J hJ)))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Promote one-coordinate preparation errors to a coherent operator error.
The bound uses at most a²+1, as in E.2. -/
theorem single_coordinate (c : Fin (a^2+1) → ℂ) (hc : ∑ i, ‖c i‖^2 ≤ 1)
    (x y : Fin (a^2+1) → V) {δ : ℝ} (he : ∀ i, ‖x i - y i‖ ≤ δ) :
    ‖(∑ i, c i • x i) - ∑ i, c i • y i‖ ≤ ((a:ℝ)^2+1) * δ := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hi (i : Fin (a^2+1)) : ‖c i‖ ≤ 1 := by
    have hi2 := (single_le_sum (f := fun j => ‖c j‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans hc
    nlinarith
  calc
    _ ≤ ∑ _i : Fin (a^2+1), δ := by
      apply sum_le_sum
      intro i _
      rw [← smul_sub, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hi i)).trans (he i)
    _ = _ := by simp [nsmul_eq_mul]

end Occupation

section Modular

variable {A : Type*} [AddCommGroup A]

/-- Each modular displacement depends only on the retained control. This gives
a total permutation on all inputs, even when a control is outside the promise. -/
def shear (d : A → A) : Equiv.Perm (A × A) where
  toFun p := (p.1, p.2 + d p.1)
  invFun p := (p.1, p.2 - d p.1)
  left_inv p := by simp
  right_inv p := by simp

def threeShears (d e : A → A) : Equiv.Perm (A × A) :=
  (shear d).trans ((Equiv.prodComm A A).trans
    ((shear e).trans ((Equiv.prodComm A A).trans ((shear d).trans (Equiv.prodComm A A)))))

theorem threeShears_apply (d e : A → A) (z w : A) :
    threeShears d e (z,w) = (w + d z + d (z + e (w + d z)), z + e (w + d z)) := by
  rfl

theorem threeShears_norm [Fintype A] (d e : A → A) (f : A × A → ℂ) :
    ∑ x, ‖f ((threeShears d e).symm x)‖^2 = ∑ x, ‖f x‖^2 := by
  exact Equiv.sum_comp (threeShears d e).symm (fun x => ‖f x‖^2)

theorem rounding (x : ℝ) {h : ℝ} (hh : 0 < h) :
    |x - round (x/h) * h| ≤ h / 2 := by
  calc
    _ = |(x/h - (round (x/h) : ℝ)) * h| := by rw [sub_mul, div_mul_cancel₀ _ hh.ne']
    _ = |x/h - (round (x/h) : ℝ)| * h := by rw [abs_mul, abs_of_pos hh]
    _ ≤ (1/2) * h := mul_le_mul_of_nonneg_right (abs_sub_round _) hh.le
    _ = _ := by ring

end Modular

section Wraparound
variable {N : ℕ} [NeZero N]

/-- An integer different from its signed representative lies outside the box. -/
theorem outside_representative (hN : Even N) (z : ℤ) (hz : signed (z : ZMod N) ≠ z) :
    (N:ℝ) / 2 ≤ |(z:ℝ)| := by
  have hn : z ∉ univ.image (signed (N := N)) := by
    intro hm
    obtain ⟨i, _, rfl⟩ := mem_image.mp hm
    exact hz (by rw [signed_cast])
  rw [signed_image hN, mem_Ico] at hn
  obtain ⟨m,hm⟩ := hN
  have hd : (N:ℤ) ≤ - (2*z) ∨ (N:ℤ) ≤ 2*z := by omega
  have hr : (N:ℝ) ≤ - (2*(z:ℝ)) ∨ (N:ℝ) ≤ 2*(z:ℝ) := by exact_mod_cast hd
  rcases hr with h | h
  · linarith [neg_le_abs (z:ℝ)]
  · linarith [le_abs_self (z:ℝ)]

/-- For a modular shift, a disagreement with the full grid means *both*
the original destination and the missing source are outside the box. -/
theorem wrap_positions (hN : Even N) (i : ZMod N) (d : ℤ)
    (hn : signed i ≠ signed (i+(d:ZMod N)) - d) :
    (N:ℝ)/2 ≤ |((signed i + d:ℤ):ℝ)| ∧
    (N:ℝ)/2 ≤ |((signed (i+(d:ZMod N)) - d:ℤ):ℝ)| := by
  constructor
  · apply outside_representative hN
    rw [Int.cast_add, signed_cast]
    omega
  · apply outside_representative hN
    rw [Int.cast_sub, signed_cast, add_sub_cancel_right]
    exact hn

variable {V : Type*} [NormedAddCommGroup V]

/-- Compare modular amplitudes with the infinite-grid translate. The weighted
terms on the right count the outgoing destinations and the omitted sources.
This statement also applies to vector-valued fibers. -/
theorem wrap_energy (hN : Even N) (f : ℤ → V) (d : ℤ) :
    ((N:ℝ)/2)^2 * ∑ i : ZMod N, ‖f (signed i) - f (signed (i+(d:ZMod N)) - d)‖^2 ≤
      2 * ∑ i : ZMod N,
        (((signed i + d:ℤ):ℝ)^2 * ‖f (signed i)‖^2 +
         ((signed (i+(d:ZMod N)) - d:ℤ):ℝ)^2 * ‖f (signed (i+(d:ZMod N))-d)‖^2) := by
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases he : signed i = signed (i+(d:ZMod N)) - d
  · rw [he, sub_self, norm_zero, zero_pow (by decide), mul_zero]
    positivity
  obtain ⟨hx,hy⟩ := wrap_positions hN i d he
  have hx' := pow_le_pow_left₀ (by positivity) hx 2
  have hy' := pow_le_pow_left₀ (by positivity) hy 2
  rw [sq_abs] at hx' hy'
  let u := f (signed i)
  let v := f (signed (i+(d:ZMod N)) - d)
  have hbound : ‖u-v‖^2 ≤ 2 * (‖u‖^2 + ‖v‖^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2).trans ?_
    linarith only [sq_nonneg (‖u‖ - ‖v‖)]
  change ((N:ℝ)/2)^2 * ‖u-v‖^2 ≤ 2 *
    (((signed i+d:ℤ):ℝ)^2 * ‖u‖^2 + ((signed (i+(d:ZMod N))-d:ℤ):ℝ)^2 * ‖v‖^2)
  linarith only [mul_le_mul_of_nonneg_left hbound (sq_nonneg ((N:ℝ)/2)),
    mul_le_mul_of_nonneg_right hx' (sq_nonneg ‖u‖),
    mul_le_mul_of_nonneg_right hy' (sq_nonneg ‖v‖)]

end Wraparound

section Decoding
variable {A B C : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedAddCommGroup C] [NormedSpace ℂ A] [NormedSpace ℂ B] [NormedSpace ℂ C]

/-- A bounded bilinear product covers adjoining a pure ancilla. The comparison
vectors need only have norm at most one. -/
theorem tensor_error (P : A →ₗ[ℂ] B →ₗ[ℂ] C)
    (hp : ∀ a b, ‖P a b‖ ≤ ‖a‖ * ‖b‖)
    {x y : A} {q v : B} {δ : ℝ} (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (ha : ‖x - y‖ ≤ δ) (hb : ‖q - v‖ ≤ δ) :
    ‖P x q - P y v‖ ≤ 2 * δ := by
  have h₁ : ‖P x q - P x v‖ ≤ δ := by
    rw [← map_sub]
    exact (hp _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hb)
  have h₂ : ‖P x v - P y v‖ ≤ δ := by
    rw [← LinearMap.sub_apply, ← map_sub]
    exact (hp _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans ha)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (P x v) _).trans (by linarith)

/-- E.3. x,x' are the actual occupied arrays before and after the ideal action,
y,y' their cell-averaged counterparts. Decoding is an exact inverse unitary.
The conclusion includes the workspace because it holds in the ambient space. -/
theorem decode_five_delta (P : A →ₗ[ℂ] B →ₗ[ℂ] C)
    (hp : ∀ a b, ‖P a b‖ ≤ ‖a‖ * ‖b‖)
    (S J : C ≃ₗᵢ[ℂ] C) {x x' y y' : A} {q v : B} {δ : ℝ}
    (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (ha : ‖x - y‖ ≤ δ) (ha' : ‖x' - y'‖ ≤ δ) (hb : ‖q - v‖ ≤ δ)
    (hs : ‖S (P y v) - P y' v‖ ≤ δ)
    {ψ φ : C} (hi : J ψ = P x q) (ho : J φ = P x' q) :
    ‖J.symm (S (J ψ)) - φ‖ ≤ 5 * δ := by
  rw [← J.norm_map, map_sub, J.apply_symm_apply, hi, ho]
  have h₁ : ‖S (P x q) - S (P y v)‖ ≤ 2 * δ := by
    rw [← map_sub, S.norm_map]
    exact tensor_error P hp hx hv ha hb
  have h₂ : ‖P y' v - P x' q‖ ≤ 2 * δ := by
    rw [norm_sub_rev]
    exact tensor_error P hp hx' hv ha' hb
  apply (norm_sub_le_norm_sub_add_norm_sub _ (S (P y v)) _).trans
  linarith [norm_sub_le_norm_sub_add_norm_sub (S (P y v)) (P y' v) (P x' q)]

end Decoding

end FourierSchur.Grid

end
end
