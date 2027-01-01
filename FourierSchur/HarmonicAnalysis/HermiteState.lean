import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import FourierSchur.Foundations.ErrorBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import FourierSchur.HarmonicAnalysis.FockUnitaryFlow
import Mathlib.Analysis.ODE.ExistUnique

-- Hermite State
section

/-! # Normalized real oscillator wavefunctions for (7.3)

The pair consists of the n-th Hermite function and √n times its
predecessor. The second entry vanishes in the vacuum.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HermiteState

open scoped Real

def gaussian (x : ℝ) : ℝ := Real.pi ^ (-(1:ℝ)/4) * Real.exp (-(x^2)/2)

def state : ℕ → ℝ → ℝ × ℝ
  | 0, x => (gaussian x, 0)
  | n+1, x => ((√2 * x * (state n x).1 - (state n x).2) / √((n:ℝ)+1),
    √((n:ℝ)+1) * (state n x).1)

def wave (n : ℕ) (x : ℝ) : ℝ := (state n x).1

theorem wave_zero (x : ℝ) : wave 0 x = gaussian x := rfl

theorem derivative_zero (x : ℝ) : HasDerivAt gaussian (-x * gaussian x) x := by
  have hd : HasDerivAt (fun t : ℝ => -(t^2)/2) (-x) x := by
    convert! (((hasDerivAt_id' x).pow 2).neg.div_const 2) using 1
    ring
  unfold gaussian
  convert! hd.exp.const_mul (Real.pi ^ (-(1:ℝ)/4)) using 1
  ring

theorem predecessor (n : ℕ) (x : ℝ) :
    (state n x).2 = √(n:ℝ) * wave (n-1) x := by
  cases n with
  | zero => simp [state]
  | succ n => simp [state, wave]

theorem next (n : ℕ) (x : ℝ) :
    √((n:ℝ)+1) * wave (n+1) x = √2 * x * wave n x - √(n:ℝ) * wave (n-1) x := by
  rw [← predecessor, wave, state]
  exact mul_div_cancel₀ _ (by positivity : √((n:ℝ)+1) ≠ 0)

theorem deriv_pair (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => (state n t).1)
      (√2 * (state n x).2 - x * (state n x).1) x ∧
    HasDerivAt (fun t => (state n t).2)
      (x * (state n x).2 - √2 * n * (state n x).1) x := by
  induction n with
  | zero =>
    constructor
    · simpa [state] using derivative_zero x
    · simpa [state] using hasDerivAt_const x (0:ℝ)
  | succ n ih =>
    have hs := Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2)
    have hn := Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1+n)
    have hp : √((n:ℝ)+1) ≠ 0 := by positivity
    constructor
    · convert! ((((hasDerivAt_id' x).const_mul (√2)).mul ih.1).sub ih.2).div_const
        (√((n:ℝ)+1)) using 1
      simp only [state]
      field_simp
      ring_nf
      rw [hs, hn]
      ring
    · convert! ih.1.const_mul (√((n:ℝ)+1)) using 1
      simp only [state, Nat.cast_succ]
      field_simp
      ring_nf
      rw [hs, hn]
      ring

theorem derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (wave n) (√2 * (√(n:ℝ) * wave (n-1) x) - x * wave n x) x := by
  rw [← predecessor]
  exact (deriv_pair n x).1

theorem position_identity (n : ℕ) (x : ℝ) :
    (√2)⁻¹ * (√((n:ℝ)+1) * wave (n+1) x + √(n:ℝ) * wave (n-1) x) = x * wave n x := by
  rw [next, sub_add_cancel, mul_assoc, inv_mul_cancel_left₀ (by positivity : √2 ≠ 0)]

theorem momentum_identity (n : ℕ) (x : ℝ) :
    -((√2)⁻¹ * (√((n:ℝ)+1) * wave (n+1) x - √(n:ℝ) * wave (n-1) x)) =
      √2 * (√(n:ℝ) * wave (n-1) x) - x * wave n x := by
  rw [next]
  have hs := Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2)
  have hp : √2 ≠ 0 := by positivity
  field_simp
  ring_nf
  rw [hs]
  ring

end FourierSchur.HermiteState

end
end

-- Pulse Coordinate Cut
section

/-! # Analysis projectors for a coordinate norm promise
These projectors only enter the estimates, never the pulse circuit.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PulseCoordinate
open MeasureTheory
open scoped Classical InnerProductSpace
variable {X H : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : Set X}

def piece (h : MeasurableSet S) (v : Lp H 2 μ) : Lp H 2 μ :=
  ((Lp.memLp v).indicator h).toLp _

omit [InnerProductSpace ℂ H] in
theorem piece_ae (h : MeasurableSet S) (v : Lp H 2 μ) :
    ⇑(piece h v) =ᵐ[μ] S.indicator (⇑v) :=
  ((Lp.memLp v).indicator h).coeFn_toLp

omit [InnerProductSpace ℂ H] in
theorem norm_piece (h : MeasurableSet S) (v : Lp H 2 μ) :
    ‖piece h v‖ ≤ ‖v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [piece_ae h v] with x hx
  rw [hx]
  by_cases hs : x ∈ S <;> simp [hs]

def cutMap (h : MeasurableSet S) : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  LinearMap.mkContinuous
    ({ toFun := piece h
       map_add' := by
         intro v w
         apply Lp.ext
         filter_upwards [piece_ae h (v+w),piece_ae h v,piece_ae h w,
           Lp.coeFn_add v w,Lp.coeFn_add (piece h v) (piece h w)] with x ht hv hw ha hb
         rw [ht,hb,Pi.add_apply,hv,hw]
         by_cases hx : x ∈ S
         · simp only [Set.indicator_of_mem hx,ha,Pi.add_apply]
         · simp only [Set.indicator_of_notMem hx,add_zero]
       map_smul' := by
         intro z v
         apply Lp.ext
         filter_upwards [piece_ae h (z • v),piece_ae h v,Lp.coeFn_smul z v,
           Lp.coeFn_smul z (piece h v)] with x ht hv ha hb
         rw [RingHom.id_apply,ht,hb,Pi.smul_apply,hv]
         by_cases hx : x ∈ S <;> simp [hx,ha]
     } : Lp H 2 μ →ₗ[ℂ] Lp H 2 μ)
    1 (fun v => by rw [one_mul]; exact norm_piece h v)

theorem cut_ae (h : MeasurableSet S) (v : Lp H 2 μ) :
    ⇑(cutMap h v) =ᵐ[μ] S.indicator (⇑v) := piece_ae h v

theorem cut_twice (h : MeasurableSet S) (v : Lp H 2 μ) :
    cutMap h (cutMap h v) = cutMap h v := by
  apply Lp.ext
  filter_upwards [cut_ae h (cutMap h v),cut_ae h v] with x he hv
  rw [he]
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx,hv,Set.indicator_of_notMem hx]

theorem cut_self (h : MeasurableSet S) (v w : Lp H 2 μ) :
    ⟪cutMap h v,w⟫_ℂ = ⟪v,cutMap h w⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cut_ae h v,cut_ae h w] with x hv hw
  rw [hv,hw]
  by_cases hx : x ∈ S <;> simp [hx]

theorem cut_split (h : MeasurableSet S) (v : Lp H 2 μ) :
    cutMap h v + cutMap h.compl v = v := by
  apply Lp.ext
  filter_upwards [cut_ae h v,cut_ae h.compl v,
    Lp.coeFn_add (cutMap h v) (cutMap h.compl v)] with x hv hw ha
  rw [ha,Pi.add_apply,hv,hw]
  by_cases hx : x ∈ S <;> simp [hx]

theorem cut_markov (h : MeasurableSet S) (v w : Lp H 2 μ) {m : ℝ} (hm : 0 ≤ m)
    (hle : ∀ᵐ x ∂μ, x ∈ S → m * ‖v x‖ ≤ ‖w x‖) :
    m * ‖cutMap h v‖ ≤ ‖w‖ := by
  rw [← Real.norm_of_nonneg hm,← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cut_ae h v,Lp.coeFn_smul m (cutMap h v),hle] with x hv hs he
  rw [hs,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hm,hv]
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    exact he hx
  · simp [hx]

end FourierSchur.PulseCoordinate

end
end

-- Pulse Coordinate Spectral
section

/-! # The spectral inequality in Appendix H.1
The norm is the operator norm on Euclidean space, including when the
multiplicity or the number of groups varies.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PulseCoordinate
open Matrix Finset
open scoped Matrix.Norms.L2Operator Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem diagonal_even (d : ι → ℝ) {L : ℕ} (hL : 0 < L) :
    ‖diagonal (fun i => (d i : ℂ))‖ ^ (2*L) ≤
    ‖((diagonal (fun i => (d i : ℂ))) ^ (2*L)).trace‖ := by
  rw [l2_opNorm_diagonal,diagonal_pow,trace_diagonal]
  let z : ι → ℂ := fun i => (d i : ℂ)
  have he : (∑ i, z i ^ (2*L)) = ((∑ i, |d i|^(2*L) : ℝ) : ℂ) := by
    push_cast
    apply sum_congr rfl
    intro i _
    change (d i : ℂ)^(2*L) = _
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,Even.pow_abs (even_two_mul L)]
  change ‖z‖ ^ (2*L) ≤ ‖∑ i, z i ^ (2*L)‖
  rw [he,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rcases isEmpty_or_nonempty ι with h|h
  · have hz : z = 0 := Subsingleton.elim _ _
    rw [hz,norm_zero,zero_pow (by omega)]
    positivity
  obtain ⟨i,hi,hm⟩ := exists_max_image univ (fun i => ‖z i‖) univ_nonempty
  have hn : ‖z‖ ≤ ‖z i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hm j (mem_univ _)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn (2*L)
  simp only [z,Complex.norm_real,Real.norm_eq_abs] at hs
  exact hs.trans (single_le_sum (f:=fun j => |d j|^(2*L)) (fun j _ => by positivity) hi)

theorem hermitian_even {Z : Matrix ι ι ℂ} (hz : Z.IsHermitian) {L : ℕ} (hL : 0 < L) :
    ‖Z‖ ^ (2*L) ≤ ‖(Z ^ (2*L)).trace‖ := by
  let U := hz.eigenvectorUnitary
  let D := diagonal (fun i => (hz.eigenvalues i : ℂ))
  have h : Z = Unitary.conjStarAlgAut ℂ _ U D := hz.spectral_theorem
  rw [h,← map_pow]
  have he (A : Matrix ι ι ℂ) :
      (Unitary.conjStarAlgAut ℂ _ U A).trace = A.trace := by
    rw [Unitary.conjStarAlgAut_apply,trace_mul_comm,← Matrix.mul_assoc]
    simp
  rw [he]
  simp only [Unitary.conjStarAlgAut_apply,← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
  exact diagonal_even hz.eigenvalues hL

end FourierSchur.PulseCoordinate

end
end

-- Schwartz Bounds Tensor
section

/-! A finite product of independent one-dimensional Schwartz functions
belongs to the joint Schwartz space, with the supremum norm on coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.SchwartzBounds
open Finset SchwartzMap
open scoped ContDiff Classical
variable {I : Type} [Fintype I]

theorem weight_domination (x : I → ℝ) (k : ℕ) :
    ‖x‖ ^ k ≤ ∏ i, (max 1 ‖x i‖) ^ k := by
  rw [prod_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  refine (pi_norm_le_iff_of_nonneg (prod_nonneg (fun i _ => le_max_of_le_left zero_le_one))).mpr ?_
  intro i
  rw [← mul_prod_erase _ _ (mem_univ i)]
  exact (le_max_right _ _).trans (le_mul_of_one_le_right (le_max_of_le_left zero_le_one)
    (one_le_prod (fun _ _ => le_max_left _ _)))

def pick (i : I) : (I → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

def factorBound (k n : ℕ) (f : SchwartzMap ℝ ℂ) :=
  max (SchwartzMap.seminorm ℝ 0 n f) (SchwartzMap.seminorm ℝ k n f)

theorem factor_bound (k n : ℕ) (f : SchwartzMap ℝ ℂ) (i : I) (x : I → ℝ) :
    max 1 ‖x i‖ ^ k * ‖iteratedFDeriv ℝ n (f ∘ pick i) x‖ ≤ factorBound k n f := by
  have hp : ‖pick i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun u => by rw [one_mul]; exact norm_le_pi_norm u i
  have ht : ‖iteratedFDeriv ℝ n (f ∘ pick i) x‖ ≤ ‖iteratedFDeriv ℝ n f (x i)‖ := by
    rw [(pick i).iteratedFDeriv_comp_right (f.smooth ⊤) x (i:=n) (mod_cast le_top)]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    simp only [prod_const,card_univ,Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hp)
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  rcases le_total 1 ‖x i‖ with hi | hi
  · rw [max_eq_right hi]
    exact (f.le_seminorm ℝ k n (x i)).trans (le_max_right _ _)
  · rw [max_eq_left hi,one_pow,one_mul]
    exact (f.norm_iteratedFDeriv_le_seminorm ℝ n (x i)).trans (le_max_left _ _)

theorem product_bound (f : I → SchwartzMap ℝ ℂ) (k n : ℕ) :
    ∃ C : ℝ, ∀ x : I → ℝ,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y : I → ℝ => ∏ i, f i (y i)) x‖ ≤ C := by
  let F (i : I) := f i ∘ pick i
  have hF (i : I) (_ : i ∈ univ) : ContDiff ℝ ∞ (F i) := (f i).smooth'.comp (pick i).contDiff
  refine ⟨∑ p ∈ (univ : Finset I).sym n, ((p : Multiset I).countPerms : ℝ) *
    ∏ j, factorBound k ((p : Multiset I).count j) (f j),fun x => ?_⟩
  have h := norm_iteratedFDeriv_prod_le hF (n:=n) (x:=x) (mod_cast le_top)
  refine (mul_le_mul (weight_domination x k) h (norm_nonneg _) (prod_nonneg fun i _ => by positivity)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  rw [mul_left_comm,← prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact prod_le_prod (fun _ _ => by positivity) (fun i _ => factor_bound k _ (f i) i x)

def tensor (f : I → SchwartzMap ℝ ℂ) : SchwartzMap (I → ℝ) ℂ where
  toFun x := ∏ i, f i (x i)
  smooth' := contDiff_prod (f:=fun i => f i ∘ pick i)
    fun i _ => (f i).smooth'.comp (pick i).contDiff
  decay' := product_bound f

theorem tensor_eval (f : I → SchwartzMap ℝ ℂ) (x : I → ℝ) :
    tensor f x = ∏ i, f i (x i) := rfl

end FourierSchur.SchwartzBounds

end
end

-- Schwartz Bounds Tube
section

/-! Uniform control of the exponential near every generator of a group
of isometries. We pass to the interaction picture before using Gronwall. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SchwartzBounds
open NormedSpace Set
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def BoundedOrbit (x : A) : Prop := ∀ t : ℝ, ‖exp (t • x)‖ ≤ 1

theorem interaction_bound {x : A} (hx : BoundedOrbit x) (y : A) :
    ‖exp y‖ ≤ Real.exp ‖y - x‖ := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  let f := fun t : ℝ => exp (t • (-x)) * exp (t • y)
  let g := fun t : ℝ => exp (t • (-x)) * (y - x) * exp (t • y)
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have he : g t = (exp (t • (-x)) * (-x)) * exp (t • y) +
        exp (t • (-x)) * (y * exp (t • y)) := by
      simp only [g,mul_add,add_mul,mul_neg,neg_mul,mul_assoc,sub_eq_neg_add]
    rw [he]
    exact (hasDerivAt_exp_smul_const (-x) t).mul (hasDerivAt_exp_smul_const' y t)
  have hh (t : ℝ) : ‖exp (t • y)‖ ≤ ‖f t‖ := by
    have he : exp (t • x) * f t = exp (t • y) := by
      unfold f
      rw [← mul_assoc,smul_neg,
        ← exp_add_of_commute (Commute.refl (t • x)).neg_right,add_neg_cancel,exp_zero,one_mul]
    exact he ▸ (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg (f t)) (hx t))
  have hb (t : ℝ) (_ : t ∈ Ico (0:ℝ) 1) : ‖g t‖ ≤ ‖y - x‖ * ‖f t‖ + 0 := by
    rw [add_zero]
    have hp : ‖exp (t • (-x))‖ ≤ 1 := by simpa only [smul_neg,neg_smul] using hx (-t)
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hp))
      (hh t) (norm_nonneg _) (norm_nonneg _))
  have hi : ‖f 0‖ ≤ 1 := by simpa only [f,zero_smul,exp_zero,one_mul] using hx 0
  have ht := norm_le_gronwallBound_of_norm_deriv_right_le
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
    (fun t _ => (hd t).hasDerivWithinAt) hi hb 1 ⟨zero_le_one,le_rfl⟩
  simpa only [one_smul,gronwallBound_ε0,sub_zero,one_mul,mul_one] using (hh 1).trans ht

end FourierSchur.SchwartzBounds

end
end

-- Schwartz Bounds Fourier Transform
section

/-! Angular Fourier transform on the coordinate Schwartz space. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace FourierSchur.SchwartzBounds
open SchwartzMap FourierTransform MeasureTheory WithLp
open scoped Real
variable (A : Type) [Fintype A] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def cartesian : EuclideanSpace ℝ A ≃L[ℝ] (A → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)

def frequency : (A → ℝ) ≃L[ℝ] EuclideanSpace ℝ A where
  toFun x := toLp 2 ((2*π)⁻¹ • x)
  invFun y := (2*π) • ofLp y
  left_inv x := smul_inv_smul₀ (by positivity : 2*π ≠ 0) x
  right_inv y := by
    change toLp 2 ((2*π)⁻¹ • ((2*π) • ofLp y)) = y
    rw [inv_smul_smul₀ (by positivity : 2*π ≠ 0)]
  map_add' x y := by rw [smul_add]; rfl
  map_smul' c x := by rw [smul_comm]; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def pull :
    𝓢(A → ℝ, V) ≃L[ℂ] 𝓢(EuclideanSpace ℝ A, V) where
  toFun := compCLMOfContinuousLinearEquiv ℂ (cartesian A)
  invFun := compCLMOfContinuousLinearEquiv ℂ (cartesian A).symm
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv f := by ext x; rfl
  right_inv f := by ext x; rfl
  continuous_toFun := (compCLMOfContinuousLinearEquiv ℂ _).continuous
  continuous_invFun := (compCLMOfContinuousLinearEquiv ℂ _).continuous

def normalize :
    𝓢(EuclideanSpace ℝ A, V) ≃L[ℂ] 𝓢(A → ℝ, V) where
  toFun f := ((√(2*π))⁻¹ ^ Fintype.card A) • compCLMOfContinuousLinearEquiv ℂ (frequency A) f
  invFun f := (√(2*π) ^ Fintype.card A) • compCLMOfContinuousLinearEquiv ℂ (frequency A).symm f
  map_add' f g := by rw [map_add,smul_add]
  map_smul' c f := by rw [map_smul,smul_comm]; rfl
  left_inv f := by
    ext x
    change (√(2*π) ^ Fintype.card A) • ((√(2*π))⁻¹ ^ Fintype.card A •
      f (frequency A ((frequency A).symm x))) = f x
    rw [ContinuousLinearEquiv.apply_symm_apply,inv_pow,smul_inv_smul₀ (by positivity)]
  right_inv f := by
    ext x
    change (√(2*π))⁻¹ ^ Fintype.card A • (√(2*π) ^ Fintype.card A •
      f ((frequency A).symm (frequency A x))) = f x
    rw [ContinuousLinearEquiv.symm_apply_apply,inv_pow,inv_smul_smul₀ (by positivity)]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable [CompleteSpace V]

def transform : 𝓢(A → ℝ, V) ≃L[ℂ] 𝓢(A → ℝ, V) :=
  ((pull A V).trans (fourierCLE ℂ 𝓢(EuclideanSpace ℝ A, V))).trans (normalize A V)

theorem transform_apply (f : 𝓢(A → ℝ, V)) (u : A → ℝ) :
    transform A V f u = (√(2*π))⁻¹ ^ Fintype.card A •
      (𝓕 (pull A V f)) (frequency A u) := rfl

end FourierSchur.SchwartzBounds

end
end

-- Schwartz Bounds Fourier Lp
section

/-! The Hilbert-space Fourier transform and its ordinary integral coincide for
integrable representatives. Almost-everywhere identities with a frequency
change pass to simultaneous L² limits. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.SchwartzBounds
open FourierTransform MeasureTheory SchwartzMap Filter
open scoped Topology ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem lp_integral (g : Lp V 2 (volume : Measure E)) (f : E → V)
    (hf : Integrable f) (hg : ⇑g =ᵐ[volume] f) :
    (𝓕 g : Lp V 2 (volume : Measure E)) =ᵐ[volume] (𝓕 f : E → V) := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact hc.locallyIntegrable
  intro φ hφ hs
  have h₁ : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hs.comp_left rfl
  have h₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  let ψ := h₁.toSchwartzMap h₂
  have hψ (x : E) : ψ x = (φ x : ℂ) := rfl
  have hswap : (∫ x, 𝓕 ψ x • f x) = ∫ x, ψ x • 𝓕 f x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
      Real.continuous_fourierChar continuous_inner ψ.integrable hf
  calc
    _ = Lp.toTemperedDistribution (𝓕 g) ψ := by
      rw [Lp.toTemperedDistribution_apply]
      simp only [hψ, Complex.coe_smul]
    _ = Lp.toTemperedDistribution g (𝓕 ψ) := by
      rw [← Lp.fourier_toTemperedDistribution_eq]
      rfl
    _ = ∫ x, 𝓕 ψ x • f x := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx]
    _ = _ := by rw [hswap]; simp only [hψ,Complex.coe_smul]

section Limit
variable {B C : Type} [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure B} {ν : Measure C}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem closed_ae {X : Type} [MetricSpace X]
    (T : X → Lp W 2 μ) (U : X → Lp W 2 ν)
    (hT : Continuous T) (hU : Continuous U)
    {s : B → C} (hs : Measure.QuasiMeasurePreserving s μ ν) (a : ℝ) :
    IsClosed {x | ∀ᵐ y ∂μ, T x y = a • U x (s y)} := by
  apply IsSeqClosed.isClosed
  intro z x hz hx
  have ht : Tendsto (T ∘ z) atTop (𝓝 (T x)) := (hT.tendsto x).comp hx
  obtain ⟨p,hp,htp⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hu : Tendsto (U ∘ z ∘ p) atTop (𝓝 (U x)) :=
    (hU.tendsto x).comp (hx.comp hp.tendsto_atTop)
  obtain ⟨q,hq,huq⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have he : ∀ᵐ y ∂μ, ∀ i, T (z i) y = a • U (z i) (s y) :=
    ae_all_iff.mpr hz
  change ∀ᵐ y ∂μ, T x y = a • U x (s y)
  filter_upwards [he,htp,hs.ae huq] with y hy ht' hu'
  have hv : Tendsto (fun i => T (z (p (q i))) y) atTop (𝓝 (T x y)) :=
    ht'.comp hq.tendsto_atTop
  simp_rw [hy] at hv
  exact tendsto_nhds_unique hv (tendsto_const_nhds.smul hu')

end Limit
end FourierSchur.SchwartzBounds

end
end

-- Grid Fourier
section

/-! Appendix E.1. Integration, the L² extension and the finite grid error.
The piecewise constant reconstruction need not be Schwartz. We compare its
ordinary Fourier integral to the L² Fourier transform by testing against
smooth functions of compact support. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open MeasureTheory FourierTransform SchwartzMap Real
open scoped RealInnerProductSpace ContDiff
namespace FourierSchur.GridFourier

open FourierSchur.Grid

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] {f g : ℝ → V}

omit [CompleteSpace V] in
theorem cycles_continuous (hf : Integrable f) : Continuous (𝓕 f) := by
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

theorem fourier_test (g : 𝓢(ℝ, ℂ)) (hf : Integrable f) :
    (∫ x, g x • 𝓕 f x) = ∫ x, 𝓕 g x • f x := by
  symm
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner g.integrable hf

/-- The L² Fourier transform of any integrable L² function has the ordinary
Fourier integral as a representative. No smoothness is needed. -/
theorem cycles_ae (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    (𝓕 (hf₂.toLp f) : Lp V 2 (volume : Measure ℝ)) =ᵐ[volume] (𝓕 f : ℝ → V) := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact (cycles_continuous hf).locallyIntegrable
  intro φ hφ hc
  have h₁ : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  have h₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  let ψ := h₁.toSchwartzMap h₂
  have hψ (x : ℝ) : ψ x = (φ x : ℂ) := rfl
  calc
    _ = Lp.toTemperedDistribution (𝓕 (hf₂.toLp f)) ψ := by
      rw [Lp.toTemperedDistribution_apply]
      simp only [hψ, Complex.coe_smul]
    _ = Lp.toTemperedDistribution (hf₂.toLp f) (𝓕 ψ) := by
      rw [← Lp.fourier_toTemperedDistribution_eq]
      rfl
    _ = ∫ x, 𝓕 ψ x • f x := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp] with x hx
      rw [hx]
    _ = _ := by
      rw [← fourier_test ψ hf]
      simp only [hψ, Complex.coe_smul]

omit [CompleteSpace V] in
theorem lp_energy (u : Lp V 2 (volume : Measure ℝ)) : energy (u : ℝ → V) = ‖u‖^2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal]
  rfl

omit [InnerProductSpace ℂ V] [CompleteSpace V] in
theorem energy_ae (he : f =ᵐ[volume] g) : energy f = energy g := by
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

theorem cycles_memLp (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    MemLp (𝓕 f) 2 volume :=
  (memLp_congr_ae (cycles_ae hf hf₂)).mp (Lp.memLp _)

theorem cycles_energy (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    energy (𝓕 f) = energy f := by
  rw [← energy_ae (cycles_ae hf hf₂), lp_energy, Lp.norm_fourier_eq,
    ← lp_energy, energy_ae hf₂.coeFn_toLp]

omit [CompleteSpace V] in
/-- Conversion between cycles and the paper's angular frequency. -/
theorem transform_value (f : ℝ → V) (ξ : ℝ) :
    transform f ξ = (√(2*π))⁻¹ • 𝓕 f (ξ / (2*π)) := by
  rw [transform, ← Complex.ofReal_inv, Complex.coe_smul,
    Real.fourier_real_eq_integral_exp_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  congr 2
  push_cast
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

omit [CompleteSpace V] in
theorem transform_continuous (hf : Integrable f) : Continuous (transform f) := by
  simp_rw [show transform f = fun ξ => (√(2*π))⁻¹ • 𝓕 f (ξ/(2*π)) from funext (transform_value f)]
  exact continuous_const.smul ((cycles_continuous hf).comp (continuous_id.div_const (2*π)))

theorem transform_memLp (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    MemLp (transform f) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (transform_continuous hf).aestronglyMeasurable).mpr
  have h := (memLp_two_iff_integrable_sq_norm
    (cycles_continuous hf).aestronglyMeasurable).mp (cycles_memLp hf hf₂)
  simp_rw [transform_value, norm_smul, mul_pow]
  exact (h.comp_div (by positivity : 2*π ≠ 0)).const_mul _

/-- Angular Plancherel, including the discontinuous grid representative. -/
theorem transform_energy (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    energy (transform f) = energy f := by
  rw [← cycles_energy hf hf₂]
  unfold energy
  simp_rw [transform_value, norm_smul, mul_pow]
  rw [integral_const_mul, Measure.integral_comp_div (fun x => ‖𝓕 f x‖^2) (2*π),
    smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity),
    inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel_left₀ (by positivity)]

omit [CompleteSpace V] in
theorem transform_sub (hf : Integrable f) (hg : Integrable g) :
    transform (f-g) = transform f - transform g := by
  funext ξ
  have hs (x : ℝ) : 𝓕 (f-g) x = 𝓕 f x - 𝓕 g x := by
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_sub]
    · simp only [Pi.sub_apply, smul_sub]
    · exact (Real.fourierIntegral_convergent_iff _).mpr hf
    · exact (Real.fourierIntegral_convergent_iff _).mpr hg
  simp only [Pi.sub_apply, transform_value, hs, smul_sub]

theorem transform_diff_energy (hf : Integrable f) (hf₂ : MemLp f 2 volume)
    (hg : Integrable g) (hg₂ : MemLp g 2 volume) :
    energy (transform g - transform f) = energy (f-g) := by
  rw [← transform_sub hg hf, transform_energy (hg.sub hf) (hg₂.sub hf₂)]
  unfold energy
  simp only [Pi.sub_apply, norm_sub_rev (g _) (f _)]

def weighted (f : ℝ → V) : ℝ → V := fun x => x • f x

omit [CompleteSpace V] in
/-- Differentiation in angular frequency for a possibly discontinuous input. -/
theorem transform_derivative (hf : Integrable f) (hw : Integrable (weighted f)) (ξ : ℝ) :
    HasDerivAt (transform f) ((-Complex.I) • transform (weighted f) ξ) ξ := by
  have he : (fun x : ℝ => (-2 * (π:ℂ) * Complex.I * x) • f x) =
      (-2 * (π:ℂ) * Complex.I) • weighted f := by
    funext x
    rw [Pi.smul_apply, weighted, mul_smul, Complex.coe_smul]
  have hg := Real.hasDerivAt_fourier hf hw (ξ / (2*π))
  have hmul (z : ℂ) : 𝓕 (z • weighted f) = z • 𝓕 (weighted f) :=
    VectorFourier.fourierIntegral_const_smul _ _ _ _ _
  rw [he, hmul] at hg
  have ha := (HasDerivAt.scomp ξ hg ((hasDerivAt_id' ξ).div_const (2*π))).const_smul
    (√(2*π))⁻¹
  rw [show transform f = fun x => (√(2*π))⁻¹ • 𝓕 f (x/(2*π)) from funext (transform_value f),
    transform_value]
  have heq : ((√(2*π))⁻¹ • ((1 / (2*π)) • ((-2 * (π:ℂ) * Complex.I) •
    𝓕 (weighted f) (ξ / (2*π))))) =
    (-Complex.I) • ((√(2*π))⁻¹ • 𝓕 (weighted f) (ξ / (2*π))) := by
    rw [← Complex.coe_smul (1 / (2*π)), smul_smul, smul_comm (√(2*π))⁻¹]
    have h : ((↑(1 / (2*π) : ℝ) : ℂ) * (-2 * π * Complex.I)) = -Complex.I := by
      have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
    rw [h]
  rw [← heq]
  exact ha

theorem schwartz_agrees (f : 𝓢(ℝ, V)) :
    transform f = ⇑(Errors.radianFourier V f) := by
  funext x
  rw [transform_value, Errors.radian_value]

theorem schwartz_unitary (f : 𝓢(ℝ, V)) :
    (Errors.radianUnitary V (f.toLp 2)) =ᵐ[volume] transform f := by
  rw [Errors.radianUnitary_eq, schwartz_agrees]
  exact SchwartzMap.coeFn_toLp _ _ _

theorem schwartz_moment (f : 𝓢(ℝ, V)) :
    moment (transform f) = energy (derivCLM ℂ V f) := by
  let D := derivCLM ℂ V f
  rw [← transform_energy (f := D) D.integrable (D.memLp 2), schwartz_agrees, schwartz_agrees]
  unfold moment energy D
  simp_rw [Errors.radian_of_derivative, norm_smul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real]

omit [InnerProductSpace ℂ V] [CompleteSpace V] in
theorem cell_regular (p : ℝ → V) (hp : Continuous p) (h : ℝ) (j : ℤ) :
    Integrable ((cell h j).indicator p) ∧ MemLp ((cell h j).indicator p) 2 volume := by
  have hm : MeasurableSet (cell h j) := measurableSet_Ioc
  rw [integrable_indicator_iff hm, memLp_indicator_iff_restrict hm,
    memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable]
  exact ⟨hp.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self,
    (hp.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self⟩

omit [CompleteSpace V] in
theorem projection_regular (N : ℕ) [NeZero N] (f : ℝ → V) :
    Integrable (projected N f) ∧ MemLp (projected N f) 2 volume ∧
    Integrable (weighted (projected N f)) ∧ MemLp (weighted (projected N f)) 2 volume := by
  let h := spacing N
  let t := Finset.univ.image (signed (N := N))
  let p := fun j : ℤ => (cell h j).indicator (fun _ => average h f j)
  let q := fun j : ℤ => (cell h j).indicator (fun x : ℝ => x • average h f j)
  have hp (i : ℤ) : Integrable (p i) ∧ MemLp (p i) 2 volume :=
    cell_regular _ continuous_const _ _
  have hq (i : ℤ) : Integrable (q i) ∧ MemLp (q i) 2 volume :=
    cell_regular _ (continuous_id.smul continuous_const) _ _
  have he : weighted (projected N f) = fun x => ∑ j ∈ t, q j x := by
    funext x
    change x • (∑ j ∈ t, p j x) = _
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : x ∈ cell h i
    · simp only [p, q, Set.indicator_of_mem hx]
    · simp only [p, q, Set.indicator_of_notMem hx, smul_zero]
  rw [he]
  exact ⟨integrable_finsetSum t (f := p) (fun i _ => (hp i).1),
    memLp_finsetSum t (f := p) (fun i _ => (hp i).2),
    integrable_finsetSum t (f := q) (fun i _ => (hq i).1),
    memLp_finsetSum t (f := q) (fun i _ => (hq i).2)⟩

omit [InnerProductSpace ℂ V] [CompleteSpace V] in
theorem square_integrable (hf : MemLp f 2 volume) : Integrable (fun x => ‖f x‖^2) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

/-- The two approximation terms of (E.1), with an explicit numerical constant
and no analytic side conditions. -/
theorem schwartz_squared (N : ℕ) [NeZero N] (hN : Even N) (hsize : 16 ≤ N)
    (f : 𝓢(ℝ, V)) :
    (∑ i : ZMod N, ‖DE f i - encode (spacing N) (transform f) (signed i)‖^2)
      + energy (⇑f - projected N f) ≤
        64 * spacing N^2 * (energy f + moment f + energy (derivCLM ℂ V f)) := by
  let g := projected N f
  let d := fun x => (-Complex.I) • transform (weighted g) x
  obtain ⟨hg,hg₂,hw,hw₂⟩ := projection_regular N f
  have hF : MemLp (transform f) 2 volume := transform_memLp f.integrable (f.memLp 2)
  have hG : MemLp (transform g) 2 volume := transform_memLp hg hg₂
  have hmf : Integrable (fun x => ‖x • f x‖^2) := by
    have h := square_integrable ((Errors.coordinate f).memLp 2)
    simpa only [Errors.coordinate_apply] using h
  have hm : Integrable (fun x => ‖x • transform f x‖^2) := by
    rw [schwartz_agrees]
    have h := square_integrable ((Errors.coordinate (Errors.radianFourier V f)).memLp 2)
    simpa only [Errors.coordinate_apply] using h
  have hd : Continuous d := continuous_const.smul (transform_continuous hw)
  have hdn (x : ℝ) : ‖d x‖ = ‖transform (weighted g) x‖ := by
    simp [d, norm_smul]
  have hd₂ : Integrable (fun x => ‖d x‖^2) := by
    simp_rw [hdn]
    exact square_integrable (transform_memLp hw hw₂)
  have he : energy d = moment g := by
    unfold energy
    simp_rw [hdn]
    exact transform_energy hw hw₂
  exact finite_grid_estimate N hN hsize (f.memLp 2) (derivCLM ℂ V f).continuous
    (fun x => (f.differentiable x).hasDerivAt) (square_integrable ((derivCLM ℂ V f).memLp 2))
    hmf hF hG hm hd hd₂ (transform_derivative hg hw)
    (transform_energy f.integrable (f.memLp 2))
    (transform_diff_energy f.integrable (f.memLp 2) hg hg₂)
    (schwartz_moment f) he

theorem energy_schwartz (f : 𝓢(ℝ, V)) : energy f = ‖f.toLp 2‖^2 :=
  (energy_ae (f.coeFn_toLp 2 volume).symm).trans (lp_energy _)

theorem schwartz_error (N : ℕ) [NeZero N] (hN : Even N) (hsize : 16 ≤ N)
    (f : 𝓢(ℝ, V)) :
    √(∑ i : ZMod N, ‖DE f i - encode (spacing N) (transform f) (signed i)‖^2)
      + √(energy (⇑f - projected N f)) ≤
      12 * spacing N * (‖f.toLp 2‖ + ‖(Errors.coordinate f).toLp 2‖ +
        ‖(derivCLM ℂ V f).toLp 2‖) := by
  have h := schwartz_squared N hN hsize f
  have hm : moment f = energy (Errors.coordinate f) := by
    unfold moment energy
    simp only [Errors.coordinate_apply]
  rw [hm, energy_schwartz, energy_schwartz, energy_schwartz] at h
  have aux (a b x y z r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hr : 0 ≤ r)
      (he : a + b ≤ 64 * r^2 * (x^2 + y^2 + z^2)) :
      √a + √b ≤ 12*r*(x+y+z) := by
    apply le_of_sq_le_sq _ (by positivity)
    have hs : (√a + √b)^2 ≤ 2*(a+b) := by
      nlinarith [sq_nonneg (√a-√b), Real.sq_sqrt ha, Real.sq_sqrt hb]
    have ht : 128*(x^2+y^2+z^2) ≤ 144*(x+y+z)^2 := by nlinarith
    linarith only [hs, he, mul_le_mul_of_nonneg_left ht (sq_nonneg r)]
  exact aux _ _ _ _ _ _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (integral_nonneg (fun _ => sq_nonneg _)) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (spacing_pos N).le h

end FourierSchur.GridFourier

end
end

-- Hermite Integral
section

/-!
# Orthogonality of the coordinate states of (7.3)

All polynomial moments of each product are integrable. Integration by
parts on the whole real line then identifies the raising and lowering
matrix elements, including the vacuum boundary.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HermiteIntegral
open FourierSchur.HermiteState MeasureTheory
open scoped Real

theorem vacuum_density (x : ℝ) :
    wave 0 x * wave 0 x = (√π)⁻¹ * Real.exp (-1 * x ^ 2) := by
  simp only [wave_zero, gaussian]
  rw [mul_mul_mul_comm, ← Real.rpow_add Real.pi_pos, ← Real.exp_add,
    show -(1:ℝ)/4 + -1/4 = -(1/2) by ring, Real.rpow_neg Real.pi_pos.le,
    ← Real.sqrt_eq_rpow, show -(x^2)/2 + -(x^2)/2 = -1 * x^2 by ring]

theorem vacuum_moments (k : ℕ) :
    Integrable (fun x : ℝ => x^k * wave 0 x * wave 0 x) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
    (show (-1:ℝ) < (k:ℝ) from neg_lt_zero.mpr one_pos |>.trans_le (by positivity))
  simp only [Real.rpow_natCast] at h
  refine (h.const_mul (√π)⁻¹).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [mul_assoc, vacuum_density]
  ring

theorem vacuum_inner : (∫ x, wave 0 x * wave 0 x) = 1 := by
  simp_rw [vacuum_density]
  rw [integral_const_mul, integral_gaussian, div_one, inv_mul_cancel₀ (by positivity)]

theorem raise_moments (f : ℝ → ℝ)
    (h : ∀ k : ℕ, Integrable (fun x : ℝ => x^k * wave 0 x * f x))
    (n k : ℕ) : Integrable (fun x : ℝ => x^k * wave n x * f x) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    cases n with
    | zero => exact h k
    | succ n =>
      have g := ((ih n (by omega) (k+1)).const_mul (√2)).sub
        ((ih (n-1) (by omega) k).const_mul (√(n:ℝ)))
      refine (g.div_const (√((n:ℝ)+1))).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply]
      apply (div_eq_iff (by positivity : √((n:ℝ)+1) ≠ 0)).mpr
      calc
        _ = x^k * (√2 * x * wave n x - √(n:ℝ) * wave (n-1) x) * f x := by ring
        _ = _ := by rw [← HermiteState.next]; ring

theorem integrable_moments (n m k : ℕ) :
    Integrable (fun x : ℝ => x^k * wave n x * wave m x) := by
  refine raise_moments _ (fun d => ?_) n k
  simpa only [mul_right_comm ( _ ^ d) (wave m _)] using raise_moments _ vacuum_moments m d

theorem integrable_wave (n m : ℕ) :
    Integrable (fun x => wave n x * wave m x) := by
  simpa using integrable_moments n m 0

def slope (n : ℕ) (x : ℝ) : ℝ := √2 * (√(n:ℝ) * wave (n-1) x) - x * wave n x

theorem slope_integrable (n m : ℕ) : Integrable (slope n * wave m) := by
  have h : Integrable (fun x => x * wave n x * wave m x) := by
    simpa using integrable_moments n m 1
  refine (((integrable_wave (n-1) m).const_mul (√2 * √(n:ℝ))).sub h).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.mul_apply, Pi.sub_apply, slope]
  ring

theorem product_slope (n m : ℕ) (x : ℝ) :
    slope n x * wave m x + wave n x * slope m x =
    √2 * (√(m:ℝ) * (wave n x * wave (m-1) x) -
      √((n:ℝ)+1) * (wave (n+1) x * wave m x)) := by
  rw [← mul_assoc (√((n:ℝ)+1)), HermiteState.next]
  unfold slope
  have h : (√2)^2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [h]
  ring

theorem ladder (n m : ℕ) :
    √((n:ℝ)+1) * (∫ x, wave (n+1) x * wave m x) =
    √(m:ℝ) * (∫ x, wave n x * wave (m-1) x) := by
  have hu := slope_integrable n m
  have hv : Integrable (wave n * slope m) := by rw [mul_comm]; exact slope_integrable m n
  have hp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := wave n) (u' := slope n) (v := wave m) (v' := slope m)
    (fun x _ => derivative n x) (fun x _ => derivative m x) hv hu (integrable_wave n m)
  have hz : (∫ x, slope n x * wave m x + wave n x * slope m x) = 0 := by
    change Integrable (fun x => slope n x * wave m x) at hu
    change Integrable (fun x => wave n x * slope m x) at hv
    rw [integral_add hu hv, hp, add_neg_cancel]
  simp_rw [product_slope] at hz
  rw [integral_const_mul, integral_sub ((integrable_wave n (m-1)).const_mul _)
      ((integrable_wave (n+1) m).const_mul _), integral_const_mul, integral_const_mul] at hz
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by positivity))).symm

theorem vacuum_right (n : ℕ) : (∫ x, wave (n+1) x * wave 0 x) = 0 := by
  have h := ladder n 0
  simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

theorem wave_inner (n m : ℕ) :
    (∫ x, wave n x * wave m x) = if n = m then 1 else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simpa using vacuum_inner
    | succ m => simpa only [mul_comm (wave 0 _), Nat.zero_ne_add_one, if_false] using vacuum_right m
  | succ n ih =>
    cases m with
    | zero => simpa using vacuum_right n
    | succ m =>
      apply mul_left_cancel₀ (by positivity : √((n:ℝ)+1) ≠ 0)
      rw [ladder, Nat.succ_sub_one, ih, Nat.cast_succ]
      by_cases h : n = m
      · subst m
        simp
      · simp [h]

end FourierSchur.HermiteIntegral

end
end

-- Pulse Coordinate Multiplier
section

/-! # Local bounded multiplication in a quadrature basis
Truncation is used only to solve a strong differential equation in L².
No boundedness is required of the original field on the full space.
-/
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section
namespace FourierSchur.PulseCoordinate
open MeasureTheory Filter NormedSpace
open scoped Classical Topology
variable {X H : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure BoundedField (X H : Type) [MeasurableSpace X] (μ : Measure X)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  op : X → H →L[ℂ] H
  measurable : AEStronglyMeasurable op μ
  bound : ℝ
  nonneg : 0 ≤ bound
  le : ∀ x, ‖op x‖ ≤ bound

namespace BoundedField
variable (M : BoundedField X H μ)

theorem mem (v : Lp H 2 μ) : MemLp (fun x => M.op x (v x)) 2 μ := by
  apply ((Lp.memLp v).norm.const_mul M.bound).mono'
  · have h : Continuous (fun p : (H →L[ℂ] H) × H => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact h.comp_aestronglyMeasurable (M.measurable.prodMk (Lp.memLp v).1)
  exact ae_of_all _ fun x => ((M.op x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (M.le x) (norm_nonneg _))

def action (v : Lp H 2 μ) : Lp H 2 μ := (M.mem v).toLp _

theorem action_ae (v : Lp H 2 μ) :
    ⇑(M.action v) =ᵐ[μ] fun x => M.op x (v x) := (M.mem v).coeFn_toLp

theorem norm_action (v : Lp H 2 μ) : ‖M.action v‖ ≤ M.bound * ‖v‖ := by
  rw [← Real.norm_of_nonneg M.nonneg,← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [M.action_ae v,Lp.coeFn_smul M.bound v] with x ha hb
  rw [ha,hb,Pi.smul_apply,norm_smul,Real.norm_of_nonneg M.nonneg]
  exact ((M.op x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (M.le x) (norm_nonneg _))

def mult : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  LinearMap.mkContinuous
    ({ toFun := M.action
       map_add' := by
         intro v w
         apply Lp.ext
         filter_upwards [M.action_ae (v+w),M.action_ae v,M.action_ae w,
           Lp.coeFn_add v w,Lp.coeFn_add (M.action v) (M.action w)] with x h a b c d
         rw [h,d,c,Pi.add_apply,Pi.add_apply,a,b,map_add]
       map_smul' := by
         intro z v
         apply Lp.ext
         filter_upwards [M.action_ae (z • v),M.action_ae v,Lp.coeFn_smul z v,
           Lp.coeFn_smul z (M.action v)] with x h a b c
         rw [RingHom.id_apply,h,c,b,Pi.smul_apply,Pi.smul_apply,a,map_smul]
     } : Lp H 2 μ →ₗ[ℂ] Lp H 2 μ) M.bound M.norm_action

theorem mult_ae (v : Lp H 2 μ) :
    ⇑(M.mult v) =ᵐ[μ] fun x => M.op x (v x) := M.action_ae v

end BoundedField
end FourierSchur.PulseCoordinate

end
end

-- Pulse Coordinate Block
section

/-! # Compression to the actual routed group
Principal submatrices cannot increase the Euclidean operator norm. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PulseCoordinate
open Matrix Finset
open scoped Matrix.Norms.L2Operator Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def embedLetters (e : κ ↪ ι) : Matrix ι κ ℂ :=
  Matrix.of fun i j => if i = e j then 1 else 0

theorem embed_isometry (e : κ ↪ ι) :
    (embedLetters e)ᴴ * embedLetters e = 1 := by
  ext i j
  simp [embedLetters,Matrix.mul_apply,Matrix.one_apply,e.injective.eq_iff,eq_comm]

theorem embed_restrict (e : κ ↪ ι) (Z : Matrix ι ι ℂ) :
    (embedLetters e)ᴴ * Z * embedLetters e = Z.submatrix e e := by
  ext i j
  simp [embedLetters,Matrix.mul_apply,ite_mul,mul_ite]

theorem norm_restrict (e : κ ↪ ι) (Z : Matrix ι ι ℂ) : ‖Z.submatrix e e‖ ≤ ‖Z‖ := by
  by_cases hn : Nonempty κ
  · have he : ‖embedLetters e‖ = 1 := by
      have h := l2_opNorm_conjTranspose_mul_self (embedLetters e)
      rw [embed_isometry,norm_one] at h
      nlinarith [norm_nonneg (embedLetters e)]
    rw [← embed_restrict]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [he,mul_one]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [l2_opNorm_conjTranspose,he,one_mul]
  · haveI : IsEmpty κ := not_nonempty_iff.mp hn
    rw [show Z.submatrix e e = 0 from Subsingleton.elim _ _,norm_zero]
    exact norm_nonneg _

end FourierSchur.PulseCoordinate

end
end

-- Schwartz Bounds Derivative
section

/-! Holomorphic estimates in tubes around a real subspace. No bound on
the real part of the spectral parameter is used. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.SchwartzBounds
open NormedSpace Metric Set Function
open scoped ContDiff
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℂ A]
  [CompleteSpace A]

theorem smooth_exp {D : Type} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D] :
    ContDiff ℂ ∞ (exp : D → D) :=
  AnalyticOnNhd.contDiff fun x _ => exp_analytic x

theorem uniform_complex {x : A} (hx : BoundedOrbit x) (n : ℕ) (z : A) (R : ℝ)
    (hz : dist z x ≤ R) :
    ‖iteratedFDeriv ℂ n exp z‖ ≤ 2^n * Real.exp (R + n) := by
  induction n generalizing z R with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul,Nat.cast_zero,add_zero]
    exact (interaction_bound hx z).trans (Real.exp_le_exp.mpr (by rwa [dist_eq_norm] at hz))
  | succ n ih =>
    let C : ℝ := 2^n * Real.exp (R + 1 + n)
    have hb : MapsTo (iteratedFDeriv ℂ n exp) (ball z 1)
        (closedBall (iteratedFDeriv ℂ n exp z) (C+C)) := by
      intro y hy
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add
        (ih y (R+1) ((dist_triangle y z x).trans (by
          rw [add_comm R]; exact add_le_add (mem_ball.mp hy).le hz)))
        (ih z (R+1) (hz.trans (le_add_of_nonneg_right zero_le_one))))
    have he := Complex.norm_fderiv_le_div_of_mapsTo_ball
      (((smooth_exp (D:=A)).differentiable_iteratedFDeriv (m:=n) (mod_cast ENat.natCast_lt_top n)).differentiableOn)
      hb zero_lt_one
    rw [← norm_fderiv_iteratedFDeriv]
    exact he.trans_eq (by rw [div_one,Nat.cast_succ,pow_succ,
      show R + ((n:ℝ)+1) = R + 1 + n by ring]; unfold C; ring)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem uniform_real {x : A} (hx : BoundedOrbit x) (n : ℕ) :
    ‖iteratedFDeriv ℝ n exp x‖ ≤ 2^n * Real.exp n := by
  have hc : ContDiffAt ℂ n exp x := ((smooth_exp (D:=A)).of_le (mod_cast le_top)).contDiffAt
  rw [← hc.restrictScalars_iteratedFDeriv (𝕜:=ℝ),Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars]
  simpa only [zero_add] using uniform_complex hx n x 0 (dist_self x).le

theorem temperate (B : E →L[ℝ] A) (hB : ∀ x, BoundedOrbit (B x)) :
    HasTemperateGrowth (exp ∘ B) := by
  have he : ContDiff ℝ ∞ (exp : A → A) := (smooth_exp (D:=A)).restrict_scalars ℝ
  refine ⟨he.comp B.contDiff, fun n => ⟨0,2^n * Real.exp n * ‖B‖^n,fun x => ?_⟩⟩
  rw [pow_zero,mul_one,B.iteratedFDeriv_comp_right he x (i:=n) (mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simpa using mul_le_mul_of_nonneg_right (uniform_real (hB x) n) (pow_nonneg (norm_nonneg B) n)

end FourierSchur.SchwartzBounds

end

/-! Invertible Schwartz multipliers for real linear fields of
skew-adjoint generators. No dimension or spectral-gap hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.SchwartzBounds
open NormedSpace
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem orbit_of_skew {A : H →L[ℂ] H} (h : star A = -A) : BoundedOrbit A := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  intro s
  have hU : exp (s • A) ∈ unitary (H →L[ℂ] H) := by
    apply exp_mem_unitary_of_mem_skewAdjoint
    change star (s • A) = -(s • A)
    rw [star_smul,star_trivial,h,smul_neg]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro x
  rw [ContinuousLinearMap.norm_map_of_mem_unitary hU,one_mul]

variable (B : E →L[ℝ] H →L[ℂ] H) (hB : ∀ x, star (B x) = -B x)
include hB in
theorem exp_temperate (t : ℝ) :
    Function.HasTemperateGrowth (fun x => exp (t • B x)) := by
  refine temperate (t • B) fun x => orbit_of_skew ?_
  rw [smul_apply,star_smul,star_trivial,hB,smul_neg]

def multiply (t : ℝ) : SchwartzMap E H →L[ℂ] SchwartzMap E H :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.apply ℂ H) (exp_temperate B hB t)

theorem multiply_at (t : ℝ) (f : SchwartzMap E H) (x : E) :
    multiply B hB t f x = exp (t • B x) (f x) := rfl

theorem cancel (t : ℝ) (f : SchwartzMap E H) :
    multiply B hB (-t) (multiply B hB t f) = f := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  apply SchwartzMap.ext
  intro x
  change (exp ((-t) • B x) * exp (t • B x)) (f x) = f x
  rw [neg_smul,← exp_add_of_commute (Commute.refl (t • B x)).neg_left,
    neg_add_cancel,exp_zero]
  rfl

def automorphism (t : ℝ) : SchwartzMap E H ≃L[ℂ] SchwartzMap E H where
  toLinearMap := (multiply B hB t).toLinearMap
  invFun := multiply B hB (-t)
  left_inv := cancel B hB t
  right_inv f := by
    have h := cancel B hB (-t) f
    rw [neg_neg] at h
    exact h
  continuous_toFun := (multiply B hB t).continuous
  continuous_invFun := (multiply B hB (-t)).continuous

theorem automorphism_at (t : ℝ) (f : SchwartzMap E H) (x : E) :
    automorphism B hB t f x = exp (t • B x) (f x) := rfl

end FourierSchur.SchwartzBounds

end
end

-- Schwartz Bounds Fourier Bridge
section

/-! An almost-everywhere relation on the two L² sections. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace FourierSchur.SchwartzBounds
open SchwartzMap FourierTransform MeasureTheory WithLp
open scoped Real
variable {A : Type} [Fintype A] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [CompleteSpace V]

theorem frequency_qmp (A : Type) [Fintype A] :
    Measure.QuasiMeasurePreserving (frequency A) volume volume :=
  (PiLp.volume_preserving_toLp A).quasiMeasurePreserving.comp
    (Measure.quasiMeasurePreserving_smul (volume : Measure (A → ℝ))
      (by positivity : (2*π)⁻¹ ≠ 0))

theorem frequency_symm_qmp (A : Type) [Fintype A] :
    Measure.QuasiMeasurePreserving (frequency A).symm volume volume :=
  (Measure.quasiMeasurePreserving_smul (volume : Measure (A → ℝ))
    (by positivity : 2*π ≠ 0)).comp (PiLp.volume_preserving_ofLp A).quasiMeasurePreserving

def cycles (A : Type) [Fintype A] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] :
    Lp V 2 (volume : Measure (A → ℝ)) →ₗᵢ[ℂ] Lp V 2 (volume : Measure (EuclideanSpace ℝ A)) :=
  (Lp.fourierTransformₗᵢ _ _).toLinearIsometry.comp
    (Lp.compMeasurePreservingₗᵢ ℂ ofLp (PiLp.volume_preserving_ofLp A))

def Paired (g h : Lp V 2 (volume : Measure (A → ℝ))) : Prop :=
  ∀ᵐ u ∂volume, h u = ((√(2*π))⁻¹ ^ Fintype.card A : ℝ) • cycles A V g (frequency A u)

theorem paired_zero : Paired (0 : Lp V 2 (volume : Measure (A → ℝ))) 0 := by
  unfold Paired
  rw [map_zero]
  filter_upwards [Lp.coeFn_zero V 2 (volume : Measure (A → ℝ)),
    (frequency_qmp A).ae (Lp.coeFn_zero V 2 (volume : Measure (EuclideanSpace ℝ A)))]
    with x h₁ h₂
  rw [h₁,h₂,Pi.zero_apply,Pi.zero_apply,smul_zero]

theorem Paired.add {g h g' h' : Lp V 2 (volume : Measure (A → ℝ))}
    (h₁ : Paired g h) (h₂ : Paired g' h') : Paired (g + g') (h + h') := by
  unfold Paired at *
  rw [map_add]
  filter_upwards [h₁,h₂,Lp.coeFn_add h h',
    (frequency_qmp A).ae (Lp.coeFn_add (cycles A V g) (cycles A V g'))] with u hu hv he he'
  rw [he,he',Pi.add_apply,Pi.add_apply,hu,hv,smul_add]

omit [InnerProductSpace ℂ V] [CompleteSpace V] in
theorem pull_ae (g : Lp V 2 (volume : Measure (A → ℝ))) :
    ⇑(Lp.compMeasurePreserving ofLp (PiLp.volume_preserving_ofLp A) g) =ᵐ[volume] g ∘ ofLp :=
  Lp.coeFn_compMeasurePreserving g (PiLp.volume_preserving_ofLp A)

theorem Paired.transform_iff {g h : Lp V 2 (volume : Measure (A → ℝ))}
    (hp : Paired g h) (f : 𝓢(A → ℝ,V)) :
    (∀ᵐ u ∂volume, g u = f u) ↔ (∀ᵐ u ∂volume, h u = transform A V f u) := by
  let c := Lp.compMeasurePreservingₗᵢ ℂ ofLp (p:=2) (E:=V) (PiLp.volume_preserving_ofLp A)
  have hx : (∀ᵐ u ∂volume, g u = f u) ↔ c g = (pull A V f).toLp 2 := by
    constructor
    · intro hf
      apply Lp.ext
      refine (pull_ae g).trans (Filter.EventuallyEq.trans ?_ (coeFn_toLp _ _ _).symm)
      exact (PiLp.volume_preserving_ofLp A).quasiMeasurePreserving.ae hf
    · intro he
      have hcg : ⇑(c g) =ᵐ[volume] g ∘ ofLp := pull_ae g
      rw [he] at hcg
      exact (PiLp.volume_preserving_toLp A).quasiMeasurePreserving.ae
        (hcg.symm.trans (coeFn_toLp _ _ _))
  rw [hx]
  unfold Paired at hp
  let φ := 𝓕 (pull A V f)
  have hl : (𝓕 ((pull A V f).toLp 2) : Lp V 2 (volume : Measure (EuclideanSpace ℝ A))) =ᵐ[volume] φ := by
    rw [SchwartzMap.toLp_fourier_eq]
    exact coeFn_toLp _ _ _
  constructor
  · intro he
    have eq : cycles A V g = 𝓕 ((pull A V f).toLp 2) := congrArg (Lp.fourierTransformₗᵢ _ _) he
    filter_upwards [hp,(frequency_qmp A).ae hl] with u hu hu'
    rw [hu,eq,hu',transform_apply]
  · intro he
    apply (Lp.fourierTransformₗᵢ _ _).injective
    apply Lp.ext
    change ⇑(cycles A V g) =ᵐ[volume] (𝓕 ((pull A V f).toLp 2) : Lp V 2 (volume : Measure (EuclideanSpace ℝ A)))
    refine Filter.EventuallyEq.trans ?_ hl.symm
    have ht : ∀ᵐ x ∂volume, cycles A V g (frequency A x) = φ (frequency A x) := by
      filter_upwards [hp,he] with x h₀ h₁
      rw [h₀,transform_apply] at h₁
      exact smul_right_injective (M:=V)
        (by positivity : ((√(2*π))⁻¹ ^ Fintype.card A : ℝ) ≠ 0) h₁
    filter_upwards [(frequency_symm_qmp A).ae ht] with x hx
    rw [ContinuousLinearEquiv.apply_symm_apply] at hx
    exact hx

end FourierSchur.SchwartzBounds

end
end

-- Schwartz Bounds Fourier Isometry
section

/-! Unitarity of the angular transform including the case of no modes. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.SchwartzBounds
open MeasureTheory FourierTransform SchwartzMap WithLp
open scoped Real InnerProductSpace
variable {A V : Type} [Fintype A] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem pull_norm (f : 𝓢(A → ℝ, V)) : ‖(pull A V f).toLp 2‖ = ‖f.toLp 2‖ := by
  simp_rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),inner_toL2_toL2_eq]
  have h : (∫ x, ⟪pull A V f x,pull A V f x⟫_ℂ) = ∫ x, ⟪f x,f x⟫_ℂ :=
    (PiLp.volume_preserving_ofLp A).integral_comp (cartesian A).toHomeomorph.measurableEmbedding
      (fun u => ⟪f u,f u⟫_ℂ)
  rw [h]

theorem normalize_norm (f : 𝓢(EuclideanSpace ℝ A,V)) :
    ‖(normalize A V f).toLp 2‖ = ‖f.toLp 2‖ := by
  simp_rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),inner_toL2_toL2_eq]
  let b := (√(2*π))⁻¹ ^ Fintype.card A
  have hb : b * b = ((2*π) ^ Fintype.card A)⁻¹ := by
    rw [← sq]
    unfold b
    rw [← pow_mul,mul_comm (Fintype.card A) 2,pow_mul,inv_pow,Real.sq_sqrt (by positivity),inv_pow]
  have h : (∫ x, ⟪normalize A V f x, normalize A V f x⟫_ℂ) = ∫ x, ⟪f x,f x⟫_ℂ := by
    let q := fun u : A → ℝ => ⟪f (toLp 2 u), f (toLp 2 u)⟫_ℂ
    change (∫ x : A → ℝ, ⟪b • f (toLp 2 ((2*π)⁻¹ • x)),
      b • f (toLp 2 ((2*π)⁻¹ • x))⟫_ℂ) = _
    simp_rw [inner_smul_left_eq_smul,inner_smul_right_eq_smul,integral_smul]
    rw [smul_smul,hb]
    change ((2*π) ^ Fintype.card A)⁻¹ • (∫ x : A → ℝ, q ((2*π)⁻¹ • x)) = _
    rw [Measure.integral_comp_inv_smul_of_nonneg volume q (by positivity : 0 ≤ 2*π),
      Module.finrank_pi,inv_smul_smul₀ (by positivity)]
    exact (PiLp.volume_preserving_toLp A).integral_comp
      (cartesian A).symm.toHomeomorph.measurableEmbedding (fun u => ⟪f u,f u⟫_ℂ)
  rw [h]

variable [CompleteSpace V]

theorem transform_norm (f : 𝓢(A → ℝ,V)) :
    ‖(transform A V f).toLp 2‖ = ‖f.toLp 2‖ :=
  (normalize_norm (𝓕 (pull A V f))).trans
    ((norm_fourier_toL2_eq (pull A V f)).trans (pull_norm f))

def angular (A V : Type) [Fintype A] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] :
    Lp (α:=A → ℝ) V 2 ≃ₗᵢ[ℂ] Lp (α:=A → ℝ) V 2 :=
  (transform A V).toLinearEquiv.extendOfIsometry
    (toLpCLM ℂ (E:=A → ℝ) V 2 volume) (toLpCLM ℂ (E:=A → ℝ) V 2 volume)
    (denseRange_toLpCLM ENNReal.ofNat_ne_top) (denseRange_toLpCLM ENNReal.ofNat_ne_top)
    transform_norm

theorem angular_toLp (f : 𝓢(A → ℝ,V)) :
    angular A V (f.toLp 2) = (transform A V f).toLp 2 := by
  apply LinearMap.extendOfNorm_eq
  · exact SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  use 1
  intro g
  rw [one_mul]
  exact (transform_norm g).le

end FourierSchur.SchwartzBounds

end
end

-- Grid Operators
section

/-! Operators in Appendix E.1, including arbitrary Hilbert-valued fibers. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory SchwartzMap Finset
open scoped ComplexConjugate InnerProductSpace Real
namespace FourierSchur.GridOperators

open FourierSchur.Grid FourierSchur.GridFourier

abbrev Data (V : Type*) [NormedAddCommGroup V] := Lp V 2 (volume : Measure ℝ)
abbrev Samples (N : ℕ) (V : Type*) := Errors.Register (ZMod N) V

variable {N : ℕ} [NeZero N] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def applyKernel (K : ZMod N → ZMod N → ℂ) (x : Samples N V) : Samples N V :=
  WithLp.toLp 2 (fun i => ∑ j, K i j • x j)

theorem applyKernel_eval (K : ZMod N → ZMod N → ℂ) (x : Samples N V) (i : ZMod N) :
    applyKernel K x i = ∑ j, K i j • x j := by rfl

theorem applyKernel_inverse (A B : ZMod N → ZMod N → ℂ)
    (hab : ∀ i k, ∑ j, A i j * B j k = if i = k then 1 else 0)
    (x : Samples N V) : applyKernel A (applyKernel B x) = x := by
  ext i
  simp only [applyKernel_eval, smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul, hab, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true]

def inverseKernel (i j : ZMod N) : ℂ := conj (gridDFT j i)

theorem inverse_left (x : Samples N V) : applyKernel inverseKernel (applyKernel gridDFT x) = x :=
  applyKernel_inverse _ _ gridDFT_columns x

theorem inverse_right (x : Samples N V) : applyKernel gridDFT (applyKernel inverseKernel x) = x := by
  refine applyKernel_inverse _ _ (fun i k => ?_) x
  simp_rw [inverseKernel, mul_comm (gridDFT i _)]
  simpa only [eq_comm] using gridDFT_rows k i

theorem inner_kernel (x y : Samples N V) :
    ⟪applyKernel gridDFT x, y⟫_ℂ = ⟪x, applyKernel inverseKernel y⟫_ℂ := by
  simp only [PiLp.inner_apply, applyKernel_eval, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, inverseKernel]
  rw [sum_comm]

/-- The centered finite Fourier transform is unitary, also for Hilbert-valued
samples. The inverse is the explicit conjugate-transposed kernel. -/
def D (N : ℕ) [NeZero N] (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    Samples N V ≃ₗᵢ[ℂ] Samples N V where
  toFun := applyKernel gridDFT
  invFun := applyKernel inverseKernel
  left_inv := inverse_left
  right_inv := inverse_right
  map_add' x y := by
    ext i
    simp only [applyKernel_eval, PiLp.add_apply, smul_add, sum_add_distrib]
  map_smul' c x := by
    ext i
    simp only [applyKernel_eval, PiLp.smul_apply, RingHom.id_apply, smul_sum]
    exact sum_congr rfl (fun j _ => smul_comm _ _ _)
  norm_map' x := by
    change ‖applyKernel gridDFT x‖ = ‖x‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_kernel, inverse_left,
      ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

theorem D_unitary (x y : Samples N V) : ⟪D N V x, D N V y⟫_ℂ = ⟪x,y⟫_ℂ :=
  (D N V).inner_map_map x y

omit [InnerProductSpace ℂ V] in
theorem on_cell {f : ℝ → V} (hf : MemLp f 2 volume) (h : ℝ) (j : ℤ) :
    IntegrableOn f (cell h j) volume := by
  unfold cell
  exact (hf.restrict _).integrable (by norm_num)

theorem encode_congr {f g : ℝ → V} (hf : f =ᵐ[volume] g) (h : ℝ) (j : ℤ) :
    encode h f j = encode h g j := by
  unfold encode
  rw [integral_congr_ae (ae_restrict_of_ae hf)]

def sampleLinear (N : ℕ) [NeZero N] (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    Data V →ₗ[ℂ] Samples N V where
  toFun u := WithLp.toLp 2 (fun i => encode (spacing N) u (signed i))
  map_add' u v := by
    ext i
    change encode (spacing N) (u+v : Data V) (signed i) =
      encode (spacing N) u (signed i) + encode (spacing N) v (signed i)
    rw [encode_congr (Lp.coeFn_add u v)]
    unfold encode
    simp only [Pi.add_apply]
    rw [integral_add (on_cell (Lp.memLp u) _ _) (on_cell (Lp.memLp v) _ _), smul_add]
  map_smul' c u := by
    ext i
    change encode (spacing N) (c • u : Data V) (signed i) = c • encode (spacing N) u (signed i)
    rw [encode_congr (Lp.coeFn_smul c u)]
    unfold encode
    simp only [Pi.smul_apply]
    rw [integral_smul, smul_comm]

theorem sample_bound (N : ℕ) [NeZero N] (u : Data V) : ‖sampleLinear N V u‖ ≤ ‖u‖ := by
  have hi : Function.Injective (signed (N := N)) := by
    intro j k hjk
    simpa only [signed_cast] using congrArg (fun z : ℤ => (z : ZMod N)) hjk
  have he := encode_contraction (spacing_pos N) (Lp.memLp u)
    (univ.image (signed (N := N)))
  rw [sum_image hi.injOn] at he
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, ← lp_energy]
  exact he

/-- Normalized cell averaging on L². -/
def E (N : ℕ) [NeZero N] (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    Data V →L[ℂ] Samples N V :=
  (sampleLinear N V).mkContinuous 1 (by intro x; rw [one_mul]; exact sample_bound N x)

theorem E_contraction (N : ℕ) [NeZero N] (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] : ‖E N V‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  rw [one_mul]
  exact sample_bound N x

theorem E_eval (N : ℕ) [NeZero N] (u : Data V) (i : ZMod N) :
    E N V u i = encode (spacing N) u (signed i) := by rfl

variable [CompleteSpace V]

/-- Piecewise constant reconstruction as an L² vector. -/
def projectionLp (N : ℕ) [NeZero N] (f : ℝ → V) : Data V :=
  (projection_regular N f).2.1.toLp (projected N f)

theorem projectionLp_inner (N : ℕ) [NeZero N] (f : ℝ → V) (u : Data V) :
    ⟪projectionLp N f, u⟫_ℂ =
      ∑ i : ZMod N, ⟪Grid.average (spacing N) f (signed i),
        ∫ x in cell (spacing N) (signed i), u x⟫_ℂ := by
  let h := spacing N
  let K := fun i : ZMod N => innerSL ℂ (Grid.average h f (signed i))
  let q := fun i : ZMod N => (cell h (signed i)).indicator (fun x => K i (u x))
  have hi (i : ZMod N) (_ : i ∈ univ) : Integrable (q i) := by
    apply (integrable_indicator_iff (show MeasurableSet (cell h (signed i)) from measurableSet_Ioc)).mpr
    exact (K i).integrable_comp (on_cell (Lp.memLp u) h (signed i))
  have hs : Function.Injective (signed (N := N)) := by
    intro i j hij
    simpa only [signed_cast] using congrArg (fun z : ℤ => (z : ZMod N)) hij
  rw [L2.inner_def]
  calc
    _ = ∫ x, ∑ i : ZMod N, q i x := by
      apply integral_congr_ae
      have he : (projectionLp N f : ℝ → V) =ᵐ[volume] projected N f :=
        (projection_regular N f).2.1.coeFn_toLp
      filter_upwards [he] with x hx
      rw [hx, projected, reconstruct, sum_image hs.injOn, sum_inner]
      refine sum_congr rfl fun i _ => ?_
      by_cases hc : x ∈ cell h (signed i)
      · rw [Set.indicator_of_mem hc, show q i x = K i (u x) from Set.indicator_of_mem hc _]
        rfl
      · rw [Set.indicator_of_notMem hc, inner_zero_left,
          show q i x = 0 from Set.indicator_of_notMem hc _]
    _ = _ := by
      rw [integral_finsetSum univ hi]
      refine sum_congr rfl fun i _ => ?_
      unfold q
      rw [integral_indicator (show MeasurableSet (cell h (signed i)) from measurableSet_Ioc),
        (K i).integral_comp_comm (on_cell (Lp.memLp u) h (signed i))]
      rfl

omit [CompleteSpace V] in
theorem cell_inner (h : ℝ) (hh : 0 < h) (f g : ℝ → V) (j : ℤ) :
    ⟪encode h f j, encode h g j⟫_ℂ =
      ⟪Grid.average h f j, ∫ x in cell h j, g x⟫_ℂ := by
  rw [encode, encode, Grid.average, inner_smul_left_eq_smul, inner_smul_right_eq_smul,
    inner_smul_left_eq_smul, smul_smul, ← sq, inv_pow, Real.sq_sqrt hh.le]

/-- The actual Hilbert adjoint composite E†E is exactly the piecewise constant
function that occurs in the grid estimate. -/
theorem adjoint_composite (N : ℕ) [NeZero N] (u : Data V) :
    ContinuousLinearMap.adjoint (E N V) (E N V u) = projectionLp N u := by
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, projectionLp_inner]
  exact sum_congr rfl (fun i _ => cell_inner _ (spacing_pos N) u v (signed i))

omit [CompleteSpace V] in
theorem E_representative (N : ℕ) [NeZero N] (u : Data V) {f : ℝ → V}
    (he : (u : ℝ → V) =ᵐ[volume] f) (i : ZMod N) :
    E N V u i = encode (spacing N) f (signed i) :=
  encode_congr he _ _

theorem adjoint_representative (N : ℕ) [NeZero N] (u : Data V) {f : ℝ → V}
    (he : (u : ℝ → V) =ᵐ[volume] f) :
    (ContinuousLinearMap.adjoint (E N V) (E N V u) : ℝ → V) =ᵐ[volume] projected N f := by
  rw [adjoint_composite]
  have h : projected N u = projected N f := by
    funext x
    unfold projected reconstruct
    refine sum_congr rfl fun j _ => ?_
    unfold Grid.average
    rw [integral_congr_ae (ae_restrict_of_ae he)]
  rw [← h]
  exact (projection_regular N u).2.1.coeFn_toLp

theorem reconstruction_norm (N : ℕ) [NeZero N] (u : Data V) {f : ℝ → V}
    (he : (u : ℝ → V) =ᵐ[volume] f) :
    ‖ContinuousLinearMap.adjoint (E N V) (E N V u) - u‖ = √(energy (f - projected N f)) := by
  let v := ContinuousLinearMap.adjoint (E N V) (E N V u)
  have hv : (v : ℝ → V) =ᵐ[volume] projected N f := adjoint_representative N u he
  have hs : ((u-v : Data V) : ℝ → V) =ᵐ[volume] f - projected N f :=
    (Lp.coeFn_sub u v).trans (he.sub hv)
  rw [← energy_ae hs, lp_energy, Real.sqrt_sq (norm_nonneg _), norm_sub_rev]

theorem fourier_norm (N : ℕ) [NeZero N] (f : 𝓢(ℝ, V)) :
    ‖D N V (E N V (f.toLp 2 volume)) - E N V (Errors.radianUnitary V (f.toLp 2 volume))‖ =
      √(∑ i : ZMod N, ‖DE f i - encode (spacing N) (transform f) (signed i)‖^2) := by
  have hs (i : ZMod N) : D N V (E N V (f.toLp 2 volume)) i = DE f i := by
    change applyKernel gridDFT (E N V (f.toLp 2 volume)) i = _
    rw [applyKernel_eval]
    exact sum_congr rfl fun j _ => congrArg (fun v => gridDFT i j • v)
      (E_representative N _ (f.coeFn_toLp 2 volume) j)
  rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.sub_apply, hs, E_representative N _ (schwartz_unitary f)]

/-- Lemma E.1, equation (E.1), literally in L² and finite Hilbert-sum norms.
The constant applies uniformly to all complex Hilbert spaces of values. -/
theorem operator_error (N : ℕ) [NeZero N] (hN : Even N) (hsize : 16 ≤ N)
    (f : 𝓢(ℝ, V)) :
    ‖D N V (E N V (f.toLp 2 volume)) - E N V (Errors.radianUnitary V (f.toLp 2 volume))‖ +
      ‖ContinuousLinearMap.adjoint (E N V) (E N V (f.toLp 2 volume)) - f.toLp 2 volume‖ ≤
      12 * spacing N * (‖f.toLp 2 volume‖ + ‖(Errors.coordinate f).toLp 2 volume‖ +
        ‖(derivCLM ℂ V f).toLp 2 volume‖) := by
  rw [fourier_norm, reconstruction_norm N _ (f.coeFn_toLp 2 volume)]
  exact schwartz_error N hN hsize f

/-- The grid size and quantifier in the manuscript. -/
theorem lemma_E_1_approximation (κ : ℕ) (hκ : 2 ≤ κ) (f : 𝓢(ℝ, V)) :
    let N : ℕ := 2^(2*κ)
    ‖D N V (E N V (f.toLp 2 volume)) - E N V (Errors.radianUnitary V (f.toLp 2 volume))‖ +
      ‖ContinuousLinearMap.adjoint (E N V) (E N V (f.toLp 2 volume)) - f.toLp 2 volume‖ ≤
      12 * spacing N * (‖f.toLp 2 volume‖ + ‖(Errors.coordinate f).toLp 2 volume‖ +
        ‖(derivCLM ℂ V f).toLp 2 volume‖) := by
  intro N
  have hn : Even N := Even.pow_of_ne_zero even_two (by omega)
  have hs : 16 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 4 ≤ 2*κ)
  exact operator_error N hn hs f

end FourierSchur.GridOperators

end
end

-- Fock Words
section

/-! The set-zero projector of §7.1, collective letter operators and
their duals on the algebraic tensor product with an auxiliary space. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Collective
namespace FourierSchur.FockWords

section Assemble

variable {I R : Type*} [DecidableEq I] [Ring R] [StarRing R]

/-- Relations of a letter action and its set-zero projector before
choosing the auxiliary creation operators. -/
structure Sector (A : I ⊕ I → I ⊕ I → R) (P : R) : Prop where
  law : UnitsLaw A
  adj : AdjointUnits A
  preserves : ∀ u v, Commute P (A (.inl u) (.inl v))
  vanishesL : ∀ u v, P * A (.inr u) (.inr v) = 0
  vanishesR : ∀ u v, A (.inr u) (.inr v) * P = 0

theorem sector_dual {A : I ⊕ I → I ⊕ I → R} {P : R} (h : Sector A P) :
    Sector (dual A) P := by
  refine ⟨dual_law h.law, adjoint_dual h.adj, ?_, ?_, ?_⟩
  · exact fun u v => (h.preserves v u).neg_right
  · intro u v
    rw [dual, mul_neg, h.vanishesL, neg_zero]
  · intro u v
    rw [dual, neg_mul, h.vanishesR, neg_zero]

omit [DecidableEq I] [StarRing R] in
theorem independent_dual {A B : I → I → R} (h : Independent A B) :
    Independent A (dual B) :=
  fun u v i j => (h u v j i).neg_right

variable [Fintype I]

/-- Assemble a collective block from the primitive entry commutations. -/
theorem assemble {A : I ⊕ I → I ⊕ I → R} {F G : I → I → R} {P : R}
    (h : Sector A P)
    (hf : ∀ u v i j, Commute (A u v) (F i j))
    (hg : ∀ u v i j, Commute (A u v) (G i j))
    (hpf : ∀ i j, Commute P (F i j))
    (hpg : ∀ i j, Commute P (G i j)) : InputBlock A F G P := by
  have hc (i j : I) : Commute P (compose F G i j) :=
    Commute.sum_right _ _ _ fun l _ => (hpf i l).mul_right (hpg l j)
  have hd (i j : I) : Commute P (compose G F i j) :=
    Commute.sum_right _ _ _ fun l _ => (hpg i l).mul_right (hpf l j)
  refine ⟨h.law, (fun u v i j => hg _ _ i j), (fun u v i j => hf _ _ i j),
    (fun u v => h.adj _ _), ?_, ?_, ?_, ?_⟩
  · intro u v i j
    exact Commute.sum_right _ _ _ fun l _ => (hf _ _ i l).mul_right (hg _ _ l j)
  · exact Commute.sum_right _ _ _ fun u _ => Commute.sum_right _ _ _ fun v _ =>
      (h.preserves u v).mul_right (hc u v)
  · simp only [J, Finset.mul_sum, block, ← mul_assoc, h.vanishesL, zero_mul,
      Finset.sum_const_zero]
  · unfold J
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [mul_assoc, ← (hd u v).eq, ← mul_assoc, block, h.vanishesR, zero_mul]

end Assemble

open FourierSchur.Fock
section Words

abbrev Space (S I Y : Type*) := (S → I ⊕ I) × Y

variable {S I Y : Type*} [DecidableEq S] [DecidableEq I]

/-- Matrix unit on a particular occupied site, identity on auxiliary labels. -/
def replacement (Y : Type*) (a : S) (u v : I ⊕ I) : Lin (Space S I Y) :=
  columns fun x => if v = x.1 a then basis (Function.update x.1 a u, x.2) else 0

theorem adj_replacement (Y : Type*) (a : S) (u v : I ⊕ I) :
    Adj (replacement Y a u v) (replacement Y a v u) := by
  rintro ⟨x,y⟩ ⟨w,z⟩
  have he : (u = w a ∧ (Function.update w a v,z) = (x,y)) ↔
      (v = x a ∧ (Function.update x a u,y) = (w,z)) := by
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl,rfl⟩
      simp
    · rintro ⟨rfl,rfl,rfl⟩
      simp
  rw [replacement, replacement, columns_basis, columns_basis]
  by_cases hu : u = w a <;> by_cases hv : v = x a <;>
    simp only [hu,hv,↓reduceIte,true_and,false_and,iff_false,false_iff] at he ⊢ <;>
    simp only [basis, Finsupp.single_apply, Finsupp.zero_apply, apply_ite, star_zero, star_one, he,
      ↓reduceIte]
  split_ifs <;> rfl

def wordSite (Y : Type*) (a : S) (u v : I ⊕ I) : Op (Space S I Y) :=
  ⟨_,_,adj_replacement Y a u v⟩

theorem site_basis (a : S) (u v : I ⊕ I) (x : Space S I Y) :
    act (wordSite Y a u v) (basis x) =
      if v = x.1 a then basis (Function.update x.1 a u, x.2) else 0 :=
  columns_basis _ _

theorem site_star (Y : Type*) (a : S) (u v : I ⊕ I) :
    star (wordSite Y a u v) = wordSite Y a v u := star_eq (adj_replacement Y a u v)

theorem replacement_mul (Y : Type*) (a : S) (u v i j : I ⊕ I) :
    wordSite Y a u v * wordSite Y a i j =
      if v = i then wordSite Y a u j else 0 := by
  apply op_ext
  intro x
  by_cases hv : v = i <;> by_cases hj : j = x.1 a <;>
    simp [hv,hj,act_mul,site_basis,act_zero,Function.update_idem]

theorem replacement_commute (Y : Type*) {a b : S} (hab : a ≠ b) (u v i j : I ⊕ I) :
    Commute (wordSite Y a u v) (wordSite Y b i j) := by
  apply op_ext
  intro x
  by_cases hv : v = x.1 a <;> by_cases hj : j = x.1 b <;>
    simp [act_mul,hv,hj,site_basis,Function.update_of_ne hab,Function.update_of_ne hab.symm,
      Function.update_comm hab]

def wordUnits (Y : Type*) (t : Finset S) (u v : I ⊕ I) : Op (Space S I Y) :=
  ∑ a ∈ t, wordSite Y a u v

theorem wordUnits_law (Y : Type*) (t : Finset S) :
    UnitsLaw (wordUnits (I := I) Y t) := by
  intro i j k l
  unfold wordUnits
  rw [bracket_sum_left]
  have hl : ∀ a ∈ t, bracket (wordSite Y a i j) (∑ b ∈ t, wordSite Y b k l) =
      (if j = k then wordSite Y a i l else 0) -
      (if l = i then wordSite Y a k j else 0) := by
    intro a ha
    rw [bracket_sum_right, Finset.sum_eq_single_of_mem a ha]
    · rw [bracket, replacement_mul, replacement_mul]
    intro b _ hba
    exact sub_eq_zero.mpr (replacement_commute Y hba.symm i j k l)
  rw [Finset.sum_congr rfl hl]
  exact sum_ite_sub t (j = k) (l = i) (fun a => wordSite Y a i l) (fun a => wordSite Y a k j)

theorem wordUnits_star (Y : Type*) (t : Finset S) :
    AdjointUnits (wordUnits (I := I) Y t) := by
  intro i j
  simp [wordUnits, star_sum, site_star]

theorem independent_words (Y : Type*) (s t : Finset S) (hd : Disjoint s t) :
    Independent (wordUnits (I := I) Y s) (wordUnits Y t) := by
  intro u v i j
  exact Commute.sum_left _ _ _ fun a ha => Commute.sum_right _ _ _ fun b hb =>
    replacement_commute Y
      (show a ≠ b from fun h => Finset.disjoint_left.mp hd ha (h.symm ▸ hb)) u v i j

theorem independent_dual_words (Y : Type*) (s t : Finset S) (hd : Disjoint s t) :
    Independent (wordUnits (I := I) Y s) (dual (wordUnits Y t)) :=
  independent_dual (independent_words Y s t hd)

def clean (x : S → I ⊕ I) : Prop := ∀ a, ∃ u, x a = Sum.inl u

def P (S I Y : Type*) : Op (Space S I Y) := project (fun x => clean x.1)

omit [DecidableEq S] [DecidableEq I] in
theorem P_basis (x : Space S I Y) :
    act (P S I Y) (basis x) = if clean x.1 then basis x else 0 :=
  project_basis _ _

theorem P_star (S I Y : Type*) : star (P S I Y) = P S I Y := project_star _

omit [DecidableEq S] [DecidableEq I] in
theorem P_idem (S I Y : Type*) : P S I Y * P S I Y = P S I Y := by
  apply op_ext
  intro x
  by_cases h : clean x.1 <;> simp [act_mul,P_basis,h]

omit [DecidableEq I] in
theorem update_clean (x : S → I ⊕ I) (a : S) (u v : I) (hv : Sum.inl v = x a) :
    clean (Function.update x a (Sum.inl u)) ↔ clean x := by
  constructor
  · intro h b
    by_cases e : b = a
    · subst b; exact ⟨v, hv.symm⟩
    · simpa [Function.update_of_ne e] using h b
  · intro h b
    by_cases e : b = a
    · subst b; exact ⟨u,by simp⟩
    · simpa [Function.update_of_ne e] using h b

omit [DecidableEq S] [DecidableEq I] in
theorem dirty (x : S → I ⊕ I) (a : S) (u : I) (h : Sum.inr u = x a) :
    ¬clean x := by
  intro he
  obtain ⟨v,hv⟩ := he a
  rw [← h] at hv
  contradiction

theorem active_site (Y : Type*) (a : S) (u v : I) :
    Commute (P S I Y) (wordSite Y a (Sum.inl u) (Sum.inl v)) := by
  apply op_ext
  intro x
  by_cases h : Sum.inl v = x.1 a
  · by_cases hc : clean x.1 <;>
      simp [act_mul,site_basis,h,P_basis,update_clean x.1 a u v h,hc]
  · by_cases hc : clean x.1 <;> simp [act_mul,site_basis,h,P_basis,hc]

theorem inactive_site_left (Y : Type*) (a : S) (u v : I) :
    P S I Y * wordSite Y a (Sum.inr u) (Sum.inr v) = 0 := by
  apply op_ext
  intro x
  have hd : ¬clean (Function.update x.1 a (Sum.inr u)) := dirty _ a u (by simp)
  by_cases h : Sum.inr v = x.1 a <;> simp [act_mul,act_zero,site_basis,h,P_basis,hd]

theorem inactive_site_right (Y : Type*) (a : S) (u v : I) :
    wordSite Y a (Sum.inr u) (Sum.inr v) * P S I Y = 0 := by
  apply op_ext
  intro x
  by_cases h : Sum.inr v = x.1 a
  · simp [act_mul,act_zero,P_basis,dirty x.1 a v h]
  · by_cases hc : clean x.1 <;> simp [act_mul,act_zero,P_basis,site_basis,h,hc]

theorem word_sector (Y : Type*) (t : Finset S) :
    Sector (wordUnits Y t) (P S I Y) := by
  refine ⟨wordUnits_law Y t, wordUnits_star Y t, ?_, ?_, ?_⟩
  · exact fun u v => Commute.sum_right t _ _ (fun a _ => active_site Y a u v)
  · intro u v
    simp [wordUnits, Finset.mul_sum, inactive_site_left]
  · intro u v
    simp [wordUnits, Finset.sum_mul, inactive_site_right]

variable [Fintype I]

/-- The input block needed by the grouped commutator for an ordinary word.
Only the commutations of the auxiliary operators with letter replacements
and with the data projector are required. -/
theorem word_input (t : Finset S) {F G : I → I → Op (Space S I Y)}
    (hf : ∀ a u v i j, Commute (wordSite Y a u v) (F i j))
    (hg : ∀ a u v i j, Commute (wordSite Y a u v) (G i j))
    (hpf : ∀ i j, Commute (P S I Y) (F i j))
    (hpg : ∀ i j, Commute (P S I Y) (G i j)) :
    InputBlock (wordUnits Y t) F G (P S I Y) := by
  exact assemble (word_sector Y t)
    (fun u v i j => Commute.sum_left _ _ _ fun a _ => hf a u v i j)
    (fun u v i j => Commute.sum_left _ _ _ fun a _ => hg a u v i j)
    hpf hpg

/-- The same block, with the negative transpose on the alphabet. -/
theorem dual_input (t : Finset S) {F G : I → I → Op (Space S I Y)}
    (hf : ∀ a u v i j, Commute (wordSite Y a u v) (F i j))
    (hg : ∀ a u v i j, Commute (wordSite Y a u v) (G i j))
    (hpf : ∀ i j, Commute (P S I Y) (F i j))
    (hpg : ∀ i j, Commute (P S I Y) (G i j)) :
    InputBlock (dual (wordUnits Y t)) F G (P S I Y) := by
  exact assemble (sector_dual (word_sector Y t))
    (fun u v i j => (Commute.sum_left t _ _ fun a _ => hf a v u i j).neg_left)
    (fun u v i j => (Commute.sum_left t _ _ fun a _ => hg a v u i j).neg_left)
    hpf hpg

end Words

section Embedding
variable {S I Y : Type*}

/-- Place all data in set zero and append the specified auxiliary basis state. -/
def embed (y : Y) : WordSpace S I →ₗ[ℂ] Vec (Space S I Y) :=
  Finsupp.lift (Vec (Space S I Y)) ℂ _ fun x => basis ((Sum.inl ∘ x),y)

theorem embed_ket (y : Y) (x : S → I) : embed y (ket x) = basis (Sum.inl ∘ x,y) := by
  simp [embed,ket]

theorem embed_ext {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (a b : WordSpace S I →ₗ[ℂ] V) (h : ∀ x, a (ket x) = b (ket x)) : a = b :=
  (Finsupp.lift V ℂ (S → I)).symm.injective (funext h)

theorem P_embed (y : Y) (v : WordSpace S I) :
    act (P S I Y) (embed y v) = embed y v := by
  have h : (act (P S I Y)).comp (embed y) = embed y := by
    apply embed_ext
    intro x
    have hc : clean ((Sum.inl ∘ x) : S → I ⊕ I) := fun a => ⟨x a,rfl⟩
    rw [LinearMap.comp_apply, embed_ket,P_basis,if_pos hc]
  exact LinearMap.congr_fun h v

variable [DecidableEq S] [DecidableEq I]

theorem site_embed (y : Y) (v : WordSpace S I) (a : S) (u w : I) :
    act (wordSite Y a (.inl u) (.inl w)) (embed y v) = embed y (site a u w v) := by
  have h : (act (wordSite Y a (.inl u) (.inl w))).comp (embed y) =
      (embed y).comp (site a u w) := by
    apply embed_ext
    intro x
    have he : Function.update ((Sum.inl ∘ x) : S → I ⊕ I) a (Sum.inl u) =
        Sum.inl ∘ Function.update x a u := by
      funext b
      by_cases hb : b = a <;> simp [hb]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, embed_ket, site_basis, site_ket]
    by_cases hw : w = x a <;> simp [hw,embed_ket,he]
  exact LinearMap.congr_fun h v

theorem units_embed (y : Y) (v : WordSpace S I) (t : Finset S) (u w : I) :
    act (wordUnits Y t (.inl u) (.inl w)) (embed y v) = embed y (units t u w v) := by
  simp only [wordUnits, units, act_sum, LinearMap.sum_apply, map_sum, site_embed]

variable [Fintype I]

theorem swap_embed (y : Y) (v : WordSpace S I) (s t : Finset S) :
    act (swapSum (block (wordUnits Y s) Sum.inl Sum.inl)
      (block (wordUnits Y t) Sum.inl Sum.inl)) (embed y v) =
      embed y (swapSum (units s) (units t) v) := by
  simp only [swapSum, block, act_sum, act_mul, units_embed,
    LinearMap.sum_apply, Module.End.mul_apply, map_sum]

theorem contraction_embed (y : Y) (v : WordSpace S I) (s t : Finset S) :
    act (swapSum (block (wordUnits Y s) Sum.inl Sum.inl)
      (block (dual (wordUnits Y t)) Sum.inl Sum.inl)) (embed y v) =
      embed y (-(contractSum (units s) (units t) v)) := by
  simp only [swapSum, contractSum, block, dual, act_sum, act_mul, act_neg, map_neg,
    units_embed, LinearMap.sum_apply, Module.End.mul_apply, map_sum, Finset.sum_neg_distrib]

end Embedding

end FourierSchur.FockWords

end
end

-- Haar Final Param Tail
section

/-! # H.1. Explicit tail estimates for the two pulse promises

The factor exp(4aL) and the exponent degree c are exactly those of
the even moments in (7.8). The two exceptional sets need not be disjoint.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.HaarFinalParam
variable {L c b M : ℕ} {A a : ℝ}

/-- A fixed polynomial threshold suffices simultaneously for every target
exponential rate A, once L is past the displayed constant. -/
theorem tail_exp (hL : 240 ≤ L) (hl : Real.exp (A+4*a) ≤ L) (c : ℕ) :
    Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^L / ((L:ℝ)^(degree c))^(2*L) ≤
      Real.exp (-(A*L)) := by
  have hp : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hu : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  let T := (L:ℝ)^(degree c)
  have ht : Real.exp (A+4*a) ≤ T := by
    refine hl.trans ?_
    unfold T
    exact le_self_pow₀ hu (by unfold degree; omega)
  have h : Real.exp ((4*a)*L) ≤ Real.exp (-(A*L)) * T^L := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le ht L) (Real.exp_pos _).le)
    rw [← Real.exp_nat_mul,← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  rw [div_le_iff₀ (by positivity),two_mul,pow_add,← mul_assoc _ (_ ^ L) (_ ^ L)]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- Markov's inequality for an orthogonal family, with the same moment
bound for the width and coordinate observables. -/
theorem sector_tail {ι E : Type*} [NormedAddCommGroup E]
    (hL : 240 ≤ L) (hl : Real.exp (A+4*a) ≤ L)
    (B S : Finset ι) (x : ι → E) (y : ι → ℝ) (bad : E)
    (hB : B ⊆ S) (he : ‖bad‖^2 = ∑ i ∈ B, ‖x i‖^2)
    (hy : ∀ i ∈ B, (L:ℝ)^(degree c) ≤ y i)
    (hm : (∑ i ∈ S, (y i ^ (2*L) * ‖x i‖)^2) ≤
      (Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^L)^2) :
    ‖bad‖ ≤ Real.exp (-(A*L)) := by
  have hp : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine le_trans ?_ (tail_exp hL hl c)
  rw [le_div_iff₀ (by positivity)]
  have h := (Moments.moment_tail L B S hB x y (by positivity) hy).trans hm
  rw [← he] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← pow_mul,show 2*L*2 = 4*L by ring,mul_comm]
  exact h

/-- Four times the per-sector bound covers both bad components, each
acted on by the difference of two isometries. Allow the same budget once
more for the good-region error, then sum over all pulses. -/
theorem two_sector_budget (hL : 240 ≤ L) (hM : M ≤ L^b) (A : ℝ) :
    (M:ℝ) * (5 * Real.exp (-((A+b+1)*L))) ≤ Real.exp (-(A*L)) := by
  have he : (L:ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have he₅ : 5 ≤ Real.exp L := by linarith [show (240:ℝ) ≤ L by exact_mod_cast hL]
  have hm : (M:ℝ) ≤ Real.exp L ^ b :=
    le_trans (by exact_mod_cast hM) (pow_le_pow_left₀ (by positivity) he b)
  refine (mul_le_mul hm (mul_le_mul_of_nonneg_right he₅ (Real.exp_pos _).le)
    (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem two_sector_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hL : 240 ≤ L) (hM : M ≤ L^b) (A : ℝ)
    (ideal compiled : ℕ → E →ₗᵢ[ℝ] E)
    (v u good width coordinate : ℕ → E)
    (hinit : u 0 = v 0)
    (hv : ∀ i < M, v (i+1) = ideal i (v i))
    (hu : ∀ i < M, u (i+1) = compiled i (u i))
    (hsplit : ∀ i < M, v i = good i + (width i + coordinate i))
    (hg : ∀ i < M, ‖compiled i (good i) - ideal i (good i)‖ ≤ Real.exp (-((A+b+1)*L)))
    (hw : ∀ i < M, ‖width i‖ ≤ Real.exp (-((A+b+1)*L)))
    (hz : ∀ i < M, ‖coordinate i‖ ≤ Real.exp (-((A+b+1)*L))) :
    ‖u M - v M‖ ≤ Real.exp (-(A*L)) := by
  let e := Real.exp (-((A+b+1)*L))
  have hlocal : ∀ i < M, ‖compiled i (v i) - v (i+1)‖ ≤ 5*e := by
    intro i hi
    rw [hv i hi,hsplit i hi]
    refine (Moments.total_pulse_error (compiled i) (ideal i) (good i)
      (width i + coordinate i) (hg i hi)).trans ?_
    have ht := (norm_add_le (width i) (coordinate i)).trans (add_le_add (hw i hi) (hz i hi))
    unfold e
    linarith
  have hiso : ∀ i < M, ∀ x y, ‖compiled i x - compiled i y‖ ≤ ‖x-y‖ := by
    intro i _ x y
    rw [← map_sub,LinearIsometry.norm_map]
  refine le_trans (Moments.compiled_error (M:=M) v u (fun i => compiled i)
    (fun _ => 5*e) hinit hu hiso hlocal) ?_
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using two_sector_budget hL hM A

end FourierSchur.HaarFinalParam

end
end

-- Pulse Coordinate Exponential
section

/-! # Exponentiating a bounded field on vector-valued L²
The series converges in L². A subsequence of its partial sums identifies
the result with the fibrewise exponential almost everywhere.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 380000
noncomputable section
namespace FourierSchur.PulseCoordinate
open MeasureTheory Filter NormedSpace
open scoped Classical Topology
variable {X H : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem exp_partials [CompleteSpace H] (A : H →L[ℂ] H) (w : H) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (i.factorial : ℂ)⁻¹ • ((A ^ i) w))
      atTop (𝓝 ((exp A) w)) := by
  let e := (ContinuousLinearMap.apply ℂ H w : (H →L[ℂ] H) →L[ℂ] H)
  exact (e.hasSum (exp_series_hasSum_exp' (𝕂:=ℂ) A)).tendsto_sum_nat

theorem exp_curve [CompleteSpace H] (A : H →L[ℂ] H) (f : ℝ → H)
    (hd : ∀ t, HasDerivAt f (A (f t)) t) (t : ℝ) :
    f t = exp (t • A) (f 0) := by
  let e := (ContinuousLinearMap.apply ℂ H (f 0) : (H →L[ℂ] H) →L[ℂ] H)
  have he (s : ℝ) : HasDerivAt (fun t : ℝ => exp (t • A) (f 0))
      (A (exp (s • A) (f 0))) s :=
    (e.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' A s)
  exact congrFun (ODE_solution_unique_univ (v:=fun _ => ⇑A) (s:=fun _ => Set.univ)
    (t₀:=0) (fun _ => A.lipschitz.lipschitzOnWith)
    (fun s => ⟨hd s,Set.mem_univ _⟩) (g:=fun u : ℝ => exp (u • A) (f 0))
    (fun s => ⟨he s,Set.mem_univ _⟩) (by simp)) t

def orbit (A : H →L[ℂ] H) (t : ℝ) (v : H) : H := exp (t • A) v

namespace BoundedField
variable (M : BoundedField X H μ)

theorem powers_ae (t : ℝ) (v : Lp H 2 μ) (i : ℕ) :
    ⇑(((t • M.mult)^i) v) =ᵐ[μ] fun x => ((t • M.op x)^i) (v x) := by
  induction i with
  | zero => simp
  | succ i ih =>
    let w := ((t • M.mult)^i) v
    simp only [pow_succ',mul_apply_eq_comp,smul_apply]
    filter_upwards [ih,M.mult_ae w,Lp.coeFn_smul t (M.mult w)] with x h a b
    rw [b,Pi.smul_apply,a]
    exact congrArg (fun y => t • M.op x y) h

theorem exp_ae [CompleteSpace H] (t : ℝ) (v : Lp H 2 μ) :
    ⇑(orbit M.mult t v) =ᵐ[μ] fun x => exp (t • M.op x) (v x) := by
  let s := fun i : ℕ => (i.factorial:ℂ)⁻¹ • (((t • M.mult)^i) v)
  have hs (n : ℕ) : ⇑(∑ i ∈ Finset.range n, s i) =ᵐ[μ] fun x =>
      ∑ i ∈ Finset.range n, (i.factorial:ℂ)⁻¹ • (((t • M.op x)^i) (v x)) := by
    filter_upwards [Lp.coeFn_finsetSum (Finset.range n) s,ae_all_iff.mpr (M.powers_ae t v),
      ae_all_iff.mpr (fun i : ℕ => Lp.coeFn_smul (i.factorial:ℂ)⁻¹ (((t • M.mult)^i) v))]
      with x a b c
    rw [a,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact (c i).trans (congrArg (fun y => (i.factorial:ℂ)⁻¹ • y) (b i))
  obtain ⟨ns,hm,ha⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (exp_partials (t • M.mult) v)).exists_seq_tendsto_ae
  filter_upwards [ha,ae_all_iff.mpr hs] with x a b
  exact tendsto_nhds_unique a (((exp_partials (t • M.op x) (v x)).comp hm.tendsto_atTop).congr
    (fun i => (b (ns i)).symm))

end BoundedField
end FourierSchur.PulseCoordinate

end
end

-- Schwartz Bounds Extend
section

/-! Unitary transport of a Schwartz automorphism to the position basis. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
namespace FourierSchur.SchwartzBounds
open MeasureTheory SchwartzMap

section Basis
variable {A V : Type} [Fintype A] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

def switch (A V : Type) [Fintype A] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (q : Bool) : SchwartzMap (A → ℝ) V ≃L[ℂ] SchwartzMap (A → ℝ) V :=
  if q then transform A V else ContinuousLinearEquiv.refl ℂ _

theorem switch_norm (q : Bool) (f : SchwartzMap (A → ℝ) V) :
    ‖(switch A V q f).toLp 2‖ = ‖f.toLp 2‖ := by
  cases q
  · rfl
  · rw [switch,if_pos rfl]
    exact transform_norm (A:=A) (V:=V) f

variable (q : Bool) (T : SchwartzMap (A → ℝ) V ≃L[ℂ] SchwartzMap (A → ℝ) V)

def transport : SchwartzMap (A → ℝ) V ≃L[ℂ] SchwartzMap (A → ℝ) V :=
  ((switch A V q).trans T).trans (switch A V q).symm

theorem transport_read (f : SchwartzMap (A → ℝ) V) :
    switch A V q (transport q T f) = T (switch A V q f) := by
  simp only [transport,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.apply_symm_apply]

theorem transport_norm (hT : ∀ f, ‖(T f).toLp 2‖ = ‖f.toLp 2‖) (f : SchwartzMap (A → ℝ) V) :
    ‖(transport q T f).toLp 2‖ = ‖f.toLp 2‖ := by
  rw [← switch_norm q (transport q T f),transport_read,hT,switch_norm]

end Basis

section Extension
variable {A V : Type} [Fintype A] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]
  (T : SchwartzMap (A → ℝ) V ≃L[ℂ] SchwartzMap (A → ℝ) V)
  (hT : ∀ f, ‖(T f).toLp 2‖ = ‖f.toLp 2‖)

def extendUnitary : Lp (α:=A → ℝ) V 2 ≃ₗᵢ[ℂ] Lp (α:=A → ℝ) V 2 :=
  T.toLinearEquiv.extendOfIsometry
    (toLpCLM ℂ (E:=A → ℝ) V 2 volume) (toLpCLM ℂ (E:=A → ℝ) V 2 volume)
    (denseRange_toLpCLM (p:=2) (E:=A → ℝ) (F:=V) (μ:=volume) ENNReal.ofNat_ne_top)
    (denseRange_toLpCLM (p:=2) (E:=A → ℝ) (F:=V) (μ:=volume) ENNReal.ofNat_ne_top) hT

theorem extendUnitary_toLp (f : SchwartzMap (A → ℝ) V) :
    extendUnitary T hT (f.toLp 2) = (T f).toLp 2 := by
  apply LinearMap.extendOfNorm_eq
  · exact SchwartzMap.denseRange_toLpCLM (p:=2) (E:=A → ℝ) (F:=V) (μ:=volume) ENNReal.ofNat_ne_top
  use 1
  intro g
  rw [one_mul]
  exact (hT g).le

end Extension

section Model
variable {A V : Type} [Fintype A] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- Joint specification on Schwartz functions and all of Hilbert space. -/
structure Realization (q : Bool) (B T : SchwartzMap (A → ℝ) V ≃L[ℂ] SchwartzMap (A → ℝ) V)
    (U : Lp (α:=A → ℝ) V 2 ≃ₗᵢ[ℂ] Lp (α:=A → ℝ) V 2) : Prop where
  conjugates : ∀ f, switch A V q (T f) = B (switch A V q f)
  exact_action : ∀ f, U (SchwartzMap.toLp f 2) = (T f).toLp 2
  preserves_norm : ∀ f, ‖(T f).toLp 2‖ = ‖f.toLp 2‖
  invariant :
    let S := Set.range (fun f : SchwartzMap (A → ℝ) V => f.toLp 2)
    U '' S = S

variable (q : Bool) (T : SchwartzMap (A → ℝ) V ≃L[ℂ] SchwartzMap (A → ℝ) V)
  (hT : ∀ f, ‖(T f).toLp 2‖ = ‖f.toLp 2‖)

def unitaryTransport : Lp (α:=A → ℝ) V 2 ≃ₗᵢ[ℂ] Lp (α:=A → ℝ) V 2 :=
  extendUnitary (transport q T) (transport_norm q T hT)

theorem transport_realization :
    Realization q T (transport q T) (unitaryTransport q T hT) := by
  have ht (f : SchwartzMap (A → ℝ) V) :
      unitaryTransport q T hT (f.toLp 2) = (transport q T f).toLp 2 :=
    extendUnitary_toLp (transport q T) (transport_norm q T hT) f
  refine ⟨transport_read q T,ht,transport_norm q T hT,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_,⟨f,rfl⟩,rfl⟩
    exact ⟨_,(ht f).symm⟩
  · rintro _ ⟨f,rfl⟩
    obtain ⟨g,rfl⟩ := (transport q T).surjective f
    exact ⟨_,⟨g,rfl⟩,ht g⟩

end Model

end FourierSchur.SchwartzBounds

end
end

-- Schwartz Bounds Fourier Paired
section

/-! The almost-everywhere relation is exactly the graph of the angular unitary. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace FourierSchur.SchwartzBounds
open MeasureTheory SchwartzMap FourierTransform WithLp
open scoped Real
variable {A V : Type} [Fintype A] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

theorem angular_paired (g : Lp V 2 (volume : Measure (A → ℝ))) :
    Paired g (angular A V g) := by
  apply DenseRange.induction_on (p:=fun g => Paired g (angular A V g))
    (denseRange_toLpCLM (p:=2) (E:=A → ℝ) (F:=V) (μ:=volume) ENNReal.ofNat_ne_top) g
  · exact closed_ae (angular A V) (cycles A V) (angular A V).continuous (cycles A V).continuous
      (frequency_qmp A) ((√(2*π))⁻¹ ^ Fintype.card A)
  intro f
  change Paired (f.toLp 2) (angular A V (f.toLp 2))
  rw [angular_toLp]
  have he : Lp.compMeasurePreserving ofLp (PiLp.volume_preserving_ofLp A) (f.toLp 2) =
      (pull A V f).toLp 2 := by
    apply Lp.ext
    refine (pull_ae (f.toLp 2)).trans (Filter.EventuallyEq.trans ?_
      (coeFn_toLp (pull A V f) 2 volume).symm)
    exact (PiLp.volume_preserving_ofLp A).quasiMeasurePreserving.ae (coeFn_toLp f 2 volume)
  have hs : cycles A V (f.toLp 2) = (𝓕 (pull A V f)).toLp 2 := by
    rw [← SchwartzMap.toLp_fourier_eq]
    exact congrArg (Lp.fourierTransformₗᵢ _ _) he
  unfold Paired
  rw [hs]
  filter_upwards [coeFn_toLp (transform A V f) 2 volume,
    (frequency_qmp A).ae (coeFn_toLp (𝓕 (pull A V f)) 2 volume)] with u hu hv
  rw [hu,hv,transform_apply]

theorem Paired.eq_angular {g h : Lp V 2 (volume : Measure (A → ℝ))}
    (hp : Paired g h) : h = angular A V g := by
  apply Lp.ext
  have hq := angular_paired g
  unfold Paired at hp hq
  filter_upwards [hp,hq] with x hx hy
  exact hx.trans hy.symm

end FourierSchur.SchwartzBounds

end
end
