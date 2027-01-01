import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import FourierSchur.Interactions.CollectiveOperators
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.ODE.ExistUnique

-- Two Groups Laplace
section

/-!
# Real rays of the Laplace transform

Differentiation and the endpoint terms used in the proof of F.3.
A function bounded on the open half-line need not have a limit at zero.
The extra factor of x makes the primitive continuous there.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsLaplace
open Filter Topology Set MeasureTheory

def kernel (g : ℝ → ℂ) (s x : ℝ) : ℂ := (Real.exp (-s*x) : ℂ) * g x

def moment (g : ℝ → ℂ) (s x : ℝ) : ℂ := -(x:ℂ) * kernel g s x

def lap (g : ℝ → ℂ) (s : ℝ) := ∫ x in Ioi (0:ℝ), kernel g s x

structure Bounded (g : ℝ → ℂ) : Prop where
  continuous : ContinuousOn g (Ioi (0:ℝ))
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ‖g x‖ ≤ C

variable {g : ℝ → ℂ} {s : ℝ}

theorem norm_kernel (g : ℝ → ℂ) (s x : ℝ) :
    ‖kernel g s x‖ = Real.exp (-s*x) * ‖g x‖ := by
  simp only [kernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

theorem norm_moment (g : ℝ → ℂ) (s : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ‖moment g s x‖ = x * Real.exp (-s*x) * ‖g x‖ := by
  rw [moment,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx,norm_kernel,
    mul_assoc]

theorem Bounded.measurable (h : Bounded g) (s : ℝ) :
    AEStronglyMeasurable (kernel g s) (volume.restrict (Ioi 0)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  exact (show Continuous (fun x => (Real.exp (-s*x):ℂ)) by fun_prop).continuousOn.mul h.continuous

theorem Bounded.integrable (h : Bounded g) (hs : 0 < s) :
    IntegrableOn (kernel g s) (Ioi 0) := by
  obtain ⟨C,hc,hb⟩ := h.bound
  refine Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0).mul_const C)
    (h.measurable s) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
  rw [norm_kernel]
  exact mul_le_mul_of_nonneg_left (hb x hx) (Real.exp_pos _).le

theorem measure_bound {a : ℝ} (ha : 0 < a) (C : ℝ) :
    IntegrableOn (fun x => x * Real.exp (-a*x) * C) (Ioi (0:ℝ)) := by
  have hh := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ) < 1)
    (by norm_num : (0:ℝ) < 1) ha
  simpa only [Real.rpow_one] using! hh.mul_const C

theorem kernel_deriv (g : ℝ → ℂ) (x a : ℝ) :
    HasDerivAt (fun s => kernel g s x) (moment g a x) a := by
  refine (((((hasDerivAt_id' a).fun_neg.mul_const x).exp).ofReal_comp).mul_const (g x)
    ).congr_deriv ?_
  simp only [kernel,moment,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_one]
  ring

theorem Bounded.lap_deriv (h : Bounded g) (hs : 0 < s) :
    IntegrableOn (moment g s) (Ioi 0) ∧
    HasDerivAt (lap g) (∫ x in Ioi (0:ℝ), moment g s x) s := by
  obtain ⟨C,hc,hb⟩ := h.bound
  have hh : (s/2) < s := by linarith
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := kernel g) (F' := moment g)
    (Ioi_mem_nhds hh) (.of_forall h.measurable) (h.integrable hs) ?_ ?_
    (measure_bound (half_pos hs) C) ?_
  · exact (show Continuous (fun x : ℝ => -(x:ℂ)) by fun_prop).aestronglyMeasurable.mul
      (h.measurable s)
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
    intro t ht
    rw [norm_moment _ _ hx.out.le]
    have he : -t*x ≤ -(s/2)*x := mul_le_mul_of_nonneg_right (neg_le_neg ht.out.le) hx.out.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hx.out.le)
      (hb x hx) (norm_nonneg _) (mul_nonneg hx.out.le (Real.exp_pos _).le)
  · exact .of_forall fun x a _ => kernel_deriv g x a

theorem Bounded.at_zero (h : Bounded g) (s : ℝ) :
    ContinuousWithinAt (moment g s) (Ici 0) 0 := by
  obtain ⟨C,hc,hb⟩ := h.bound
  have h0 : moment g s 0 = 0 := by simp [moment]
  unfold ContinuousWithinAt
  rw [h0,tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun x => x * Real.exp (-s*x) * C) (𝓝[≥] (0:ℝ)) (𝓝 0) := by
    simpa using (show Continuous (fun x => x * Real.exp (-s*x) * C) by fun_prop
      ).continuousWithinAt (x:=(0:ℝ)) (s:=Ici 0) |>.tendsto
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [norm_moment g s hx.out]
  rcases hx.out.eq_or_lt with rfl|hx'
  · simp
  exact mul_le_mul_of_nonneg_left (hb x hx') (by positivity)

theorem Bounded.at_infinity (h : Bounded g) (hs : 0 < s) :
    Tendsto (moment g s) atTop (𝓝 0) := by
  obtain ⟨C,hc,hb⟩ := h.bound
  have ht : Tendsto (fun x => x * Real.exp (-s*x) * C) atTop (𝓝 0) := by
    simpa [Real.rpow_one,neg_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) s hs).mul_const C
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [norm_moment g s hx.le]
  exact mul_le_mul_of_nonneg_left (hb x hx) (by positivity)

end FourierSchur.TwoGroupsLaplace

end
end

-- Transport Bracket
section

/-!
# Masked commutator expansion for Lemma F.6

The degree counts collective matrices and the cost counts summands with
absolute scalar coefficients. Left and right diagonal contractions cost
nothing. In the normalized convention δ = D⁻¹, the Hamiltonian times δ
is a degree-two trace and each adjoint action has degree increment one.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TransportBracket
open Collective Matrix
variable {S I R : Type} [Fintype S] [Fintype I] [Ring R] [Algebra ℂ R]

def Signed (p : S → ℂ) : Prop := ∀ i, p i = 0 ∨ p i = 1 ∨ p i = -1

omit [Fintype S] in
theorem Signed.mul {p q : S → ℂ} (hp : Signed p) (hq : Signed q) : Signed (p * q) := by
  intro i
  rcases hp i with h|h|h <;> rcases hq i with g|g|g <;> simp [h,g]

def Small (a : I → ℂ) : Prop := ∀ i, ‖a i‖ ≤ 1

def dress (a b : I → ℂ) (M : Matrix I I R) : Matrix I I R :=
  Matrix.of fun i j => (a i * b j) • M i j

def factor (E : S → I → I → R) (δ : ℂ) (p : S → ℂ) : Matrix I I R :=
  Matrix.of fun i j => δ • mask E Finset.univ p i j

def ham (E : S → I → I → R) (δ : ℂ) (p q : S → ℂ) (a b : I → ℂ) : R :=
  δ • coupled (fun i j => a j * b i) (mask E Finset.univ p) (mask E Finset.univ q)

def delta (x : R) (M : Matrix I I R) : Matrix I I R :=
  Matrix.of fun i j => bracket x (M i j)

inductive Cost (E : S → I → I → R) (δ : ℂ) : ℕ → ℝ → Matrix I I R → Prop
  | base {p : S → ℂ} (hp : Signed p) : Cost E δ 1 1 (factor E δ p)
  | diag {n c M} {a b : I → ℂ} (ha : Small a) (hb : Small b)
      (h : Cost E δ n c M) : Cost E δ n c (dress a b M)
  | add {n c d M N} (h : Cost E δ n c M) (g : Cost E δ n d N) :
      Cost E δ n (c + d) (M + N)
  | sub {n c d M N} (h : Cost E δ n c M) (g : Cost E δ n d N) :
      Cost E δ n (c + d) (M - N)
  | mul {n m c d M N} (h : Cost E δ n c M) (g : Cost E δ m d N) :
      Cost E δ (n+m) (c*d) (M*N)
  | average {J : Type} [Fintype J] {n c} {M : J → Matrix I I R} {t : J → ℂ}
      (hc : 0 ≤ c) (ht : ∑ j, ‖t j‖ ≤ 1) (h : ∀ j, Cost E δ n c (M j)) :
      Cost E δ n c (∑ j, t j • M j)

inductive Generator (E : S → I → I → R) (δ : ℂ) : R → Prop
  | pair {p q : S → ℂ} {a b : I → ℂ} (hp : Signed p) (hq : Signed q)
      (hd : ∀ i, p i * q i = 0) (ha : Small a) (hb : Small b) :
      Generator E δ (ham E δ p q a b)
  | average {J : Type} [Fintype J] {x : J → R} {t : J → ℂ}
      (ht : ∑ j, ‖t j‖ ≤ 1) (h : ∀ j, Generator E δ (x j)) :
      Generator E δ (∑ j, t j • x j)

variable {E : S → I → I → R} {δ : ℂ} {n : ℕ} {c : ℝ} {M : Matrix I I R}

theorem Cost.nonneg (h : Cost E δ n c M) : 0 ≤ c := by
  induction h with
  | base => exact zero_le_one
  | diag _ _ _ ih => exact ih
  | add _ _ ih ig | sub _ _ ih ig => exact add_nonneg ih ig
  | mul _ _ ih ig => exact mul_nonneg ih ig
  | average hc _ _ _ => exact hc

theorem ham_trace (E : S → I → I → R) (δ : ℂ) (p q : S → ℂ) (a b : I → ℂ) :
    δ • ham E δ p q a b =
      (factor E δ p * dress a b (factor E δ q)).trace := by
  simp only [ham,coupled,factor,dress, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.of_apply, Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem Generator.trace {x : R} (h : Generator E δ x) :
    ∃ M : Matrix I I R, Cost E δ 2 1 M ∧ δ • x = M.trace := by
  induction h with
  | pair hp hq hd ha hb =>
    refine ⟨_, ?_, ham_trace _ _ _ _ _ _⟩
    simpa only [mul_one] using (Cost.base (E := E) (δ := δ) hp).mul
      ((Cost.base hq).diag ha hb)
  | @average J _ x t ht h ih =>
    choose N hN he using ih
    refine ⟨_, Cost.average zero_le_one ht hN, ?_⟩
    rw [Matrix.trace_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_comm,he,Matrix.trace_smul]

omit [Algebra ℂ R] in
theorem delta_trace (x : R) (M : Matrix I I R) :
    bracket x M.trace = (delta x M).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,bracket_sum_right,delta,Matrix.of_apply]

omit [Algebra ℂ R] in
theorem delta_mul (x : R) (M N : Matrix I I R) :
    delta x (M*N) = delta x M * N + M * delta x N := by
  ext i j
  simp only [delta, Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply,bracket_sum_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold bracket
  noncomm_ring

omit [Fintype I] [Algebra ℂ R] in
theorem delta_add (x : R) (M N : Matrix I I R) :
    delta x (M+N) = delta x M + delta x N := by
  ext i j
  simp only [delta,Matrix.add_apply,Matrix.of_apply,bracket]
  noncomm_ring

omit [Fintype I] [Algebra ℂ R] in
theorem delta_sub (x : R) (M N : Matrix I I R) :
    delta x (M-N) = delta x M - delta x N := by
  ext i j
  simp only [delta,Matrix.sub_apply,Matrix.of_apply,bracket]
  noncomm_ring

omit [Fintype I] in
theorem delta_dress (x : R) (a b : I → ℂ) (M : Matrix I I R) :
    delta x (dress a b M) = dress a b (delta x M) := by
  ext i j
  simp only [delta,dress,Matrix.of_apply,bracket,mul_smul_comm,smul_mul_assoc,smul_sub]

omit [Fintype I] in
theorem delta_average {J : Type} [Fintype J] (x : R) (t : J → ℂ) (N : J → Matrix I I R) :
    delta x (∑ j, t j • N j) = ∑ j, t j • delta x (N j) := by
  ext i k
  simp only [delta, Matrix.of_apply,Matrix.sum_apply, Matrix.smul_apply,
    bracket,Finset.mul_sum, Finset.sum_mul, mul_smul_comm,smul_mul_assoc,smul_sub,Finset.sum_sub_distrib]

omit [Fintype I] in
theorem delta_sum_left {J : Type} [Fintype J] (x : J → R) (t : J → ℂ) (N : Matrix I I R) :
    delta (∑ j, t j • x j) N = ∑ j, t j • delta (x j) N := by
  ext i k
  simp only [delta, Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,
    bracket_sum_left,bracket_scale_left]

variable [DecidableEq I]

structure Laws (E : S → I → I → R) : Prop where
  unit : ∀ c, UnitsLaw (E c)
  independent : ∀ c d, c ≠ d → Independent (E c) (E d)

omit [DecidableEq I] in
theorem product_formula (E : S → I → I → R) (δ : ℂ) (p q : S → ℂ)
    (a b : I → ℂ) (i j : I) :
    (factor E δ p * dress a b (factor E δ q) -
      dress a b (factor E δ q) * factor E δ p) i j =
      (δ*δ) • alphabetBracket (mask E Finset.univ p)
        (weighted (fun u v => a v * b u) (mask E Finset.univ q)) i j := by
  simp only [factor, dress, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
    alphabetBracket, compose, weighted, smul_sub, Finset.smul_sum,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1 <;> refine Finset.sum_congr rfl fun u _ => ?_ <;> congr 1 <;> ring

theorem delta_factor (hE : Laws E) (p q v : S → ℂ) (hd : ∀ i, p i * q i = 0)
    (a b : I → ℂ) (δ : ℂ) :
    delta (ham E δ p q a b) (factor E δ v) =
      (factor E δ (p*v) * dress a b (factor E δ q) -
        dress a b (factor E δ q) * factor E δ (p*v)) +
      (factor E δ (q*v) * dress b a (factor E δ p) -
        dress b a (factor E δ p) * factor E δ (q*v)) := by
  ext i j
  rw [Matrix.add_apply, product_formula,product_formula]
  simp only [delta,ham,factor,Matrix.of_apply]
  rw [bracket_scales,masked_derivation hE.unit hE.independent _ p q v (fun u _ => hd u),smul_add]
  simp only [show (fun u v => a u * b v) = (fun u v => b v * a u) from
    funext fun u => funext fun v => mul_comm _ _]

theorem Generator.factor_cost (hE : Laws E) {x : R} (h : Generator E δ x)
    {v : S → ℂ} (hv : Signed v) :
    Cost E δ 2 4 (delta x (factor E δ v)) := by
  induction h with
  | pair hp hq hd ha hb =>
    rw [delta_factor hE _ _ _ hd]
    have A := Cost.base (E := E) (δ := δ) (hp.mul hv)
    have B := (Cost.base (E := E) (δ := δ) hq).diag ha hb
    have C := Cost.base (E := E) (δ := δ) (hq.mul hv)
    have D := (Cost.base (E := E) (δ := δ) hp).diag hb ha
    have h := ((A.mul B).sub (B.mul A)).add ((C.mul D).sub (D.mul C))
    norm_num at h
    exact h
  | average ht _ ih =>
    rw [delta_sum_left]
    exact Cost.average (by norm_num) ht ih

theorem Cost.differentiate (hE : Laws E) {x : R} (hx : Generator E δ x)
    (h : Cost E δ n c M) : Cost E δ (n+1) (4*n*c) (delta x M) := by
  induction h with
  | base hp => simpa using hx.factor_cost hE hp
  | diag ha hb _ ih =>
    rw [delta_dress]
    exact ih.diag ha hb
  | add _ _ ih ig =>
    rw [delta_add,mul_add]
    exact ih.add ig
  | sub _ _ ih ig =>
    rw [delta_sub,mul_add]
    exact ih.sub ig
  | @mul n m c d M N h g ih ig =>
    rw [delta_mul, show 4 * ((n+m : ℕ) : ℝ) * (c * d) =
      (4*n*c)*d + c*(4*m*d) by push_cast; ring]
    have h₁ := ih.mul g
    rw [show n+1+m = n+m+1 by omega] at h₁
    exact h₁.add (h.mul ig)
  | average hc ht h ih =>
    rw [delta_average]
    exact Cost.average (by positivity) ht ih

def nested (x : R) (l : List R) := l.foldr bracket x

theorem nested_trace (hE : Laws E) {x : R} (hx : Generator E δ x)
    (l : List R) (hl : ∀ y ∈ l, Generator E δ y) :
    ∃ N : Matrix I I R,
      Cost E δ (l.length+2) (4^l.length * (l.length+1).factorial) N ∧
      δ • nested x l = N.trace := by
  induction l with
  | nil =>
    simpa [nested] using hx.trace
  | cons a l ih =>
    obtain ⟨N,hN,he⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    refine ⟨delta a N, ?_, ?_⟩
    · rw [List.length_cons,pow_succ,Nat.factorial_succ,Nat.cast_mul]
      convert hN.differentiate hE (hl a (List.mem_cons_self ..)) using 1
      push_cast
      ring
    · change δ • bracket a (nested x l) = _
      rw [← delta_trace, ← he]
      simp only [bracket,mul_smul_comm,smul_mul_assoc,smul_sub]

end FourierSchur.TransportBracket

end
end

-- Dyadic Counts
section

/-! # Exact capacities and level count in Lemma F.6 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DyadicCounts
open FourierSchur.Dyadic Finset

/-- The unpadded number of pairs in level d. -/
def blocks (n : ℕ) (d : Fin n) : ℕ := 2^(n-1-d.val)

theorem children_cover (n : ℕ) (d : Fin n) :
    2 * blocks n d * 2^d.val = 2^n := by
  rw [blocks, ← pow_succ', ← pow_add]
  congr 1
  omega

theorem interval_criterion (x z d : ℕ) :
    x / 2^d = z ↔ x ∈ Ico (z*2^d) ((z+1)*2^d) := by
  rw [Finset.mem_Ico, ← Nat.le_div_iff_mul_le (by positivity : 0 < 2^d),
      ← Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^d)]
  omega

def half (n : ℕ) (d : Fin n) (z : ℕ) : Finset (Fin (2^n)) :=
  univ.filter fun i => i.val / 2^d.val = z

theorem half_image (n : ℕ) (d : Fin n) (z : ℕ) (hz : z < 2*blocks n d) :
    (half n d z).image Fin.val = Ico (z*2^d.val) ((z+1)*2^d.val) := by
  ext x
  rw [mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact (interval_criterion ..).mp (mem_filter.mp hi).2
  · intro hx
    have hlo := (Finset.mem_Ico.mp hx).2
    have hi : x < 2^n := hlo.trans_le ((Nat.mul_le_mul_right _ hz).trans_eq (children_cover n d))
    exact ⟨⟨x,hi⟩,mem_filter.mpr ⟨mem_univ _,(interval_criterion ..).mpr hx⟩,rfl⟩

theorem half_card (n : ℕ) (d : Fin n) (z : ℕ) (hz : z < 2*blocks n d) :
    (half n d z).card = 2^d.val := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective,half_image n d z hz,
      Nat.card_Ico, Nat.add_mul, one_mul]
  exact Nat.add_sub_cancel_left _ _

theorem half_empty (n : ℕ) (d : Fin n) (z : ℕ) (hz : 2*blocks n d ≤ z) :
    half n d z = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  have he : i.val / 2^d.val < 2 * blocks n d :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^d.val)).mpr
      ((children_cover n d).symm ▸ i.isLt)
  omega

theorem left_count (n : ℕ) (d : Fin n) (a : Fin (2^n)) :
    (univ.filter fun i => p n d a i ≠ 0).card = if a.val < blocks n d then 2^d.val else 0 := by
  have he : (univ.filter fun i => p n d a i ≠ 0) = half n d (2*a.val) := by
    ext i
    simp [p,half]
  rw [he]
  split
  · exact half_card n d _ (by omega)
  · rw [half_empty n d _ (by omega),card_empty]

theorem right_count (n : ℕ) (d : Fin n) (a : Fin (2^n)) :
    (univ.filter fun i => q n d a i ≠ 0).card = if a.val < blocks n d then 2^d.val else 0 := by
  have he : (univ.filter fun i => q n d a i ≠ 0) = half n d (2*a.val+1) := by
    ext i
    simp [q,half]
  rw [he]
  split
  · exact half_card n d _ (by omega)
  · rw [half_empty n d _ (by omega),card_empty]

theorem level_complete (n : ℕ) (d : Fin n) (i : Fin (2^n)) :
    ∃! a : Fin (2^n), p n d a i ≠ 0 ∨ q n d a i ≠ 0 := by
  let a : Fin (2^n) := ⟨(i.val / 2^d.val) / 2,
    (Nat.div_le_self _ _).trans_lt ((Nat.div_le_self _ _).trans_lt i.isLt)⟩
  refine ⟨a,?_,?_⟩
  · simp only [p,q,a,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not]
    omega
  · intro b hb
    simp only [p,q,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not] at hb
    apply Fin.ext
    simp only [a]
    omega

theorem geometric_count (n : ℕ) : (∑ d ∈ range n, 2^d) + 1 = (2:ℕ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    omega

/-- There are exactly 2^n−1 nonempty dyadic rectangles across all levels. -/
theorem total_count (n : ℕ) : (∑ d : Fin n, blocks n d) + 1 = 2^n := by
  calc
    _ = (∑ d ∈ range n, 2^(n-1-d)) + 1 :=
      congrArg (· + 1) (Fin.sum_univ_eq_sum_range (fun d => 2^(n-1-d)) n)
    _ = _ := by
      rw [Finset.sum_range_reflect (fun d => (2:ℕ)^d) n,geometric_count]

/-- Across one simultaneous layer the total occupied capacity is 2^n. -/
theorem layer_count (n : ℕ) (d : Fin n) :
    (∑ _a : Fin (blocks n d), (2^d.val + 2^d.val)) = 2^n := by
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [← two_mul,← mul_assoc,mul_comm _ 2,children_cover]

/-- Non-power-of-two lengths, including the exact exponent budget. -/
theorem padded_length {m : ℕ} (hm : 0 < m) :
    m ≤ 2 ^ Nat.clog 2 m ∧ 2 ^ Nat.clog 2 m ≤ 2*m := by
  refine ⟨Nat.le_pow_clog (by decide) _, ?_⟩
  by_cases h : m = 1
  · simp [h]
  · have h' : 1 < m := by omega
    have hp := Nat.clog_pos (by decide : 1 < 2) h'
    have hl := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h'
    calc
      _ = 2 * 2^(Nat.clog 2 m).pred := by rw [← pow_succ',show (Nat.clog 2 m).pred + 1 = Nat.clog 2 m from Nat.succ_pred_eq_of_pos hp]
      _ ≤ _ := Nat.mul_le_mul_left _ hl.le

theorem levels_budget {m : ℕ} (hm : 0 < m) {c L : ℝ} (h : (m:ℝ) ≤ Real.exp (c*L)) :
    (Nat.clog 2 m : ℝ) ≤ c*L/Real.log 2 + 1 := by
  have hp : (0:ℝ) < m := by positivity
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hlog : Real.log m ≤ c*L := (Real.log_le_log hp h).trans_eq (Real.log_exp _)
  have hb : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) h1
  rw [← Real.natCeil_logb_natCast, Nat.cast_ofNat]
  exact (Nat.ceil_lt_add_one hn).le.trans
    (add_le_add (div_le_div_of_nonneg_right hlog hb.le) le_rfl)
end FourierSchur.DyadicCounts

end
end

-- Sign Average
section

/-!
# Independent signs for disjoint block pairs (Lemma F.6)

The finite average is over one Boolean per pair of halves. The same sign
appears on both halves, so that precisely the matched couplings survive.
The interaction algebra need not commute.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SignAverage
open FourierSchur.Collective Finset

variable {A S I R : Type*} [Fintype A]

def signed (z : ℂ) : Prop := z = 0 ∨ z = 1 ∨ z = -1

def χ (ε : A → Bool) (a : A) : ℂ := Moments.signAt ε a

def signs (p : A → S → ℂ) (ε : A → Bool) (i : S) : ℂ :=
  ∑ a, χ ε a * p a i

theorem signs_signed (p : A → S → ℂ) (h : ∀ a i, signed (p a i))
    (hu : ∀ a b i, p a i ≠ 0 → p b i ≠ 0 → a = b)
    (ε : A → Bool) (i : S) : signed (signs p ε i) := by
  classical
  by_cases hs : ∃ a, p a i ≠ 0
  · obtain ⟨a, ha⟩ := hs
    rw [signs, sum_eq_single a]
    · rcases h a i with e|e|e <;> cases hb : ε a <;>
        simp [χ, Moments.signAt, hb, e, signed]
    · intro b _ hba
      have e : p b i = 0 := by
        by_contra eb
        exact hba (hu _ _ _ eb ha)
      rw [e, mul_zero]
    · simp
  · push Not at hs
    simp [signs, hs, signed]

theorem signs_disjoint (p q : A → S → ℂ) (h : ∀ a b i, p a i * q b i = 0)
    (ε : A → Bool) (i : S) : signs p ε i * signs q ε i = 0 := by
  simp only [signs, sum_mul, mul_sum]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  rw [mul_mul_mul_comm, h b a i, mul_zero]

variable [DecidableEq A]

def weight (_ : A → Bool) : ℂ := (Fintype.card (A → Bool) : ℂ)⁻¹

theorem weight_norm (A : Type*) [Fintype A] [DecidableEq A] :
    (∑ ε : A → Bool, ‖weight ε‖) ≤ 1 := by
  simp only [weight, norm_inv, Complex.norm_natCast, sum_const, card_univ, nsmul_eq_mul]
  exact le_of_eq (mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := A → Bool)))

theorem covariance (a b : A) :
    (∑ ε : A → Bool, weight ε * (χ ε a * χ ε b)) = if a = b then 1 else 0 := by
  have hg := congrArg Complex.ofReal (Moments.diagonal_sign_pair a b)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
    Complex.ofReal_natCast, Complex.ofReal_zero] at hg
  unfold weight χ
  rw [← mul_sum, hg]
  split
  · exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := A → Bool))
  · rw [mul_zero]

variable [Ring R] [Algebra ℂ R]

theorem sign_product (X Y : A → R) :
    (∑ ε : A → Bool, weight ε •
      ((∑ a, χ ε a • X a) * (∑ b, χ ε b • Y b))) = ∑ a, X a * Y a := by
  simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp_rw [← sum_smul, covariance]
  simp

variable [Fintype S] [Fintype I]

omit [DecidableEq A] [Fintype I] in
theorem mask_signs (E : S → I → I → R) (p : A → S → ℂ) (ε : A → Bool) (i j : I) :
    mask E univ (signs p ε) i j = ∑ a, χ ε a • mask E univ (p a) i j := by
  simp only [mask, signs, sum_smul, mul_smul, smul_sum]
  rw [sum_comm]

theorem average (E : S → I → I → R) (w : I → I → ℂ) (p q : A → S → ℂ) :
    (∑ a, coupled w (mask E univ (p a)) (mask E univ (q a))) =
      ∑ ε : A → Bool, weight ε •
        coupled w (mask E univ (signs p ε)) (mask E univ (signs q ε)) := by
  simp only [coupled, smul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset (A → Bool)))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_comm (s := (univ : Finset (A → Bool)))]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [mask_signs, smul_comm (weight _) (w i j), ← smul_sum, sign_product]

end FourierSchur.SignAverage

end
end

-- Infinity
section

/-! # Lemma F.1 at infinity

After conjugation by the integral-spectrum frame the generator has a
constant part B and two oscillating modes. The primitive of these modes is
uniformly bounded. In reciprocal coordinates t, subtracting the boundary
term t exp(log(t) B) T(1/t) U(1/t) cancels every singular derivative.
The remaining derivative is bounded by a quadratic polynomial in the
residue norms, with no dependence on dimension.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Infinity
open Filter Topology NormedSpace FourierSchur.Transport

variable {A : Type*} [CStarAlgebra A]

def field (B P Q : A) (x : ℝ) : A := B + cis x • P + cis (-x) • Q

def primitive (P Q : A) (x : ℝ) : A :=
  (cis x * (-Complex.I)) • P + (cis (-x) * Complex.I) • Q

def frame (B : A) (t : ℝ) : A := exp (Real.log t • B)

def framed (B : A) (U : ℝ → A) (t : ℝ) : A := frame B t * U t⁻¹

def correction (B P Q : A) (U : ℝ → A) (t : ℝ) : A :=
  frame B t * (t • primitive P Q t⁻¹) * U t⁻¹

def remainder (B P Q : A) (x : ℝ) : A :=
  primitive P Q x * field B P Q x - B * primitive P Q x - primitive P Q x

theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

theorem primitive_bound (P Q : A) (x : ℝ) :
    ‖primitive P Q x‖ ≤ ‖P‖ + ‖Q‖ := by
  unfold primitive
  refine (norm_add_le _ _).trans ?_
  simp [norm_smul, norm_cis]

theorem field_bound (B P Q : A) (x : ℝ) :
    ‖field B P Q x‖ ≤ ‖B‖ + ‖P‖ + ‖Q‖ := by
  unfold field
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_) <;>
    simp [norm_smul, norm_cis]

theorem remainder_bound (B P Q : A) (x : ℝ) :
    ‖remainder B P Q x‖ ≤ (‖P‖ + ‖Q‖) * (1 + 2 * ‖B‖ + ‖P‖ + ‖Q‖) := by
  have ht := primitive_bound P Q x
  have h₁ := (norm_mul_le (primitive P Q x) (field B P Q x)).trans
    (mul_le_mul ht (field_bound B P Q x) (norm_nonneg _) (by positivity))
  have h₂ := (norm_mul_le B (primitive P Q x)).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg B))
  unfold remainder
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) ht).trans ?_)
  exact le_of_eq (by ring)

theorem positive_mode (x : ℝ) :
    HasDerivAt (fun y => cis y * (-Complex.I)) (cis x) x := by
  have h := (((hasDerivAt_id' x).ofReal_comp.mul_const Complex.I).cexp).mul_const (-Complex.I)
  refine h.congr_deriv ?_
  simp [cis, mul_assoc]

theorem negative_mode (x : ℝ) :
    HasDerivAt (fun y => cis (-y) * Complex.I) (cis (-x)) x := by
  have h := (((hasDerivAt_id' x).fun_neg.ofReal_comp.mul_const Complex.I).cexp).mul_const Complex.I
  refine h.congr_deriv ?_
  simp [cis, mul_assoc]

theorem primitive_deriv (B P Q : A) (x : ℝ) :
    HasDerivAt (primitive P Q) (field B P Q x - B) x := by
  refine (((positive_mode x).smul_const P).fun_add
    ((negative_mode x).smul_const Q)).congr_deriv ?_
  unfold field
  abel

theorem frame_unitary (B : A) (hB : star B = -B) (t : ℝ) : frame B t ∈ unitary A := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, hB, star_trivial, smul_neg]

theorem frame_deriv (B : A) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (frame B) (t⁻¹ • (frame B t * B)) t := by
  exact (hasDerivAt_exp_smul_const B (Real.log t)).scomp t (Real.hasDerivAt_log ht.ne')

theorem reciprocal_deriv (U : ℝ → A) {t : ℝ} (ht : 0 < t) (H : A)
    (hu : HasDerivAt U ((t⁻¹)⁻¹ • (H * U t⁻¹)) t⁻¹) :
    HasDerivAt (fun u : ℝ => U u⁻¹) (-(t⁻¹) • (H * U t⁻¹)) t := by
  refine (hu.scomp t (hasDerivAt_inv ht.ne')).congr_deriv ?_
  rw [smul_smul, inv_inv, show -(t^2)⁻¹ * t = -(t⁻¹) by field_simp]

theorem scaled_primitive_deriv (B P Q : A) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => u • primitive P Q u⁻¹)
      (primitive P Q t⁻¹ - t⁻¹ • (field B P Q t⁻¹ - B)) t := by
  have h := (primitive_deriv B P Q t⁻¹).scomp t (hasDerivAt_inv ht.ne')
  refine ((hasDerivAt_id' t).fun_smul h).congr_deriv ?_
  rw [smul_smul, show t * -(t^2)⁻¹ = -(t⁻¹) by field_simp, neg_smul, one_smul]
  simp only [Function.comp_apply]
  abel

/-- Exact cancellation of the reciprocal-time singularities in the product rule. -/
theorem cancellation (W B H T V : A) {t : ℝ} (ht : 0 < t) :
    (t⁻¹ • (W*B) * V + W * (-(t⁻¹) • (H*V))) -
      ((t⁻¹ • (W*B) * (t • T) + W * (T - t⁻¹ • (H-B))) * V +
        W * (t • T) * (-(t⁻¹) • (H*V))) =
      W * (T*H - B*T - T) * V := by
  simp only [neg_smul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_smul,
    inv_mul_cancel₀ ht.ne', mul_inv_cancel₀ ht.ne', one_smul, mul_sub, sub_mul,
    add_mul, mul_assoc, smul_sub]
  abel

theorem compensated_deriv (B P Q : A) (U : ℝ → A) {t : ℝ} (ht : 0 < t)
    (hd : HasDerivAt U ((t⁻¹)⁻¹ • (field B P Q t⁻¹ * U t⁻¹)) t⁻¹) :
    HasDerivAt (framed B U - correction B P Q U)
      (frame B t * remainder B P Q t⁻¹ * U t⁻¹) t := by
  have hW := frame_deriv B ht
  have hV := reciprocal_deriv U ht (field B P Q t⁻¹) hd
  have hT := scaled_primitive_deriv B P Q ht
  refine ((hW.fun_mul hV).sub ((hW.fun_mul hT).fun_mul hV)).congr_deriv ?_
  exact cancellation _ _ _ _ _ ht

theorem sandwich_norm {W V : A} (hW : W ∈ unitary A) (hV : V ∈ unitary A) (Z : A) :
    ‖W * Z * V‖ = ‖Z‖ := by
  exact (CStarRing.norm_mul_coe_unitary (W*Z) ⟨V,hV⟩).trans
    (CStarRing.norm_coe_unitary_mul ⟨W,hW⟩ Z)

theorem correction_bound (B P Q : A) (U : ℝ → A) (hB : star B = -B) {t : ℝ}
    (ht : 0 < t) (hU : U t⁻¹ ∈ unitary A) :
    ‖correction B P Q U t‖ ≤ (‖P‖ + ‖Q‖) * t := by
  rw [correction, sandwich_norm (frame_unitary B hB t) hU, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht, mul_comm _ t]
  exact mul_le_mul_of_nonneg_left (primitive_bound P Q _) ht.le

/-- The infinite regularized endpoint in F.1, in reciprocal coordinates.
The explicit quadratic bound applies to every unitary solution with skew
constant residue and first positive and negative modes. -/
theorem infinite_endpoint (B P Q : A) (U : ℝ → A) (hB : star B = -B)
    (hu : ∀ x : ℝ, 0 < x → U x ∈ unitary A)
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt U (x⁻¹ • (field B P Q x * U x)) x) :
    ∃ u ∈ unitary A, Tendsto (framed B U) (𝓝[>] 0) (𝓝 u) ∧
      ∀ t ∈ Set.Ioc (0 : ℝ) (1/2), ‖framed B U t - u‖ ≤
        ((‖P‖ + ‖Q‖) * (2 + 2*‖B‖ + ‖P‖ + ‖Q‖)) * t := by
  have he : (‖P‖ + ‖Q‖) * (2 + 2*‖B‖ + ‖P‖ + ‖Q‖) =
      ‖P‖ + ‖Q‖ + (‖P‖ + ‖Q‖) * (1 + 2*‖B‖ + ‖P‖ + ‖Q‖) := by ring
  rw [he]
  refine compensated_endpoint isClosed_unitary (by norm_num) (by positivity)
    (framed B U) (correction B P Q U) ?_ ?_ ?_
  · intro t ht
    exact (unitary A).mul_mem (frame_unitary B hB t) (hu t⁻¹ (inv_pos.mpr ht.1))
  · intro t ht
    exact correction_bound B P Q U hB ht.1 (hu t⁻¹ (inv_pos.mpr ht.1))
  · intro t ht
    refine ⟨_,compensated_deriv B P Q U ht.1 (hd t⁻¹ (inv_pos.mpr ht.1)),?_⟩
    rw [sandwich_norm (frame_unitary B hB t) (hu t⁻¹ (inv_pos.mpr ht.1))]
    exact remainder_bound _ _ _ _

end FourierSchur.Infinity

end
end

-- Phase Log
section

/-!
# The global phase logarithm in Lemma 6.4

Unit modulus is only assumed on the real interval [-1,0]. Reflection
precludes zeros throughout the star-shaped domain. A continuous lift
through the exponential becomes holomorphic in local logarithm charts.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PhaseLog
open Transport Set Metric Filter
open scoped ComplexConjugate Topology Real

variable {K : ℝ} {f L : ℂ → ℂ}

theorem omega_open (K : ℝ) : IsOpen (Ω K) := by
  have h₁ : IsOpen {z : ℂ | ‖z‖ < 2} := isOpen_lt continuous_norm continuous_const
  have h₂ : IsOpen {z : ℂ | |z.im| < |z.re|} :=
    isOpen_lt Complex.continuous_im.abs Complex.continuous_re.abs
  exact (h₁.inter h₂).union (isOpen_lt continuous_norm continuous_const)

theorem omega_zero (hK : 0 < K) : (0 : ℂ) ∈ Ω K := by
  right
  rw [norm_zero]
  positivity

theorem omega_real (hK : 0 < K) {a : ℝ} (ha : a ∈ Icc (-1:ℝ) 0) : (a : ℂ) ∈ Ω K := by
  by_cases h : a = 0
  · simpa only [h,Complex.ofReal_zero] using omega_zero hK
  left
  rw [Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_im,abs_zero,Complex.ofReal_re]
  exact ⟨(abs_lt.mpr ⟨by linarith [ha.1],by linarith [ha.2]⟩),abs_pos.mpr h⟩

theorem omega_conj {z : ℂ} (hz : z ∈ Ω K) : conj z ∈ Ω K := by
  simpa [Ω] using hz

theorem omega_star (hK : 0 < K) : StarConvex ℝ (0 : ℂ) (Ω K) := by
  apply starConvex_zero_iff.mpr
  intro z hz a ha hb
  rcases ha.eq_or_lt with e|ha
  · rw [← e,zero_smul]
    exact omega_zero hK
  have hn : ‖a • z‖ ≤ ‖z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact mul_le_of_le_one_left (norm_nonneg _) hb
  rcases hz with ⟨h₁,h₂⟩ | h₃
  · refine Or.inl ⟨hn.trans_lt h₁,?_⟩
    simp only [Complex.smul_im, Complex.smul_re, smul_eq_mul, abs_mul,abs_of_pos ha]
    exact mul_lt_mul_of_pos_left h₂ ha
  · exact Or.inr (hn.trans_lt h₃)

theorem omega_connected (hK : 0 < K) : IsPreconnected (Ω K) :=
  ((omega_star hK).isPathConnected (omega_zero hK)).isConnected.isPreconnected

theorem reflect (hK : 0 < K) (hf : DifferentiableOn ℂ f (Ω K))
    (hu : ∀ a ∈ Icc (-1:ℝ) 0, ‖f a‖ = 1) :
    ∀ z ∈ Ω K, f z * conj (f (conj z)) = 1 := by
  let g := fun z : ℂ => f z * conj (f (conj z))
  have h : DifferentiableOn ℂ g (Ω K) := by
    intro z hz
    have hd := (hf.differentiableAt ((omega_open K).mem_nhds (omega_conj hz))).conj_conj
    rw [starRingEnd_self_apply] at hd
    exact (hf z hz).mul hd.differentiableWithinAt
  have he : EqOn g (fun _ => 1) (Ω K) := by
    apply (h.analyticOnNhd (omega_open K)).eqOn_of_preconnected_of_mem_closure
      analyticOnNhd_const (omega_connected hK) (omega_zero hK)
    rw [Metric.mem_closure_iff]
    intro r hr
    let a : ℝ := min (1/2) (r/2)
    have ha : 0 < a := by unfold a; positivity
    have hb : -a ∈ Icc (-1:ℝ) 0 := by
      constructor
      · linarith [show a ≤ 1/2 from min_le_left _ _]
      · linarith
    refine ⟨((-a : ℝ) : ℂ),⟨?_,?_⟩,?_⟩
    · change f _ * conj (f _) = 1
      rw [Complex.conj_ofReal,Complex.mul_conj',hu _ hb]
      simp
    · change ((-a:ℝ) : ℂ) ≠ 0
      exact_mod_cast (show -a ≠ 0 by linarith)
    · rw [dist_zero_left,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos ha]
      linarith [show a ≤ r/2 from min_le_right _ _]
  exact fun _ hz => he hz

theorem nonzero (hK : 0 < K) (hf : DifferentiableOn ℂ f (Ω K))
    (hu : ∀ a ∈ Icc (-1:ℝ) 0, ‖f a‖ = 1) : ∀ z ∈ Ω K, f z ≠ 0 := by
  intro z hz h
  have he := reflect hK hf hu z hz
  rw [h,zero_mul] at he
  exact zero_ne_one he

/-- A continuous logarithm is holomorphic locally, even where the image
    crosses the negative real axis. -/
theorem analytic_lift {s : Set ℂ} (ho : IsOpen s) (hf : DifferentiableOn ℂ f s)
    (hc : ContinuousOn L s) (he : ∀ z ∈ s, Complex.exp (L z) = f z) :
    DifferentiableOn ℂ L s := by
  intro z hz
  have hn : f z ≠ 0 := by rw [← he z hz]; exact Complex.exp_ne_zero _
  have hd := (hf.differentiableAt (ho.mem_nhds hz)).div_const (f z)
  have hlog := hd.clog (by simp [div_self hn])
  refine DifferentiableAt.differentiableWithinAt ((hlog.add_const (L z)).congr_of_eventuallyEq ?_)
  have ht : ContinuousAt (fun w => (L w - L z).im) z :=
    Complex.continuous_im.continuousAt.comp ((hc.continuousAt (ho.mem_nhds hz)).sub continuousAt_const)
  have hlt : ∀ᶠ w in 𝓝 z, (L w - L z).im ∈ Ioo (-π) π :=
    ht.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simp [Real.pi_pos]))
  filter_upwards [ho.mem_nhds hz, hlt] with w hw hg
  change L w = Complex.log (f w / f z) + L z
  rw [← he _ hw,← he _ hz,← Complex.exp_sub,Complex.log_exp hg.1 hg.2.le,sub_add_cancel]

theorem global_log (hK : 0 < K) (hf : DifferentiableOn ℂ f (Ω K))
    (h0 : f 0 = 1) (hu : ∀ a ∈ Icc (-1:ℝ) 0, ‖f a‖ = 1) :
    ∃ L : ℂ → ℂ, L 0 = 0 ∧ DifferentiableOn ℂ L (Ω K) ∧
      ∀ z ∈ Ω K, Complex.exp (L z) = f z := by
  let _ : ContractibleSpace (Ω K) := (omega_star hK).contractibleSpace ⟨0,omega_zero hK⟩
  let _ : LocallyPathConnectedSpace (Ω K) := (omega_open K).locallyPathConnectedSpace
  let F : C(Ω K, ℂ) := ⟨_,continuousOn_iff_continuous_domRestrict.mp hf.continuousOn⟩
  let z₀ : Ω K := ⟨0,omega_zero hK⟩
  have hz : Complex.exp 0 = F z₀ := Complex.exp_zero.trans h0.symm
  obtain ⟨G,⟨hg,hl⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts F hz
    (fun z => nonzero hK hf hu z z.property)
  classical
  let H : ℂ → ℂ := fun z => if h : z ∈ Ω K then G ⟨z,h⟩ else 0
  have hH (z : Ω K) : H z = G z := dif_pos z.property
  have hc : ContinuousOn H (Ω K) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact G.continuous.congr (fun z => (hH z).symm)
  have he (z : ℂ) (hz : z ∈ Ω K) : Complex.exp (H z) = f z := by
    rw [show H z = G ⟨z,hz⟩ from hH ⟨z,hz⟩]
    exact congrFun hl ⟨z,hz⟩
  exact ⟨H,(hH z₀).trans hg,analytic_lift (omega_open K) hf hc he,he⟩

end FourierSchur.PhaseLog

end
end

-- Two Groups
section

/-!
# Lemma F.3, equations and conservation

The free frequencies are integers. No outgoing limit or boundedness
assumption is included in the definition of a solution.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroups
open Transport Filter Topology Set Finset Complex

def osc (b x : ℝ) := cis (b * Real.log x)

theorem osc_norm (b x : ℝ) : ‖osc b x‖ = 1 := norm_exp_ofReal_mul_I _

theorem osc_cancel (b x : ℝ) : osc (-b) x * osc b x = 1 := by
  rw [osc,osc,neg_mul,cis_neg_mul]

theorem osc_neg (b x : ℝ) : osc (-b) x = star (osc b x) := by
  rw [osc,osc,neg_mul,cis_star]

theorem osc_deriv (b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (osc b) (I*b/x * osc b x) x := by
  refine ((((Real.hasDerivAt_log hx.ne').const_mul b).ofReal_comp.mul_const I).cexp).congr_deriv ?_
  simp only [osc,cis,ofReal_mul,ofReal_inv]
  ring

theorem frequency_deriv (b x : ℝ) :
    HasDerivAt (fun y => cis (b*y)) (I*b * cis (b*x)) x := by
  refine ((((hasDerivAt_id' x).const_mul b).ofReal_comp.mul_const I).cexp).congr_deriv ?_
  simp only [cis,ofReal_mul,ofReal_one]
  ring

theorem const_on_pos {f : ℝ → ℂ} (hf : ∀ x > (0:ℝ), HasDerivAt f 0 x)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : f x = f y := by
  apply isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi _ _ hx hy
  · exact fun z hz => (hf z hz).differentiableAt.differentiableWithinAt
  · exact fun z hz => (hf z hz).deriv

variable {ι : Type*} [Fintype ι]

def mult (d : ι → ℤ) (j : ι) : ℕ := (univ.filter (fun l => d l = d j)).card

def speed (d : ι → ℤ) (u : ℝ) (f : ι → ℝ → ℂ) (j : ι) (x : ℝ) : ℂ :=
  I * d j * f j x + I * u / x * ∑ l, f l x

structure Solution (d : ι → ℤ) (u : ℝ) (f : ι → ℝ → ℂ) : Prop where
  deriv : ∀ j x, 0 < x → HasDerivAt (f j) (speed d u f j x) x
  incoming : ∀ j, Tendsto (f j - osc (Fintype.card ι * u)) (𝓝[>] 0) (𝓝 0)

variable {d : ι → ℤ} {u : ℝ} {f : ι → ℝ → ℂ}

theorem Solution.equal (h : Solution d u f) {j l : ι} (he : d j = d l)
    (x : ℝ) (hx : 0 < x) : f j x = f l x :=
  equal_group_coordinates d u f h.deriv _ h.incoming he x hx

theorem energy_term (d : ι → ℤ) (u : ℝ) (f : ι → ℝ → ℂ) (x : ℝ) (j : ι) :
    star (speed d u f j x) * f j x + star (f j x) * speed d u f j x =
      -I * u / x * star (∑ l, f l x) * f j x + star (f j x) * (I*u/x * ∑ l, f l x) := by
  simp [speed]
  ring

theorem Solution.energy_deriv (h : Solution d u f) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => ∑ j, star (f j y) * f j y) 0 x := by
  refine (HasDerivAt.fun_sum (u := univ)
    (fun j _ => (h.deriv j x hx).star.mul (h.deriv j x hx))).congr_deriv ?_
  simp only [energy_term,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    ← star_sum]
  ring

theorem Solution.energy (h : Solution d u f) {x : ℝ} (hx : 0 < x) :
    ∑ j, ‖f j x‖^2 = ∑ j, ‖f j 1‖^2 := by
  have he := const_on_pos h.energy_deriv hx zero_lt_one
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.conj_mul',Complex.star_def] using he

theorem Solution.bounded (h : Solution d u f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j x, 0 < x → ‖f j x‖ ≤ C := by
  refine ⟨Real.sqrt (∑ j, ‖f j 1‖^2),Real.sqrt_nonneg _,fun j x hx => ?_⟩
  rw [← h.energy hx]
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun i _ => sq_nonneg ‖f i x‖)
    (Finset.mem_univ j))

def gauged (a : ℝ) (f : ι → ℝ → ℂ) (j : ι) (x : ℝ) := cis (-a*x) * f j x

omit [Fintype ι] in
theorem gauged_norm (a x : ℝ) (f : ι → ℝ → ℂ) (j : ι) : ‖gauged a f j x‖ = ‖f j x‖ := by
  rw [gauged,norm_mul,cis,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem Solution.gauge (h : Solution d u f) (a : ℝ) (j : ι) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (gauged a f j) (-I * (a - (d j:ℂ)) * gauged a f j x +
      I*u/x * ∑ l, gauged a f l x) x := by
  refine ((frequency_deriv (-a) x).mul (h.deriv j x hx)).congr_deriv ?_
  simp only [gauged,speed,← Finset.mul_sum,ofReal_neg]
  ring

end FourierSchur.TwoGroups

end
end

-- Two Groups Edge
section

/-!
# Existence of outgoing coefficients via a bounded primitive

The relation f' = w/x, g' = w + r/x with g and r bounded implies
convergence of f at infinity. In reciprocal time the derivative of
f(1/t) − t g(1/t) is exactly r(1/t) − g(1/t).
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsEdge
open Filter Topology Set Transport
variable {f g w r : ℝ → ℂ}

theorem cancel {x : ℝ} (hx : 0 < x) (A B C : ℂ) :
    (-(x ^ 2)⁻¹ : ℝ) • (A / (↑x⁻¹ : ℂ)) -
    (↑(1:ℝ) * B + (x:ℂ) * ((-(x ^ 2)⁻¹ : ℝ) • (A + C / (↑x⁻¹ : ℂ)))) = C - B := by
  have hn := Complex.ofReal_ne_zero.mpr hx.ne'
  simp only [Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_inv,Complex.ofReal_pow,
    Complex.ofReal_one]
  field_simp
  ring

theorem reciprocal {t : ℝ} (ht : 0 < t)
    (hf : HasDerivAt f (w t⁻¹ / (↑t⁻¹ : ℂ)) t⁻¹)
    (hg : HasDerivAt g (w t⁻¹ + r t⁻¹ / (↑t⁻¹ : ℂ)) t⁻¹) :
    HasDerivAt ((fun x : ℝ => f x⁻¹) - (fun x : ℝ => (x:ℂ) * g x⁻¹))
      (r t⁻¹ - g t⁻¹) t := by
  refine ((hf.scomp t (hasDerivAt_inv ht.ne')).sub
    ((hasDerivAt_id' t).ofReal_comp.fun_mul (hg.scomp t (hasDerivAt_inv ht.ne')))).congr_deriv ?_
  exact cancel ht _ _ _

theorem limit {B D : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hf : ∀ x : ℝ, 0 < x → HasDerivAt f (w x / x) x)
    (hg : ∀ x : ℝ, 0 < x → HasDerivAt g (w x + r x / x) x)
    (hbg : ∀ x : ℝ, 0 < x → ‖g x‖ ≤ B) (hdr : ∀ x : ℝ, 0 < x → ‖r x‖ ≤ D) :
    ∃ c : ℂ, Tendsto f atTop (𝓝 c) := by
  obtain ⟨c,_,hc,_⟩ := compensated_endpoint (S := (univ:Set ℂ)) isClosed_univ
    (a:=1) (C:=B) (D:=D+B) zero_lt_one (by positivity) (fun t : ℝ => f t⁻¹)
    (fun t : ℝ => (t:ℂ) * g t⁻¹) (fun _ _ => trivial) (by
      intro t ht
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hbg _ (inv_pos.mpr ht.1)) ht.1.le) (by
      intro t ht
      have ht' := inv_pos.mpr ht.1
      exact ⟨_,reciprocal ht.1 (hf _ ht') (hg _ ht'),
        (norm_sub_le _ _).trans (add_le_add (hdr _ ht') (hbg _ ht'))⟩)
  exact ⟨c,by simpa [Function.comp_def] using hc.comp tendsto_inv_atTop_nhdsGT_zero⟩

end FourierSchur.TwoGroupsEdge

end
end

-- Dyadic Prefix
section

/-!
# Reassociation and disjoint interaction sums (Lemma F.6)

Each site carries a block index. The masks x and y select the two
components of each block, while u selects all occupied sites. They may
also include signs and zeros, e.g. for duals and blank positions. No
equal-length or power-of-two occupancy is required.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DyadicPrefix
open Finset Collective TransportBracket SignAverage

variable {S I R J K : Type} [Fintype S] [Fintype I] [Ring R] [Algebra ℂ R]
  [Fintype J] [Fintype K]

/-- Any sum of disjoint interactions is a single generator. -/
theorem disjoint_sum (E : S → I → I → R) (δ : ℂ)
    (p q : J → S → ℂ) {a b : I → ℂ} (ha : Small a) (hb : Small b)
    (hp : ∀ j, Signed (p j)) (hq : ∀ j, Signed (q j))
    (hu : ∀ i j s, p i s ≠ 0 → p j s ≠ 0 → i = j)
    (hv : ∀ i j s, q i s ≠ 0 → q j s ≠ 0 → i = j)
    (hd : ∀ i j s, p i s * q j s = 0) :
    Generator E δ (∑ i, ham E δ (p i) (q i) a b) := by
  classical
  unfold ham
  rw [← smul_sum, average, smul_sum]
  simp_rw [smul_comm δ (weight _) _]
  apply Generator.average (weight_norm J)
  intro ε
  exact Generator.pair (signs_signed p hp hu ε) (signs_signed q hq hv ε)
    (signs_disjoint p q hd ε) ha hb

/-- Sums of couplings only depend on the ordered site-pair coefficient. -/
theorem ham_congr (E : S → I → I → R) (δ : ℂ) (a b : I → ℂ)
    (p q : J → S → ℂ) (u v : K → S → ℂ)
    (h : ∀ s t, (∑ i, p i s * q i t) = ∑ i, u i s * v i t) :
    (∑ i, ham E δ (p i) (q i) a b) = ∑ i, ham E δ (u i) (v i) a b := by
  have he (i j : I) :
      (∑ x, mask E univ (p x) i j * mask E univ (q x) j i) =
      ∑ x, mask E univ (u x) i j * mask E univ (v x) j i := by
    simp only [mask, sum_mul]
    simp only [mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [sum_comm (s := (univ : Finset J)), sum_comm (s := (univ : Finset K))]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm (s := (univ : Finset J)), sum_comm (s := (univ : Finset K))]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_smul, ← sum_smul]
    simp_rw [mul_comm (q _ t), mul_comm (v _ t), h]
  simp only [ham, coupled, ← smul_sum]
  congr 1
  rw [sum_comm (s := (univ : Finset J)), sum_comm (s := (univ : Finset K))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := (univ : Finset J)), sum_comm (s := (univ : Finset K))]
  refine sum_congr rfl fun j _ => ?_
  rw [← smul_sum, ← smul_sum, he]

variable {n : ℕ}

def oneBlock (f : S → Fin (2^n)) (x : S → ℂ) (j : Fin (2^n)) (s : S) : ℂ :=
  if f s = j then x s else 0

def preceding (f : S → Fin (2^n)) (u : S → ℂ) (j : Fin (2^n)) (s : S) : ℂ :=
  if f s < j then u s else 0

def leftHalf (f : S → Fin (2^n)) (u : S → ℂ) (d : Fin n) (j : Fin (2^n)) (s : S) : ℂ :=
  Dyadic.p n d j (f s) * u s

def rightHalf (f : S → Fin (2^n)) (x : S → ℂ) (d : Fin n) (j : Fin (2^n)) (s : S) : ℂ :=
  Dyadic.q n d j (f s) * x s

def layer (E : S → I → I → R) (δ : ℂ) (a b : I → ℂ)
    (f : S → Fin (2^n)) (u x : S → ℂ) (d : Fin n) : R :=
  ∑ j, ham E δ (leftHalf f u d j) (rightHalf f x d j) a b

omit [Fintype S] in
theorem oneBlock_signed (f : S → Fin (2^n)) {x : S → ℂ} (hx : Signed x)
    (j : Fin (2^n)) : Signed (oneBlock f x j) := by
  intro s
  unfold oneBlock
  split
  · exact hx s
  · exact Or.inl rfl

omit [Fintype S] in
theorem oneBlock_unique (f : S → Fin (2^n)) (x : S → ℂ) (i j : Fin (2^n)) (s : S) :
    oneBlock f x i s ≠ 0 → oneBlock f x j s ≠ 0 → i = j := by
  unfold oneBlock
  split <;> split <;> simp_all

theorem sibling_generator (E : S → I → I → R) (δ : ℂ) {a b : I → ℂ}
    (ha : Small a) (hb : Small b)
    (f : S → Fin (2^n)) {x y : S → ℂ} (hx : Signed x) (hy : Signed y)
    (hd : ∀ s, x s * y s = 0) :
    Generator E δ (∑ j, ham E δ (oneBlock f x j) (oneBlock f y j) a b) := by
  refine disjoint_sum E δ _ _ ha hb (oneBlock_signed f hx) (oneBlock_signed f hy)
    (oneBlock_unique f x) (oneBlock_unique f y) ?_
  intro i j s
  unfold oneBlock
  split <;> split <;> simp [hd]

theorem layer_generator (E : S → I → I → R) (δ : ℂ) {a b : I → ℂ}
    (ha : Small a) (hb : Small b)
    (f : S → Fin (2^n)) {u x : S → ℂ} (hu : Signed u) (hx : Signed x) (d : Fin n) :
    Generator E δ (layer E δ a b f u x d) := by
  refine disjoint_sum E δ _ _ ha hb ?_ ?_ ?_ ?_ ?_
  · intro j
    have h : Signed (fun s => Dyadic.p n d j (f s)) :=
      fun s => (Dyadic.p_binary n d j (f s)).imp_right Or.inl
    exact h.mul hu
  · intro j
    have h : Signed (fun s => Dyadic.q n d j (f s)) :=
      fun s => (Dyadic.q_binary n d j (f s)).imp_right Or.inl
    exact h.mul hx
  · intro i j s h g
    exact Dyadic.left_unique n d i j (f s) (left_ne_zero_of_mul h) (left_ne_zero_of_mul g)
  · intro i j s h g
    exact Dyadic.right_unique n d i j (f s) (left_ne_zero_of_mul h) (left_ne_zero_of_mul g)
  · intro i j s
    rw [leftHalf, rightHalf, mul_mul_mul_comm, Dyadic.disjoint, zero_mul]

/-- The prefix interactions at one reassociation level are exactly n
    simultaneous layers. The proof is valid for arbitrary phases. -/
theorem regroup (E : S → I → I → R) (δ : ℂ) (a b : I → ℂ)
    (f : S → Fin (2^n)) (u x : S → ℂ) :
    (∑ j, ham E δ (preceding f u j) (oneBlock f x j) a b) =
      ∑ d, layer E δ a b f u x d := by
  unfold layer
  rw [← Fintype.sum_prod_type' (fun d j => ham E δ (leftHalf f u d j) (rightHalf f x d j) a b)]
  refine ham_congr E δ a b (preceding f u) (oneBlock f x)
    (K := Fin n × Fin (2^n)) (fun z => leftHalf f u z.1 z.2)
    (fun z => rightHalf f x z.1 z.2) ?_
  intro s t
  rw [Fintype.sum_prod_type]
  calc
    _ = (if f s < f t then (1:ℂ) else 0) * (u s * x t) := by
      simp [preceding, oneBlock, mul_ite, ite_mul]
    _ = _ := by
      rw [Dyadic.triangular]
      simp only [sum_mul]
      refine sum_congr rfl fun d _ => sum_congr rfl fun j _ => ?_
      exact mul_mul_mul_comm _ _ _ _

end FourierSchur.DyadicPrefix

end
end

-- Mode Decomposition
section

/-! # Integer spectral resolution for (6.3)

When transitions have size at most one in the spectral decomposition of N,
conjugation by exp(ixN) has exactly the allowed three Fourier modes.
The bounds below are independent of the number of spectral projections.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.ModeDecomposition
open NormedSpace FourierSchur.Transport FourierSchur.Infinity
open scoped Real

variable {A ι : Type*} [CStarAlgebra A] [Fintype ι]

/-- A finite resolution by orthogonal self-adjoint projections. -/
structure Resolution (E : ι → A) : Prop where
  self : ∀ i, star (E i) = E i
  idem : ∀ i, E i * E i = E i
  orth : ∀ i j, i ≠ j → E i * E j = 0
  total : ∑ i, E i = 1

def number (E : ι → A) (n : ι → ℤ) : A := ∑ i, (n i : ℂ) • E i

def phase (E : ι → A) (n : ι → ℤ) (x : ℝ) : A :=
  ∑ i, cis (x * (n i : ℝ)) • E i

def mode (E : ι → A) (n : ι → ℤ) (H : A) (d : ℤ) : A :=
  ∑ i, ∑ j, if n i - n j = d then E i * H * E j else 0

def Adjacent (E : ι → A) (n : ι → ℤ) (H : A) : Prop :=
  ∀ i j, 1 < |n i - n j| → E i * H * E j = 0

def rotation (N : A) (x : ℝ) : A := exp ((x * Complex.I : ℂ) • N)

theorem number_mul {E : ι → A} (hE : Resolution E) (n : ι → ℤ) (i : ι) :
    number E n * E i = (n i : ℂ) • E i := by
  classical
  rw [number, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [smul_mul_assoc, hE.idem]
  · intro j _ hji
    rw [smul_mul_assoc, hE.orth _ _ hji, smul_zero]
  · simp

theorem number_self {E : ι → A} (hE : Resolution E) (n : ι → ℤ) :
    star (number E n) = number E n := by
  simp [number, star_sum, star_smul, hE.self]

theorem rotation_unitary (N : A) (hN : star N = N) (x : ℝ) :
    rotation N x ∈ unitary A := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  apply exp_mem_unitary_of_mem_skewAdjoint
  simp [skewAdjoint.mem_iff, star_smul, hN]

theorem rotation_deriv (N : A) (x : ℝ) :
    HasDerivAt (rotation N) (rotation N x * (Complex.I • N)) x := by
  have he : rotation N = fun y : ℝ => exp (y • (Complex.I • N)) := by
    funext y
    rw [rotation, mul_smul, Complex.coe_smul]
  rw [he]
  exact hasDerivAt_exp_smul_const _ _

theorem rotation_on_block {E : ι → A} (hE : Resolution E) (n : ι → ℤ) (i : ι) (x : ℝ) :
    rotation (number E n) x * E i = cis (x * (n i : ℝ)) • E i := by
  let f := fun t : ℝ => cis (-(t * (n i : ℝ))) • (rotation (number E n) t * E i)
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    have hs : HasDerivAt (fun y : ℝ => cis (-(y * (n i : ℝ))))
        (cis (-(t * (n i : ℝ))) * (-((n i : ℂ) * Complex.I))) t := by
      have h := (((hasDerivAt_id' t).mul_const (n i : ℝ)).fun_neg.ofReal_comp.mul_const
        Complex.I).cexp
      refine h.congr_deriv ?_
      simp [cis]
    refine (hs.fun_smul ((rotation_deriv (number E n) t).mul_const (E i))).congr_deriv ?_
    rw [mul_assoc, smul_mul_assoc, number_mul hE n, mul_smul_comm, mul_smul_comm,
        smul_smul, smul_smul, mul_assoc _ Complex.I, mul_comm Complex.I, mul_neg, neg_smul, add_neg_cancel]
  have he : f x = f 0 :=
    isOpen_univ.is_const_of_deriv_eq_zero (f := f) isPreconnected_univ
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
      (fun t _ => (hf t).deriv) (Set.mem_univ _) (Set.mem_univ _)
  have h0 : f 0 = E i := by simp [f, cis, rotation]
  have hh := congrArg (fun a : A => cis (x * (n i : ℝ)) • a) (he.trans h0)
  dsimp only [f] at hh
  rwa [smul_smul, mul_comm, cis_neg_mul, one_smul] at hh

theorem spectral_exp {E : ι → A} (hE : Resolution E) (n : ι → ℤ) (x : ℝ) :
    rotation (number E n) x = phase E n x := by
  calc
    _ = rotation (number E n) x * ∑ i, E i := by rw [hE.total, mul_one]
    _ = _ := by simp only [Finset.mul_sum, rotation_on_block hE, phase]

theorem mode_star {E : ι → A} (hE : Resolution E) (n : ι → ℤ) (H : A)
    (hH : star H = -H) (d : ℤ) : star (mode E n H d) = -mode E n H (-d) := by
  unfold mode
  rw [star_sum, Finset.sum_comm (f := fun i j =>
    if n i - n j = -d then E i * H * E j else 0), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hd : n i - n j = d
  · rw [if_pos hd, if_pos (by omega : n j - n i = -d)]
    simp only [star_mul, hE.self, hH, mul_neg, neg_mul, mul_assoc]
  · rw [if_neg hd, if_neg (by omega : n j - n i ≠ -d), star_zero, neg_zero]

theorem mode_zero_star {E : ι → A} (hE : Resolution E) (n : ι → ℤ) (H : A)
    (hH : star H = -H) : star (mode E n H 0) = -mode E n H 0 := by
  simpa using mode_star hE n H hH 0

theorem mode_one_star {E : ι → A} (hE : Resolution E) (n : ι → ℤ) (H : A)
    (hH : star H = -H) : star (mode E n H 1) = -mode E n H (-1) := by
  exact mode_star hE n H hH 1

theorem mode_component (v : A) (m k : ℤ) (x : ℝ) (hv : 1 < |m-k| → v = 0) :
    (cis (x*m) * cis (-x*k)) • v =
      (if m-k = 0 then v else 0) +
      cis x • (if m-k = 1 then v else 0) +
      cis (-x) • (if m-k = -1 then v else 0) := by
  rw [← cis_add, show x*m + -x*k = x*((m-k : ℤ) : ℝ) by push_cast; ring]
  by_cases h : 1 < |m-k|
  · simp [hv h]
  have hd : m-k = 0 ∨ m-k = 1 ∨ m-k = -1 := by
    have := abs_le.mp (not_lt.mp h)
    omega
  rcases hd with h0 | h0 | h0 <;> simp [h0, cis]

theorem phase_decompose {E : ι → A} {n : ι → ℤ} {H : A}
    (ha : Adjacent E n H) (x : ℝ) :
    phase E n x * H * phase E n (-x) =
      field (mode E n H 0) (mode E n H 1) (mode E n H (-1)) x := by
  unfold phase field mode
  rw [Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
  exact mode_component _ _ _ _ (ha i j)

theorem decomposition {E : ι → A} (hE : Resolution E) {n : ι → ℤ} {H : A}
    (ha : Adjacent E n H) (x : ℝ) :
    rotation (number E n) x * H * rotation (number E n) (-x) =
      field (mode E n H 0) (mode E n H 1) (mode E n H (-1)) x := by
  rw [spectral_exp hE, spectral_exp hE, phase_decompose ha]

theorem field_at_zero (B P Q : A) : field B P Q 0 = B + P + Q := by
  simp [field, cis]

theorem field_at_pi (B P Q : A) : field B P Q π = B - P - Q := by
  have hπ : cis π = -1 := Complex.exp_pi_mul_I
  have hπ' : cis (-π) = -1 := by rw [← cis_star, hπ, star_neg, star_one]
  simp [field, hπ, hπ', sub_eq_add_neg]

theorem field_at_half_pi (B P Q : A) :
    field B P Q (π/2) = B + Complex.I • (P-Q) := by
  have hp : cis (π/2) = Complex.I := by simp [cis]
  have hp' : cis (-(π/2)) = -Complex.I := by rw [← cis_star, hp]; simp
  rw [field, hp, hp', neg_smul, smul_sub]; abel

theorem field_at_neg_half_pi (B P Q : A) :
    field B P Q (-(π/2)) = B - Complex.I • (P-Q) := by
  have hp : cis (π/2) = Complex.I := by simp [cis]
  have hp' : cis (-(π/2)) = -Complex.I := by rw [← cis_star, hp]; simp
  rw [field, hp', neg_neg, hp, neg_smul, smul_sub]; abel

theorem split_bound {V W : A} {M : ℝ} (hp : ‖V+W‖ ≤ M) (hm : ‖V-W‖ ≤ M) :
    ‖V‖ ≤ M ∧ ‖W‖ ≤ M := by
  have hv := norm_add_le (V+W) (V-W)
  have hw := norm_sub_le (V+W) (V-W)
  rw [show V+W+(V-W) = (2:ℝ) • V by rw [two_smul]; abel, norm_smul] at hv
  rw [show V+W-(V-W) = (2:ℝ) • W by rw [two_smul]; abel, norm_smul] at hw
  norm_num at hv hw
  constructor <;> linarith

/-- A dimension-independent extraction bound from the four samples 0, π and ±π/2. -/
theorem field_bounds (B P Q : A) (M : ℝ) (h : ∀ x, ‖field B P Q x‖ ≤ M) :
    ‖B‖ ≤ M ∧ ‖P‖ ≤ M ∧ ‖Q‖ ≤ M := by
  have h₀ := h 0
  have h₁ := h π
  have h₂ := h (π/2)
  have h₃ := h (-(π/2))
  rw [field_at_zero, add_assoc] at h₀
  rw [field_at_pi, sub_sub] at h₁
  rw [field_at_half_pi] at h₂
  rw [field_at_neg_half_pi] at h₃
  obtain ⟨hb,hs⟩ := split_bound h₀ h₁
  have hd := (split_bound h₂ h₃).2
  rw [norm_smul, Complex.norm_I, one_mul] at hd
  exact ⟨hb,split_bound hs hd⟩

theorem mode_bounds {E : ι → A} (hE : Resolution E) {n : ι → ℤ} {H : A}
    (ha : Adjacent E n H) : ‖mode E n H 0‖ ≤ ‖H‖ ∧ ‖mode E n H 1‖ ≤ ‖H‖ ∧
      ‖mode E n H (-1)‖ ≤ ‖H‖ := by
  apply field_bounds
  intro x
  rw [← decomposition hE ha, sandwich_norm (rotation_unitary _ (number_self hE n) x)
    (rotation_unitary _ (number_self hE n) (-x))]

theorem mode_sum {E : ι → A} (hE : Resolution E) {n : ι → ℤ} {H : A}
    (ha : Adjacent E n H) : mode E n H 0 + mode E n H 1 + mode E n H (-1) = H := by
  rw [← field_at_zero, ← decomposition hE ha]
  simp [rotation]

/-- The reciprocal-endpoint estimate of Lemma F.1 for the original conjugated
generator, with constant 2‖H‖(2+4‖H‖), no dependence on the number of blocks. -/
theorem rotated_endpoint {E : ι → A} (hE : Resolution E) {n : ι → ℤ} {H : A}
    (ha : Adjacent E n H) (hH : star H = -H) (U : ℝ → A)
    (hu : ∀ x : ℝ, 0 < x → U x ∈ unitary A)
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt U (x⁻¹ •
      (rotation (number E n) x * H * rotation (number E n) (-x) * U x)) x) :
    ∃ u ∈ unitary A, Filter.Tendsto (framed (mode E n H 0) U) (nhdsWithin 0 (Set.Ioi 0))
      (nhds u) ∧ ∀ t ∈ Set.Ioc (0 : ℝ) (1/2), ‖framed (mode E n H 0) U t - u‖ ≤
        (2 * ‖H‖ * (2 + 4 * ‖H‖)) * t := by
  simp only [decomposition hE ha] at hd
  obtain ⟨u,hu',ht,herr⟩ := infinite_endpoint _ _ _ U (mode_zero_star hE n H hH) hu hd
  refine ⟨u,hu',ht,fun t ht' => (herr t ht').trans ?_⟩
  obtain ⟨hb,hp,hq⟩ := mode_bounds hE ha
  apply mul_le_mul_of_nonneg_right _ ht'.1.le
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

end FourierSchur.ModeDecomposition

end
end

-- Two Groups Abel
section

/-!
# Abelian limits for oscillatory powers

Both ends of the Laplace transform are read by the same rescaling
and dominated-convergence argument. The normalization x^(ib) is
unit modulus, so a bounded input suffices for domination.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsAbel
open Filter Topology Set MeasureTheory Complex TwoGroups TwoGroupsLaplace

def gamma (b : ℝ) := Complex.Gamma (1 + I*b)

def rescaled (g : ℝ → ℂ) (b s x : ℝ) := osc b s * kernel g s (s⁻¹*x)

theorem gamma_integral (b : ℝ) (c : ℂ) :
    (∫ x : ℝ in Ioi 0, (Real.exp (-x):ℂ) * osc b x * c) = gamma b * c := by
  rw [integral_mul_const,gamma,Complex.Gamma_eq_integral (by simp),Complex.GammaIntegral]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [add_sub_cancel_left,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.out.ne'),
    ← Complex.ofReal_log hx.out.le,osc,Transport.cis,Complex.ofReal_mul]
  congr 2
  ring

theorem rescale_integral (g : ℝ → ℂ) (b : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ x in Ioi (0:ℝ), rescaled g b s x) = osc b s * (s * lap g s) := by
  unfold rescaled lap
  rw [integral_const_mul,integral_comp_mul_left_Ioi _ _ (inv_pos.mpr hs),
    mul_zero,inv_inv,Complex.real_smul]

theorem rescale_point (g : ℝ → ℂ) (b : ℝ) {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    rescaled g b s x = (Real.exp (-x):ℂ) * osc b x * (osc (-b) (s⁻¹*x) * g (s⁻¹*x)) := by
  have hh : osc b x * osc (-b) (s⁻¹*x) = osc b s := by
    rw [osc,osc,osc,← Transport.cis_add,Real.log_mul (inv_pos.mpr hs).ne' hx.ne',Real.log_inv]
    congr 1
    ring
  rw [rescaled,kernel,neg_mul,mul_inv_cancel_left₀ hs.ne',← hh]
  ring

theorem limit {g : ℝ → ℂ} (hg : Bounded g) {b : ℝ} {c : ℂ}
    {L F : Filter ℝ} [F.IsCountablyGenerated]
    (hs : ∀ᶠ s in F, 0 < s)
    (ht : ∀ x : ℝ, 0 < x → Tendsto (fun s : ℝ => s⁻¹*x) F L)
    (hc : Tendsto (fun x => osc (-b) x * g x) L (𝓝 c)) :
    Tendsto (fun s => osc b s * (s * lap g s)) F (𝓝 (gamma b * c)) := by
  obtain ⟨C,hC,hb⟩ := hg.bound
  rw [← gamma_integral]
  refine Tendsto.congr' (hs.mono fun s h => rescale_integral g b h) ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ => Real.exp (-x) * C) ?_ ?_ ((integrableOn_exp_neg_Ioi 0).mul_const C) ?_
  · filter_upwards [hs] with s hs'
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    have hh : ContinuousOn (kernel g s) (Ioi 0) :=
      (show Continuous (fun x => (Real.exp (-s*x):ℂ)) by fun_prop).continuousOn.mul hg.continuous
    exact continuousOn_const.mul (hh.comp (continuous_const.mul continuous_id).continuousOn
      (fun x hx => mul_pos (inv_pos.mpr hs') hx))
  · filter_upwards [hs] with s hs'
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
    rw [rescale_point g b hs' hx,norm_mul,norm_mul,norm_mul,osc_norm,osc_norm,mul_one,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hb _ (mul_pos (inv_pos.mpr hs') hx)) (Real.exp_pos _).le
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
    refine Tendsto.congr' ?_ ((hc.comp (ht x hx)).const_mul ((Real.exp (-x):ℂ) * osc b x))
    exact hs.mono fun s hs' => (rescale_point g b hs' hx).symm

theorem at_zero {g : ℝ → ℂ} (hg : Bounded g) {b : ℝ} {c : ℂ}
    (hc : Tendsto (fun x => osc (-b) x * g x) atTop (𝓝 c)) :
    Tendsto (fun s => osc b s * (s * lap g s)) (𝓝[>] 0) (𝓝 (gamma b * c)) := by
  refine limit hg self_mem_nhdsWithin ?_ hc
  exact fun _ hx => tendsto_inv_nhdsGT_zero.atTop_mul_const hx

theorem at_infinity {g : ℝ → ℂ} (hg : Bounded g) {b : ℝ} {c : ℂ}
    (hc : Tendsto (fun x => osc (-b) x * g x) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun s => osc b s * (s * lap g s)) atTop (𝓝 (gamma b * c)) := by
  refine limit hg (eventually_gt_atTop 0) ?_ hc
  intro x hx
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using (tendsto_inv_atTop_zero.mul_const x),?_⟩
  exact (eventually_gt_atTop 0).mono fun _ hs => mul_pos (inv_pos.mpr hs) hx

end FourierSchur.TwoGroupsAbel

end
end

-- Two Groups Integral
section

/-!
# The common Laplace equation in Lemma F.3

On the ray s + ia with s > 0, use gⱼ(x) = exp(−iax) fⱼ(x).
Integration by parts on the open half-line gives the derivative
of (s + ia − idⱼ) times its Laplace transform.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsIntegral
open Complex Filter Topology Set MeasureTheory Finset TwoGroups TwoGroupsLaplace

variable {ι : Type*} [Fintype ι] {d : ι → ℤ} {u : ℝ} {f : ι → ℝ → ℂ}

def pole (d : ι → ℤ) (a : ℝ) (j : ι) (s : ℝ) : ℂ := s + I * (a - (d j:ℂ))

def product (d : ι → ℤ) (a : ℝ) (f : ι → ℝ → ℂ) (j : ι) (s : ℝ) :=
  pole d a j s * lap (gauged a f j) s

omit [Fintype ι] in
theorem pole_deriv (d : ι → ℤ) (a : ℝ) (j : ι) (s : ℝ) :
    HasDerivAt (pole d a j) 1 s := by
  simpa only [Complex.ofReal_one] using!
    ((hasDerivAt_id' s).ofReal_comp.add_const (I * (a - (d j:ℂ))))

omit [Fintype ι] in
theorem pole_re (d : ι → ℤ) (a : ℝ) (j : ι) (s : ℝ) : (pole d a j s).re = s := by
  simp [pole]

theorem bounded (h : Solution d u f) (a : ℝ) (j : ι) : Bounded (gauged a f j) := by
  obtain ⟨C,hc,hb⟩ := h.bounded
  exact ⟨fun x hx => (h.gauge a j x hx).continuousAt.continuousWithinAt,C,hc,
    fun x hx => (gauged_norm a x f j).trans_le (hb j x hx)⟩

theorem integrand (h : Solution d u f) (a s : ℝ) (j : ι) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (moment (gauged a f j) s)
      (-kernel (gauged a f j) s x - pole d a j s * moment (gauged a f j) s x -
        I*u * ∑ l, kernel (gauged a f l) s x) x := by
  have he := ((hasDerivAt_id' x).const_mul (-s)).exp.ofReal_comp
  refine ((hasDerivAt_id' x).ofReal_comp.fun_neg.mul (he.mul (h.gauge a j x hx))).congr_deriv ?_
  have hn := ofReal_ne_zero.mpr hx.ne'
  simp only [Pi.mul_apply,moment,kernel,pole,← Finset.mul_sum,ofReal_neg,ofReal_mul,ofReal_one]
  field_simp
  ring

theorem by_parts (h : Solution d u f) (a : ℝ) (j : ι) {s : ℝ} (hs : 0 < s) :
    -lap (gauged a f j) s - pole d a j s * (∫ x in Ioi (0:ℝ), moment (gauged a f j) s x) -
      I*u * ∑ l, lap (gauged a f l) s = 0 := by
  let g := gauged a f
  have hk (l : ι) (_ : l ∈ Finset.univ) :
      Integrable (kernel (g l) s) (volume.restrict (Ioi 0)) := (bounded h a l).integrable hs
  have hm := ((bounded h a j).lap_deriv hs).1.const_mul (pole d a j s)
  have hn : Integrable (fun x => -kernel (g j) s x) (volume.restrict (Ioi 0)) :=
    (hk j (Finset.mem_univ _)).neg
  have hp : Integrable (fun x => -kernel (g j) s x - pole d a j s * moment (g j) s x)
      (volume.restrict (Ioi 0)) := hn.sub hm
  have hi := (integrable_finsetSum univ hk).const_mul (I*u)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto ((bounded h a j).at_zero s)
    (f' := fun x => -kernel (g j) s x - pole d a j s * moment (g j) s x -
      I*u * ∑ l, kernel (g l) s x)
    (integrand h a s j) (hp.sub hi) ((bounded h a j).at_infinity hs)
  rw [integral_sub hp hi,integral_sub hn hm,
    integral_neg,integral_const_mul,integral_const_mul,integral_finsetSum _ hk] at he
  simpa only [g,lap,show moment (gauged a f j) s 0 = 0 by simp [moment],sub_zero] using he

theorem equation (h : Solution d u f) (a : ℝ) (j : ι) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (product d a f j) (-I*u * ∑ l, lap (gauged a f l) s) s := by
  refine ((pole_deriv d a j s).mul ((bounded h a j).lap_deriv hs).2).congr_deriv ?_
  linear_combination -(by_parts h a j hs)

end FourierSchur.TwoGroupsIntegral

end
end

-- Two Groups Wave
section

/-!
# Outgoing asymptotics in F.3 before computing the constants

Strip the phase corresponding to a fixed frequency j. The remainder
in the j-th coordinate is a sum over frequencies different from j.
Dividing by the nonzero frequency gaps produces a bounded primitive.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsWave
open Filter Topology Finset Complex TwoGroups

variable {ι : Type*} [Fintype ι]

def gap (d : ι → ℤ) (j l : ι) : ℂ := -I * ((d j:ℂ) - d l)

def weight (d : ι → ℤ) (u : ℝ) (j l : ι) : ℂ := I * u / gap d j l

def amp (d : ι → ℤ) (u : ℝ) (f : ι → ℝ → ℂ) (j l : ι) (x : ℝ) :=
  osc (-(mult d j * u)) x * gauged (d j) f l x

def rest (d : ι → ℤ) (u : ℝ) (f : ι → ℝ → ℂ) (j l : ι) (x : ℝ) :=
  I * u * (∑ k, amp d u f j k x) - I * (mult d j * u) * amp d u f j l x

def combine (c : ι → ℂ) (g : ι → ℝ → ℂ) (x : ℝ) := ∑ l, c l * g l x

variable {d : ι → ℤ} {u : ℝ} {f : ι → ℝ → ℂ}

theorem amp_deriv (h : Solution d u f) (j l : ι) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (amp d u f j l) (gap d j l * amp d u f j l x + rest d u f j l x / x) x := by
  refine ((osc_deriv (-(mult d j * u)) hx).mul (h.gauge (d j) l x hx)).congr_deriv ?_
  simp only [amp,gap,rest,← Finset.mul_sum,ofReal_neg,ofReal_mul,ofReal_natCast,ofReal_intCast]
  ring

theorem amp_norm (d : ι → ℤ) (u : ℝ) (f : ι → ℝ → ℂ) (j l : ι) (x : ℝ) :
    ‖amp d u f j l x‖ = ‖f l x‖ := by
  rw [amp,norm_mul,osc_norm,one_mul,gauged_norm]

theorem resonant (h : Solution d u f) (j : ι) (x : ℝ) (hx : 0 < x) :
    (∑ l ∈ univ.filter (fun l => d l = d j), amp d u f j l x) =
      (mult d j:ℂ) * amp d u f j j x := by
  rw [mult,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [amp,amp,gauged,gauged,h.equal (mem_filter.mp hl).2 _ hx]

theorem decomposition (h : Solution d u f) (j : ι) (x : ℝ) (hx : 0 < x) :
    (∑ l, weight d u j l * (gap d j l * amp d u f j l x)) = rest d u f j j x := by
  have he (l : ι) : weight d u j l * (gap d j l * amp d u f j l x) =
      I * u * (amp d u f j l x - if d l = d j then amp d u f j l x else 0) := by
    split
    · rename_i hh
      simp [weight,gap,hh]
    · rename_i hh
      have hn : gap d j l ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
        (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hh))
      rw [weight,← mul_assoc,div_mul_cancel₀ _ hn,sub_zero]
  simp only [he,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_filter,resonant h j x hx]
  unfold rest
  ring

theorem combine_deriv (h : Solution d u f) (j : ι) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (combine (weight d u j) (amp d u f j))
      (rest d u f j j x + combine (weight d u j) (rest d u f j) x / x) x := by
  refine (HasDerivAt.fun_sum (u:=univ)
    (fun l _ => (amp_deriv h j l x hx).const_mul (weight d u j l))).congr_deriv ?_
  simp only [mul_add,Finset.sum_add_distrib,decomposition h j x hx,combine,
    ← mul_div_assoc]
  simp only [div_eq_mul_inv,Finset.sum_mul]

theorem combine_bound {g : ι → ℝ → ℂ} (c : ι → ℂ) {C : ℝ} (hc : 0 ≤ C)
    (hg : ∀ l x, 0 < x → ‖g l x‖ ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℝ, 0 < x → ‖combine c g x‖ ≤ D := by
  refine ⟨∑ l, ‖c l‖ * C,by positivity, fun x hx => (norm_sum_le _ _).trans ?_⟩
  refine Finset.sum_le_sum fun l _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hg l x hx) (norm_nonneg _)

theorem rest_bound (h : Solution d u f) (j : ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l x, 0 < x → ‖rest d u f j l x‖ ≤ C := by
  obtain ⟨C,hc,hf⟩ := h.bounded
  refine ⟨‖I*u‖ * (∑ _l : ι, C) + ‖I * (mult d j * u)‖ * C, by positivity,fun l x hx => ?_⟩
  unfold rest
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul _ (amp d u f j l x)]
  exact add_le_add (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun i _ => (amp_norm d u f j i x).trans_le (hf i x hx)))) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left ((amp_norm d u f j l x).trans_le (hf l x hx)) (norm_nonneg _))

theorem outgoing (h : Solution d u f) (j : ι) :
    ∃ c : ℂ, Tendsto (amp d u f j j) atTop (𝓝 c) := by
  obtain ⟨C,hc,hf⟩ := h.bounded
  obtain ⟨R,hr,hr'⟩ := rest_bound h j
  obtain ⟨B,hb,hb'⟩ := combine_bound (g:=amp d u f j) (weight d u j) hc
    (fun l x hx => (amp_norm d u f j l x).trans_le (hf l x hx))
  obtain ⟨D,hd,hd'⟩ := combine_bound (weight d u j) hr hr'
  refine TwoGroupsEdge.limit (w:=rest d u f j j) hb hd ?_ (combine_deriv h j) hb' hd'
  intro x hx
  simpa [gap] using amp_deriv h j j x hx

end FourierSchur.TwoGroupsWave

end
end

-- Comb Commute
section

/-!
# Total invariance and commuting rectangles in Lemma F.6

For distinct reassociations in a comb, the masks of the later interaction
are constant on the earlier prefix. For disjoint alphabet intervals the
matrix-unit deltas vanish even when the site masks overlap.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CombCommute
open Finset Collective TransportBracket DyadicPrefix

variable {S I R : Type} [Fintype S] [Fintype I] [Ring R] [Algebra ℂ R]
  {E : S → I → I → R} {δ : ℂ} {n : ℕ}

omit [Fintype I] in
theorem mask_scale (E : S → I → I → R) (c : ℂ) (p : S → ℂ) (i j : I) :
    mask E univ (c • p) i j = c • mask E univ p i j := by
  simp only [mask, Pi.smul_apply, smul_sum,smul_smul,smul_eq_mul]

variable [DecidableEq I]

/-- A full-alphabet coupling commutes with every collective entry whose
    site mask is constant across both participating blocks. -/
theorem total_invariant (hE : Laws E) {p q : S → ℂ} (hd : ∀ s, p s * q s = 0)
    {v : S → ℂ} {c : ℂ} (hp : p * v = c • p) (hq : q * v = c • q)
    (i j : I) : Commute (ham E δ p q 1 1) (mask E univ v i j) := by
  refine Commute.smul_left ?_ δ
  apply sub_eq_zero.mp
  change bracket (coupled (fun u w => (1 : I → ℂ) w * (1 : I → ℂ) u)
      (mask E univ p) (mask E univ q)) (mask E univ v i j) = 0
  rw [masked_derivation hE.unit hE.independent _ _ _ _ (fun s _ => hd s),hp,hq]
  simp only [alphabetBracket, compose, weighted, Pi.one_apply, one_mul, one_smul,
    mask_scale,smul_mul_assoc,mul_smul_comm,sub_add_sub_cancel,sub_self]

def left (f : S → Fin (2^n)) (x : S → ℂ) (j : Fin (2^n)) (k : Bool) : S → ℂ :=
  if k then oneBlock f x j else preceding f 1 j

def right (f : S → Fin (2^n)) (x y : S → ℂ) (j : Fin (2^n)) (k : Bool) : S → ℂ :=
  if k then oneBlock f y j else oneBlock f x j

omit [Fintype S] in
theorem earlier_left (f : S → Fin (2^n)) (x : S → ℂ) (i : Fin (2^n)) (k : Bool)
    {s : S} (h : i < f s) : left f x i k s = 0 := by
  cases k <;> simp [left, oneBlock, preceding, h.ne', not_lt.mpr h.le]

omit [Fintype S] in
theorem earlier_right (f : S → Fin (2^n)) (x y : S → ℂ) (i : Fin (2^n)) (k : Bool)
    {s : S} (h : i < f s) : right f x y i k s = 0 := by
  cases k <;> simp [right, oneBlock, h.ne']

omit [Fintype S] in
theorem later_left (f : S → Fin (2^n)) (x p : S → ℂ) {i j : Fin (2^n)} (hij : i < j)
    (hp : ∀ {s}, i < f s → p s = 0) (l : Bool) :
    p * left f x j l = (if l then (0 : ℂ) else 1) • p := by
  funext s
  by_cases h : i < f s
  · simp [hp h]
  have g := (le_of_not_gt h).trans_lt hij
  cases l <;> simp [left,oneBlock,preceding,g,g.ne]

omit [Fintype S] in
theorem later_right (f : S → Fin (2^n)) (x y p : S → ℂ) {i j : Fin (2^n)} (hij : i < j)
    (hp : ∀ {s}, i < f s → p s = 0) (l : Bool) :
    p * right f x y j l = (0 : ℂ) • p := by
  funext s
  by_cases h : i < f s
  · simp [hp h]
  have g := (le_of_not_gt h).trans_lt hij
  cases l <;> simp [right,oneBlock,g.ne]

omit [Fintype S] in
theorem disjoint (f : S → Fin (2^n)) {x y : S → ℂ} (hd : ∀ s, x s * y s = 0)
    (i : Fin (2^n)) (k : Bool) (s : S) : left f x i k s * right f x y i k s = 0 := by
  by_cases h : f s = i
  · cases k <;> simp [left,right,oneBlock,preceding,h,hd]
  · cases k <;> simp [left,right,oneBlock,h]

/-- All four cross commutators between the two residues of distinct
    same-level rebracketings vanish. -/
theorem rotations (hE : Laws E) (f : S → Fin (2^n)) {x y : S → ℂ}
    (hd : ∀ s, x s * y s = 0) {i j : Fin (2^n)} (hij : i < j) (k l : Bool) :
    Commute (ham E δ (left f x i k) (right f x y i k) 1 1)
      (ham E δ (left f x j l) (right f x y j l) 1 1) := by
  have hp := @earlier_left S n f x i k
  have hq := @earlier_right S n f x y i k
  refine Commute.smul_right (Commute.sum_right _ _ _ fun u _ =>
    Commute.sum_right _ _ _ fun w _ => Commute.smul_right ?_ _) _
  exact (total_invariant hE (disjoint f hd i k) (later_left f x _ hij hp l)
    (later_left f x _ hij hq l) u w).mul_right
    (total_invariant hE (disjoint f hd i k) (later_right f x y _ hij hp l)
      (later_right f x y _ hij hq l) w u)

/-- The union of one pair of supports is disjoint from the other union. -/
def apart {T : Type} (p q u v : T → ℂ) : Prop :=
  ∀ t, (p t ≠ 0 ∨ q t ≠ 0) → u t = 0 ∧ v t = 0

theorem cross {T : Type} {p q u v : T → ℂ} (h : apart p q u v) (t : T) :
    (p t * u t = 0 ∧ p t * v t = 0) ∧ (q t * u t = 0 ∧ q t * v t = 0) := by
  by_cases hs : p t ≠ 0 ∨ q t ≠ 0
  · simp [(h t hs).1,(h t hs).2]
  · push Not at hs
    simp [hs.1,hs.2]

omit [Fintype I] in
theorem different_letters (hE : Laws E) (p q : S → ℂ) {i j k l : I}
    (hil : i ≠ l) (hkj : k ≠ j) :
    Commute (mask E univ p i j) (mask E univ q k l) := by
  apply sub_eq_zero.mp
  change bracket (mask E univ p i j) (mask E univ q k l) = 0
  rw [masks_overlap hE.unit hE.independent univ p q i j k l, if_neg hil, if_neg hkj, sub_self]

/-- Independent support along either axis suffices for two diagonally
    phased couplings to commute. -/
theorem rectangles (hE : Laws E) (δ ε : ℂ) {p q u v : S → ℂ} {a b c d : I → ℂ}
    (h : apart p q u v ∨ apart a b c d) :
    Commute (ham E δ p q a b) (ham E ε u v c d) := by
  refine Commute.smul_left (Commute.smul_right (Commute.sum_left _ _ _ fun i _ =>
    Commute.sum_left _ _ _ fun j _ => Commute.sum_right _ _ _ fun k _ =>
    Commute.sum_right _ _ _ fun l _ => ?_) _) _
  dsimp only
  by_cases hw : a j * b i = 0
  · rw [hw, zero_smul]
    exact Commute.zero_left _
  by_cases hz : c l * d k = 0
  · rw [hz, zero_smul]
    exact Commute.zero_right _
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  rcases h with hs|ha
  · exact ((disjoint_masks hE.independent univ p u (fun s _ => (cross hs s).1.1) i j k l).mul_right
      (disjoint_masks hE.independent univ p v (fun s _ => (cross hs s).1.2) i j l k)).mul_left
      ((disjoint_masks hE.independent univ q u (fun s _ => (cross hs s).2.1) j i k l).mul_right
        (disjoint_masks hE.independent univ q v (fun s _ => (cross hs s).2.2) j i l k))
  · have gj := ha j (Or.inl (left_ne_zero_of_mul hw))
    have gi := ha i (Or.inr (right_ne_zero_of_mul hw))
    have gil : i ≠ l := by rintro rfl; exact (left_ne_zero_of_mul hz) gi.1
    have gik : i ≠ k := by rintro rfl; exact (right_ne_zero_of_mul hz) gi.2
    have gjl : j ≠ l := by rintro rfl; exact (left_ne_zero_of_mul hz) gj.1
    have gjk : j ≠ k := by rintro rfl; exact (right_ne_zero_of_mul hz) gj.2
    exact ((different_letters hE p u gil gjk.symm).mul_right
      (different_letters hE p v gik gjl.symm)).mul_left
      ((different_letters hE q u gjl gik.symm).mul_right
        (different_letters hE q v gjk gil.symm))

/-- Set-support version for a coarsened site alphabet. -/
theorem disjoint_rectangles (hE : Laws E) (δ ε : ℂ)
    {p q u v : S → ℂ} {a b c d : I → ℂ}
    {A B : Set S} {X Y : Set I}
    (hp : ∀ s, s ∉ A → p s = 0 ∧ q s = 0) (hu : ∀ s, s ∉ B → u s = 0 ∧ v s = 0)
    (ha : ∀ i, i ∉ X → a i = 0 ∧ b i = 0) (hc : ∀ i, i ∉ Y → c i = 0 ∧ d i = 0)
    (hd : Disjoint (A ×ˢ X) (B ×ˢ Y)) :
    Commute (ham E δ p q a b) (ham E ε u v c d) := by
  apply rectangles hE
  by_cases hs : ∃ s, s ∈ A ∧ s ∈ B
  · obtain ⟨s, hA, hB⟩ := hs
    right
    intro i hi
    apply hc
    intro hy
    have hx : i ∈ X := by
      by_contra hn
      rcases hi with h|h
      · exact h (ha i hn).1
      · exact h (ha i hn).2
    exact Set.disjoint_left.mp hd (show (s,i) ∈ A ×ˢ X from ⟨hA,hx⟩) ⟨hB,hy⟩
  · left
    intro s h
    apply hu
    intro hb
    have hn : s ∉ A := fun ha => hs ⟨s,ha,hb⟩
    rcases h with h|h
    · exact h (hp s hn).1
    · exact h (hp s hn).2

end FourierSchur.CombCommute

end
end

-- Connection
section

/-! # Unitary ordinary differential equations and endpoint regularization
A bounded radial modification lets Picard–Lindelöf run on a whole compact interval.
Conservation of the Gram operator and connectedness then remove the modification.
All norms are C*-algebra norms, so the arguments include the operator norm on
endomorphisms of a finite-dimensional complex Hilbert space.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Connection
open Set Filter
open scoped NNReal Topology
open FourierSchur.Transport

variable {A : Type*} [CStarAlgebra A]

def clip (x : A) : A := (2 / (1 + ‖x‖) : ℝ) • x

theorem clip_bound (x : A) : ‖clip x‖ ≤ 2 := by
  rw [clip, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < 2 / (1 + ‖x‖)),
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

theorem clip_lipschitz (x y : A) : ‖clip x - clip y‖ ≤ 4 * ‖x-y‖ := by
  let a : ℝ := 2 / (1 + ‖x‖)
  let b : ℝ := 2 / (1 + ‖y‖)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 2 := by
    unfold a
    rw [div_le_iff₀ (by positivity)]
    linarith [norm_nonneg x]
  have he : a-b = a * (‖y‖ - ‖x‖) / (1 + ‖y‖) := by
    unfold a b
    field_simp
    ring
  have h : |a-b| *‖y‖ ≤ 2 * ‖x-y‖ := by
    rw [he, abs_div, abs_of_pos (by positivity : 0 < 1 + ‖y‖), abs_mul, abs_of_pos ha,
      div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hy := norm_nonneg y
    have hdiff := abs_norm_sub_norm_le y x
    rw [norm_sub_rev] at hdiff
    have hn := mul_le_mul ha' hdiff (abs_nonneg _) (by norm_num)
    exact (mul_le_mul_of_nonneg_right hn hy).trans (by linarith [norm_nonneg (x-y)])
  have eq : clip x - clip y = a • (x-y) + (a-b) • y := by
    change a • x - b • y = _
    rw [smul_sub, sub_smul]; abel
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha]
  linarith [mul_le_mul_of_nonneg_right ha' (norm_nonneg (x-y))]

theorem compact_picard {a b s : ℝ} (hs : s ∈ Icc a b) (H : ℝ → A)
    (hc : ContinuousOn H (Icc a b)) :
    ∃ U : ℝ → A, U s = 1 ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt U (H t * clip (U t)) (Icc a b) t := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC s hs)
  have hm : 0 ≤ max (b-s) (s-a) := le_max_of_le_left (sub_nonneg.mpr hs.2)
  let R : ℝ≥0 := ⟨C * 2 * max (b-s) (s-a), by positivity⟩
  let L : ℝ≥0 := ⟨C*2,by positivity⟩
  let K : ℝ≥0 := ⟨C*4,by positivity⟩
  have h : IsPicardLindelof (fun t x => H t * clip x)
      (⟨s,hs⟩ : Icc a b) 1 R 0 L K := by
    constructor
    · intro t ht
      rw [lipschitzOnWith_iff_norm_sub_le]
      intro x _ y _
      change ‖H t * clip x - H t * clip y‖ ≤ C*4 * ‖x-y‖
      rw [← mul_sub, mul_assoc]
      exact (norm_mul_le _ _).trans (mul_le_mul (hC t ht) (clip_lipschitz x y) (norm_nonneg _) hC₀)
    · intro x _
      exact hc.mul continuousOn_const
    · intro t ht x _
      exact (norm_mul_le _ _).trans (mul_le_mul (hC t ht) (clip_bound x) (norm_nonneg _) hC₀)
    · change C*2*max (b-s) (s-a) ≤ C*2*max (b-s) (s-a) - ((0:ℝ≥0):ℝ)
      simp
  exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- The mixed Gram operator is a first integral for any pair of solutions. -/
theorem mixed_gram {U V H : ℝ → A} {S : Set ℝ} (ho : IsOpen S) (hc : IsPreconnected S)
    (hH : ∀ t ∈ S, star (H t) = -H t)
    (hU : ∀ t ∈ S, HasDerivAt U (H t * U t) t)
    (hV : ∀ t ∈ S, HasDerivAt V (H t * V t) t)
    {t s : ℝ} (ht : t ∈ S) (hs : s ∈ S) : star (U t) * V t = star (U s) * V s := by
  let W := (fun t => star (U t)) * V
  have hw (r : ℝ) (hr : r ∈ S) : HasDerivAt W 0 r := by
    have hm := (hU r hr).star.mul (hV r hr)
    rw [star_mul, hH r hr, mul_neg, neg_mul, mul_assoc, neg_add_cancel] at hm
    exact hm
  exact ho.is_const_of_deriv_eq_zero (f := W) hc
    (fun t ht => (hw t ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (hw _ ht).deriv) ht hs

theorem propagator_unitary {U H : ℝ → A} {S : Set ℝ} (ho : IsOpen S)
    (hc : IsPreconnected S) (hH : ∀ t ∈ S, star (H t) = -H t)
    (hU : ∀ t ∈ S, HasDerivAt U (H t * U t) t)
    {s : ℝ} (hs : s ∈ S) (hs₀ : U s = 1) (t : ℝ) (ht : t ∈ S) :
    U t ∈ unitary A := by
  have h (r : ℝ) (hr : r ∈ S) : star (U r) * U r = 1 := by
    rw [mixed_gram ho hc hH hU hU hr hs, hs₀, star_one, one_mul]
  have hcont : ContinuousOn U S := fun t ht => (hU t ht).continuousAt.continuousWithinAt
  refine Unitary.mem_iff.mpr ⟨h t ht, ?_⟩
  refine prefix_identity hc (fun r => U r * star (U r)) (hcont.mul hcont.star) ?_ hs ht ?_
  · intro r hr
    rw [mul_assoc, ← mul_assoc (star (U r)), h r hr, one_mul]
  · simp [hs₀]

theorem propagator_unique {U V H : ℝ → A} {S : Set ℝ} (ho : IsOpen S)
    (hc : IsPreconnected S) (hH : ∀ t ∈ S, star (H t) = -H t)
    (hU : ∀ t ∈ S, HasDerivAt U (H t * U t) t)
    (hV : ∀ t ∈ S, HasDerivAt V (H t * V t) t)
    {s : ℝ} (hs : s ∈ S) (hs₀ : U s = 1) (hs₁ : V s = 1) (t : ℝ) (ht : t ∈ S) :
    U t = V t := by
  have hm := mixed_gram ho hc hH hU hV ht hs
  rw [hs₀,hs₁, star_one,one_mul] at hm
  have hu := (Unitary.mem_iff.mp (propagator_unitary ho hc hH hU hs hs₀ t ht)).2
  calc
    U t = U t * (star (U t) * V t) := by rw [hm,mul_one]
    _ = V t := by rw [← mul_assoc, hu, one_mul]

theorem compact_propagator [Nontrivial A] {a b s : ℝ} (hs : s ∈ Ioo a b) (H : ℝ → A)
    (hc : ContinuousOn H (Icc a b)) (hH : ∀ t ∈ Ioo a b, star (H t) = -H t) :
    ∃ U : ℝ → A, U s = 1 ∧ ∀ t ∈ Ioo a b, HasDerivAt U (H t * U t) t := by
  obtain ⟨U,h0,hu⟩ := compact_picard (Ioo_subset_Icc_self hs) H hc
  let G := fun t => (2 / (1 + ‖U t‖) : ℝ) • H t
  have hG (t : ℝ) (ht : t ∈ Ioo a b) : star (G t) = -G t := by
    unfold G
    rw [star_smul, star_trivial, hH t ht, smul_neg]
  have hU (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt U (G t * U t) t := by
    unfold G
    rw [smul_mul_assoc, ← mul_smul_comm]
    exact (hu t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨U,h0,fun t ht => ?_⟩
  have hn := CStarRing.norm_of_mem_unitary
    (propagator_unitary isOpen_Ioo isPreconnected_Ioo hG hU hs h0 t ht)
  have hm := hU t ht
  unfold G at hm
  rw [hn, one_add_one_eq_two, div_self (two_ne_zero : (2:ℝ) ≠ 0), one_smul] at hm
  exact hm

/-- Extend compact solutions across all compact subintervals containing s. -/
theorem propagator [Nontrivial A] (S : Set ℝ) (s : ℝ) (hs : s ∈ S) (H : ℝ → A)
    (hc : ContinuousOn H S) (hH : ∀ t ∈ S, star (H t) = -H t)
    (cover : ∀ t ∈ S, ∃ a b, s ∈ Ioo a b ∧ t ∈ Ioo a b ∧ Icc a b ⊆ S) :
    ∃ U : ℝ → A, U s = 1 ∧ (∀ t ∈ S, U t ∈ unitary A) ∧
      ∀ t ∈ S, HasDerivAt U (H t * U t) t := by
  classical
  choose a b ha hb hc' using fun t : S => cover t t.property
  have hsub (t : S) : Ioo (a t) (b t) ⊆ S := Ioo_subset_Icc_self.trans (hc' t)
  choose V h0 hd using fun t : S => compact_propagator (ha t) H (hc.mono (hc' t))
    (fun r hr => hH r (hsub t hr))
  let U : ℝ → A := fun r => if hr : r ∈ S then V ⟨r,hr⟩ r else 1
  have he (t : S) (r : ℝ) (hr : r ∈ Ioo (a t) (b t)) : U r = V t r := by
    have hr' := hsub t hr
    unfold U
    rw [dif_pos hr']
    let u : S := ⟨r,hr'⟩
    exact propagator_unique
      (S := Ioo (a u) (b u) ∩ Ioo (a t) (b t)) (H := H)
      (isOpen_Ioo.inter isOpen_Ioo)
      ((convex_Ioo (a u) (b u)).inter (convex_Ioo (a t) (b t))).isPreconnected
      (fun y hy => hH y (hsub t hy.2)) (fun y hy => hd u y hy.1) (fun y hy => hd t y hy.2)
      ⟨ha u,ha t⟩ (h0 u) (h0 t) r ⟨hb u,hr⟩
  refine ⟨U,(he ⟨s,hs⟩ s (ha _)).trans (h0 _), ?_, ?_⟩
  · intro t ht
    let u : S := ⟨t,ht⟩
    rw [he u t (hb u)]
    exact propagator_unitary isOpen_Ioo isPreconnected_Ioo (fun y hy => hH y (hsub u hy))
      (hd u) (ha u) (h0 u) t (hb u)
  · intro t ht
    let u : S := ⟨t,ht⟩
    rw [he u t (hb u)]
    exact (hd u t (hb u)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (hb u)) (he u))

/-- Remove the residue frame at a finite pole. The residue is skew-adjoint
    and already includes the factor -ih. -/
def stripped (B : A) (U : ℝ → A) (t : ℝ) : A :=
  NormedSpace.exp ((-Real.log t) • B) * U t

theorem stripped_unitary (B : A) (U : ℝ → A)
    (hB : star B = -B) {t : ℝ} (hu : U t ∈ unitary A) : stripped B U t ∈ unitary A := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  refine (unitary A).mul_mem (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_) hu
  change star ((-Real.log t) • B) = -((-Real.log t) • B)
  rw [star_smul, star_trivial, hB, smul_neg]

theorem stripped_deriv (B R : A) (U : ℝ → A) {t : ℝ} (ht : 0 < t)
    (hd : HasDerivAt U ((t⁻¹ • B + R) * U t) t) :
    HasDerivAt (stripped B U)
      (NormedSpace.exp ((-Real.log t) • B) * (R * U t)) t := by
  let F : ℝ → A := fun r => NormedSpace.exp ((-Real.log r) • B)
  have hf : HasDerivAt F ((-t⁻¹) • (F t * B)) t :=
    (hasDerivAt_exp_smul_const B (-Real.log t)).scomp (h := fun u => -Real.log u) t (Real.hasDerivAt_log ht.ne').fun_neg
  have hm := hf.mul hd
  rw [neg_smul, neg_mul, smul_mul_assoc, add_mul, smul_mul_assoc, mul_add, mul_smul_comm,
    mul_assoc, neg_add_cancel_left] at hm
  exact hm

theorem stripped_limit (B : A) (U : ℝ → A) (hB : star B = -B) {a K : ℝ} (ha : 0 < a)
    (hK : 0 ≤ K) (hu : ∀ t ∈ Ioc 0 a, U t ∈ unitary A)
    (hd : ∀ t ∈ Ioc 0 a, ∃ R : A, ‖R‖ ≤ K ∧ HasDerivAt U ((t⁻¹ • B + R) * U t) t) :
    ∃ u ∈ unitary A, Tendsto (stripped B U) (𝓝[>] 0) (𝓝 u) ∧
      ∀ t ∈ Ioc 0 a, ‖stripped B U t - u‖ ≤ K*t := by
  refine finite_endpoint isClosed_unitary ha hK (stripped B U)
    (fun r hr => stripped_unitary B U hB (hu r hr)) ?_ ?_
  · intro t ht
    obtain ⟨R,_,hR⟩ := hd t ht
    exact (stripped_deriv B R U ht.1 hR).differentiableAt
  · intro t ht
    obtain ⟨R,hR',hR⟩ := hd t ht
    have hv : NormedSpace.exp ((-Real.log t) • B) ∈ unitary A := by
      let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
      apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
      change star ((-Real.log t) • B) = -((-Real.log t) • B)
      rw [star_smul, star_trivial, hB, smul_neg]
    rw [(stripped_deriv B R U ht.1 hR).deriv, CStarRing.norm_mem_unitary_mul _ hv,
      CStarRing.norm_mul_mem_unitary _ (hu t ht)]
    exact hR'

/-- Compare the outgoing coefficient to the incoming one, both obtained
    from the same unitary fundamental solution. -/
def transport (F G : ℝ → A) (t : ℝ) : A := G t * star (F t)

def Regularized (F G : ℝ → A) (K : ℝ) : Prop :=
  ∃ V ∈ unitary A, Tendsto (transport F G) (𝓝[>] 0) (𝓝 V) ∧
    ∀ t ∈ Ioc (0 : ℝ) (1/2), ‖transport F G t - V‖ ≤ K*t

theorem combine_limits {F G : ℝ → A} {C D : ℝ}
    (hF : ∀ t ∈ Ioc (0:ℝ) (1/2), F t ∈ unitary A)
    (h₁ : ∃ u ∈ unitary A, Tendsto F (𝓝[>] 0) (𝓝 u) ∧
      ∀ t ∈ Ioc (0:ℝ) (1/2), ‖F t - u‖ ≤ C*t)
    (h₂ : ∃ u ∈ unitary A, Tendsto G (𝓝[>] 0) (𝓝 u) ∧
      ∀ t ∈ Ioc (0:ℝ) (1/2), ‖G t - u‖ ≤ D*t) :
    Regularized F G (C+D) := by
  obtain ⟨u,hu,lu,eu⟩ := h₁
  obtain ⟨v,hv,lv,ev⟩ := h₂
  refine ⟨v * star u,(unitary A).mul_mem hv (Unitary.star_mem hu),lv.mul lu.star,fun t ht => ?_⟩
  have he : transport F G t - v * star u =
      (G t - v) * star (F t) + v * star (F t - u) := by
    rw [transport, star_sub, sub_mul, mul_sub]; abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (hF t ht)),
    CStarRing.norm_mem_unitary_mul _ hv,norm_star]
  linarith [eu t ht,ev t ht]

def phi (X Y : A) (t : ℝ) : A := t⁻¹ • X + (t-1)⁻¹ • Y

theorem phi_cover (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ a b : ℝ, (1/2 : ℝ) ∈ Ioo a b ∧ t ∈ Ioo a b ∧ Icc a b ⊆ Ioo (0:ℝ) 1 := by
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min (show (0:ℝ)<1/2 by norm_num) ht.1)
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt (show (1/2:ℝ)<1 by norm_num) ht.2)
  exact ⟨a,b,⟨(lt_min_iff.mp ha').1,(max_lt_iff.mp hb).1⟩,
    ⟨(lt_min_iff.mp ha').2,(max_lt_iff.mp hb).2⟩,
    fun _ hz => ⟨ha.trans_le hz.1,hz.2.trans_lt hb'⟩⟩

theorem phi_finite (X Y : A) (U : ℝ → A) (hX : star X = -X)
    (hu : ∀ t ∈ Ioo (0:ℝ) 1, U t ∈ unitary A)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt U (phi X Y t * U t) t) :
    ∃ u ∈ unitary A, Tendsto (stripped X U) (𝓝[>] 0) (𝓝 u) ∧
      ∀ t ∈ Ioc (0:ℝ) (1/2), ‖stripped X U t - u‖ ≤ 2*‖Y‖*t := by
  have hsub : Ioc (0:ℝ) (1/2) ⊆ Ioo (0:ℝ) 1 := fun t ht => ⟨ht.1,by linarith [ht.2]⟩
  refine stripped_limit X U hX (by norm_num) (by positivity) (fun t ht => hu t (hsub ht)) ?_
  intro t ht
  refine ⟨(t-1)⁻¹ • Y,?_,hd t (hsub ht)⟩
  rw [norm_smul, Real.norm_eq_abs,abs_inv]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hp : (1/2:ℝ) ≤ |t-1| := by linarith [neg_le_abs (t-1),ht.2]
  exact (inv_anti₀ (by norm_num) hp).trans_eq (by norm_num)

theorem reflected_phi (X Y : A) (U : ℝ → A)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt U (phi X Y t * U t) t)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun r => U (1-r)) (phi Y X t * U (1-t)) t := by
  have ht' : 1-t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hr : HasDerivAt (fun u : ℝ => 1-u) (-1) t := (hasDerivAt_id' t).const_sub 1
  have hh := (hd (1-t) ht').scomp (h := fun r => 1-r) t hr
  refine hh.congr_deriv ?_
  rw [neg_one_smul, ← neg_mul, phi, phi, show 1-t-1 = -t by ring, show 1-t = -(t-1) by ring,
    inv_neg, inv_neg, neg_smul, neg_smul, neg_add, neg_neg, neg_neg, add_comm]

/-- Existence, unitarity and linear truncation error for the two-pole connection
    (6.2), stated in terms of the skew-adjoint residues X and Y. -/
theorem phi_regularization [Nontrivial A] (X Y : A) (hX : star X = -X) (hY : star Y = -Y) :
    ∃ U : ℝ → A, U (1/2) = 1 ∧ (∀ t ∈ Ioo (0:ℝ) 1, U t ∈ unitary A) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt U (phi X Y t * U t) t) ∧
      Regularized (stripped X U) (stripped Y (fun t => U (1-t))) (2*‖Y‖+2*‖X‖) := by
  have hcont : ContinuousOn (phi X Y) (Ioo (0:ℝ) 1) := by
    have h₁ : ContinuousOn (fun t : ℝ => t⁻¹) (Ioo (0:ℝ) 1) :=
      continuousOn_id.inv₀ (fun _ h => ne_of_gt h.1)
    have h₂ : ContinuousOn (fun t : ℝ => (t-1)⁻¹) (Ioo (0:ℝ) 1) :=
      (continuousOn_id.sub (continuousOn_const (c := (1:ℝ)))).inv₀
        (fun _ h => sub_ne_zero.mpr h.2.ne)
    exact (h₁.smul (continuousOn_const (c := X))).add (h₂.smul (continuousOn_const (c := Y)))
  have hsk (t : ℝ) (_ : t ∈ Ioo (0:ℝ) 1) : star (phi X Y t) = -phi X Y t := by
    simp [phi, star_smul,hX,hY,add_comm]
  obtain ⟨U,h0,hu,hd⟩ := propagator _ _ (by norm_num : (1/2:ℝ) ∈ Ioo (0:ℝ) 1)
    (phi X Y) hcont hsk phi_cover
  refine ⟨U,h0,hu,hd,combine_limits ?_ (phi_finite X Y U hX hu hd)
    (phi_finite Y X (fun t => U (1-t)) hY ?_ (reflected_phi X Y U hd))⟩
  · intro t ht
    exact stripped_unitary X U hX (hu t ⟨ht.1,by linarith [ht.2]⟩)
  · intro t ht
    exact hu (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩

/-- The two nonconstant modes of (6.3) after conjugating by the number
    operator. The residue already includes the factor −ih. -/
def twist (B P Q : A) (t : ℝ) : A := t⁻¹ • Infinity.field B P Q t

theorem oscillation_bound (t : ℝ) : ‖cis t - 1‖ ≤ |t| := by
  rw [cis,mul_comm _ Complex.I,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem twist_remainder (B P Q : A) {t : ℝ} (ht : 0 < t) :
    ‖twist B P Q t - t⁻¹ • (B + P + Q)‖ ≤ ‖P‖ + ‖Q‖ := by
  have he : Infinity.field B P Q t - (B + P + Q) =
      (cis t - 1) • P + (cis (-t) - 1) • Q := by
    rw [Infinity.field,sub_smul,sub_smul,one_smul,one_smul]; abel
  rw [twist, ← smul_sub, he, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht,
    inv_mul_le_iff₀ ht, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((oscillation_bound t).trans_eq (abs_of_pos ht)) (norm_nonneg _)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((oscillation_bound (-t)).trans_eq
      ((abs_neg t).trans (abs_of_pos ht))) (norm_nonneg _)

theorem twist_skew (B P Q : A) (hB : star B = -B) (hP : star P = -Q) (t : ℝ) :
    star (twist B P Q t) = -twist B P Q t := by
  have hQ : star Q = -P := by
    have he := congrArg star hP
    rw [star_star,star_neg] at he
    rw [he,neg_neg]
  simp only [twist, Infinity.field, star_smul, star_trivial, star_add, hB, hP, hQ,
    cis_star, smul_neg, neg_neg]
  simp only [smul_add,smul_neg]
  abel

theorem twist_cover (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
    ∃ a b : ℝ, (1:ℝ) ∈ Ioo a b ∧ t ∈ Ioo a b ∧ Icc a b ⊆ Ioi (0:ℝ) := by
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min (show (0:ℝ)<1 by norm_num) ht)
  obtain ⟨b,hb⟩ := exists_gt (max (1:ℝ) t)
  exact ⟨a,b,⟨(lt_min_iff.mp ha').1,(max_lt_iff.mp hb).1⟩,
    ⟨(lt_min_iff.mp ha').2,(max_lt_iff.mp hb).2⟩,
    fun _ hz => ha.trans_le hz.1⟩

def twistCost (B P Q : A) : ℝ :=
  (‖P‖+‖Q‖) + ((‖P‖+‖Q‖) * (2+2*‖B‖+‖P‖+‖Q‖))

/-- The full regularized half-line transport for a constant mode and
    frequencies +1 and −1. No analytic existence hypothesis on U is needed. -/
theorem twist_regularization [Nontrivial A] (B P Q : A) (hB : star B = -B) (hP : star P = -Q) :
    ∃ U : ℝ → A, U 1 = 1 ∧ (∀ t > (0:ℝ), U t ∈ unitary A) ∧
      (∀ t > (0:ℝ), HasDerivAt U (twist B P Q t * U t) t) ∧
      Regularized (stripped (B+P+Q) U) (Infinity.framed B U) (twistCost B P Q) := by
  have hQ : star Q = -P := by
    have he := congrArg star hP
    rw [star_star,star_neg] at he
    rw [he,neg_neg]
  have hsum : star (B+P+Q) = -(B+P+Q) := by rw [star_add,star_add,hB,hP,hQ]; abel
  have hcont : ContinuousOn (twist B P Q) (Ioi (0:ℝ)) := by
    have hfield : Continuous (Infinity.field B P Q) := by
      unfold Infinity.field cis
      fun_prop
    have h₁ : ContinuousOn (fun t : ℝ => t⁻¹) (Ioi (0:ℝ)) := continuousOn_id.inv₀ (fun _ h => ne_of_gt h)
    exact h₁.smul hfield.continuousOn
  obtain ⟨U,h0,hu,hd⟩ := propagator _ _ (by norm_num : (1:ℝ) ∈ Ioi (0:ℝ))
    (twist B P Q) hcont (fun t _ => twist_skew B P Q hB hP t) twist_cover
  have hi := Infinity.infinite_endpoint B P Q U hB hu
    (fun t ht => by simpa only [twist,smul_mul_assoc] using hd t ht)
  refine ⟨U,h0,hu,hd,combine_limits (C := ‖P‖ + ‖Q‖)
    (fun t ht => stripped_unitary (B+P+Q) U hsum (hu t ht.1)) ?_ hi⟩
  refine stripped_limit _ _ hsum (by norm_num) (by positivity) (fun t ht => hu t ht.1) ?_
  intro t ht
  refine ⟨_, twist_remainder B P Q ht.1,?_⟩
  rw [show t⁻¹ • (B+P+Q) + (twist B P Q t - t⁻¹ • (B+P+Q)) = twist B P Q t by abel]
  exact hd t ht.1

open FourierSchur.ModeDecomposition

/-- The generator −ihH. -/
def residue (h : ℝ) (H : A) : A := (-Complex.I) • (h • H)

theorem residue_skew (h : ℝ) {H : A} (hH : IsSelfAdjoint H) :
    star (residue h H) = -residue h H := by
  simp [residue,star_smul,hH.star_eq]

theorem residue_norm (h : ℝ) (H : A) : ‖residue h H‖ = |h| *‖H‖ := by
  simp [residue,norm_smul]

theorem regularized_mono {F G : ℝ → A} {C D : ℝ} (h : Regularized F G C)
    (hle : C ≤ D) : Regularized F G D := by
  obtain ⟨u,hu,hl,he⟩ := h
  exact ⟨u,hu,hl,fun t ht => (he t ht).trans (mul_le_mul_of_nonneg_right hle ht.1.le)⟩

/-- Lemma F.1 for (6.2), including existence of a unitary fundamental solution,
    both endpoint frames and a dimension-independent numerical constant. -/
theorem lemma_F_1_phi [Nontrivial A] (h : ℝ) (H K : A)
    (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K) :
    ∃ U : ℝ → A, U (1/2) = 1 ∧ (∀ t ∈ Ioo (0:ℝ) 1, U t ∈ unitary A) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt U (phi (residue h H) (residue h K) t * U t) t) ∧
      Regularized (stripped (residue h H) U) (stripped (residue h K) (fun t => U (1-t)))
        (2*|h| * (‖H‖ + ‖K‖)) := by
  obtain ⟨U,h0,hu,hd,hr⟩ := phi_regularization _ _ (residue_skew h hH) (residue_skew h hK)
  refine ⟨U,h0,hu,hd,regularized_mono hr ?_⟩
  rw [residue_norm,residue_norm]
  exact le_of_eq (by ring)

variable {ι : Type*}

theorem adjacent_residue {E : ι → A} {n : ι → ℤ} {H : A} (h : ℝ) (ha : Adjacent E n H) :
    Adjacent E n (residue h H) := by
  intro i j hij
  rw [residue, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ha i j hij,
    smul_zero,smul_zero]

/-- Lemma F.1 for (6.3) with a finite integer spectral resolution and transitions
    of size at most one. The incoming residue is −ihH and the outgoing one is
    its component commuting with the integer-spectrum operator. -/
theorem lemma_F_1_twist [Fintype ι] [Nontrivial A] (h : ℝ) {E : ι → A} (hE : Resolution E)
    {n : ι → ℤ} {H : A} (hH : IsSelfAdjoint H) (ha : Adjacent E n H) :
    ∃ U : ℝ → A, U 1 = 1 ∧ (∀ t > (0:ℝ), U t ∈ unitary A) ∧
      (∀ t > (0:ℝ), HasDerivAt U (t⁻¹ • (rotation (number E n) t * residue h H *
        rotation (number E n) (-t) * U t)) t) ∧
      Regularized (stripped (residue h H) U)
        (Infinity.framed (mode E n (residue h H) 0) U)
        (2*(|h| * ‖H‖)*(3+4*(|h| * ‖H‖))) := by
  have hadj := adjacent_residue h ha
  have hsk := residue_skew h hH
  obtain ⟨U,h0,hu,hd,hr⟩ := twist_regularization _ _ _
    (mode_zero_star hE n _ hsk) (mode_one_star hE n _ hsk)
  rw [mode_sum hE hadj] at hr
  refine ⟨U,h0,hu,?_,regularized_mono hr ?_⟩
  · intro t ht
    rw [decomposition hE hadj]
    simpa only [twist,smul_mul_assoc] using hd t ht
  · obtain ⟨h₀,h₁,h₂⟩ := mode_bounds hE hadj
    rw [← residue_norm h H]
    unfold twistCost
    calc
      _ ≤ 2 * ‖residue h H‖ + (2 * ‖residue h H‖) * (2 + 4 * ‖residue h H‖) :=
        add_le_add (by linarith) (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
      _ = _ := by ring

theorem phi_budget {h M X Y : ℝ} (hh : |h| ≤ 1) (hX : X ≤ M) (hY : Y ≤ M)
    (hp : 0 ≤ X) (hq : 0 ≤ Y) : 2*|h| * (X+Y) ≤ 4*M := by
  have h := mul_le_mul_of_nonneg_right hh (add_nonneg hp hq)
  linarith

theorem twist_budget {h M X : ℝ} (hh : |h| ≤ 1) (hX : X ≤ M) (hp : 0 ≤ X) (hm : 1 ≤ M) :
    2*(|h| * X)*(3+4*(|h| * X)) ≤ 14*M^2 := by
  have h : |h| * X ≤ M := (mul_le_mul_of_nonneg_right hh hp).trans (by simpa using hX)
  calc
    _ ≤ (2*M) * (7*M) := mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    _ = _ := by ring

theorem exp_budget {h c L : ℝ} (hh : h ∈ Icc (-1:ℝ) 0)
    (hc : 0 ≤ c) (hL : 0 ≤ L) (X : ℝ) (hp : 0 ≤ X) (hX : X ≤ Real.exp (c*L)) :
    2*(|h| * X)*(3+4*(|h| * X)) ≤ 14*Real.exp (2*c*L) := by
  have hh' : |h| ≤ 1 := abs_le.mpr ⟨hh.1,hh.2.trans zero_le_one⟩
  rw [show 2*c*L = c*L+c*L by ring, Real.exp_add, ← sq]
  exact twist_budget hh' hX hp (Real.one_le_exp (mul_nonneg hc hL))

end FourierSchur.Connection

end
end
