import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Complex.Isometry
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.GCD

-- Grid Cutoff Kernel
section

/-! # G.3. Derivatives of the compactly supported beta kernel

The auxiliary powers of 1 + 2t keep the differentiation recurrence closed.
Only two terms occur at each step, and their indices have bounded sum.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridCutoffKernel
open Set Filter
open scoped Topology
variable {p k n N : ℕ}

def clipped (n : ℕ) (x : ℝ) := (max 0 x)^n

theorem clipped_deriv (hn : 0 < n) (x : ℝ) :
    HasDerivAt (clipped (n+1)) ((↑(n+1 : ℕ) : ℝ) * clipped n x) x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [clipped,max_eq_left h.le,zero_pow hn.ne',mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    simp [clipped,max_eq_left (le_of_lt hy)]
  · rw [clipped,max_self,zero_pow hn.ne',mul_zero]
    have h₁ : HasDerivWithinAt (clipped (n+1)) 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr_of_mem _ (show (0:ℝ) ∈ Iic 0 from mem_Iic.mpr le_rfl)
      intro y hy
      simp [clipped,max_eq_left (show y ≤ 0 from hy)]
    have h₂ : HasDerivWithinAt (clipped (n+1)) 0 (Ici 0) 0 := by
      have hd : HasDerivAt (fun y : ℝ => y^(n+1)) 0 0 := by
        simpa [zero_pow hn.ne'] using hasDerivAt_pow (n+1) (0:ℝ)
      apply hd.hasDerivWithinAt.congr_of_mem _ (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
      intro y hy
      simp [clipped,max_eq_right (show 0 ≤ y from hy)]
    rw [← hasDerivWithinAt_univ,← Iic_union_Ici (a:=(0:ℝ))]
    exact h₁.union h₂
  · rw [clipped,max_eq_right h.le]
    have hd : HasDerivAt (fun y : ℝ => y^(n+1)) ((↑(n+1 : ℕ) : ℝ)*x^n) x := by
      simpa using hasDerivAt_pow (n+1) x
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    simp [clipped,max_eq_right (le_of_lt hy)]

def u (t : ℝ) := 1 + 2*t
def q (t : ℝ) := 1 - (u t)^2
def term (k n : ℕ) (t : ℝ) := (u t)^k * clipped n (q t)

theorem u_deriv (t : ℝ) : HasDerivAt u 2 t :=
  (hasDerivAt_const_mul (x:=t) (2:ℝ)).const_add 1

theorem q_deriv (t : ℝ) : HasDerivAt q (-4*u t) t := by
  exact (((u_deriv t).pow 2).const_sub 1).congr_deriv (by norm_num; ring)

theorem term_deriv (k : ℕ) (hn : 0 < n) (t : ℝ) :
    HasDerivAt (term k (n+1))
      ((2*(k:ℝ)) * term (k-1) (n+1) t - (4*↑(n+1 : ℕ)) * term (k+1) n t) t := by
  have h := (clipped_deriv hn (q t)).comp t (q_deriv t)
  apply (((u_deriv t).pow k).mul h).congr_deriv
  simp only [term,Function.comp_apply,Pi.pow_apply,pow_succ (u t) k]
  ring

theorem deriv_term (k : ℕ) (hn : 0 < n) :
    deriv (term k (n+1)) =
      (fun t => (2*(k:ℝ)) * term (k-1) (n+1) t) -
      (fun t => (4*↑(n+1 : ℕ)) * term (k+1) n t) :=
  funext fun t => (term_deriv k hn t).deriv

theorem continuous_term (k n : ℕ) : Continuous (term k n) := by
  unfold term clipped q u
  fun_prop

theorem smooth_term (hp : p < n) (k : ℕ) : ContDiff ℝ (p:ℕ) (term k n) := by
  induction p generalizing k n with
  | zero => simpa using continuous_term k n
  | succ p ih =>
    obtain _|n := n
    · omega
    have hn : 0 < n := by omega
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t => (term_deriv k hn t).differentiableAt,by simp,?_⟩
    rw [deriv_term k hn]
    exact (contDiff_const.mul (ih (n:=n+1) (by omega) (k-1))).sub
      (contDiff_const.mul (ih (n:=n) (by omega) (k+1)))

theorem term_le (k : ℕ) (hn : 0 < n) (t : ℝ) : ‖term k n t‖ ≤ 1 := by
  by_cases h : q t ≤ 0
  · simp [term,clipped,max_eq_left h,zero_pow hn.ne']
  have ht : |u t| ≤ 1 := by
    unfold q at h
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (u t + 1)],by nlinarith [sq_nonneg (u t - 1)]⟩
  have hq : |max 0 (q t)| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (sub_le_self _ (sq_nonneg _))
  rw [term,clipped,norm_mul,norm_pow,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) ht) (by positivity)
    (pow_le_one₀ (abs_nonneg _) hq)

theorem bound (hp : p < n) (hs : k+n ≤ N) (t : ℝ) :
    ‖iteratedDeriv p (term k n) t‖ ≤ (4*(N:ℝ))^p := by
  induction p generalizing k n with
  | zero =>
    rw [iteratedDeriv_zero,pow_zero]
    exact term_le k hp _
  | succ p ih =>
    obtain _|n := n
    · omega
    have hn : 0 < n := by omega
    have h₁ : ContDiff ℝ (p:ℕ) (fun t => (2*(k:ℝ)) * term (k-1) (n+1) t) :=
      contDiff_const.mul (smooth_term (by omega) _)
    have h₂ : ContDiff ℝ (p:ℕ) (fun t => (4*↑(n+1 : ℕ)) * term (k+1) n t) :=
      contDiff_const.mul (smooth_term (by omega) _)
    rw [iteratedDeriv_succ',deriv_term k hn,iteratedDeriv_sub h₁.contDiffAt h₂.contDiffAt,
      iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field]
    apply (norm_sub_le _ _).trans
    rw [norm_mul (2*(k:ℝ)),norm_mul ((4:ℝ)*↑(n+1 : ℕ)),Real.norm_of_nonneg (by positivity : 0 ≤ 2*(k:ℝ)),
      Real.norm_of_nonneg (by positivity : 0 ≤ (4:ℝ)*↑(n+1 : ℕ)),pow_succ']
    have b₁ := ih (k:=k-1) (n:=n+1) (by omega) (by omega)
    have b₂ := ih (k:=k+1) (n:=n) (by omega) (by omega)
    refine (add_le_add (mul_le_mul_of_nonneg_left b₁ (by positivity))
      (mul_le_mul_of_nonneg_left b₂ (by positivity))).trans ?_
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hs' : (k:ℝ) + ↑(n+1:ℕ) ≤ N := by exact_mod_cast hs
    linarith [show 0 ≤ (k:ℝ) by positivity]

end FourierSchur.GridCutoffKernel

end
end

-- Grid Primitive Base
section

/-! # Fourier primitives for Lemma G.3

The integrating factor separates the moving endpoint from the exponential.
The primitive commutes with differentiation for functions vanishing on
the initial half-line, including at its endpoint.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.GridPrimitive
open MeasureTheory Set
variable {f : ℝ → ℂ} {p : ℕ}

def a (ν : ℝ) : ℝ := 1 / (1 + ν)
def b (ν : ℝ) : ℝ := ν / (1 + ν)
def freq (ν : ℝ) (m : ℤ) : ℂ := (m : ℂ) * Complex.I * (ν : ℂ)
def wave (c : ℂ) (t : ℝ) : ℂ := Complex.exp (c * (t : ℂ))
def base (c : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  wave (-c) t * ∫ u in (-1:ℝ)..t, wave c u * f u

theorem diff_le {q : ℕ} (hf : ContDiff ℝ p f) (h : q ≤ p) : ContDiff ℝ q f :=
  hf.of_le (Nat.cast_le.mpr h)

theorem diff_deriv (hf : ContDiff ℝ (p+1 : ℕ) f) : ContDiff ℝ p (deriv f) := by
  rw [Nat.cast_succ] at hf
  exact hf.deriv'

theorem flat_deriv (hf : ∀ t ≤ -1, f t = 0) : ∀ t ≤ -1, deriv f t = 0 := by
  intro t ht
  by_cases hd : DifferentiableAt ℝ f t
  · have he : EqOn f (0 : ℝ → ℂ) (Iic t) := fun x hx => hf _ (le_trans hx ht)
    rw [← hd.derivWithin (uniqueDiffWithinAt_Iic t),derivWithin_congr he (hf _ ht),
      derivWithin_zero]
    rfl
  exact deriv_zero_of_not_differentiableAt hd

theorem flat_iterated (hf : ∀ t ≤ -1, f t = 0) (p : ℕ) :
    ∀ t ≤ -1, iteratedDeriv p f t = 0 := by
  induction p with
  | zero => rw [iteratedDeriv_zero]; exact hf
  | succ p ih => rw [iteratedDeriv_succ]; exact flat_deriv ih

theorem wave_smooth (c : ℂ) (p : ℕ) : ContDiff ℝ p (wave c) := by
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

theorem wave_continuous (c : ℂ) : Continuous (wave c) := (wave_smooth c 0).continuous

theorem wave_deriv (c : ℂ) (t : ℝ) : HasDerivAt (wave c) (c * wave c t) t := by
  have h := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
  unfold wave
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, one_mul, mul_comm c]
    using h.cexp

theorem wave_cancel (c : ℂ) (t : ℝ) : wave (-c) t * wave c t = 1 := by
  rw [wave,wave,← Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero]

theorem prim_deriv (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ u in (-1:ℝ)..t, f u) (f t) t := by
  exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem prim_smooth (hf : ContDiff ℝ p f) :
    ContDiff ℝ (p+1 : ℕ) (fun t : ℝ => ∫ u in (-1:ℝ)..t, f u) := by
  rw [Nat.cast_succ,contDiff_succ_iff_deriv]
  refine ⟨fun t => (prim_deriv hf.continuous t).differentiableAt,by simp,?_⟩
  rw [show deriv (fun t : ℝ => ∫ u in (-1:ℝ)..t, f u) = f from
    funext (fun t => (prim_deriv hf.continuous t).deriv)]
  exact hf

theorem base_smooth (c : ℂ) (hf : ContDiff ℝ p f) : ContDiff ℝ (p+1 : ℕ) (base c f) :=
  (wave_smooth (-c) _).mul (prim_smooth ((wave_smooth c _).mul hf))

theorem base_deriv (c : ℂ) (hf : Continuous f) (t : ℝ) :
    HasDerivAt (base c f) (f t - c * base c f t) t := by
  have h := (wave_deriv (-c) t).mul (prim_deriv ((wave_continuous c).mul hf) t)
  simp only [Pi.mul_apply] at h
  rw [← mul_assoc (wave (-c) t) (wave c t),wave_cancel,one_mul] at h
  convert h using 1 <;> try rfl
  unfold base
  ring

theorem base_zero (c : ℂ) (hf : ∀ t ≤ -1, f t = 0) : ∀ t ≤ -1, base c f t = 0 := by
  intro t ht
  have he : ∫ u in (-1:ℝ)..t, wave c u * f u = ∫ _ in (-1:ℝ)..t, (0:ℂ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    rw [hf u (hu.2.trans (max_le le_rfl ht)),mul_zero]
  simp [base,he]

theorem base_integral (c : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    base c f t = ∫ u in (-1:ℝ)..t, Complex.exp (-c * (↑t - ↑u)) * f u := by
  rw [base,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [← mul_assoc,wave,wave,← Complex.exp_add,show -c * (t:ℂ) + c * u = -c * (↑t - ↑u) by ring]

theorem base_parts (c : ℂ) (hf : ContDiff ℝ 1 f) (hz : f (-1) = 0) (t : ℝ) :
    c * base c f t + base c (deriv f) t = f t := by
  have hc := wave_continuous c
  have hd := contDiff_one_iff_deriv.mp hf
  have h₁ : Continuous (fun u => c * (wave c u * f u)) := continuous_const.mul (hc.mul hf.continuous)
  have h₂ : Continuous (fun u => wave c u * deriv f u) := hc.mul hd.2
  have h (u : ℝ) : HasDerivAt (fun v => wave c v * f v)
      (c * (wave c u * f u) + wave c u * deriv f u) u := by
    rw [← mul_assoc]
    exact (wave_deriv c u).mul (hd.1 u).hasDerivAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (-1:ℝ)) (b := t) (fun u _ => h u) ((h₁.add h₂).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,hz,mul_zero,sub_zero] at he
  unfold base
  rw [mul_left_comm c,← mul_add,he,← mul_assoc,wave_cancel,one_mul]

theorem base_commute (c : ℂ) (hf : ContDiff ℝ 1 f) (hz : f (-1) = 0) :
    deriv (base c f) = base c (deriv f) := by
  funext t
  rw [(base_deriv c hf.continuous t).deriv,sub_eq_iff_eq_add',← base_parts c hf hz t]

theorem base_iterated (c : ℂ) (hf : ContDiff ℝ p f) (hz : ∀ t ≤ -1, f t = 0) :
    iteratedDeriv p (base c f) = base c (iteratedDeriv p f) := by
  induction p generalizing f with
  | zero => simp
  | succ p ih =>
    have h₁ : ContDiff ℝ 1 f := by
      simpa using diff_le hf (show 1 ≤ p+1 by omega)
    rw [iteratedDeriv_succ',base_commute c h₁ (hz _ le_rfl),iteratedDeriv_succ']
    exact ih (diff_deriv hf) (flat_deriv hz)

end FourierSchur.GridPrimitive

end
end

-- Shears
section

/-! # Gaussian monomials and three shears (Sections 8 and E.1)

We use Lebesgue measure, conjugate-linear first arguments, and column
vectors. The conjugation on the first and third shears is important.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Shears

open MeasureTheory Matrix ComplexConjugate
open scoped InnerProductSpace

/-- Equation (8.1). -/
def occupation (u : ℕ) (z : ℂ) : ℂ :=
  z ^ u * (Real.exp (-‖z‖ ^ 2 / 2) : ℂ) / (Real.sqrt (Real.pi * u.factorial) : ℂ)

theorem occupation_rotate (u : ℕ) {t : ℂ} (ht : ‖t‖ = 1) (z : ℂ) :
    occupation u (t * z) = t ^ u * occupation u z := by
  rw [occupation, occupation, norm_mul, ht, one_mul, mul_pow]
  ring

theorem radial_integral (u : ℕ) :
    (∫ z : ℂ, ‖z‖ ^ (2 * u) * Real.exp (-‖z‖ ^ 2)) = Real.pi * u.factorial := by
  have h := Complex.integral_rpow_mul_exp_neg_rpow
    (p := ((2 : ℕ) : ℝ)) (q := ((2 * u : ℕ) : ℝ)) (by norm_num) (by norm_num; linarith [Nat.cast_nonneg (α := ℝ) u])
  rw [show (((2 * u : ℕ) : ℝ) + 2) / ((2 : ℕ) : ℝ) = (u : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial] at h
  simp only [Real.rpow_natCast] at h
  rw [h]
  push_cast
  ring

theorem occupation_norm_sq (u : ℕ) (z : ℂ) :
    ‖occupation u z‖ ^ 2 =
      ‖z‖ ^ (2 * u) * Real.exp (-‖z‖ ^ 2) / (Real.pi * u.factorial) := by
  rw [occupation, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow, Real.sq_sqrt (by positivity),
      ← pow_mul, Nat.mul_comm u 2, sq (Real.exp _), ← Real.exp_add]
  ring_nf

theorem occupation_norm_integral (u : ℕ) :
    (∫ z : ℂ, ‖occupation u z‖ ^ 2) = 1 := by
  simp_rw [occupation_norm_sq]
  rw [integral_div, radial_integral, div_self (by positivity)]

theorem occupation_orthogonal (u v : ℕ) (hne : u ≠ v) :
    (∫ z : ℂ, conj (occupation u z) * occupation v z) = 0 := by
  let N := u + v + 1
  have hN : N ≠ 0 := Nat.succ_ne_zero _
  let t := Complex.exp (2 * Real.pi * Complex.I / N)
  have hp : IsPrimitiveRoot t N := Complex.isPrimitiveRoot_exp N hN
  have ht : ‖t‖ = 1 := hp.norm'_eq_one hN
  let R := rotation (⟨t, mem_sphere_zero_iff_norm.mpr ht⟩ : Circle)
  let f := fun z : ℂ => conj (occupation u z) * occupation v z
  have h := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding f
  change (∫ z : ℂ, f (t * z)) = ∫ z, f z at h
  have hrot (z : ℂ) : f (t * z) = (conj (t ^ u) * t ^ v) * f z := by
    simp only [f, occupation_rotate _ ht, map_mul]
    ring
  simp_rw [hrot] at h
  rw [integral_const_mul] at h
  have hneq : conj (t ^ u) * t ^ v ≠ 1 := by
    intro e
    have ee := congrArg (fun a => t ^ u * a) e
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ht] at ee
    simp only [one_pow, Complex.ofReal_one, one_mul, mul_one] at ee
    exact hne (hp.pow_inj (by unfold N; omega) (by unfold N; omega) ee.symm)
  exact (mul_eq_zero.mp (show (conj (t ^ u) * t ^ v - 1) * (∫ z, f z) = 0 by
      rw [sub_mul, h, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr hneq)

theorem occupation_inner (u v : ℕ) :
    (∫ z : ℂ, conj (occupation u z) * occupation v z) = if u = v then 1 else 0 := by
  split
  · subst v
    simp_rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [integral_complex_ofReal, occupation_norm_integral, Complex.ofReal_one]
  · exact occupation_orthogonal _ _ ‹_›

variable {I : Type*} [Fintype I]

/-- Tensor product over coordinates. Use `I := Fin a × Fin a` for the whole array. -/
def array (u : I → ℕ) (z : I → ℂ) : ℂ := ∏ i, occupation (u i) (z i)

theorem array_inner [DecidableEq I] (u v : I → ℕ) :
    (∫ z : I → ℂ, conj (array u z) * array v z) = if u = v then 1 else 0 := by
  simp only [array, map_prod, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod (fun i x => conj (occupation (u i) x) * occupation (v i) x)]
  simp_rw [occupation_inner]
  split
  · subst v
    simp
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem array_memLp (u : I → ℕ) : MemLp (array u) 2 volume := by
  classical
  have h := array_inner u u
  simp only [if_true, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    integral_complex_ofReal] at h
  refine (memLp_two_iff_integrable_sq_norm ?_).mpr (.of_integral_ne_zero ?_)
  · unfold array occupation
    fun_prop
  · intro hn
    rw [hn, Complex.ofReal_zero] at h
    exact zero_ne_one h

def basisWave (u : I → ℕ) : Lp ℂ 2 (volume : Measure (I → ℂ)) := (array_memLp u).toLp _

theorem array_orthonormal : Orthonormal ℂ (basisWave (I := I)) := by
  classical
  rw [orthonormal_iff_ite]
  intro u v
  rw [L2.inner_def, ← array_inner]
  apply integral_congr_ae
  filter_upwards [(array_memLp u).coeFn_toLp, (array_memLp v).coeFn_toLp] with z hu hv
  rw [basisWave, basisWave, hu, hv, RCLike.inner_apply']

/-- The isometry law for all finitely supported superpositions, in particular
for those with a prescribed total occupation bound. -/
theorem occupation_isometry (x y : (I → ℕ) →₀ ℂ) :
    ⟪Finsupp.linearCombination ℂ basisWave x, Finsupp.linearCombination ℂ basisWave y⟫_ℂ =
      x.sum (fun i a => conj a * y i) := by
  exact array_orthonormal.inner_finsupp_eq_sum_left x y

/-! ## Linear substitutions and inverse coordinates -/

variable [DecidableEq I]

theorem unitary_norm_sq {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup I ℂ) (z : I → ℂ) :
    (∑ i, ‖(U *ᵥ z) i‖ ^ 2) = ∑ i, ‖z i‖ ^ 2 := by
  have h (x : I → ℂ) : ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) = star x ⬝ᵥ x := by
    simp only [Complex.ofReal_sum, dotProduct, Pi.star_apply, Complex.star_def,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  apply Complex.ofReal_injective
  have hi : Uᴴ * U = 1 := hU.1
  rw [h, h, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hi, one_mulVec]

/-- The three shears followed by exchange, with an arbitrary (possibly rounded)
displacement in each direction. -/
def shear {G : Type*} [AddCommGroup G] (A B : G → G) : Equiv.Perm (G × G) where
  toFun p :=
    let w := p.2 + A p.1
    let z := p.1 - B w
    (w + A z, z)
  invFun q :=
    let w := q.1 - A q.2
    let z := q.2 + B w
    (z, w - A z)
  left_inv p := by simp
  right_inv q := by simp

/-- E.3. This works even on invalid controls. For modular arrays take
`G := ι → ZMod (2^(2*κ))` with one component per real grid coordinate. -/
theorem rounded_shears_reversible {G H : Type*} [AddCommGroup G]
    (A B : H → G → G) :
    Function.Bijective (fun p : H × (G × G) => (p.1, shear (A p.1) (B p.1) p.2)) := by
  let e : Equiv.Perm (H × (G × G)) :=
    { toFun := fun p => (p.1, shear (A p.1) (B p.1) p.2)
      invFun := fun q => (q.1, (shear (A q.1) (B q.1)).symm q.2)
      left_inv := by intro p; simp
      right_inv := by intro q; simp }
  exact e.bijective

def middle (U : Matrix I I ℂ) : Equiv.Perm ((I → ℂ) × (I → ℂ)) :=
  shear (U.map star).mulVec Uᵀ.mulVec

theorem transpose_pair {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup I ℂ) :
    Uᵀ * U.map star = 1 ∧ U.map star * Uᵀ = 1 := by
  rw [← transpose_conjTranspose]
  have ht := transpose_mem_unitaryGroup_iff.mpr hU
  exact ⟨ht.2, ht.1⟩

theorem three_shears {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup I ℂ) (z w : I → ℂ) :
    middle U (z,w) = ((U.map star) *ᵥ z, -(Uᵀ *ᵥ w)) := by
  obtain ⟨h₁,h₂⟩ := transpose_pair hU
  have h : z - Uᵀ *ᵥ (w + U.map star *ᵥ z) = -(Uᵀ *ᵥ w) := by
    rw [mulVec_add, mulVec_mulVec, h₁, one_mulVec, add_comm, ← sub_sub, sub_self, zero_sub]
  change (w + U.map star *ᵥ z + U.map star *ᵥ (z - Uᵀ *ᵥ (w + U.map star *ᵥ z)),
    z - Uᵀ *ᵥ (w + U.map star *ᵥ z)) = _
  rw [h, mulVec_neg, mulVec_mulVec, h₂, one_mulVec, add_comm w, add_assoc,
    add_neg_cancel, add_zero]

theorem inverse_coordinates {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup I ℂ) (z w : I → ℂ) :
    (middle U).symm (z,w) = (Uᵀ *ᵥ z, -(U.map star *ᵥ w)) := by
  obtain ⟨h₁,h₂⟩ := transpose_pair hU
  apply (middle U).injective
  rw [Equiv.apply_symm_apply, three_shears hU, mulVec_neg, neg_neg, mulVec_mulVec,
      mulVec_mulVec, h₁, h₂, one_mulVec, one_mulVec]

/-- Vacuum `∏ i, f₀(zᵢ)`. -/
def vacuum (z : I → ℂ) : ℂ := array (fun _ => 0) z

omit [DecidableEq I] in
theorem vacuum_formula (z : I → ℂ) :
    vacuum z = (Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2) : ℂ) /
      (Real.sqrt Real.pi : ℂ) ^ Fintype.card I := by
  simp only [vacuum, array, occupation, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one,
    mul_one, Finset.prod_div_distrib, ← Complex.ofReal_prod, ← Real.exp_sum,
    ← Finset.sum_div, Finset.sum_neg_distrib, Finset.prod_const, Finset.card_univ]

theorem vacuum_unitary {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup I ℂ) (z : I → ℂ) :
    vacuum (U *ᵥ z) = vacuum z := by
  rw [vacuum_formula, vacuum_formula, unitary_norm_sq hU]

omit [DecidableEq I] in
theorem vacuum_neg (z : I → ℂ) : vacuum (-z) = vacuum z := by
  simp only [vacuum_formula, Pi.neg_apply, norm_neg]

theorem wave_action {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup I ℂ)
    (f : (I → ℂ) → ℂ) (z w : I → ℂ) :
    let q := (middle U).symm (z,w)
    f q.1 * vacuum q.2 = f (Uᵀ *ᵥ z) * vacuum w := by
  simp only [inverse_coordinates hU, vacuum_neg,
    vacuum_unitary (map_star_mem_unitaryGroup_iff.mpr hU)]

/-! ## Tensor powers. We prove the substitution for arbitrary homogeneous
word sums directly. No spanning assumption on pure powers is needed. -/

variable {m : ℕ}

def tensorPower (U : Matrix I I ℂ) (x : (Fin m → I) → ℂ) (s : Fin m → I) : ℂ :=
  ∑ t : Fin m → I, (∏ j, U (s j) (t j)) * x t

def rowPolynomial (x : (Fin m → I) → ℂ) (z : I → ℂ) : ℂ :=
  ∑ t : Fin m → I, (∏ j, z (t j)) * x t

omit [DecidableEq I] in
theorem polynomial_action (U : Matrix I I ℂ) (x : (Fin m → I) → ℂ) (z : I → ℂ) :
    rowPolynomial (tensorPower U x) z = rowPolynomial x (Uᵀ *ᵥ z) := by
  unfold rowPolynomial tensorPower
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  simp only [mulVec, dotProduct, transpose_apply]
  rw [Fintype.prod_sum (fun j i => U i (t j) * z i), Finset.sum_mul]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.prod_mul_distrib, mul_comm (∏ j, z (s j)), mul_assoc]
  ring

def rowWave (x : (Fin m → I) → ℂ) (z : I → ℂ) : ℂ :=
  vacuum z * rowPolynomial x z / (Real.sqrt m.factorial : ℂ)

theorem row_action {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup I ℂ)
    (x : (Fin m → I) → ℂ) (z : I → ℂ) :
    rowWave (tensorPower U x) z = rowWave x (Uᵀ *ᵥ z) := by
  rw [rowWave, rowWave, polynomial_action, vacuum_unitary (transpose_mem_unitaryGroup_iff.mpr hU)]

omit [DecidableEq I] in
theorem row_pure_power (v z : I → ℂ) (k : ℕ) :
    rowWave (fun t : Fin k → I => ∏ j, v (t j)) z =
      vacuum z * (v ⬝ᵥ z) ^ k / (Real.sqrt k.factorial : ℂ) := by
  simp only [rowWave, rowPolynomial, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin k => fun i => z i * v i)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, dotProduct_comm v z]
  rfl

/-- Algorithm 8.1, the exact continuous middle operation for one row. -/
theorem ideal_middle {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup I ℂ)
    (x : (Fin m → I) → ℂ) (z w : I → ℂ) :
    let q := (middle U).symm (z,w)
    rowWave x q.1 * vacuum q.2 = rowWave (tensorPower U x) z * vacuum w := by
  rw [row_action hU]
  exact wave_action hU (rowWave x) z w

/-! ## Connection to the occupation basis

Count the permutations carrying one word to another of the same type.
Then identify the Gaussian encoding of a row with the normalized
projection onto equal-multiset words, without an appeal to Schur–Weyl.
-/

open Finset

def counts (t : Fin m → I) (i : I) : ℕ := Fintype.card {j // t j = i}

def words (m : ℕ) (u : I → ℕ) : Finset (Fin m → I) :=
  univ.filter (fun t => counts t = u)

def patterns (m : ℕ) (I : Type*) [Fintype I] [DecidableEq I] : Finset (I → ℕ) :=
  (univ : Finset (Fin m → I)).image counts

omit [Fintype I] in
theorem counts_perm (t : Fin m → I) (p : Equiv.Perm (Fin m)) :
    counts (t ∘ p) = counts t := by
  funext i
  exact Fintype.card_congr (Equiv.subtypeEquiv p (fun _ => Iff.rfl))

theorem counts_total (t : Fin m → I) : ∑ i, counts t i = m := by
  simp only [counts, Fintype.card_subtype]
  rw [← card_eq_sum_card_fiberwise (f := t) (by simp [Set.MapsTo]), card_univ, Fintype.card_fin]

omit [Fintype I] in
theorem equal_counts_perm {s t : Fin m → I} (h : counts t = counts s) :
    ∃ p : Equiv.Perm (Fin m), s ∘ p = t := by
  let e : ∀ i, {j // t j = i} ≃ {j // s j = i} :=
    fun i => Fintype.equivOfCardEq (congrFun h i)
  exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩

theorem perm_fiber_card {s t : Fin m → I} (h : counts t = counts s) :
    (univ.filter fun p : Equiv.Perm (Fin m) => s ∘ p = t).card =
      ∏ i, (counts s i).factorial := by
  obtain ⟨p, rfl⟩ := equal_counts_perm h
  rw [← Fintype.card_subtype, ← show Fintype.card {g : Equiv.Perm (Fin m) // s ∘ g = s} =
      ∏ i, (counts s i).factorial from DomMulAct.stabilizer_card s]
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv (Equiv.mulRight p⁻¹) (fun g => ?_)
  change s ∘ ⇑g = s ∘ ⇑p ↔ s ∘ ⇑(g * p⁻¹) = s
  constructor
  · intro e
    funext j
    simpa using congrFun e (p.symm j)
  · intro e
    funext j
    simpa using congrFun e (p j)

/-- The exact multinomial normalization, including the empty word. -/
theorem multinomial (s : Fin m → I) :
    (words m (counts s)).card * (∏ i, (counts s i).factorial) = m.factorial := by
  have hc : (univ : Finset (Equiv.Perm (Fin m))).card = m.factorial := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  have h : ((univ : Finset (Equiv.Perm (Fin m))) : Set _).MapsTo
      (fun p : Equiv.Perm (Fin m) => s ∘ p) (↑(words m (counts s)) : Set (Fin m → I)) := by
    intro p _
    simp [words, counts_perm]
  rw [← hc, card_eq_sum_card_fiberwise h]
  calc
    _ = ∑ _t ∈ words m (counts s), (∏ i, (counts s i).factorial) := by simp
    _ = _ := Finset.sum_congr rfl (fun _ ht => (perm_fiber_card (mem_filter.mp ht).2).symm)

theorem occupation_vacuum (u : ℕ) (z : ℂ) :
    occupation u z = occupation 0 z * z ^ u / (Real.sqrt u.factorial : ℂ) := by
  rw [occupation, occupation, Real.sqrt_mul Real.pi_pos.le]
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero, one_mul, Complex.ofReal_mul]
  ring

omit [DecidableEq I] in
theorem array_formula (u : I → ℕ) (z : I → ℂ) :
    array u z = vacuum z * (∏ i, z i ^ u i) / (Real.sqrt (∏ i, (u i).factorial : ℕ) : ℂ) := by
  unfold vacuum array
  conv_lhs =>
    arg 2
    ext i
    rw [occupation_vacuum]
  rw [prod_div_distrib, prod_mul_distrib, Nat.cast_prod, Real.sqrt_prod _ (by intros; positivity),
    Complex.ofReal_prod]

theorem word_monomial (t : Fin m → I) (z : I → ℂ) :
    (∏ j, z (t j)) = ∏ i, z i ^ counts t i := by
  rw [← prod_fiberwise' univ t z]
  simp only [prod_const, counts, Fintype.card_subtype]

theorem word_wave (t : Fin m → I) (z : I → ℂ) :
    vacuum z * (∏ j, z (t j)) / (Real.sqrt m.factorial : ℂ) =
      array (counts t) z / (Real.sqrt (words m (counts t)).card : ℂ) := by
  rw [array_formula, word_monomial, ← multinomial t, Nat.cast_mul, Real.sqrt_mul (by positivity),
      Complex.ofReal_mul]
  ring

def coefficient (x : (Fin m → I) → ℂ) (u : I → ℕ) : ℂ :=
  (∑ t ∈ words m u, x t) / (Real.sqrt (words m u).card : ℂ)

/-- The projection to occupations gives exactly the Gaussian polynomial
used in the intertwining identity. This equality holds even before restricting
to the symmetric row subspace. -/
theorem occupation_expansion (x : (Fin m → I) → ℂ) (z : I → ℂ) :
    rowWave x z = ∑ u ∈ patterns m I, array u z * coefficient x u := by
  have h : ∀ t ∈ (univ : Finset (Fin m → I)), counts t ∈ patterns m I :=
    fun t ht => mem_image_of_mem counts ht
  rw [rowWave, rowPolynomial, ← sum_fiberwise_of_maps_to h, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [coefficient, words, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div,
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [← (mem_filter.mp ht).2, ← mul_assoc, mul_div_right_comm, word_wave,
    mul_div_right_comm]
  rfl

def SymmetricRow (x : (Fin m → I) → ℂ) : Prop :=
  ∀ t (p : Equiv.Perm (Fin m)), x (t ∘ p) = x t

theorem symmetric_coefficient {x : (Fin m → I) → ℂ} (hx : SymmetricRow x) (s : Fin m → I) :
    coefficient x (counts s) = (Real.sqrt (words m (counts s)).card : ℂ) * x s := by
  have h : ∀ t ∈ words m (counts s), x t = x s := by
    intro t ht
    obtain ⟨p, rfl⟩ := equal_counts_perm (mem_filter.mp ht).2
    exact hx _ _
  have hp : 0 < (words m (counts s)).card := Finset.card_pos.mpr ⟨s, by simp [words]⟩
  have hh : (Real.sqrt (words m (counts s)).card : ℂ) ^ 2 = (words m (counts s)).card := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (words m (counts s)).card)
  rw [coefficient, Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul,
    div_eq_iff (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (Nat.cast_pos.mpr hp)).ne'), ← hh]
  ring

omit [DecidableEq I] in
theorem tensor_symmetric (U : Matrix I I ℂ) {x : (Fin m → I) → ℂ} (hx : SymmetricRow x) :
    SymmetricRow (tensorPower U x) := by
  intro s p
  symm
  let e : Equiv.Perm (Fin m → I) :=
    { toFun := fun t => t ∘ p
      invFun := fun t => t ∘ p.symm
      left_inv := by intro t; funext j; simp
      right_inv := by intro t; funext j; simp }
  refine Fintype.sum_equiv e _ _ (fun t => ?_)
  change (∏ j, U (s j) (t j)) * x t = (∏ j, U (s (p j)) (t (p j))) * x (t ∘ p)
  rw [hx, Equiv.prod_comp p (fun j => U (s j) (t j))]

theorem occupation_action {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup I ℂ)
    (x : (Fin m → I) → ℂ) (z : I → ℂ) :
    (∑ u ∈ patterns m I, array u z * coefficient (tensorPower U x) u) =
      ∑ u ∈ patterns m I, array u (Uᵀ *ᵥ z) * coefficient x u := by
  rw [← occupation_expansion, ← occupation_expansion, row_action hU]

/-- Equality of inner products for the normalized multiset readout. -/
theorem coefficients_inner {x y : (Fin m → I) → ℂ}
    (hx : SymmetricRow x) (hy : SymmetricRow y) :
    (∑ u ∈ patterns m I, conj (coefficient x u) * coefficient y u) =
      ∑ t, conj (x t) * y t := by
  have h : ∀ t ∈ (univ : Finset (Fin m → I)), counts t ∈ patterns m I :=
    fun t ht => mem_image_of_mem counts ht
  rw [← sum_fiberwise_of_maps_to h]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  obtain ⟨s,_,rfl⟩ := mem_image.mp hu
  have he : ∀ t ∈ words m (counts s), conj (x t) * y t = conj (x s) * y s := by
    intro t ht
    obtain ⟨p,rfl⟩ := equal_counts_perm (mem_filter.mp ht).2
    rw [hx, hy]
  have hh : (Real.sqrt (words m (counts s)).card : ℂ) ^ 2 = (words m (counts s)).card := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (words m (counts s)).card)
  change _ = ∑ t ∈ words m (counts s), conj (x t) * y t
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, symmetric_coefficient hx,
    symmetric_coefficient hy, map_mul, Complex.conj_ofReal, ← hh]
  ring

/-- Simultaneous Gaussian action on rows of possibly different lengths. -/
theorem ideal_rows {R : Type*} [Fintype R] {length : R → ℕ}
    {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup I ℂ)
    (x : (r : R) → (Fin (length r) → I) → ℂ) (z w : R → I → ℂ) :
    (∏ r, let q := (middle U).symm (z r,w r)
          rowWave (x r) q.1 * vacuum q.2) =
      (∏ r, rowWave (tensorPower U (x r)) (z r)) * (∏ r, vacuum (w r)) := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl (fun r _ => ideal_middle hU (x r) (z r) (w r))

/-! ## Algorithm 8.1, bypassing the tableau

Fix a shape. In Schur coordinates, `P` is the standard-tableau set and
`E` the space on which the letter group acts. The only hypotheses about the
change of basis in the next results are that it is invertible and that it
intertwines the operator with a block independent of the tableau index.
-/

section Bypass

variable {W P E : Type*} [DecidableEq P] [Zero E]

def encodeRows (B : W ≃ (P → E)) (row : P) (x : W) (p : P) : W :=
  B.symm (fun i => if i = row then B x p else 0)

def decodeRows (B : W ≃ (P → E)) (row : P) (y : P → W) : W :=
  B.symm (fun p => B (y p) row)

theorem row_support (B : W ≃ (P → E)) (row : P) (x : W) (p i : P) :
    B (encodeRows B row x p) i = if i = row then B x p else 0 := by
  simp only [encodeRows, Equiv.apply_symm_apply]

theorem rows_clean (B : W ≃ (P → E)) (row : P) (x : W) :
    decodeRows B row (encodeRows B row x) = x := by
  simp [decodeRows, row_support]

theorem row_intertwine (B : W ≃ (P → E)) (row : P) (U : W → W) (D : E → E)
    (hD : D 0 = 0) (hB : ∀ x i, B (U x) i = D (B x i)) (x : W) :
    U ∘ encodeRows B row x = encodeRows B row (U x) := by
  funext p
  apply B.injective
  funext i
  rw [Function.comp_apply, hB, row_support, row_support, hB]
  split <;> simp [hD]

theorem bypass_four_calls (B : W ≃ (P → E)) (row : P) (U : W → W) (D : E → E)
    (hD : D 0 = 0) (hB : ∀ x i, B (U x) i = D (B x i)) (x : W) :
    decodeRows B row (U ∘ encodeRows B row x) = U x := by
  rw [row_intertwine B row U D hD hB, rows_clean]

end Bypass

/-! ## E.3. An exact radius estimate on arbitrary coherent inputs -/

theorem occupation_raise (u : ℕ) (z : ℂ) :
    z * occupation u z = (Real.sqrt ((u : ℝ) + 1) : ℂ) * occupation (u+1) z := by
  rw [occupation_vacuum u, occupation_vacuum (u+1), Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, Real.sqrt_mul (by positivity), Complex.ofReal_mul, pow_succ]
  have hn : (Real.sqrt ((u : ℝ) + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

def raiseAt (i : I) (u : I → ℕ) : I → ℕ := fun j => u j + if j = i then 1 else 0

omit [Fintype I] in
theorem raiseAt_injective (i : I) : Function.Injective (raiseAt i) := by
  intro u v h
  exact funext fun j => Nat.add_right_cancel (congrFun h j)

theorem coordinate_raise (i : I) (u : I → ℕ) (z : I → ℂ) :
    z i * array u z = (Real.sqrt ((u i : ℝ) + 1) : ℂ) * array (raiseAt i u) z := by
  rw [array, array, ← mul_prod_erase _ _ (mem_univ i), ← mul_assoc, occupation_raise]
  rw [← mul_prod_erase univ (fun j => occupation (raiseAt i u j) (z j)) (mem_univ i), mul_assoc]
  have hi : raiseAt i u i = u i + 1 := by simp [raiseAt]
  rw [hi]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  simp [raiseAt, (mem_erase.mp hj).1]

def shiftedWave (i : I) (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) :
    Lp ℂ 2 (volume : Measure (I → ℂ)) :=
  ∑ u ∈ s, (x u * (Real.sqrt ((u i : ℝ) + 1) : ℂ)) • basisWave (raiseAt i u)

theorem shifted_representative (i : I) (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) :
    ⇑(shiftedWave i s x) =ᵐ[volume] (fun z => z i * ∑ u ∈ s, x u * array u z) := by
  let f := fun u : I → ℕ => (x u * (Real.sqrt ((u i : ℝ) + 1) : ℂ)) • basisWave (raiseAt i u)
  have h (u : I → ℕ) : ∀ᵐ z ∂volume, f u z = z i * (x u * array u z) := by
    filter_upwards [Lp.coeFn_smul (x u * (Real.sqrt ((u i : ℝ) + 1) : ℂ))
        (basisWave (raiseAt i u)), (array_memLp (raiseAt i u)).coeFn_toLp] with z hz hb
    change (basisWave (raiseAt i u)) z = _ at hb
    change ((x u * (Real.sqrt ((u i : ℝ) + 1) : ℂ)) • basisWave (raiseAt i u)) z = _
    rw [hz, Pi.smul_apply, smul_eq_mul, hb, mul_left_comm (z i), coordinate_raise, mul_assoc]
  filter_upwards [Lp.coeFn_fun_finsetSum s f, ae_all_iff.mpr h] with z hz h'
  change (∑ u ∈ s, f u) z = _
  rw [hz, mul_sum]
  exact sum_congr rfl fun u _ => h' u

theorem shifted_norm (i : I) (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) :
    ‖shiftedWave i s x‖ ^ 2 = ∑ u ∈ s, ‖x u‖ ^ 2 * ((u i : ℝ) + 1) := by
  have ho := array_orthonormal.comp (raiseAt i) (raiseAt_injective i)
  have he := ho.inner_sum (fun u => x u * (Real.sqrt ((u i : ℝ) + 1) : ℂ))
    (fun u => x u * (Real.sqrt ((u i : ℝ) + 1) : ℂ)) s
  apply Complex.ofReal_injective
  have hs : ⟪shiftedWave i s x, shiftedWave i s x⟫_ℂ = (‖shiftedWave i s x‖ : ℂ) ^ 2 :=
    inner_self_eq_norm_sq_to_K _
  rw [Complex.ofReal_pow, ← hs]
  simp only [Function.comp_apply] at he
  rw [shiftedWave, he, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (by positivity)]

theorem radius_bound (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l) :
    ∑ i, ‖shiftedWave i s x‖ ^ 2 ≤ (Fintype.card I : ℝ) + l := by
  simp_rw [shifted_norm]
  rw [sum_comm]
  calc
    _ ≤ ∑ u ∈ s, ‖x u‖ ^ 2 * ((Fintype.card I : ℝ) + l) := by
      refine sum_le_sum fun u hu => ?_
      rw [← mul_sum, sum_add_distrib, Finset.sum_const, card_univ, nsmul_eq_mul, mul_one,
        add_comm (∑ i, (u i : ℝ))]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      gcongr
      exact_mod_cast hl u hu
    _ = _ := by rw [← sum_mul, hx, one_mul]

/-! ## Algorithm 8.1. Taylor truncation and arithmetic perturbations -/

section Taylor

open NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

def taylor (X : A) (d : ℕ) : A :=
  ∑ n ∈ range d, ((n.factorial : ℂ)⁻¹) • X ^ n

omit [CompleteSpace A] in
theorem taylor_term {X : A} (hx : ‖X‖ ≤ 1) (n : ℕ) :
    ‖((n + 1).factorial : ℂ)⁻¹ • X ^ (n + 1)‖ ≤ (2 : ℝ)⁻¹ ^ n := by
  have h : 2 ^ n ≤ (n + 1).factorial := by
    simpa [Nat.add_comm 1 n] using (Nat.factorial_mul_pow_le_factorial (m := 1) (n := n))
  rw [norm_smul, norm_inv, Complex.norm_natCast, inv_pow]
  calc
    _ ≤ (((n + 1).factorial : ℝ)⁻¹) * 1 := by
      gcongr
      exact (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hx)
    _ ≤ _ := by
      rw [mul_one]
      exact inv_anti₀ (by positivity) (by exact_mod_cast h)

theorem taylor_error {X : A} (hx : ‖X‖ ≤ 1) (d : ℕ) :
    ‖exp X - taylor X (d + 2)‖ ≤ (2 : ℝ)⁻¹ ^ d := by
  have ht : exp X - taylor X (d + 2) =
      ∑' n : ℕ, (((n + (d + 2)).factorial : ℂ)⁻¹) • X ^ (n + (d + 2)) := by
    simp only [exp_eq_tsum ℂ]
    rw [← (expSeries_summable' (𝕂 := ℂ) X).sum_add_tsum_nat_add (d + 2)]
    unfold taylor
    exact add_sub_cancel_left _ _
  rw [ht]
  have hs : HasSum (fun n : ℕ => ((2 : ℝ)⁻¹ ^ (d+1)) * ((2 : ℝ)⁻¹ ^ n)) ((2 : ℝ)⁻¹ ^ d) := by
    have hgeo := (hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left
      ((2 : ℝ)⁻¹ ^ (d + 1))
    rw [show ((2 : ℝ)⁻¹ ^ (d + 1)) * (1 - (2 : ℝ)⁻¹)⁻¹ = (2 : ℝ)⁻¹ ^ d by rw [pow_succ]; ring] at hgeo
    exact hgeo
  refine tsum_of_norm_bounded hs fun n => ?_
  rw [← pow_add, show n + (d + 2) = (d+1+n)+1 by omega]
  exact taylor_term hx _

open scoped Matrix.Norms.L2Operator

theorem taylor_control {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (H : Matrix I I ℂ) (hH : IsSelfAdjoint H) (h : ‖H‖ ≤ 1) (κ : ℕ) :
    exp (Complex.I • H) ∈ Matrix.unitaryGroup I ℂ ∧
    ‖taylor (Complex.I • H) (2 * κ + 2) - exp (Complex.I • H)‖ ≤
      (2 : ℝ)⁻¹ ^ (2 * κ) := by
  constructor
  · let +nondep : NormedAlgebra ℚ (Matrix I I ℂ) := .restrictScalars ℚ ℂ _
    exact exp_mem_unitary_of_mem_skewAdjoint (hH.smul_mem_skewAdjoint Complex.conj_I)
  · rw [norm_sub_rev]
    exact taylor_error (by rw [norm_smul, Complex.norm_I, one_mul]; exact h) _

def term (X : A) (n : ℕ) : A := ((n.factorial : ℂ)⁻¹) • X ^ n

def nextTerm (X : A) (n : ℕ) (y : A) : A := (((n + 1 : ℕ) : ℂ)⁻¹) • (y * X)

omit [CompleteSpace A] [NormOneClass A] in
theorem exact_step (X : A) (n : ℕ) : term X (n+1) = nextTerm X n (term X n) := by
  rw [term, term, nextTerm, Nat.factorial_succ, Nat.cast_mul, mul_inv, pow_succ, smul_mul_assoc,
    smul_smul]

omit [CompleteSpace A] [NormOneClass A] in
theorem step_lipschitz {X : A} (hx : ‖X‖ ≤ 1) (n : ℕ) (y z : A) :
    ‖nextTerm X n y - nextTerm X n z‖ ≤ ((n : ℝ) + 1)⁻¹ * ‖y - z‖ := by
  rw [nextTerm, nextTerm, ← smul_sub, ← sub_mul, norm_smul, norm_inv, Complex.norm_natCast,
    Nat.cast_add, Nat.cast_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hx)

omit [CompleteSpace A] [NormOneClass A] in
/-- Errors are in operator norm at each rounded multiplication and division.
The contractive factorial recurrence prevents growth with the term index. -/
theorem rounded_term {X : A} (hx : ‖X‖ ≤ 1) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (T : ℕ → A) (h0 : T 0 = 1) (n : ℕ)
    (hT : ∀ i < n, ‖T (i+1) - nextTerm X i (T i)‖ ≤ ξ) :
    ‖T n - term X n‖ ≤ 2 * ξ := by
  induction n with
  | zero => simp [h0, term]; positivity
  | succ n ih =>
    rw [exact_step]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (nextTerm X n (T n)) _).trans
    have ha := hT n (Nat.lt_succ_self n)
    have hb := step_lipschitz hx n (T n) (term X n)
    cases n with
    | zero =>
      have hz : ‖T 0 - term X 0‖ = 0 := by simp [h0, term]
      rw [hz, mul_zero] at hb
      linarith
    | succ n =>
      have hi := ih (fun i hi => hT i (by omega))
      have hl : (((n+1 : ℕ) : ℝ) + 1)⁻¹ ≤ (2 : ℝ)⁻¹ := by
        apply inv_anti₀ (by norm_num)
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hh := hb.trans (mul_le_mul hl hi (norm_nonneg _) (by norm_num))
      linarith

theorem rounded_sum {X : A} (hx : ‖X‖ ≤ 1) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (T : ℕ → A) (h0 : T 0 = 1) (d : ℕ)
    (hT : ∀ i < d+1, ‖T (i+1) - nextTerm X i (T i)‖ ≤ ξ) :
    ‖(∑ i ∈ range (d+2), T i) - exp X‖ ≤ (d+2 : ℝ) * (2 * ξ) + (2 : ℝ)⁻¹ ^ d := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (taylor X (d+2)) _).trans
  rw [norm_sub_rev (taylor X (d+2))]
  refine add_le_add ?_ (taylor_error hx d)
  unfold taylor
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range (d+2), 2 * ξ := by
      refine sum_le_sum (fun i hi => rounded_term hx hξ T h0 i (fun j hj => hT j ?_))
      rw [mem_range] at hi
      omega
    _ = _ := by simp

end Taylor
end FourierSchur.Shears

end
end

-- Init Schedule
section

/-! # Algorithm 5.3. The least number of halvings and the initial digit width -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.InitSchedule
open Real

variable {M d r q : ℕ} {A L : ℝ}

def size (r j : ℕ) := 2^j*r
def fits (M q d : ℕ) := M / Real.sqrt d ≤ ((2:ℝ)^q)⁻¹
def cap (M q : ℕ) := 2*(Nat.clog 2 M + q)
def bits (M r q : ℕ) := cap M q + Nat.clog 2 r + 1

theorem iff_fits (hd : 0 < d) : fits M q d ↔ (M * 2^q)^2 ≤ d := by
  rw [fits,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    Real.le_sqrt (by positivity) (by positivity)]
  norm_cast

theorem sufficient (M q : ℕ) (hr : 0 < r) :
    fits M q (size r (cap M q)) := by
  rw [iff_fits (by unfold size; positivity)]
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_right (2^q)
    (Nat.le_pow_clog (by decide : 1 < 2) M)) 2).trans ?_
  rw [← pow_add,← pow_mul, Nat.mul_comm _ 2]
  exact Nat.le_mul_of_pos_right _ hr

theorem large (hd : 0 < d) (h : fits M q d) : M ≤ d := by
  have h₁ := (iff_fits hd).mp h
  exact (Nat.le_mul_of_pos_right M (by positivity : 0 < 2^q)).trans
    ((Nat.le_self_pow (by decide) _).trans h₁)

theorem schedule (M q : ℕ) (hr : 0 < r) :
    ∃ J : ℕ, (∀ j < J, ¬ fits M q (size r j)) ∧ fits M q (size r J) ∧
      J ≤ cap M q ∧ M ≤ size r J ∧ size r J + M ≤ 2^bits M r q := by
  classical
  have he : ∃ j, fits M q (size r j) := ⟨_,sufficient M q hr⟩
  have hj := Nat.find_min' he (sufficient M q hr)
  have hf := Nat.find_spec he
  have hm := large (by unfold size; positivity) hf
  refine ⟨_,fun _ h => Nat.find_min he h,hf,hj,hm,?_⟩
  have hu : size r (Nat.find he) ≤ 2^(cap M q + Nat.clog 2 r) := by
    rw [size,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hj)
      (Nat.le_pow_clog (by decide : 1 < 2) r)
  rw [bits,pow_succ]
  omega

def precision (A L : ℝ) := ⌈2*(A+2)*L⌉₊

theorem accuracy (hL : 1 ≤ L) (hf : fits M (precision A L) d) :
    3*(M:ℝ)/Real.sqrt d ≤ Real.exp (-A*L)/2 := by
  have hq : (A+2)*L ≤ (precision A L:ℝ)*log 2 := by
    have hh : (1:ℝ)/2 ≤ log 2 := by linarith only [Real.log_two_gt_d9]
    have h₁ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (precision A L))
    have h₂ : 2*(A+2)*L ≤ (precision A L:ℝ) := Nat.le_ceil _
    linarith only [h₁,h₂]
  have he : 6 ≤ exp (2*L) := by
    have h : 5/2 ≤ exp L := by linarith only [exp_le_exp.mpr hL, exp_one_gt_d9]
    rw [two_mul,exp_add]
    nlinarith
  unfold fits at hf
  rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num),← Real.exp_nat_mul,← Real.exp_neg] at hf
  have ht := hf.trans (exp_le_exp.mpr (neg_le_neg hq))
  rw [show -((A+2)*L) = -A*L - 2*L by ring,exp_sub] at ht
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left he (exp_pos (-A*L)).le]

end FourierSchur.InitSchedule

end
end

-- Odd Division
section

/-! Exact recovery of a signed integer after clearing fixed denominators in Lemma 8.2.
The multiplication is a fixed-width multiplication, so no full quotient circuit
is needed in this step. -/

set_option autoImplicit false
namespace FourierSchur.OddDivision

theorem shrink {p w : ℕ} (h : p ≤ w) (z : ℤ) :
    (BitVec.ofInt w z).setWidth p = BitVec.ofInt p z := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hw : ((2^w : ℕ) : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.two_pow_pos w).ne'
  have hp : ((2^p : ℕ) : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.two_pow_pos p).ne'
  have hd : ((2^p : ℕ) : ℤ) ∣ ((2^w : ℕ) : ℤ) :=
    Int.ofNat_dvd.mpr (pow_dvd_pow 2 h)
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.toNat_of_nonneg (Int.emod_nonneg z hw),
    Int.emod_emod_of_dvd z hd, Int.toNat_of_nonneg (Int.emod_nonneg z hp)]

theorem unshift {w s p : ℕ} (h : s + p ≤ w) (x : BitVec w) :
    BitVec.extractLsb' s p (x <<< s) = x.setWidth p := by
  ext i hi
  have hiw : s+i < w := by omega
  simp [BitVec.getElem_extractLsb', hiw,
    show ¬s + i < s by omega]
  exact (BitVec.getLsbD_eq_getElem (by omega : i < w)).symm

theorem extract_pow_two {w s p : ℕ} (h : s + p ≤ w) (z : ℤ) :
    BitVec.extractLsb' s p (BitVec.ofInt w ((2:ℤ)^s * z)) = BitVec.ofInt p z := by
  have htwo : BitVec.ofInt w ((2:ℤ)^s) = BitVec.twoPow w s := by
    rw [show (2:ℤ)^s = ((2^s : ℕ) : ℤ) by simp, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_twoPow]
  rw [BitVec.ofInt_mul, htwo, BitVec.mul_comm, BitVec.mul_twoPow_eq_shiftLeft,
    unshift h, shrink (by omega)]

theorem odd_multiplier {m : ℕ} (hm : Odd m) (k w : ℕ) :
    ∃ b : BitVec w, b * BitVec.ofInt w ((m:ℤ)^k) = BitVec.ofNat w 1 := by
  have hc : Nat.Coprime (m^k) (2^w) := (hm.coprime_two_right.pow_left k).pow_right w
  obtain ⟨b, _, hb⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hc (Nat.two_pow_pos w).ne'
  refine ⟨BitVec.ofNat w b, ?_⟩
  rw [show (m:ℤ)^k = ((m^k : ℕ) : ℤ) by simp, BitVec.ofInt_natCast,
    BitVec.mul_comm, ← BitVec.ofNat_mul]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, hb]

/-- Recover the low p bits of every integer z from the low p+Dk bits of D^k z.
The constant multiplier and the slice depend on D,k,p only. -/
theorem recover {D : ℕ} (hD : 0 < D) (k p : ℕ) :
    ∃ b : BitVec (p+D*k), ∃ shift : ℕ, shift + p ≤ p+D*k ∧
      ∀ z : ℤ, BitVec.extractLsb' shift p
        (b * BitVec.ofInt (p+D*k) ((D:ℤ)^k * z)) = BitVec.ofInt p z := by
  obtain ⟨s, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd hD.ne'
  have hs : s ≤ D := by
    have hd : 2^s ∣ D := ⟨m, he⟩
    exact (Nat.lt_two_pow_self (n := s)).le.trans (Nat.le_of_dvd hD hd)
  have h : s*k + p ≤ p+D*k := by
    rw [add_comm (s*k)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right k hs) p
  obtain ⟨b, hb⟩ := odd_multiplier hm k (p+D*k)
  refine ⟨b, s*k, h, ?_⟩
  intro z
  have he' : (D : ℤ) = 2^s * (m:ℤ) := by rw [he]; simp
  have hz : (D:ℤ)^k * z = (m:ℤ)^k * ((2:ℤ)^(s*k) * z) := by
    rw [he', mul_pow, pow_mul]
    ring
  rw [hz, BitVec.ofInt_mul ((m:ℤ)^k), ← BitVec.mul_assoc, hb,
    BitVec.one_mul, extract_pow_two h]

/-- Exact signed recovery when the quotient fits the destination width. -/
theorem recover_signed {D : ℕ} (hD : 0 < D) (k p : ℕ) (hp : 0 < p) :
    ∃ b : BitVec (p+D*k), ∃ shift : ℕ, shift + p ≤ p+D*k ∧
      ∀ z : ℤ, -2^(p-1) ≤ z → z < 2^(p-1) →
        (BitVec.extractLsb' shift p
          (b * BitVec.ofInt (p+D*k) ((D:ℤ)^k * z))).toInt = z := by
  obtain ⟨b, s, hs, hr⟩ := recover hD k p
  refine ⟨b, s, hs, ?_⟩
  intro z hlo hhi
  rw [hr z]
  exact BitVec.toInt_ofInt_eq_self hp hlo hhi

end FourierSchur.OddDivision

end
