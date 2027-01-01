import FourierSchur.MatrixMultiplication.RationalRank
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import FourierSchur.Foundations.ErrorBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Prod
import FourierSchur.HarmonicAnalysis.FockUnitaryFlow
import FourierSchur.RepresentationTheory.TableauTransposition
import FourierSchur.Foundations.GateBounds
import FourierSchur.Interactions.PhaseLogCalls
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RingTheory.SimpleModule.Basic

-- Elementary Series
section

/-! # A.2. Quantitative polynomial approximations on the required domains -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ElementarySeries
open Finset Polynomial FourierSchur.GridGaussian

def expTerms (p R : ℕ) := 4*R + p + 2

def expPoly (n : ℕ) (a : ℂ) (L : ℂ →ₗ[ℝ] ℝ) : ℝ[X] :=
  ∑ i ∈ range n, C (L (a^i / (i.factorial:ℂ))) * X^i

theorem degree_exp {n : ℕ} (hn : 0 < n) (a : ℂ) (L : ℂ →ₗ[ℝ] ℝ) :
    (expPoly n a L).natDegree < n := by
  suffices (expPoly n a L).natDegree ≤ n-1 by omega
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  have := mem_range.mp hi
  omega

theorem exp_eval (n : ℕ) (a : ℂ) (L : ℂ →ₗ[ℝ] ℝ) (x : ℝ) :
    (expPoly n a L).eval x = L (∑ i ∈ range n, (a*x)^i / (i.factorial:ℂ)) := by
  rw [expPoly, eval_finsetSum, map_sum]
  apply sum_congr rfl
  intro i _
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm, ← smul_eq_mul, ← map_smul,
    Complex.real_smul, Complex.ofReal_pow, mul_pow]
  congr 1
  ring

theorem complex_exp_error (p R : ℕ) {z : ℂ} (hz : ‖z‖ ≤ R) :
    let n := expTerms p R
    ‖Complex.exp z - ∑ i ∈ range n, z^i / (i.factorial:ℂ)‖ ≤ ((2:ℝ)^(p+1))⁻¹ := by
  intro n
  have h₁ : ‖z‖ / (n.succ:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    unfold n expTerms
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) p, norm_nonneg z]
  refine (Complex.exp_bound' h₁).trans ?_
  have ht : (2:ℝ)^n * (‖z‖^n/n.factorial) ≤ 2^(4*R) := by
    rw [← mul_div_assoc, ← mul_pow]
    refine (Real.pow_div_factorial_le_exp _ (by positivity) n).trans ?_
    have hr : 2 * ‖z‖ ≤ (↑(2*R:ℕ):ℝ) := by push_cast; linarith
    exact ((Real.exp_le_exp.mpr hr).trans (exp_power_two (2*R))).trans_eq
      (by rw [show 2*(2*R) = 4*R by omega])
  rw [← one_div, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(4*R))
  have he : (2:ℝ)^n = 2^(4*R) * 2^(p+1) * 2 := by
    rw [show n = 4*R+(p+1)+1 by unfold n expTerms; omega, pow_succ, pow_add]
  rw [he] at ht
  linarith only [ht]

theorem projection_error (p R : ℕ) (a : ℂ) (L : ℂ →ₗ[ℝ] ℝ)
    (hL : ∀ z, |L z| ≤ ‖z‖) {x : ℝ} (hx : ‖a*x‖ ≤ R) :
    |(expPoly (expTerms p R) a L).eval x - L (Complex.exp (a*x))| ≤ ((2:ℝ)^(p+1))⁻¹ := by
  rw [exp_eval, abs_sub_comm, ← map_sub]
  exact (hL _).trans (complex_exp_error p R hx)

def logPoly (n : ℕ) (L : ℝ) : ℝ[X] :=
  C (Real.log L) - ∑ i ∈ range n, C (((i:ℝ)+1)⁻¹) * (1 - C L⁻¹ * X)^(i+1)

theorem degree_log (n : ℕ) (L : ℝ) : (logPoly n L).natDegree < n+1 := by
  apply Nat.lt_succ_of_le
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_pow]
  have ht : (1 - C L⁻¹ * X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  exact (Nat.mul_le_mul_left (i+1) ht).trans (by rw [mul_one]; exact mem_range.mp hi)

theorem log_error (p : ℕ) {L x : ℝ} (hL : 0 < L) (hx : x ∈ Set.Icc (L/2) L) :
    |(logPoly (p+1) L).eval x - Real.log x| ≤ ((2:ℝ)^(p+1))⁻¹ := by
  let z := 1 - L⁻¹*x
  have h₁ : x/L = 1-z := by unfold z; rw [div_eq_inv_mul]; ring
  have h₂ : |z| ≤ 1/2 := by
    have h₃ := (div_le_one hL).mpr hx.2
    have h₄ := (le_div_iff₀ hL).mpr (show (1:ℝ)/2 * L ≤ x by linarith [hx.1])
    rw [h₁] at h₃ h₄
    rw [abs_le]
    constructor <;> linarith
  have he : (logPoly (p+1) L).eval x =
      Real.log L - ∑ i ∈ range (p+1), z^(i+1) / ((i:ℝ)+1) := by
    rw [logPoly, eval_sub, eval_C, eval_finsetSum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X, ← div_eq_inv_mul]
  have hl : Real.log (1-z) = Real.log x - Real.log L :=
    h₁ ▸ Real.log_div (lt_of_lt_of_le (by positivity) hx.1).ne' hL.ne'
  have ht := Real.abs_log_sub_add_sum_range_le (show |z| < 1 by linarith) (p+1)
  rw [he, abs_sub_comm]
  refine le_trans (le_of_eq ?_) (ht.trans ?_)
  · rw [hl]
    congr 1
    ring
  · rw [div_le_iff₀ (by linarith)]
    refine (pow_le_pow_left₀ (abs_nonneg _) h₂ _).trans ?_
    rw [pow_succ, one_div, inv_pow]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

def primitive (P : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ range (P.natDegree+1), C (P.coeff i / ((i:ℝ)+1)) * X^(i+1)

theorem primitive_eval (P : ℝ[X]) (x : ℝ) :
    (primitive P).eval x = ∫ t in (0:ℝ)..x, P.eval t := by
  have hi (i : ℕ) : IntervalIntegrable (fun t => P.coeff i * t^i) MeasureTheory.volume 0 x :=
    (continuous_const.mul (continuous_id.pow i)).intervalIntegrable _ _
  simp_rw [eval_eq_sum_range (p:=P)]
  rw [intervalIntegral.integral_finsetSum (fun i _ => hi i), primitive, eval_finsetSum]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero,
    eval_mul, eval_C, eval_pow, eval_X]
  ring

theorem primitive_degree (P : ℝ[X]) :
    (primitive P).natDegree ≤ P.natDegree+1 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact mem_range.mp hi

def slope (n m : ℕ) : ℝ[X] :=
  C (m:ℝ)⁻¹ * ∑ i ∈ range n, (1 - C (m:ℝ)⁻¹ * (1 + X^2))^i

theorem slope_degree (n m : ℕ) : (slope n m).natDegree ≤ n*2 := by
  refine (natDegree_C_mul_le _ _).trans ?_
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [natDegree_pow]
  refine Nat.mul_le_mul (mem_range.mp hi).le ((natDegree_sub_le _ _).trans
    (max_le (by simp) ((natDegree_C_mul_le _ _).trans ?_)))
  exact (natDegree_add_le _ _).trans (by simp)

theorem slope_error (k m : ℕ) {x : ℝ} (hm : 1+x^2 ≤ m) :
    |(slope (m*k) m).eval x - (1 + x^2)⁻¹| ≤ tolerance k := by
  let y := 1 - (m:ℝ)⁻¹ * (1+x^2)
  have hp : 0 < (m:ℝ) := by nlinarith [sq_nonneg x]
  have hq : 1 ≤ 1+x^2 := by linarith [sq_nonneg x]
  have hy : 0 ≤ y := by
    unfold y
    rw [sub_nonneg, ← div_eq_inv_mul, div_le_iff₀ hp, one_mul]
    exact hm
  have hu : y ≤ Real.exp (-(m:ℝ)⁻¹) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    unfold y
    linarith [mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hp.le)]
  have hz : y^(m*k) ≤ tolerance k := by
    refine (pow_le_pow_left₀ hy hu _).trans (le_trans (le_of_eq ?_) (exp_decay k))
    rw [← Real.exp_nat_mul]
    push_cast
    congr 1
    field_simp
  have he : (slope (m*k) m).eval x * (1+x^2) = 1-y^(m*k) := by
    simp only [slope, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_sub, eval_one, eval_add, eval_X]
    rw [← geom_sum_mul_neg]
    unfold y
    ring
  have h₁ : (slope (m*k) m).eval x - (1+x^2)⁻¹ = -y^(m*k) / (1+x^2) := by
    rw [eq_div_iff (by positivity), sub_mul, inv_mul_cancel₀ (by positivity)]
    linarith
  rw [h₁, abs_div, abs_neg, abs_of_nonneg (pow_nonneg hy _), abs_of_pos (by positivity)]
  exact (div_le_self (pow_nonneg hy _) hq).trans hz

def arcLength (p R : ℕ) : ℕ := (1+R^2) * (p+1+R)
def arcPoly (p R : ℕ) : ℝ[X] := primitive (slope (arcLength p R) (1+R^2))

theorem degree_arc (p R : ℕ) : (arcPoly p R).natDegree < arcLength p R * 2 + 2 := by
  exact Nat.lt_succ_of_le ((primitive_degree _).trans (Nat.add_le_add_right (slope_degree _ _) _))

theorem arc_error (p R : ℕ) {x : ℝ} (hx : |x| ≤ R) :
    |(arcPoly p R).eval x - Real.arctan x| ≤ ((2:ℝ)^(p+1))⁻¹ := by
  let P := slope (arcLength p R) (1+R^2)
  have hc : Continuous (fun t : ℝ => (1+t^2)⁻¹) := by
    exact (continuous_const.add (continuous_id.pow 2)).inv₀ (fun t => by
      change (1:ℝ)+t^2 ≠ 0
      positivity)
  have he : (∫ t in (0:ℝ)..x, (1+t^2)⁻¹) = Real.arctan x := by
    simpa using integral_inv_one_add_sq (a := (0:ℝ)) (b := x)
  rw [arcPoly, primitive_eval, ← he,
    ← intervalIntegral.integral_sub (P.continuous.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := tolerance (p+1+R)) ?_).trans ?_
  · intro t ht
    have ht' : |t| ≤ R := by
      rw [abs_le]
      rw [abs_le] at hx
      rcases Set.mem_uIoc.mp ht with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
        constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) R]
    rw [Real.norm_eq_abs]
    apply slope_error
    push_cast
    have hu := pow_le_pow_left₀ (abs_nonneg _) ht' 2
    rw [sq_abs] at hu
    linarith
  · rw [sub_zero]
    have hb : (R:ℝ) ≤ 2^R := by exact_mod_cast (Nat.lt_two_pow_self (n:=R)).le
    refine (mul_le_mul_of_nonneg_left (hx.trans hb) (tolerance_pos _).le).trans_eq ?_
    rw [tolerance, pow_add]
    field_simp

end FourierSchur.ElementarySeries

end
end

-- Grid Window
section

/-! A cell-aligned truncation interval and pointwise Gaussian estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Finset Polynomial
open scoped Real
namespace FourierSchur.GridWindow
open FourierSchur.Grid FourierSchur.GridGaussian

def halfWidth (κ u : ℕ) (h : ℝ) : ℕ := ⌈√(4 * (budget κ u:ℝ))/h⌉₊

def lower (κ u m : ℕ) (h : ℝ) : ℕ := m - halfWidth κ u h

def upper (κ u m : ℕ) (h : ℝ) : ℕ := m + halfWidth κ u h

def index (m j : ℕ) : ℤ := (j:ℤ) - m

def Inside (κ u m : ℕ) (h : ℝ) (j : ℕ) : Prop :=
  lower κ u m h ≤ j ∧ j < upper κ u m h

instance (κ u m : ℕ) (h : ℝ) (j : ℕ) : Decidable (Inside κ u m h j) :=
  inferInstanceAs (Decidable (lower κ u m h ≤ j ∧ j < upper κ u m h))

theorem window_radius (κ u : ℕ) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    4 * (budget κ u:ℝ) ≤ ((halfWidth κ u h:ℝ)*h)^2 ∧
    ((halfWidth κ u h:ℝ)*h)^2 ≤ 10 * (budget κ u:ℝ) := by
  let r := √(4 * (budget κ u:ℝ))
  have hr : r^2 = 4 * (budget κ u:ℝ) := Real.sq_sqrt (by positivity)
  have hl : r ≤ (halfWidth κ u h:ℝ)*h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have hu : (halfWidth κ u h:ℝ)*h ≤ r + 1 := by
    have h₁ := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by unfold r; positivity : 0 ≤ r/h)) hh
    rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at h₁
    exact h₁.le.trans (add_le_add le_rfl hh')
  have hp : 1 ≤ (budget κ u:ℝ) := by
    unfold budget
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) κ, Nat.cast_nonneg (α:=ℝ) u]
  constructor
  · exact hr.symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hl 2)
  · exact (pow_le_pow_left₀ (by positivity) hu 2).trans (by nlinarith [sq_nonneg (r-1)])

theorem inside_sq {κ u m j : ℕ} {h x : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    (hx : x ∈ cell h (index m j)) (hi : Inside κ u m h j) :
    x^2 ≤ 10 * (budget κ u : ℝ) := by
  have h₁ : -(halfWidth κ u h:ℤ) ≤ index m j := by
    unfold Inside lower upper at hi
    unfold index
    omega
  have h₂ : index m j + 1 ≤ (halfWidth κ u h:ℤ) := by
    unfold Inside lower upper at hi
    unfold index
    omega
  have hl : -(halfWidth κ u h:ℝ) ≤ (index m j:ℝ) := by exact_mod_cast h₁
  have hu : (index m j:ℝ) + 1 ≤ (halfWidth κ u h:ℝ) := by exact_mod_cast h₂
  refine le_trans ?_ (window_radius κ u hh hh').2
  apply sq_le_sq'
  · linarith [hx.1, mul_le_mul_of_nonneg_right hl hh.le]
  · linarith [hx.2, mul_le_mul_of_nonneg_right hu hh.le]

theorem outside_sq {κ u m j : ℕ} {h x : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    (hx : x ∈ cell h (index m j)) (hi : ¬ Inside κ u m h j) :
    4 * (budget κ u : ℝ) ≤ x^2 := by
  refine (window_radius κ u hh hh').1.trans ?_
  have hd : index m j + 1 ≤ -(halfWidth κ u h:ℤ) ∨ (halfWidth κ u h:ℤ) ≤ index m j := by
    unfold Inside lower upper at hi
    unfold index
    omega
  rcases hd with hl | hu
  · have he : (index m j:ℝ) + 1 ≤ -(halfWidth κ u h:ℝ) := by exact_mod_cast hl
    rw [← neg_sq x]
    exact pow_le_pow_left₀ (by positivity) (by linarith [hx.2, mul_le_mul_of_nonneg_right he hh.le]) _
  · have he : (halfWidth κ u h:ℝ) ≤ (index m j:ℝ) := by exact_mod_cast hu
    exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right he hh.le).trans hx.1.le) _

def rectangle (m : ℕ) (h : ℝ) (j k : ℕ) : Set (ℝ × ℝ) :=
  (cell h (index m j)) ×ˢ (cell h (index m k))

def lineSample (m : ℕ) (h : ℝ) (j : ℕ) : ℂ :=
  (√h : ℂ)⁻¹ * ∫ x in cell h (index m j), gaussian x

def planeSample (u m : ℕ) (h : ℝ) (j k : ℕ) : ℂ :=
  (h:ℂ)⁻¹ * ∫ x in rectangle m h j k, wave u x

def linePiece (κ m : ℕ) (h : ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  if Inside κ 0 m h j then (linePolynomial κ).eval (x:ℂ) else 0

def planePiece (κ u m : ℕ) (h : ℝ) (j k : ℕ) (p : ℝ × ℝ) : ℂ :=
  if Inside κ u m h j ∧ Inside κ u m h k then planePolynomial κ u p else 0

theorem line_piece_estimate (κ m j : ℕ) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    {x : ℝ} (hx : x ∈ cell h (index m j)) :
    ‖gaussian x - linePiece κ m h j x‖^2 ≤ majorant κ gaussian reference x := by
  unfold linePiece majorant
  split
  · rename_i hI
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (sq_nonneg _) (reference_pos _).le)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (line_relative κ x (inside_sq hh hh' hx hI)) _
  · rename_i hI
    rw [sub_zero]
    exact le_add_of_nonneg_of_le (by positivity) (outside_real κ x (outside_sq hh hh' hx hI))

theorem plane_piece_estimate (κ u m j k : ℕ) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    {x : ℝ × ℝ} (hx : x ∈ rectangle m h j k) :
    ‖wave u x - planePiece κ u m h j k x‖^2 ≤ majorant κ (wave u) planeRef x := by
  unfold planePiece majorant
  split
  · rename_i hI
    have hw : 0 ≤ planeRef x := mul_nonneg (reference_pos _).le (reference_pos _).le
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (plane_relative κ u x
      (inside_sq hh hh' hx.1 hI.1) (inside_sq hh hh' hx.2 hI.2)) _
  · rename_i hI
    rw [sub_zero]
    refine le_add_of_nonneg_of_le (by positivity) (outside_complex κ u x.1 x.2 ?_)
    by_cases hi : Inside κ u m h j
    · exact le_add_of_nonneg_of_le (sq_nonneg _) (outside_sq hh hh' hx.2 (fun hk => hI ⟨hi,hk⟩))
    · exact le_add_of_le_of_nonneg (outside_sq hh hh' hx.1 hi) (sq_nonneg _)

end FourierSchur.GridWindow

end
end

-- Shear Displacement
section

/-! # Appendix E.3, displacement error of a single shear -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.ShearDisplacement

open Finset Matrix Grid RoundedTaylor
open scoped Matrix.Norms.L2Operator Real

variable {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]

def position (k : ZMod N × ZMod N) : ℂ := Complex.mk (center k.1) (center k.2)

def inCell (k : ZMod N × ZMod N) (z : ℂ) : Prop :=
  z.re ∈ cell (spacing N) (signed k.1) ∧ z.im ∈ cell (spacing N) (signed k.2)

omit [NeZero N] in
theorem cell_center (k : ZMod N) {x : ℝ} (hx : x ∈ cell (spacing N) (signed k)) :
    |center k - x| ≤ spacing N / 2 := by
  rw [abs_le, center]
  rcases hx with ⟨h₁,h₂⟩
  constructor <;> linarith

omit [NeZero N] in
theorem cell_position (k : ZMod N × ZMod N) {z : ℂ} (hz : inCell k z) :
    ‖position k - z‖ ≤ spacing N := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |center k.1 - z.re| + |center k.2 - z.im| ≤ _
  linarith [cell_center k.1 hz.1, cell_center k.2 hz.2]

theorem position_radius (k : ZMod N × ZMod N) (hN : Even N) :
    spacing N * ‖position k‖ ≤ 2 * π := by
  have h (j : ZMod N) : spacing N * |center j| ≤ π := by
    have hw := centered_sinc_window j hN
    rw [abs_div, abs_mul, abs_of_pos (spacing_pos N), abs_of_pos (by norm_num : (0:ℝ) < 2)] at hw
    linarith
  refine (mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im (position k))
    (spacing_pos N).le).trans ?_
  change spacing N * (|center k.1| + |center k.2|) ≤ _
  rw [mul_add]
  linarith [h k.1, h k.2]

def shift (h : ℝ) (z : ℂ) : ℂ := h * nearest 0 (z / (h : ℂ))

theorem shift_error {h : ℝ} (hh : 0 < h) (z : ℂ) : ‖shift h z - z‖ ≤ h := by
  have hn : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have he : shift h z - z = h * (nearest 0 (z / (h : ℂ)) - z / (h : ℂ)) := by
    rw [shift, mul_sub, mul_div_cancel₀ _ hn]
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  exact mul_le_of_le_one_right hh.le (by simpa using nearest_error 0 (z / h))

theorem square_sum (A : Matrix I I ℂ) (x : I → ℂ) :
    ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  let v := (EuclideanSpace.equiv I ℂ).symm x
  have he := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec v) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at he
  exact he

theorem square_error (x y z w : ℂ) :
    ‖x - w‖ ^ 2 ≤ 3 * (‖x - y‖ ^ 2 + ‖y - z‖ ^ 2 + ‖z - w‖ ^ 2) := by
  have h : ‖x - w‖ ≤ ‖x-y‖ + ‖y-z‖ + ‖z-w‖ :=
    (norm_sub_le_norm_sub_add_norm_sub _ z _).trans
      (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ y _) le_rfl)
  refine (pow_le_pow_left₀ (norm_nonneg _) h _).trans ?_
  nlinarith [sq_nonneg (‖x-y‖ - ‖y-z‖), sq_nonneg (‖x-y‖ - ‖z-w‖), sq_nonneg (‖y-z‖ - ‖z-w‖)]

theorem row_error (hN : Even N) {U A : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ)
    (ha : ‖A - U‖ ≤ spacing N ^ 2) (k : I → ZMod N × ZMod N) (x : I → ℂ)
    (hx : ∀ j, inCell (k j) (x j)) :
    ∑ i, ‖shift (spacing N) ((A *ᵥ (position ∘ k)) i) - (U *ᵥ x) i‖ ^ 2 ≤
      (Fintype.card I : ℝ) * (3 * (2 + (2 * π) ^ 2)) * spacing N ^ 2 := by
  let y := position ∘ k
  let h := spacing N
  have hh : 0 < h := spacing_pos N
  have he : ∑ i, ‖(A *ᵥ y) i - (U *ᵥ y) i‖ ^ 2 ≤
      (Fintype.card I : ℝ) * (2 * π) ^ 2 * h ^ 2 := by
    simp_rw [← Pi.sub_apply, ← sub_mulVec]
    refine (square_sum _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ha 2)
      (sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
    rw [mul_sum]
    calc
      _ ≤ ∑ _i : I, (2 * π)^2 * h^2 := by
        refine sum_le_sum fun j _ => ?_
        change (h ^ 2)^2 * ‖position (k j)‖^2 ≤ _
        rw [show (h ^ 2)^2 * ‖position (k j)‖^2 = (h * ‖position (k j)‖)^2 * h^2 by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (position_radius (k j) hN) 2) (sq_nonneg _)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
  have hc : ∑ i, ‖(U *ᵥ y) i - (U *ᵥ x) i‖ ^ 2 ≤ (Fintype.card I : ℝ) * h ^ 2 := by
    simp_rw [← Pi.sub_apply, ← mulVec_sub, Shears.unitary_norm_sq hu]
    refine (sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (cell_position (k i) (hx i)) 2)).trans ?_
    exact le_of_eq (by rw [sum_const, card_univ, nsmul_eq_mul])
  have hr : ∑ i, ‖shift h ((A *ᵥ y) i) - (A *ᵥ y) i‖ ^ 2 ≤ (Fintype.card I : ℝ) * h ^ 2 := by
    refine (sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (shift_error hh ((A *ᵥ y) i)) 2)).trans ?_
    exact le_of_eq (by rw [sum_const, card_univ, nsmul_eq_mul])
  refine (sum_le_sum (fun i _ => square_error (shift h ((A *ᵥ y) i)) ((A *ᵥ y) i)
    ((U *ᵥ y) i) ((U *ᵥ x) i))).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hr he) hc) (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  unfold h
  exact le_of_eq (by ring)

theorem array_error (hN : Even N) {U A : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ)
    (ha : ‖A - U‖ ≤ spacing N ^ 2) (k : I → I → ZMod N × ZMod N) (x : I → I → ℂ)
    (hx : ∀ r j, inCell (k r j) (x r j)) :
    ∑ r, ∑ i, ‖shift (spacing N) ((A *ᵥ (position ∘ k r)) i) - (U *ᵥ x r) i‖ ^ 2 ≤
      (3 * (2 + (2 * π) ^ 2)) * ((Fintype.card I : ℝ) * spacing N) ^ 2 := by
  refine (sum_le_sum fun r _ => row_error hN hu ha (k r) (x r) (hx r)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem control_spacing [Nonempty I] (κ : ℕ) (H : Matrix I I ℂ) (hH : ‖H‖ ≤ 1) :
    ‖control κ H - NormedSpace.exp (Complex.I • H)‖ ≤ spacing (2 ^ (2*κ)) ^ 2 := by
  apply (control_error κ H hH).trans
  rw [spacing, Real.sq_sqrt (by positivity), Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
    Nat.mul_comm κ 2, inv_pow, ← one_div]
  exact div_le_div_of_nonneg_right (by linarith [Real.two_le_pi]) (by positivity)

theorem controlled_array_error [Nonempty I] {κ : ℕ} (hκ : 0 < κ)
    (H : Matrix I I ℂ) (hH : IsSelfAdjoint H) (hm : ‖H‖ ≤ 1)
    (k : I → I → ZMod (2 ^ (2*κ)) × ZMod (2 ^ (2*κ))) (x : I → I → ℂ)
    (hx : ∀ r j, inCell (k r j) (x r j)) :
    ∑ r, ∑ i, ‖shift (spacing (2 ^ (2*κ))) ((control κ H *ᵥ (position ∘ k r)) i) -
      (NormedSpace.exp (Complex.I • H) *ᵥ x r) i‖ ^ 2 ≤
      (3 * (2 + (2 * π) ^ 2)) * ((Fintype.card I : ℝ) * spacing (2 ^ (2*κ))) ^ 2 := by
  have he : Even (2 ^ (2*κ) : ℕ) := by
    rw [show 2*κ = (2*κ-1)+1 by omega, pow_succ]
    exact ⟨_, mul_two _⟩
  exact array_error he (Shears.taylor_control H hH hm κ).1 (control_spacing κ H hm) k x hx

/-! ## Joint modular shift and omitted sources

Work on all target coordinates at once. The directions may depend on the
retained controls, and the amplitudes may lie in a reference space.
-/

variable {J : Type*} [Fintype J]

def radiusSq (k : J → ℤ) : ℝ := ∑ j, (k j : ℝ) ^ 2

def liftGrid (i : J → ZMod N) : J → ℤ := signed ∘ i

def missing (i : J → ZMod N) (d : J → ℤ) : J → ℤ :=
  fun j => signed (i j + (d j : ZMod N)) - d j

theorem wraps_outside (hN : Even N) (i : J → ZMod N) (d : J → ℤ)
    (hn : liftGrid i ≠ missing i d) :
    ((N:ℝ) / 2)^2 ≤ radiusSq (liftGrid i + d) ∧
    ((N:ℝ) / 2)^2 ≤ radiusSq (missing i d) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  obtain ⟨hx,hy⟩ := wrap_positions hN (i j) (d j) hj
  have hx' := pow_le_pow_left₀ (by positivity) hx 2
  have hy' := pow_le_pow_left₀ (by positivity) hy 2
  rw [sq_abs] at hx' hy'
  have hr (k : J → ℤ) : (k j : ℝ)^2 ≤ radiusSq k :=
    single_le_sum (f := fun t => (k t : ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ j)
  exact ⟨hx'.trans (hr (liftGrid i + d)), hy'.trans (hr (missing i d))⟩

theorem wrap_energy_array [DecidableEq J] {V : Type*} [NormedAddCommGroup V]
    (hN : Even N) (f : (J → ℤ) → V) (d : J → ℤ) :
    ((N:ℝ)/2)^2 * ∑ i : J → ZMod N, ‖f (liftGrid i) - f (missing i d)‖^2 ≤
      2 * ∑ i : J → ZMod N,
        (radiusSq (liftGrid i + d) * ‖f (liftGrid i)‖^2 +
         radiusSq (missing i d) * ‖f (missing i d)‖^2) := by
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases he : liftGrid i = missing i d
  · rw [he, sub_self, norm_zero, zero_pow (by decide), mul_zero]
    unfold radiusSq
    positivity
  obtain ⟨hx,hy⟩ := wraps_outside hN i d he
  let u := f (liftGrid i)
  let v := f (missing i d)
  have hbound : ‖u-v‖^2 ≤ 2 * (‖u‖^2 + ‖v‖^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2).trans ?_
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  change ((N:ℝ)/2)^2 * ‖u-v‖^2 ≤ 2 *
    (radiusSq (liftGrid i + d) * ‖u‖^2 + radiusSq (missing i d) * ‖v‖^2)
  linarith only [mul_le_mul_of_nonneg_left hbound (sq_nonneg ((N:ℝ)/2)),
    mul_le_mul_of_nonneg_right hx (sq_nonneg ‖u‖),
    mul_le_mul_of_nonneg_right hy (sq_nonneg ‖v‖)]

end FourierSchur.ShearDisplacement

end
end

-- Shear Translation
section

/-! # Appendix E.3, variable translations of occupation functions

An affine segment may depend measurably on the input. If every intermediate
map preserves volume and the squared displacement is at most ε, the
squared L² error on degree-l occupations is at most 4 ε (d + l).
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.ShearTranslation

open MeasureTheory Finset Shears ShearGradient
open scoped InnerProductSpace

variable {I : Type*} [Fintype I] [DecidableEq I]

def segment (z v : I → ℂ) (t : ℝ) : I → ℂ := fun i => z i + t * v i

theorem occupation_at (u : ℕ) (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => occupation u (z + r * v))
      (v * (Real.sqrt (u : ℝ) : ℂ) * occupation (u-1) (z + t * v) -
      (⟪z + t*v,v⟫_ℝ : ℂ) * occupation u (z + t*v)) t := by
  have h := (occupation_derivative u (z + t * v) v).scomp_of_eq t
    ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  have e (r : ℝ) : z + t * v + (↑(r-t) : ℂ) * v = z + r * v := by push_cast; ring
  simpa only [Function.comp_def, one_smul, e] using! h

theorem array_at (u : I → ℕ) (z v : I → ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => array u (segment z v r))
      (∑ i, (v i * (Real.sqrt (u i : ℝ) : ℂ) * array (lowerAt i u) (segment z v t) -
        (⟪segment z v t i, v i⟫_ℝ : ℂ) * array u (segment z v t))) t := by
  have h := HasDerivAt.fun_finsetProd (u := univ)
    (fun j _ => occupation_at (u j) (z j) (v j) t)
  convert! h using 1
  refine sum_congr rfl fun i _ => ?_
  let w := segment z v t
  let p := ∏ j ∈ univ.erase i, occupation (u j) (w j)
  have hu : array u w = occupation (u i) (w i) * p :=
    (mul_prod_erase univ (fun j => occupation (u j) (w j)) (mem_univ i)).symm
  have hl : array (lowerAt i u) w = occupation (u i - 1) (w i) * p := by
    rw [array, ← mul_prod_erase _ _ (mem_univ i)]
    have hi : lowerAt i u i = u i - 1 := by simp [lowerAt]
    rw [hi]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    simp [lowerAt, (mem_erase.mp hj).1]
  change v i * (Real.sqrt (u i : ℝ) : ℂ) * array (lowerAt i u) w -
    (⟪w i,v i⟫_ℝ : ℂ) * array u w =
    p * (v i * (Real.sqrt (u i : ℝ) : ℂ) * occupation (u i - 1) (w i) -
      (⟪w i,v i⟫_ℝ : ℂ) * occupation (u i) (w i))
  rw [hu, hl]
  ring

def directional (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) (v z : I → ℂ) : ℂ :=
  ∑ i, (v i * lowerWave i s x z - (⟪z i, v i⟫_ℝ : ℂ) * wave s x z)

theorem wave_at (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) (z v : I → ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => wave s x (segment z v r))
      (directional s x v (segment z v t)) t := by
  have h := HasDerivAt.fun_sum (u := s) fun u _ => (array_at u z v t).const_mul (x u)
  convert! h using 1
  simp only [directional, lowerWave, wave, mul_sum, ← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun i _ => ?_
  ring

def weight (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) (i : I) (z : I → ℂ) : ℝ :=
  2 * (‖lowerWave i s x z‖ ^ 2 + ‖z i * wave s x z‖ ^ 2)

def budget (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) (z : I → ℂ) : ℝ :=
  ∑ i, weight s x i z

theorem directional_bound (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) (v z : I → ℂ) :
    ‖directional s x v z‖ ^ 2 ≤ (∑ i, ‖v i‖ ^ 2) * budget s x z := by
  unfold directional
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => sq_nonneg _) ?_ ?_
  · intro i _
    unfold weight
    positivity
  intro i _
  have h : ‖v i * lowerWave i s x z - (⟪z i, v i⟫_ℝ : ℂ) * wave s x z‖ ≤
      ‖v i‖ * (‖lowerWave i s x z‖ + ‖z i * wave s x z‖) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_add,
      ← mul_assoc ‖v i‖ ‖z i‖, mul_comm ‖v i‖ ‖z i‖]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow, weight]
  exact mul_le_mul_of_nonneg_left
    (by nlinarith [sq_nonneg (‖lowerWave i s x z‖ - ‖z i * wave s x z‖)]) (sq_nonneg _)

theorem weight_integral (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) (i : I) :
    Integrable (weight s x i) ∧ (∫ z, weight s x i z) ≤ 4 * ‖shiftedWave i s x‖ ^ 2 := by
  have hi (f : Lp ℂ 2 (volume : Measure (I → ℂ))) : Integrable (fun z => ‖f z‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hg := ((hi (lowered i s x)).add (hi (shiftedWave i s x))).const_mul 2
  have he : weight s x i =ᵐ[volume] fun z =>
      2 * (‖lowered i s x z‖ ^ 2 + ‖shiftedWave i s x z‖ ^ 2) := by
    filter_upwards [lowered_representative i s x, shifted_representative i s x] with z hl hr
    rw [hl, hr]
    rfl
  refine ⟨hg.congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul, integral_add (hi _) (hi _), integral_square, integral_square]
  linarith [lower_radius i s x]

theorem budget_integral (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l) :
    Integrable (budget s x) ∧ (∫ z, budget s x z) ≤ 4 * ((Fintype.card I : ℝ) + l) := by
  have hi : ∀ i ∈ univ, Integrable (weight s x i) := fun i _ => (weight_integral s x i).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  unfold budget
  rw [integral_finsetSum _ hi]
  refine (sum_le_sum fun i _ => (weight_integral s x i).2).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (radius_bound s x hx l hl) (by norm_num)

def interval : Set ℝ := Set.Ioc 0 1

theorem step_bound (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) (z v : I → ℂ)
    (ε : ℝ) (hv : ∑ i, ‖v i‖ ^ 2 ≤ ε) :
    ‖wave s x (z + v) - wave s x z‖ ^ 2 ≤
      ε * ∫ t in interval, budget s x (segment z v t) := by
  let f := fun t => wave s x (segment z v t)
  let g := fun t => directional s x v (segment z v t)
  have hc : Continuous g := by
    unfold g directional lowerWave wave array occupation segment
    fun_prop
  have hf : (∫ t in interval, g t) = wave s x (z + v) - wave s x z := by
    have he : (∫ t in (0:ℝ)..1, g t) = f 1 - f 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => wave_at s x z v t) (hc.intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le zero_le_one] at he
    have h₀ : segment z v 0 = z := by funext i; simp [segment]
    have h₁ : segment z v 1 = z + v := by funext i; simp [segment]
    simpa only [interval, f, h₀, h₁] using! he
  have h₁ : IntegrableOn g interval :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hc.intervalIntegrable _ _)
  have h₂ : IntegrableOn (fun t => ‖g t‖ ^ 2) interval :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp ((hc.norm.pow 2).intervalIntegrable _ _)
  have h₃ : IntegrableOn (fun t => budget s x (segment z v t)) interval := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    apply Continuous.intervalIntegrable
    unfold budget weight lowerWave wave array occupation segment
    fun_prop
  have hi : (∫ t in interval, ‖g t‖) ^ 2 ≤ ∫ t in interval, ‖g t‖ ^ 2 := by
    unfold interval at *
    simpa using Grid.norm_integral_sq (a := 0) (h := 1) zero_lt_one
      (f := g) (by simpa using h₁) (by simpa using h₂)
  rw [← hf]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) _).trans (hi.trans ?_)
  rw [← integral_const_mul]
  refine integral_mono h₂ (h₃.const_mul ε) fun t => ?_
  exact (directional_bound s x v _).trans (mul_le_mul_of_nonneg_right hv
    (by unfold budget weight; positivity))

omit [DecidableEq I] in
theorem integrated_path {Ω : Type*} [MeasureSpace Ω] [SigmaFinite (volume : Measure Ω)]
    (P : Ω → ℝ → I → ℂ) (hP : Measurable (Function.uncurry P))
    (hp : ∀ t, MeasurePreserving (fun z => P z t) volume volume)
    (g : (I → ℂ) → ℝ) (hg : Continuous g) (hi : Integrable g) :
    Integrable (fun z => ∫ t in interval, g (P z t)) ∧
      (∫ z, ∫ t in interval, g (P z t)) = ∫ w, g w := by
  have he (a : (I → ℂ) → ℝ) (ha : Continuous a) (t : ℝ) :
      (∫ z, a (P z t)) = ∫ w, a w := by
    rw [← integral_map_of_stronglyMeasurable (hp t).measurable ha.stronglyMeasurable, (hp t).map_eq]
  let ν := (volume : Measure ℝ).restrict interval
  have : IsFiniteMeasure ν := ⟨by simp [ν, interval]⟩
  have hc : Integrable (Function.uncurry (fun z t => g (P z t))) (volume.prod ν) := by
    refine (integrable_prod_iff' (hg.measurable.comp hP).aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact ae_of_all _ (fun t => (hp t).integrable_comp_of_integrable hi)
    · change Integrable (fun t => ∫ z, ‖g (P z t)‖) ν
      have hnorm (t : ℝ) : (∫ z, ‖g (P z t)‖) = ∫ w, ‖g w‖ := he _ hg.norm t
      simp_rw [hnorm]
      exact integrable_const _
  refine ⟨hc.integral_prod_left, ?_⟩
  rw [integral_integral_swap hc]
  simp_rw [he _ hg]
  simp [ν, interval, Measure.real, Real.volume_Ioc]

theorem variable_translation {Ω : Type*} [MeasureSpace Ω] [SigmaFinite (volume : Measure Ω)]
    (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l)
    (Z V : Ω → I → ℂ) (hZ : Measurable Z) (hV : Measurable V)
    (hp : ∀ t, MeasurePreserving (fun z => segment (Z z) (V z) t) volume volume)
    {ε : ℝ} (hε : 0 ≤ ε) (hv : ∀ z, ∑ i, ‖V z i‖ ^ 2 ≤ ε) :
    (∫ z, ‖wave s x (Z z + V z) - wave s x (Z z)‖ ^ 2) ≤
      ε * (4 * ((Fintype.card I : ℝ) + l)) := by
  have hP : Measurable (Function.uncurry (fun z => segment (Z z) (V z))) := by
    unfold Function.uncurry segment
    fun_prop
  have hg : Continuous (budget s x) := by
    unfold budget weight lowerWave wave array occupation
    fun_prop
  obtain ⟨hi,hb⟩ := budget_integral s x hx l hl
  obtain ⟨hi',he⟩ := integrated_path _ hP hp _ hg hi
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (hi'.const_mul ε) (ae_of_all _ fun z => step_bound s x (Z z) (V z) ε (hv z))).trans ?_
  rw [integral_const_mul, he]
  exact mul_le_mul_of_nonneg_left hb hε

/-! ## Interpolating between two measurable shears -/

abbrev Pair (I : Type*) := (I → ℂ) × (I → ℂ)

def join : Pair I → (I ⊕ I → ℂ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ I => ℂ)).symm

omit [DecidableEq I] in
theorem join_volume : MeasurePreserving (join (I := I)) volume volume := by
  exact volume_measurePreserving_sumPiEquivProdPi_symm _

def pushed (A : (I → ℂ) → I → ℂ) (p : Pair I) := join (p.1, p.2 + A p.1)

omit [DecidableEq I] in
theorem pushed_volume (A : (I → ℂ) → I → ℂ) (hA : Measurable A) :
    MeasurePreserving (pushed A) volume volume := by
  have h : MeasurePreserving (fun p : Pair I => (p.1, p.2 + A p.1)) volume volume :=
    (MeasurePreserving.id volume).skew_product (g := fun x y => y + A x)
      (measurable_snd.add (hA.comp measurable_fst))
      (ae_of_all _ fun x => (measurePreserving_add_right volume (A x)).map_eq)
  exact join_volume.comp h

def velocity (A B : (I → ℂ) → I → ℂ) (p : Pair I) :=
  join (0, B p.1 - A p.1)

omit [DecidableEq I] in
theorem velocity_measurable {A B : (I → ℂ) → I → ℂ} (ha : Measurable A) (hb : Measurable B) :
    Measurable (velocity A B) := by
  exact join_volume.measurable.comp (measurable_const.prodMk ((hb.sub ha).comp measurable_fst))

omit [DecidableEq I] in
theorem velocity_square (A B : (I → ℂ) → I → ℂ) (p : Pair I) :
    ∑ i, ‖velocity A B p i‖ ^ 2 = ∑ i, ‖B p.1 i - A p.1 i‖ ^ 2 := by
  rw [Fintype.sum_sum_type]
  change (∑ _i : I, ‖(0:ℂ)‖ ^ 2) + (∑ i, ‖B p.1 i - A p.1 i‖ ^ 2) = _
  simp

omit [DecidableEq I] [Fintype I] in
theorem pushed_difference (A B : (I → ℂ) → I → ℂ) (p : Pair I) :
    pushed A p + velocity A B p = pushed B p := by
  funext i
  cases i with
  | inl i => exact add_zero _
  | inr i =>
    change p.2 i + A p.1 i + (B p.1 i - A p.1 i) = p.2 i + B p.1 i
    ring

omit [DecidableEq I] [Fintype I] in
theorem pushed_segment (A B : (I → ℂ) → I → ℂ) (p : Pair I) (t : ℝ) :
    segment (pushed A p) (velocity A B p) t = pushed (fun y => A y + t • (B y - A y)) p := by
  funext i
  cases i with
  | inl i =>
    change p.1 i + (t:ℂ) * 0 = p.1 i
    simp
  | inr i =>
    change p.2 i + A p.1 i + (t:ℂ) * (B p.1 i - A p.1 i) =
      p.2 i + (A p.1 i + t • (B p.1 i - A p.1 i))
    rw [Complex.real_smul, add_assoc]

theorem comparison (s : Finset (I ⊕ I → ℕ)) (x : (I ⊕ I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l)
    {A B : (I → ℂ) → I → ℂ} (ha : Measurable A) (hb : Measurable B)
    {ε : ℝ} (hε : 0 ≤ ε) (hv : ∀ y, ∑ i, ‖B y i - A y i‖ ^ 2 ≤ ε) :
    (∫ p : Pair I, ‖wave s x (pushed B p) - wave s x (pushed A p)‖ ^ 2) ≤
      ε * (4 * ((Fintype.card (I ⊕ I) : ℝ) + l)) := by
  have hp (t : ℝ) :
      MeasurePreserving (fun p => segment (pushed A p) (velocity A B p) t) volume volume := by
    simp_rw [pushed_segment]
    exact pushed_volume _ (ha.add ((hb.sub ha).const_smul t))
  have h := variable_translation s x hx l hl (pushed A) (velocity A B)
    (pushed_volume _ ha).measurable (velocity_measurable ha hb) hp hε
    (fun p => (velocity_square A B p).trans_le (hv p.1))
  simpa only [pushed_difference] using h

/-! ## The same estimate after linear changes of coordinates -/

abbrev Phase (I : Type*) := I ⊕ I → ℂ

omit [DecidableEq I] [Fintype I] in
theorem map_segment (T : Phase I →ₗ[ℝ] Phase I) (p v : Phase I) (t : ℝ) :
    segment (T p) (T v) t = T (segment p v t) := by
  have he (z w : Phase I) : segment z w t = z + t • w := by
    funext i
    simp [segment, Complex.real_smul]
  rw [he, he, map_add, map_smul]

theorem transformed (s : Finset (I ⊕ I → ℕ)) (x : (I ⊕ I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l)
    {A B : (I → ℂ) → I → ℂ} (ha : Measurable A) (hb : Measurable B)
    {ε : ℝ} (hε : 0 ≤ ε) (hv : ∀ y, ∑ i, ‖B y i - A y i‖ ^ 2 ≤ ε)
    (T : Phase I →ₗ[ℝ] Phase I) (ht : MeasurePreserving T volume volume)
    {C : ℝ} (hC : 0 ≤ C) (hT : ∀ z, ∑ i, ‖T z i‖ ^ 2 ≤ C * ∑ i, ‖z i‖ ^ 2) :
    (∫ p : Pair I, ‖wave s x (T (pushed B p)) - wave s x (T (pushed A p))‖ ^ 2) ≤
      C * ε * (4 * ((Fintype.card (I ⊕ I) : ℝ) + l)) := by
  have hp (t : ℝ) : MeasurePreserving
      (fun p => segment (T (pushed A p)) (T (velocity A B p)) t) volume volume := by
    simp_rw [map_segment, pushed_segment]
    exact ht.comp (pushed_volume _ (ha.add ((hb.sub ha).const_smul t)))
  have hb' (p : Pair I) : ∑ i, ‖T (velocity A B p) i‖ ^ 2 ≤ C * ε := by
    exact (hT _).trans (mul_le_mul_of_nonneg_left
      ((velocity_square A B p).trans_le (hv p.1)) hC)
  have h := variable_translation s x hx l hl (fun p => T (pushed A p)) (fun p => T (velocity A B p))
    (ht.comp (pushed_volume _ ha)).measurable
    (ht.measurable.comp (velocity_measurable ha hb)) hp (mul_nonneg hC hε) hb'
  simpa only [← map_add, pushed_difference] using h

def split : Phase I → Pair I :=
  MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ I => ℂ)

def linearShear (A : (I → ℂ) →ₗ[ℝ] I → ℂ) : Phase I →ₗ[ℝ] Phase I where
  toFun z := pushed A (split z)
  map_add' z w := by
    funext j
    cases j with
    | inl i => rfl
    | inr i =>
      change z (.inr i) + w (.inr i) + A ((split z).1 + (split w).1) i =
        z (.inr i) + A (split z).1 i + (w (.inr i) + A (split w).1 i)
      rw [map_add, Pi.add_apply]; ring
  map_smul' c z := by
    funext j
    cases j with
    | inl i => rfl
    | inr i =>
      change c • z (.inr i) + A (c • (split z).1) i = c • (z (.inr i) + A (split z).1 i)
      rw [map_smul, Pi.smul_apply, smul_add]

omit [DecidableEq I] in
theorem linearShear_volume (A : (I → ℂ) →ₗ[ℝ] I → ℂ) :
    MeasurePreserving (linearShear A) volume volume := by
  have hm : Measurable A := A.continuous_of_finiteDimensional.measurable
  exact (pushed_volume _ hm).comp
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : I ⊕ I => ℂ))

omit [DecidableEq I] in
theorem linearShear_bound (A : (I → ℂ) →ₗ[ℝ] I → ℂ)
    (ha : ∀ z, ∑ i, ‖A z i‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2) (z : Phase I) :
    ∑ j, ‖linearShear A z j‖ ^ 2 ≤ 3 * ∑ j, ‖z j‖ ^ 2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  let p := split z
  change (∑ i, ‖p.1 i‖ ^ 2) + (∑ i, ‖p.2 i + A p.1 i‖ ^ 2) ≤
    3 * ((∑ i, ‖p.1 i‖ ^ 2) + ∑ i, ‖p.2 i‖ ^ 2)
  have he (u v : ℂ) : ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _).trans ?_
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have h := sum_le_sum (s := univ) fun i _ => he (p.2 i) (A p.1 i)
  rw [← mul_sum, sum_add_distrib] at h
  have hn : 0 ≤ ∑ i, ‖p.2 i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith [ha p.1]

end FourierSchur.ShearTranslation

end
end

-- Wave Derivative
section

/-! # Occupation functions on the real plane (Appendix E)

Second moment and squared partial derivative estimates for the
two-dimensional grid, in the actual coordinates of the grid.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.WaveDerivative

open MeasureTheory GridGaussian Shears
open scoped InnerProductSpace

theorem moment_identity (u : ℕ) (p : ℝ × ℝ) :
    (p.1 ^ 2 + p.2 ^ 2) * ‖wave u p‖ ^ 2 =
      ((u : ℝ) + 1) * ‖wave (u + 1) p‖ ^ 2 := by
  rw [← complex_radius, wave, ← mul_pow, ← norm_mul, occupation_raise,
    norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]
  rfl

theorem wave_moment (u : ℕ) :
    (∫ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) * ‖wave u p‖ ^ 2) = (u : ℝ) + 1 := by
  simp_rw [moment_identity]
  rw [integral_const_mul, wave_integral, mul_one]

theorem wave_moment_integrable (u : ℕ) :
    Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) * ‖wave u p‖ ^ 2) := by
  exact .of_integral_ne_zero (by rw [wave_moment]; positivity)

def directional (u : ℕ) (v : ℂ) (p : ℝ × ℝ) : ℂ :=
  v * (Real.sqrt (u : ℝ) : ℂ) * wave (u - 1) p -
    (⟪Complex.mk p.1 p.2, v⟫_ℝ : ℂ) * wave u p

theorem directional_continuous (u : ℕ) (v : ℂ) :
    Continuous (directional u v) := by
  have e : Complex.mk = fun x y : ℝ => (x : ℂ) + y * Complex.I := by
    funext x y
    apply Complex.ext <;> simp
  unfold directional wave occupation
  rw [e]
  fun_prop

theorem directional_x (u : ℕ) (x y : ℝ) :
    HasDerivAt (fun t => wave u (t,y)) (directional u 1 (x,y)) x := by
  have h := (ShearGradient.occupation_derivative u (Complex.mk x y) 1).scomp_of_eq x
    ((hasDerivAt_id' x).sub_const x) (sub_self x).symm
  have eq : ∀ t : ℝ, Complex.mk x y + (↑(t-x) : ℂ) * 1 = Complex.mk t y := by
    intro t
    apply Complex.ext <;> simp
  simpa only [Function.comp_def, one_smul, eq] using! h

theorem directional_y (u : ℕ) (x y : ℝ) :
    HasDerivAt (fun t => wave u (x,t)) (directional u Complex.I (x,y)) y := by
  have h := (ShearGradient.occupation_derivative u (Complex.mk x y) Complex.I).scomp_of_eq y
    ((hasDerivAt_id' y).sub_const y) (sub_self y).symm
  have eq : ∀ t : ℝ, Complex.mk x y + (↑(t-y) : ℂ) * Complex.I = Complex.mk x t := by
    intro t
    apply Complex.ext <;> simp
  simpa only [Function.comp_def, one_smul, eq] using! h

theorem directional_pointwise (u : ℕ) {v : ℂ} (hv : ‖v‖ = 1) (p : ℝ × ℝ) :
    ‖directional u v p‖ ^ 2 ≤
      2 * (u * ‖wave (u - 1) p‖ ^ 2 + (p.1 ^ 2 + p.2 ^ 2) * ‖wave u p‖ ^ 2) := by
  have h : ‖(⟪Complex.mk p.1 p.2, v⟫_ℝ : ℂ)‖ ≤ ‖Complex.mk p.1 p.2‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    simpa [hv] using abs_real_inner_le_norm (Complex.mk p.1 p.2) v
  have hb : ‖directional u v p‖ ≤ Real.sqrt u * ‖wave (u-1) p‖ +
      ‖Complex.mk p.1 p.2‖ * ‖wave u p‖ := by
    unfold directional
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, hv, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have ht (a b : ℝ) : (a + b)^2 ≤ 2 * (a^2 + b^2) := by nlinarith [sq_nonneg (a-b)]
  refine ((pow_le_pow_left₀ (norm_nonneg _) hb 2).trans (ht _ _)).trans ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), complex_radius p.1 p.2]

theorem directional_integrable (u : ℕ) {v : ℂ} (hv : ‖v‖ = 1) :
    Integrable (fun p => ‖directional u v p‖ ^ 2) ∧
    (∫ p, ‖directional u v p‖ ^ 2) ≤ 4 * ((u : ℝ) + 1) := by
  have hw : Integrable (fun p => ‖wave (u-1) p‖ ^ 2) :=
    .of_integral_ne_zero (by rw [wave_integral]; exact one_ne_zero)
  have hg := ((hw.const_mul (u : ℝ)).add (wave_moment_integrable u)).const_mul 2
  have hf : Integrable (fun p => ‖directional u v p‖ ^ 2) := by
    refine hg.mono' ((directional_continuous u v).norm.pow 2).aestronglyMeasurable ?_
    refine ae_of_all _ fun p => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact directional_pointwise u hv p
  refine ⟨hf, (integral_mono_ae hf hg (ae_of_all _ (directional_pointwise u hv))).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (hw.const_mul _) (wave_moment_integrable _),
    integral_const_mul, wave_integral, wave_moment]
  linarith

theorem wave_derivative (u : ℕ) :
    ∃ dx dy : ℝ × ℝ → ℂ, Continuous dx ∧ Continuous dy ∧
      (∀ x y : ℝ, HasDerivAt (fun s => wave u (s,y)) (dx (x,y)) x) ∧
      (∀ x y : ℝ, HasDerivAt (fun s => wave u (x,s)) (dy (x,y)) y) ∧
      Integrable (fun p => ‖dx p‖^2) ∧ Integrable (fun p => ‖dy p‖^2) ∧
      (∫ p, ‖dx p‖^2) + (∫ p, ‖dy p‖^2) ≤ 16 * ((u:ℝ)+1) := by
  have hx := directional_integrable u (norm_one : ‖(1 : ℂ)‖ = 1)
  have hy := directional_integrable u Complex.norm_I
  exact ⟨_, _, directional_continuous u 1, directional_continuous u Complex.I,
    directional_x u, directional_y u, hx.1, hy.1, by linarith [hx.2, hy.2, Nat.cast_nonneg (α := ℝ) u]⟩

end FourierSchur.WaveDerivative

end
end

-- Padded Time
section

/-! # Algorithm 7.1. Choosing a single subdivision count

The division by D matters. Even for an exponentially large padded
alphabet, the rescaled time is polynomially bounded. The count is fixed
before seeing the time, also for a coherent time register.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.PaddedTime
open HaarFinalParam
variable {L c D s : ℕ} {x y : ℝ}

def rounds (L c q : ℕ) : ℕ := L^(c+4+q*4)
def scale (y : ℝ) (N : ℕ) : ℝ := Real.sqrt (Real.sqrt (|y|/N))

theorem padded_ratio (hL : 240 ≤ L) (hD : 1 ≤ D) (hs : s = 2^bits L c D) :
    (s:ℝ)/D ≤ (L:ℝ)^(c+4) := by
  have hb := Moments.dyadic_upper (hD.trans (le_max_left D (4*cut L c)))
  have hp := cut_size hL c
  have hs' : s ≤ L^(c+4) * D := by
    rw [hs,bits]
    refine hb.trans ?_
    rcases le_total D (4*cut L c) with h|h
    · rw [max_eq_right h]
      exact le_trans (by omega : 2*(4*cut L c) ≤ L^(c+4)) (Nat.le_mul_of_pos_right _ hD)
    · rw [max_eq_left h]
      exact Nat.mul_le_mul_right D (by omega)
  exact (div_le_iff₀ (by exact_mod_cast (by omega : 0 < D) : (0:ℝ) < D)).mpr
    (by exact_mod_cast hs')

theorem rescale (hx : |x| ≤ 1) (s D : ℕ) :
    |x * s / D| ≤ (s:ℝ)/D := by
  rw [abs_div,abs_mul,Nat.abs_cast,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) hx) (by positivity)

theorem scale_fourth (y : ℝ) (N : ℕ) : scale y N ^ 4 = |y|/N := by
  unfold scale
  rw [show 4 = (2:ℕ)*2 by decide,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]

theorem scale_bound (hL : 240 ≤ L) (hD : 1 ≤ D) (hs : s = 2^bits L c D)
    (hy : |y| ≤ (s:ℝ)/D) (q : ℕ) :
    |scale y (rounds L c q)| ≤ ((L:ℝ)^q)⁻¹ := by
  have h : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hb := hy.trans (padded_ratio hL hD hs)
  unfold scale
  rw [abs_of_nonneg (by positivity),Real.sqrt_le_iff]
  refine ⟨by positivity,Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  rw [rounds,Nat.cast_pow,pow_add,pow_mul,div_le_iff₀ (by positivity)]
  rw [← pow_mul,show 2*2 = (4:ℕ) by decide,inv_pow,mul_left_comm,
    inv_mul_cancel₀ (by positivity),mul_one]
  exact hb

theorem fixed_subdivision (hL : 240 ≤ L) (hD : 1 ≤ D) (hs : s = 2^bits L c D)
    (q : ℕ) :
    let N := rounds L c q
    0 < N ∧ ∀ y : ℝ, |y| ≤ (s:ℝ)/D →
      |scale y N| ≤ ((L:ℝ)^q)⁻¹ ∧
      (N:ℝ) * ((if y < 0 then (-1:ℝ) else 1) * scale y N ^ 4) = y := by
  intro N
  have hp : 0 < N := by
    have : 0 < L := by omega
    unfold N rounds
    positivity
  refine ⟨hp,fun y hy => ⟨scale_bound hL hD hs hy q,?_⟩⟩
  rw [scale_fourth,mul_left_comm,mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
  split
  · rename_i hn
    rw [abs_of_neg hn,neg_one_mul,neg_neg]
  · rename_i hn
    rw [abs_of_nonneg (not_lt.mp hn),one_mul]

theorem power_exp {e : ℕ} (hL : 1 ≤ L) (he : (2*e)^2 ≤ L) :
    (L:ℝ)^e ≤ Real.exp L := by
  have hp : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hs := Real.sqrt_pos.mpr hp
  have hsq := Real.sq_sqrt hp.le
  have hle : 2*(e:ℝ) ≤ Real.sqrt L :=
    (Real.le_sqrt (by positivity) hp.le).mpr (by exact_mod_cast he)
  have hlog : Real.log L ≤ 2*Real.sqrt L := by
    have h := Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt hp.le] at h
    linarith
  calc
    _ = Real.exp ((e:ℝ)*Real.log L) := by rw [Real.exp_nat_mul,Real.exp_log hp]
    _ ≤ Real.exp L := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ e * (2*Real.sqrt L) := mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = 2*(e:ℝ)*Real.sqrt L := by ring
        _ ≤ Real.sqrt L * Real.sqrt L := mul_le_mul_of_nonneg_right hle hs.le
        _ = _ := by rw [← sq,hsq]

/-- One fixed extra unit in the error exponent absorbs every round. -/
theorem rounds_error (A : ℝ) (q : ℕ) (hL : 1 ≤ L) (he : (2*(c+4+q*4))^2 ≤ L) :
    (rounds L c q:ℝ) * Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by
  rw [rounds,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right (power_exp hL he) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem pulse_count (q n : ℕ) (hn : n ≤ cap L c) :
    rounds L c q * n ≤ L^(c+4+q*4+c) := by
  rw [pow_add L (c+4+q*4)]
  exact Nat.mul_le_mul_left _ hn

end FourierSchur.PaddedTime

end
end

-- Sign Reduction
section

/-! The height-to-width rule at complex coherent lengths. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Tableaux FourierSchur.GateBounds FourierSchur.Model
open FourierSchur.Transpose
namespace FourierSchur.SignReduction

variable {n w : ℕ}

def pre (x : Images n → ℂ) (i : Images n) : ℂ := (sign i.2 : ℂ) * x i

def post (y : Pairs n → ℂ) (l : Pairs n) : ℂ :=
  ((sigma l.2.2.1 * sigma l.2.2.2 : ℝ) : ℂ) *
    y ⟨l.1,shape l.2.1,tableau _ l.2.2.1,tableau _ l.2.2.2⟩

theorem twice (x : Images n → ℂ) : pre (pre x) = x := by
  funext i
  rw [pre, pre, ← mul_assoc, ← Complex.ofReal_mul, ← sq, sign_sq, Complex.ofReal_one, one_mul]

theorem identity (R : ∀ k, YoungSystem k) (x : Images n → ℂ) :
    qft R x = post (qft R (pre x)) := by
  funext l
  rcases l with ⟨i,s,P,Q⟩
  simp only [post, qft, pre, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [fourier_entry (R i.val) P Q g, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

theorem cut (R : ∀ k, YoungSystem k) (x : Images n → ℂ) :
    (∀ l : Pairs n, ¬height l.2.1 ≤ w → qft R x l = 0) ↔
    (∀ l : Pairs n, ¬width l.2.1 ≤ w → qft R (pre x) l = 0) := by
  constructor
  · rintro h ⟨i,s,P,Q⟩ hn
    rw [identity R (pre x), twice]
    exact mul_eq_zero_of_right _ (h ⟨i,shape s,tableau _ P,tableau _ Q⟩
      (by simpa only [height_eq] using hn))
  · rintro h ⟨i,s,P,Q⟩ hn
    rw [identity R x]
    exact mul_eq_zero_of_right _ (h ⟨i,shape s,tableau _ P,tableau _ Q⟩
      (by simpa only [width_eq] using hn))

/-- Exact signed permutations of the physical registers, at any workspace size. -/
def SignedCircuits (E : Code (Images n) (Pairs n)) (b : ℝ) : Prop :=
  ∀ a : ℕ, ∃ A B : Circuit (E.wires + a),
    (A.length : ℝ) + B.length ≤ b ∧
    (∀ x, run A (clean E.wires a (load E.input x)) = clean _ a (load E.input (pre x))) ∧
    (∀ y, run B (clean E.wires a (load E.output y)) = clean _ a (load E.output (post y)))

theorem reduce {D : Data} {b g ε : ℝ} (hs : SignedCircuits (D.F n) b)
    (h : (narrow D n w).has g ε) : (short D n w).has (g + b) ε := by
  obtain ⟨a,C,hC,h⟩ := h
  change Circuit ((D.F n).wires + a) at C
  obtain ⟨A,B,hb,hA,hB⟩ := hs a
  refine ⟨a,A ++ C ++ B,?_,?_⟩
  · change ((A ++ C ++ B).length : ℝ) ≤ g + b
    rw [append_cost, append_cost, Nat.cast_add, Nat.cast_add]
    rw [add_comm (A.length : ℝ), add_assoc]
    exact add_le_add hC hb
  rintro _ _ ⟨x,hx,rfl,rfl⟩ hu
  have hu' : ‖load (D.F n).input (pre x)‖ = 1 := by
    rw [← (clean _ a).norm_map, ← hA, (run A).norm_map, (clean _ a).norm_map]
    exact hu
  have h' := h _ _ ⟨pre x,(cut D.R x).mp hx,rfl,rfl⟩ hu'
  change ‖run (A ++ C ++ B) (clean (D.F n).wires a (load (D.F n).input x)) -
    clean (D.F n).wires a (load (D.F n).output (qft D.R x))‖ ≤ ε
  rw [run_append, run_append, hA, identity D.R x, ← hB, ← map_sub, (run B).norm_map]
  exact h'

end FourierSchur.SignReduction

end
end

-- Phase Taylor Real
section

/-!
# Positive Fourier modes of the real part of a holomorphic function

Averaging the conjugate term against a strictly positive frequency gives zero.
Consequently the coefficients of the imaginary half of the logarithm satisfy
the paper's radius ratio 2/3 with a bound on its real part alone.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PhaseTaylorReal

open FourierSchur.PhaseTaylor Real Metric Set Filter Topology
open scoped ComplexConjugate

variable {c r R M : ℝ} {L : ℂ → ℂ}

theorem average_bound {f : ℂ → ℂ} (hr : 0 < r)
    (hf : ∀ z ∈ sphere (c:ℂ) r, ‖f z‖ ≤ M) :
    ‖circleAverage f (c:ℂ) r‖ ≤ M := by
  rw [circleAverage_eq_circleIntegral hr.ne']
  refine le_trans (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (C:=M/r) hr.le ?_) (by field_simp; exact le_rfl)
  intro z hz
  rw [norm_smul, norm_inv, mem_sphere_iff_norm.mp hz, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hf z hz) (by positivity)

theorem positive_coefficient (hr : 0 < r) (n : ℕ)
    (hL : DiffContOnCl ℂ L (ball (c:ℂ) r)) :
    circleAverage (fun z => (z-(c:ℂ))⁻¹ ^ n * L z) (c:ℂ) r = coefficient L c n := by
  rw [circleAverage_eq_circleIntegral hr.ne']
  have he : (fun z : ℂ => (z-c)⁻¹ • ((z-c)⁻¹^n * L z)) =
      fun z : ℂ => (1/(z-c)^(n+1)) • L z := by
    funext z
    rw [smul_eq_mul, smul_eq_mul, one_div, ← inv_pow, pow_succ]
    ring
  rw [he, DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul hr n hL,
    smul_eq_mul, smul_eq_mul, coefficient]
  have hne : 2*(Real.pi:ℂ)*Complex.I ≠ 0 := by simp
  rw [← mul_assoc,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ hne, one_mul]

def mirror (L : ℂ → ℂ) (c r : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ((z-c)/(r:ℂ)^2)^n * L z

theorem mirror_zero (hr : 0 < r) {n : ℕ} (hn : 0 < n)
    (hL : DifferentiableOn ℂ L (closedBall (c:ℂ) r)) :
    circleAverage (fun z => conj (mirror L c r n z)) (c:ℂ) r = 0 := by
  have hd : DifferentiableOn ℂ (mirror L c r n) (closedBall (c:ℂ) r) := by
    unfold mirror
    fun_prop
  have hi := ContinuousOn.circleIntegrable hr.le (hd.continuousOn.mono
    (sphere_subset_closedBall (x := (c:ℂ)) (ε:=r)))
  have hmean : circleAverage (mirror L c r n) (c:ℂ) r = mirror L c r n c := by
    apply DiffContOnCl.circleAverage
    rw [abs_of_pos hr]
    exact hd.diffContOnCl_ball Subset.rfl
  have hc := Complex.conjCLE.toContinuousLinearMap.circleAverage_comp_comm hi
  rw [hmean, show mirror L c r n c = 0 by simp [mirror,zero_pow hn.ne'], map_zero] at hc
  exact hc

theorem mirror_sphere (hr : 0 < r) (n : ℕ) (z : ℂ) (hz : z ∈ sphere (c:ℂ) r) :
    conj (mirror L c r n z) = (z-c)⁻¹^n * conj (L z) := by
  have hinv : conj ((z-c) / (r:ℂ)^2) = (z-c)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [map_div₀, map_pow, Complex.conj_ofReal,div_mul_eq_mul_div, Complex.conj_mul',
      mem_sphere_iff_norm.mp hz, div_self (by exact pow_ne_zero _ (by exact_mod_cast hr.ne'))]
  rw [mirror, map_mul, map_pow, hinv]

theorem real_coefficient (hr : 0 < r) {n : ℕ} (hn : 0 < n)
    (hL : DifferentiableOn ℂ L (closedBall (c:ℂ) r)) :
    circleAverage (fun z => (z-(c:ℂ))⁻¹ ^ n * ((2*(L z).re : ℝ) : ℂ)) (c:ℂ) r =
      coefficient L c n := by
  have h₁ : ContinuousOn (fun z => (z-(c:ℂ))⁻¹ ^ n * L z) (sphere (c:ℂ) r) := by
    refine ContinuousOn.mul (ContinuousOn.pow (ContinuousOn.inv₀ ?_ ?_) _) ?_
    · fun_prop
    · exact fun _ hz => sub_ne_zero.mpr (ne_of_mem_sphere hz hr.ne')
    · exact hL.continuousOn.mono sphere_subset_closedBall
  have h₂ : ContinuousOn (fun z => conj (mirror L c r n z)) (sphere (c:ℂ) r) := by
    have hl := hL.continuousOn.mono (sphere_subset_closedBall (x := (c:ℂ)) (ε:=r))
    unfold mirror
    fun_prop
  rw [← positive_coefficient hr n (hL.diffContOnCl_ball Subset.rfl),
    ← add_zero (circleAverage (fun z => (z-(c:ℂ))⁻¹^n * L z) (c:ℂ) r), ← mirror_zero (L:=L) hr hn hL,
    ← circleAverage_fun_add (h₁.circleIntegrable hr.le) (h₂.circleIntegrable hr.le)]
  apply circleAverage_congr_sphere
  intro z hz
  rw [abs_of_pos hr] at hz
  dsimp only
  rw [mirror_sphere hr n z hz, ← mul_add, Complex.add_conj]

theorem coefficient_bound_re (hr : 0 < R)
    (hL : DifferentiableOn ℂ L (ball (c:ℂ) R))
    (hb : ∀ z ∈ ball (c:ℂ) R, |(L z).re| ≤ M) {n : ℕ} (hn : 0 < n) :
    ‖coefficient L c n‖ * R^n ≤ 2*M := by
  have ht : Tendsto (fun r : ℝ => ‖coefficient L c n‖ * r^n) (𝓝[<] R)
      (𝓝 (‖coefficient L c n‖ * R^n)) :=
    tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.pow n))
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT hr] with r h
  have hi := closedBall_subset_ball (x := (c:ℂ)) h.2
  rw [← real_coefficient h.1 hn (hL.mono hi), ← le_div_iff₀ (pow_pos h.1 n)]
  refine average_bound h.1 ?_
  intro z hz
  rw [norm_mul, norm_pow, norm_inv, mem_sphere_iff_norm.mp hz, Complex.norm_real,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),inv_pow,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hb z (hi (sphere_subset_closedBall hz))) (by norm_num))
    (inv_nonneg.mpr (pow_pos h.1 _).le)

theorem taylor_phase_re {θ a b : ℝ} (hr : 0 < R) (hm : 0 ≤ M)
    (hL : DifferentiableOn ℂ L (ball (c:ℂ) R))
    (hb : ∀ z ∈ ball (c:ℂ) R, |(L z).re| ≤ M)
    (ha : |a-c| ≤ (2/3)*R) (ha' : |b-c| ≤ (2/3)*R) (p : ℕ) (hp : 0 < p) :
    Transport.LocalApprox (fun x : ℝ => θ + (L x).im/2) p (3*M*(2/3)^p) a b := by
  rw [show 3*M*(2/3)^p = M*(2/3)^p*(1-2/3)⁻¹ by ring]
  refine phase_tail hr hm (by norm_num) (by norm_num) hL ?_ ha ha' p hp
  intro n hn
  have he := coefficient_bound_re hr hL hb hn
  have h := mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm (coefficient L c n))
    (pow_pos hr n).le
  rw [phaseCoeff,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

end FourierSchur.PhaseTaylorReal

end
end

-- Phase Taylor Schedule
section

/-!
# Dyadic pieces and call budget of Lemma 6.4

The first piece starts at zero. The remaining pieces double the distance
from zero. The final query bound includes the trailing application of S(h).
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PhaseTaylorSchedule

open Set

theorem depth {K : ℝ} (hK : 2 ≤ K) :
    ∃ n : ℕ, 32*K ≤ (2:ℝ)^n ∧ ((n+1:ℕ):ℝ) ≤ 10 + 2*Real.log K := by
  have hk : 0 < K := by linarith
  have hl : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  have ht : 1/2 ≤ Real.log 2 := by
    have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at he
    linarith
  let k := ⌈2 * Real.log K⌉₊
  have hu : K ≤ (2:ℝ)^k := by
    rw [← Real.log_le_log_iff hk (by positivity), Real.log_pow]
    have hc : 2*Real.log K ≤ k := Nat.le_ceil _
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) k)]
  refine ⟨5+k,?_,?_⟩
  · rw [pow_add]
    norm_num
    linarith
  · push_cast
    have hu' : (k:ℝ) < 2*Real.log K+1 := Nat.ceil_lt_add_one (by positivity)
    linarith

def cuts (h : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => h / 2^(n-i)

theorem cut_mem {h : ℝ} (hn : h < 0) (n i : ℕ) :
    cuts h n i ∈ Icc h 0 := by
  cases i with
  | zero => exact ⟨hn.le,le_rfl⟩
  | succ i =>
    rw [cuts]
    refine ⟨(le_div_iff₀ (by positivity)).mpr ?_,div_nonpos_of_nonpos_of_nonneg hn.le
      (by positivity)⟩
    simpa only [mul_one] using mul_le_mul_of_nonpos_left
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n-i)) hn.le

theorem next_cut {i n : ℕ} (hi : i < n) (h : ℝ) :
    cuts h n (i+1+1) = 2*cuts h n (i+1) := by
  rw [cuts,cuts,show n-i = n-(i+1)+1 by omega,pow_succ]
  field_simp

theorem dyadic {h K : ℝ} (hh : h ∈ Icc (-1:ℝ) 0) (hn : h < 0) (hK : 2 ≤ K) :
    ∃ m : ℕ, ∃ t : ℕ → ℝ, t 0 = 0 ∧ t m = h ∧ (∀ i, t i ∈ Icc h 0) ∧
      (m:ℝ) ≤ 10 + 2*Real.log K ∧ ∀ i < m, ∃ a : ℝ, a < 0 ∧
        ((t i = 0 ∧ t (i+1) = a ∧ |a| ≤ 1/(32*K)) ∨
         (t i = a ∧ t (i+1) = 2*a ∧ |a| ≤ 1/2)) := by
  obtain ⟨n,hpow,hsize⟩ := depth hK
  have hk : 0 < K := by linarith
  have ha (i : ℕ) : cuts h n (i+1) < 0 := div_neg_of_neg_of_pos hn (by positivity)
  refine ⟨n+1,cuts h n,rfl,by simp [cuts],cut_mem hn n,hsize,?_⟩
  intro i hi
  cases i with
  | zero =>
    refine ⟨cuts h n 1,ha 0,Or.inl ⟨rfl,rfl,?_⟩⟩
    rw [cuts, Nat.sub_zero, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^n)]
    exact div_le_div₀ zero_le_one (by rw [abs_of_neg hn]; linarith [hh.1])
      (by positivity) hpow
  | succ i =>
    have he := next_cut (Nat.lt_of_succ_lt_succ hi) h
    refine ⟨cuts h n (i+1),ha i,Or.inr ⟨rfl,he,?_⟩⟩
    rw [abs_of_neg (ha i)]
    linarith [hh.1,(cut_mem hn n (i+1+1)).1]

theorem choose_budget {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ p : ℕ, Odd p ∧ (p:ℝ) ≤ B*L ∧ ∀ (m : ℕ) (K M : ℝ),
        (m:ℝ) ≤ 10 + 2*Real.log K → 2 ≤ K → K ≤ Real.exp (C*L) →
        0 ≤ M → M ≤ Real.exp (C*L) →
          (2*m*(p:ℝ)+1 ≤ B*L^2 ∧ 2 * (m:ℝ) * p * (5*(10*M)*(4/5)^p) ≤
            Real.exp (-A*L)) := by
  let D := 10 + 2*C
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨B,hB,h⟩ := PhaseTaylor.choose_order hA hD.le
  refine ⟨B + (2*D*B+1),by positivity,fun L hL => ?_⟩
  have hl : 0 < L := by linarith
  obtain ⟨p,hpo,hp,herr⟩ := h L hL
  have hB' : B ≤ B + (2*D*B+1) := le_add_of_nonneg_right (by positivity)
  refine ⟨p,hpo,hp.trans (mul_le_mul_of_nonneg_right hB' hl.le),fun m K M hm hk hk' hM hM' => ?_⟩
  have hlog := (Real.log_le_iff_le_exp (by linarith : 0 < K)).mpr hk'
  have hm' : (m:ℝ) ≤ D*L := by unfold D; linarith
  constructor
  · have hmul := mul_le_mul hm' hp (Nat.cast_nonneg _) (by positivity)
    have hlo : 1 ≤ L^2 := one_le_pow₀ hL
    linarith [show 0 ≤ B*L^2 by positivity]
  · refine herr m (10*M) hm' (by positivity) ?_
    have h10 : 10 ≤ Real.exp (10*L) := by linarith [Real.add_one_le_exp (10*L)]
    refine (mul_le_mul h10 hM' hM (by positivity)).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    unfold D
    linarith [mul_nonneg hC hl.le]

end FourierSchur.PhaseTaylorSchedule

end
end

-- Bottom Sort
section

/-! # Moving bottom-row steps to the end in Lemma D.5

Indices of rows, columns and entries start at zero. The inversion set
keeps the identities of the crossed cells fixed while labels move. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.BottomSort
open Tableaux

variable {k : ℕ} {s : Shape k}

def rowAt (P : SYT s) (i : Fin k) : ℕ := (row (P.val.symm i)).val

def last (d : ℕ) (P : SYT s) : Prop :=
  ∀ i j : Fin k, i < j → rowAt P i = d → rowAt P j = d

def count (d : ℕ) (s : Shape k) : ℕ :=
  (Finset.univ.filter (fun a : Cell s => (row a).val = d)).card

def inversions (d : ℕ) (P : SYT s) : Finset (Cell s × Cell s) :=
  Finset.univ.filter fun p => (row p.1).val = d ∧ (row p.2).val < d ∧ P.val p.1 < P.val p.2

def inv (d : ℕ) (P : SYT s) : ℕ := (inversions d P).card

def gap (d : ℕ) (P : SYT s) (i j : Fin k) : ℕ :=
  d - rowAt P j + (col (P.val.symm j)).val - (col (P.val.symm i)).val

theorem row_bound (P : SYT s) (i : Fin k) : rowAt P i < height s :=
  Finset.le_sup (f := fun z : Fin k × Fin k => z.1.val + 1) (P.val.symm i).property

theorem swap_ok (P : SYT s) {d : ℕ} {i j : Fin k}
    (h : i.val+1 = j.val) (hi : rowAt P i = d) (hj : rowAt P j < d) :
    CanSwap P i j := by
  apply (canSwap_iff P h).mpr
  intro he
  have e : rowAt P i ≤ rowAt P j := he.1
  omega

theorem col_strict (P : SYT s) {d : ℕ} {i j : Fin k}
    (h : i < j) (hi : rowAt P i = d) (hj : rowAt P j < d) :
    col (P.val.symm i) < col (P.val.symm j) := by
  by_contra! he
  have e : row (P.val.symm j) ≤ row (P.val.symm i) :=
    show rowAt P j ≤ rowAt P i by omega
  have hj' := P.property.monotone (show P.val.symm j ≤ P.val.symm i from ⟨e,he⟩)
  simp only [Equiv.apply_symm_apply] at hj'
  exact h.not_ge hj'

theorem crossing (P : SYT s) {d : ℕ} {i j : Fin k}
    (h : i.val+1 = j.val) (hi : rowAt P i = d) (hj : rowAt P j < d) :
    YoungIrrep.colVal P j - YoungIrrep.colVal P i = (gap d P i j : ℤ) ∧
      d - rowAt P j + 1 ≤ gap d P i j := by
  have hc := col_strict P (by omega : i < j) hi hj
  unfold YoungIrrep.colVal content gap
  unfold rowAt at *
  omega

theorem mem_inversions (d : ℕ) (P : SYT s) (p : Cell s × Cell s) :
    p ∈ inversions d P ↔
      (row p.1).val = d ∧ (row p.2).val < d ∧ P.val p.1 < P.val p.2 := by
  simp [inversions]

/-- A legal bottom crossing deletes exactly the pair of cells that crossed. -/
theorem erase_pair (P U : SYT s) {d : ℕ} {i j : Fin k}
    (h : i.val+1 = j.val) (hi : rowAt P i = d) (_hj : rowAt P j < d)
    (hU : U.val = P.val.trans (Equiv.swap i j)) :
    inversions d U = (inversions d P).erase (P.val.symm i,P.val.symm j) := by
  ext p
  rw [Finset.mem_erase,mem_inversions,mem_inversions]
  constructor
  · rintro ⟨hx,hy,hu⟩
    have hne : p ≠ (P.val.symm i,P.val.symm j) := by
      rintro rfl
      simp [hU] at hu
      omega
    refine ⟨hne,hx,hy,?_⟩
    by_contra! he
    have hyx : P.val p.2 ≠ P.val p.1 := by
      intro hyx
      rw [P.val.injective hyx, hx] at hy
      exact lt_irrefl _ hy
    have ha := adjacent_order h (lt_of_le_of_ne he hyx) (by
      rintro ⟨he',_⟩
      have e : p.2 = P.val.symm i := P.val.eq_symm_apply.mpr he'
      rw [e] at hy
      exact (show rowAt P i < d from hy).ne hi)
    rw [hU,Equiv.trans_apply,Equiv.trans_apply] at hu
    exact hu.not_gt ha
  · rintro ⟨hne,hx,hy,hp⟩
    refine ⟨hx,hy,?_⟩
    rw [hU,Equiv.trans_apply,Equiv.trans_apply]
    apply adjacent_order h hp
    rintro ⟨hx',hy'⟩
    exact hne (Prod.ext (P.val.eq_symm_apply.mpr hx')
      (P.val.eq_symm_apply.mpr hy'))

theorem inv_drop (P U : SYT s) {d : ℕ} {i j : Fin k}
    (h : i.val+1 = j.val) (hi : rowAt P i = d) (hj : rowAt P j < d)
    (hU : U.val = P.val.trans (Equiv.swap i j)) :
    inv d U + 1 = inv d P := by
  have he : (P.val.symm i,P.val.symm j) ∈ inversions d P := by
    rw [mem_inversions]
    refine ⟨hi,hj,?_⟩
    simp only [Equiv.apply_symm_apply]
    omega
  rw [inv,inv,erase_pair P U h hi hj hU]
  exact Finset.card_erase_add_one he

theorem step (d : ℕ) (P : SYT s) (hs : height s ≤ d+1) (h : ¬ last d P) :
    ∃ i j : Fin k, ∃ U : SYT s, i.val+1 = j.val ∧ rowAt P i = d ∧ rowAt P j < d ∧
      U.val = P.val.trans (Equiv.swap i j) ∧ inv d U < inv d P := by
  unfold last at h
  push Not at h
  obtain ⟨x,y,hxy,hx,hy⟩ := h
  let S := (Finset.Iio y).filter (fun i => rowAt P i = d)
  have hn : S.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr hxy,hx⟩⟩
  let i := S.max' hn
  obtain ⟨hiy,hi⟩ := Finset.mem_filter.mp (S.max'_mem hn)
  have hiy' : i < y := Finset.mem_Iio.mp hiy
  let j : Fin k := ⟨i.val+1,by omega⟩
  have hij : i.val+1 = j.val := rfl
  have hj : rowAt P j < d := by
    have hj' := row_bound P j
    by_contra! hge
    have hjd : rowAt P j = d := by omega
    have hjy : j < y := lt_of_le_of_ne (by omega) (fun h => hy (h ▸ hjd))
    have hle : j ≤ i := Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr hjy,hjd⟩)
    omega
  let U : SYT s := ⟨_,swap_ok P hij hi hj⟩
  refine ⟨i,j,U,hij,hi,hj,rfl,?_⟩
  exact Nat.lt_of_succ_le (inv_drop P U hij hi hj rfl).le

theorem count_positions (d : ℕ) (P : SYT s) :
    count d s = (Finset.univ.filter (fun i => rowAt P i = d)).card := by
  refine Finset.card_bij (fun a _ => P.val a) ?_ ?_ ?_
  · intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [rowAt,Equiv.symm_apply_apply]
    exact (Finset.mem_filter.mp ha).2
  · intro a _ b _ h
    exact P.val.injective h
  · intro i hi
    exact ⟨P.val.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩, P.val.apply_symm_apply i⟩

theorem count_le (d : ℕ) (P : SYT s) : count d s ≤ k := by
  rw [count_positions d P]
  simpa using (Finset.univ.filter (fun i => rowAt P i = d)).card_le_univ

theorem suffix (d : ℕ) (P : SYT s) (h : last d P) (i : Fin k) :
    rowAt P i = d ↔ k - count d s ≤ i.val := by
  rw [count_positions d P]
  let S := Finset.univ.filter (fun j => rowAt P j = d)
  change rowAt P i = d ↔ k - S.card ≤ i.val
  constructor
  · intro hi
    have he : Finset.Ici i ⊆ S := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rcases eq_or_lt_of_le (Finset.mem_Ici.mp hj) with rfl | hlt
      · exact hi
      · exact h i j hlt hi
    have hc := Finset.card_le_card he
    rw [Fin.card_Ici] at hc
    omega
  · intro hc
    by_contra hi
    have he : S ⊆ Finset.Ioi i := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      apply Finset.mem_Ioi.mpr
      rcases lt_trichotomy i j with hl|rfl|hg
      · exact hl
      · contradiction
      · exact (hi (h j i hg hj')).elim
    have hc' := Finset.card_le_card he
    rw [Fin.card_Ioi] at hc'
    omega

theorem empty (d : ℕ) (P : SYT s) (hs : height s ≤ d) :
    count d s = 0 ∧ last d P ∧ ∀ i, rowAt P i < d := by
  have he : ∀ i, rowAt P i < d := fun i => lt_of_lt_of_le (row_bound P i) hs
  refine ⟨?_,fun i _ _ h => ((he i).ne h).elim,he⟩
  rw [count_positions d P,Finset.card_eq_zero]
  exact Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => (he i).ne (Finset.mem_filter.mp hi).2)

theorem last_iff_zero (d : ℕ) (P : SYT s) (hs : height s ≤ d+1) :
    last d P ↔ inv d P = 0 := by
  constructor
  · intro h
    rw [inv,Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hx,hy,he⟩ := (mem_inversions d P p).mp hp
    have hr := h _ _ he (by simpa [rowAt] using hx)
    simp only [rowAt,Equiv.symm_apply_apply] at hr
    exact hy.ne hr
  · intro he
    by_contra h
    obtain ⟨_,_,U,_,_,_,_,hu⟩ := step d P hs h
    omega

/-- Induction on bottom-row crossings. The step transports the result
from the tableau in which the bottom entry occurs one position later. -/
theorem sort_induction (d : ℕ) (hs : height s ≤ d+1) (p : SYT s → Prop)
    (base : ∀ P, last d P → p P)
    (cross : ∀ (P U : SYT s) (i j : Fin k), i.val+1 = j.val → rowAt P i = d → rowAt P j < d →
      U.val = P.val.trans (Equiv.swap i j) → p U → p P)
    (P : SYT s) : p P := by
  by_cases h : last d P
  · exact base P h
  obtain ⟨i,j,U,hij,hi,hj,hu,hlt⟩ := step d P hs h
  exact cross P U i j hij hi hj hu (sort_induction d hs p base cross U)
termination_by inv d P

end FourierSchur.BottomSort

end
end

-- Hecke Classification
section

/-!
Lemma D.1. Classification of all simple modules over a finite product of full
matrix algebras. The column module is pulled back along an arbitrary ring
equivalence, allowing direct application to a presentation of the Hecke algebra.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
open Matrix
namespace FourierSchur.HeckeClassification
open Tableaux

variable {S : Type} (I : S → Type) [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    {A : Type*} [Ring A]

abbrev Blocks := ∀ s, Matrix (I s) (I s) ℂ

variable (E : A ≃+* Blocks I)

/-- The simple module candidate at a coordinate of the product. -/
@[instance_reducible] def coordinate (s : S) : Module A (I s → ℂ) where
  smul a x := E a s *ᵥ x
  one_smul x := by change E 1 s *ᵥ x = x; simp
  mul_smul a b x := by
    change E (a * b) s *ᵥ x = E a s *ᵥ (E b s *ᵥ x)
    simp [mulVec_mulVec]
  smul_add a x y := mulVec_add _ _ _
  smul_zero a := mulVec_zero _
  add_smul a b x := by
    change E (a + b) s *ᵥ x = E a s *ᵥ x + E b s *ᵥ x
    simp [add_mulVec]
  zero_smul x := by change E 0 s *ᵥ x = 0; simp

theorem coordinate_action (s : S) (a : A) (x : I s → ℂ) :
    letI := coordinate I E s
    a • x = E a s *ᵥ x := rfl

/-- A vector placed in a single column of the regular module. -/
def place (s : S) (j : I s) (x : I s → ℂ) : Blocks I :=
  Pi.single s (Matrix.of fun a b => if b = j then x a else 0)

theorem place_mul (s : S) (j : I s) (x : I s → ℂ) (M : Blocks I) :
    place I s j (M s *ᵥ x) = M * place I s j x := by
  funext t
  by_cases ht : t = s
  · subst t
    ext a b
    by_cases hb : b = j <;> simp [place, hb, Matrix.mul_apply, mulVec_apply_eq_sum]
  · simp [place, Pi.single_eq_of_ne ht]

def column (s : S) (j : I s) :
    letI := coordinate I E s
    (I s → ℂ) →ₗ[A] A :=
  let := coordinate I E s
  { toFun x := E.symm (place I s j x)
    map_add' := by
      intro x y
      rw [← map_add]
      apply congrArg E.symm
      funext t
      by_cases ht : t = s
      · subst t
        ext a b
        by_cases hb : b = j <;> simp [place, hb]
      · simp [place, Pi.single_eq_of_ne ht]
    map_smul' := by
      intro a x
      change E.symm (place I s j (E a s *ᵥ x)) = a * E.symm (place I s j x)
      rw [place_mul, map_mul, E.symm_apply_apply] }

theorem simple (s : S) [Nonempty (I s)] :
    letI := coordinate I E s
    IsSimpleModule A (I s → ℂ) := by
  let := coordinate I E s
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨inferInstance, ?_⟩
  intro x hx y
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  change x j ≠ 0 at hj
  let z := fun i => y i / x j
  refine ⟨E.symm (place I s j z), ?_⟩
  change E (E.symm (place I s j z)) s *ᵥ x = y
  rw [E.apply_symm_apply]
  funext i
  simp [place, mulVec_apply_eq_sum, z, hj]

/-- Decompose the unit into diagonal matrix units, including the block label. -/
theorem unit_decomposition [Fintype S] :
    (∑ s, ∑ j : I s, place I s j (Pi.single j 1)) = 1 := by
  funext t
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
  · ext a b
    rw [Finset.sum_apply, Matrix.sum_apply]
    simp [place, Pi.single_apply, Matrix.one_apply]
  · intro s _ hs
    rw [Finset.sum_apply]
    simp [place, Pi.single_eq_of_ne (Ne.symm hs)]

variable (V : Type*) [AddCommGroup V] [Module A V]

def HasType (s : S) : Prop :=
  let := coordinate I E s
  Nonempty ((I s → ℂ) ≃ₗ[A] V)

/-- This central idempotent acts as the scalar 1 on its own coordinate,
and as zero on all other coordinates. -/
theorem projector (s t : S) (hs : HasType I E V s) (v : V) :
    E.symm (Pi.single t 1) • v = if s = t then v else 0 := by
  let := coordinate I E s
  obtain ⟨f⟩ := hs
  obtain ⟨x,rfl⟩ := f.surjective v
  rw [← f.map_smul]
  change f (E (E.symm (Pi.single t 1)) s *ᵥ x) = _
  rw [E.apply_symm_apply]
  by_cases h : s = t
  · subst t
    simp
  · simp [h]

theorem unique [Nontrivial V] (s t : S) (hs : HasType I E V s) (ht : HasType I E V t) :
    s = t := by
  by_contra h
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have e := (projector I E V s t hs v).symm.trans (projector I E V t t ht v)
  simp [h, Ne.symm hv] at e

theorem classification [Fintype S] [∀ s, Nonempty (I s)] [IsSimpleModule A V] :
    ∃! s, HasType I E V s := by
  let := IsSimpleModule.nontrivial A V
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have hex : ∃ s, ∃ j : I s, E.symm (place I s j (Pi.single j 1)) • v ≠ 0 := by
    by_contra! h
    have e := congrArg (fun x => E.symm x • v) (unit_decomposition I)
    simp [map_sum, Finset.sum_smul, h, Ne.symm hv] at e
  obtain ⟨s,j,hj⟩ := hex
  let := coordinate I E s
  let : IsSimpleModule A (I s → ℂ) := simple I E s
  let f := (LinearMap.toSpanSingleton A V v).comp (column I E s j)
  have hn : f ≠ 0 := by
    intro h
    apply hj
    exact DFunLike.congr_fun h (Pi.single j 1)
  have hs : HasType I E V s :=
    ⟨LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hn)⟩
  exact ⟨s,hs,fun t ht => unique I E V t s ht hs⟩

theorem inequivalent (s t : S) [Nonempty (I t)] (h : s ≠ t) :
    letI := coordinate I E t
    ¬ HasType I E (I t → ℂ) s := by
  let := coordinate I E t
  intro hs
  exact h (unique I E (I t → ℂ) s t hs ⟨LinearEquiv.refl _ _⟩)

section Hecke
variable {k : ℕ} (e : A ≃+* (∀ s : Shape k, Matrix (SYT s) (SYT s) ℂ))

theorem hecke_simple (s : Shape k) :
    letI := coordinate SYT e s
    IsSimpleModule A (SYT s → ℂ) := by
  let := YoungIrrep.nonempty_syt s
  exact simple SYT e s

theorem hecke_inequivalent (s t : Shape k) (h : s ≠ t) :
    letI := coordinate SYT e t
    ¬ HasType SYT e (SYT t → ℂ) s := by
  let := YoungIrrep.nonempty_syt t
  exact inequivalent SYT e s t h

theorem hecke_classification [IsSimpleModule A V] : ∃! s, HasType SYT e V s := by
  let : ∀ s : Shape k, Nonempty (SYT s) := YoungIrrep.nonempty_syt
  exact classification SYT e V

end Hecke
end FourierSchur.HeckeClassification

end
end
