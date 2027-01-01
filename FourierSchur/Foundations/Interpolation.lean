import Mathlib.Data.Nat.Find
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Rat.Lemmas

-- Interpolation
section

/-! Appendix C. Exact interpolation, marginalization and the local elimination equations.
The set of still unobserved sites need not be a suffix. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Interpolation

open Matrix Finset Polynomial

variable {m : ℕ}

abbrev Nodes (m : ℕ) := Fin m → ℝ
abbrev Bits (m : ℕ) := Fin m → Bool

/-- Vandermonde product. -/
def delta (x : Nodes m) : ℝ := ∏ i, ∏ j ∈ Ioi i, (x j - x i)

/-- Product omitting node j. -/
def omitProd (x : Nodes m) (u : ℝ) (j : Fin m) : ℝ :=
  ∏ k ∈ univ.erase j, (u - x k)

def den (x : Nodes m) (i : Fin m) : ℝ := omitProd x (x i) i

def row (x : Nodes m) (i : Fin m) (s : ℝ) (j : Fin m) : ℝ :=
  omitProd x (x i + s) j / den x i

def residue (x : Nodes m) (i : Fin m) (s : ℝ) : ℝ :=
  s * ∏ k ∈ univ.erase i, (1 + s / (x i - x k))

theorem den_ne {x : Nodes m} (hx : Function.Injective x) (i : Fin m) :
    den x i ≠ 0 := by
  unfold den omitProd
  apply prod_ne_zero_iff.mpr
  intro k hk
  exact sub_ne_zero.mpr (hx.ne (mem_erase.mp hk).1.symm)

/-- The reciprocal-kernel form of (C.2). -/
theorem row_eq_residue {x : Nodes m} (hx : Function.Injective x)
    (i j : Fin m) (s : ℝ) (hn : x i + s ≠ x j) :
    row x i s j = residue x i s / (x i + s - x j) := by
  have h : (∏ k ∈ univ.erase i, (1 + s / (x i - x k))) =
      omitProd x (x i + s) i / den x i := by
    unfold den omitProd
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro k hk
    have hki := sub_ne_zero.mpr (hx.ne (mem_erase.mp hk).1.symm)
    field_simp
    ring
  have ht : omitProd x (x i + s) j * (x i + s - x j) = omitProd x (x i + s) i * s := by
    unfold omitProd
    rw [prod_erase_mul _ (fun k => x i + s - x k) (mem_univ j)]
    simpa using (prod_erase_mul univ (fun k => x i + s - x k) (mem_univ i)).symm
  unfold row residue
  rw [h, eq_div_iff (sub_ne_zero.mpr hn), div_mul_eq_mul_div, ht]
  ring

/-- Interpolation x → y, conjugated by the diagonal of d. -/
def transfer (d x y : Nodes m) : Matrix (Fin m) (Fin m) ℝ :=
  of fun i j => (d i)⁻¹ * (d j * (omitProd x (y i) j / den x j))

def monomials (d x : Nodes m) : Matrix (Fin m) (Fin m) ℝ :=
  diagonal (fun i => (d i)⁻¹) * vandermonde x

theorem interpolate_pow {x : Nodes m} (hx : Function.Injective x) (u : ℝ) (l : Fin m) :
    ∑ j, (omitProd x u j / den x j) * x j ^ (l : ℕ) = u ^ (l : ℕ) := by
  have he : (X ^ (l : ℕ) : ℝ[X]).degree < (univ : Finset (Fin m)).card := by
    simp
  have h := congrArg (Polynomial.eval u) (Lagrange.eq_interpolate (hx.injOn) he)
  simp only [eval_pow, eval_X, Lagrange.interpolate_apply, eval_finsetSum,
    eval_mul, eval_C, Lagrange.basis, eval_prod, Lagrange.basisDivisor, eval_sub] at h
  rw [h]
  apply sum_congr rfl
  intro j _
  unfold den omitProd
  rw [prod_mul_distrib, prod_inv_distrib]
  ring

theorem transfer_action {d x : Nodes m} (hd : ∀ i, d i ≠ 0)
    (hx : Function.Injective x) (y : Nodes m) :
    transfer d x y * monomials d x = monomials d y := by
  ext i l
  unfold monomials
  rw [mul_apply, diagonal_mul, vandermonde_apply, ← interpolate_pow hx (y i) l, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [diagonal_mul, vandermonde_apply]
  simp only [transfer, of_apply]
  have hn := hd j
  field_simp

theorem monomials_unit {d x : Nodes m} (hd : ∀ i, d i ≠ 0)
    (hx : Function.Injective x) : IsUnit (monomials d x).det := by
  rw [monomials, det_mul, det_diagonal, isUnit_iff_ne_zero]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hd i))
    (det_vandermonde_ne_zero_iff.mpr hx)

theorem transfer_det {d x : Nodes m} (hd : ∀ i, d i ≠ 0)
    (hx : Function.Injective x) (y : Nodes m) :
    (transfer d x y).det = delta y / delta x := by
  have h := congrArg Matrix.det (transfer_action hd hx y)
  simp only [monomials, det_mul, det_diagonal, det_vandermonde] at h
  have hn : delta x ≠ 0 := by
    rw [delta, ← det_vandermonde]
    exact det_vandermonde_ne_zero_iff.mpr hx
  rw [eq_div_iff hn]
  apply mul_left_cancel₀ (show (∏ i, (d i)⁻¹) ≠ 0 from
    prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hd i))
  rw [mul_left_comm]
  exact h

/-- Explicit inverse, including arbitrary zero shifts, used in the principal minors. -/
theorem transfer_inverse {d x y : Nodes m} (hd : ∀ i, d i ≠ 0)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    (transfer d x y)⁻¹ = transfer d y x := by
  apply inv_eq_left_inv
  have h := monomials_unit hd hx
  rw [← mul_nonsing_inv_cancel_right _ (transfer d y x * transfer d x y) h,
    Matrix.mul_assoc (transfer d y x), transfer_action hd hx, transfer_action hd hy,
    mul_nonsing_inv _ h]

def signed (a : ℝ) (b : Bool) : ℝ := if b then a else -a

def centered (x : Nodes m) (a : ℝ) (z : Bits m) : Nodes m :=
  fun i => x i + signed a (z i)

/-- C.2. Bit 1 translates the original coordinate by 2a. -/
def law (x : Nodes m) (a : ℝ) (z : Bits m) : ℝ :=
  delta (fun i => x i + (if z i then 2 * a else 0)) / delta x / 2 ^ m

/-- Free sites U still have averaged interpolation rows. -/
def A (x : Nodes m) (a : ℝ) (p : Bits m) (U : Finset (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  of fun i => if i ∈ U then ((2 : ℝ)⁻¹ • (row x i (-a) + row x i a))
    else row x i (signed a (p i))

def compatible (p : Bits m) (U : Finset (Fin m)) : Finset (Bits m) := by
  classical
  exact univ.filter fun z => ∀ i, i ∉ U → z i = p i

def mass (x : Nodes m) (a : ℝ) (p : Bits m) (U : Finset (Fin m)) : ℝ :=
  ∑ z ∈ compatible p U, law x a z

theorem delta_pos {x : Nodes m} (hx : StrictMono x) : 0 < delta x := by
  exact prod_pos fun _ _ => prod_pos fun _ h => sub_pos.mpr (hx (mem_Ioi.mp h))

theorem centered_eq (x : Nodes m) (a : ℝ) (p : Bits m) :
    delta (centered x a p) = delta (fun i => x i + (if p i then 2 * a else 0)) := by
  have h : centered x a p = fun i => (x i + (if p i then 2 * a else 0)) - a := by
    funext i
    simp only [centered, signed]
    cases p i <;> simp <;> ring
  rw [h, delta, delta, ← det_vandermonde, ← det_vandermonde, det_vandermonde_sub]

theorem A_empty {x : Nodes m} (hx : Function.Injective x) (a : ℝ) (p : Bits m) :
    A x a p ∅ = transfer (den x) x (centered x a p) := by
  ext i j
  simp only [A, of_apply, notMem_empty, if_false, row, transfer, centered]
  have hn := den_ne hx j
  field_simp

theorem A_observe (x : Nodes m) (a : ℝ) (p : Bits m) {U : Finset (Fin m)}
    {i : Fin m} (hi : i ∉ U) (b : Bool) :
    A x a (Function.update p i b) U =
      (A x a p (insert i U)).updateRow i (row x i (signed a b)) := by
  ext k j
  by_cases hki : k = i
  · subst k
    rw [updateRow_self]
    simp [A, hi]
  · rw [updateRow_ne hki]
    simp [A, hki]

theorem A_split (x : Nodes m) (a : ℝ) (p : Bits m) {U : Finset (Fin m)}
    {i : Fin m} (hi : i ∉ U) :
    (A x a p (insert i U)).det =
      ((A x a (Function.update p i false) U).det +
       (A x a (Function.update p i true) U).det) / 2 := by
  rw [A_observe x a p hi, A_observe x a p hi]
  have h : A x a p (insert i U) i = (2 : ℝ)⁻¹ • (row x i (-a) + row x i a) := by
    funext j; simp [A, mul_add]
  rw [← updateRow_eq_self (A x a p (insert i U)) i, h,
    det_updateRow_smul, det_updateRow_add]
  simp [signed, updateRow_idem]
  ring

theorem compatible_split (p : Bits m) {U : Finset (Fin m)}
    {i : Fin m} (hi : i ∉ U) (b : Bool) :
    compatible (Function.update p i b) U =
      (compatible p (insert i U)).filter (fun z => z i = b) := by
  ext z
  simp only [compatible, mem_filter, mem_univ, true_and, mem_insert]
  constructor
  · intro h
    refine ⟨fun k hk => ?_, by simpa using h i hi⟩
    have hki : k ≠ i := fun e => hk (.inl e)
    simpa [hki] using h k (fun he => hk (.inr he))
  · rintro ⟨h, hb⟩ k hk
    by_cases hki : k = i
    · subst k; simp [hb]
    · simpa [hki] using h k (not_or.mpr ⟨hki,hk⟩)

theorem mass_split (x : Nodes m) (a : ℝ) (p : Bits m) {U : Finset (Fin m)}
    {i : Fin m} (hi : i ∉ U) :
    mass x a p (insert i U) =
      mass x a (Function.update p i false) U + mass x a (Function.update p i true) U := by
  unfold mass
  rw [compatible_split p hi, compatible_split p hi]
  simpa using (sum_filter_add_sum_filter_not (compatible p (insert i U))
    (fun z => z i = false) (law x a)).symm

/-- The first identity of (C.3), in the equivalent form 2^m Q(p) = 2^|U| det A. -/
theorem prefix_law {x : Nodes m} (hx : Function.Injective x)
    (a : ℝ) (p : Bits m) (U : Finset (Fin m)) :
    mass x a p U = 2 ^ U.card * (A x a p U).det / 2 ^ m := by
  induction U using Finset.induction_on generalizing p with
  | empty =>
    have h : compatible p ∅ = {p} := by
      ext z
      simp [compatible, funext_iff]
    rw [mass, h, sum_singleton, law, A_empty hx, transfer_det (den_ne hx) hx, centered_eq]
    simp
  | @insert i U hi ih =>
    rw [mass_split x a p hi, ih, ih, card_insert_of_notMem hi, pow_succ, A_split x a p hi]
    ring

theorem A_pos {x : Nodes m} (hx : ∀ i j, i < j → x i + 1 ≤ x j)
    {a : ℝ} (ha : 0 ≤ a) (ht : 2*a < 1) (p : Bits m) (U : Finset (Fin m)) :
    0 < (A x a p U).det := by
  induction U using Finset.induction_on generalizing p with
  | empty =>
    have hmx : StrictMono x := fun i j hij => by linarith [hx i j hij]
    have hy : StrictMono (centered x a p) := by
      intro i j hij
      simp only [centered, signed]
      split <;> split <;> linarith [hx i j hij]
    rw [A_empty hmx.injective, transfer_det (den_ne hmx.injective) hmx.injective]
    exact div_pos (delta_pos hy) (delta_pos hmx)
  | @insert i U hi ih =>
    rw [A_split x a p hi]
    exact div_pos (add_pos (ih _) (ih _)) (by norm_num)

/-- The second identity of (C.3). The row vector times the inverse is the requested
row of E A⁻¹. The probability is computed before observing p i. -/
theorem conditional_zero {x : Nodes m} (hx : ∀ i j, i < j → x i + 1 ≤ x j)
    {a : ℝ} (ha : 0 ≤ a) (ht : 2*a < 1) (p : Bits m) {U : Finset (Fin m)}
    {i : Fin m} (hi : i ∉ U) :
    mass x a (Function.update p i false) U / mass x a p (insert i U) =
      (row x i (-a) ᵥ* (A x a p (insert i U))⁻¹) i / 2 := by
  have hmx : StrictMono x := fun k j hkj => by linarith [hx k j hkj]
  have h := (A_pos hx ha ht p (insert i U)).ne'
  have he := congrFun (det_smul_inv_vecMul_eq_cramer_transpose
    (A x a p (insert i U)) (row x i (-a)) (isUnit_iff_ne_zero.mpr h)) i
  rw [cramer_transpose_apply, Pi.smul_apply, smul_eq_mul] at he
  rw [prefix_law hmx.injective, prefix_law hmx.injective, A_observe x a p hi,
    card_insert_of_notMem hi, pow_succ, show signed a false = -a by rfl, ← he]
  field_simp

section Geometric

/-- A nonsingleton dyadic interval with right separation w and integer target gaps
satisfies the half-ratio condition. A singleton has ratio zero. -/
theorem interval_ratio {d w u : ℝ} (hd : 1 / 2 ≤ d) (hu : 0 ≤ u)
    (hw : u ≤ w - 1) (hs : w = 1 ∨ 2*w - 1/2 ≤ d) :
    0 ≤ u / d ∧ u / d ≤ 1 / 2 := by
  have hp : 0 < d := by linarith
  exact ⟨div_nonneg hu hp.le, (div_le_iff₀ hp).mpr (by cases hs <;> linarith)⟩

/-- C.4 reciprocal-kernel truncation estimate after degree l. -/
theorem reciprocal_tail {r d : ℝ} (hr : 0 ≤ r) (h : r ≤ 1 / 2) (hd : 1 / 2 ≤ d) (l : ℕ) :
    |1 / (d * (1-r)) - (∑ k ∈ range (l+1), r^k) / d| ≤ 2 * (1/2)^l := by
  have hp : 0 < d := by linarith
  have hrp : 0 < 1-r := by linarith
  have he : 1 / (d * (1-r)) - (∑ k ∈ range (l+1), r^k) / d =
      r^(l+1) / (d * (1-r)) := by
    field_simp
    linear_combination -(geom_sum_mul_neg r (l+1))
  rw [he, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have hb : 1/4 ≤ d * (1-r) := by
    nlinarith [mul_le_mul hd (show (1:ℝ)/2 ≤ 1-r by linarith) (by norm_num) hp.le]
  calc
    _ ≤ (1/2:ℝ)^(l+1) := pow_le_pow_left₀ hr h _
    _ = 2 * (1/2:ℝ)^l * (1/4) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

/-- C.4 logarithmic truncation estimate after degree l. -/
theorem logarithm_tail {r d : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2) (hd : 0 < d) (l : ℕ) :
    |Real.log (d * (1-r)) - (Real.log d -
      ∑ k ∈ range l, r^(k+1) / (k+1))| ≤ (1/2)^l := by
  have hp : 0 < 1-r := by linarith
  have he := Real.abs_log_sub_add_sum_range_le
    (show |r| < 1 by rw [abs_of_nonneg hr]; linarith) l
  rw [abs_of_nonneg hr] at he
  rw [Real.log_mul hd.ne' hp.ne', show ∀ b c : ℝ, Real.log d + b - (Real.log d - c) = c + b from fun _ _ => by ring]
  apply he.trans
  rw [div_le_iff₀ hp]
  calc
    _ ≤ (1/2:ℝ)^(l+1) := pow_le_pow_left₀ hr h _
    _ = (1/2:ℝ)^l * (1/2) := pow_succ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem degree_choice (L : ℕ) : (1/2:ℝ)^(100*L) = 1 / ((2:ℝ)^L)^100 := by
  rw [← pow_mul, Nat.mul_comm, div_pow, one_pow]

end Geometric

section Elimination

/-! Block equations for Algorithm C.1. We work in a ring of blocks, so the order of all
factors matters. The centre column of the inverse has right sides 0, 1, 0. -/

variable {R : Type*} [Ring R]

/-- Eliminate one site after its more distant neighbour has already been eliminated.
F is the previous correction, and B (D-F)⁻¹ C is the new one. -/
theorem eliminate_site (D F B C X Y : R) [Invertible (D - F)]
    (h : D * X - F * X + C * Y = 0) :
    B * X = -(B * ⅟(D - F) * C) * Y := by
  rw [← sub_mul] at h
  have he := congrArg (fun t => ⅟(D - F) * t) (eq_neg_of_add_eq_zero_left h)
  simp only [← mul_assoc, invOf_mul_self, one_mul, mul_neg] at he
  simp only [he, mul_neg, neg_mul, mul_assoc]

/-- The two inward sweeps recover the diagonal block of the inverse. -/
theorem recover_diagonal (D F G B C X Y Z : R) [Invertible (D - F - G)]
    (hl : B * X = -F * Y) (hr : C * Z = -G * Y)
    (hc : B * X + D * Y + C * Z = 1) :
    Y = ⅟(D - F - G) := by
  rw [hl, hr, neg_mul, neg_mul, add_comm (-(F * Y)), ← sub_eq_add_neg,
    ← sub_eq_add_neg, ← sub_mul, ← sub_mul] at hc
  have h := congrArg (fun t => ⅟(D - F - G) * t) hc
  simpa only [← mul_assoc, invOf_mul_self, one_mul, mul_one] using h

/-- Rounding a received correction is exactly a perturbation of the local diagonal. -/
theorem corrections_perturb_diagonal (D F G e f : R) :
    D - (F + e) - (G + f) = D - (e + f) - F - G := by
  abel

end Elimination

section Conditioning

/-- Integer spacing is used only through these inequalities. -/
structure Geometry (x : Nodes m) (N : ℝ) : Prop where
  big : 2 ≤ N
  spaced : ∀ i j, i < j → x i + 1 ≤ x j
  span : ∀ i j, 2 * |x i - x j| + 1 ≤ N

variable {x : Nodes m} {N : ℝ}

theorem geometry_of_integer {n : ℕ} {v : Fin m → ℤ}
    (hv : StrictMono v) (hb : ∀ i, -(n : ℤ) ≤ v i ∧ v i ≤ n)
    (hn : 1 ≤ n) (hN : 32 * (n : ℝ) ≤ N) :
    Geometry (fun i => (v i : ℝ)) N := by
  have ht : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨by linarith, fun i j hij => ?_, fun i j => ?_⟩
  · exact_mod_cast (show v i + 1 ≤ v j from hv hij)
  · have h₁ : -(n : ℝ) ≤ v i := by exact_mod_cast (hb i).1
    have h₂ : -(n : ℝ) ≤ v j := by exact_mod_cast (hb j).1
    have h₃ : (v i : ℝ) ≤ n := by exact_mod_cast (hb i).2
    have h₄ : (v j : ℝ) ≤ n := by exact_mod_cast (hb j).2
    rcases le_total 0 ((v i : ℝ) - v j) with h|h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith

theorem Geometry.mono (gx : Geometry x N) : StrictMono x :=
  fun i j hij => by linarith [gx.spaced i j hij]

theorem Geometry.dist (gx : Geometry x N) {i j : Fin m} (h : i ≠ j) :
    1 ≤ |x i - x j| := by
  rcases lt_or_gt_of_ne h with h|h
  · linarith [gx.spaced i j h, neg_le_abs (x i - x j)]
  · linarith [gx.spaced j i h, le_abs_self (x i - x j)]

/-- Ordered, but not necessarily integral, distances telescope independently
to the left and the right. -/
theorem telescope (S : Finset (Fin m)) (t f : Nodes m) {c B : ℝ}
    (hc : 0 < c) (hb : c ≤ B)
    (hh : ∀ k ∈ S, c ≤ t k ∧ t k + 1 ≤ B)
    (hs : ∀ k ∈ S, ∀ l ∈ S, k ≠ l → t k + 1 ≤ t l ∨ t l + 1 ≤ t k)
    (hf : ∀ k ∈ S, 0 ≤ f k ∧ f k * t k ≤ t k + 1) :
    ∏ k ∈ S, f k ≤ B / c := by
  induction S using Finset.strongInductionOn generalizing B with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h, prod_empty]; exact (one_le_div hc).mpr hb
    obtain ⟨i, hi, hmax⟩ := S.exists_max_image t h
    have hi' : c ≤ t i := (hh i hi).1
    have htail : ∏ k ∈ S.erase i, f k ≤ t i / c := by
      apply ih _ (erase_ssubset hi) hi'
      · intro k hk
        obtain ⟨hki, hk'⟩ := mem_erase.mp hk
        refine ⟨(hh k hk').1, ?_⟩
        rcases hs k hk' i hi hki with h|h
        · exact h
        · linarith [hmax k hk']
      · exact fun k hk l hl => hs k (mem_erase.mp hk).2 l (mem_erase.mp hl).2
      · exact fun k hk => hf k (mem_erase.mp hk).2
    rw [← mul_prod_erase S f hi]
    apply (mul_le_mul_of_nonneg_left htail (hf i hi).1).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((hf i hi).2.trans (hh i hi).2) hc.le

theorem two_sided_product (gx : Geometry x N) (i : Fin m) (f : Nodes m) {c B : ℝ}
    (hc : 0 < c) (hb : c ≤ B)
    (hh : ∀ k, k ≠ i → |x i - x k| + c ≤ B)
    (hf : ∀ k, k ≠ i → 0 ≤ f k ∧
      f k * (|x i - x k| - 1 + c) ≤ |x i - x k| - 1 + c + 1) :
    ∏ k ∈ univ.erase i, f k ≤ (B / c)^2 := by
  let S := univ.erase i
  let t := fun k => |x i - x k| - 1 + c
  have ht : ∀ k ∈ S, c ≤ t k ∧ t k + 1 ≤ B := by
    intro k hk
    have he := (mem_erase.mp hk).1
    dsimp [t]
    constructor <;> linarith [hh k he, gx.dist (Ne.symm he)]
  have hft : ∀ k ∈ S, 0 ≤ f k ∧ f k * t k ≤ t k + 1 := fun k hk =>
    hf k (mem_erase.mp hk).1
  rw [← prod_filter_mul_prod_filter_not S (fun k => k < i), sq]
  have hl : ∏ k ∈ S.filter (fun k => k < i), f k ≤ B / c := by
    apply telescope _ t f hc hb (fun k hk => ht k (mem_filter.mp hk).1) _
      (fun k hk => hft k (mem_filter.mp hk).1)
    intro k hk l hℓ hne
    dsimp [t]
    rw [abs_of_nonneg (sub_nonneg.mpr (gx.mono (mem_filter.mp hk).2).le),
      abs_of_nonneg (sub_nonneg.mpr (gx.mono (mem_filter.mp hℓ).2).le)]
    rcases lt_or_gt_of_ne hne with h|h
    · right; linarith [gx.spaced k l h]
    · left; linarith [gx.spaced l k h]
  have hr : ∏ k ∈ S.filter (fun k => ¬ k < i), f k ≤ B / c := by
    apply telescope _ t f hc hb (fun k hk => ht k (mem_filter.mp hk).1) _
      (fun k hk => hft k (mem_filter.mp hk).1)
    intro k hk l hℓ hne
    dsimp [t]
    rw [abs_of_nonpos (sub_nonpos.mpr (gx.mono.monotone (le_of_not_gt (mem_filter.mp hk).2))),
      abs_of_nonpos (sub_nonpos.mpr (gx.mono.monotone (le_of_not_gt (mem_filter.mp hℓ).2)))]
    rcases lt_or_gt_of_ne hne with h|h
    · left; linarith [gx.spaced k l h]
    · right; linarith [gx.spaced l k h]
  exact mul_le_mul hl hr (prod_nonneg fun k hk => (hft k (mem_filter.mp hk).1).1)
    (div_nonneg (hc.le.trans hb) hc.le)

/-- Conditioning of the first product in the completed inverse. -/
theorem denominator_ratio (gx : Geometry x N) {y : Nodes m} {ξ : ℝ}
    (hξ : 0 < ξ) (h1 : ξ ≤ 1)
    (hs : ∀ k, |y k - x k| ≤ (1 - ξ)/2) (i : Fin m) :
    |den x i / den y i| ≤ (N/ξ)^2 := by
  rw [abs_div, den, den, omitProd, omitProd, abs_prod, abs_prod, ← prod_div_distrib]
  apply two_sided_product gx i _ hξ (by linarith [gx.big])
  · intro k _
    linarith [gx.span i k, gx.big]
  intro k hki
  have hb : |x i - x k| - 1 + ξ ≤ |y i - y k| := by
    have hi := abs_le.mp (hs i)
    have hk := abs_le.mp (hs k)
    rcases le_total 0 (x i - x k) with h|h
    · rw [abs_of_nonneg h]; linarith [le_abs_self (y i - y k)]
    · rw [abs_of_nonpos h]; linarith [neg_le_abs (y i - y k)]
  have ht : 0 < |y i - y k| := by linarith [gx.dist hki.symm]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ |x i - x k| / |y i - y k| * |y i - y k| :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = |x i - x k| := div_mul_cancel₀ _ ht.ne'
    _ ≤ _ := by linarith

theorem omitted_le {u : Nodes m} (i j : Fin m) (h : |u j| ≤ |u i|) :
    (∏ k ∈ univ.erase i, |u k|) ≤ ∏ k ∈ univ.erase j, |u k| := by
  by_cases he : i = j
  · subst i; exact le_rfl
  rw [← prod_erase_mul _ _ (show j ∈ univ.erase i from mem_erase.mpr ⟨(Ne.symm he), mem_univ _⟩),
    ← prod_erase_mul (univ.erase j) _ (show i ∈ univ.erase j from mem_erase.mpr ⟨he,mem_univ _⟩),
    erase_right_comm]
  exact mul_le_mul_of_nonneg_left h (prod_nonneg fun _ _ => abs_nonneg _)

/-- Control both E and the second product in the inverse formula. Squaring the
ratio lets us telescope directly and avoid an exponential/harmonic estimate. -/
theorem cross_ratio (gx : Geometry x N) {u : Nodes m} (i j : Fin m)
    (hu : ∀ k, |u k - (x j - x k)| ≤ 1/2) :
    |(∏ k ∈ univ.erase i, u k) / den x j| ≤ N := by
  have hh : |u j| ≤ |u i| := by
    by_cases he : i = j
    · subst i; exact le_rfl
    have hj : |u j| ≤ 1/2 := by simpa using hu j
    have h := abs_le.mp (hu i)
    have hi := gx.dist (Ne.symm he)
    rcases le_total 0 (x j - x i) with h'|h'
    · rw [abs_of_nonneg h'] at hi; linarith [le_abs_self (u i)]
    · rw [abs_of_nonpos h'] at hi; linarith [neg_le_abs (u i)]
  rw [abs_div, den, omitProd, abs_prod, abs_prod]
  apply (div_le_div_of_nonneg_right (omitted_le i j hh)
    (prod_nonneg fun _ _ => abs_nonneg _)).trans
  rw [← prod_div_distrib]
  have hs : (∏ k ∈ univ.erase j, |u k| / |x j - x k|)^2 ≤ (N/2 / (1/2))^2 := by
    rw [← prod_pow]
    apply two_sided_product gx j _ (by norm_num) (by linarith [gx.big])
    · intro k _
      linarith [gx.span j k]
    intro k hkj
    have hd := gx.dist hkj.symm
    have hp : 0 < |x j - x k| := by linarith
    have hk : |u k| ≤ |x j - x k| + 1/2 := by
      rw [abs_le]
      have h := abs_le.mp (hu k)
      constructor <;> linarith [le_abs_self (x j - x k), neg_le_abs (x j - x k)]
    refine ⟨sq_nonneg _, ?_⟩
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hk 2)
      (show 0 ≤ |x j - x k| - 1 + 1/2 by linarith)
    nlinarith
  rw [show N/2 / (1/2) = N by ring] at hs
  nlinarith [gx.big]

theorem row_bound (gx : Geometry x N) (i j : Fin m) {s : ℝ} (hs : |s| ≤ 1/2) :
    |row x i s j| ≤ N := by
  apply cross_ratio gx j i (u := fun k => x i + s - x k)
  intro k
  simpa only [show x i + s - x k - (x i - x k) = s by ring] using hs

/-- Preserve the determinant factor in the upper bound so that we can use multi-affinity. -/
def Controlled (M : Matrix (Fin m) (Fin m) ℝ) (K : ℝ) : Prop :=
  0 < M.det ∧ ∀ i j, |M.adjugate i j| ≤ K * M.det

theorem controlled_iff {M : Matrix (Fin m) (Fin m) ℝ} {K : ℝ} :
    Controlled M K ↔ 0 < M.det ∧ ∀ i j, |M⁻¹ i j| ≤ K := by
  unfold Controlled
  apply and_congr_right
  intro h
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, abs_mul,
    abs_inv, abs_of_pos h, ← div_eq_inv_mul, div_le_iff₀ h]

theorem controlled_average (M : Matrix (Fin m) (Fin m) ℝ) (k : Fin m)
    (u v : Nodes m) {K : ℝ} (hu : Controlled (M.updateRow k u) K)
    (hv : Controlled (M.updateRow k v) K) :
    Controlled (M.updateRow k ((2 : ℝ)⁻¹ • (u + v))) K := by
  have hd : (M.updateRow k ((2 : ℝ)⁻¹ • (u + v))).det =
      ((M.updateRow k u).det + (M.updateRow k v).det)/2 := by
    rw [det_updateRow_smul, det_updateRow_add]; ring
  refine ⟨by rw [hd]; exact div_pos (add_pos hu.1 hv.1) (by norm_num), ?_⟩
  intro i j
  have he : (M.updateRow k ((2 : ℝ)⁻¹ • (u + v))).adjugate i j =
      ((M.updateRow k u).adjugate i j + (M.updateRow k v).adjugate i j)/2 := by
    simp only [adjugate_apply]
    by_cases h : k = j
    · subst j; rw [updateRow_idem, updateRow_idem, updateRow_idem]; ring
    · rw [updateRow_comm M h, updateRow_comm M h, updateRow_comm M h,
        det_updateRow_smul, det_updateRow_add]; ring
  rw [hd, he, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  linarith [abs_add_le ((M.updateRow k u).adjugate i j) ((M.updateRow k v).adjugate i j),
    hu.2 i j, hv.2 i j]

theorem completed_controlled (gx : Geometry x N) {ξ : ℝ} (hξ : 0 < ξ) (h1 : ξ ≤ 1)
    {s : Nodes m} (hs : ∀ i, |s i| ≤ (1-ξ)/2) :
    Controlled (of fun i => row x i (s i)) ((N / ξ)^2 * N) := by
  let y := fun i => x i + s i
  have hy : StrictMono y := by
    intro i j hij
    dsimp [y]
    linarith [gx.spaced i j hij, (abs_le.mp (hs i)).2, (abs_le.mp (hs j)).1]
  have he : (of fun i => row x i (s i)) = transfer (den x) x y := by
    ext i j
    simp only [of_apply, row, transfer, y]
    have hn := den_ne gx.mono.injective j
    field_simp
  rw [he, controlled_iff, transfer_det (den_ne gx.mono.injective) gx.mono.injective,
    transfer_inverse (den_ne gx.mono.injective) gx.mono.injective hy.injective]
  refine ⟨div_pos (delta_pos hy) (delta_pos gx.mono), ?_⟩
  intro j i
  have hden := denominator_ratio gx (y := y) hξ h1 (fun k => by simpa [y] using hs k) i
  have hcross : |omitProd y (x j) i / den x j| ≤ N := by
    apply cross_ratio gx i j (u := fun k => x j - y k)
    intro k
    dsimp [y]
    rw [show x j - (x k + s k) - (x j - x k) = -s k by ring, abs_neg]
    linarith [hs k]
  simp only [transfer, of_apply]
  rw [show (den x j)⁻¹ * (den x i * (omitProd y (x j) i / den y i)) =
    den x i / den y i * (omitProd y (x j) i / den x j) by ring, abs_mul]
  exact mul_le_mul hden hcross (abs_nonneg _) (sq_nonneg _)

/-- Uniform control for arbitrary averages of the two prescribed rows and
arbitrary small fixed shifts on all other rows. -/
theorem mixed_controlled (gx : Geometry x N) {ξ : ℝ} (hξ : 0 < ξ) (h1 : ξ ≤ 1)
    (U : Finset (Fin m)) (M : Matrix (Fin m) (Fin m) ℝ)
    (ha : ∀ i ∈ U, M i = (2 : ℝ)⁻¹ •
       (row x i (-((1-ξ)/2)) + row x i ((1-ξ)/2)))
    (hs : ∀ i ∉ U, ∃ s : ℝ, |s| ≤ (1-ξ)/2 ∧ M i = row x i s) :
    Controlled M ((N / ξ)^2 * N) := by
  induction U using Finset.induction_on generalizing M with
  | empty =>
    have h : ∀ i, ∃ s : ℝ, |s| ≤ (1-ξ)/2 ∧ M i = row x i s :=
      fun i => hs i (notMem_empty _)
    choose s hbound hrow using h
    have he : M = of fun i => row x i (s i) := by ext i j; rw [hrow]; rfl
    rw [he]
    exact completed_controlled gx hξ h1 hbound
  | @insert i U hi ih =>
    have hc : ∀ s : ℝ, |s| ≤ (1-ξ)/2 →
        Controlled (M.updateRow i (row x i s)) ((N / ξ)^2 * N) := by
      intro s h
      apply ih
      · intro k hk
        rw [updateRow_ne (show k ≠ i from fun e => hi (e ▸ hk))]
        exact ha k (mem_insert_of_mem hk)
      · intro k hk
        by_cases he : k = i
        · subst k; exact ⟨s,h,updateRow_self⟩
        · rw [updateRow_ne he]
          exact hs k (by simp [he, hk])
    have hp : 0 ≤ (1-ξ)/2 := by linarith
    rw [← updateRow_eq_self M i, ha i (mem_insert_self _ _)]
    exact controlled_average M i _ _ (hc _ (by rw [abs_neg, abs_of_nonneg hp]))
      (hc _ (by rw [abs_of_nonneg hp]))

theorem row_zero (hx : Function.Injective x) (i : Fin m) :
    row x i 0 = (1 : Matrix (Fin m) (Fin m) ℝ) i := by
  funext j
  rw [row, add_zero, one_apply]
  by_cases he : i = j
  · subst j; rw [if_pos rfl]; exact div_self (den_ne hx i)
  · rw [if_neg he]
    have h : omitProd x (x i) j = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨he,mem_univ _⟩) (sub_self _)
    rw [h, zero_div]

def restricted (M : Matrix (Fin m) (Fin m) ℝ) (J : Finset (Fin m)) : Matrix J J ℝ :=
  M.submatrix (fun i : J => i.val) (fun i : J => i.val)

def augmented (M : Matrix (Fin m) (Fin m) ℝ) (J : Finset (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  of fun i => if i ∈ J then M i else (1 : Matrix (Fin m) (Fin m) ℝ) i

theorem restricted_right_inverse {M : Matrix (Fin m) (Fin m) ℝ} {J : Finset (Fin m)}
    (h : IsUnit (augmented M J).det) :
    restricted M J * restricted (augmented M J)⁻¹ J = 1 := by
  let B := augmented M J
  have hB : B * B⁻¹ = 1 := mul_nonsing_inv _ h
  have hout : ∀ k ∉ J, ∀ j : J, B⁻¹ k j.val = 0 := by
    intro k hk j
    have he := congrArg (fun D : Matrix (Fin m) (Fin m) ℝ => D k j.val) hB
    have hk' : k ≠ j.val := fun e => hk (e.symm ▸ j.property)
    have hb : B k = (1 : Matrix (Fin m) (Fin m) ℝ) k := by funext j; simp [B, augmented, hk]
    simp only [mul_apply, hb, one_apply, if_neg hk'] at he
    simpa using he
  ext i j
  have he := congrArg (fun D : Matrix (Fin m) (Fin m) ℝ => D i.val j.val) hB
  have hb : B i.val = M i.val := by funext j; simp [B, augmented, i.property]
  simp only [mul_apply, hb, one_apply] at he
  rw [mul_apply, one_apply]
  change (∑ k : J, M i.val k.val * B⁻¹ k.val j.val) = _
  rw [← Finset.sum_subtype J (p := fun k => k ∈ J) (fun _ => Iff.rfl)
    (fun k => M i.val k * B⁻¹ k j.val)]
  rw [sum_subset (subset_univ J) (fun k _ hk => by rw [hout k hk j, mul_zero])]
  simpa [Subtype.val_inj] using he

theorem principal_bound (gx : Geometry x N) {ξ : ℝ} (hξ : 0 < ξ) (h1 : ξ ≤ 1)
    (p : Bits m) (U J : Finset (Fin m)) :
    IsUnit (restricted (A x ((1-ξ)/2) p U) J).det ∧
    ∀ i j, |(restricted (A x ((1-ξ)/2) p U) J)⁻¹ i j| ≤ (N / ξ)^2 * N := by
  have hc : Controlled (augmented (A x ((1-ξ)/2) p U) J) ((N / ξ)^2 * N) := by
    apply mixed_controlled gx hξ h1 (U ∩ J)
    · intro i hi
      obtain ⟨hu,hj⟩ := mem_inter.mp hi
      funext j
      simp [augmented, hj, A, hu, mul_add]
    · intro i hi
      have hp : 0 ≤ (1-ξ)/2 := by linarith
      by_cases hj : i ∈ J
      · have hu : i ∉ U := fun h => hi (mem_inter.mpr ⟨h,hj⟩)
        refine ⟨signed ((1-ξ)/2) (p i), ?_, ?_⟩
        · unfold signed
          split <;> simp [abs_of_nonneg hp]
        · funext j; simp [augmented, hj, A, hu]
      · refine ⟨0, by simpa using hp, ?_⟩
        rw [row_zero gx.mono.injective]
        funext j; simp [augmented, hj]
  have he := restricted_right_inverse (isUnit_iff_ne_zero.mpr hc.1.ne')
  rw [inv_eq_right_inv he]
  exact ⟨isUnit_det_of_right_inverse he, fun i j => (controlled_iff.mp hc).2 i.val j.val⟩

def E (x : Nodes m) (a : ℝ) : Matrix (Fin m × Bool) (Fin m) ℝ :=
  of fun t => row x t.1 (signed a t.2)

/-- Euclidean operator norm bound, written as an inequality on every real vector. -/
def EuclideanLE {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ v : κ → ℝ, ∑ i, (M.mulVec v i)^2 ≤ B^2 * ∑ j, v j ^ 2

theorem euclidean_of_entries {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix ι κ ℝ} {B K : ℝ} (hB : 0 ≤ B)
    (hn : (Fintype.card ι : ℝ) ≤ B) (hm : (Fintype.card κ : ℝ) ≤ B)
    (hK : 0 ≤ K) (h : ∀ i j, |M i j| ≤ K) : EuclideanLE M (B*K) := by
  refine ⟨mul_nonneg hB hK, ?_⟩
  intro v
  have hv : 0 ≤ ∑ j, v j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ ∑ _i : ι, B * K^2 * ∑ j, v j ^ 2 := by
      apply sum_le_sum
      intro i _
      apply (sum_mul_sq_le_sq_mul_sq univ (M i) v).trans
      apply mul_le_mul_of_nonneg_right _ hv
      calc
        _ ≤ ∑ _j : κ, K^2 := by
          apply sum_le_sum
          intro j _
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hm (sq_nonneg K)
    _ = (Fintype.card ι : ℝ) * (B * K^2 * ∑ j, v j ^ 2) := by simp
    _ ≤ B * (B * K^2 * ∑ j, v j ^ 2) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by ring

def shiftScale (N : ℝ) : ℝ := (1 - 1 / N^12) / 2

theorem shiftScale_bounds (hN : 2 ≤ N) :
    0 ≤ shiftScale N ∧ 2 * shiftScale N < 1 := by
  have h : 1 ≤ N ^ 12 := one_le_pow₀ (by linarith)
  have ht : 0 < N := by linarith
  unfold shiftScale
  constructor
  · linarith [(div_le_one (by positivity : 0 < N^12)).mpr h]
  · linarith [show 0 < 1 / N^12 by positivity]

theorem E_norm (gx : Geometry x N) (hm : 2 * (m : ℝ) ≤ N) :
    EuclideanLE (E x (shiftScale N)) (N^3) := by
  have ha := shiftScale_bounds gx.big
  have hp : 0 ≤ N := by linarith [gx.big]
  have h : EuclideanLE (E x (shiftScale N)) (N*N) := by
    refine euclidean_of_entries hp ?_ ?_ hp ?_
    · simp; linarith
    · simp; linarith
    · intro t j
      apply row_bound gx t.1 j
      unfold signed
      split <;> simp [abs_of_nonneg ha.1] <;> linarith [ha.2]
  refine ⟨by positivity, fun v => (h.2 v).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  apply pow_le_pow_left₀ h.1
  rw [pow_succ, sq]
  exact le_mul_of_one_le_right h.1 (by linarith [gx.big])

theorem principal_norm (gx : Geometry x N) (hm : (m : ℝ) ≤ N)
    (p : Bits m) (U J : Finset (Fin m)) :
    IsUnit (restricted (A x (shiftScale N) p U) J).det ∧
    EuclideanLE (restricted (A x (shiftScale N) p U) J)⁻¹ (N^28) := by
  have hp : 0 < N := by linarith [gx.big]
  have h : 1 ≤ N ^ 12 := one_le_pow₀ (by linarith [gx.big])
  have hb := principal_bound gx (ξ := 1 / N^12) (by positivity)
    ((div_le_one (by positivity)).mpr h) p U J
  have hc : (Fintype.card J : ℝ) ≤ N := by
    apply le_trans _ hm
    rw [Fintype.card_coe]
    exact_mod_cast (show J.card ≤ m by simpa using J.card_le_univ)
  refine ⟨hb.1, ?_⟩
  have he := euclidean_of_entries hp.le hc hc (by positivity) hb.2
  rw [show N*((N/(1 / N^12))^2*N) = N^28 by rw [div_div_eq_mul_div]; ring] at he
  exact he

/-- Lemma C.3, with U the unknown positions and i the next position. -/
theorem lemma_C_3 (gx : Geometry x N) (hm : 2 * (m : ℝ) ≤ N)
    (p : Bits m) {U : Finset (Fin m)} {i : Fin m} (hi : i ∉ U) :
    let a := shiftScale N
    mass x a p (insert i U) = 2 ^ (insert i U).card * (A x a p (insert i U)).det / 2^m ∧
    mass x a (Function.update p i false) U / mass x a p (insert i U) =
      (E x a * (A x a p (insert i U))⁻¹) (i,false) i / 2 ∧
    (∀ J : Finset (Fin m), IsUnit (restricted (A x a p (insert i U)) J).det ∧
      EuclideanLE (restricted (A x a p (insert i U)) J)⁻¹ (N^28)) ∧
    EuclideanLE (E x a) (N^3) := by
  have ha := shiftScale_bounds gx.big
  exact ⟨prefix_law gx.mono.injective _ _ _, conditional_zero gx.spaced ha.1 ha.2 p hi,
    principal_norm gx (by linarith [gx.big]) p _, E_norm gx hm⟩

end Conditioning

section Stability

variable {R : Type*} [NormedRing R] [CompleteSpace R]

open scoped Ring

/-- A quantitative resolvent bound, including existence of the perturbed inverse.
The application to a received block uses η = 2/B⁶. -/
theorem perturb_inverse {M D : R} {B η : ℝ} (hm : IsUnit M) (hb : ‖M⁻¹ʳ‖ ≤ B)
    (he : ‖D‖ ≤ η) (hsmall : B*η ≤ 1/2) :
    IsUnit (M+D) ∧ ‖(M+D)⁻¹ʳ‖ ≤ 2*B ∧ ‖(M+D)⁻¹ʳ - M⁻¹ʳ‖ ≤ 2*B^2*η := by
  have b0 := (norm_nonneg _).trans hb
  have e0 := (norm_nonneg _).trans he
  have hmul : ‖M⁻¹ʳ * D‖ ≤ B * η :=
    (norm_mul_le _ _).trans (mul_le_mul hb he (norm_nonneg _) b0)
  have hi : IsUnit (M+D) := by
    have h := isUnit_one_sub_of_norm_lt_one
      (show ‖-(M⁻¹ʳ * D)‖ < 1 by rw [norm_neg]; linarith)
    have ht := hm.mul h
    rw [sub_neg_eq_add, mul_add, mul_one, ← mul_assoc,
      Ring.mul_inverse_cancel _ hm, one_mul] at ht
    exact ht
  have heq : (M+D)⁻¹ʳ - M⁻¹ʳ = -(M⁻¹ʳ * D * (M+D)⁻¹ʳ) := by
    have hd : M⁻¹ʳ * (M+D) * (M+D)⁻¹ʳ = M⁻¹ʳ := Ring.mul_inverse_cancel_right _ _ hi
    rw [mul_add, Ring.inverse_mul_cancel _ hm, add_mul, one_mul] at hd
    conv_lhs => rhs; rw [← hd]
    abel
  have herr : ‖(M+D)⁻¹ʳ - M⁻¹ʳ‖ ≤ B*η*‖(M+D)⁻¹ʳ‖ := by
    rw [heq, norm_neg]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hmul (norm_nonneg _))
  have hb' : ‖(M+D)⁻¹ʳ‖ ≤ 2*B := by
    have h := norm_sub_norm_le (M+D)⁻¹ʳ M⁻¹ʳ
    linarith [mul_le_mul_of_nonneg_right hsmall (norm_nonneg (M+D)⁻¹ʳ)]
  refine ⟨hi,hb',herr.trans ?_⟩
  calc
    _ ≤ B*η*(2*B) := mul_le_mul_of_nonneg_left hb' (mul_nonneg b0 e0)
    _ = _ := by ring

theorem rounding_resolvent {M D : R} {B : ℝ} (hm : IsUnit M) (hb : ‖M⁻¹ʳ‖ ≤ B)
    (hB : 2 ≤ B) (he : ‖D‖ ≤ 2 / B^6) :
    IsUnit (M+D) ∧ ‖(M+D)⁻¹ʳ‖ ≤ 2*B ∧ ‖(M+D)⁻¹ʳ - M⁻¹ʳ‖ ≤ 4 / B^4 := by
  have bp : 0 < B := by linarith
  have hs : B * (2 / B^6) ≤ 1/2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), pow_succ' B 5]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hB 5
    nlinarith [mul_le_mul_of_nonneg_left h bp.le]
  have ht := perturb_inverse hm hb he hs
  rw [show 2*B^2*(2 / B^6) = 4/B^4 by field_simp; ring] at ht
  exact ht

/-- Propagation through the output E A⁻¹. Both the interpolation matrix and
the row-selected square system can be perturbed. -/
theorem output_perturbation {M D P T : R} {B η K : ℝ}
    (hm : IsUnit M) (hb : ‖M⁻¹ʳ‖ ≤ B) (hd : ‖D‖ ≤ η) (hsmall : B*η ≤ 1/2)
    (hp : ‖P‖ ≤ K) (ht : ‖T‖ ≤ η) :
    ‖(P+T)*(M+D)⁻¹ʳ - P*M⁻¹ʳ‖ ≤ (1 + K*B)*η*(2*B) := by
  obtain ⟨_, hb', herr⟩ := perturb_inverse hm hb hd hsmall
  have k0 := (norm_nonneg _).trans hp
  have e0 := (norm_nonneg _).trans ht
  rw [add_mul, add_comm, add_sub_assoc, ← mul_sub]
  apply (norm_add_le _ _).trans
  calc
    _ ≤ η*(2*B) + K*(2*B^2*η) :=
      add_le_add ((norm_mul_le _ _).trans (mul_le_mul ht hb' (norm_nonneg _) e0))
        ((norm_mul_le _ _).trans (mul_le_mul hp herr (norm_nonneg _) k0))
    _ = _ := by ring

end Stability

section Sweeps

variable {R : Type*} [Ring R]

open scoped Ring

/-- One site, looking away from the site where an inverse block is requested.
The two off-diagonal blocks have the two possible orientations. -/
structure Site (R : Type*) where
  D : R
  incoming : R
  outgoing : R

/-- Algorithm C.1, lines 3 and 9, before rounding. On either side the correction
is computed by starting from the far boundary with correction zero. -/
def sweep : List (Site R) → R
  | [] => 0
  | a :: t => a.incoming * (a.D - sweep t)⁻¹ʳ * a.outgoing

def pivots : List (Site R) → Prop
  | [] => True
  | a :: t => IsUnit (a.D - sweep t) ∧ pivots t

/-- The homogeneous block equations away from the requested inverse block.
X is the unknown at this site, Y that at its parent, and Z the contribution
of the adjacent site farther away. -/
inductive Homogeneous : List (Site R) → R → R → Prop
  | nil (Y : R) : Homogeneous [] Y 0
  | cons {a : Site R} {t : List (Site R)} {X Y Z : R}
      (tail : Homogeneous t X Z) (eqn : a.D*X + Z + a.outgoing*Y = 0) :
      Homogeneous (a::t) Y (a.incoming*X)

theorem sweep_correct {t : List (Site R)} {Y W : R}
    (h : Homogeneous t Y W) (hp : pivots t) :
    W = -sweep t * Y := by
  induction h with
  | nil => simp [sweep]
  | @cons a t X Y Z _ eqn ih =>
    rw [pivots] at hp
    rw [ih hp.2, neg_mul, ← sub_eq_add_neg, ← sub_mul] at eqn
    have he := congrArg (fun u => (a.D - sweep t)⁻¹ʳ * u)
      (eq_neg_of_add_eq_zero_left eqn)
    simp only [← mul_assoc, Ring.inverse_mul_cancel _ hp.1, one_mul] at he
    rw [he]
    simp only [sweep, mul_neg, neg_mul, mul_assoc]

/-- Exact diagonal inverse block from both sweeps, for a right-hand side with identity
at this site and zero on the other sites. -/
theorem two_sweeps {l r : List (Site R)} {D X Y Z : R}
    (hl : Homogeneous l Y X) (hr : Homogeneous r Y Z) (hc : D*Y + X + Z = 1)
    (pl : pivots l) (pr : pivots r) (hp : IsUnit (D - sweep l - sweep r)) :
    Y = (D - sweep l - sweep r)⁻¹ʳ := by
  rw [sweep_correct hl pl, sweep_correct hr pr, neg_mul, neg_mul, ← sub_eq_add_neg,
    ← sub_eq_add_neg, ← sub_mul, ← sub_mul] at hc
  have he := congrArg (fun t => (D - sweep l - sweep r)⁻¹ʳ * t) hc
  simpa only [← mul_assoc, Ring.inverse_mul_cancel _ hp, one_mul, mul_one] using he

end Sweeps

section LocalExpansion

/-- Retain powers of the unshifted coordinates at one dyadic interval. -/
def moment (t v : Nodes m) (I : Finset (Fin m)) (k : ℕ) : ℝ :=
  ∑ j ∈ I, t j^k * v j

theorem merge_moments (t v : Nodes m) {I J : Finset (Fin m)} (h : Disjoint I J) (k : ℕ) :
    moment t v (I ∪ J) k = moment t v I k + moment t v J k := by
  exact sum_union h

theorem add_site (t v : Nodes m) {I : Finset (Fin m)} {j : Fin m}
    (h : j ∉ I) (k : ℕ) :
    moment t v (insert j I) k = t j^k * v j + moment t v I k := by
  exact sum_insert h

/-- The binomial expansion expresses every needed local contribution through
the retained moments. -/
theorem local_power (t v : Nodes m) (I : Finset (Fin m)) (l d : ℝ) (k : ℕ) :
    (∑ j ∈ I, ((t j - l) / d)^k * v j) =
      ∑ r ∈ range (k+1), ((-l)^(k-r) * k.choose r / d^k) * moment t v I r := by
  simp only [div_pow, sub_eq_add_neg (t _), add_pow, moment, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
  apply sum_congr rfl
  intro r _
  ring

theorem reciprocal_moments (t v : Nodes m) (I : Finset (Fin m)) (l d : ℝ) (L : ℕ) :
    (∑ j ∈ I, (∑ k ∈ range (L+1), ((t j - l) / d)^k) * v j) =
      ∑ k ∈ range (L+1),
        ∑ r ∈ range (k+1), ((-l)^(k-r) * k.choose r / d^k) * moment t v I r := by
  simp only [← local_power, Finset.sum_mul]
  exact sum_comm

end LocalExpansion

section Dyadic

/-- For z < t the selected block has width 2^k. For a nonsingleton block
the displayed comparison is precisely the one-block lookahead l + 2w ≤ t. -/
abbrev eligible (t z k : ℕ) : Prop := k = 0 ∨ z / 2^k + 2 ≤ t / 2^k

def level (L t z : ℕ) : ℕ := Nat.findGreatest (eligible t z) L

theorem level_eligible (L t z : ℕ) : eligible t z (level L t z) :=
  Nat.findGreatest_spec (P := eligible t z) (Nat.zero_le L) (Or.inl rfl)

theorem level_le (L t z : ℕ) : level L t z ≤ L :=
  Nat.findGreatest_le (P := eligible t z) L

theorem level_mono {t u : ℕ} (h : t ≤ u) (L z : ℕ) : level L t z ≤ level L u z := by
  apply Nat.findGreatest_mono_left (P := eligible t z) (Q := eligible u z)
  intro k hk
  exact hk.imp_right (fun e => e.trans (Nat.div_le_div_right h))

theorem dyadic_parent {k l z y : ℕ} (h : k ≤ l) (he : z / 2^k = y / 2^k) :
    z / 2^l = y / 2^l := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, he]

theorem block_level_eq {L t z y : ℕ}
    (h : z / 2^(level L t z) = y / 2^(level L t z)) :
    level L t z = level L t y := by
  have h₁ := level_eligible L t z
  have h₂ := level_eligible L t y
  have hl : level L t z ≤ level L t y := by
    apply Nat.le_findGreatest (P := eligible t y) (level_le L t z)
    unfold eligible at *
    rwa [← h]
  apply le_antisymm hl
  apply Nat.le_findGreatest (P := eligible t z) (level_le L t y)
  unfold eligible at *
  rwa [dyadic_parent hl h]

/-- Coalescence. Two positions in the same selected interval always remain
in a common interval at later sites. -/
theorem blocks_merge {L t u z y : ℕ} (htu : t ≤ u)
    (h : z / 2^(level L t z) = y / 2^(level L t z)) :
    level L u z = level L u y ∧
    z / 2^(level L u z) = y / 2^(level L u z) := by
  have hp := dyadic_parent (level_mono htu L z) h
  exact ⟨block_level_eq hp,hp⟩

/-- Failure of the parent implies at most three occupied slots for any scale. -/
theorem slot_bound {L t z : ℕ} (hz : z < t) (ht : t ≤ 2^L) :
    let k := level L t z
    z / 2^k < t / 2^k ∧ t / 2^k ≤ z / 2^k + 3 := by
  let k := level L t z
  have he : eligible t z k := level_eligible L t z
  have hp : z / 2^k < t / 2^k := by
    rcases he with hk|h
    · simpa [hk] using hz
    · omega
  refine ⟨hp, ?_⟩
  by_cases h : k = L
  · change t / 2^k ≤ z / 2^k + 3
    rw [h]
    have hi : t / 2^L ≤ 1 := by
      simpa [Nat.div_self (show 0 < 2^L by positivity)] using
        (Nat.div_le_div_right (c := 2^L) ht)
    exact hi.trans ((show 1 ≤ 3 by decide).trans (Nat.le_add_left 3 _))
  have hk : k+1 ≤ L := Nat.succ_le_of_lt (lt_of_le_of_ne (level_le L t z) h)
  have hn : ¬ eligible t z (k+1) :=
    Nat.findGreatest_is_greatest (P := eligible t z) (Nat.lt_succ_self k) hk
  unfold eligible at hn
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hn
  change t / 2^k ≤ z / 2^k + 3
  omega

/-- Bound on the number of selected dyadic intervals, uniformly in the list. -/
theorem block_count {L t : ℕ} (ht : t ≤ 2^L) :
    ((range t).image (fun z => (level L t z, z / 2^(level L t z)))).card ≤
      (L+1)*3 := by
  let code := fun p : ℕ × ℕ => (p.1, t / 2^p.1 - p.2 - 1)
  let I := (range t).image (fun z => (level L t z, z / 2^(level L t z)))
  have hm : ∀ p ∈ I, p.1 ≤ L ∧ p.2 < t / 2^p.1 ∧ t / 2^p.1 ≤ p.2 + 3 := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    exact ⟨level_le _ _ _, slot_bound (mem_range.mp hz) ht⟩
  have hi : Set.InjOn code ↑I := by
    rintro ⟨k,b⟩ h ⟨j,c⟩ h' he
    have hu := hm _ h
    have hv := hm _ h'
    simp only [code, Prod.mk.injEq] at he
    obtain ⟨rfl,he⟩ := he
    have hsub : ∀ b c d : ℕ, b < d → c < d → d-b-1 = d-c-1 → b = c := by
      intro b c d hb hc h
      omega
    exact Prod.ext rfl (hsub b c _ hu.2.1 hv.2.1 he)
  have hs : I.image code ⊆ range (L+1) ×ˢ range 3 := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have h := hm q hq
    simp only [code, mem_product, mem_range]
    omega
  have hc := card_le_card hs
  rw [card_image_of_injOn hi, card_product, card_range, card_range] at hc
  exact hc

end Dyadic

section Budget

open scoped Ring

variable {R : Type*} [NormedRing R] [CompleteSpace R] {N B : ℝ}

/-- Specialization to the exponents of C.2, with square operators on a common
space. A rectangular output can be regarded as a block of a square operator. -/
theorem interpolation_resolvent {M D P T : R} (hN : 32 ≤ N)
    (hm : IsUnit M) (hb : ‖M⁻¹ʳ‖ ≤ N^28) (hd : ‖D‖ ≤ 1/N^80)
    (hp : ‖P‖ ≤ N^3) (ht : ‖T‖ ≤ 1/N^80) :
    IsUnit (M+D) ∧ ‖(M+D)⁻¹ʳ‖ ≤ 2*N^28 ∧
      ‖(P+T)*(M+D)⁻¹ʳ - P*M⁻¹ʳ‖ ≤ 1/N^20 := by
  have hn : 0 < N := by linarith
  have hs : N^28 * (1/N^80) ≤ 1/2 := by
    rw [show N^28 * (1/N^80) = 1/N^52 by field_simp <;> ring]
    apply one_div_le_one_div_of_le (by norm_num)
    exact (by linarith : (2:ℝ) ≤ N).trans
      (le_self_pow₀ (by linarith) (by decide))
  obtain ⟨hi,hi',_⟩ := perturb_inverse hm hb hd hs
  refine ⟨hi, hi', (output_perturbation hm hb hd hs hp ht).trans ?_⟩
  have hk : 1 ≤ N^31 := one_le_pow₀ (by linarith)
  calc
    _ ≤ (2*N^31)*(1/N^80)*(2*N^28) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← pow_add, show (3:ℕ) + 28 = 31 by decide]; linarith
    _ = 4/N^21 := by field_simp <;> ring
    _ ≤ _ := by
      rw [show (1:ℝ)/N^20 = N/N^21 by field_simp <;> ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem budget_bound (hN : 32 ≤ N) (hB : N^4 ≤ B) :
    1/N^20 + 4/B^4 + 1/B^6 ≤ 1/N^12 := by
  have hn : 0 < N := by linarith
  have hk : 1 ≤ N := by linarith
  have ht : 1 ≤ B := (one_le_pow₀ hk).trans hB
  have h₄ : N^16 ≤ B^4 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (show 0 ≤ N^4 by positivity) hB 4
  have h₆ : N^16 ≤ B^6 := h₄.trans (pow_le_pow_right₀ ht (by decide))
  calc
    _ ≤ 1/N^16 + 4/N^16 + 1/N^16 := by
      apply add_le_add (add_le_add _ _) _
      · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hk (by decide))
      · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h₄
      · exact one_div_le_one_div_of_le (by positivity) h₆
    _ = 6/N^16 := by ring
    _ ≤ _ := by
      rw [show (1:ℝ)/N^12 = N^4/N^16 by field_simp]
      exact div_le_div_of_nonneg_right
        ((show (6:ℝ) ≤ N by linarith).trans (le_self_pow₀ hk (by decide))) (by positivity)

theorem clipped_error (hN : 32 ≤ N) (hB : N^4 ≤ B) {u a b c : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1)
    (ha : |a-u| ≤ 1 / N^20) (hb : |b-a| ≤ 4 / B^4) (hc : |c-b| ≤ 1 / B^6) :
    |max 0 (min c 1) - u| ≤ 1 / N^12 := by
  have he := budget_bound hN hB
  have hn : 0 < N := by linarith
  have hp : 0 ≤ 1/N^12 := by positivity
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  rw [abs_le]
  rcases le_total c 0 with h|h
  · rw [max_eq_left ((min_le_left c 1).trans h)]
    constructor <;> linarith
  rcases le_total c 1 with h'|h'
  · rw [min_eq_left h', max_eq_right h]
    constructor <;> linarith
  · rw [min_eq_right h', max_eq_right zero_le_one]
    constructor <;> linarith

end Budget

section PrefixData

variable {x : Nodes m} {N : ℝ}

/-- A uses no bits from U, which may include the bit being predicted. -/
theorem agrees_off_free (x : Nodes m) (a : ℝ) {p q : Bits m} {U : Finset (Fin m)}
    (h : ∀ i ∉ U, p i = q i) : A x a p U = A x a q U := by
  ext i j
  by_cases hi : i ∈ U
  · simp [A, hi]
  · simp [A, hi, h i hi]

theorem mass_positive (gx : Geometry x N) (p : Bits m) (U : Finset (Fin m)) :
    0 < mass x (shiftScale N) p U := by
  have ha := shiftScale_bounds gx.big
  rw [prefix_law gx.mono.injective]
  exact div_pos (mul_pos (by positivity) (A_pos gx.spaced ha.1 ha.2 p U)) (by positivity)

/-- The interpolated conditional at an arbitrary unobserved site i. -/
def estimate (x : Nodes m) (N : ℝ) (p : Bits m) (U : Finset (Fin m)) (i : Fin m) : ℝ :=
  (E x (shiftScale N) * (A x (shiftScale N) p (insert i U))⁻¹) (i,false) i / 2

theorem estimate_eq (gx : Geometry x N) (p : Bits m) {U : Finset (Fin m)} {i : Fin m}
    (hi : i ∉ U) :
    estimate x N p U i =
      mass x (shiftScale N) (Function.update p i false) U /
      mass x (shiftScale N) p (insert i U) := by
  have ha := shiftScale_bounds gx.big
  exact (conditional_zero gx.spaced ha.1 ha.2 p hi).symm

theorem estimate_probability (gx : Geometry x N) (p : Bits m) {U : Finset (Fin m)}
    {i : Fin m} (hi : i ∉ U) : 0 < estimate x N p U i ∧ estimate x N p U i < 1 := by
  rw [estimate_eq gx p hi]
  have hp := mass_positive gx p (insert i U)
  refine ⟨div_pos (mass_positive gx _ _) hp, (div_lt_one hp).mpr ?_⟩
  rw [mass_split x (shiftScale N) p hi]
  exact lt_add_of_pos_right _ (mass_positive gx _ _)

/-- A fixed-precision numerator. In the manuscript N is a power of two. -/
def numerator (x : Nodes m) (N : ℝ) (p : Bits m) (U : Finset (Fin m)) (i : Fin m) : ℕ :=
  ⌊estimate x N p U i * N^12⌋₊

theorem numerator_prefix (x : Nodes m) (N : ℝ) {p q : Bits m} {U : Finset (Fin m)}
    {i : Fin m} (h : ∀ j ∉ insert i U, p j = q j) :
    numerator x N p U i = numerator x N q U i := by
  rw [numerator, numerator, estimate, estimate, agrees_off_free x _ h]

/-- Exact-arithmetic accuracy and output range of a rounded interpolation query.
This statement does not assign a Boolean gate count to evaluating the query. -/
theorem numerator_error (gx : Geometry x N) (p : Bits m) {U : Finset (Fin m)}
    {i : Fin m} (hi : i ∉ U) :
    (numerator x N p U i : ℝ) < N^12 ∧
    |(numerator x N p U i : ℝ) / N^12 -
      mass x (shiftScale N) (Function.update p i false) U /
      mass x (shiftScale N) p (insert i U)| ≤ 1/N^12 := by
  have hn : 0 < N := by linarith [gx.big]
  have hp : 0 < N^12 := by positivity
  have h := estimate_probability gx p hi
  have hlo := Nat.floor_le (mul_pos h.1 hp).le
  have hhi := Nat.lt_floor_add_one (estimate x N p U i * N^12)
  rw [← estimate_eq gx p hi, numerator]
  refine ⟨hlo.trans_lt (by simpa using mul_lt_mul_of_pos_right h.2 hp), ?_⟩
  have he : ∀ a b : ℝ, a / N^12 - b = (a - b * N^12) / N^12 := by
    intro a b
    rw [sub_div, mul_div_cancel_right₀ _ hp.ne']
  rw [he, abs_div, abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [abs_le]
  constructor <;> linarith

end PrefixData

/-- Direct sums of independent lists preserve the common norm bound. The vector is
given in its block coordinates, allowing unequal lengths and empty lists. -/
theorem euclidean_direct_sum {ι : Type*} [Fintype ι]
    {α β : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (M : ∀ i, Matrix (α i) (β i) ℝ) {B : ℝ}
    (h : ∀ i, EuclideanLE (M i) B) (v : ∀ i, β i → ℝ) :
    (∑ i, ∑ j, ((M i).mulVec (v i) j)^2) ≤ B^2 * ∑ i, ∑ k, (v i k)^2 := by
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => (h i).2 (v i)

/-- Other independent list weights cancel out of a single-site conditional. -/
theorem independent_conditional {x : Nodes m} {N : ℝ} (gx : Geometry x N)
    (p : Bits m) {U : Finset (Fin m)} {i : Fin m} (hi : i ∉ U)
    {ι : Type*} [Fintype ι] (W : ι → ℝ) (hw : ∀ j, 0 < W j) :
    (mass x (shiftScale N) (Function.update p i false) U * ∏ j, W j) /
    (mass x (shiftScale N) p (insert i U) * ∏ j, W j) = estimate x N p U i := by
  rw [estimate_eq gx p hi, mul_div_mul_right _ _
    (show (∏ j, W j) ≠ 0 from (prod_pos fun j _ => hw j).ne')]

section Kernel

variable {x : Nodes m} {N : ℝ}

def logShift (x : Nodes m) (i : Fin m) (s : ℝ) : ℝ :=
  ∑ k ∈ univ.erase i, (Real.log (x i+s-x k) - Real.log (x i-x k))

def kernelRow (i : Fin m) (s g : ℝ) (r : Nodes m) (j : Fin m) : ℝ :=
  Real.exp g * (if j = i then 1 else s * r j)

theorem shift_gap (gx : Geometry x N) {i j : Fin m} (hne : j ≠ i)
    {s : ℝ} (hs : |s| ≤ 1/2) : 1/2 ≤ |x i+s-x j| := by
  have h := gx.dist hne.symm
  rcases le_total 0 (x i - x j) with h'|h'
  · rw [abs_of_nonneg h'] at h
    linarith [(abs_le.mp hs).1, le_abs_self (x i+s-x j)]
  · rw [abs_of_nonpos h'] at h
    linarith [(abs_le.mp hs).2, neg_le_abs (x i+s-x j)]

theorem diagonal_log_shift (gx : Geometry x N) (i : Fin m) {s : ℝ} (hs : |s| ≤ 1/2) :
    Real.exp (logShift x i s) = row x i s i := by
  have hf : ∀ k ∈ univ.erase i, 0 < (x i+s-x k) / (x i-x k) := by
    intro k hk
    have h := (mem_erase.mp hk).1
    rcases lt_or_gt_of_ne h with h|h
    · exact div_pos (by linarith [gx.spaced k i h, (abs_le.mp hs).1])
        (by linarith [gx.spaced k i h])
    · exact div_pos_of_neg_of_neg (by linarith [gx.spaced i k h, (abs_le.mp hs).2])
        (by linarith [gx.spaced i k h])
  rw [row, den, omitProd, omitProd, ← prod_div_distrib]
  conv_rhs => rw [← Real.exp_log (prod_pos hf)]
  rw [Real.log_prod (fun k hk => (hf k hk).ne')]
  apply congrArg Real.exp
  apply sum_congr rfl
  intro k hk
  have h := (mem_erase.mp hk).1
  have hd := sub_ne_zero.mpr (gx.mono.injective.ne h.symm)
  have hn := (abs_pos.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (shift_gap gx h hs)))
  exact (Real.log_div hn hd).symm

/-- Exact local output from the logarithmic sum and reciprocal evaluation. -/
theorem kernel_identity (gx : Geometry x N) (i : Fin m) {s : ℝ} (hs : |s| ≤ 1/2)
    (j : Fin m) :
    kernelRow i s (logShift x i s) (fun k => 1 / (x i+s-x k)) j = row x i s j := by
  rw [kernelRow, diagonal_log_shift gx i hs]
  by_cases h : j = i
  · subst j; simp
  rw [if_neg h]
  have hn := abs_pos.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (shift_gap gx h hs))
  have he : omitProd x (x i+s) j * (x i+s-x j) = omitProd x (x i+s) i * s := by
    unfold omitProd
    rw [prod_erase_mul _ (fun k => x i+s-x k) (mem_univ j)]
    simpa using (prod_erase_mul univ (fun k => x i+s-x k) (mem_univ i)).symm
  unfold row
  have hd := den_ne gx.mono.injective i
  field_simp
  linear_combination -he

theorem logShift_error (x : Nodes m) (i : Fin m) (s : ℝ) (g h : Nodes m) {δ : ℝ}
    (hδ : 0 ≤ δ) (hm : (m : ℝ) ≤ N)
    (hg : ∀ j, j ≠ i → |g j - Real.log (x i+s-x j)| ≤ δ)
    (hh : ∀ j, j ≠ i → |h j - Real.log (x i-x j)| ≤ δ) :
    |(∑ j ∈ univ.erase i, (g j - h j)) - logShift x i s| ≤ N * (2 * δ) := by
  rw [logShift, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ univ.erase i, 2*δ := by
      apply sum_le_sum
      intro j hj
      have he := (mem_erase.mp hj).1
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp (hg j he)).1, (abs_le.mp (hg j he)).2,
        (abs_le.mp (hh j he)).1, (abs_le.mp (hh j he)).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (show (((univ.erase i).card : ℕ) : ℝ) ≤ m by
        exact_mod_cast (show (univ.erase i).card ≤ m by
          simpa using (univ.erase i).card_le_univ)).trans hm

/-- C.5 entrywise stability, with a logarithmic error η and reciprocal error δ. -/
theorem kernel_error (gx : Geometry x N) (i : Fin m) {s g η δ : ℝ} (r : Nodes m)
    (hs : |s| ≤ 1/2) (hg : |g - logShift x i s| ≤ η) (ht : η ≤ 1) (hδ : 0 ≤ δ)
    (hr : ∀ k, k ≠ i → |r k - 1 / (x i+s-x k)| ≤ δ) (j : Fin m) :
    |kernelRow i s g r j - row x i s j| ≤ 2*η*N + 3*N*δ := by
  let a := logShift x i s
  let b := Real.exp (g-a)
  have hn : 0 ≤ N := by linarith [gx.big]
  have hb : |b-1| ≤ 2*η := (Real.abs_exp_sub_one_le (hg.trans ht)).trans
    (mul_le_mul_of_nonneg_left hg (by norm_num))
  have hb' : |b| ≤ 3 := by
    have ha := abs_le.mp hb
    rw [abs_le]
    constructor <;> linarith
  have he : Real.exp g = b * Real.exp a := by
    unfold b
    rw [← Real.exp_add, sub_add_cancel]
  have hh : |Real.exp g| ≤ 3*N := by
    rw [he, abs_mul, show Real.exp a = row x i s i from diagonal_log_shift gx i hs]
    exact mul_le_mul hb' (row_bound gx i i hs) (abs_nonneg _) (by norm_num)
  have hprev : |(b-1)*row x i s j| ≤ 2*η*N := by
    rw [abs_mul]
    exact mul_le_mul hb (row_bound gx i j hs) (abs_nonneg _) ((abs_nonneg _).trans hb)
  have hnew : |kernelRow i s g r j - b * row x i s j| ≤ 3*N*δ := by
    rw [← kernel_identity gx i hs j, kernelRow, kernelRow, ← mul_assoc, ← he]
    by_cases h : j = i
    · rw [if_pos h, if_pos h, sub_self, abs_zero]
      positivity
    rw [if_neg h, if_neg h, ← mul_sub, ← mul_sub, abs_mul, abs_mul]
    apply mul_le_mul hh _ (by positivity) (by positivity)
    exact (mul_le_mul hs (hr j h) (abs_nonneg _) (by norm_num)).trans (by linarith)
  rw [show kernelRow i s g r j - row x i s j =
    (b-1)*row x i s j + (kernelRow i s g r j - b * row x i s j) by ring]
  exact (abs_add_le _ _).trans (add_le_add hprev hnew)

/-- Matrix assembled from the local logarithmic sums and reciprocal evaluations. -/
def assembled (a : ℝ) (g : Fin m × Bool → ℝ) (r : Fin m × Bool → Nodes m) :
    Matrix (Fin m × Bool) (Fin m) ℝ :=
  of fun t => kernelRow t.1 (signed a t.2) (g t) (r t)

/-- Propagation of per-site truncation tolerances to the operator-norm tolerance
of C.4. The hypotheses concern only scalar factors of the approximation. -/
theorem assembled_error (gx : Geometry x N) (hN : 32 ≤ N) (hm : 2*(m : ℝ) ≤ N)
    (g : Fin m × Bool → ℝ) (r : Fin m × Bool → Nodes m)
    (hg : ∀ t, |g t - logShift x t.1 (signed (shiftScale N) t.2)| ≤ 4/N^99)
    (hr : ∀ t j, j ≠ t.1 →
      |r t j - 1/(x t.1 + signed (shiftScale N) t.2 - x j)| ≤ 2/N^100) :
    EuclideanLE (assembled (shiftScale N) g r - E x (shiftScale N)) (1/N^80) := by
  have hn : 0 < N := by linarith
  have h1 : 1 ≤ N := by linarith
  have hsmall : 4/N^99 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact (show 4 ≤ N by linarith).trans (le_self_pow₀ h1 (by decide))
  have hb : EuclideanLE (assembled (shiftScale N) g r - E x (shiftScale N))
      (N * (2*(4/N^99)*N + 3*N*(2/N^100))) := by
    refine euclidean_of_entries hn.le ?_ ?_ (by positivity) ?_
    · simp; linarith
    · simp; linarith
    · intro t j
      have ha := shiftScale_bounds gx.big
      have hs : |signed (shiftScale N) t.2| ≤ 1/2 := by
        unfold signed
        split <;> simp [abs_of_nonneg ha.1] <;> linarith [ha.2]
      exact kernel_error gx t.1 (r t) hs (hg t) hsmall (by positivity) (hr t) j
  have hle : N * (2*(4/N^99)*N + 3*N*(2/N^100)) ≤ 1/N^80 := by
    calc
      _ = (8*N+6)/N^98 := by field_simp <;> ring
      _ ≤ N^18/N^98 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hx : N^2 ≤ N^18 := pow_le_pow_right₀ h1 (by decide)
        nlinarith
      _ = _ := by field_simp
  refine ⟨by positivity, fun v => (hb.2 v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.1 hle 2)
    (sum_nonneg fun _ _ => sq_nonneg _)

end Kernel

end FourierSchur.Interpolation

end
end

-- Refinement
section

/-!
Positive refinements. The binary law is parametrised by the shift b (= 1 for
P and 1 - ξ for Q). Use an arbitrary coefficient ring for (C.1), so that the
coefficient comparison yielding the binomial distribution is formal too.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Refinement
open Finset Matrix Polynomial

variable {m : ℕ}

def ones (z : Fin m → Bool) : ℕ := ∑ i, if z i then 1 else 0

def moved {R : Type*} [CommRing R] (x : Fin m → R) (b : R) (z : Fin m → Bool) :
    Fin m → R := fun i => x i + if z i then b else 0

section
variable {R : Type*} [CommRing R]

theorem row_expansion (x : Fin m → R) (b t : R) :
    ∑ z : Fin m → Bool, t ^ ones z * (vandermonde (moved x b z)).det =
      (Matrix.of (fun (i j : Fin m) => x i ^ j.val + t * (x i + b) ^ j.val)).det := by
  have expand (A : Matrix (Fin m) (Fin m) R) :
      A.det = ∑ σ : Equiv.Perm (Fin m),
        (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R) * ∏ i, A i (σ i) := by
    conv_lhs => rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  simp_rw [expand, Matrix.of_apply,
    Matrix.vandermonde_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp_rw [mul_left_comm (t ^ _), ← Finset.mul_sum]
  congr 1
  have hs := Fintype.prod_sum (κ := fun _ : Fin m => Bool)
    (f := fun i z => (t ^ (if z then 1 else 0 : ℕ)) *
      (x i + if z then b else 0) ^ (σ i).val)
  simpa only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, pow_zero, pow_one, add_zero,
    one_mul, add_comm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, moved, ones]
    using hs.symm

variable [Nontrivial R]

theorem coefficient_determinant (x : Fin m → R) (b t : R) :
    (Matrix.of (fun (i j : Fin m) => x i ^ j.val + t * (x i + b) ^ j.val)).det =
      (1 + t) ^ m * (vandermonde x).det := by
  let p : Fin m → R[X] := fun j => X ^ j.val + C t * (X + C b) ^ j.val
  have hd (i : Fin m) : (p i).natDegree ≤ i := by
    apply natDegree_add_le_of_degree_le (natDegree_X_pow_le _)
    exact (natDegree_C_mul_le _ _).trans (by
      rw [(monic_X_add_C b).natDegree_pow, natDegree_X_add_C, mul_one])
  have hu : (Matrix.of (fun i j : Fin m => (p j).coeff i)).IsUpperTriangular := by
    intro i j h
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hd j) h)
  have h := congrArg Matrix.det
    (Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials x p hd)
  rw [Matrix.det_mul, Matrix.det_of_isUpperTriangular hu, mul_comm] at h
  simpa [p, coeff_X_add_C_pow] using h

/-- Equation (C.1), valid without any restriction on x or the shift. -/
theorem generating_identity (x : Fin m → R) (b t : R) :
    ∑ z : Fin m → Bool, t ^ ones z * (vandermonde (moved x b z)).det =
      (1 + t) ^ m * (vandermonde x).det := by
  rw [row_expansion, coefficient_determinant]

end

/-- The coefficient of t^k in (C.1). -/
theorem coefficient_identity (x : Fin m → ℝ) (b : ℝ) (k : ℕ) :
    ∑ z : Fin m → Bool with ones z = k, (vandermonde (moved x b z)).det =
      (m.choose k : ℝ) * (vandermonde x).det := by
  have h := generating_identity (fun i => C (x i)) (C b) X
  have hm (z : Fin m → Bool) :
      (vandermonde (moved (fun i => C (x i)) (C b) z)).det =
        C (vandermonde (moved x b z)).det := by
    simp [Matrix.det_vandermonde, moved, apply_ite (C : ℝ →+* ℝ[X])]
  have hx : (vandermonde (fun i => C (x i))).det = C (vandermonde x).det := by
    simp [Matrix.det_vandermonde]
  simp_rw [hm, hx] at h
  have hc := congrArg (fun q : ℝ[X] => q.coeff k) h
  simpa [finsetSum_coeff, coeff_mul_C, coeff_X_pow, coeff_one_add_X_pow, eq_comm (a := k),
    Finset.sum_filter] using hc

/-- Binary partition (4.3), and the rounded version in C.2. -/
def prob (x : Fin m → ℝ) (b : ℝ) (z : Fin m → Bool) : ℝ :=
  (vandermonde (moved x b z)).det / (2 ^ m * (vandermonde x).det)

theorem prob_sum (x : Fin m → ℝ) (hx : Function.Injective x) (b : ℝ) :
    ∑ z, prob x b z = 1 := by
  have h := generating_identity x b 1
  simp only [one_pow, one_mul, one_add_one_eq_two] at h
  unfold prob
  rw [← Finset.sum_div, h, div_self (mul_ne_zero (by positivity)
    (Matrix.det_vandermonde_ne_zero_iff.mpr hx))]

theorem binomial_count (x : Fin m → ℝ) (hx : Function.Injective x) (b : ℝ) (k : ℕ) :
    ∑ z with ones z = k, prob x b z = (m.choose k : ℝ) / 2 ^ m := by
  unfold prob
  rw [← Finset.sum_div, coefficient_identity,
    mul_div_mul_right _ _ (Matrix.det_vandermonde_ne_zero_iff.mpr hx)]

def Separated (x : Fin m → ℝ) : Prop := ∀ i j, i < j → x i + 1 ≤ x j

theorem Separated.strictMono {x : Fin m → ℝ} (hx : Separated x) : StrictMono x :=
  fun i j hij => lt_of_lt_of_le (lt_add_one _) (hx i j hij)

theorem separated_int (x : Fin m → ℤ) (hx : StrictMono x) :
    Separated (fun i => (x i : ℝ)) := by
  intro i j h
  change (x i : ℝ) + 1 ≤ x j
  exact_mod_cast Int.add_one_le_of_lt (hx h)

theorem det_pos {x : Fin m → ℝ} (hx : Separated x) :
    0 < (vandermonde x).det := by
  rw [Matrix.det_vandermonde]
  exact Finset.prod_pos fun i _ => Finset.prod_pos fun j h =>
    sub_pos.mpr (hx.strictMono (mem_Ioi.mp h))

theorem moved_nonneg {x : Fin m → ℝ} (hx : Separated x) {b : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (z : Fin m → Bool) (i j : Fin m) (h : i < j) :
    0 ≤ moved x b z j - moved x b z i := by
  have hh := hx i j h
  unfold moved
  split_ifs <;> linarith

theorem prob_nonneg {x : Fin m → ℝ} (hx : Separated x) {b : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (z : Fin m → Bool) :
    0 ≤ prob x b z := by
  apply div_nonneg _ (mul_nonneg (by positivity) (det_pos hx).le)
  rw [Matrix.det_vandermonde]
  exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j h =>
    moved_nonneg hx hb hb' z i j (Finset.mem_Ioi.mp h)

/-- A consecutive 10 destroys the Vandermonde determinant. -/
theorem forbidden {x : Fin m → ℝ} (z : Fin m → Bool) (i j : Fin m)
    (h : x j = x i + 1) (hi : z i = true) (hj : z j = false) :
    prob x 1 z = 0 := by
  have ne : i ≠ j := by intro he; rw [he, hj] at hi; contradiction
  have hz : (vandermonde (moved x 1 z)).det = 0 :=
    Matrix.det_vandermonde_eq_zero_iff.mpr ⟨i,j,by simp [moved, h, hi, hj], ne⟩
  simp [prob, hz]

def pairs (m : ℕ) : ℕ := ∑ i : Fin m, (Ioi i).card

theorem pairs_le (m : ℕ) : pairs m * 2 ≤ m ^ 2 := by
  have he : pairs m = ∑ i : Fin m, ∑ j : Fin m, if i < j then (1 : ℕ) else 0 := by
    unfold pairs
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_filter]
    have hf : univ.filter (i < ·) = Ioi i := by ext; simp
    simp [hf]
  rw [he, mul_two]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (1 : ℕ) := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_add_distrib]
      exact sum_le_sum fun j _ => by split_ifs <;> omega
    _ = _ := by simp [pow_two]

theorem rounding_domination {x : Fin m → ℝ} (hx : Separated x) {ξ : ℝ}
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) (z : Fin m → Bool) :
    (1 - ξ) ^ pairs m * prob x 1 z ≤ prob x (1 - ξ) z := by
  unfold prob
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by positivity) (det_pos hx).le)
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, pairs, ← prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun i _ => mul_nonneg (pow_nonneg (sub_nonneg.mpr hξ') _)
    (Finset.prod_nonneg fun j h => moved_nonneg hx zero_le_one le_rfl z i j (mem_Ioi.mp h))) ?_
  intro i _
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun j h => mul_nonneg (sub_nonneg.mpr hξ')
    (moved_nonneg hx zero_le_one le_rfl z i j (mem_Ioi.mp h))) ?_
  intro j h
  have hji := mul_nonneg hξ (sub_nonneg.mpr (hx.strictMono (mem_Ioi.mp h)).le)
  unfold moved
  split_ifs <;> linarith

theorem sqrt_overlap {p q c : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (h : c * p ≤ q) : c * p ≤ Real.sqrt p * Real.sqrt q := by
  rw [← Real.sqrt_mul hp]
  apply Real.le_sqrt_of_sq_le
  calc
    (c*p)^2 = c * (p * (c * p)) := by ring
    _ ≤ 1 * (p * (c * p)) :=
      mul_le_mul_of_nonneg_right hc' (by positivity)
    _ ≤ p * q := by rw [one_mul]; exact mul_le_mul_of_nonneg_left h hp

/-- Error from softening the Vandermonde ratio. -/
theorem rounding_distance {x : Fin m → ℝ} (hx : Separated x) {ξ : ℝ}
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) :
    ∑ z, (Real.sqrt (prob x 1 z) - Real.sqrt (prob x (1-ξ) z)) ^ 2 ≤ (m : ℝ) ^ 2 * ξ := by
  let c := (1 - ξ) ^ pairs m
  have hc : 0 ≤ c := pow_nonneg (sub_nonneg.mpr hξ') _
  have hc' : c ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hξ') (sub_le_self _ hξ)
  have hb : 1 - (pairs m : ℝ) * ξ ≤ c := by
    simpa [sub_eq_add_neg, c] using one_add_mul_le_pow (a := -ξ) (by linarith) (pairs m)
  have hp : (pairs m : ℝ) * 2 ≤ (m : ℝ)^2 := by exact_mod_cast pairs_le m
  calc
    _ ≤ ∑ z, (prob x 1 z + prob x (1-ξ) z - 2 * c * prob x 1 z) := by
      refine sum_le_sum fun z _ => ?_
      have hpz := prob_nonneg hx zero_le_one le_rfl z
      have hqz := prob_nonneg hx (sub_nonneg.mpr hξ') (sub_le_self 1 hξ) z
      have hs := sqrt_overlap hpz hc hc' (rounding_domination hx hξ hξ' z)
      linarith [Real.sq_sqrt hpz, Real.sq_sqrt hqz]
    _ ≤ _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, prob_sum x hx.strictMono.injective,
        prob_sum x hx.strictMono.injective]
      linarith [mul_le_mul_of_nonneg_right hp hξ]

theorem sqrt_difference_sq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Real.sqrt u - Real.sqrt v)^2 ≤ |u-v| := by
  rcases le_total u v with h | h
  · have hc := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg u)
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
  · have hc := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg v)
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [Real.sq_sqrt hu, Real.sq_sqrt hv]

theorem conditional_rotation_error {u v ξ : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (h : |u-v| ≤ ξ) :
    (Real.sqrt u - Real.sqrt v)^2 + (Real.sqrt (1-u) - Real.sqrt (1-v))^2 ≤ 2 * ξ := by
  have hh := sqrt_difference_sq (sub_nonneg.mpr hu') (sub_nonneg.mpr hv')
  rw [show (1-u)-(1-v) = -(u-v) by ring, abs_neg] at hh
  linarith [sqrt_difference_sq hu hv]

section Keys

/-- Columns of bits read from most significant to least. -/
abbrev Bits (m : ℕ) := ℕ → Fin m → Bool

def samePrefix (z : Bits m) (r : ℕ) (i j : Fin m) : Prop :=
  ∀ s < r, z s i = z s j

def Before (z : Bits m) (h : ℕ) (i j : Fin m) : Prop :=
  ∃ r < h, samePrefix z r i j ∧ z r i = false ∧ z r j = true

open scoped Classical in
/-- One pair in one layer of Keys. Different groups have no interaction. -/
def keyFactor (x : Fin m → ℝ) (z : Bits m) (r : ℕ) (i j : Fin m) : ℝ :=
  if samePrefix z r i j then
    (moved x 1 (z r) j - moved x 1 (z r) i) / (x j - x i)
  else 1

def layer (x : Fin m → ℝ) (z : Bits m) (r : ℕ) : ℝ :=
  ((2 : ℝ) ^ m)⁻¹ * ∏ i, ∏ j ∈ Ioi i, keyFactor x z r i j

theorem layer_zero (x : Fin m → ℝ) (z : Bits m) : layer x z 0 = prob x 1 (z 0) := by
  have h (i j : Fin m) : samePrefix z 0 i j := fun s hs => by omega
  simp only [layer, keyFactor, h, ↓reduceIte, Finset.prod_div_distrib, prob,
    Matrix.det_vandermonde]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

theorem first_difference {x : Fin m → ℝ} {z : Bits m} {h : ℕ} {i j : Fin m}
    (hx : x j ≠ x i) (hz : Before z h i j) :
    ∏ s ∈ range h, keyFactor x z s i j = 1 + 1 / (x j - x i) := by
  obtain ⟨r, hr, hp, hi, hj⟩ := hz
  have hd : x j - x i ≠ 0 := sub_ne_zero.mpr hx
  rw [Finset.prod_eq_single_of_mem r (mem_range.mpr hr)]
  · simp only [keyFactor, hp, ↓reduceIte, moved, hi, hj, Bool.false_eq_true]
    field_simp
    ring
  · intro s _ hs
    rcases lt_or_gt_of_ne hs with slt | sgt
    · have hp' : samePrefix z s i j := fun t ht => hp t (ht.trans slt)
      simp only [keyFactor, hp', ↓reduceIte, moved, hp s slt,
        add_sub_add_right_eq_sub, div_self hd]
    · have hp' : ¬ samePrefix z s i j := by
        intro e
        have he := e r sgt
        rw [hi, hj] at he
        contradiction
      simp [keyFactor, hp']

/-- (4.2), with x indexed in the proposed order. -/
def orderProb (x : Fin m → ℝ) : ℝ :=
  (m.factorial : ℝ)⁻¹ * ∏ i, ∏ j ∈ Ioi i, (1 + 1 / (x j - x i))

/-- For fixed distinct sorted keys, the full path weight factors as their
uniform sorted-key probability times the refinement order law. -/
theorem key_factorization {x : Fin m → ℝ} (hx : Function.Injective x) (z : Bits m) (h : ℕ)
    (hz : ∀ i j, i < j → Before z h i j) :
    ∏ r ∈ range h, layer x z r =
      (m.factorial : ℝ) / (2 ^ h) ^ m * orderProb x := by
  unfold layer orderProb
  rw [Finset.prod_mul_distrib, Finset.prod_const, card_range, inv_pow, ← pow_mul,
    Nat.mul_comm m h, pow_mul, Finset.prod_comm]
  have he (i : Fin m) :
      ∏ r ∈ range h, ∏ j ∈ Ioi i, keyFactor x z r i j =
      ∏ j ∈ Ioi i, (1 + 1 / (x j - x i)) := by
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun j hj =>
      first_difference (hx.ne (mem_Ioi.mp hj).ne') (hz i j (mem_Ioi.mp hj))
  simp_rw [he]
  have hm : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp

theorem forbidden_order {x : Fin m → ℝ} (i j : Fin m) (hij : i < j)
    (h : x i = x j + 1) : orderProb x = 0 := by
  unfold orderProb
  rw [Finset.prod_eq_zero (mem_univ i), mul_zero]
  exact Finset.prod_eq_zero (mem_Ioi.mpr hij) (by rw [h]; ring_nf)

end Keys

section FirstCell

/-- Recursively deleting the first box leaves the same order law. -/
theorem order_step (x : Fin (m+1) → ℝ) :
    orderProb x =
      ((m+1 : ℝ)⁻¹ * ∏ j : Fin m, (1 + 1 / (x j.succ - x 0))) *
        orderProb (fun j : Fin m => x j.succ) := by
  have hi {k : ℕ} (i : Fin k) : Ioi i = univ.filter (i < ·) := by ext; simp
  unfold orderProb
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, _root_.mul_inv_rev,
    Fin.prod_univ_succ]
  simp_rw [hi, Finset.prod_filter]
  have hz (i : Fin m) : (0 : Fin (m+1)) < i.succ := Nat.zero_lt_succ i.val
  have hn (i : Fin m) : ¬ i.succ < 0 := (hz i).not_gt
  simp only [Fin.prod_univ_succ (n := m), lt_self_iff_false, ↓reduceIte,
    hz, hn, one_mul, Fin.succ_lt_succ_iff]
  ring

/-- One row's telescoping product, with no division by zero. -/
theorem row_telescope (a : ℝ) (n : ℕ) (ha : a ≠ 0)
    (h : ∀ k < n, a + (k : ℝ) ≠ 0) :
    ∏ k ∈ range n, (1 + 1 / (a + k)) = (a + n) / a := by
  induction n with
  | zero => simp [ha]
  | succ n ih =>
    rw [prod_range_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), Nat.cast_succ]
    have hn := h n n.lt_succ_self
    field_simp
    ring

/-- Starting offsets αⱼ-j-αᵢ+i and strip lengths νⱼ-αⱼ. In the
chosen row i the leading cell has already been removed. -/
def rowFactor {d : ℕ} (a : Fin d → ℝ) (len : Fin d → ℕ) (i j : Fin d) : ℝ :=
  if j = i then ∏ k ∈ range (len j - 1), (1 + 1 / (1 + (k : ℝ)))
  else ∏ k ∈ range (len j), (1 + 1 / (a j + (k : ℝ)))

/-- The product of first-cell factors is exactly the ratio under the
square root in (B.3) before division by the number of boxes. -/
theorem horizontal_strip_ratio {d : ℕ} (a : Fin d → ℝ) (len : Fin d → ℕ) (i : Fin d)
    (hi : a i = 0) (hl : 1 ≤ len i)
    (ha : ∀ j, j ≠ i → a j ≠ 0)
    (hdisjoint : ∀ j, j ≠ i → ∀ k < len j, a j + (k : ℝ) ≠ 0) :
    ∏ j, rowFactor a len i j =
      (∏ j, (a j + len j)) / ∏ j ∈ univ.erase i, a j := by
  have hchosen : rowFactor a len i i = a i + len i := by
    unfold rowFactor
    rw [if_pos rfl, row_telescope 1 _ one_ne_zero (fun k _ => by positivity),
      Nat.cast_sub hl, Nat.cast_one, hi]
    ring
  have hrest : ∏ j ∈ univ.erase i, rowFactor a len i j =
      ∏ j ∈ univ.erase i, (a j + len j) / a j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have ne := (mem_erase.mp hj).1
    rw [rowFactor, if_neg ne]
    exact row_telescope _ _ (ha j ne) (hdisjoint j ne)
  rw [← mul_prod_erase univ (rowFactor a len i) (mem_univ i),
    ← mul_prod_erase univ (fun j => a j + len j) (mem_univ i), hchosen, hrest,
    Finset.prod_div_distrib, mul_div_assoc]

end FirstCell

section Collision

variable {Ω : Type*} [Fintype Ω]

/-- A collision contributes at most its two probabilities because both
amplitudes are positive. The vectors may agree only off the bad event. -/
theorem positive_distance (p q : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1)
    (bad : Ω → Prop) [DecidablePred bad]
    (he : ∀ a, ¬bad a → p a = q a) :
    ∑ a, (Real.sqrt (p a) - Real.sqrt (q a))^2 ≤
      2 * ∑ a, if bad a then p a else 0 := by
  calc
    _ ≤ ∑ a, (q a - p a + 2 * (if bad a then p a else 0)) := by
      refine sum_le_sum fun a _ => ?_
      by_cases hb : bad a
      · rw [if_pos hb]
        have hh := mul_nonneg (Real.sqrt_nonneg (p a)) (Real.sqrt_nonneg (q a))
        linarith [Real.sq_sqrt (hp a), Real.sq_sqrt (hq a)]
      · simp [hb, he a hb]
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib, hp1, hq1, sub_self, zero_add, ← mul_sum]

/-- Pairwise collision probabilities suffice. The bound uses the sharp
factor 1/2 from counting unordered pairs. -/
theorem collision_mass {K : Type*} [DecidableEq K] (keys : Ω → Fin m → K)
    (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (δ : ℝ) (hδ : 0 ≤ δ)
    (hpairs : ∀ i j, i < j → (∑ a, if keys a i = keys a j then p a else 0) ≤ δ)
    [DecidablePred (fun a => ¬Function.Injective (keys a))] :
    2 * (∑ a, if ¬Function.Injective (keys a) then p a else 0) ≤ (m : ℝ)^2 * δ := by
  have h1 (a : Ω) (i j : Fin m) (hij : i < j) (he : keys a i = keys a j) :
      p a ≤ ∑ k, ∑ l ∈ Ioi k, if keys a k = keys a l then p a else (0 : ℝ) := by
    have nn (k l : Fin m) : 0 ≤ (if keys a k = keys a l then p a else (0 : ℝ)) :=
      ite_nonneg (hp a) le_rfl
    calc
      _ = (if keys a i = keys a j then p a else 0) := by rw [if_pos he]
      _ ≤ ∑ l ∈ Ioi i, if keys a i = keys a l then p a else (0 : ℝ) :=
        single_le_sum (fun l _ => nn i l) (mem_Ioi.mpr hij)
      _ ≤ _ := single_le_sum (fun k _ => sum_nonneg fun l _ => nn k l) (mem_univ i)
  have h2 : (∑ a, if ¬Function.Injective (keys a) then p a else 0) ≤ (pairs m : ℝ) * δ := by
    calc
      _ ≤ ∑ a, ∑ i, ∑ j ∈ Ioi i, if keys a i = keys a j then p a else 0 := by
        refine sum_le_sum fun a _ => ?_
        split
        next h =>
          unfold Function.Injective at h
          push Not at h
          obtain ⟨i, j, he, ne⟩ := h
          rcases lt_or_gt_of_ne ne with hij | hji
          · exact h1 a i j hij he
          · exact h1 a j i hji he.symm
        next => exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite_nonneg (hp a) le_rfl
      _ ≤ ∑ i : Fin m, ∑ _j ∈ Ioi i, δ := by
        rw [sum_comm]
        refine sum_le_sum fun i _ => ?_
        rw [sum_comm]
        exact sum_le_sum fun j hj => hpairs i j (mem_Ioi.mp hj)
      _ = _ := by simp [pairs, Finset.sum_mul]
  have hp' : (pairs m : ℝ) * 2 ≤ (m : ℝ)^2 := by exact_mod_cast pairs_le m
  linarith [mul_le_mul_of_nonneg_right hp' hδ]

end Collision

section Order

def singleBit (i : Fin m) : Fin m → Bool := fun j => decide (j = i)

theorem singleBit_ones (i : Fin m) : ones (singleBit i) = 1 := by
  simp [singleBit, ones]

theorem singleBit_unique (z : Fin m → Bool) (h : ones z = 1) :
    ∃ i, singleBit i = z := by
  have hz : (univ.filter fun i => z i = true).card = 1 := by
    simpa [ones, ← Finset.sum_filter] using h
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hz
  refine ⟨i, funext fun j => ?_⟩
  have hiff : z j = true ↔ j = i := by
    simpa using (show j ∈ univ.filter (fun k => z k = true) ↔ j ∈ ({i} : Finset (Fin m)) by rw [hi])
  simp [singleBit, ← hiff]

theorem singleBit_sum (x : Fin m → ℝ) :
    ∑ i, (vandermonde (moved x (-1) (singleBit i))).det =
      m * (vandermonde x).det := by
  have h := coefficient_identity x (-1) 1
  rw [Nat.choose_one_right] at h
  apply Eq.trans _ h
  apply Finset.sum_bij (fun i _ => singleBit i)
  · exact fun i _ => mem_filter.mpr ⟨mem_univ _, singleBit_ones i⟩
  · intro i _ j _ hij
    simpa [singleBit] using congrFun hij i
  · intro z hz
    obtain ⟨i, hi⟩ := singleBit_unique z (mem_filter.mp hz).2
    exact ⟨i, mem_univ _, hi⟩
  · intros; rfl

def weight (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∏ j ∈ univ.erase i, (1 + 1 / (x j - x i))

theorem singleBit_weight (x : Fin m → ℝ) (hx : Function.Injective x) (i : Fin m) :
    (vandermonde (moved x (-1) (singleBit i))).det / (vandermonde x).det = weight x i := by
  let w (j : Fin m) := 1 + 1 / (x j - x i)
  have he (j k : Fin m) (hjk : j < k) :
      (moved x (-1) (singleBit i) k - moved x (-1) (singleBit i) j) / (x k - x j) =
        (if j = i then w k else 1) * (if k = i then w j else 1) := by
    have hne := sub_ne_zero.mpr (hx.ne hjk.ne')
    by_cases hj : j = i
    · subst j
      simp [moved, singleBit, hjk.ne', w]
      field_simp
      ring
    by_cases hk : k = i
    · subst k
      simp [moved, singleBit, hj, w]
      have hn := sub_ne_zero.mpr (hx.ne hjk.ne)
      field_simp
      ring
    simp [moved, singleBit, hj, hk, hne]
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, ← prod_div_distrib]
  have he' : ∀ j, (∏ k ∈ Ioi j, (moved x (-1) (singleBit i) k -
      moved x (-1) (singleBit i) j)) / ∏ k ∈ Ioi j, (x k - x j) =
      (if j = i then ∏ k ∈ Ioi j, w k else 1) * (if j < i then w j else 1) := by
    intro j
    rw [← prod_div_distrib, Finset.prod_congr rfl (fun k hk => he j k (mem_Ioi.mp hk)),
      prod_mul_distrib, prod_ite_eq']
    by_cases hj : j = i <;> simp [hj]
  simp_rw [he']
  rw [prod_mul_distrib, prod_ite_eq', if_pos (mem_univ _), ← prod_filter]
  have hs : Ioi i ∪ univ.filter (· < i) = univ.erase i := by
    ext j
    simp only [mem_union, mem_Ioi, mem_filter, mem_univ, true_and, mem_erase, and_true]
    exact or_comm.trans ne_iff_lt_or_gt.symm
  rw [← Finset.prod_union (by
    refine disjoint_left.mpr fun j hj hj' => ?_
    exact (mem_Ioi.mp hj).not_gt (mem_filter.mp hj').2), hs]
  rfl

theorem weight_sum (x : Fin m → ℝ) (hx : Function.Injective x) :
    ∑ i, weight x i = m := by
  simp_rw [← singleBit_weight x hx]
  rw [← Finset.sum_div, singleBit_sum, mul_div_cancel_right₀ _
    (Matrix.det_vandermonde_ne_zero_iff.mpr hx)]

end Order

theorem weight_permutation (x : Fin (m+1) → ℝ) (π : Equiv.Perm (Fin (m+1))) :
    ∏ j : Fin m, (1 + 1 / (x (π j.succ) - x (π 0))) = weight x (π 0) := by
  let f := fun j => 1 + 1 / (x j - x (π 0))
  have hp := Equiv.prod_comp π f
  rw [Fin.prod_univ_succ] at hp
  have hf : f (π 0) = 1 := by simp [f]
  rw [hf, one_mul, ← Finset.prod_erase univ hf] at hp
  exact hp

theorem order_step_permutation (x : Fin (m+1) → ℝ) (π : Equiv.Perm (Fin (m+1))) :
    orderProb (x ∘ π) = ((m+1 : ℝ)⁻¹ * weight x (π 0)) *
      orderProb (fun j : Fin m => x (π j.succ)) := by
  rw [order_step]
  simp only [Function.comp_apply, weight_permutation]

theorem order_normalization (x : Fin m → ℝ) (hx : Function.Injective x) :
    ∑ π : Equiv.Perm (Fin m), orderProb (x ∘ π) = 1 := by
  induction m with
  | zero => simp [orderProb]
  | succ m ih =>
    rw [Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
    simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product,
      order_step_permutation, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ]
    have hs (i : Fin (m+1)) :
        ∑ e : Equiv.Perm (Fin m),
          ((m+1 : ℝ)⁻¹ * weight x i) *
            orderProb (fun j : Fin m => x (Equiv.swap 0 i (e j).succ)) =
        (m+1 : ℝ)⁻¹ * weight x i := by
      rw [← Finset.mul_sum]
      let y := fun j : Fin m => x (Equiv.swap 0 i j.succ)
      have hy : Function.Injective y :=
        hx.comp ((Equiv.swap 0 i).injective.comp (Fin.succ_injective m))
      rw [show (∑ e : Equiv.Perm (Fin m),
        orderProb (fun j : Fin m => x (Equiv.swap 0 i (e j).succ))) = 1 from ih y hy, mul_one]
    simp_rw [hs]
    rw [← Finset.mul_sum, weight_sum x hx, Nat.cast_succ, inv_mul_cancel₀ (by positivity)]

theorem order_nonneg (x : Fin m → ℤ) (hx : Function.Injective x) :
    0 ≤ orderProb (fun i => (x i : ℝ)) := by
  apply mul_nonneg (by positivity)
  refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j h => ?_
  have hn := hx.ne (Finset.mem_Ioi.mp h).ne'
  change 0 ≤ 1 + 1 / ((x j : ℝ) - (x i : ℝ))
  rcases lt_or_gt_of_ne hn with hj | hj
  · have hs : (x j : ℝ) + 1 ≤ (x i : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hj
    have hneg : (x j : ℝ) - (x i : ℝ) < 0 := by linarith
    have hh : -1 ≤ 1 / ((x j : ℝ) - (x i : ℝ)) := by
      rw [le_div_iff_of_neg hneg]
      linarith
    linarith
  · exact add_nonneg zero_le_one (div_nonneg zero_le_one
      (sub_nonneg.mpr (by exact_mod_cast hj.le)))

theorem positive_refinement_unit (x : Fin m → ℤ) (hx : Function.Injective x) :
    ∑ π : Equiv.Perm (Fin m), (Real.sqrt (orderProb (fun i => (x (π i) : ℝ))))^2 = 1 := by
  have hi : Function.Injective (fun i => (x i : ℝ)) :=
    fun i j h => hx (by change (x i : ℝ) = (x j : ℝ) at h; exact_mod_cast h)
  refine Eq.trans (Finset.sum_congr rfl ?_) (order_normalization _ hi)
  intro π _
  exact Real.sq_sqrt (order_nonneg (x ∘ π) (hx.comp π.injective))

/-- Re-index a distinct sorted key tuple by every possible order. The key
weight after summing the orders equals that for sorted uniform keys. -/
theorem distinct_keys_law {x : Fin m → ℝ} (hx : Function.Injective x) (z : Bits m) (h : ℕ)
    (hz : ∀ i j, i < j → Before z h i j) :
    ∑ π : Equiv.Perm (Fin m), ∏ r ∈ range h, layer (x ∘ π) z r =
      (m.factorial : ℝ) / (2 ^ h) ^ m := by
  have hf (π : Equiv.Perm (Fin m)) := key_factorization (hx.comp π.injective) z h hz
  simp_rw [hf]
  rw [← Finset.mul_sum, order_normalization x hx, mul_one]

section Decode

variable {G T : Type*} [Fintype G] [DecidableEq G]

/-- Writing G from the tableau and the retained sorted word. -/
def writeLabel (label : T → G) (x : T → ℝ) (g : G) (t : T) : ℝ :=
  if label t = g then x t else 0

theorem writeLabel_superposition (label : T → G) (v : G → T → ℝ)
    (supported : ∀ g t, v g t ≠ 0 → label t = g) (α : G → ℝ) (g : G) :
    writeLabel label (fun t => ∑ j, α j * v j t) g = α g • v g := by
  ext t
  have he : (∑ j, α j * v j t) = α (label t) * v (label t) t := by
    rw [sum_eq_single_of_mem (label t) (mem_univ _)]
    intro j _ hj
    have hv : v j t = 0 := by
      by_contra h
      exact hj (supported j t h).symm
    rw [hv, mul_zero]
  by_cases hg : label t = g
  · simp [writeLabel, hg, he]
  · have hv : v g t = 0 := by
      by_contra h
      exact hg (supported g t h)
    simp [writeLabel, hg, hv]

variable [Fintype T] [DecidableEq T]

theorem unprepare_isometry (U : Matrix T T ℝ) (hl : Uᵀ * U = 1) (hr : U * Uᵀ = 1)
    (x z : T → ℝ) :
    ∑ t, ((Uᵀ *ᵥ x) t - z t)^2 = ∑ t, (x t - (U *ᵥ z) t)^2 := by
  have hs : Uᵀ *ᵥ x - z = Uᵀ *ᵥ (x - U *ᵥ z) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hl, Matrix.one_mulVec]
  change (∑ t, (Uᵀ *ᵥ x - z) t ^ 2) = ∑ t, (x - U *ᵥ z) t ^ 2
  rw [hs]
  simp only [pow_two]
  change (Uᵀ *ᵥ (x - U *ᵥ z)) ⬝ᵥ (Uᵀ *ᵥ (x - U *ᵥ z)) =
    (x - U *ᵥ z) ⬝ᵥ (x - U *ᵥ z)
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
    hr, Matrix.one_mulVec]

/-- Coherent error of the label-writing and inverse preparation steps of
Decode on arbitrary real superpositions at a fixed sorted-word label.
The register z can include all workspace. -/
theorem decode_error (label : T → G) (v : G → T → ℝ)
    (supported : ∀ g t, v g t ≠ 0 → label t = g) (α : G → ℝ)
    (hα : ∑ g, (α g)^2 = 1) (U : G → Matrix T T ℝ)
    (hl : ∀ g, (U g)ᵀ * U g = 1) (hr : ∀ g, U g * (U g)ᵀ = 1)
    (z : T → ℝ) (ε : ℝ) (he : ∀ g, ∑ t, (v g t - (U g *ᵥ z) t)^2 ≤ ε^2) :
    ∑ g, ∑ t, (((U g)ᵀ *ᵥ writeLabel label (fun s => ∑ j, α j * v j s) g) t -
      α g * z t)^2 ≤ ε^2 := by
  calc
    _ ≤ ∑ g, (α g)^2 * ε^2 := by
      refine sum_le_sum fun g _ => ?_
      rw [writeLabel_superposition _ _ supported, Matrix.mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_pow, ← Finset.mul_sum]
      rw [unprepare_isometry _ (hl g) (hr g)]
      exact mul_le_mul_of_nonneg_left (he g) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, hα, one_mul]

end Decode

section Uniform

variable {K : Type*} [DecidableEq K]

/-- With i≠j, exchanging c and key j in slot i is an involution, even
though the permutation used depends on the other slot. -/
def toggle (i j : Fin m) (c : K) (a : Fin m → K) : Fin m → K :=
  fun t => if t = i then Equiv.swap c (a j) (a i) else a t

theorem toggle_involution {i j : Fin m} (hij : i ≠ j) (c : K) :
    Function.Involutive (toggle i j c) := by
  intro a
  ext t
  by_cases ht : t = i <;> simp [toggle, ht, hij.symm]

variable [Fintype K] [Nonempty K]

def uniform (_a : Fin m → K) : ℝ := (1 : ℝ) / (Fintype.card K : ℝ)^m

omit [DecidableEq K] in
theorem uniform_mass : ∑ a : Fin m → K, uniform a = 1 := by
  have hn : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniform, hn]

theorem uniform_collision {i j : Fin m} (hij : i ≠ j) :
    (∑ a : Fin m → K, if a i = a j then uniform a else 0) =
      (1 : ℝ) / Fintype.card K := by
  have he (c : K) : (∑ a : Fin m → K, if a i = a j then uniform a else 0) =
      ∑ a : Fin m → K, if a i = c then uniform a else 0 := by
    let e : Equiv.Perm (Fin m → K) :=
      ⟨toggle i j c, toggle i j c, toggle_involution hij c, toggle_involution hij c⟩
    apply Fintype.sum_equiv e
    intro a
    change (if a i = a j then uniform a else 0) =
      if toggle i j c a i = c then uniform (toggle i j c a) else 0
    simp [toggle, uniform, Equiv.swap_apply_eq_iff]
  apply (eq_div_iff (by exact_mod_cast Fintype.card_ne_zero (α := K) :
    (Fintype.card K : ℝ) ≠ 0)).mpr
  rw [mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  rw [sum_congr rfl (fun c _ => he c), Finset.sum_comm]
  simpa using (uniform_mass (m := m) (K := K))

/-- Lemma 4.3, error from the events with equal uniform keys.
The distribution q represents the target with the same amplitudes as
the sorted preparation on all collision-free assignments. -/
theorem uniform_collision_error (q : (Fin m → K) → ℝ) (hq : ∀ a, 0 ≤ q a)
    (h1 : ∑ a, q a = 1) (he : ∀ a, Function.Injective a → uniform a = q a) :
    (∑ a, (Real.sqrt (uniform a) - Real.sqrt (q a))^2) ≤
      (m : ℝ)^2 * (1 / (Fintype.card K : ℝ)) := by
  classical
  have hp (a : Fin m → K) : 0 ≤ uniform a := by unfold uniform; positivity
  refine (positive_distance uniform q hp hq uniform_mass h1
    (fun a => ¬Function.Injective a) (fun a h => he a (not_not.mp h))).trans ?_
  exact collision_mass (fun a => a) uniform hp _ (by positivity)
    (fun i j h => (uniform_collision (K := K) h.ne).le)

end Uniform

section Young

def orderedPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  univ.filter fun p => p.1 < p.2

def pairFactor (x : Fin m → ℝ) (p : Fin m × Fin m) : ℝ :=
  1 + 1 / (x p.2 - x p.1)

theorem order_pairs (x : Fin m → ℝ) :
    orderProb x = (m.factorial : ℝ)⁻¹ * ∏ p ∈ orderedPairs m, pairFactor x p := by
  rw [orderedPairs, Finset.prod_filter, Fintype.prod_prod_type]
  have hi (i : Fin m) : Ioi i = univ.filter (i < ·) := by ext; simp
  simp only [orderProb, hi, Finset.prod_filter, pairFactor]

/-- The ratio is stated without division. Either side may vanish. -/
theorem adjacent_balance (x : Fin m → ℝ) {i j : Fin m} (h : i.val + 1 = j.val) :
    (1 - 1 / (x j - x i)) * orderProb x =
      (1 + 1 / (x j - x i)) * orderProb (x ∘ Equiv.swap i j) := by
  let s := Equiv.swap i j
  let flip : Fin m × Fin m → Fin m × Fin m := fun p => (s p.1, s p.2)
  let rest := (orderedPairs m).erase (i,j)
  have keep (p : Fin m × Fin m) (hp : p ∈ rest) : flip p ∈ rest := by
    rcases p with ⟨k,l⟩
    simp only [rest, mem_erase, orderedPairs, mem_filter, mem_univ, true_and, ne_eq,
      Prod.mk.injEq, flip, s, Equiv.swap_apply_def] at hp ⊢
    split_ifs <;> omega
  have inv (p : Fin m × Fin m) (_ : p ∈ rest) : flip (flip p) = p := by simp [flip,s]
  have hp : ∏ p ∈ rest, pairFactor (x ∘ s) p = ∏ p ∈ rest, pairFactor x p :=
    Finset.prod_bij' (fun p _ => flip p) (fun p _ => flip p) keep keep inv inv (fun _ _ => rfl)
  have hmem : (i,j) ∈ orderedPairs m := mem_filter.mpr ⟨mem_univ _, show i < j by omega⟩
  have hswap : pairFactor (x ∘ s) (i,j) = 1 - 1 / (x j - x i) := by
    simp only [pairFactor, Function.comp_apply, s, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [← neg_sub (x j), div_neg]
    exact (sub_eq_add_neg _ _).symm
  rw [order_pairs, order_pairs,
    ← mul_prod_erase _ (pairFactor x) hmem,
    ← mul_prod_erase _ (pairFactor (x ∘ s)) hmem, hswap, hp]
  unfold pairFactor
  ring

theorem fixed_coordinate {a p q : ℝ} (hp : 0 ≤ p)
    (ha : -1 ≤ a) (ha' : a ≤ 1) (he : (1-a)*p = (1+a)*q) :
    a * Real.sqrt p + Real.sqrt (1 - a^2) * Real.sqrt q = Real.sqrt p := by
  have hab : 0 ≤ 1 - a^2 := by
    linarith [mul_nonneg (sub_nonneg.mpr ha') (show 0 ≤ 1+a by linarith)]
  have hs : Real.sqrt (1 - a^2) * Real.sqrt q = (1-a) * Real.sqrt p := by
    rw [← Real.sqrt_mul hab]
    have hd : (1-a^2)*q = ((1-a)*Real.sqrt p)^2 := by
      rw [mul_pow, Real.sq_sqrt hp]
      linarith [congrArg (fun x => (1-a)*x) he]
    rw [hd, Real.sqrt_sq (mul_nonneg (sub_nonneg.mpr ha') (Real.sqrt_nonneg _))]
  rw [hs]
  ring

/-- Equation (B.1) fixes the square-root order amplitudes on an equal
letter strip. The formula includes the adjacent-content boundary. -/
theorem positive_refinement_fixed (x : Fin m → ℤ) (hx : Function.Injective x)
    {i j : Fin m} (h : i.val + 1 = j.val) :
    let y := fun k => (x k : ℝ)
    let a := 1 / (y j - y i)
    a * Real.sqrt (orderProb y) +
      Real.sqrt (1 - a^2) * Real.sqrt (orderProb (y ∘ Equiv.swap i j)) =
      Real.sqrt (orderProb y) := by
  let y := fun k => (x k : ℝ)
  have hne := hx.ne (show j ≠ i by omega)
  have hb : -1 ≤ 1 / (y j - y i) ∧ 1 / (y j - y i) ≤ 1 := by
    rcases lt_or_gt_of_ne hne with hl | hg
    · have ht : (x j : ℝ) + 1 ≤ x i := by exact_mod_cast Int.add_one_le_of_lt hl
      have hd : y j - y i < 0 := by unfold y; linarith
      rw [le_div_iff_of_neg hd, div_le_iff_of_neg hd]
      unfold y
      constructor <;> linarith
    · have ht : (x i : ℝ) + 1 ≤ x j := by exact_mod_cast Int.add_one_le_of_lt hg
      have hd : 0 < y j - y i := by unfold y; linarith
      rw [le_div_iff₀ hd, div_le_iff₀ hd]
      unfold y
      constructor <;> linarith
  exact fixed_coordinate (order_nonneg x hx)
    hb.1 hb.2 (adjacent_balance y h)

end Young

/-- Scaling n/N² plus the binary preparation errors for 4k bit keys.
The single-pass bound uses only half as many layers. -/
theorem key_error_budget {n N : ℝ} (hn : 0 ≤ n) (hN : 32 ≤ N)
    (k : ℕ) (hk : (2:ℝ)^k = N) :
    n / N^2 + 10 * (4 * (k : ℝ)) * n / N^6 ≤ 2*n / N^2 ∧
    n / N^2 + 20 * n * (k : ℝ) / N^6 ≤ 2*n / N^2 := by
  have h : (k : ℝ) ≤ N := by
    rw [← hk]
    exact_mod_cast (show k < 2^k from Nat.lt_two_pow_self).le
  have hpos : 0 < N := by linarith
  have hc : (40:ℝ) ≤ N^3 := by
    have hh : (32:ℝ)^3 ≤ N^3 := pow_le_pow_left₀ (by norm_num) hN _
    linarith
  have h4 : 40 * (k : ℝ) ≤ N^4 := by
    linarith [mul_le_mul_of_nonneg_right hc hpos.le]
  have h5 : 20 * (k : ℝ) ≤ N^4 := by linarith [(Nat.cast_nonneg (α := ℝ) k)]
  constructor
  · field_simp
    linarith [mul_le_mul_of_nonneg_left h4 hn]
  · field_simp
    linarith [mul_le_mul_of_nonneg_left h5 hn]

theorem refinement_tolerance {n N ε : ℝ} (hn : 0 ≤ n) (hN : 32 ≤ N)
    (hε : 32*n ≤ ε*N) (k : ℕ) (hk : (2:ℝ)^k = N) :
    n / N^2 + 10 * (4 * (k : ℝ)) * n / N^6 ≤ ε := by
  refine (key_error_budget hn hN k hk).1.trans ?_
  rw [div_le_iff₀ (pow_pos (show 0 < N by linarith) _)]
  linarith [mul_le_mul_of_nonneg_right hε (show 0 ≤ N by linarith),
    mul_le_mul_of_nonneg_left hN hn]

/-- The horizontal-strip interlacing condition suffices for all
denominator conditions in the coefficient formula. -/
theorem strip_coefficient {d : ℕ} (α ν : Fin d → ℕ) (i : Fin d)
    (hin : ∀ j, α j ≤ ν j) (hstrip : ∀ j k, j < k → ν k ≤ α j)
    (havail : α i < ν i) :
    let a := fun j => (α j : ℝ) - j.val - α i + i.val
    let l := fun j => ν j - α j
    ∏ j, rowFactor a l i j =
      (∏ j, ((ν j : ℝ) - j.val - α i + i.val)) / ∏ j ∈ univ.erase i, a j := by
  let a := fun j => (α j : ℝ) - j.val - α i + i.val
  let l := fun j => ν j - α j
  have hu (j : Fin d) (hne : j ≠ i) (k : ℕ) (hk : k ≤ l j) : a j + k ≠ 0 := by
    have he : (α j : ℝ) + k ≤ ν j := by
      exact_mod_cast (show α j + k ≤ ν j by unfold l at hk; have := hin j; omega)
    unfold a
    rcases lt_or_gt_of_ne hne with hj | hj
    · have hα : (α i : ℝ) ≤ α j := by exact_mod_cast (hin i).trans (hstrip j i hj)
      have hr : (j.val : ℝ) < i.val := by exact_mod_cast (show j.val < i.val from hj)
      linarith [Nat.cast_nonneg (α := ℝ) k]
    · have hα : (ν j : ℝ) ≤ α i := by exact_mod_cast hstrip i j hj
      have hr : (i.val : ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hj)
      linarith
  have ha : ∀ j, j ≠ i → a j ≠ 0 := fun j hj => by simpa using hu j hj 0 (Nat.zero_le _)
  have he (j : Fin d) : a j + (l j : ℝ) = (ν j : ℝ) - j.val - α i + i.val := by
    unfold l a
    rw [Nat.cast_sub (hin j)]
    ring
  have hh := horizontal_strip_ratio a l i (by unfold a; ring) (by unfold l; omega) ha
    (fun j hj k hk => hu j hj k hk.le)
  simp_rw [he] at hh
  exact hh

end FourierSchur.Refinement

end
end

-- C Two Minor
section

/-! # C.2. Exact elimination by ratios of minors

Row and column pivot orders are arbitrary. Extending each list of
eliminated pivots by one coordinate produces the numerator. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoMinor
open Matrix Finset
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] {r b : ℕ}

theorem det_bound (M : Matrix ι ι ℤ) (hM : ∀ i j, |M i j| ≤ 2^b)
    (hr : Fintype.card ι ≤ r) :
    |M.det| ≤ 2^(r*(b+Nat.clog 2 r)) := by
  let m := Fintype.card ι
  have h : (Nat.factorial m:ℤ) ≤ (2^(Nat.clog 2 r):ℤ)^m := by
    exact_mod_cast m.factorial_le_pow.trans (Nat.pow_le_pow_left
      (hr.trans (Nat.le_pow_clog (by decide : 1 < 2) r)) m)
  rw [det_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => ((2:ℤ)^b)^m) ?_).trans ?_
  · intro σ _
    rw [Units.smul_def,zsmul_eq_mul,Int.cast_id,abs_mul,Equiv.Perm.sign_abs,one_mul,Finset.abs_prod]
    simpa [m] using prod_le_prod (s:=univ) (fun i _ => abs_nonneg (M (σ i) i))
      (fun i _ => hM (σ i) i)
  rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [mul_comm,← mul_pow,← pow_add,← pow_mul,mul_comm _ m]
  exact pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right _ hr)

def border (M : Matrix α β ℤ) (i : ι → α) (j : ι → β) (x : α) (y : β) :=
  M.submatrix (Sum.elim i (fun _ : Unit => x)) (Sum.elim j (fun _ : Unit => y))

def rowBlock (M : Matrix α β ℤ) (j : ι → β) (x : α) : Matrix Unit ι ℚ :=
  Matrix.of fun _ k => M x (j k)
def colBlock (M : Matrix α β ℤ) (i : ι → α) (y : β) : Matrix ι Unit ℚ :=
  Matrix.of fun k _ => M (i k) y
def toRat (A : Matrix ι ι ℤ) := A.map fun t => (t : ℚ)

def value (M : Matrix α β ℤ) (i : ι → α) (j : ι → β) (x : α) (y : β) :=
  (M x y : ℚ) - (rowBlock M j x * (toRat (M.submatrix i j))⁻¹ *
    colBlock M i y) () ()

theorem ratio (M : Matrix α β ℤ) (i : ι → α) (j : ι → β) (x : α) (y : β)
    (h : (M.submatrix i j).det ≠ 0) :
    value M i j x y = ((border M i j x y).det:ℚ) / (M.submatrix i j).det := by
  let A := M.submatrix i j
  let B := colBlock M i y
  let C := rowBlock M j x
  let D : Matrix Unit Unit ℚ := Matrix.of fun _ _ => M x y
  have he : toRat (border M i j x y) = fromBlocks (toRat A) B C D := by
    ext p q
    cases p <;> cases q <;> rfl
  have hd : (A.det:ℚ) ≠ 0 := by exact_mod_cast h
  let _ : Invertible (toRat A) := Matrix.invertibleOfIsUnitDet _
    (isUnit_iff_ne_zero.mpr (by rw [Int.cast_det] at hd; exact hd))
  apply (eq_div_iff hd).mpr
  rw [Int.cast_det,Int.cast_det]
  change _ * (toRat A).det = (toRat (border M i j x y)).det
  rw [he,det_fromBlocks₁₁,invOf_eq_nonsing_inv,det_unique (D - C * (toRat A)⁻¹ * B),mul_comm]
  rfl

theorem minor_size (M : Matrix α β ℤ) (i : ι → α) (j : ι → β) (x : α) (y : β)
    (h : (M.submatrix i j).det ≠ 0) (hM : ∀ u v, |M u v| ≤ 2^b) :
    let r := Fintype.card ι
    let limit := (2:ℤ)^((r+1)*(b+Nat.clog 2 (r+1)))
    let p := (border M i j x y).det
    let q := (M.submatrix i j).det
    q ≠ 0 ∧ value M i j x y = (p : ℚ)/q ∧ |p| ≤ limit ∧ |q| ≤ limit := by
  intro r limit p q
  refine ⟨h,ratio M i j x y h,?_,?_⟩
  · apply det_bound (border M i j x y) (b:=b) (fun _ _ => hM _ _)
    simp [r]
  · exact det_bound _ (b:=b) (fun _ _ => hM _ _) (Nat.le_succ r)

/-- Binary denominator clearing for the dyadic input matrix 2⁻ʷ M.
The same integer numerator works, with w additional denominator bits. -/
theorem dyadic (M : Matrix α β ℤ) (i : ι → α) (j : ι → β) (x : α) (y : β)
    (h : (M.submatrix i j).det ≠ 0) (w : ℕ) :
    let t := (2:ℚ)^w
    (M x y:ℚ) / t - ((t⁻¹ • rowBlock M j x) *
       (t⁻¹ • toRat (M.submatrix i j))⁻¹ * (t⁻¹ • colBlock M i y)) () () =
      ((border M i j x y).det:ℚ) / (↑((M.submatrix i j).det * (2:ℤ)^w) : ℚ) := by
  intro t
  have ht : t ≠ 0 := by unfold t; positivity
  let A := toRat (M.submatrix i j)
  have hd : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    unfold A toRat
    rw [← Int.cast_det]
    exact_mod_cast h
  have he : (t⁻¹ • A)⁻¹ = t • A⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_inv_smul₀ ht,Matrix.nonsing_inv_mul A hd]
  unfold A at he
  have hc : (t⁻¹ • rowBlock M j x) * (t • (toRat (M.submatrix i j))⁻¹) =
      rowBlock M j x * (toRat (M.submatrix i j))⁻¹ := by
    rw [Matrix.smul_mul,Matrix.mul_smul,inv_smul_smul₀ ht]
  rw [he,hc,Matrix.mul_smul,
    Matrix.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← div_div,
    ← ratio M i j x y h,value,sub_div]
  simp only [t,div_eq_mul_inv,mul_comm ((2:ℚ)^w)⁻¹]

theorem reduced_ratio (p q : ℤ) (hq : q ≠ 0) :
    let v := (p : ℚ)/q
    |v.num| ≤ |p| ∧ (v.den:ℤ) ≤ |q| := by
  intro v
  have he : v = Rat.divInt p q := Rat.intCast_div_eq_divInt p q
  constructor
  · by_cases hp : p = 0
    · simp [v,hp]
    rw [he,Int.abs_eq_natAbs,Int.abs_eq_natAbs]
    exact Int.ofNat_le.mpr (Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd p hq) hp)
  · have h := Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd p q) hq
    rw [Int.natAbs_natCast] at h
    rw [he,Int.abs_eq_natAbs]
    exact Int.ofNat_le.mpr h

theorem reduced (M : Matrix α β ℤ) (i : ι → α) (j : ι → β) (x : α) (y : β)
    (h : (M.submatrix i j).det ≠ 0) (hM : ∀ u v, |M u v| ≤ 2^b) :
    let r := Fintype.card ι
    let limit := (2:ℤ)^((r+1)*(b+Nat.clog 2 (r+1)))
    let v := value M i j x y
    |v.num| ≤ limit ∧ (v.den:ℤ) ≤ limit := by
  intro r limit v
  have h' := minor_size M i j x y h hM
  unfold v
  rw [h'.2.1]
  have hr := reduced_ratio (border M i j x y).det _ h
  exact ⟨hr.1.trans h'.2.2.1,hr.2.trans h'.2.2.2⟩

end FourierSchur.CTwoMinor

end
end
