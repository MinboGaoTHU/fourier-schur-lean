import FourierSchur.Foundations.CircuitModel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Order.Preorder.Finite

-- Row Cut
section

/-!
# Row cuts and the one-letter deletion law

Indices here are zero-based.  The paper's row i is k+1 in the tail bound.
The law in (D.3) is studied directly as a finite distribution, using (D.5)
for its weights. The representation-theoretic identification with a quantum
measurement is separate.
-/

set_option autoImplicit false
namespace FourierSchur.RowCut
open Finset
noncomputable section

abbrev Shape := ℕ → ℕ

/-- µ interlaces λ, zero padded beyond their respective heights. -/
def Between (lam mu : Shape) : Prop :=
  ∀ i, lam (i + 1) ≤ mu i ∧ mu i ≤ lam i

def lower (k : ℕ) (mu : Shape) : Shape :=
  fun i => if i = k then mu i - 1 else mu i

theorem between_antitone {lam mu : Shape} (h : Between lam mu) : Antitone mu := by
  apply antitone_nat_of_succ_le
  intro i
  exact (h (i+1)).2.trans (h i).1

theorem lower_between {lam mu : Shape} {k : ℕ} (h : Between lam mu)
    (bad : lam (k+1) < mu k) : Between lam (lower k mu) := by
  intro i
  obtain ⟨hl, hr⟩ := h i
  unfold lower
  split
  · subst i
    exact ⟨Nat.le_sub_one_of_lt bad, (Nat.sub_le _ _).trans hr⟩
  · exact ⟨hl, hr⟩

theorem lower_injOn (lam : Shape) (k : ℕ) :
    Set.InjOn (lower k) {mu | lam (k+1) < mu k} := by
  intro mu hmu nu hnu h
  change lam (k+1) < mu k at hmu
  change lam (k+1) < nu k at hnu
  funext i
  have hh := congrFun h i
  unfold lower at hh
  split at hh
  · subst i
    omega
  · exact hh

variable {q : ℝ}

theorem factor_nonneg (hq : 0 ≤ q) (hq' : q ≤ 1) (d : ℕ) :
    0 ≤ 1 - q ^ d := by
  exact sub_nonneg.mpr (pow_le_one₀ hq hq')

theorem factor_mono (hq : 0 ≤ q) (hq' : q ≤ 1) {a b : ℕ} (h : a ≤ b) :
    1 - q ^ a ≤ 1 - q ^ b := by
  exact sub_le_sub_left (pow_le_pow_of_le_one hq hq' h) 1

/-- Telescoping after missing factors are filled in. The bound is in
cross-multiplied form and does not require a continuity argument at q=1. -/
theorem telescope (hq : 0 ≤ q) (hq' : q ≤ 1) (s : Finset ℕ) (f : ℕ → ℕ)
    (hinc : ∀ i ∈ s, ∀ j ∈ s, i < j → f i < f j)
    (b : ℕ) (hl : ∀ i ∈ s, b ≤ f i) :
    (1 - q ^ b) * (∏ i ∈ s, (1 - q ^ (f i + 1))) ≤ ∏ i ∈ s, (1 - q ^ f i) := by
  induction s using Finset.induction_on_min generalizing b with
  | empty => simpa using pow_nonneg hq b
  | @insert a s hmin ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hmin a h)
    have low := hl a (mem_insert_self a s)
    have step := ih (fun i hi j hj => hinc i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
      (f a + 1) (fun j hj => hinc a (mem_insert_self a s) j (mem_insert_of_mem hj) (hmin j hj))
    rw [prod_insert ha, prod_insert ha, ← mul_assoc, mul_assoc]
    exact mul_le_mul (factor_mono hq hq' low) step
      (mul_nonneg (factor_nonneg hq hq' _) (prod_nonneg fun i _ => factor_nonneg hq hq' _))
      (factor_nonneg hq hq' _)

/-- The Weyl numerator factors for fixed upper row i. -/
def row (n : ℕ) (q : ℝ) (mu : Shape) (i : ℕ) : ℝ :=
  ∏ j ∈ Ico (i + 1) n, (1 - q ^ (mu i + j - (mu j + i)))

theorem row_nonneg (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) (mu : Shape) (i : ℕ) :
    0 ≤ row n q mu i := by
  exact prod_nonneg fun _ _ => factor_nonneg hq hq' _

theorem row_other (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) (mu : Shape) {k i : ℕ}
    (hi : i ≠ k) : row n q mu i ≤ row n q (lower k mu) i := by
  apply prod_le_prod (fun _ _ => factor_nonneg hq hq' _)
  intro j _
  apply factor_mono hq hq'
  simp only [lower, if_neg hi]
  split <;> omega

theorem row_self (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) {lam mu : Shape} {k : ℕ}
    (h : Between lam mu) (bad : lam (k+1) < mu k) :
    (1 - q) * row n q mu k ≤ row n q (lower k mu) k := by
  let f (j : ℕ) := mu k - 1 + j - (mu j + k)
  have ht := between_antitone (lower_between h bad)
  have hl : ∀ j ∈ Ico (k+1) n, mu j ≤ mu k - 1 := by
    intro j hj
    have hj' := (mem_Ico.mp hj).1
    have hk : j ≠ k := by omega
    have hx := ht (show k ≤ j by omega)
    simpa [lower, hk] using hx
  have hincr : ∀ i ∈ Ico (k+1) n, ∀ j ∈ Ico (k+1) n, i < j → f i < f j := by
    intro i hi j hj hij
    have h1 := hl i hi
    have h2 := (mem_Ico.mp hi).1
    have h3 := between_antitone h hij.le
    unfold f
    omega
  have hh := telescope hq hq' (Ico (k+1) n) f hincr 1 (by
    intro j hj
    have h1 := hl j hj
    have h2 := (mem_Ico.mp hj).1
    unfold f
    omega)
  have e₁ : row n q mu k = ∏ j ∈ Ico (k+1) n, (1 - q ^ (f j + 1)) := by
    apply prod_congr rfl
    intro j hj
    have h1 := hl j hj
    have h2 := (mem_Ico.mp hj).1
    have he : mu k + j - (mu j + k) = f j + 1 := by unfold f; omega
    rw [he]
  have e₂ : row n q (lower k mu) k = ∏ j ∈ Ico (k+1) n, (1 - q ^ f j) := by
    apply prod_congr rfl
    intro j hj
    have h2 := (mem_Ico.mp hj).1
    simp [lower, f, show j ≠ k by omega]
  rw [e₁, e₂]
  simpa using hh

def den (n : ℕ) (q : ℝ) : ℝ :=
  ∏ i ∈ range n, ∏ j ∈ Ico (i+1) n, (1 - q ^ (j-i))

/-- Alternant specialization (D.5). -/
def Z (n : ℕ) (q : ℝ) (mu : Shape) : ℝ :=
  q ^ (∑ i ∈ range n, i * mu i) * (∏ i ∈ range n, row n q mu i) / den n q

def weight (n : ℕ) (q : ℝ) (mu : Shape) : ℝ :=
  q ^ (∑ i ∈ range n, (i+1) * mu i) * (∏ i ∈ range n, row n q mu i)

/-- Probability formula for deletion of the smallest letter in (D.3). -/
def prob (n : ℕ) (q : ℝ) (lam mu : Shape) : ℝ :=
  q ^ (∑ i ∈ range n, mu i) * Z n q mu / Z (n+1) q lam

theorem prob_eq (n : ℕ) (lam mu : Shape) (q : ℝ) :
    prob n q lam mu = weight n q mu / den n q / Z (n+1) q lam := by
  unfold prob weight
  have ha : (∑ i ∈ range n, (i+1)*mu i) =
      (∑ i ∈ range n, mu i) + ∑ i ∈ range n, i*mu i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [ha, pow_add, mul_assoc, mul_div_assoc, mul_div_assoc, mul_div_assoc]
  rfl

theorem den_nonneg (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) : 0 ≤ den n q := by
  exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => factor_nonneg hq hq' _

theorem Z_nonneg (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) (lam : Shape) :
    0 ≤ Z n q lam := by
  exact div_nonneg (mul_nonneg (pow_nonneg hq _) (prod_nonneg fun _ _ =>
    row_nonneg hq hq' _ _ _)) (den_nonneg hq hq' _)

theorem prob_nonneg (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) (lam mu : Shape) :
    0 ≤ prob n q lam mu := by
  exact div_nonneg (mul_nonneg (pow_nonneg hq _) (Z_nonneg hq hq' _ _)) (Z_nonneg hq hq' _ _)

/-- The factor q^(k+1) is exact. The Weyl correction contributes at most (1-q)⁻¹. -/
theorem weight_ratio (hq : 0 ≤ q) (hq' : q ≤ 1) {n k : ℕ} (hk : k < n)
    {lam mu : Shape} (h : Between lam mu) (bad : lam (k+1) < mu k) :
    (1 - q) * weight n q mu ≤ q ^ (k+1) * weight n q (lower k mu) := by
  have hkm := mem_range.mpr hk
  have he : (∑ i ∈ range n, (i+1)*mu i) =
      k+1 + ∑ i ∈ range n, (i+1)*lower k mu i := by
    rw [← add_sum_erase _ _ hkm, ← add_sum_erase _ (fun i => (i+1)*lower k mu i) hkm,
      ← add_assoc]
    congr 1
    · simp only [lower, if_true]
      conv => lhs; rhs; rw [show mu k = 1 + (mu k - 1) by omega]
      rw [Nat.mul_add, Nat.mul_one]
    · exact sum_congr rfl fun i hi => by simp [lower, (mem_erase.mp hi).1]
  have hp : (1 - q) * (∏ i ∈ range n, row n q mu i) ≤
      ∏ i ∈ range n, row n q (lower k mu) i := by
    rw [← mul_prod_erase _ _ hkm, ← mul_prod_erase _ (row n q (lower k mu)) hkm, ← mul_assoc]
    exact mul_le_mul (row_self hq hq' _ h bad)
      (prod_le_prod (fun i _ => row_nonneg hq hq' _ _ _)
        (fun i hi => row_other hq hq' _ _ (mem_erase.mp hi).1))
      (prod_nonneg fun _ _ => row_nonneg hq hq' _ _ _) (row_nonneg hq hq' _ _ _)
  unfold weight
  rw [he, pow_add, mul_left_comm, ← mul_assoc (q ^ (k+1))]
  exact mul_le_mul_of_nonneg_left hp (mul_nonneg (pow_nonneg hq _) (pow_nonneg hq _))

theorem prob_ratio (hq : 0 ≤ q) (hq' : q ≤ 1) {n k : ℕ} (hk : k < n)
    {lam mu : Shape} (h : Between lam mu) (bad : lam (k+1) < mu k) :
    (1 - q) * prob n q lam mu ≤ q ^ (k+1) * prob n q lam (lower k mu) := by
  rw [prob_eq, prob_eq, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (weight_ratio hq hq' hk h bad) (den_nonneg hq hq' _))
    (Z_nonneg hq hq' _ _)

/-- D.4 tail. The support consists of all interlacing shapes of at most n rows.
Only subnormalization of the finite measure is needed. -/
theorem deletion_tail (hq : 0 ≤ q) (hq' : q < 1) {n k : ℕ} (hk : k < n)
    (lam : Shape) (S : Finset Shape)
    (support : ∀ mu, mu ∈ S ↔ Between lam mu ∧ ∀ i, n ≤ i → mu i = 0)
    (mass : (∑ mu ∈ S, prob n q lam mu) ≤ 1) :
    (∑ mu ∈ S with lam (k+1) < mu k, prob n q lam mu) ≤ q ^ (k+1) / (1-q) := by
  classical
  let T := S.filter fun mu => lam (k+1) < mu k
  have inj : Set.InjOn (lower k) ↑T := by
    exact (lower_injOn lam k).mono (fun mu hmu => (mem_filter.mp hmu).2)
  have sub : T.image (lower k) ⊆ S := by
    intro x hx
    obtain ⟨mu, hmu, rfl⟩ := mem_image.mp hx
    obtain ⟨hm, hb⟩ := mem_filter.mp hmu
    obtain ⟨hint, hz⟩ := (support mu).mp hm
    apply (support _).mpr
    exact ⟨lower_between hint hb, fun i hi => by simp [lower, hz i hi]⟩
  apply (le_div_iff₀ (sub_pos.mpr hq')).mpr
  rw [mul_comm]
  calc
    (1-q) * (∑ mu ∈ T, prob n q lam mu)
      ≤ q ^ (k+1) * (∑ mu ∈ T, prob n q lam (lower k mu)) := by
        rw [mul_sum, mul_sum]
        apply sum_le_sum
        intro mu hmu
        obtain ⟨hm, hb⟩ := mem_filter.mp hmu
        exact prob_ratio hq hq'.le hk ((support mu).mp hm).1 hb
    _ = q ^ (k+1) * ∑ mu ∈ T.image (lower k), prob n q lam mu := by rw [sum_image inj]
    _ ≤ q ^ (k+1) * (1 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq _)
      exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ =>
        prob_nonneg hq hq'.le _ _ _)).trans mass
    _ = _ := mul_one _

/-! ## Last-row factors of (D.4) -/

theorem triangle_succ (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∏ i ∈ range (n+1), ∏ j ∈ Ico (i+1) (n+1), f i j) =
      (∏ i ∈ range n, ∏ j ∈ Ico (i+1) n, f i j) * ∏ i ∈ range n, f i n := by
  rw [prod_range_succ, Ico_eq_empty_of_le le_rfl, prod_empty, mul_one, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  exact prod_Ico_succ_top (mem_range.mp hi) _

theorem factor_pos (hq : 0 ≤ q) (hq' : q < 1) {d : ℕ} (hd : 0 < d) :
    0 < 1 - q ^ d := sub_pos.mpr (pow_lt_one₀ hq hq' hd.ne')

theorem Z_pos (hq : 0 < q) (hq' : q < 1) {lam : Shape} (hl : Antitone lam) (n : ℕ) :
    0 < Z n q lam := by
  apply div_pos
  · apply mul_pos (pow_pos hq _)
    apply prod_pos
    intro i _
    apply prod_pos
    intro j hj
    have h1 := (mem_Ico.mp hj).1
    have h2 := hl (show i ≤ j by omega)
    exact factor_pos hq.le hq' (by omega)
  · apply prod_pos
    intro i _
    apply prod_pos
    intro j hj
    have h1 := (mem_Ico.mp hj).1
    exact factor_pos hq.le hq' (by omega)

def bottom (n : ℕ) (q : ℝ) (lam : Shape) : ℝ :=
  ∏ i ∈ range n, (1 - q ^ (n - i)) / (1 - q ^ (lam i + n - (lam n + i)))

theorem bottom_pos (hq : 0 ≤ q) (hq' : q < 1) {lam : Shape} (hl : Antitone lam)
    (n : ℕ) : 0 < bottom n q lam := by
  apply prod_pos
  intro i hi
  have h1 := mem_range.mp hi
  have h2 := hl h1.le
  exact div_pos (factor_pos hq hq' (by omega)) (factor_pos hq hq' (by omega))

theorem bottom_le_one (hq : 0 ≤ q) (hq' : q < 1) {lam : Shape} (hl : Antitone lam)
    (n : ℕ) : bottom n q lam ≤ 1 := by
  apply prod_le_one
  · intro i _
    exact div_nonneg (factor_nonneg hq hq'.le _) (factor_nonneg hq hq'.le _)
  intro i hi
  have h1 := mem_range.mp hi
  have h2 := hl h1.le
  apply (div_le_one (factor_pos hq hq' (by omega))).mpr
  exact factor_mono hq hq'.le (by omega)

/-- D.5, minimal bottom-letter mass from the principal specialization. -/
theorem bottom_formula (hq : 0 < q) (hq' : q < 1) {lam : Shape} (hl : Antitone lam)
    (n : ℕ) : q ^ (n * lam n) * Z n q lam / Z (n+1) q lam = bottom n q lam := by
  apply (div_eq_iff (Z_pos hq hq' hl (n+1)).ne').mpr
  let u := ∏ i ∈ range n, (1 - q ^ (n - i))
  let v := ∏ i ∈ range n, (1 - q ^ (lam i + n - (lam n + i)))
  have hu : 0 < u := by
    apply prod_pos
    intro i hi
    exact factor_pos hq.le hq' (Nat.sub_pos_of_lt (mem_range.mp hi))
  have hv : 0 < v := by
    apply prod_pos
    intro i hi
    have h1 := mem_range.mp hi
    have h2 := hl h1.le
    exact factor_pos hq.le hq' (by omega)
  have hden : den (n+1) q = den n q * u := triangle_succ n (fun i j => 1 - q ^ (j-i))
  have hnum : (∏ i ∈ range (n+1), row (n+1) q lam i) =
      (∏ i ∈ range n, row n q lam i) * v :=
    triangle_succ n (fun i j => 1 - q ^ (lam i + j - (lam j + i)))
  have hbottom : bottom n q lam = u/v := prod_div_distrib _ _
  rw [hbottom]
  unfold Z
  rw [sum_range_succ, pow_add, hden, hnum]
  have hd : 0 < den n q := by
    apply prod_pos
    intro i _
    apply prod_pos
    intro j hj
    exact factor_pos hq.le hq' (Nat.sub_pos_of_lt (mem_Ico.mp hj).1)
  field_simp

/-- Squared crossing coefficient, written with D = r+1. -/
def crossing (q : ℝ) (r : ℕ) : ℝ :=
  (1-q^r)*(1-q^(r+2))/(1-q^(r+1))^2

theorem crossing_identity (hq : 0 ≤ q) (hq' : q < 1) (r : ℕ) :
    1 - q^r * (1-q)^2 / (1-q^(r+1))^2 = crossing q r := by
  have h := factor_pos hq hq' (Nat.succ_pos r)
  unfold crossing
  field_simp
  rw [pow_succ q r, pow_add q r 2]
  ring

theorem crossing_pos (hq : 0 ≤ q) (hq' : q < 1) {r : ℕ} (hr : 0 < r) :
    0 < crossing q r :=
  div_pos (mul_pos (factor_pos hq hq' hr) (factor_pos hq hq' (by omega)))
    (pow_pos (factor_pos hq hq' (by omega)) _)

theorem crossing_le_one (hq : 0 ≤ q) (hq' : q < 1) (r : ℕ) :
    crossing q r ≤ 1 := by
  rw [← crossing_identity hq hq']
  exact sub_le_self _ (div_nonneg (mul_nonneg (pow_nonneg hq _) (sq_nonneg _)) (sq_nonneg _))

/-! ## Exceptional width and the uncancelled diagonal factors -/

/-- Taking out the rectangle of width v leaves fewer than u/2 nonempty
rows. If v=w the excess is empty, so only the other branch is needed. -/
theorem excess_height {u v M : ℕ} (hu : 0 < u) (hcap : 2*M ≤ u*v)
    (lam : Shape) (hm : ∑ i ∈ range u, lam i ≤ M) :
    2 * #{i ∈ range u | v < lam i} < u := by
  let S := (range u).filter fun i => v < lam i
  have hs : S.card * (v+1) ≤ M := by
    calc
      _ = ∑ _ ∈ S, (v+1) := by simp
      _ ≤ ∑ i ∈ S, lam i := sum_le_sum fun _ h => (mem_filter.mp h).2
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => Nat.zero_le _)).trans hm
  change 2 * S.card < u
  by_contra! h
  have hp := Nat.mul_le_mul_right (v+1) h
  rw [Nat.mul_assoc 2] at hp
  rw [Nat.mul_add u, Nat.mul_one] at hp
  omega

theorem residual_gap {u d h : ℕ} (hd : 8*d ≤ u) (hh : 2*h < u) :
    2*d ≤ u-2*d+1-h ∧ u ≤ 4*(u-2*d+1-h) := by omega

/-- The exceptional mass of a product is bounded by the sum of the single
factor exceptions. The factors are allowed to exceed one. -/
theorem product_loss {ι : Type*} (s : Finset ι) (x : ι → ℝ) {b : ℝ}
    (_hb : 0 ≤ b) (hb' : b ≤ 1) (hx : ∀ i ∈ s, 1-b ≤ x i) :
    1 - ∏ i ∈ s, x i ≤ (s.card : ℝ)*b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hx a (mem_insert_self _ _)
    have h2 : ∀ i ∈ s, 1-b ≤ x i := fun i hi => hx i (mem_insert_of_mem hi)
    have h3 := ih h2
    have h4 : 0 ≤ ∏ i ∈ s, x i := prod_nonneg fun i hi => (sub_nonneg.mpr hb').trans (h2 i hi)
    rw [prod_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have h5 := mul_le_mul_of_nonneg_right h1 h4
    have h6 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hb')
    have h7 := mul_nonneg (show 0 ≤ (s.card : ℝ) by positivity) (sq_nonneg b)
    linarith

/-- Product estimate for (5.8). The hook exponents for the shorter alphabet
are at least d; for the longer alphabet the exponents are positive. -/
theorem hook_loss {ι : Type*} (hq : 0 ≤ q) (hq' : q < 1) (s : Finset ι)
    (a b : ι → ℕ) {d : ℕ} (ha : ∀ i ∈ s, d ≤ a i) (hb : ∀ i ∈ s, 0 < b i) :
    1 - (∏ i ∈ s, (1-q^(a i))/(1-q^(b i))) ≤ (s.card : ℝ)*q^d := by
  apply product_loss _ _ (pow_nonneg hq _) (pow_le_one₀ hq hq'.le)
  intro i hi
  apply (le_div_iff₀ (factor_pos hq hq' (hb i hi))).mpr
  exact (mul_le_of_le_one_right (factor_nonneg hq hq'.le _)
    (sub_le_self 1 (pow_nonneg hq _))).trans (factor_mono hq hq'.le (ha i hi))

/-- Uncancelled factors of (D.4) are bounded from both sides. The
cross-multiplied proof avoids an asymptotic logarithm estimate. -/
theorem ratio_control {a b e : ℝ} (he : 0 ≤ e) (hs : e ≤ 1/2)
    (ha : 1-e ≤ a) (ha' : a ≤ 1) (hb : 1-e ≤ b) (hb' : b ≤ 1) :
    |a/b - 1| ≤ 2*e := by
  have hp : 0 < b := by linarith
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hp]
    nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hp]
    nlinarith

theorem factor_ratio {ι κ : Type} (hq : 0 ≤ q) (hq' : q < 1)
    (S : Finset ι) (T : Finset κ) (f : ι → ℕ) (g : κ → ℕ) {d N : ℕ}
    (hf : ∀ i ∈ S, d ≤ f i) (hg : ∀ j ∈ T, d ≤ g j)
    (hs : S.card ≤ N) (ht : T.card ≤ N) (hsmall : (N:ℝ)*q^d ≤ 1/2) :
    |(∏ i ∈ S, (1-q^(f i))) / (∏ j ∈ T, (1-q^(g j))) - 1| ≤ 2*((N:ℝ)*q^d) := by
  have bound {α : Type} (A : Finset α) (x : α → ℕ) (hx : ∀ i ∈ A, d ≤ x i)
      (hc : A.card ≤ N) : 1 - (N:ℝ)*q^d ≤ ∏ i ∈ A, (1-q^(x i)) := by
    have h := product_loss A (fun i => 1-q^(x i)) (pow_nonneg hq d)
      (pow_le_one₀ hq hq'.le) (fun i hi => factor_mono hq hq'.le (hx i hi))
    have h' := mul_le_mul_of_nonneg_right (show (A.card:ℝ) ≤ N by exact_mod_cast hc)
      (pow_nonneg hq d)
    linarith
  refine ratio_control (by positivity) hsmall (bound S f hf hs) ?_ (bound T g hg ht) ?_
  all_goals
    exact prod_le_one (fun _ _ => factor_nonneg hq hq'.le _)
      (fun _ _ => sub_le_self 1 (pow_nonneg hq _))

/-- Signed products of square roots left after the common rows cancel in
(D.4). Exponents may repeat, so the two lists are indexed independently. -/
def DiagonalEntry (q : ℝ) (d N : ℕ) (x : ℝ) : Prop :=
  0 ≤ x ∧ ∃ (m n : ℕ) (f g : ℕ → ℕ), m ≤ N ∧ n ≤ N ∧
    (∀ i ∈ range m, d ≤ f i) ∧ (∀ i ∈ range n, d ≤ g i) ∧
    x^2 = (∏ i ∈ range m, (1-q^(f i))) / (∏ j ∈ range n, (1-q^(g j)))

theorem entry_close (hq : 0 ≤ q) (hq' : q < 1) {d N : ℕ}
    (hsmall : (N:ℝ)*q^d ≤ 1/2) {x : ℝ} (hx : DiagonalEntry q d N x) :
    |x - 1| ≤ 2*((N:ℝ)*q^d) := by
  obtain ⟨hx, m, n, f, g, hm, hn, hf, hg, he⟩ := hx
  have h := factor_ratio hq hq' (range m) (range n) f g hf hg
    (by simpa using hm : (range m).card ≤ N) (by simpa using hn) hsmall
  rw [← he, show x^2 - 1 = (x-1)*(x+1) by ring, abs_mul, abs_of_nonneg (show 0 ≤ x+1 by linarith)] at h
  exact (le_mul_of_one_le_right (abs_nonneg _) (show 1 ≤ x+1 by linarith)).trans h

section Operators

variable {X Y : Type} [Fintype X] [Fintype Y]

abbrev Words (X : Type) := EuclideanSpace ℂ X

def diagonal (a : X → ℝ) (ψ : Words X) : Words X :=
  WithLp.toLp 2 fun i => a i • ψ i

theorem diagonal_error {b : ℝ} (hb : 0 ≤ b) (a : X → ℝ) (ha : ∀ i, |a i - 1| ≤ b)
    (ψ : Words X) : ‖diagonal a ψ - ψ‖ ≤ b * ‖ψ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _)), mul_pow,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, mul_sum]
  apply sum_le_sum
  intro i _
  change ‖a i • ψ i - ψ i‖ ^ 2 ≤ b ^ 2 * ‖ψ i‖ ^ 2
  rw [show a i • ψ i - ψ i = (a i - 1) • ψ i by rw [sub_smul, one_smul],
    norm_smul, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ha i) _) (sq_nonneg _)

/-- The norm comparison after imposing all prefix matches, including the
trivial large-error branch. -/
theorem matched_bound (hq : 0 ≤ q) (hq' : q < 1) {d N : ℕ}
    (U V : Words X →L[ℂ] Words Y) (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1)
    (a : X → ℝ) (b : Y → ℝ) (ha : ∀ i, DiagonalEntry q d N (a i))
    (hb : ∀ j, DiagonalEntry q d N (b j))
    (hrel : ∀ ψ, diagonal b (U ψ) = V (diagonal a ψ)) :
    ‖U-V‖ ≤ 4*((N:ℝ)*q^d) := by
  by_cases hl : (N:ℝ)*q^d ≤ 1/2
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro ψ hψ
    let e := 2*((N:ℝ)*q^d)
    have he : 0 ≤ e := by unfold e; positivity
    have h1 := diagonal_error he b (fun j => entry_close hq hq' hl (hb j)) (U ψ)
    have h2 := diagonal_error he a (fun i => entry_close hq hq' hl (ha i)) ψ
    have h3 := U.le_of_opNorm_le hu ψ
    rw [hψ, one_mul] at h3
    rw [hψ, mul_one] at h2
    have h4 := V.le_of_opNorm_le hv (diagonal a ψ - ψ)
    rw [map_sub, one_mul] at h4
    change ‖U ψ - V ψ‖ ≤ _
    apply (norm_sub_le_norm_sub_add_norm_sub _ (diagonal b (U ψ)) _).trans
    rw [norm_sub_rev, hrel]
    rw [hrel] at h1
    have h5 := h1.trans (mul_le_of_le_one_right he h3)
    unfold e at h5 h2
    linarith
  · exact (norm_sub_le U V).trans (by linarith)

theorem chain_estimate {E : Type*} [NormedAddCommGroup E] (x : ℕ → E)
    (n : ℕ) (e : ℝ) (h : ∀ j < n, ‖x j - x (j+1)‖ ≤ e) :
    ‖x 0 - x n‖ ≤ (n:ℝ) * e := by
  rw [← dist_eq_norm]
  apply (dist_le_range_sum_dist x n).trans
  apply (sum_le_sum (g := fun _ => e) (fun j hj => by
    rw [dist_eq_norm]
    exact h j (mem_range.mp hj))).trans
  simp

theorem coarse_root {x z : ℝ} (n : ℕ) (hx : x^2 ≤ (n:ℝ)*z)
    (hz : 0 ≤ z) : x ≤ ((n:ℝ)+1)*Real.sqrt z := by
  have hpos : 0 ≤ ((n:ℝ)+1)*Real.sqrt z := by positivity
  have hsq : (n:ℝ) ≤ ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : x^2 ≤ (((n:ℝ)+1)*Real.sqrt z)^2 := by
    rw [mul_pow, Real.sq_sqrt hz]
    exact hx.trans (mul_le_mul_of_nonneg_right hsq hz)
  exact le_of_sq_le_sq h2 hpos

/-- The local data of the row comparison. Each matching filter has a
squared error budget coming from the one-letter tails; at the end the maps
intertwine with positive diagonals assembled from the uncancelled factors. -/
def Comparison (q : ℝ) (d r K N : ℕ) (U V : Words X →L[ℂ] Words Y) : Prop :=
  ∃ (F G : ℕ → Words X →L[ℂ] Words Y) (a : X → ℝ) (b : Y → ℝ),
    F 0 = U ∧ G 0 = V ∧
    (∀ j < K, ‖F j - F (j+1)‖^2 ≤ (r:ℝ)*(q^d/(1-q))) ∧
    (∀ j < K, ‖G j - G (j+1)‖^2 ≤ (r:ℝ)*(q^d/(1-q))) ∧
    ‖F K‖ ≤ 1 ∧ ‖G K‖ ≤ 1 ∧
    (∀ i, DiagonalEntry q d N (a i)) ∧ (∀ j, DiagonalEntry q d N (b j)) ∧
    ∀ ψ, diagonal b (F K ψ) = G K (diagonal a ψ)

/-- Explicit row-cut estimate from the filter data and the hook formula.
K counts the filters, N the numerator or denominator factors, and h the
rows appended. In (5.7), h=s-u, K,N=O(M²) and r≤2M. -/
theorem row_cut_bound (hq : 0 ≤ q) (hq' : q < 1) {d r K N h : ℕ}
    (A : ℕ → Words X →L[ℂ] Words Y)
    (step : ∀ i < h, Comparison q d r K N (A i) (A (i+1)))
    {ι : Type*} (S : Finset ι) (f g : ι → ℕ)
    (hf : ∀ i ∈ S, d ≤ f i) (hg : ∀ i ∈ S, 0 < g i)
    (W : Words X →L[ℂ] Words Y)
    (width : ‖W‖^2 ≤ 1 - (∏ i ∈ S, (1-q^(f i))/(1-q^(g i)))) :
    ‖A 0 - A h‖ + ‖W‖ ≤
      ((h:ℝ) * (2*K*((r:ℝ)+1) + 4*N) + ((S.card:ℝ)+1)) * Real.sqrt (q^d/(1-q)) := by
  let z := q^d/(1-q)
  have hz : 0 ≤ z := div_nonneg (pow_nonneg hq _) (sub_nonneg.mpr hq'.le)
  have hp : q^d ≤ z := by
    apply (le_div_iff₀ (sub_pos.mpr hq')).mpr
    exact mul_le_of_le_one_right (pow_nonneg hq _) (sub_le_self 1 hq)
  have hs : q^d ≤ Real.sqrt z := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hz, sq]
    exact (mul_le_of_le_one_right (pow_nonneg hq _) (pow_le_one₀ hq hq'.le)).trans hp
  have hw := coarse_root S.card
    ((width.trans (hook_loss hq hq' S f g hf hg)).trans
      (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))) hz
  have ha : ‖A 0 - A h‖ ≤ (h:ℝ) * ((2*K*((r:ℝ)+1) + 4*N)*Real.sqrt z) := by
    apply chain_estimate
    intro i hi
    obtain ⟨F,G,a,b,hF,hG,hf',hg',hU,hV,ha,hb,hr⟩ := step i hi
    rw [← hF, ← hG]
    have hf0 := chain_estimate F K _ (fun j hj => coarse_root r (hf' j hj) hz)
    have hg0 := chain_estimate G K _ (fun j hj => coarse_root r (hg' j hj) hz)
    have hm := (matched_bound hq hq' (F K) (G K) hU hV a b ha hb hr).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N)) (by norm_num))
    apply (norm_sub_le_norm_sub_add_norm_sub _ (F K) _).trans
    apply (add_le_add hf0 (norm_sub_le_norm_sub_add_norm_sub _ (G K) _)).trans
    rw [norm_sub_rev (G K)]
    linarith
  apply (add_le_add ha hw).trans
  unfold z
  exact le_of_eq (by ring)

end Operators

/-! ## Evaluating the principal specialization -/

theorem triangle_range (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∏ i : Fin n, ∏ j ∈ Ioi i, f i.val j.val) =
      ∏ i ∈ range n, ∏ j ∈ Ico (i+1) n, f i j := by
  rw [← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro i _
  apply prod_bij (fun j _ => j.val)
  · intro j hj
    exact mem_Ico.mpr ⟨mem_Ioi.mp hj, j.isLt⟩
  · intro i _ j _ hij
    exact Fin.ext hij
  · intro j hj
    obtain ⟨ha,hb⟩ := mem_Ico.mp hj
    exact ⟨⟨j,hb⟩, mem_Ioi.mpr ha, rfl⟩
  · intro j _
    rfl

theorem triangle_incoming (n : ℕ) (f : ℕ → ℝ) :
    (∏ i ∈ range n, ∏ j ∈ Ico (i+1) n, f j) = ∏ j ∈ range n, f j ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [triangle_succ n (fun _ j => f j), ih, prod_range_succ, prod_const, card_range]

def roots (n : ℕ) (q : ℝ) (lam : Shape) (i : ℕ) : ℝ :=
  q ^ (lam i + (n - 1 - i))

theorem vandermonde_eval (n : ℕ) (q : ℝ) {lam : Shape} (hl : Antitone lam) :
    (Matrix.vandermonde (fun i : Fin n => roots n q lam i.val)).det =
    (∏ j ∈ range n, roots n q lam j ^ j) * (∏ i ∈ range n, row n q lam i) := by
  rw [Matrix.det_vandermonde, triangle_range n (fun i j => roots n q lam j - roots n q lam i),
    ← triangle_incoming, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold row
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  obtain ⟨h1,h2⟩ := mem_Ico.mp hj
  have h3 := hl (show i ≤ j by omega)
  unfold roots
  rw [mul_sub, mul_one, ← pow_add]
  congr 2
  omega

theorem root_shift (n : ℕ) (q : ℝ) (lam : Shape) :
    (∏ j ∈ range n, roots n q lam j ^ j) =
      (∏ j ∈ range n, roots n q 0 j ^ j) * q ^ (∑ i ∈ range n, i*lam i) := by
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [roots, Pi.zero_apply, zero_add, ← pow_mul, ← pow_add]
  congr 1
  ring

theorem vandermonde_zero (n : ℕ) (q : ℝ) :
    (Matrix.vandermonde (fun i : Fin n => roots n q 0 i.val)).det =
    (∏ j ∈ range n, roots n q 0 j ^ j) * den n q := by
  rw [vandermonde_eval n q (show Antitone (0 : Shape) from fun _ _ _ => le_rfl)]
  simp [row, den]

theorem den_pos (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) : 0 < den n q := by
  apply prod_pos
  intro i _
  apply prod_pos
  intro j hj
  exact factor_pos hq hq' (Nat.sub_pos_of_lt (mem_Ico.mp hj).1)

theorem vandermonde_zero_pos (n : ℕ) (hq : 0 < q) (hq' : q < 1) :
    0 < (Matrix.vandermonde (fun i : Fin n => roots n q 0 i.val)).det := by
  rw [vandermonde_zero]
  exact mul_pos (prod_pos fun _ _ => pow_pos (pow_pos hq _) _) (den_pos hq.le hq' n)

theorem vandermonde_quotient (n : ℕ) (hq : 0 < q) (_hq' : q < 1)
    {lam : Shape} (hl : Antitone lam) :
    (Matrix.vandermonde (fun i : Fin n => roots n q lam i.val)).det /
      (Matrix.vandermonde (fun i : Fin n => roots n q 0 i.val)).det = Z n q lam := by
  rw [vandermonde_zero, vandermonde_eval n q hl, root_shift, mul_assoc]
  exact mul_div_mul_left _ _ (prod_pos fun _ _ => pow_pos (pow_pos hq _) _).ne'

/-- Scalar diagonal of the partial trace of T (I ⊗ D) for a fixed letter.
Here t q = t⁻¹, i.e. q=t⁻². -/
theorem partial_trace {t : ℝ} (hq : t*q = t⁻¹) (i : ℕ) :
    t*q^i + (t-t⁻¹) * (∑ j ∈ range i, q^j) = t := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, pow_succ, ← hq]
    rw [← hq] at ih
    linarith

/-- The scalar specialization of (5.7) in terms of t. -/
theorem row_exponent {t : ℝ} (ht : 1 < t) (d : ℕ) :
    Real.sqrt (((t⁻¹)^2)^d / (1-(t⁻¹)^2)) = (t⁻¹)^d / Real.sqrt (1-(t⁻¹)^2) := by
  have ht' : 0 ≤ t⁻¹ := inv_nonneg.mpr (by linarith)
  rw [Real.sqrt_div (by positivity), ← pow_mul, Nat.mul_comm, pow_mul, Real.sqrt_sq (by positivity)]

open FourierSchur.Branching

def trunc (n : ℕ) (lam : Shape) (i : Fin n) : ℕ := lam i.val

def pad {n : ℕ} (m : Fin n → ℕ) (i : ℕ) : ℕ := if h : i < n then m ⟨i,h⟩ else 0

theorem trunc_pad {n : ℕ} (m : Fin n → ℕ) : trunc n (pad m) = m := by
  ext i
  simp [trunc, pad]

theorem pad_trunc {n : ℕ} {m : Shape} (hm : ∀ i, n ≤ i → m i = 0) :
    pad (trunc n m) = m := by
  ext i
  by_cases hi : i < n
  · simp [pad, trunc, hi]
  · simp [pad, hi, hm i (by omega)]

theorem pad_antitone {n : ℕ} {m : Fin n → ℕ} (hm : Antitone m) : Antitone (pad m) := by
  intro i j hij
  by_cases hj : j < n
  · have hi : i < n := by omega
    simp only [pad, dif_pos hj, dif_pos hi]
    exact hm hij
  · simp [pad, hj]

def revVars (n : ℕ) (q : ℝ) (i : Fin n) : ℝ := q ^ i.rev.val

theorem alternant_eval (n : ℕ) (lam : Shape) (q : ℝ) :
    alternant (trunc n lam) (revVars n q) =
      ((Equiv.Perm.sign (@Fin.revPerm n) : ℤ) : ℝ) *
        (Matrix.vandermonde (fun i : Fin n => roots n q lam i.val)).det := by
  have h : alternantMatrix (trunc n lam) (revVars n q) =
      ((Matrix.vandermonde (fun i : Fin n => roots n q lam i.val)).transpose).submatrix
        Fin.revPerm id := by
    ext i j
    simp only [alternantMatrix, Matrix.of_apply, revVars, trunc, Matrix.submatrix_apply,
      Matrix.transpose_apply, Fin.revPerm_apply, id_eq, Matrix.vandermonde_apply, roots,
      ← pow_mul]
    rw [mul_comm]
  unfold alternant
  rw [h, Matrix.det_permute, Matrix.det_transpose]

theorem principal_specialization (n : ℕ) (hq : 0 < q) (hq' : q < 1)
    {lam : Shape} (hl : Antitone lam) :
    schur (trunc n lam) (revVars n q) = Z n q lam := by
  have hs : ((Equiv.Perm.sign (@Fin.revPerm n) : ℤ) : ℝ) ≠ 0 :=
    (Units.map (Int.castRingHom ℝ).toMonoidHom (Equiv.Perm.sign (@Fin.revPerm n))).ne_zero
  have h0 : alternant 0 (revVars n q) ≠ 0 := by
    change alternant (trunc n 0) (revVars n q) ≠ 0
    rw [alternant_eval]
    exact mul_ne_zero hs (vandermonde_zero_pos n hq hq').ne'
  rw [schur_quotient (trunc n lam) (fun _ _ h => hl h) _ h0, alternant_eval]
  have he : (0 : Fin n → ℕ) = trunc n 0 := rfl
  rw [he, alternant_eval, mul_div_mul_left _ _ hs]
  exact vandermonde_quotient n hq hq' hl

theorem schur_homogeneous (n : ℕ) (m : Fin n → ℕ) (x : Fin n → ℝ) (a : ℝ) :
    schur m (fun i => a * x i) = a ^ (∑ i, m i) * schur m x := by
  induction n with
  | zero => simp [schur]
  | succ n ih =>
    conv_lhs => rw [schur]
    conv_rhs => rw [schur]
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    have hle : (∑ i, t i) ≤ ∑ i, m i := by
      rw [Fin.sum_univ_castSucc]
      exact (sum_le_sum (fun i _ => (mem_below.mp ht i).2)).trans (Nat.le_add_right _ _)
    rw [stripWeight_eq ht, stripWeight_eq ht, mul_pow, ih t (fun i => x i.castSucc)]
    rw [show a ^ (∑ i, m i) =
        a ^ ((∑ i, m i) - ∑ i, t i) * a ^ (∑ i, t i) by
          rw [← pow_add, Nat.sub_add_cancel hle]]
    ring

theorem Z_branch (n : ℕ) (hq : 0 < q) (hq' : q < 1) {lam : Shape} (hl : Antitone lam) :
    Z (n+1) q lam =
      ∑ m ∈ below (trunc (n+1) lam), q^(∑ i, m i) * Z n q (pad m) := by
  rw [← principal_specialization _ hq hq' hl, schur]
  apply sum_congr rfl
  intro m hm
  have h1 : revVars (n+1) q (Fin.last n) = 1 := by simp [revVars]
  have h2 : (fun i : Fin n => revVars (n+1) q i.castSucc) = fun i => q * revVars n q i := by
    ext i
    simp [revVars]
    rw [show n - i.val = n - (i.val+1) + 1 by omega, pow_succ']
  have ha : Antitone (trunc (n+1) lam) := fun _ _ h => hl h
  have hb := pad_antitone (dominant_below ha hm)
  rw [h1, h2, schur_homogeneous, ← principal_specialization n hq hq' hb, trunc_pad,
    stripWeight_eq hm, one_pow, one_mul]

def supportSet (n : ℕ) (lam : Shape) : Finset Shape := by
  classical
  exact (below (trunc (n+1) lam)).image pad

theorem supportSet_iff {n : ℕ} {lam : Shape} (hz : ∀ i, n+1 ≤ i → lam i = 0)
    (mu : Shape) : mu ∈ supportSet n lam ↔ Between lam mu ∧ ∀ i, n ≤ i → mu i = 0 := by
  classical
  unfold supportSet
  rw [mem_image]
  constructor
  · rintro ⟨m,hm,rfl⟩
    constructor
    · intro i
      by_cases hi : i < n
      · simpa [pad, hi, trunc] using (mem_below.mp hm ⟨i,hi⟩)
      · simp [pad, hi, hz (i+1) (by omega)]
    · intro i hi
      simp [pad, not_lt.mpr hi]
  · rintro ⟨hb,hz'⟩
    refine ⟨trunc n mu, mem_below.mpr ?_, pad_trunc hz'⟩
    intro i
    exact hb i.val

theorem prob_sum (n : ℕ) (hq : 0 < q) (hq' : q < 1) {lam : Shape} (hl : Antitone lam) :
    ∑ mu ∈ supportSet n lam, prob n q lam mu = 1 := by
  classical
  have hi : Function.Injective (@pad n) := Function.LeftInverse.injective (trunc_pad (n:=n))
  unfold supportSet prob
  rw [sum_image hi.injOn, ← sum_div, div_eq_iff (Z_pos hq hq' hl (n+1)).ne', one_mul,
    Z_branch n hq hq' hl]
  apply sum_congr rfl
  intro m _
  rw [← Fin.sum_univ_eq_sum_range]
  simp [pad]

/-- Full normalized interlacing-law bound of (D.3), with no normalization
or support hypotheses beyond the partition itself. -/
theorem residual_tail (hq : 0 < q) (hq' : q < 1) {n k : ℕ} (hk : k < n)
    {lam : Shape} (hl : Antitone lam) (hz : ∀ i, n+1 ≤ i → lam i = 0) :
    (∑ mu ∈ supportSet n lam with lam (k+1) < mu k, prob n q lam mu) ≤ q ^ (k+1) / (1-q) :=
  deletion_tail hq.le hq' hk lam (supportSet n lam) (supportSet_iff hz) (prob_sum n hq hq' hl).le

def ascVars (n : ℕ) (q : ℝ) (i : Fin n) : ℝ := q ^ i.val

theorem alternant_eval_asc (n : ℕ) (lam : Shape) (q : ℝ) :
    alternant (trunc n lam) (ascVars n q) =
        (Matrix.vandermonde (fun i : Fin n => roots n q lam i.val)).det := by
  have h : alternantMatrix (trunc n lam) (ascVars n q) =
      (Matrix.vandermonde (fun i : Fin n => roots n q lam i.val)).transpose := by
    ext i j
    simp only [alternantMatrix, Matrix.of_apply, ascVars, trunc, Matrix.transpose_apply,
      Matrix.vandermonde_apply, roots, ← pow_mul]
    rw [mul_comm]
  unfold alternant
  rw [h, Matrix.det_transpose]

theorem principal_specialization_asc (n : ℕ) (hq : 0 < q) (hq' : q < 1)
    {lam : Shape} (hl : Antitone lam) :
    schur (trunc n lam) (ascVars n q) = Z n q lam := by
  have h0 : alternant 0 (ascVars n q) ≠ 0 := by
    change alternant (trunc n 0) (ascVars n q) ≠ 0
    rw [alternant_eval_asc]
    exact (vandermonde_zero_pos n hq hq').ne'
  rw [schur_quotient (trunc n lam) (fun _ _ h => hl h) _ h0, alternant_eval_asc]
  have he : (0 : Fin n → ℕ) = trunc n 0 := rfl
  rw [he, alternant_eval_asc]
  exact vandermonde_quotient n hq hq' hl

/-- Deletion in the opposite direction, retaining all letters except the
largest. The exponent is n times the number of deleted cells. -/
def largeProb (n : ℕ) (q : ℝ) (lam mu : Shape) : ℝ :=
  q ^ (n * ((∑ i ∈ range (n+1), lam i) - (∑ i ∈ range n, mu i))) *
      Z n q mu / Z (n+1) q lam

theorem largeProb_sum (n : ℕ) (hq : 0 < q) (hq' : q < 1) {lam : Shape}
    (hl : Antitone lam) : ∑ mu ∈ supportSet n lam, largeProb n q lam mu = 1 := by
  classical
  have hi : Function.Injective (@pad n) := Function.LeftInverse.injective (trunc_pad (n:=n))
  unfold supportSet largeProb
  rw [sum_image hi.injOn, ← sum_div, div_eq_iff (Z_pos hq hq' hl (n+1)).ne', one_mul,
    ← principal_specialization_asc (n+1) hq hq' hl, schur]
  apply sum_congr rfl
  intro m hm
  have ha : Antitone (trunc (n+1) lam) := fun _ _ h => hl h
  have hb := pad_antitone (dominant_below ha hm)
  rw [stripWeight_eq hm, ← principal_specialization_asc n hq hq' hb, trunc_pad,
    ← Fin.sum_univ_eq_sum_range lam, ← Fin.sum_univ_eq_sum_range (pad m), pow_mul]
  simp [ascVars, trunc, pad]
  exact Or.inl rfl

theorem largeProb_min (n : ℕ) (hq : 0 < q) (hq' : q < 1) {lam : Shape}
    (hl : Antitone lam) :
    largeProb n q lam lam = bottom n q lam := by
  rw [largeProb, sum_range_succ, Nat.add_sub_cancel_left]
  exact bottom_formula hq hq' hl n

theorem largeProb_min_padded (n : ℕ) (hq : 0 < q) (hq' : q < 1) {lam : Shape}
    (hl : Antitone lam) :
    largeProb n q lam (pad (trunc n lam)) = bottom n q lam := by
  have ha : Antitone (trunc n lam) := fun _ _ h => hl h
  have he : Z n q (pad (trunc n lam)) = Z n q lam := by
    rw [← principal_specialization n hq hq' (pad_antitone ha), trunc_pad,
      principal_specialization n hq hq' hl]
  have hs : ∑ i ∈ range n, pad (trunc n lam) i = ∑ i ∈ range n, lam i := by
    apply sum_congr rfl
    intro i hi
    simp [pad, trunc, mem_range.mp hi]
  rw [largeProb, he, hs]
  exact largeProb_min n hq hq' hl

def mismatch (b k : ℕ) (mu : Shape) : ℝ := if mu k = b then 0 else 1

theorem mismatch_step (hq : 0 < q) (hq' : q < 1) {n k : ℕ} (hk : k < n)
    {lam : Shape} (hl : Antitone lam) (hz : ∀ i, n+1 ≤ i → lam i = 0) (b : ℕ) :
    (∑ mu ∈ supportSet n lam, prob n q lam mu * mismatch b k mu) ≤
      mismatch b (k+1) lam + q^(k+1)/(1-q) := by
  by_cases he : lam (k+1) = b
  · subst b
    rw [show mismatch (lam (k+1)) (k+1) lam = 0 by simp [mismatch], zero_add]
    apply le_trans _ (residual_tail hq hq' hk hl hz)
    rw [sum_filter]
    apply sum_le_sum
    intro mu hmu
    have hh := (((supportSet_iff hz mu).mp hmu).1 k).1
    rcases hh.eq_or_lt with he|he
    · simp [mismatch, he]
    · simp [mismatch, he.ne', he]
  · have hq0 := div_nonneg (pow_nonneg hq.le (k+1)) (sub_nonneg.mpr hq'.le)
    rw [show mismatch b (k+1) lam = 1 by simp [mismatch, he]]
    apply le_add_of_le_of_nonneg _ hq0
    rw [← prob_sum n hq hq' hl]
    apply sum_le_sum
    intro mu _
    apply mul_le_of_le_one_right (prob_nonneg hq.le hq'.le _ _ _)
    unfold mismatch
    split <;> norm_num

/-- Iterated smallest-letter deletion. Each transition is the explicit
D.3 law. The argument applies to arbitrary mixtures of paths. -/
theorem mismatch_steps (hq : 0 < q) (hq' : q < 1) {n k r : ℕ} (hk : k+r < n)
    (S : ℕ → Finset Shape) (p : ℕ → Shape → ℝ)
    (hp : ∀ j < r, ∀ mu ∈ S j, 0 ≤ p j mu)
    (hm : ∀ j < r, ∑ mu ∈ S j, p j mu = 1)
    (hs : ∀ j < r, ∀ mu ∈ S j, Antitone mu ∧ ∀ i, n-j ≤ i → mu i = 0)
    (ht : ∀ j < r, ∀ f : Shape → ℝ,
      ∑ mu ∈ S (j+1), p (j+1) mu * f mu =
      ∑ lam ∈ S j, p j lam * ∑ mu ∈ supportSet (n-(j+1)) lam,
        prob (n-(j+1)) q lam mu * f mu)
    (b : ℕ) :
    (∑ mu ∈ S r, p r mu * mismatch b k mu) ≤
      (∑ mu ∈ S 0, p 0 mu * mismatch b (k+r) mu) + (r:ℝ)*(q^(k+1)/(1-q)) := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    have ih' := ih (k:=k+1) (by omega)
      (fun j hj => hp j (by omega)) (fun j hj => hm j (by omega))
      (fun j hj => hs j (by omega)) (fun j hj => ht j (by omega))
    rw [ht r (by omega) (mismatch b k)]
    apply le_trans (b := ∑ lam ∈ S r, p r lam *
        (mismatch b (k+1) lam + q^(k+1)/(1-q)))
    · apply sum_le_sum
      intro lam hla
      apply mul_le_mul_of_nonneg_left _ (hp r (by omega) lam hla)
      obtain ⟨hl,hz⟩ := hs r (by omega) lam hla
      exact mismatch_step hq hq' (by omega : k < n-(r+1)) hl (fun i hi => hz i (by omega)) b
    · simp only [mul_add, sum_add_distrib, ← sum_mul, hm r (by omega), one_mul]
      have hq1 := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right
          (pow_le_pow_of_le_one hq.le hq'.le (Nat.le_succ (k+1))) (sub_nonneg.mpr hq'.le))
        (Nat.cast_nonneg (α:=ℝ) r)
      rw [show k+1+r = k+r.succ by omega] at ih'
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact add_le_add (ih'.trans (add_le_add le_rfl hq1)) le_rfl

/-! ## The content product in (5.8) -/

def hookRow (q : ℝ) (n i b : ℕ) : ℝ :=
  ∏ k ∈ range b, (1-q^(n+k-i))

def hook (q : ℝ) (n h : ℕ) (lam : Shape) : ℝ :=
  ∏ i ∈ range h, hookRow q n i (lam i)

theorem hookRow_pos (hq : 0 ≤ q) (hq' : q < 1) {n i : ℕ} (hi : i < n)
    (b : ℕ) : 0 < hookRow q n i b := by
  apply prod_pos
  intro k _
  exact factor_pos hq hq' (by omega)

theorem hook_pos (hq : 0 ≤ q) (hq' : q < 1) {h n : ℕ} (hh : h ≤ n)
    (lam : Shape) : 0 < hook q n h lam :=
  prod_pos fun _ hi => hookRow_pos hq hq' ((mem_range.mp hi).trans_le hh) _

theorem hookRow_shift (hq : 0 ≤ q) (hq' : q < 1) {n i : ℕ} (hi : i < n) (b : ℕ) :
    hookRow q n i b / hookRow q (n+1) i b =
      (1-q^(n-i))/(1-q^(b+n-i)) := by
  apply (div_eq_div_iff (hookRow_pos hq hq' (show i < n+1 by omega) _).ne'
    (factor_pos hq hq' (by omega)).ne').mpr
  have h := prod_range_succ' (fun k => (1-q^(n+k-i))) b
  rw [prod_range_succ] at h
  have he (k : ℕ) : n+(k+1) = n+1+k := by omega
  rw [Nat.add_comm b n, mul_comm (1-q^(n-i))]
  have he' : (fun k => 1-q^(n+(k+1)-i)) = fun k => 1-q^(n+1+k-i) := by
    funext k
    rw [he k]
  rw [he', Nat.add_zero] at h
  exact h

theorem hook_shift (hq : 0 ≤ q) (hq' : q < 1) {h n : ℕ} (hh : h ≤ n) {lam : Shape}
    (hz : ∀ i, h ≤ i → lam i = 0) :
    hook q n h lam / hook q (n+1) h lam = bottom n q lam := by
  unfold hook bottom
  rw [← prod_div_distrib]
  apply Eq.trans _ (prod_subset (range_mono hh) ?_)
  · apply prod_congr rfl
    intro i hi
    rw [hz n hh, zero_add]
    exact hookRow_shift hq hq' ((mem_range.mp hi).trans_le hh) _
  · intro i hi hi'
    have hm := mem_range.mp hi
    have hl : h ≤ i := le_of_not_gt (mt mem_range.mpr hi')
    rw [hz n hh, hz i hl, zero_add, zero_add]
    exact div_self (factor_pos hq hq' (by omega)).ne'

theorem hook_ratio (hq : 0 < q) (hq' : q < 1) {h j c : ℕ} (hh : h ≤ j) (hj : j ≤ c)
    {lam : Shape} (hl : Antitone lam) (hz : ∀ i, h ≤ i → lam i = 0) :
    Z j q lam / Z c q lam = hook q j h lam / hook q c h lam := by
  induction c, hj using Nat.le_induction with
  | base =>
    rw [div_self (Z_pos hq hq' hl j).ne', div_self (hook_pos hq.le hq' hh lam).ne']
  | succ c hc ih =>
    have he := bottom_formula hq hq' hl c
    rw [hz c (hh.trans hc), mul_zero, pow_zero, one_mul, ← hook_shift hq.le hq' (hh.trans hc) hz] at he
    rw [← div_mul_div_cancel₀ (Z_pos hq hq' hl c).ne', ih, he,
      div_mul_div_cancel₀ (hook_pos hq.le hq' (hh.trans hc) lam).ne']

theorem hook_bound (hq : 0 < q) (hq' : q < 1) {h j c : ℕ} (hh : h ≤ j) (hj : j ≤ c)
    {lam : Shape} (hl : Antitone lam) (hz : ∀ i, h ≤ i → lam i = 0) :
    1 - Z j q lam / Z c q lam ≤ ((∑ i ∈ range h, lam i) : ℝ) * q^(j+1-h) := by
  rw [hook_ratio hq hq' hh hj hl hz]
  unfold hook hookRow
  rw [prod_sigma', prod_sigma', ← prod_div_distrib]
  let S : Finset (Σ _ : ℕ, ℕ) := (range h).sigma fun i => range (lam i)
  have hcard : S.card = ∑ i ∈ range h, lam i := by simp [S]
  rw [← Nat.cast_sum, ← hcard]
  apply hook_loss hq.le hq' S (fun x => j + x.2 - x.1) (fun x => c + x.2 - x.1)
  · intro x hx
    have hi := mem_range.mp (mem_sigma.mp hx).1
    omega
  · intro x hx
    have hi := mem_range.mp (mem_sigma.mp hx).1
    omega

/-! ## Matching original and residual row lengths -/

section Matching

variable {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J] [DecidableEq J]

def mask (a : X → J) (j : J) (ψ : Words X) : Words X :=
  WithLp.toLp 2 fun i => if a i = j then ψ i else 0

/-- Equality of the tested lengths on input and output. -/
def IsFilter (a : X → J) (b : Y → J) (U F : Words X →L[ℂ] Words Y) : Prop :=
  ∀ (ψ : Words X) (y : Y), F ψ y = U (mask a (b y) ψ) y

/-- Diagonal pullback of the projectors Q_j. Entries are probabilities
of the observed output label conditional on an input basis vector. -/
def DiagonalLaw (b : Y → J) (U : Words X →L[ℂ] Words Y) (p : X → J → ℝ) : Prop :=
  ∀ j (ψ : Words X), (∑ y with b y = j, ‖U ψ y‖^2) = ∑ i, p i j * ‖ψ i‖^2

theorem filter_loss {a : X → J} {b : Y → J} {U F : Words X →L[ℂ] Words Y}
    {p : X → J → ℝ} (hf : IsFilter a b U F) (hd : DiagonalLaw b U p)
    (ψ : Words X) :
    ‖(U-F) ψ‖^2 = ∑ i, (∑ j with a i ≠ j, p i j) * ‖ψ i‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, ← sum_fiberwise_of_maps_to (g:=b)
    (t:=univ) (fun y _ => mem_univ (b y))]
  trans ∑ j, ∑ i, p i j * ‖(ψ - mask a j ψ) i‖^2
  · apply sum_congr rfl
    intro j _
    rw [← hd]
    apply sum_congr rfl
    intro y hy
    change ‖U ψ y - F ψ y‖ ^ 2 = _
    rw [map_sub, hf, (mem_filter.mp hy).2]
    rfl
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_filter, sum_mul]
    apply sum_congr rfl
    intro j _
    by_cases h : a i = j
    · simp [mask,h]
    · simp [mask,h]

theorem filter_bound {a : X → J} {b : Y → J} {U F : Words X →L[ℂ] Words Y}
    {p : X → J → ℝ} (hf : IsFilter a b U F) (hd : DiagonalLaw b U p)
    {e : ℝ} (he : 0 ≤ e) (hp : ∀ i, (∑ j with a i ≠ j, p i j) ≤ e) :
    ‖U-F‖^2 ≤ e := by
  have h : ‖U-F‖ ≤ Real.sqrt e := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
    intro ψ hψ
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt he, filter_loss hf hd]
    have hsum : (∑ i, ‖ψ i‖^2) = 1 := by
      rw [← PiLp.norm_sq_eq_of_L2, hψ, one_pow]
    apply le_trans (b := ∑ i, e * ‖ψ i‖^2)
    · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hp i) (sq_nonneg _)
    · rw [← mul_sum, hsum, mul_one]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt he)

theorem filter_contract {a : X → J} {b : Y → J} {U F : Words X →L[ℂ] Words Y}
    (hf : IsFilter a b U F) : ‖F‖ ≤ ‖U‖ := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
  intro ψ hψ
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
    ← sum_fiberwise_of_maps_to (g:=b) (t:=univ) (fun y _ => mem_univ (b y))]
  have hsum : (∑ j, ‖mask a j ψ‖^2) = 1 := by
    simp_rw [PiLp.norm_sq_eq_of_L2]
    rw [sum_comm]
    trans ∑ i, ‖ψ i‖^2
    · apply sum_congr rfl
      intro i _
      simp [mask, apply_ite norm, ite_pow]
    rw [← PiLp.norm_sq_eq_of_L2, hψ, one_pow]
  apply le_trans (b := ∑ j, ‖U‖^2 * ‖mask a j ψ‖^2)
  · apply sum_le_sum
    intro j _
    rw [← mul_pow]
    apply le_trans _ (pow_le_pow_left₀ (norm_nonneg _) (U.le_opNorm (mask a j ψ)) 2)
    rw [PiLp.norm_sq_eq_of_L2]
    apply le_trans (b:= ∑ y with b y = j, ‖U (mask a j ψ) y‖^2)
    · apply sum_le_sum
      intro y hy
      rw [hf, (mem_filter.mp hy).2]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  · rw [← mul_sum, hsum, mul_one]

theorem mask_add {Z I : Type} [DecidableEq I] (a : Z → I) (j : I) (ψ φ : Words Z) :
    mask a j (ψ+φ) = mask a j ψ + mask a j φ := by
  ext i
  by_cases h : a i = j <;> simp [mask,h]

theorem mask_smul {Z I : Type} [DecidableEq I] (a : Z → I) (j : I) (z : ℂ) (ψ : Words Z) :
    mask a j (z • ψ) = z • mask a j ψ := by
  ext i
  by_cases h : a i = j <;> simp [mask,h]

def oneFilter (a : X → J) (b : Y → J) (U : Words X →L[ℂ] Words Y) :
    Words X →L[ℂ] Words Y :=
  LinearMap.toContinuousLinearMap {
    toFun := fun ψ => WithLp.toLp 2 (fun y => U (mask a (b y) ψ) y)
    map_add' := by
      intro x y
      ext i
      simp [mask_add]
    map_smul' := by
      intro z x
      ext i
      simp [mask_smul] }

theorem oneFilter_spec {I : Type} [DecidableEq I] (a : X → I) (b : Y → I) (U : Words X →L[ℂ] Words Y) :
    IsFilter a b U (oneFilter a b U) := by
  intro x y
  rfl

theorem oneFilter_sub {I : Type} [DecidableEq I] (a : X → I) (b : Y → I) (U V : Words X →L[ℂ] Words Y) :
    oneFilter a b (U-V) = oneFilter a b U - oneFilter a b V := by
  ext ψ y
  rfl

/-- Prefix filters are applied on the outside, so their operator-norm
contractivity applies directly to the next increment. -/
def filters (a : ℕ → X → J) (b : ℕ → Y → J) : ℕ →
    (Words X →L[ℂ] Words Y) → (Words X →L[ℂ] Words Y)
  | 0, U => U
  | n+1, U => filters a b n (oneFilter (a n) (b n) U)

theorem filters_contract (a : ℕ → X → J) (b : ℕ → Y → J) (n : ℕ)
    (U : Words X →L[ℂ] Words Y) : ‖filters a b n U‖ ≤ ‖U‖ := by
  induction n generalizing U with
  | zero => exact le_rfl
  | succ n ih =>
    rw [filters]
    exact (ih _).trans (filter_contract (oneFilter_spec _ _ U))

theorem filters_sub {I : Type} [DecidableEq I] (a : ℕ → X → I) (b : ℕ → Y → I) (n : ℕ)
    (U V : Words X →L[ℂ] Words Y) :
    filters a b n (U-V) = filters a b n U - filters a b n V := by
  induction n generalizing U V with
  | zero => rfl
  | succ n ih => rw [filters, filters, filters, oneFilter_sub, ih]

theorem filters_step (a : ℕ → X → J) (b : ℕ → Y → J) (n : ℕ)
    (U : Words X →L[ℂ] Words Y) {p : X → J → ℝ} (hd : DiagonalLaw (b n) U p)
    {e : ℝ} (he : 0 ≤ e) (hp : ∀ i, (∑ j with a n i ≠ j, p i j) ≤ e) :
    ‖filters a b n U - filters a b (n+1) U‖^2 ≤ e := by
  rw [show filters a b (n+1) U = filters a b n (oneFilter (a n) (b n) U) by rfl, ← filters_sub]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (filters_contract _ _ _ _) 2)
  exact filter_bound (oneFilter_spec _ _ U) hd he hp

theorem comparison_of_diagonal_laws (hq : 0 ≤ q) (hq' : q < 1) {d r K N : ℕ}
    (U V : Words X →L[ℂ] Words Y) (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1)
    (a : ℕ → X → J) (b : ℕ → Y → J) (p p' : ℕ → X → J → ℝ)
    (hd : ∀ j < K, DiagonalLaw (b j) U (p j))
    (hd' : ∀ j < K, DiagonalLaw (b j) V (p' j))
    (hp : ∀ n < K, ∀ i, (∑ j with a n i ≠ j, p n i j) ≤ (r:ℝ)*(q^d/(1-q)))
    (hp' : ∀ n < K, ∀ i, (∑ j with a n i ≠ j, p' n i j) ≤ (r:ℝ)*(q^d/(1-q)))
    (s : X → ℝ) (t : Y → ℝ) (hs : ∀ i, DiagonalEntry q d N (s i))
    (ht : ∀ j, DiagonalEntry q d N (t j))
    (hrel : ∀ ψ, diagonal t (filters a b K U ψ) = filters a b K V (diagonal s ψ)) :
    Comparison q d r K N U V := by
  have h0 : 0 ≤ (r:ℝ)*(q^d/(1-q)) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (pow_nonneg hq _) (sub_nonneg.mpr hq'.le))
  exact ⟨fun n => filters a b n U, fun n => filters a b n V, s, t, rfl, rfl,
    fun j hj => filters_step a b j U (hd j hj) h0 (hp j hj),
    fun j hj => filters_step a b j V (hd' j hj) h0 (hp' j hj),
    (filters_contract a b K U).trans hu, (filters_contract a b K V).trans hv, hs, ht, hrel⟩

end Matching

/-! ## Row-pair amplitudes and their factor count -/

/-- A product with N numerator and N denominator factors, as in (D.4). -/
def Ratio (q : ℝ) (d N : ℕ) (x : ℝ) : Prop :=
  ∃ f g : ℕ → ℕ, (∀ i < N, d ≤ f i) ∧ (∀ i < N, d ≤ g i) ∧
    x = (∏ i ∈ range N, (1-q^(f i))) / (∏ j ∈ range N, (1-q^(g j)))

theorem ratio_one (q : ℝ) (d : ℕ) : Ratio q d 0 1 := by
  exact ⟨id, id, by simp, by simp, by simp⟩

theorem ratio_single {d a b : ℕ} (q : ℝ) (ha : d ≤ a) (hb : d ≤ b) :
    Ratio q d 1 ((1-q^a)/(1-q^b)) := by
  exact ⟨fun _ => a, fun _ => b, fun _ _ => ha, fun _ _ => hb, by simp⟩

def join (m : ℕ) (f g : ℕ → ℕ) (i : ℕ) := if i < m then f i else g (i-m)

theorem join_prod (q : ℝ) (m n : ℕ) (f g : ℕ → ℕ) :
    (∏ i ∈ range (m+n), (1-q^(join m f g i))) =
      (∏ i ∈ range m, (1-q^(f i))) * (∏ j ∈ range n, (1-q^(g j))) := by
  rw [prod_range_add]
  congr 1
  · apply prod_congr rfl
    intro i hi
    simp [join, mem_range.mp hi]
  · apply prod_congr rfl
    intro i _
    simp [join]

theorem ratio_mul {d m n : ℕ} {x y : ℝ} (hx : Ratio q d m x) (hy : Ratio q d n y) :
    Ratio q d (m+n) (x*y) := by
  obtain ⟨f,g,hf,hg,rfl⟩ := hx
  obtain ⟨r,s,hr,hs,rfl⟩ := hy
  refine ⟨join m f r, join m g s, ?_, ?_, ?_⟩
  · intro i hi
    unfold join
    split
    · exact hf i (by omega)
    · exact hr _ (by omega)
  · intro i hi
    unfold join
    split
    · exact hg i (by omega)
    · exact hs _ (by omega)
  · rw [join_prod, join_prod, div_mul_div_comm]

theorem ratio_prod {d : ℕ} {ι : Type*} (S : Finset ι) (f : ι → ℝ) (c : ι → ℕ)
    (hf : ∀ i ∈ S, Ratio q d (c i) (f i)) :
    Ratio q d (∑ i ∈ S, c i) (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ratio_one q d
  | @insert a S ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact ratio_mul (hf a (mem_insert_self _ _)) (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem ratio_sqrt (hq : 0 ≤ q) (hq' : q < 1) {d m N : ℕ} (hd : 0 < d) {x : ℝ}
    (hx : Ratio q d m x) (hN : m ≤ N) : DiagonalEntry q d N (Real.sqrt x) := by
  obtain ⟨f,g,hf,hg,rfl⟩ := hx
  refine ⟨Real.sqrt_nonneg _,m,m,f,g,hN,hN,fun _ hi => hf _ (mem_range.mp hi),
    fun _ hi => hg _ (mem_range.mp hi),Real.sq_sqrt ?_⟩
  exact (div_pos (prod_pos fun _ hi => factor_pos hq hq' (hd.trans_le (hf _ (mem_range.mp hi))))
    (prod_pos fun _ hi => factor_pos hq hq' (hd.trans_le (hg _ (mem_range.mp hi))))).le

/-- Entry times in the upper and bottom rows are zero-based.
A crossing is a pair in inverted order. -/
def inversions (l b : ℕ) (u v : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  ((range l) ×ˢ (range b)).filter fun p => v p.2 < u p.1

theorem inversions_card (l b : ℕ) (u v : ℕ → ℕ) :
    (inversions l b u v).card ≤ l*b := by
  unfold inversions
  apply le_trans (card_filter_le _ _)
  simp

theorem inverted_lt {l b : ℕ} {u v : ℕ → ℕ} (hu : Monotone u)
    (hv : ∀ j < b, u j < v j) {p : ℕ × ℕ} (hp : p ∈ inversions l b u v) :
    p.2 < p.1 := by
  obtain ⟨hmem,hle⟩ := mem_filter.mp hp
  have hhi := hv p.2 (mem_range.mp (mem_product.mp hmem).2)
  exact lt_of_not_ge fun h => (not_lt_of_ge (hu h)) (hhi.trans hle)

def crossings (q : ℝ) (d l b : ℕ) (u v : ℕ → ℕ) : ℝ :=
  ∏ p ∈ inversions l b u v, crossing q (d + p.1 - p.2 - 1)

theorem crossings_ratio {d l b D : ℕ} (q : ℝ) (hd : D ≤ d) {u v : ℕ → ℕ}
    (hu : Monotone u) (hv : ∀ j < b, u j < v j) :
    Ratio q D (2*(inversions l b u v).card) (crossings q d l b u v) := by
  let S := inversions l b u v
  have he : 2*S.card = ∑ _ ∈ S, (2:ℕ) := by simp [mul_comm]
  rw [he]
  apply ratio_prod
  intro p hp
  have h := inverted_lt hu hv hp
  let r := d + p.1 - p.2 - 1
  have hr : D ≤ r := by unfold r; omega
  have hprod := ratio_mul (ratio_single q hr (show D ≤ r+1 by omega))
    (ratio_single q (show D ≤ r+2 by omega) (show D ≤ r+1 by omega))
  rw [div_mul_div_comm, ← sq] at hprod
  exact hprod

def initialPair (q : ℝ) (d l b : ℕ) : ℝ :=
  (1-q^d)*(1-q^(l+d-b))/(1-q^(l+d))^2

theorem initialPair_ratio {d l b D : ℕ} (q : ℝ) (hd : D ≤ d) (hb : b ≤ l) :
    Ratio q D 2 (initialPair q d l b) := by
  have h := ratio_mul (ratio_single q hd (show D ≤ l+d by omega))
    (ratio_single q (show D ≤ l+d-b by omega) (show D ≤ l+d by omega))
  rw [div_mul_div_comm, ← sq] at h
  exact h

/-- The explicit two-row scalar, including crossings in both words. -/
def pairWeight (q : ℝ) (d l b : ℕ) (u v u' v' : ℕ → ℕ) : ℝ :=
  initialPair q d l b * crossings q d l b u v * crossings q d l b u' v'

theorem pairWeight_count {d l b D : ℕ} (q : ℝ) (hd : D ≤ d) (hb : b ≤ l)
    {u v u' v' : ℕ → ℕ} (hu : Monotone u) (hu' : Monotone u')
    (hv : ∀ j < b, u j < v j) (hv' : ∀ j < b, u' j < v' j) :
    ∃ n ≤ 2 + 4*l*b, Ratio q D n (pairWeight q d l b u v u' v') := by
  refine ⟨_, ?_, ratio_mul (ratio_mul (initialPair_ratio q hd hb)
    (crossings_ratio (l:=l) q hd hu hv)) (crossings_ratio (l:=l) q hd hu' hv')⟩
  have hp := inversions_card l b u v
  have hp' := inversions_card l b u' v'
  rw [Nat.mul_assoc 4]
  omega

/-- With both bottom rows placed last the squared coefficient
p(λ⁻)²/p(λ) splits into the initial two-row factors. -/
theorem initial_pair_formula (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ)
    {lam : Shape} (hl : Antitone lam) :
    bottom n q (pad (trunc n lam)) ^ 2 / bottom n q lam =
      ∏ i ∈ range n, initialPair q (n-i) (lam i) (lam n) := by
  unfold bottom
  rw [← prod_pow, ← prod_div_distrib]
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have h1 := hl hi'.le
  have ha := factor_pos hq hq' (show 0 < n-i by omega)
  have hb := factor_pos hq hq' (show 0 < lam i + (n-i) by omega)
  have hc := factor_pos hq hq' (show 0 < lam i + (n-i) - lam n by omega)
  have h0 : pad (trunc n lam) n = 0 := by simp [pad]
  have hi0 : pad (trunc n lam) i = lam i := by simp [pad, trunc, hi']
  rw [h0, hi0, zero_add, initialPair]
  rw [show lam i + n - i = lam i + (n-i) by omega,
    show lam i + n - (lam n + i) = lam i + (n-i) - lam n by omega]
  field_simp

theorem cancel_match {a b p r c : ℝ} {x y : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (h₁ : a^2 = c*p) (h₂ : b^2 = c*r)
    (hxy : a • x = b • y) : Real.sqrt p • x = Real.sqrt r • y := by
  have h1 := congrArg Real.sqrt h₁
  have h2 := congrArg Real.sqrt h₂
  rw [Real.sqrt_sq ha, Real.sqrt_mul hc.le] at h1
  rw [Real.sqrt_sq hb, Real.sqrt_mul hc.le] at h2
  rw [h1, h2, mul_smul, mul_smul] at hxy
  exact smul_right_injective ℂ (Real.sqrt_pos.mpr hc).ne' hxy

theorem diagonal_from_rows {ι : Type} (hq : 0 ≤ q) (hq' : q < 1) {D : ℕ} (hD : 0 < D)
    (S : Finset ι) (f : ι → ℝ) (l : ι → ℕ) (b : ℕ)
    (hf : ∀ i ∈ S, ∃ n ≤ 2+4*l i*b, Ratio q D n (f i)) :
    DiagonalEntry q D (2*S.card + 4*b*(∑ i ∈ S, l i)) (Real.sqrt (∏ i ∈ S, f i)) := by
  classical
  have he : ∀ i, ∃ n, i ∈ S → n ≤ 2+4*l i*b ∧ Ratio q D n (f i) := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨n, hn, h⟩ := hf i hi
      exact ⟨n, fun _ => ⟨hn,h⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  let c := fun i => Classical.choose (he i)
  have hc (i : ι) (hi : i ∈ S) : c i ≤ 2+4*l i*b ∧ Ratio q D (c i) (f i) :=
    Classical.choose_spec (he i) hi
  apply ratio_sqrt hq hq' hD (ratio_prod S f c (fun i hi => (hc i hi).2))
  apply le_trans (sum_le_sum (fun i hi => (hc i hi).1))
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_sum]
  apply add_le_add
  · exact le_of_eq (Nat.mul_comm _ _)
  · apply sum_le_sum
    intro i _
    exact le_of_eq (by ring)

/-- From a label-dependent hook loss to an operator-norm estimate on
superpositions. Different input labels may use different excess shapes. -/
theorem width_operator {X Y : Type} [Fintype X] [Fintype Y]
    (hq : 0 < q) (hq' : q < 1) {d M : ℕ}
    (W : Words X →L[ℂ] Words Y) (p : X → ℝ)
    (hd : ∀ ψ, ‖W ψ‖^2 = ∑ i, p i * ‖ψ i‖^2)
    (hw : ∀ i, ∃ (lam : Shape) (h j c : ℕ), h ≤ j ∧ j ≤ c ∧ d ≤ j+1-h ∧
      Antitone lam ∧ (∀ t, h ≤ t → lam t = 0) ∧ (∑ k ∈ range h, lam k) ≤ M ∧
      p i ≤ 1 - Z j q lam / Z c q lam) :
    ‖W‖^2 ≤ (M:ℝ)*q^d := by
  have hp (i : X) : p i ≤ (M:ℝ)*q^d := by
    obtain ⟨lam,h,j,c,hh,hj,hg,hl,hz,hm,hw'⟩ := hw i
    apply (hw'.trans (hook_bound hq hq' hh hj hl hz)).trans
    exact mul_le_mul (by exact_mod_cast hm) (pow_le_pow_of_le_one hq.le hq'.le hg)
      (pow_nonneg hq.le _) (Nat.cast_nonneg _)
  have he : 0 ≤ (M:ℝ)*q^d := by positivity
  have h : ‖W‖ ≤ Real.sqrt ((M:ℝ)*q^d) := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
    intro ψ hψ
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt he, hd]
    apply le_trans (b := ∑ i, ((M:ℝ)*q^d) * ‖ψ i‖^2)
    · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hp i) (sq_nonneg _)
    rw [← mul_sum, ← PiLp.norm_sq_eq_of_L2, hψ, one_pow, mul_one]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt he)

end
end FourierSchur.RowCut

end

-- Row Tableaux
section

/-! Semistandard tableaux of padded row lengths. Removing all occurrences of
the last letter gives one interlacing shape and an arbitrary smaller tableau. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RowTableaux
open Branching
open scoped Classical
variable {d : ℕ}

abbrev Rows (l : Fin d → ℕ) :=
  {t : ∀ i, Fin (l i) → Fin d // ∀ i i' j j', i ≤ i' → j.val ≤ j'.val →
    t i j ≤ t i' j' ∧ (i < i' → t i j < t i' j')}

theorem row_le {l : Fin (d+1) → ℕ} (hl : Antitone l) (t : Rows l) (i : Fin (d+1))
    (j : Fin (l i)) : i ≤ t.val i j := by
  induction i using Fin.induction with
  | zero => exact Fin.zero_le _
  | succ i ih =>
    let a : Fin (l i.castSucc) := ⟨j.val,j.isLt.trans_le (hl (Fin.castSucc_le_succ i))⟩
    exact show i.val + 1 ≤ _ from (ih a).trans_lt
      ((t.property _ _ a j (Fin.castSucc_le_succ i) le_rfl).2 Fin.castSucc_lt_succ)

variable {l : Fin (d+1) → ℕ} {m : Fin d → ℕ}

def cut (t : Rows l) (i : Fin d) : ℕ :=
  (Finset.univ.filter fun j => (t.val i.castSucc j).val < d).card

theorem cut_iff (t : Rows l) (i : Fin d) (j : Fin (l i.castSucc)) :
    j.val < cut t i ↔ (t.val i.castSucc j).val < d :=
  Fin.lt_card_filter_univ_iff_apply_of_imp _ fun a b h h' =>
    lt_of_le_of_lt (show (t.val i.castSucc b).val ≤ (t.val i.castSucc a).val from
      (t.property _ _ b a le_rfl h).1) h'

theorem cut_below (hl : Antitone l) (t : Rows l) : cut t ∈ below l := by
  apply mem_below.mpr
  intro i
  constructor
  · by_contra! h
    let j : Fin (l i.succ) := ⟨cut t i,h⟩
    let a : Fin (l i.castSucc) := ⟨cut t i,h.trans_le (hl (Fin.castSucc_le_succ i))⟩
    have hh := (t.property _ _ a j (Fin.castSucc_le_succ i) le_rfl).2 Fin.castSucc_lt_succ
    exact lt_irrefl _ ((cut_iff t i a).mpr (hh.trans_le (Fin.le_last _)))
  · exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)

def erase (hl : Antitone l) (t : Rows l) : Rows (cut t) :=
  ⟨fun i j =>
    let a : Fin (l i.castSucc) := ⟨j.val,j.isLt.trans_le (mem_below.mp (cut_below hl t) i).2⟩
    ⟨(t.val i.castSucc a).val,(cut_iff t i a).mp j.isLt⟩, by
      intro i i' j j' hi hj
      have hh := t.property i.castSucc i'.castSucc
        ⟨j.val,j.isLt.trans_le (mem_below.mp (cut_below hl t) i).2⟩
        ⟨j'.val,j'.isLt.trans_le (mem_below.mp (cut_below hl t) i').2⟩
        (Fin.castSucc_le_castSucc_iff.mpr hi) hj
      exact ⟨hh.1,fun h => hh.2 (Fin.castSucc_lt_castSucc_iff.mpr h)⟩⟩

def put (l : Fin (d+1) → ℕ) (t : Rows m) (i : Fin (d+1)) (j : Fin (l i)) : Fin (d+1) :=
  if hi : i.val < d then
    if hj : j.val < m ⟨i.val,hi⟩ then (t.val ⟨i.val,hi⟩ ⟨j.val,hj⟩).castSucc
    else Fin.last d
  else Fin.last d

theorem put_cast (l : Fin (d+1) → ℕ) (t : Rows m) (i : Fin d) (j : Fin (l i.castSucc)) :
    put l t i.castSucc j = if h : j.val < m i then (t.val i ⟨j.val,h⟩).castSucc
      else Fin.last d := by
  simp [put]

theorem put_last (l : Fin (d+1) → ℕ) (t : Rows m) (j : Fin (l (Fin.last d))) :
    put l t (Fin.last d) j = Fin.last d := by simp [put]

theorem put_mono (hl : Antitone l) (hm : m ∈ below l) (t : Rows m)
    (i i' : Fin (d+1)) (j : Fin (l i)) (j' : Fin (l i')) (hi : i ≤ i') (hj : j.val ≤ j'.val) :
    put l t i j ≤ put l t i' j' ∧ (i < i' → put l t i j < put l t i' j') := by
  rcases hi.eq_or_lt with h|h
  · subst i'
    refine ⟨?_,fun h' => (lt_irrefl _ h').elim⟩
    induction i using Fin.lastCases with
    | last => rw [put_last,put_last]
    | cast i =>
      rw [put_cast,put_cast]
      split_ifs with a b c
      · exact Fin.castSucc_le_castSucc_iff.mpr (t.property _ _ _ _ le_rfl hj).1
      · exact Fin.le_last _
      · exact (a (hj.trans_lt c)).elim
      · exact le_rfl
  · suffices hh : put l t i j < put l t i' j' from ⟨hh.le,fun _ => hh⟩
    have ha : i.val < d := h.trans_le (Fin.le_last _)
    let a : Fin d := ⟨i.val,ha⟩
    have hb : j.val < m a := (hj.trans_lt j'.isLt).trans_le
      ((hl (show a.succ ≤ i' from h)).trans (mem_below.mp hm a).1)
    rw [put, dif_pos ha, dif_pos hb]
    conv_rhs => rw [put]
    split_ifs with hi' hj'
    · exact Fin.castSucc_lt_castSucc_iff.mpr ((t.property _ _ _ _ h.le hj).2 h)
    · exact Fin.castSucc_lt_last _
    · exact Fin.castSucc_lt_last _

def fill (hl : Antitone l) (m : ↥(below l)) (t : Rows m.val) : Rows l :=
  ⟨put l t,put_mono hl m.property t⟩

theorem cut_fill (hl : Antitone l) (m : ↥(below l)) (t : Rows m.val) :
    cut (fill hl m t) = m.val := by
  funext i
  have he (j : Fin (l i.castSucc)) :
      ((fill hl m t).val i.castSucc j).val < d ↔ j.val < m.val i := by
    change (put l t i.castSucc j).val < d ↔ _
    rw [put_cast]
    split <;> simp_all
  unfold cut
  simp_rw [he]
  rw [Fin.card_filter_val_lt, min_eq_right (mem_below.mp m.property i).2]

theorem fill_bijective (hl : Antitone l) :
    Function.Bijective (fun p : Σ m : ↥(below l), Rows m.val => fill hl p.1 p.2) := by
  constructor
  · rintro ⟨m,t⟩ ⟨m',u⟩ h
    change fill hl m t = fill hl m' u at h
    have hm : m = m' := Subtype.ext ((cut_fill hl m t).symm.trans
      ((congrArg cut h).trans (cut_fill hl m' u)))
    subst m'
    suffices he : t = u from congrArg (Sigma.mk m) he
    apply Subtype.ext
    funext i j
    let a : Fin (l i.castSucc) := ⟨j.val,j.isLt.trans_le (mem_below.mp m.property i).2⟩
    have hh : put l t i.castSucc a = put l u i.castSucc a :=
      congrArg (fun v : Rows l => v.val i.castSucc a) h
    rw [put_cast,put_cast,dif_pos (show a.val < m.val i from j.isLt),dif_pos j.isLt] at hh
    exact Fin.ext (congrArg (@Fin.val (d+1)) hh)
  · intro t
    refine ⟨⟨⟨cut t,cut_below hl t⟩,erase hl t⟩,?_⟩
    apply Subtype.ext
    funext i j
    change put l (erase hl t) i j = t.val i j
    induction i using Fin.lastCases with
    | last =>
      rw [put_last]
      exact le_antisymm (row_le hl t _ _) (Fin.le_last _)
    | cast i =>
      rw [put_cast]
      split
      · rfl
      · rename_i h
        exact le_antisymm (le_of_not_gt (fun hh => h ((cut_iff t i j).mpr hh))) (Fin.le_last _)

variable {R : Type*} [CommRing R]

def value {n : ℕ} {a : Fin n → ℕ} (x : Fin n → R) (t : Rows a) : R :=
  ∏ i, ∏ j, x (t.val i j)

theorem prod_piece {a b : ℕ} (h : a ≤ b) (x : Fin a → R) (y : R) :
    (∏ j : Fin b, if hj : j.val < a then x ⟨j.val,hj⟩ else y) =
      (∏ j, x j) * y ^ (b - a) := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.prod_univ_add]
  simp [Fin.val_castAdd, Fin.val_natAdd]

theorem value_fill (hl : Antitone l) (m : ↥(below l)) (t : Rows m.val)
    (x : Fin (d+1) → R) :
    value x (fill hl m t) = stripWeight l m.val (x (Fin.last d)) *
      value (fun i => x i.castSucc) t := by
  have h (i : Fin d) :
      (∏ j, x (put l t i.castSucc j)) =
        (∏ j, x (t.val i j).castSucc) * x (Fin.last d) ^ (l i.castSucc - m.val i) := by
    simp_rw [put_cast,apply_dite x]
    exact prod_piece (mem_below.mp m.property i).2 (fun j => x (t.val i j).castSucc) _
  unfold value fill
  dsimp only
  rw [Fin.prod_univ_castSucc]
  simp_rw [h,put_last]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,stripWeight]
  ac_rfl

theorem sum_value {n : ℕ} (a : Fin n → ℕ) (ha : Antitone a) (x : Fin n → R) :
    (∑ t : Rows a, value x t) = schur a x := by
  induction n with
  | zero =>
    let t : Rows a := ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    have : Unique (Rows a) := ⟨⟨t⟩,fun u => Subtype.ext (funext fun i => Fin.elim0 i)⟩
    simp [value,schur]
  | succ n ih =>
    rw [← Equiv.sum_comp (Equiv.ofBijective _ (fill_bijective ha)),Fintype.sum_sigma,schur]
    change (∑ m : ↥(below a), ∑ t : Rows m.val, value x (fill ha m t)) = _
    simp_rw [value_fill,← Finset.mul_sum]
    have h (m : ↥(below a)) := ih m.val (dominant_below ha m.property)
      (fun i => x i.castSucc)
    simp_rw [h]
    exact Finset.sum_coe_sort (below a) (fun m =>
      stripWeight a m (x (Fin.last n)) * schur m (fun i => x i.castSucc))

end FourierSchur.RowTableaux

end
end

-- Schur Independent
section

/-! # Comparing Schur coefficients in Appendix D

Multiply by the common denominator and extract the strictly decreasing
exponent of each alternant. Independence of monomials is an instance of
Dedekind's independence of multiplicative characters. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.SchurIndependent
open Branching
open scoped Classical
variable {d : ℕ}

def monomial (a : Fin d → ℕ) : (Fin d → ℂ) →* ℂ where
  toFun x := ∏ i, x i ^ a i
  map_one' := by simp
  map_mul' x y := by simp [mul_pow, Finset.prod_mul_distrib]

theorem monomial_injective : Function.Injective (monomial (d := d)) := by
  intro a b h
  funext i
  let x : Fin d → ℂ := fun j => if j = i then 2 else 1
  have he (m : Fin d → ℕ) : monomial m x = (2 : ℂ) ^ m i := by
    change (∏ j, x j ^ m j) = _
    rw [Finset.prod_eq_single i]
    · simp [x]
    · intro j _ hj; simp [x,hj]
    · simp
  have hp := (he a).symm.trans ((congrArg (fun f : (Fin d → ℂ) →* ℂ => f x) h).trans (he b))
  apply pow_right_injective₀ (by decide : 0 < (2 : ℕ)) (by decide)
  exact_mod_cast hp

def evalPoly (d : ℕ) : ((Fin d → ℕ) →₀ ℂ) →ₗ[ℂ] ((Fin d → ℂ) → ℂ) :=
  Finsupp.linearCombination ℂ (fun a x => monomial a x)

theorem eval_injective (d : ℕ) : Function.Injective (evalPoly d) := by
  exact ((linearIndependent_monoidHom (Fin d → ℂ) ℂ).comp monomial
    monomial_injective).finsuppLinearCombination_injective

def shifted (l : Fin d → ℕ) (i : Fin d) : ℕ := l i + (d - 1 - i.val)

theorem shifted_strict {l : Fin d → ℕ} (h : Antitone l) : StrictAnti (shifted l) := by
  intro i j hij
  have := h hij.le
  unfold shifted
  omega

theorem shifted_eq {l a : Fin d → ℕ} (hl : Antitone l) (ha : Antitone a)
    (σ : Equiv.Perm (Fin d)) :
    shifted l ∘ σ.symm = shifted a ↔ σ = 1 ∧ l = a := by
  constructor
  · intro h
    have hs : StrictMono σ.symm := by
      intro i j hij
      by_contra! hji
      have he : (shifted l ∘ σ.symm) i ≤ (shifted l ∘ σ.symm) j :=
        (shifted_strict hl).antitone hji
      rw [h] at he
      exact (shifted_strict ha hij).not_ge he
    have he : σ = 1 := by
      apply Equiv.ext
      intro i
      change σ i = i
      have hi := congrFun hs.eq_id (σ i)
      simpa using hi.symm
    refine ⟨he,?_⟩
    subst σ
    funext i
    exact Nat.add_right_cancel (congrFun h i)
  · rintro ⟨rfl,rfl⟩
    rfl

def poly (l : Fin d → ℕ) : (Fin d → ℕ) →₀ ℂ :=
  ∑ σ : Equiv.Perm (Fin d), Finsupp.single (shifted l ∘ σ.symm)
    ((Equiv.Perm.sign σ : ℤ) : ℂ)

theorem eval_poly (l : Fin d → ℕ) (x : Fin d → ℂ) :
    evalPoly d (poly l) x = alternant l x := by
  simp only [evalPoly,poly,map_sum,Finsupp.linearCombination_single,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,alternant,Matrix.det_apply',alternantMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  change (∏ i, x i ^ shifted l (σ.symm i)) = _
  rw [← Equiv.prod_comp σ]
  simp [shifted]

theorem coefficient {l a : Fin d → ℕ} (hl : Antitone l) (ha : Antitone a) :
    (poly l) (shifted a) = if l = a then 1 else 0 := by
  change (Finsupp.lapply (R := ℂ) (shifted a)) (poly l) = _
  simp only [poly,map_sum,Finsupp.lapply_apply,Finsupp.single_apply,shifted_eq hl ha]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro σ _ h; simp [h]
  · simp

variable {I J : Type*} [Fintype I] [Fintype J]

theorem weighted_eval (l : I → Fin d → ℕ) (hl : ∀ i, Antitone (l i))
    (c : I → ℂ) (x : Fin d → ℂ) :
    evalPoly d (∑ i, c i • poly (l i)) x =
      alternant 0 x * ∑ i, c i * schur (l i) x := by
  simp only [map_sum, map_smul, Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    eval_poly,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [schur_alternant _ (hl i)]
  ac_rfl

theorem weighted_coeff (l : I → Fin d → ℕ) (hl : ∀ i, Antitone (l i))
    (c : I → ℂ) (a : Fin d → ℕ) (ha : Antitone a) :
    (Finsupp.lapply (R := ℂ) (shifted a)) (∑ i, c i • poly (l i)) =
      ∑ i, if l i = a then c i else 0 := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,Finsupp.lapply_apply,coefficient (hl i) ha,smul_eq_mul]
  simp [mul_ite]

theorem compare (l : I → Fin d → ℕ) (m : J → Fin d → ℕ)
    (hl : ∀ i, Antitone (l i)) (hm : ∀ i, Antitone (m i)) (c : I → ℂ) (e : J → ℂ)
    (h : ∀ x : Fin d → ℂ, (∑ i, c i * schur (l i) x) = ∑ j, e j * schur (m j) x)
    (a : Fin d → ℕ) (ha : Antitone a) :
    (∑ i, if l i = a then c i else 0) = ∑ j, if m j = a then e j else 0 := by
  have he : ∑ i, c i • poly (l i) = ∑ j, e j • poly (m j) := by
    apply eval_injective d
    funext x
    rw [weighted_eval _ hl,weighted_eval _ hm,h]
  rw [← weighted_coeff _ hl _ _ ha, ← weighted_coeff _ hm _ _ ha, he]

theorem independent (l : I → Fin d → ℕ) (hf : Function.Injective l)
    (hl : ∀ i, Antitone (l i)) :
    LinearIndependent ℂ (fun i (x : Fin d → ℂ) => schur (l i) x) := by
  apply Fintype.linearIndependent_iffₛ.mpr
  intro c e h i
  have he (x : Fin d → ℂ) : ∑ j, c j * schur (l j) x = ∑ j, e j * schur (l j) x := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun h x
  simpa [hf.eq_iff] using compare l l hl hl c e he (l i) (hl i)

end FourierSchur.SchurIndependent

end
end
