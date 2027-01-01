import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.Trace
import Mathlib.Order.Preorder.Finite
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

-- Hecke
section

/-! # The Hecke operators of Appendix D

Letters can form any linearly ordered alphabet. Sites can be arbitrary distinct
indices, so all the local identities apply also in the presence of spectators.
The coordinate convention is (D.2) acting on amplitudes, with the exchange
term always included and the diagonal corrected on equal letters.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Hecke

section Tensor
variable {ι α : Type} [DecidableEq ι] [LinearOrder α]

def diagonal (t : ℂ) (a b : α) : ℂ :=
  if a = b then t - 1 else if b < a then t - t⁻¹ else 0

def exchange (i j : ι) (x : ι → α) : ι → α := x ∘ Equiv.swap i j

def tensor (t : ℂ) (i j : ι) : Module.End ℂ ((ι → α) → ℂ) where
  toFun f x := f (exchange i j x) + diagonal t (x i) (x j) * f x
  map_add' f g := by funext x; simp only [Pi.add_apply]; ring
  map_smul' a f := by funext x; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem tensor_apply (t : ℂ) (i j : ι) (f : (ι → α) → ℂ) (x : ι → α) :
    tensor t i j f x = f (exchange i j x) + diagonal t (x i) (x j) * f x := rfl

omit [LinearOrder α] in
theorem exchange_equal (i j : ι) (x : ι → α) (h : x i = x j) :
    exchange i j x = x := by
  funext p
  by_cases hi : p = i
  · subst p; simpa [exchange] using h.symm
  by_cases hj : p = j
  · subst p; simpa [exchange] using h
  simp [exchange, Equiv.swap_apply_of_ne_of_ne hi hj]

theorem tensor_eq (t : ℂ) (i j : ι) (f : (ι → α) → ℂ) (x : ι → α)
    (h : x i = x j) : tensor t i j f x = t * f x := by
  rw [tensor_apply, exchange_equal _ _ _ h]
  simp only [diagonal, h, if_true]
  ring

theorem tensor_ne (t : ℂ) (i j : ι) (f : (ι → α) → ℂ) (x : ι → α)
    (h : x i ≠ x j) : tensor t i j f x =
      f (exchange i j x) + (if x j < x i then t - t⁻¹ else 0) * f x := by
  simp [tensor_apply, diagonal, h]

omit [LinearOrder α] in
theorem exchange_twice (i j : ι) (x : ι → α) :
    exchange i j (exchange i j x) = x := by
  funext p
  simp [exchange]

theorem tensor_quadratic {t : ℂ} (ht : t ≠ 0) (i j : ι) (f : (ι → α) → ℂ) :
    tensor t i j (tensor t i j f) = (t - t⁻¹) • tensor t i j f + f := by
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases lt_trichotomy (x i) (x j) with h|h|h
  · simp only [tensor_apply, exchange_twice]
    simp only [diagonal, exchange, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, h.ne, h.ne', h, h.not_gt,
      if_true, if_false]
    ring
  · rw [tensor_eq _ _ _ _ _ h, tensor_eq _ _ _ _ _ h]
    field_simp
    ring
  · simp only [tensor_apply, exchange_twice]
    simp only [diagonal, exchange, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, h.ne, h.ne', h, h.not_gt,
      if_true, if_false]
    ring

omit [LinearOrder α] in
theorem exchange_far (i j k l : ι) (x : ι → α)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    exchange k l (exchange i j x) = exchange i j (exchange k l x) := by
  funext p
  simp only [exchange, Function.comp_apply, Equiv.swap_apply_def]
  by_cases hi : p = i
  · subst p; simp [hik, hil, hjk, hjl]
  by_cases hj : p = j
  · subst p; simp [hi, hik, hil, hjk, hjl]
  by_cases hk : p = k
  · subst p; simp [hik.symm, hil.symm, hjk.symm, hjl.symm]
  by_cases hl : p = l
  · subst p; simp [hk, hik.symm, hil.symm, hjk.symm, hjl.symm]
  simp [hi, hj, hk, hl]

theorem tensor_far (t : ℂ) (i j k l : ι) (f : (ι → α) → ℂ)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    tensor t i j (tensor t k l f) = tensor t k l (tensor t i j f) := by
  funext x
  simp only [tensor_apply, exchange_far i j k l x hik hil hjk hjl]
  simp only [exchange, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hik hil,
    Equiv.swap_apply_of_ne_of_ne hjk hjl,
    Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
    Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm]
  ring

omit [LinearOrder α] in
theorem exchange_braid (i j k : ι) (x : ι → α)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    exchange i j (exchange j k (exchange i j x)) =
    exchange j k (exchange i j (exchange j k x)) := by
  funext p
  by_cases hi : p = i
  · subst p; simp [exchange, Equiv.swap_apply_def, hij, hik, hik.symm, hjk.symm]
  by_cases hj : p = j
  · subst p; simp [exchange, Equiv.swap_apply_def, hij, hik, hik.symm, hjk.symm]
  by_cases hk : p = k
  · subst p; simp [exchange, Equiv.swap_apply_def, hij, hik, hik.symm, hjk.symm]
  simp [exchange, Equiv.swap_apply_def, hi, hj, hk]

-- The terms other than the common longest exchange and the two length-two words.
set_option maxHeartbeats 1200000 in
theorem braid_coefficients {t : ℂ} (ht : t ≠ 0) (a b c : α) (f g h : ℂ)
    (hg : a = b → g = f) (hh : b = c → h = f) :
    diagonal t a c * diagonal t b a * g + diagonal t a b * diagonal t a c * h +
        diagonal t a b * diagonal t b c * g + diagonal t a b ^ 2 * diagonal t b c * f =
    diagonal t a c * diagonal t c b * h + diagonal t b c * diagonal t a c * g +
        diagonal t a b * diagonal t b c * h + diagonal t b c ^ 2 * diagonal t a b * f := by
  rcases lt_trichotomy a b with hab|hab|hab
  · rcases lt_trichotomy b c with hbc|hbc|hbc
    · have hac := hab.trans hbc
      simp [diagonal, hab.ne, hab.ne', hbc.ne, hbc.ne', hac.ne, hab.not_gt, hbc.not_gt, hac.not_gt]
    · subst c
      simp [diagonal, hab.ne, hab.not_gt]
    · simp [diagonal, hab.ne, hab.ne', hbc.ne, hbc.ne', hab.not_gt, hab, hbc, hbc.not_gt]
      ring_nf
  · subst b
    rw [hg rfl]
    rcases lt_trichotomy a c with hac|hac|hac
    · simp [diagonal, hac.ne, hac.not_gt]
    · subst c; rw [hh rfl]
    · simp only [diagonal, hac.ne, hac.ne', hac, hac.not_gt, if_true, if_false, lt_self_iff_false]
      field_simp
      ring
  · rcases lt_trichotomy b c with hbc|hbc|hbc
    · simp [diagonal, hab.ne, hab.ne', hbc.ne, hbc.ne', hab.not_gt, hab, hbc, hbc.not_gt]
      ring_nf
    · subst c
      rw [hh rfl]
      simp only [diagonal, hab.ne, hab.ne', hab, hab.not_gt, if_true, if_false, lt_self_iff_false]
      field_simp
      ring
    · have hca := hbc.trans hab
      simp [diagonal, hab.ne, hab.ne', hbc.ne, hbc.ne', hca.ne', hab.not_gt,
        hbc.not_gt, hab, hbc, hca]
      ring

theorem tensor_braid {t : ℂ} (ht : t ≠ 0) (i j k : ι) (f : (ι → α) → ℂ)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    tensor t i j (tensor t j k (tensor t i j f)) =
    tensor t j k (tensor t i j (tensor t j k f)) := by
  funext x
  have h := braid_coefficients ht (x i) (x j) (x k) (f x)
    (f (exchange i j x)) (f (exchange j k x))
    (fun h => congrArg f (exchange_equal _ _ _ h)) (fun h => congrArg f (exchange_equal _ _ _ h))
  simp only [tensor_apply, exchange_braid i j k x hij hik hjk, exchange_twice]
  simp only [exchange, Function.comp_apply, Equiv.swap_apply_right, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
    Equiv.swap_apply_of_ne_of_ne hij hik] at h ⊢
  linear_combination h

def weight [Fintype ι] (d : α → ℂ) (x : ι → α) : ℂ := ∏ p, d (x p)

theorem tensor_weight [Fintype ι] (d : α → ℂ) (t : ℂ) (i j : ι) (f : (ι → α) → ℂ) :
    tensor t i j (weight d * f) = weight d * tensor t i j f := by
  funext x
  have h : weight d (exchange i j x) = weight d x := Equiv.prod_comp (Equiv.swap i j) (fun p => d (x p))
  simp only [tensor_apply, Pi.mul_apply, h]
  ring

end Tensor

section Seminormal

/-- The quantum integer including the removable point at one. -/
def qInteger (t : ℝ) (a : ℤ) : ℝ :=
  if t = 1 then a else (t ^ a - t ^ (-a)) / (t - t⁻¹)

def p (t : ℝ) (a : ℤ) : ℝ := t ^ a / qInteger t a

def offDiag (t : ℝ) (a : ℤ) : ℝ := Real.sqrt (1 - (qInteger t a)⁻¹ ^ 2)

theorem qInteger_neg (t : ℝ) (a : ℤ) : qInteger t (-a) = -qInteger t a := by
  unfold qInteger
  split
  · simp
  · rw [neg_neg, ← neg_div, neg_sub]

theorem qInteger_mul {t : ℝ} (ht : 0 < t) (a : ℤ) :
    qInteger t a * (t - t⁻¹) = t ^ a - t ^ (-a) := by
  by_cases h : t = 1
  · simp [h]
  have hn : t - t⁻¹ ≠ 0 := by
    intro e
    have q := sub_eq_zero.mp e
    have h1 : t * t = 1 := by calc
      _ = t * t⁻¹ := congrArg (t * ·) q
      _ = 1 := mul_inv_cancel₀ ht.ne'
    apply h
    nlinarith
  simp [qInteger, h, hn]

theorem qInteger_gt_one {t : ℝ} {a : ℤ} (ht : 0 < t) (ha : 1 < a) :
    1 < qInteger t a := by
  have h := qInteger_mul ht a
  rcases lt_trichotomy t 1 with hl | he | hg
  · have h1 : t ^ a < t := by simpa using zpow_lt_zpow_right_of_lt_one₀ ht hl ha
    have h2 : t⁻¹ < t ^ (-a) := by
      simpa using zpow_lt_zpow_right_of_lt_one₀ ht hl (neg_lt_neg ha)
    have h3 := zpow_lt_zpow_right_of_lt_one₀ ht hl (show (-1 : ℤ) < 1 by decide)
    simp only [zpow_neg, zpow_one] at h3
    nlinarith
  · simp only [qInteger, he, if_true]
    exact_mod_cast ha
  · have h1 : t < t ^ a := by simpa using zpow_lt_zpow_right₀ hg ha
    have h2 : t ^ (-a) < t⁻¹ := by
      simpa using zpow_lt_zpow_right₀ hg (neg_lt_neg ha)
    have h3 := zpow_lt_zpow_right₀ hg (show (-1 : ℤ) < 1 by decide)
    simp only [zpow_neg, zpow_one] at h3
    nlinarith

theorem p_sum {t : ℝ} {a : ℤ} (ht : 0 < t) (hq : qInteger t a ≠ 0) :
    p t a + p t (-a) = t - t⁻¹ := by
  rw [p, p, qInteger_neg, div_neg, ← sub_eq_add_neg, ← sub_div, ← qInteger_mul ht a]
  field_simp

theorem p_product {t : ℝ} (ht : 0 < t) (a : ℤ) :
    p t a * p t (-a) = -((qInteger t a)⁻¹ ^ 2) := by
  rw [p, p, qInteger_neg, div_mul_div_comm, ← zpow_add₀ ht.ne', add_neg_cancel, zpow_zero]
  simp [div_eq_mul_inv, sq]

theorem opposite_product {t : ℝ} {a : ℤ} (ht : 0 < t) (hq : qInteger t a ≠ 0) :
    (t⁻¹ + p t a) * (t⁻¹ + p t (-a)) = 1 - (qInteger t a)⁻¹ ^ 2 := by
  linear_combination t⁻¹ * p_sum ht hq + p_product ht a + mul_inv_cancel₀ ht.ne'

theorem positive_exchanges {t : ℝ} {a : ℤ} (ht : 0 < t) (ha : 1 < a) :
    0 < t⁻¹ + p t a ∧ 0 < t⁻¹ + p t (-a) ∧
    (t⁻¹ + p t a) * (t⁻¹ + p t (-a)) = offDiag t a ^ 2 := by
  have q := qInteger_gt_one ht ha
  have qp : 0 < qInteger t a := by linarith
  have h : 0 < t⁻¹ + p t a := add_pos (inv_pos.mpr ht) (div_pos (zpow_pos ht _) qp)
  have f : 0 < 1 - (qInteger t a)⁻¹ ^ 2 := by
    have z := inv_pos.mpr qp
    have z' := inv_lt_one_of_one_lt₀ q
    nlinarith
  have hprod := opposite_product ht qp.ne'
  refine ⟨h, ?_, ?_⟩
  · exact pos_of_mul_pos_right (hprod.symm ▸ f) h.le
  · exact hprod.trans (Real.sq_sqrt f.le).symm

/-- The normalized two-dimensional block satisfies the same quadratic as (D.2). -/
theorem seminormal_quadratic {t : ℝ} {a : ℤ} (ht : 0 < t) (ha : 1 < a)
    (x y : ℝ) :
    p t a * (p t a * x + offDiag t a * y) +
      offDiag t a * (offDiag t a * x + p t (-a) * y) =
    (t - t⁻¹) * (p t a * x + offDiag t a * y) + x := by
  have hq : qInteger t a ≠ 0 := ne_of_gt (lt_trans zero_lt_one (qInteger_gt_one ht ha))
  have h := (positive_exchanges ht ha).2.2
  rw [opposite_product ht hq] at h
  linear_combination (p t a * x + offDiag t a * y) * p_sum ht hq - x * p_product ht a - x * h

theorem at_one (a : ℤ) :
    p 1 a = 1 / (a : ℝ) ∧ offDiag 1 a = Real.sqrt (1 - (a : ℝ)⁻¹ ^ 2) := by
  simp [p, qInteger, offDiag]

theorem qInteger_zero (t : ℝ) : qInteger t 0 = 0 := by simp [qInteger]

theorem qInteger_succ {t : ℝ} (ht : 0 < t) (a : ℤ) :
    qInteger t (a + 1) = t * qInteger t a + t ^ (-a) := by
  by_cases h : t = 1
  · simp [h, qInteger]
  have hn : t - t⁻¹ ≠ 0 := by
    intro e
    have q := sub_eq_zero.mp e
    have h1 : t * t = 1 := by calc
      _ = t * t⁻¹ := congrArg (t * ·) q
      _ = 1 := mul_inv_cancel₀ ht.ne'
    apply h
    nlinarith
  apply mul_right_cancel₀ hn
  rw [qInteger_mul ht, add_mul, mul_assoc, qInteger_mul ht, neg_add,
    zpow_add₀ ht.ne', zpow_add₀ ht.ne', zpow_one, zpow_neg t 1, zpow_one]
  ring

theorem qInteger_nat_cont (n : ℕ) :
    ContinuousOn (fun t => qInteger t n) (Set.Ioi 0) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, qInteger_zero] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Ioi 0))
  | succ n ih =>
    have h : ContinuousOn (fun t : ℝ => t ^ (-(n : ℤ))) (Set.Ioi 0) :=
      continuousOn_id.zpow₀ _ (fun _ ht => Or.inl (ne_of_gt ht))
    apply ((continuousOn_id.mul ih).add h).congr
    intro t ht
    simpa only [Nat.cast_succ, Pi.mul_apply, Pi.add_apply, id_eq] using qInteger_succ (t := t) ht n

/-- In particular the values at t=1 are continuous, despite the quotient
in the defining formula being 0 / 0 there. -/
theorem qInteger_cont (a : ℤ) :
    ContinuousOn (fun t => qInteger t a) (Set.Ioi 0) := by
  cases a with
  | ofNat n => exact qInteger_nat_cont n
  | negSucc n =>
    apply (qInteger_nat_cont (n+1)).neg.congr
    intro t _
    exact qInteger_neg t ((n+1 : ℕ) : ℤ)

theorem qInteger_ne_zero {a : ℤ} {t : ℝ} (ha : a ≠ 0) (ht : 0 < t) :
    qInteger t a ≠ 0 := by
  have pos (k : ℤ) (hk : 0 < k) : 0 < qInteger t k := by
    by_cases h : k = 1
    · subst k
      rw [show (1 : ℤ) = 0 + 1 by decide, qInteger_succ ht, qInteger_zero]
      simp
    · exact zero_lt_one.trans (qInteger_gt_one ht (by omega))
  rcases lt_or_gt_of_ne ha with h|h
  · have g := pos (-a) (neg_pos.mpr h)
    rw [qInteger_neg] at g
    exact ne_of_lt (neg_pos.mp g)
  · exact (pos _ h).ne'

theorem seminormal_cont {a : ℤ} (ha : a ≠ 0) :
    ContinuousOn (fun t => p t a) (Set.Ioi 0) ∧
    ContinuousOn (fun t => offDiag t a) (Set.Ioi 0) := by
  have hq : ∀ t ∈ Set.Ioi (0 : ℝ), qInteger t a ≠ 0 :=
    fun _ ht => qInteger_ne_zero ha ht
  have h : ContinuousOn (fun t : ℝ => t ^ a) (Set.Ioi 0) :=
    continuousOn_id.zpow₀ _ (fun _ ht => Or.inl (ne_of_gt ht))
  constructor
  · exact h.div (qInteger_cont a) hq
  · exact (continuousOn_const.sub (((qInteger_cont a).inv₀ hq).pow 2)).sqrt

end Seminormal

section Paired
open Matrix
variable {n ι : Type} [Fintype n]

/-- The two word coordinates in Definition 5.1 are the matrix row and column. -/
def vec (M : Matrix n n ℂ) (w : n × n) : ℂ := M w.1 w.2

theorem vec_inner (M N : Matrix n n ℂ) :
    (∑ w : n × n, star (vec M w) * vec N w) = (Mᴴ * N).trace := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [vec, Matrix.trace, Matrix.mul_apply]

/-- A single path block, possibly with multiplicity, on the word space. -/
structure PathBlock (ι n : Type) [Fintype n] where
  E : ι → ι → Matrix n n ℂ
  adj : ∀ i j, (E i j)ᴴ = E j i
  compose : ∀ i j k, E i j * E j k = E i k
  vanish : ∀ i j k l, j ≠ k → E i j * E k l = 0

/-- Here B is the square root of the tensor weight, so Z is the
specialized Schur trace on a single copy of the multiplicity space. -/
def weighted (B : Matrix n n ℂ) (Z : ℝ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  ((Real.sqrt Z : ℂ)⁻¹) • (X * B)

theorem weighted_inner (B : Matrix n n ℂ) (Z Z' : ℝ) (X Y : Matrix n n ℂ) :
    (∑ w : n × n, star (vec (weighted B Z X) w) * vec (weighted B Z' Y) w) =
      (Real.sqrt Z : ℂ)⁻¹ * ((Real.sqrt Z' : ℂ)⁻¹ * ((Xᴴ * Y) * (B * Bᴴ)).trace) := by
  rw [vec_inner, weighted, weighted, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp [Matrix.mul_assoc]

theorem PathBlock.off_trace (S : PathBlock ι n) (D : Matrix n n ℂ)
    (hD : ∀ i j, S.E i j * D = D * S.E i j) (i j : ι) (hne : i ≠ j) :
    (S.E i j * D).trace = 0 := by
  calc
    _ = (S.E i i * (S.E i j * D)).trace := by rw [← Matrix.mul_assoc, S.compose]
    _ = ((S.E i j * D) * S.E i i).trace := Matrix.trace_mul_comm _ _
    _ = 0 := by
      rw [Matrix.mul_assoc, ← hD, ← Matrix.mul_assoc, S.vanish _ _ _ _ hne.symm]
      simp

/-- Gram identity for (5.2) within a shape. The inputs are the
matrix-unit identities and the D.2 diagonal character evaluation. -/
theorem weighted_gram [DecidableEq ι] (S : PathBlock ι n)
    (B : Matrix n n ℂ) {Z : ℝ} (hZ : 0 < Z)
    (hD : ∀ i j, S.E i j * (B * Bᴴ) = (B * Bᴴ) * S.E i j)
    (htrace : ∀ i, (S.E i i * (B * Bᴴ)).trace = (Z : ℂ)) (i j k l : ι) :
    (∑ w : n × n, star (vec (weighted B Z (S.E i j)) w) *
      vec (weighted B Z (S.E k l)) w) = if i = k ∧ j = l then 1 else 0 := by
  rw [weighted_inner, S.adj]
  by_cases hik : i = k
  · subst k
    rw [S.compose]
    by_cases hjl : j = l
    · subst l
      rw [htrace, if_pos ⟨rfl, rfl⟩]
      have hs : (Real.sqrt Z : ℂ) ^ 2 = (Z : ℂ) := by
        exact_mod_cast Real.sq_sqrt hZ.le
      have hn : (Real.sqrt Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hZ).ne'
      rw [← hs]
      field_simp
    · simp [S.off_trace _ hD _ _ hjl, hjl]
  · simp [S.vanish _ _ _ _ hik, hik]

theorem weighted_orthogonal (B : Matrix n n ℂ) (Z Z' : ℝ)
    (X Y : Matrix n n ℂ) (h : Xᴴ * Y = 0) :
    (∑ w : n × n, star (vec (weighted B Z X) w) * vec (weighted B Z' Y) w) = 0 := by
  rw [weighted_inner, h]
  simp

/-- At unit deformation, the matrix unit in a Schur basis is the sum
of outer products over all multiplicity labels G. -/
theorem weighted_at_one [DecidableEq n] {γ : Type} [Fintype γ]
    (v : γ → ι → n → ℂ) (i j : ι) (w : n × n) :
    vec (weighted 1 (Fintype.card γ)
      (∑ g, Matrix.vecMulVec (v g i) (fun a => star (v g j a)))) w =
    (∑ g, v g i w.1 * star (v g j w.2)) / (Real.sqrt (Fintype.card γ) : ℂ) := by
  simp [vec, weighted, Matrix.sum_apply, Matrix.vecMulVec_apply, div_eq_mul_inv, mul_comm]

end Paired

section Factor
open Matrix
variable {d a b c : Type} [Fintype d] [Fintype b] [Fintype c] [DecidableEq c]

/-- The unique factor in (5.6), with W the split encoding and R the
residual encoder including the identity on retained data. -/
theorem split_unique [DecidableEq a] [DecidableEq b] (W : Matrix d a ℂ) (R : Matrix d b ℂ)
    (hW : Wᴴ * W = 1) (hR : Rᴴ * R = 1) (hrange : R * (Rᴴ * W) = W) :
    ∃! U : Matrix b a ℂ, R * U = W ∧ Uᴴ * U = 1 := by
  refine ⟨Rᴴ * W, ⟨hrange, ?_⟩, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hrange, hW]
  · intro V hV
    rw [← hV.1, ← Matrix.mul_assoc, hR, Matrix.one_mul]

/-- Successive residual factorizations equal the combined one. -/
theorem split_compose (R : Matrix d c ℂ) (W : Matrix d a ℂ) (S : Matrix d b ℂ)
    (U : Matrix b a ℂ) (V : Matrix c b ℂ) (T : Matrix c a ℂ)
    (hR : Rᴴ * R = 1) (hU : S * U = W) (hV : R * V = S) (hT : R * T = W) :
    V * U = T := by
  have h : R * (V * U) = R * T := by rw [← Matrix.mul_assoc, hV, hU, hT]
  have h' := congrArg (Rᴴ * ·) h
  simpa only [← Matrix.mul_assoc, hR, Matrix.one_mul] using h'

end Factor

section Masks

variable {ι κ α β γ : Type} [LinearOrder ι] [LinearOrder κ] [LinearOrder α] [LinearOrder β]

/-- Two consecutive places in a word. -/
def Next {u : Type} [LinearOrder u] (i j : u) : Prop :=
  i < j ∧ ∀ k, i < k → k < j → False

/-- A retained mask labels each site by a retained letter or by its slot
in the residual subsequence. The latter labels are ordered and exhaustive. -/
structure MaskOK (u : ι → γ ⊕ κ) : Prop where
  ordered : ∀ {i j p q}, i < j → u i = .inr p → u j = .inr q → p < q
  full : ∀ p : κ, ∃ i, u i = .inr p

theorem MaskOK.slot_lt {u : ι → γ ⊕ κ} (hu : MaskOK u) {i j : ι} {p q : κ}
    (hi : u i = .inr p) (hj : u j = .inr q) (hpq : p < q) : i < j := by
  rcases lt_trichotomy i j with h | h | h
  · exact h
  · subst j
    have he := Sum.inr.inj (hi.symm.trans hj)
    exact (hpq.ne he).elim
  · exact (hpq.not_gt (hu.ordered h hj hi)).elim

theorem MaskOK.slot_eq {u : ι → γ ⊕ κ} (hu : MaskOK u) {i j : ι} {p : κ}
    (hi : u i = .inr p) (hj : u j = .inr p) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (lt_irrefl p (hu.ordered h hi hj)).elim
  · exact h
  · exact (lt_irrefl p (hu.ordered h hj hi)).elim

theorem MaskOK.next {u : ι → γ ⊕ κ} (hu : MaskOK u) {i j : ι} {p q : κ}
    (hij : Next i j) (hi : u i = .inr p) (hj : u j = .inr q) : Next p q := by
  refine ⟨hu.ordered hij.1 hi hj, ?_⟩
  intro r hpr hrq
  obtain ⟨k, hk⟩ := hu.full r
  exact hij.2 k (hu.slot_lt hi hk hpr) (hu.slot_lt hk hj hrq)

theorem swap_order {i j a b : ι} (hij : Next i j) (hab : a < b)
    (h : ¬(a = i ∧ b = j)) : Equiv.swap i j a < Equiv.swap i j b := by
  by_cases hai : a = i
  · subst a
    have hbj : b ≠ j := fun e => h ⟨rfl, e⟩
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.ne' hbj]
    exact lt_of_not_ge (fun h' => hij.2 b hab (lt_of_le_of_ne h' hbj))
  by_cases haj : a = j
  · subst a
    have h' := hij.1.trans hab
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h'.ne' hab.ne']
    exact h'
  rw [Equiv.swap_apply_of_ne_of_ne hai haj]
  by_cases hbi : b = i
  · subst b; rw [Equiv.swap_apply_left]; exact hab.trans hij.1
  by_cases hbj : b = j
  · subst b
    rw [Equiv.swap_apply_right]
    exact lt_of_not_ge (fun h' => hij.2 a (lt_of_le_of_ne h' (Ne.symm hai)) hab)
  rw [Equiv.swap_apply_of_ne_of_ne hbi hbj]
  exact hab

theorem MaskOK.move {u : ι → γ ⊕ κ} (hu : MaskOK u) {i j : ι} (hij : Next i j)
    (hm : ∀ p q, u i = .inr p → u j = .inr q → False) :
    MaskOK (u ∘ Equiv.swap i j) := by
  constructor
  · intro a b p q hab ha hb
    apply hu.ordered _ ha hb
    apply swap_order hij hab
    rintro ⟨rfl, rfl⟩
    exact hm q p (by simpa using hb) (by simpa using ha)
  · intro p
    obtain ⟨k, hk⟩ := hu.full p
    exact ⟨Equiv.swap i j k, by simp [hk]⟩

def fill (l : γ → α) (r : β → α) (u : ι → γ ⊕ κ) (x : κ → β) (i : ι) : α :=
  Sum.elim l (r ∘ x) (u i)

omit [LinearOrder α] [LinearOrder β] in
theorem MaskOK.exchange_fill {u : ι → γ ⊕ κ} (hu : MaskOK u) {i j : ι} {p q : κ}
    (l : γ → α) (r : β → α) (x : κ → β)
    (hi : u i = .inr p) (hj : u j = .inr q) :
    exchange i j (fill l r u x) = fill l r u (exchange p q x) := by
  funext a
  by_cases hai : a = i
  · subst a; simp [exchange, fill, hi, hj]
  by_cases haj : a = j
  · subst a; simp [exchange, fill, hi, hj]
  simp only [exchange, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hai haj, fill]
  cases ha : u a with
  | inl z => rfl
  | inr s =>
    have hsp : s ≠ p := by rintro rfl; exact hai (hu.slot_eq ha hi)
    have hsq : s ≠ q := by rintro rfl; exact haj (hu.slot_eq ha hj)
    simp [Equiv.swap_apply_of_ne_of_ne hsp hsq]

/-- The diagonal mixed coefficient is independent of the residual value.
Disjoint intervals can occur in either order. -/
def Separated (l : γ → α) (r : β → α) : Prop :=
  (∀ c b, l c < r b) ∨ (∀ c b, r b < l c)

omit [LinearOrder β] in
theorem mixed_constants (t : ℂ) {l : γ → α} {r : β → α} (h : Separated l r) (c : γ) :
    ∃ a b : ℂ, ∀ z, diagonal t (l c) (r z) = a ∧ diagonal t (r z) (l c) = b := by
  rcases h with h | h
  · refine ⟨0, t - t⁻¹, fun z => ?_⟩
    have hz := h c z
    simp [diagonal, hz.ne, hz.ne', hz, hz.not_gt]
  · refine ⟨t - t⁻¹, 0, fun z => ?_⟩
    have hz := h c z
    simp [diagonal, hz.ne, hz.ne', hz, hz.not_gt]

/-- Linear span of products of adjacent Hecke generators.
No classification of simple modules is used here. -/
inductive Span (t : ℂ) {ι α : Type} [LinearOrder ι] [LinearOrder α] :
    (((ι → α) → ℂ) → (ι → α) → ℂ) → Prop
  | zero : Span t (fun _ _ => 0)
  | one : Span t (fun f => f)
  | add {A B} : Span t A → Span t B → Span t (fun f x => A f x + B f x)
  | scale (c : ℂ) {A} : Span t A → Span t (fun f x => c * A f x)
  | step (i j : ι) (h : Next i j) {A} : Span t A → Span t (fun f => tensor t i j (A f))

/-- The populated masks in a residual block can be arbitrary linear
combinations of smaller-alphabet generators. This property is preserved
by multiplication on the left by any Hecke element. -/
theorem residual_span (t : ℂ) (l : γ → α) (r : β → α)
    (hr : StrictMono r) (hsep : Separated l r)
    (F : ((κ → β) → ℂ) → (ι → α) → ℂ)
    (hF : ∀ u : ι → γ ⊕ κ, MaskOK u → Span t (fun f x => F f (fill l r u x)))
    (A : ((ι → α) → ℂ) → (ι → α) → ℂ) (hA : Span t A) :
    ∀ u : ι → γ ⊕ κ, MaskOK u → Span t (fun f x => A (F f) (fill l r u x)) := by
  induction hA with
  | zero => exact fun _ _ => .zero
  | one => exact hF
  | add _ _ h g => exact fun u hu => .add (h u hu) (g u hu)
  | scale c _ h => exact fun u hu => .scale c (h u hu)
  | @step i j hij B _ ih =>
    intro u hu
    have mixed (hm : ∀ p q, u i = .inr p → u j = .inr q → False)
        (z : ℂ) (hz : ∀ x, diagonal t (fill l r u x i) (fill l r u x j) = z) :
        Span t (fun f x => tensor t i j (B (F f)) (fill l r u x)) := by
      simp only [tensor_apply, hz]
      exact .add (ih _ (hu.move hij hm)) (.scale z (ih _ hu))
    cases hi : u i with
    | inl c =>
      have hm : ∀ p q, u i = .inr p → u j = .inr q → False := by simp [hi]
      cases hj : u j with
      | inl d =>
        exact mixed hm (diagonal t (l c) (l d)) (by simp [fill, hi, hj])
      | inr q =>
        obtain ⟨a, _, h⟩ := mixed_constants t hsep c
        exact mixed hm a (fun x => by simpa [fill, hi, hj] using (h (x q)).1)
    | inr p =>
      cases hj : u j with
      | inl c =>
        have hm : ∀ p q, u i = .inr p → u j = .inr q → False := by simp [hj]
        obtain ⟨_, b, h⟩ := mixed_constants t hsep c
        exact mixed hm b (fun x => by simpa [fill, hi, hj] using (h (x p)).2)
      | inr q =>
        have e : (fun f x => tensor t i j (B (F f)) (fill l r u x)) =
            (fun f => tensor t p q (fun x => B (F f) (fill l r u x))) := by
          funext f x
          rw [tensor_apply, tensor_apply, hu.exchange_fill l r x hi hj]
          simp [fill, hi, hj, diagonal, hr.injective.eq_iff, hr.lt_iff_lt]
        rw [e]
        exact .step p q (hu.next hij hi hj) (ih _ hu)

omit [LinearOrder β] in
theorem Separated.ne {l : γ → α} {r : β → α} (h : Separated l r) (c : γ) (b : β) :
    l c ≠ r b := by
  rcases h with h|h
  · exact (h c b).ne
  · exact (h c b).ne'

/-- A split with retained positions and letters determines the original word
and the residual list, and conversely. Finiteness only enters in rigidity of
strictly increasing self-maps of the residual slots. -/
theorem fill_unique [Finite κ] {l : γ → α} {r : β → α} (hl : Function.Injective l)
    (hr : StrictMono r) (hsep : Separated l r) {u v : ι → γ ⊕ κ} (hu : MaskOK u)
    (hv : MaskOK v) {x y : κ → β} (h : fill l r u x = fill l r v y) :
    u = v ∧ x = y := by
  let idx := fun p => Classical.choose (hu.full p)
  have hu' : ∀ p, u (idx p) = .inr p := fun p => Classical.choose_spec (hu.full p)
  have hslot : ∀ p, ∃ q, v (idx p) = .inr q ∧ x p = y q := by
    intro p
    have e := congrFun h (idx p)
    cases hv' : v (idx p) with
    | inl c =>
      exact ((hsep.ne c (x p)).symm (by simpa [fill, hu', hv'] using e)).elim
    | inr q =>
      exact ⟨q, rfl, hr.injective (by simpa [fill, hu', hv'] using e)⟩
  let f := fun p => Classical.choose (hslot p)
  have hf : ∀ p, v (idx p) = .inr (f p) ∧ x p = y (f p) :=
    fun p => Classical.choose_spec (hslot p)
  have hmono : StrictMono f := by
    intro p q hpq
    exact hv.ordered (hu.slot_lt (hu' p) (hu' q) hpq) (hf p).1 (hf q).1
  rw [hmono.eq_id] at hf
  refine ⟨?_, funext fun p => (hf p).2⟩
  funext i
  cases hi : u i with
  | inl c =>
    have e := congrFun h i
    cases hj : v i with
    | inl d =>
      exact congrArg Sum.inl (hl (by simpa [fill, hi, hj] using e))
    | inr q =>
      exact (hsep.ne c (y q) (by simpa [fill, hi, hj] using e)).elim
  | inr p =>
    rw [hu.slot_eq hi (hu' p)]
    exact (hf p).1.symm

/-- Extend amplitudes by zero away from the chosen input mask. -/
def injectMask [Fintype κ] [Fintype β] (l : γ → α) (r : β → α)
    (u : ι → γ ⊕ κ) (f : (κ → β) → ℂ) (y : ι → α) : ℂ := by
  classical
  exact ∑ x, if fill l r u x = y then f x else 0

theorem injectMask_same [Fintype κ] [Fintype β] {l : γ → α} {r : β → α}
    (hl : Function.Injective l) (hr : StrictMono r) (hsep : Separated l r)
    {u : ι → γ ⊕ κ} (hu : MaskOK u) (f : (κ → β) → ℂ) (x : κ → β) :
    injectMask l r u f (fill l r u x) = f x := by
  classical
  unfold injectMask
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ hz
    exact if_neg (fun e => hz (fill_unique hl hr hsep hu hu e).2)
  · simp

theorem injectMask_other [Fintype κ] [Fintype β] {l : γ → α} {r : β → α}
    (hl : Function.Injective l) (hr : StrictMono r) (hsep : Separated l r)
    {u v : ι → γ ⊕ κ} (hu : MaskOK u) (hv : MaskOK v) (hne : u ≠ v)
    (f : (κ → β) → ℂ) (x : κ → β) :
    injectMask l r u f (fill l r v x) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro z _
  exact if_neg (fun e => hne (fill_unique hl hr hsep hu hv e).1)

/-- D.3, unweighted matrix block statement. Fix an arbitrary pair of
masks with the same residual length. The corresponding block of every
Hecke element belongs to the smaller Hecke span. This covers retaining
either the smallest or the largest letters. -/
theorem split_block [Fintype κ] [Fintype β] (t : ℂ) {l : γ → α} {r : β → α}
    (hl : Function.Injective l) (hr : StrictMono r) (hsep : Separated l r)
    {u v : ι → γ ⊕ κ} (hu : MaskOK u) (hv : MaskOK v)
    {A : ((ι → α) → ℂ) → (ι → α) → ℂ} (hA : Span t A) :
    Span t (fun f x => A (injectMask l r u f) (fill l r v x)) := by
  apply residual_span t l r hr hsep (injectMask l r u) _ A hA v hv
  intro w hw
  by_cases h : u = w
  · subst w
    simp only [injectMask_same hl hr hsep hu]
    exact .one
  · simp only [injectMask_other hl hr hsep hu hw h]
    exact .zero

section Weighted
variable [Fintype ι] [Fintype κ]

/-- Scalar factor from the retained letters of a mask. -/
def retainedWeight (d : α → ℂ) (l : γ → α) (u : ι → γ ⊕ κ) : ℂ :=
  ∏ i, Sum.elim (d ∘ l) (fun _ => (1 : ℂ)) (u i)

omit [LinearOrder α] [LinearOrder β] in
theorem weight_fill (d : α → ℂ) (l : γ → α) (r : β → α)
    {u : ι → γ ⊕ κ} (hu : MaskOK u) (x : κ → β) :
    weight d (fill l r u x) = retainedWeight d l u * weight (d ∘ r) x := by
  classical
  have h (i : ι) : d (fill l r u x i) =
      Sum.elim (d ∘ l) (fun _ => (1 : ℂ)) (u i) *
      ∏ p : κ, if u i = .inr p then d (r (x p)) else 1 := by
    cases hi : u i with
    | inl a => simp [fill, hi]
    | inr p => simp [fill, hi]
  unfold weight
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_comm]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  obtain ⟨i, hi⟩ := hu.full p
  rw [Finset.prod_eq_single i]
  · simp [hi]
  · intro j _ hne
    exact if_neg (fun hj => hne (hu.slot_eq hj hi))
  · simp

omit [LinearOrder β] in
theorem weight_inject [Fintype β] (d : α → ℂ) (l : γ → α) (r : β → α)
    {u : ι → γ ⊕ κ} (hu : MaskOK u) (f : (κ → β) → ℂ) :
    weight d * injectMask l r u f =
    retainedWeight d l u • injectMask l r u (weight (d ∘ r) * f) := by
  classical
  funext y
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, injectMask, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases he : fill l r u x = y
  · subst y
    simp [weight_fill d l r hu, mul_assoc]
  · simp [he]

omit [Fintype ι] in
theorem Span.scalar {t : ℂ} {A : ((ι → α) → ℂ) → (ι → α) → ℂ} (hA : Span t A)
    (z : ℂ) (g : (ι → α) → ℂ) : A (z • g) = z • A g := by
  induction hA with
  | zero => funext x; simp
  | one => rfl
  | add _ _ h k => funext x; simp [h, k, mul_add]
  | scale c _ h => funext x; simp [h]; ring
  | step i j _ _ h => simp only [h, map_smul]

/-- D.3 with multiplicative weights, including the principal specialization.
On the residual alphabet one may take d(r+b)=q^r d(b) and absorb the
constant q^(r·length) into the smaller-alphabet operator. -/
theorem split_weighted_block [Fintype β] (t : ℂ) {l : γ → α} {r : β → α}
    (hl : Function.Injective l) (hr : StrictMono r) (hsep : Separated l r)
    {u v : ι → γ ⊕ κ} (hu : MaskOK u) (hv : MaskOK v)
    {A : ((ι → α) → ℂ) → (ι → α) → ℂ} (hA : Span t A) (d : α → ℂ) :
    ∃ C : ((κ → β) → ℂ) → (κ → β) → ℂ, Span t C ∧
    ∀ f x, A (weight d * injectMask l r u f) (fill l r v x) = C (weight (d ∘ r) * f) x := by
  refine ⟨_, .scale (retainedWeight d l u) (split_block t hl hr hsep hu hv hA), ?_⟩
  intro f x
  rw [weight_inject _ _ _ hu, hA.scalar]
  rfl

theorem Span.weight_support {t : ℂ} {A : ((ι → α) → ℂ) → (ι → α) → ℂ} (hA : Span t A)
    (d : α → ℂ) (f : (ι → α) → ℂ) (z : ℂ) (hf : ∀ x, weight d x ≠ z → f x = 0) :
    ∀ x, weight d x ≠ z → A f x = 0 := by
  induction hA with
  | zero => exact fun _ _ => rfl
  | one => exact hf
  | add _ _ h k => exact fun x hx => by simp [h x hx, k x hx]
  | scale _ _ h => exact fun x hx => by simp [h x hx]
  | step i j _ _ h =>
    intro x hx
    have hw : weight d (exchange i j x) = weight d x :=
      Equiv.prod_comp (Equiv.swap i j) (fun p => d (x p))
    have hsw : weight d (exchange i j x) ≠ z := by rw [hw]; exact hx
    simp only [tensor_apply, h x hx, h (exchange i j x) hsw, mul_zero, add_zero]

omit [LinearOrder α] [LinearOrder β] in
theorem weight_mask_count {l : γ → α} {r : β → α} (d : α → ℂ)
    (hl : ∀ c, d (l c) = 1) (hr : ∀ b, d (r b) = 2)
    {u : ι → γ ⊕ κ} (hu : MaskOK u) (x : κ → β) :
    weight d (fill l r u x) = 2 ^ Fintype.card κ := by
  rw [weight_fill d l r hu]
  have e : retainedWeight d l u = 1 := by
    apply Finset.prod_eq_one
    intro i _
    cases u i with
    | inl a => exact hl a
    | inr p => rfl
  rw [e, one_mul]
  simp [weight, hr]

omit [LinearOrder β] in
/-- D.3, blocks with inconsistent residual lengths vanish. -/
theorem split_different_lengths [Fintype β] {κ' : Type} [Fintype κ'] [LinearOrder κ']
    (t : ℂ) {l : γ → α} {r : β → α} (hsep : Separated l r)
    {u : ι → γ ⊕ κ} {v : ι → γ ⊕ κ'} (hu : MaskOK u) (hv : MaskOK v)
    (hne : Fintype.card κ ≠ Fintype.card κ')
    {A : ((ι → α) → ℂ) → (ι → α) → ℂ} (hA : Span t A)
    (f : (κ → β) → ℂ) (x : κ' → β) :
    A (injectMask l r u f) (fill l r v x) = 0 := by
  classical
  let d := fun a : α => if a ∈ Set.range r then (2 : ℂ) else 1
  have hl : ∀ c, d (l c) = 1 := by
    intro c
    apply if_neg
    rintro ⟨b, hb⟩
    exact hsep.ne c b hb.symm
  have hr : ∀ b, d (r b) = 2 := fun b => if_pos ⟨b, rfl⟩
  refine hA.weight_support d _ (2 ^ Fintype.card κ) ?_ _ ?_
  · intro y hy
    apply Finset.sum_eq_zero
    intro a _
    apply if_neg
    intro e
    subst y
    exact hy (weight_mask_count d hl hr hu a)
  · rw [weight_mask_count d hl hr hv]
    intro he
    have hn : (2 : ℕ) ^ Fintype.card κ' = 2 ^ Fintype.card κ := by exact_mod_cast he
    exact hne ((pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective hn).symm

end Weighted

end Masks

section Characters

open LinearMap Module

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The rank-continuity argument of D.2 on each weight space. In fact only
continuity of the trace of the path projection is needed. -/
theorem projector_trace (P : ℝ → Module.End ℂ V)
    (hp : ∀ t > 0, IsIdempotentElem (P t))
    (hc : ContinuousOn (fun t => LinearMap.trace ℂ V (P t)) (Set.Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    LinearMap.trace ℂ V (P t) = LinearMap.trace ℂ V (P 1) := by
  let T : Set ℂ := (fun k : ℕ => (k : ℂ)) '' Set.Iic (finrank ℂ V)
  have hT : T.Finite := (Set.finite_Iic _).image _
  have hmaps : Set.MapsTo (fun s => LinearMap.trace ℂ V (P s)) (Set.Ioi 0) T := by
    intro s hs
    refine ⟨finrank ℂ (LinearMap.range (P s)), Submodule.finrank_le _, ?_⟩
    exact (hp s hs).isProj_range.trace.symm
  exact (isPreconnected_Ioi (a := (0 : ℝ))).constant_of_mapsTo hT.isDiscrete hc hmaps ht
    (Set.mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1))

/-- Specialize the trace at t=1 after decomposing into weight spaces. -/
theorem character_from_one {μ : Type} [Fintype μ]
    (P : μ → ℝ → Module.End ℂ V) (w : μ → ℂ)
    (hp : ∀ i t, 0 < t → IsIdempotentElem (P i t))
    (hc : ∀ i, ContinuousOn (fun t => LinearMap.trace ℂ V (P i t)) (Set.Ioi 0))
    (Z : ℂ) (h1 : (∑ i, w i * LinearMap.trace ℂ V (P i 1)) = Z)
    {t : ℝ} (ht : 0 < t) :
    (∑ i, w i * LinearMap.trace ℂ V (P i t)) = Z := by
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) h1
  rw [projector_trace (P i) (hp i) (hc i) ht]

end Characters

section Assembly
open Matrix
variable {m a : Type} [Fintype m] [DecidableEq m] [DecidableEq a]
    {d b : m → Type} [∀ i, Fintype (d i)] [∀ i, Fintype (b i)]
    [∀ i, DecidableEq (b i)]

/-- Direct sum over the retained data, allowing different residual lengths
in different summands. The local premise is a column expansion, without
norm or consistency requirements on the coefficients. -/
theorem split_blocks (R : ∀ i, Matrix (d i) (b i) ℂ)
    (W : Matrix (Σ i, d i) a ℂ) (hW : Wᴴ * W = 1) (hR : ∀ i, (R i)ᴴ * R i = 1)
    (hex : ∀ i j, ∃ c : b i → ℂ, ∀ x, W ⟨i,x⟩ j = ∑ p, R i x p * c p) :
    ∃! U : Matrix (Σ i, b i) a ℂ, blockDiagonal' R * U = W ∧ Uᴴ * U = 1 := by
  have hIso : (blockDiagonal' R)ᴴ * blockDiagonal' R = 1 := by
    rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
    simp_rw [hR]
    exact blockDiagonal'_one
  let C : Matrix (Σ i, b i) a ℂ :=
    Matrix.of fun p j => Classical.choose (hex p.1 j) p.2
  have hC : blockDiagonal' R * C = W := by
    ext ⟨i,x⟩ j
    rw [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single i]
    · simp only [blockDiagonal'_apply_eq]
      exact (Classical.choose_spec (hex i j) x).symm
    · intro k _ hki
      apply Finset.sum_eq_zero
      intro p _
      rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hki), zero_mul]
    · simp
  apply split_unique W _ hW hIso
  rw [← hC, ← Matrix.mul_assoc (blockDiagonal' R)ᴴ, hIso, Matrix.one_mul]

end Assembly

section BlockColumns
variable {ι κ α β γ ν : Type} [LinearOrder ι] [LinearOrder κ] [LinearOrder α]
    [LinearOrder β] [Fintype ι] [Fintype κ] [Fintype β] [Fintype ν]

/-- (5.6) at one mask pair. The residual basis premise concerns only
the *smaller* alphabet and does not mention the parent or either mask. -/
theorem split_column (t : ℂ) {l : γ → α} {r : β → α}
    (hl : Function.Injective l) (hr : StrictMono r) (hsep : Separated l r)
    {u v : ι → γ ⊕ κ} (hu : MaskOK u) (hv : MaskOK v)
    {A : ((ι → α) → ℂ) → (ι → α) → ℂ} (hA : Span t A) (d : α → ℂ)
    (R : Matrix ((κ → β) × (κ → β)) ν ℂ)
    (hbasis : ∀ B : ((κ → β) → ℂ) → (κ → β) → ℂ, Span t B →
      ∃ c : ν → ℂ, ∀ w : (κ → β) × (κ → β),
        B (weight (d ∘ r) * Pi.single w.2 1) w.1 = ∑ p, R w p * c p) :
    ∃ c : ν → ℂ, ∀ w : (κ → β) × (κ → β),
      A (weight d * injectMask l r u (Pi.single w.2 1)) (fill l r v w.1) =
      ∑ p, R w p * c p := by
  obtain ⟨B, hB, he⟩ := split_weighted_block t hl hr hsep hu hv hA d
  obtain ⟨c, hc⟩ := hbasis B hB
  exact ⟨c, fun w => (he _ _).trans (hc w)⟩

end BlockColumns

section Rescale
variable {I J : Type} [Fintype I] [LinearOrder J]

/-- Cell pairs oriented towards the larger content. Only legal exchanges
(|content difference| > 1) need a rescaling. -/
abbrev Crossing (c : I → ℤ) := {w : I × I // 1 < c w.2 - c w.1}

def diff {c : I → ℤ} (w : Crossing c) : ℤ := c w.val.2 - c w.val.1

def ratio (t : ℝ) (a : ℤ) : ℝ := (t⁻¹ + p t a) / offDiag t a

def crossingFactor (t : ℝ) {c : I → ℤ} (pos : I → J) (w : Crossing c) : ℝ :=
  if pos w.val.2 < pos w.val.1 then ratio t (diff w) else 1

/-- The product is over cells, so its value is independent of the
chosen sequence of exchanges from a reference order. -/
def rescale (t : ℝ) (c : I → ℤ) (pos : I → J) : ℝ :=
  ∏ w : Crossing c, crossingFactor t pos w

theorem offDiag_pos {t : ℝ} {a : ℤ} (ht : 0 < t) (ha : 1 < a) : 0 < offDiag t a := by
  obtain ⟨h₁, h₂, h₃⟩ := positive_exchanges ht ha
  have h : 0 < offDiag t a ^ 2 := h₃ ▸ mul_pos h₁ h₂
  have h' : 0 ≤ offDiag t a := Real.sqrt_nonneg _
  exact lt_of_le_of_ne h' (by intro e; rw [← e, sq, zero_mul] at h; exact (lt_irrefl _ h))

theorem rescale_pos {t : ℝ} (ht : 0 < t) (c : I → ℤ) (pos : I → J) :
    0 < rescale t c pos := by
  apply Finset.prod_pos
  intro w _
  unfold crossingFactor
  split
  · exact div_pos (positive_exchanges ht w.property).1 (offDiag_pos ht w.property)
  · exact zero_lt_one

omit [Fintype I] in
theorem crossing_unchanged (t : ℝ) {c : I → ℤ} (pos : I → J)
    (hinj : Function.Injective pos) (w z : Crossing c)
    (h : Next (pos w.val.1) (pos w.val.2)) (hne : z ≠ w) :
    crossingFactor t (Equiv.swap (pos w.val.1) (pos w.val.2) ∘ pos) z =
    crossingFactor t pos z := by
  have h₁ : ¬(pos z.val.1 = pos w.val.1 ∧ pos z.val.2 = pos w.val.2) := by
    rintro ⟨h₁, h₂⟩
    exact hne (Subtype.ext (Prod.ext (hinj h₁) (hinj h₂)))
  have h₂ : ¬(pos z.val.2 = pos w.val.1 ∧ pos z.val.1 = pos w.val.2) := by
    rintro ⟨e₁, e₂⟩
    have hz := z.property
    rw [hinj e₁, hinj e₂] at hz
    have hw := w.property
    omega
  have h₃ : z.val.1 ≠ z.val.2 := by
    intro he
    have hz := z.property
    rw [he, sub_self] at hz
    omega
  unfold crossingFactor
  simp only [Function.comp_apply]
  rcases lt_or_gt_of_ne (hinj.ne h₃) with hlt|hgt
  · rw [if_neg (swap_order h hlt h₁).not_gt, if_neg hlt.not_gt]
  · rw [if_pos (swap_order h hgt h₂), if_pos hgt]

theorem rescale_step (t : ℝ) {c : I → ℤ} (pos : I → J)
    (hinj : Function.Injective pos) (w : Crossing c)
    (h : Next (pos w.val.1) (pos w.val.2)) :
    rescale t c (Equiv.swap (pos w.val.1) (pos w.val.2) ∘ pos) =
    ratio t (diff w) * rescale t c pos := by
  classical
  let nextPos := Equiv.swap (pos w.val.1) (pos w.val.2) ∘ pos
  have hrest : (∏ z ∈ Finset.univ.erase w, crossingFactor t nextPos z) =
      ∏ z ∈ Finset.univ.erase w, crossingFactor t pos z := by
    exact Finset.prod_congr rfl (fun z hz => crossing_unchanged t pos hinj w z h
      (Finset.mem_erase.mp hz).1)
  have hleft : crossingFactor t nextPos w = ratio t (diff w) := by
    simp [crossingFactor, nextPos, h.1]
  have hright : crossingFactor t pos w = 1 := if_neg h.1.not_gt
  change rescale t c nextPos = _
  unfold rescale
  rw [← Finset.mul_prod_erase _ (crossingFactor t nextPos) (Finset.mem_univ w),
    ← Finset.mul_prod_erase _ (crossingFactor t pos) (Finset.mem_univ w),
    hleft, hright, one_mul, hrest]

/-- D.1. A single global diagonal basis change makes both orientations
of every legal adjacent exchange have the claimed positive coefficient. -/
theorem normalize_exchange {t : ℝ} (ht : 0 < t) {c : I → ℤ} (pos : I → J)
    (hinj : Function.Injective pos) (w : Crossing c)
    (h : Next (pos w.val.1) (pos w.val.2)) :
    let y := Equiv.swap (pos w.val.1) (pos w.val.2) ∘ pos
    (t⁻¹ + p t (diff w)) * rescale t c pos / rescale t c y = offDiag t (diff w) ∧
    (t⁻¹ + p t (-(diff w))) * rescale t c y / rescale t c pos = offDiag t (diff w) := by
  dsimp only
  have hp : 1 < diff w := w.property
  have h₁ := (rescale_pos ht c pos).ne'
  have h₂ := (offDiag_pos ht hp).ne'
  obtain ⟨g, _, eq⟩ := positive_exchanges ht hp
  have h₃ := g.ne'
  rw [rescale_step t pos hinj w h, ratio]
  have aux (A B C D : ℝ) (ha : A ≠ 0) (hc : C ≠ 0) (hd : D ≠ 0) (e : A * B = C ^ 2) :
      A * D / (A / C * D) = C ∧ B * (A / C * D) / D = C := by
    constructor
    · apply (div_eq_iff (mul_ne_zero (div_ne_zero ha hc) hd)).mpr
      rw [← mul_assoc C, mul_div_cancel₀ _ hc]
    · apply (div_eq_iff hd).mpr
      rw [← mul_assoc B, ← mul_div_assoc, mul_comm B, e, sq, mul_div_cancel_right₀ _ hc]
  exact aux _ _ _ _ h₃ h₂ h₁ eq

end Rescale

end FourierSchur.Hecke

end
end
