import Reference.Foundations.CircuitModel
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
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem between_antitone {lam mu : Shape} (h : Between lam mu) : Antitone mu := by sorry

theorem lower_between {lam mu : Shape} {k : ℕ} (h : Between lam mu)
    (bad : lam (k+1) < mu k) : Between lam (lower k mu) := by sorry

theorem lower_injOn (lam : Shape) (k : ℕ) :
    Set.InjOn (lower k) {mu | lam (k+1) < mu k} := by sorry

variable {q : ℝ}

theorem factor_nonneg (hq : 0 ≤ q) (hq' : q ≤ 1) (d : ℕ) :
    0 ≤ 1 - q ^ d := by sorry

theorem factor_mono (hq : 0 ≤ q) (hq' : q ≤ 1) {a b : ℕ} (h : a ≤ b) :
    1 - q ^ a ≤ 1 - q ^ b := by sorry

/-- Telescoping after missing factors are filled in. The bound is in
cross-multiplied form and does not require a continuity argument at q=1. -/
theorem telescope (hq : 0 ≤ q) (hq' : q ≤ 1) (s : Finset ℕ) (f : ℕ → ℕ)
    (hinc : ∀ i ∈ s, ∀ j ∈ s, i < j → f i < f j)
    (b : ℕ) (hl : ∀ i ∈ s, b ≤ f i) :
    (1 - q ^ b) * (∏ i ∈ s, (1 - q ^ (f i + 1))) ≤ ∏ i ∈ s, (1 - q ^ f i) := by sorry

/-- The Weyl numerator factors for fixed upper row i. -/
def row (n : ℕ) (q : ℝ) (mu : Shape) (i : ℕ) : ℝ :=
  ∏ j ∈ Ico (i + 1) n, (1 - q ^ (mu i + j - (mu j + i)))

theorem row_nonneg (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) (mu : Shape) (i : ℕ) :
    0 ≤ row n q mu i := by sorry

theorem row_other (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) (mu : Shape) {k i : ℕ}
    (hi : i ≠ k) : row n q mu i ≤ row n q (lower k mu) i := by sorry

theorem row_self (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) {lam mu : Shape} {k : ℕ}
    (h : Between lam mu) (bad : lam (k+1) < mu k) :
    (1 - q) * row n q mu k ≤ row n q (lower k mu) k := by sorry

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
    prob n q lam mu = weight n q mu / den n q / Z (n+1) q lam := by sorry

theorem den_nonneg (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) : 0 ≤ den n q := by sorry

theorem Z_nonneg (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) (lam : Shape) :
    0 ≤ Z n q lam := by sorry

theorem prob_nonneg (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) (lam mu : Shape) :
    0 ≤ prob n q lam mu := by sorry

/-- The factor q^(k+1) is exact. The Weyl correction contributes at most (1-q)⁻¹. -/
theorem weight_ratio (hq : 0 ≤ q) (hq' : q ≤ 1) {n k : ℕ} (hk : k < n)
    {lam mu : Shape} (h : Between lam mu) (bad : lam (k+1) < mu k) :
    (1 - q) * weight n q mu ≤ q ^ (k+1) * weight n q (lower k mu) := by sorry

theorem prob_ratio (hq : 0 ≤ q) (hq' : q ≤ 1) {n k : ℕ} (hk : k < n)
    {lam mu : Shape} (h : Between lam mu) (bad : lam (k+1) < mu k) :
    (1 - q) * prob n q lam mu ≤ q ^ (k+1) * prob n q lam (lower k mu) := by sorry

/-- D.4 tail. The support consists of all interlacing shapes of at most n rows.
Only subnormalization of the finite measure is needed. -/
theorem deletion_tail (hq : 0 ≤ q) (hq' : q < 1) {n k : ℕ} (hk : k < n)
    (lam : Shape) (S : Finset Shape)
    (support : ∀ mu, mu ∈ S ↔ Between lam mu ∧ ∀ i, n ≤ i → mu i = 0)
    (mass : (∑ mu ∈ S, prob n q lam mu) ≤ 1) :
    (∑ mu ∈ S with lam (k+1) < mu k, prob n q lam mu) ≤ q ^ (k+1) / (1-q) := by sorry

/-! ## Last-row factors of (D.4) -/

theorem triangle_succ (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∏ i ∈ range (n+1), ∏ j ∈ Ico (i+1) (n+1), f i j) =
      (∏ i ∈ range n, ∏ j ∈ Ico (i+1) n, f i j) * ∏ i ∈ range n, f i n := by sorry

theorem factor_pos (hq : 0 ≤ q) (hq' : q < 1) {d : ℕ} (hd : 0 < d) :
    0 < 1 - q ^ d := by sorry

theorem Z_pos (hq : 0 < q) (hq' : q < 1) {lam : Shape} (hl : Antitone lam) (n : ℕ) :
    0 < Z n q lam := by sorry

def bottom (n : ℕ) (q : ℝ) (lam : Shape) : ℝ :=
  ∏ i ∈ range n, (1 - q ^ (n - i)) / (1 - q ^ (lam i + n - (lam n + i)))

theorem bottom_pos (hq : 0 ≤ q) (hq' : q < 1) {lam : Shape} (hl : Antitone lam)
    (n : ℕ) : 0 < bottom n q lam := by sorry

theorem bottom_le_one (hq : 0 ≤ q) (hq' : q < 1) {lam : Shape} (hl : Antitone lam)
    (n : ℕ) : bottom n q lam ≤ 1 := by sorry

/-- D.5, minimal bottom-letter mass from the principal specialization. -/
theorem bottom_formula (hq : 0 < q) (hq' : q < 1) {lam : Shape} (hl : Antitone lam)
    (n : ℕ) : q ^ (n * lam n) * Z n q lam / Z (n+1) q lam = bottom n q lam := by sorry

/-- Squared crossing coefficient, written with D = r+1. -/
def crossing (q : ℝ) (r : ℕ) : ℝ :=
  (1-q^r)*(1-q^(r+2))/(1-q^(r+1))^2

theorem crossing_identity (hq : 0 ≤ q) (hq' : q < 1) (r : ℕ) :
    1 - q^r * (1-q)^2 / (1-q^(r+1))^2 = crossing q r := by sorry

theorem crossing_pos (hq : 0 ≤ q) (hq' : q < 1) {r : ℕ} (hr : 0 < r) :
    0 < crossing q r := by sorry

theorem crossing_le_one (hq : 0 ≤ q) (hq' : q < 1) (r : ℕ) :
    crossing q r ≤ 1 := by sorry

/-! ## Exceptional width and the uncancelled diagonal factors -/

/-- Taking out the rectangle of width v leaves fewer than u/2 nonempty
rows. If v=w the excess is empty, so only the other branch is needed. -/
theorem excess_height {u v M : ℕ} (hu : 0 < u) (hcap : 2*M ≤ u*v)
    (lam : Shape) (hm : ∑ i ∈ range u, lam i ≤ M) :
    2 * #{i ∈ range u | v < lam i} < u := by sorry

theorem residual_gap {u d h : ℕ} (hd : 8*d ≤ u) (hh : 2*h < u) :
    2*d ≤ u-2*d+1-h ∧ u ≤ 4*(u-2*d+1-h) := by sorry

/-- The exceptional mass of a product is bounded by the sum of the single
factor exceptions. The factors are allowed to exceed one. -/
theorem product_loss {ι : Type*} (s : Finset ι) (x : ι → ℝ) {b : ℝ}
    (_hb : 0 ≤ b) (hb' : b ≤ 1) (hx : ∀ i ∈ s, 1-b ≤ x i) :
    1 - ∏ i ∈ s, x i ≤ (s.card : ℝ)*b := by sorry

/-- Product estimate for (5.8). The hook exponents for the shorter alphabet
are at least d; for the longer alphabet the exponents are positive. -/
theorem hook_loss {ι : Type*} (hq : 0 ≤ q) (hq' : q < 1) (s : Finset ι)
    (a b : ι → ℕ) {d : ℕ} (ha : ∀ i ∈ s, d ≤ a i) (hb : ∀ i ∈ s, 0 < b i) :
    1 - (∏ i ∈ s, (1-q^(a i))/(1-q^(b i))) ≤ (s.card : ℝ)*q^d := by sorry

/-- Uncancelled factors of (D.4) are bounded from both sides. The
cross-multiplied proof avoids an asymptotic logarithm estimate. -/
theorem ratio_control {a b e : ℝ} (he : 0 ≤ e) (hs : e ≤ 1/2)
    (ha : 1-e ≤ a) (ha' : a ≤ 1) (hb : 1-e ≤ b) (hb' : b ≤ 1) :
    |a/b - 1| ≤ 2*e := by sorry

theorem factor_ratio {ι κ : Type} (hq : 0 ≤ q) (hq' : q < 1)
    (S : Finset ι) (T : Finset κ) (f : ι → ℕ) (g : κ → ℕ) {d N : ℕ}
    (hf : ∀ i ∈ S, d ≤ f i) (hg : ∀ j ∈ T, d ≤ g j)
    (hs : S.card ≤ N) (ht : T.card ≤ N) (hsmall : (N:ℝ)*q^d ≤ 1/2) :
    |(∏ i ∈ S, (1-q^(f i))) / (∏ j ∈ T, (1-q^(g j))) - 1| ≤ 2*((N:ℝ)*q^d) := by sorry

/-- Signed products of square roots left after the common rows cancel in
(D.4). Exponents may repeat, so the two lists are indexed independently. -/
def DiagonalEntry (q : ℝ) (d N : ℕ) (x : ℝ) : Prop :=
  0 ≤ x ∧ ∃ (m n : ℕ) (f g : ℕ → ℕ), m ≤ N ∧ n ≤ N ∧
    (∀ i ∈ range m, d ≤ f i) ∧ (∀ i ∈ range n, d ≤ g i) ∧
    x^2 = (∏ i ∈ range m, (1-q^(f i))) / (∏ j ∈ range n, (1-q^(g j)))

theorem entry_close (hq : 0 ≤ q) (hq' : q < 1) {d N : ℕ}
    (hsmall : (N:ℝ)*q^d ≤ 1/2) {x : ℝ} (hx : DiagonalEntry q d N x) :
    |x - 1| ≤ 2*((N:ℝ)*q^d) := by sorry

section Operators

variable {X Y : Type} [Fintype X] [Fintype Y]

abbrev Words (X : Type) := EuclideanSpace ℂ X

def diagonal (a : X → ℝ) (ψ : Words X) : Words X :=
  WithLp.toLp 2 fun i => a i • ψ i

theorem diagonal_error {b : ℝ} (hb : 0 ≤ b) (a : X → ℝ) (ha : ∀ i, |a i - 1| ≤ b)
    (ψ : Words X) : ‖diagonal a ψ - ψ‖ ≤ b * ‖ψ‖ := by sorry

/-- The norm comparison after imposing all prefix matches, including the
trivial large-error branch. -/
theorem matched_bound (hq : 0 ≤ q) (hq' : q < 1) {d N : ℕ}
    (U V : Words X →L[ℂ] Words Y) (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1)
    (a : X → ℝ) (b : Y → ℝ) (ha : ∀ i, DiagonalEntry q d N (a i))
    (hb : ∀ j, DiagonalEntry q d N (b j))
    (hrel : ∀ ψ, diagonal b (U ψ) = V (diagonal a ψ)) :
    ‖U-V‖ ≤ 4*((N:ℝ)*q^d) := by sorry

theorem chain_estimate {E : Type*} [NormedAddCommGroup E] (x : ℕ → E)
    (n : ℕ) (e : ℝ) (h : ∀ j < n, ‖x j - x (j+1)‖ ≤ e) :
    ‖x 0 - x n‖ ≤ (n:ℝ) * e := by sorry

theorem coarse_root {x z : ℝ} (n : ℕ) (hx : x^2 ≤ (n:ℝ)*z)
    (hz : 0 ≤ z) : x ≤ ((n:ℝ)+1)*Real.sqrt z := by sorry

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
      ((h:ℝ) * (2*K*((r:ℝ)+1) + 4*N) + ((S.card:ℝ)+1)) * Real.sqrt (q^d/(1-q)) := by sorry

end Operators

/-! ## Evaluating the principal specialization -/

theorem triangle_range (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∏ i : Fin n, ∏ j ∈ Ioi i, f i.val j.val) =
      ∏ i ∈ range n, ∏ j ∈ Ico (i+1) n, f i j := by sorry

theorem triangle_incoming (n : ℕ) (f : ℕ → ℝ) :
    (∏ i ∈ range n, ∏ j ∈ Ico (i+1) n, f j) = ∏ j ∈ range n, f j ^ j := by sorry

def roots (n : ℕ) (q : ℝ) (lam : Shape) (i : ℕ) : ℝ :=
  q ^ (lam i + (n - 1 - i))

theorem vandermonde_eval (n : ℕ) (q : ℝ) {lam : Shape} (hl : Antitone lam) :
    (Matrix.vandermonde (fun i : Fin n => roots n q lam i.val)).det =
    (∏ j ∈ range n, roots n q lam j ^ j) * (∏ i ∈ range n, row n q lam i) := by sorry

theorem root_shift (n : ℕ) (q : ℝ) (lam : Shape) :
    (∏ j ∈ range n, roots n q lam j ^ j) =
      (∏ j ∈ range n, roots n q 0 j ^ j) * q ^ (∑ i ∈ range n, i*lam i) := by sorry

theorem vandermonde_zero (n : ℕ) (q : ℝ) :
    (Matrix.vandermonde (fun i : Fin n => roots n q 0 i.val)).det =
    (∏ j ∈ range n, roots n q 0 j ^ j) * den n q := by sorry

theorem den_pos (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) : 0 < den n q := by sorry

theorem vandermonde_zero_pos (n : ℕ) (hq : 0 < q) (hq' : q < 1) :
    0 < (Matrix.vandermonde (fun i : Fin n => roots n q 0 i.val)).det := by sorry

theorem vandermonde_quotient (n : ℕ) (hq : 0 < q) (_hq' : q < 1)
    {lam : Shape} (hl : Antitone lam) :
    (Matrix.vandermonde (fun i : Fin n => roots n q lam i.val)).det /
      (Matrix.vandermonde (fun i : Fin n => roots n q 0 i.val)).det = Z n q lam := by sorry

/-- Scalar diagonal of the partial trace of T (I ⊗ D) for a fixed letter.
Here t q = t⁻¹, i.e. q=t⁻². -/
theorem partial_trace {t : ℝ} (hq : t*q = t⁻¹) (i : ℕ) :
    t*q^i + (t-t⁻¹) * (∑ j ∈ range i, q^j) = t := by sorry

/-- The scalar specialization of (5.7) in terms of t. -/
theorem row_exponent {t : ℝ} (ht : 1 < t) (d : ℕ) :
    Real.sqrt (((t⁻¹)^2)^d / (1-(t⁻¹)^2)) = (t⁻¹)^d / Real.sqrt (1-(t⁻¹)^2) := by sorry

open FourierSchur.Branching

def trunc (n : ℕ) (lam : Shape) (i : Fin n) : ℕ := lam i.val

def pad {n : ℕ} (m : Fin n → ℕ) (i : ℕ) : ℕ := if h : i < n then m ⟨i,h⟩ else 0

theorem trunc_pad {n : ℕ} (m : Fin n → ℕ) : trunc n (pad m) = m := by sorry

theorem pad_trunc {n : ℕ} {m : Shape} (hm : ∀ i, n ≤ i → m i = 0) :
    pad (trunc n m) = m := by sorry

theorem pad_antitone {n : ℕ} {m : Fin n → ℕ} (hm : Antitone m) : Antitone (pad m) := by sorry

def revVars (n : ℕ) (q : ℝ) (i : Fin n) : ℝ := q ^ i.rev.val

theorem alternant_eval (n : ℕ) (lam : Shape) (q : ℝ) :
    alternant (trunc n lam) (revVars n q) =
      ((Equiv.Perm.sign (@Fin.revPerm n) : ℤ) : ℝ) *
        (Matrix.vandermonde (fun i : Fin n => roots n q lam i.val)).det := by sorry

theorem principal_specialization (n : ℕ) (hq : 0 < q) (hq' : q < 1)
    {lam : Shape} (hl : Antitone lam) :
    schur (trunc n lam) (revVars n q) = Z n q lam := by sorry

theorem schur_homogeneous (n : ℕ) (m : Fin n → ℕ) (x : Fin n → ℝ) (a : ℝ) :
    schur m (fun i => a * x i) = a ^ (∑ i, m i) * schur m x := by sorry

theorem Z_branch (n : ℕ) (hq : 0 < q) (hq' : q < 1) {lam : Shape} (hl : Antitone lam) :
    Z (n+1) q lam =
      ∑ m ∈ below (trunc (n+1) lam), q^(∑ i, m i) * Z n q (pad m) := by sorry

def supportSet (n : ℕ) (lam : Shape) : Finset Shape := by
  classical
  exact (below (trunc (n+1) lam)).image pad

theorem supportSet_iff {n : ℕ} {lam : Shape} (hz : ∀ i, n+1 ≤ i → lam i = 0)
    (mu : Shape) : mu ∈ supportSet n lam ↔ Between lam mu ∧ ∀ i, n ≤ i → mu i = 0 := by sorry

theorem prob_sum (n : ℕ) (hq : 0 < q) (hq' : q < 1) {lam : Shape} (hl : Antitone lam) :
    ∑ mu ∈ supportSet n lam, prob n q lam mu = 1 := by sorry

/-- Full normalized interlacing-law bound of (D.3), with no normalization
or support hypotheses beyond the partition itself. -/
theorem residual_tail (hq : 0 < q) (hq' : q < 1) {n k : ℕ} (hk : k < n)
    {lam : Shape} (hl : Antitone lam) (hz : ∀ i, n+1 ≤ i → lam i = 0) :
    (∑ mu ∈ supportSet n lam with lam (k+1) < mu k, prob n q lam mu) ≤ q ^ (k+1) / (1-q) := by sorry

def ascVars (n : ℕ) (q : ℝ) (i : Fin n) : ℝ := q ^ i.val

theorem alternant_eval_asc (n : ℕ) (lam : Shape) (q : ℝ) :
    alternant (trunc n lam) (ascVars n q) =
        (Matrix.vandermonde (fun i : Fin n => roots n q lam i.val)).det := by sorry

theorem principal_specialization_asc (n : ℕ) (hq : 0 < q) (hq' : q < 1)
    {lam : Shape} (hl : Antitone lam) :
    schur (trunc n lam) (ascVars n q) = Z n q lam := by sorry

/-- Deletion in the opposite direction, retaining all letters except the
largest. The exponent is n times the number of deleted cells. -/
def largeProb (n : ℕ) (q : ℝ) (lam mu : Shape) : ℝ :=
  q ^ (n * ((∑ i ∈ range (n+1), lam i) - (∑ i ∈ range n, mu i))) *
      Z n q mu / Z (n+1) q lam

theorem largeProb_sum (n : ℕ) (hq : 0 < q) (hq' : q < 1) {lam : Shape}
    (hl : Antitone lam) : ∑ mu ∈ supportSet n lam, largeProb n q lam mu = 1 := by sorry

theorem largeProb_min (n : ℕ) (hq : 0 < q) (hq' : q < 1) {lam : Shape}
    (hl : Antitone lam) :
    largeProb n q lam lam = bottom n q lam := by sorry

theorem largeProb_min_padded (n : ℕ) (hq : 0 < q) (hq' : q < 1) {lam : Shape}
    (hl : Antitone lam) :
    largeProb n q lam (pad (trunc n lam)) = bottom n q lam := by sorry

def mismatch (b k : ℕ) (mu : Shape) : ℝ := if mu k = b then 0 else 1

theorem mismatch_step (hq : 0 < q) (hq' : q < 1) {n k : ℕ} (hk : k < n)
    {lam : Shape} (hl : Antitone lam) (hz : ∀ i, n+1 ≤ i → lam i = 0) (b : ℕ) :
    (∑ mu ∈ supportSet n lam, prob n q lam mu * mismatch b k mu) ≤
      mismatch b (k+1) lam + q^(k+1)/(1-q) := by sorry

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
      (∑ mu ∈ S 0, p 0 mu * mismatch b (k+r) mu) + (r:ℝ)*(q^(k+1)/(1-q)) := by sorry

/-! ## The content product in (5.8) -/

def hookRow (q : ℝ) (n i b : ℕ) : ℝ :=
  ∏ k ∈ range b, (1-q^(n+k-i))

def hook (q : ℝ) (n h : ℕ) (lam : Shape) : ℝ :=
  ∏ i ∈ range h, hookRow q n i (lam i)

theorem hookRow_pos (hq : 0 ≤ q) (hq' : q < 1) {n i : ℕ} (hi : i < n)
    (b : ℕ) : 0 < hookRow q n i b := by sorry

theorem hook_pos (hq : 0 ≤ q) (hq' : q < 1) {h n : ℕ} (hh : h ≤ n)
    (lam : Shape) : 0 < hook q n h lam := by sorry

theorem hookRow_shift (hq : 0 ≤ q) (hq' : q < 1) {n i : ℕ} (hi : i < n) (b : ℕ) :
    hookRow q n i b / hookRow q (n+1) i b =
      (1-q^(n-i))/(1-q^(b+n-i)) := by sorry

theorem hook_shift (hq : 0 ≤ q) (hq' : q < 1) {h n : ℕ} (hh : h ≤ n) {lam : Shape}
    (hz : ∀ i, h ≤ i → lam i = 0) :
    hook q n h lam / hook q (n+1) h lam = bottom n q lam := by sorry

theorem hook_ratio (hq : 0 < q) (hq' : q < 1) {h j c : ℕ} (hh : h ≤ j) (hj : j ≤ c)
    {lam : Shape} (hl : Antitone lam) (hz : ∀ i, h ≤ i → lam i = 0) :
    Z j q lam / Z c q lam = hook q j h lam / hook q c h lam := by sorry

theorem hook_bound (hq : 0 < q) (hq' : q < 1) {h j c : ℕ} (hh : h ≤ j) (hj : j ≤ c)
    {lam : Shape} (hl : Antitone lam) (hz : ∀ i, h ≤ i → lam i = 0) :
    1 - Z j q lam / Z c q lam ≤ ((∑ i ∈ range h, lam i) : ℝ) * q^(j+1-h) := by sorry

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
    ‖(U-F) ψ‖^2 = ∑ i, (∑ j with a i ≠ j, p i j) * ‖ψ i‖^2 := by sorry

theorem filter_bound {a : X → J} {b : Y → J} {U F : Words X →L[ℂ] Words Y}
    {p : X → J → ℝ} (hf : IsFilter a b U F) (hd : DiagonalLaw b U p)
    {e : ℝ} (he : 0 ≤ e) (hp : ∀ i, (∑ j with a i ≠ j, p i j) ≤ e) :
    ‖U-F‖^2 ≤ e := by sorry

theorem filter_contract {a : X → J} {b : Y → J} {U F : Words X →L[ℂ] Words Y}
    (hf : IsFilter a b U F) : ‖F‖ ≤ ‖U‖ := by sorry

theorem mask_add {Z I : Type} [DecidableEq I] (a : Z → I) (j : I) (ψ φ : Words Z) :
    mask a j (ψ+φ) = mask a j ψ + mask a j φ := by sorry

theorem mask_smul {Z I : Type} [DecidableEq I] (a : Z → I) (j : I) (z : ℂ) (ψ : Words Z) :
    mask a j (z • ψ) = z • mask a j ψ := by sorry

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
    IsFilter a b U (oneFilter a b U) := by sorry

theorem oneFilter_sub {I : Type} [DecidableEq I] (a : X → I) (b : Y → I) (U V : Words X →L[ℂ] Words Y) :
    oneFilter a b (U-V) = oneFilter a b U - oneFilter a b V := by sorry

/-- Prefix filters are applied on the outside, so their operator-norm
contractivity applies directly to the next increment. -/
def filters (a : ℕ → X → J) (b : ℕ → Y → J) : ℕ →
    (Words X →L[ℂ] Words Y) → (Words X →L[ℂ] Words Y)
  | 0, U => U
  | n+1, U => filters a b n (oneFilter (a n) (b n) U)

theorem filters_contract (a : ℕ → X → J) (b : ℕ → Y → J) (n : ℕ)
    (U : Words X →L[ℂ] Words Y) : ‖filters a b n U‖ ≤ ‖U‖ := by sorry

theorem filters_sub {I : Type} [DecidableEq I] (a : ℕ → X → I) (b : ℕ → Y → I) (n : ℕ)
    (U V : Words X →L[ℂ] Words Y) :
    filters a b n (U-V) = filters a b n U - filters a b n V := by sorry

theorem filters_step (a : ℕ → X → J) (b : ℕ → Y → J) (n : ℕ)
    (U : Words X →L[ℂ] Words Y) {p : X → J → ℝ} (hd : DiagonalLaw (b n) U p)
    {e : ℝ} (he : 0 ≤ e) (hp : ∀ i, (∑ j with a n i ≠ j, p i j) ≤ e) :
    ‖filters a b n U - filters a b (n+1) U‖^2 ≤ e := by sorry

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
    Comparison q d r K N U V := by sorry

end Matching

/-! ## Row-pair amplitudes and their factor count -/

/-- A product with N numerator and N denominator factors, as in (D.4). -/
def Ratio (q : ℝ) (d N : ℕ) (x : ℝ) : Prop :=
  ∃ f g : ℕ → ℕ, (∀ i < N, d ≤ f i) ∧ (∀ i < N, d ≤ g i) ∧
    x = (∏ i ∈ range N, (1-q^(f i))) / (∏ j ∈ range N, (1-q^(g j)))

theorem ratio_one (q : ℝ) (d : ℕ) : Ratio q d 0 1 := by sorry

theorem ratio_single {d a b : ℕ} (q : ℝ) (ha : d ≤ a) (hb : d ≤ b) :
    Ratio q d 1 ((1-q^a)/(1-q^b)) := by sorry

def join (m : ℕ) (f g : ℕ → ℕ) (i : ℕ) := if i < m then f i else g (i-m)

theorem join_prod (q : ℝ) (m n : ℕ) (f g : ℕ → ℕ) :
    (∏ i ∈ range (m+n), (1-q^(join m f g i))) =
      (∏ i ∈ range m, (1-q^(f i))) * (∏ j ∈ range n, (1-q^(g j))) := by sorry

theorem ratio_mul {d m n : ℕ} {x y : ℝ} (hx : Ratio q d m x) (hy : Ratio q d n y) :
    Ratio q d (m+n) (x*y) := by sorry

theorem ratio_prod {d : ℕ} {ι : Type*} (S : Finset ι) (f : ι → ℝ) (c : ι → ℕ)
    (hf : ∀ i ∈ S, Ratio q d (c i) (f i)) :
    Ratio q d (∑ i ∈ S, c i) (∏ i ∈ S, f i) := by sorry

theorem ratio_sqrt (hq : 0 ≤ q) (hq' : q < 1) {d m N : ℕ} (hd : 0 < d) {x : ℝ}
    (hx : Ratio q d m x) (hN : m ≤ N) : DiagonalEntry q d N (Real.sqrt x) := by sorry

/-- Entry times in the upper and bottom rows are zero-based.
A crossing is a pair in inverted order. -/
def inversions (l b : ℕ) (u v : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  ((range l) ×ˢ (range b)).filter fun p => v p.2 < u p.1

theorem inversions_card (l b : ℕ) (u v : ℕ → ℕ) :
    (inversions l b u v).card ≤ l*b := by sorry

theorem inverted_lt {l b : ℕ} {u v : ℕ → ℕ} (hu : Monotone u)
    (hv : ∀ j < b, u j < v j) {p : ℕ × ℕ} (hp : p ∈ inversions l b u v) :
    p.2 < p.1 := by sorry

def crossings (q : ℝ) (d l b : ℕ) (u v : ℕ → ℕ) : ℝ :=
  ∏ p ∈ inversions l b u v, crossing q (d + p.1 - p.2 - 1)

theorem crossings_ratio {d l b D : ℕ} (q : ℝ) (hd : D ≤ d) {u v : ℕ → ℕ}
    (hu : Monotone u) (hv : ∀ j < b, u j < v j) :
    Ratio q D (2*(inversions l b u v).card) (crossings q d l b u v) := by sorry

def initialPair (q : ℝ) (d l b : ℕ) : ℝ :=
  (1-q^d)*(1-q^(l+d-b))/(1-q^(l+d))^2

theorem initialPair_ratio {d l b D : ℕ} (q : ℝ) (hd : D ≤ d) (hb : b ≤ l) :
    Ratio q D 2 (initialPair q d l b) := by sorry

/-- The explicit two-row scalar, including crossings in both words. -/
def pairWeight (q : ℝ) (d l b : ℕ) (u v u' v' : ℕ → ℕ) : ℝ :=
  initialPair q d l b * crossings q d l b u v * crossings q d l b u' v'

theorem pairWeight_count {d l b D : ℕ} (q : ℝ) (hd : D ≤ d) (hb : b ≤ l)
    {u v u' v' : ℕ → ℕ} (hu : Monotone u) (hu' : Monotone u')
    (hv : ∀ j < b, u j < v j) (hv' : ∀ j < b, u' j < v' j) :
    ∃ n ≤ 2 + 4*l*b, Ratio q D n (pairWeight q d l b u v u' v') := by sorry

/-- With both bottom rows placed last the squared coefficient
p(λ⁻)²/p(λ) splits into the initial two-row factors. -/
theorem initial_pair_formula (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ)
    {lam : Shape} (hl : Antitone lam) :
    bottom n q (pad (trunc n lam)) ^ 2 / bottom n q lam =
      ∏ i ∈ range n, initialPair q (n-i) (lam i) (lam n) := by sorry

theorem cancel_match {a b p r c : ℝ} {x y : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (h₁ : a^2 = c*p) (h₂ : b^2 = c*r)
    (hxy : a • x = b • y) : Real.sqrt p • x = Real.sqrt r • y := by sorry

theorem diagonal_from_rows {ι : Type} (hq : 0 ≤ q) (hq' : q < 1) {D : ℕ} (hD : 0 < D)
    (S : Finset ι) (f : ι → ℝ) (l : ι → ℕ) (b : ℕ)
    (hf : ∀ i ∈ S, ∃ n ≤ 2+4*l i*b, Ratio q D n (f i)) :
    DiagonalEntry q D (2*S.card + 4*b*(∑ i ∈ S, l i)) (Real.sqrt (∏ i ∈ S, f i)) := by sorry

/-- From a label-dependent hook loss to an operator-norm estimate on
superpositions. Different input labels may use different excess shapes. -/
theorem width_operator {X Y : Type} [Fintype X] [Fintype Y]
    (hq : 0 < q) (hq' : q < 1) {d M : ℕ}
    (W : Words X →L[ℂ] Words Y) (p : X → ℝ)
    (hd : ∀ ψ, ‖W ψ‖^2 = ∑ i, p i * ‖ψ i‖^2)
    (hw : ∀ i, ∃ (lam : Shape) (h j c : ℕ), h ≤ j ∧ j ≤ c ∧ d ≤ j+1-h ∧
      Antitone lam ∧ (∀ t, h ≤ t → lam t = 0) ∧ (∑ k ∈ range h, lam k) ≤ M ∧
      p i ≤ 1 - Z j q lam / Z c q lam) :
    ‖W‖^2 ≤ (M:ℝ)*q^d := by sorry

end
end FourierSchur.RowCut

end

-- Row Tableaux
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (j : Fin (l i)) : i ≤ t.val i j := by sorry

variable {l : Fin (d+1) → ℕ} {m : Fin d → ℕ}

def cut (t : Rows l) (i : Fin d) : ℕ :=
  (Finset.univ.filter fun j => (t.val i.castSucc j).val < d).card

theorem cut_iff (t : Rows l) (i : Fin d) (j : Fin (l i.castSucc)) :
    j.val < cut t i ↔ (t.val i.castSucc j).val < d := by sorry

theorem cut_below (hl : Antitone l) (t : Rows l) : cut t ∈ below l := by sorry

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
      else Fin.last d := by sorry

theorem put_last (l : Fin (d+1) → ℕ) (t : Rows m) (j : Fin (l (Fin.last d))) :
    put l t (Fin.last d) j = Fin.last d := by sorry

theorem put_mono (hl : Antitone l) (hm : m ∈ below l) (t : Rows m)
    (i i' : Fin (d+1)) (j : Fin (l i)) (j' : Fin (l i')) (hi : i ≤ i') (hj : j.val ≤ j'.val) :
    put l t i j ≤ put l t i' j' ∧ (i < i' → put l t i j < put l t i' j') := by sorry

def fill (hl : Antitone l) (m : ↥(below l)) (t : Rows m.val) : Rows l :=
  ⟨put l t,put_mono hl m.property t⟩

theorem cut_fill (hl : Antitone l) (m : ↥(below l)) (t : Rows m.val) :
    cut (fill hl m t) = m.val := by sorry

theorem fill_bijective (hl : Antitone l) :
    Function.Bijective (fun p : Σ m : ↥(below l), Rows m.val => fill hl p.1 p.2) := by sorry

variable {R : Type*} [CommRing R]

def value {n : ℕ} {a : Fin n → ℕ} (x : Fin n → R) (t : Rows a) : R :=
  ∏ i, ∏ j, x (t.val i j)

theorem prod_piece {a b : ℕ} (h : a ≤ b) (x : Fin a → R) (y : R) :
    (∏ j : Fin b, if hj : j.val < a then x ⟨j.val,hj⟩ else y) =
      (∏ j, x j) * y ^ (b - a) := by sorry

theorem value_fill (hl : Antitone l) (m : ↥(below l)) (t : Rows m.val)
    (x : Fin (d+1) → R) :
    value x (fill hl m t) = stripWeight l m.val (x (Fin.last d)) *
      value (fun i => x i.castSucc) t := by sorry

theorem sum_value {n : ℕ} (a : Fin n → ℕ) (ha : Antitone a) (x : Fin n → R) :
    (∑ t : Rows a, value x t) = schur a x := by sorry

end FourierSchur.RowTableaux

end
end

-- Schur Independent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem monomial_injective : Function.Injective (monomial (d := d)) := by sorry

def evalPoly (d : ℕ) : ((Fin d → ℕ) →₀ ℂ) →ₗ[ℂ] ((Fin d → ℂ) → ℂ) :=
  Finsupp.linearCombination ℂ (fun a x => monomial a x)

theorem eval_injective (d : ℕ) : Function.Injective (evalPoly d) := by sorry

def shifted (l : Fin d → ℕ) (i : Fin d) : ℕ := l i + (d - 1 - i.val)

theorem shifted_strict {l : Fin d → ℕ} (h : Antitone l) : StrictAnti (shifted l) := by sorry

theorem shifted_eq {l a : Fin d → ℕ} (hl : Antitone l) (ha : Antitone a)
    (σ : Equiv.Perm (Fin d)) :
    shifted l ∘ σ.symm = shifted a ↔ σ = 1 ∧ l = a := by sorry

def poly (l : Fin d → ℕ) : (Fin d → ℕ) →₀ ℂ :=
  ∑ σ : Equiv.Perm (Fin d), Finsupp.single (shifted l ∘ σ.symm)
    ((Equiv.Perm.sign σ : ℤ) : ℂ)

theorem eval_poly (l : Fin d → ℕ) (x : Fin d → ℂ) :
    evalPoly d (poly l) x = alternant l x := by sorry

theorem coefficient {l a : Fin d → ℕ} (hl : Antitone l) (ha : Antitone a) :
    (poly l) (shifted a) = if l = a then 1 else 0 := by sorry

variable {I J : Type*} [Fintype I] [Fintype J]

theorem weighted_eval (l : I → Fin d → ℕ) (hl : ∀ i, Antitone (l i))
    (c : I → ℂ) (x : Fin d → ℂ) :
    evalPoly d (∑ i, c i • poly (l i)) x =
      alternant 0 x * ∑ i, c i * schur (l i) x := by sorry

theorem weighted_coeff (l : I → Fin d → ℕ) (hl : ∀ i, Antitone (l i))
    (c : I → ℂ) (a : Fin d → ℕ) (ha : Antitone a) :
    (Finsupp.lapply (R := ℂ) (shifted a)) (∑ i, c i • poly (l i)) =
      ∑ i, if l i = a then c i else 0 := by sorry

theorem compare (l : I → Fin d → ℕ) (m : J → Fin d → ℕ)
    (hl : ∀ i, Antitone (l i)) (hm : ∀ i, Antitone (m i)) (c : I → ℂ) (e : J → ℂ)
    (h : ∀ x : Fin d → ℂ, (∑ i, c i * schur (l i) x) = ∑ j, e j * schur (m j) x)
    (a : Fin d → ℕ) (ha : Antitone a) :
    (∑ i, if l i = a then c i else 0) = ∑ j, if m j = a then e j else 0 := by sorry

theorem independent (l : I → Fin d → ℕ) (hf : Function.Injective l)
    (hl : ∀ i, Antitone (l i)) :
    LinearIndependent ℂ (fun i (x : Fin d → ℂ) => schur (l i) x) := by sorry

end FourierSchur.SchurIndependent

end
end
