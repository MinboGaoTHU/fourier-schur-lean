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
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    den x i ≠ 0 := by sorry

/-- The reciprocal-kernel form of (C.2). -/
theorem row_eq_residue {x : Nodes m} (hx : Function.Injective x)
    (i j : Fin m) (s : ℝ) (hn : x i + s ≠ x j) :
    row x i s j = residue x i s / (x i + s - x j) := by sorry

/-- Interpolation x → y, conjugated by the diagonal of d. -/
def transfer (d x y : Nodes m) : Matrix (Fin m) (Fin m) ℝ :=
  of fun i j => (d i)⁻¹ * (d j * (omitProd x (y i) j / den x j))

def monomials (d x : Nodes m) : Matrix (Fin m) (Fin m) ℝ :=
  diagonal (fun i => (d i)⁻¹) * vandermonde x

theorem interpolate_pow {x : Nodes m} (hx : Function.Injective x) (u : ℝ) (l : Fin m) :
    ∑ j, (omitProd x u j / den x j) * x j ^ (l : ℕ) = u ^ (l : ℕ) := by sorry

theorem transfer_action {d x : Nodes m} (hd : ∀ i, d i ≠ 0)
    (hx : Function.Injective x) (y : Nodes m) :
    transfer d x y * monomials d x = monomials d y := by sorry

theorem monomials_unit {d x : Nodes m} (hd : ∀ i, d i ≠ 0)
    (hx : Function.Injective x) : IsUnit (monomials d x).det := by sorry

theorem transfer_det {d x : Nodes m} (hd : ∀ i, d i ≠ 0)
    (hx : Function.Injective x) (y : Nodes m) :
    (transfer d x y).det = delta y / delta x := by sorry

/-- Explicit inverse, including arbitrary zero shifts, used in the principal minors. -/
theorem transfer_inverse {d x y : Nodes m} (hd : ∀ i, d i ≠ 0)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    (transfer d x y)⁻¹ = transfer d y x := by sorry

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

theorem delta_pos {x : Nodes m} (hx : StrictMono x) : 0 < delta x := by sorry

theorem centered_eq (x : Nodes m) (a : ℝ) (p : Bits m) :
    delta (centered x a p) = delta (fun i => x i + (if p i then 2 * a else 0)) := by sorry

theorem A_empty {x : Nodes m} (hx : Function.Injective x) (a : ℝ) (p : Bits m) :
    A x a p ∅ = transfer (den x) x (centered x a p) := by sorry

theorem A_observe (x : Nodes m) (a : ℝ) (p : Bits m) {U : Finset (Fin m)}
    {i : Fin m} (hi : i ∉ U) (b : Bool) :
    A x a (Function.update p i b) U =
      (A x a p (insert i U)).updateRow i (row x i (signed a b)) := by sorry

theorem A_split (x : Nodes m) (a : ℝ) (p : Bits m) {U : Finset (Fin m)}
    {i : Fin m} (hi : i ∉ U) :
    (A x a p (insert i U)).det =
      ((A x a (Function.update p i false) U).det +
       (A x a (Function.update p i true) U).det) / 2 := by sorry

theorem compatible_split (p : Bits m) {U : Finset (Fin m)}
    {i : Fin m} (hi : i ∉ U) (b : Bool) :
    compatible (Function.update p i b) U =
      (compatible p (insert i U)).filter (fun z => z i = b) := by sorry

theorem mass_split (x : Nodes m) (a : ℝ) (p : Bits m) {U : Finset (Fin m)}
    {i : Fin m} (hi : i ∉ U) :
    mass x a p (insert i U) =
      mass x a (Function.update p i false) U + mass x a (Function.update p i true) U := by sorry

/-- The first identity of (C.3), in the equivalent form 2^m Q(p) = 2^|U| det A. -/
theorem prefix_law {x : Nodes m} (hx : Function.Injective x)
    (a : ℝ) (p : Bits m) (U : Finset (Fin m)) :
    mass x a p U = 2 ^ U.card * (A x a p U).det / 2 ^ m := by sorry

theorem A_pos {x : Nodes m} (hx : ∀ i j, i < j → x i + 1 ≤ x j)
    {a : ℝ} (ha : 0 ≤ a) (ht : 2*a < 1) (p : Bits m) (U : Finset (Fin m)) :
    0 < (A x a p U).det := by sorry

/-- The second identity of (C.3). The row vector times the inverse is the requested
row of E A⁻¹. The probability is computed before observing p i. -/
theorem conditional_zero {x : Nodes m} (hx : ∀ i j, i < j → x i + 1 ≤ x j)
    {a : ℝ} (ha : 0 ≤ a) (ht : 2*a < 1) (p : Bits m) {U : Finset (Fin m)}
    {i : Fin m} (hi : i ∉ U) :
    mass x a (Function.update p i false) U / mass x a p (insert i U) =
      (row x i (-a) ᵥ* (A x a p (insert i U))⁻¹) i / 2 := by sorry

section Geometric

/-- A nonsingleton dyadic interval with right separation w and integer target gaps
satisfies the half-ratio condition. A singleton has ratio zero. -/
theorem interval_ratio {d w u : ℝ} (hd : 1 / 2 ≤ d) (hu : 0 ≤ u)
    (hw : u ≤ w - 1) (hs : w = 1 ∨ 2*w - 1/2 ≤ d) :
    0 ≤ u / d ∧ u / d ≤ 1 / 2 := by sorry

/-- C.4 reciprocal-kernel truncation estimate after degree l. -/
theorem reciprocal_tail {r d : ℝ} (hr : 0 ≤ r) (h : r ≤ 1 / 2) (hd : 1 / 2 ≤ d) (l : ℕ) :
    |1 / (d * (1-r)) - (∑ k ∈ range (l+1), r^k) / d| ≤ 2 * (1/2)^l := by sorry

/-- C.4 logarithmic truncation estimate after degree l. -/
theorem logarithm_tail {r d : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2) (hd : 0 < d) (l : ℕ) :
    |Real.log (d * (1-r)) - (Real.log d -
      ∑ k ∈ range l, r^(k+1) / (k+1))| ≤ (1/2)^l := by sorry

theorem degree_choice (L : ℕ) : (1/2:ℝ)^(100*L) = 1 / ((2:ℝ)^L)^100 := by sorry

end Geometric

section Elimination

/-! Block equations for Algorithm C.1. We work in a ring of blocks, so the order of all
factors matters. The centre column of the inverse has right sides 0, 1, 0. -/

variable {R : Type*} [Ring R]

/-- Eliminate one site after its more distant neighbour has already been eliminated.
F is the previous correction, and B (D-F)⁻¹ C is the new one. -/
theorem eliminate_site (D F B C X Y : R) [Invertible (D - F)]
    (h : D * X - F * X + C * Y = 0) :
    B * X = -(B * ⅟(D - F) * C) * Y := by sorry

/-- The two inward sweeps recover the diagonal block of the inverse. -/
theorem recover_diagonal (D F G B C X Y Z : R) [Invertible (D - F - G)]
    (hl : B * X = -F * Y) (hr : C * Z = -G * Y)
    (hc : B * X + D * Y + C * Z = 1) :
    Y = ⅟(D - F - G) := by sorry

/-- Rounding a received correction is exactly a perturbation of the local diagonal. -/
theorem corrections_perturb_diagonal (D F G e f : R) :
    D - (F + e) - (G + f) = D - (e + f) - F - G := by sorry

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
    Geometry (fun i => (v i : ℝ)) N := by sorry

theorem Geometry.mono (gx : Geometry x N) : StrictMono x := by sorry

theorem Geometry.dist (gx : Geometry x N) {i j : Fin m} (h : i ≠ j) :
    1 ≤ |x i - x j| := by sorry

/-- Ordered, but not necessarily integral, distances telescope independently
to the left and the right. -/
theorem telescope (S : Finset (Fin m)) (t f : Nodes m) {c B : ℝ}
    (hc : 0 < c) (hb : c ≤ B)
    (hh : ∀ k ∈ S, c ≤ t k ∧ t k + 1 ≤ B)
    (hs : ∀ k ∈ S, ∀ l ∈ S, k ≠ l → t k + 1 ≤ t l ∨ t l + 1 ≤ t k)
    (hf : ∀ k ∈ S, 0 ≤ f k ∧ f k * t k ≤ t k + 1) :
    ∏ k ∈ S, f k ≤ B / c := by sorry

theorem two_sided_product (gx : Geometry x N) (i : Fin m) (f : Nodes m) {c B : ℝ}
    (hc : 0 < c) (hb : c ≤ B)
    (hh : ∀ k, k ≠ i → |x i - x k| + c ≤ B)
    (hf : ∀ k, k ≠ i → 0 ≤ f k ∧
      f k * (|x i - x k| - 1 + c) ≤ |x i - x k| - 1 + c + 1) :
    ∏ k ∈ univ.erase i, f k ≤ (B / c)^2 := by sorry

/-- Conditioning of the first product in the completed inverse. -/
theorem denominator_ratio (gx : Geometry x N) {y : Nodes m} {ξ : ℝ}
    (hξ : 0 < ξ) (h1 : ξ ≤ 1)
    (hs : ∀ k, |y k - x k| ≤ (1 - ξ)/2) (i : Fin m) :
    |den x i / den y i| ≤ (N/ξ)^2 := by sorry

theorem omitted_le {u : Nodes m} (i j : Fin m) (h : |u j| ≤ |u i|) :
    (∏ k ∈ univ.erase i, |u k|) ≤ ∏ k ∈ univ.erase j, |u k| := by sorry

/-- Control both E and the second product in the inverse formula. Squaring the
ratio lets us telescope directly and avoid an exponential/harmonic estimate. -/
theorem cross_ratio (gx : Geometry x N) {u : Nodes m} (i j : Fin m)
    (hu : ∀ k, |u k - (x j - x k)| ≤ 1/2) :
    |(∏ k ∈ univ.erase i, u k) / den x j| ≤ N := by sorry

theorem row_bound (gx : Geometry x N) (i j : Fin m) {s : ℝ} (hs : |s| ≤ 1/2) :
    |row x i s j| ≤ N := by sorry

/-- Preserve the determinant factor in the upper bound so that we can use multi-affinity. -/
def Controlled (M : Matrix (Fin m) (Fin m) ℝ) (K : ℝ) : Prop :=
  0 < M.det ∧ ∀ i j, |M.adjugate i j| ≤ K * M.det

theorem controlled_iff {M : Matrix (Fin m) (Fin m) ℝ} {K : ℝ} :
    Controlled M K ↔ 0 < M.det ∧ ∀ i j, |M⁻¹ i j| ≤ K := by sorry

theorem controlled_average (M : Matrix (Fin m) (Fin m) ℝ) (k : Fin m)
    (u v : Nodes m) {K : ℝ} (hu : Controlled (M.updateRow k u) K)
    (hv : Controlled (M.updateRow k v) K) :
    Controlled (M.updateRow k ((2 : ℝ)⁻¹ • (u + v))) K := by sorry

theorem completed_controlled (gx : Geometry x N) {ξ : ℝ} (hξ : 0 < ξ) (h1 : ξ ≤ 1)
    {s : Nodes m} (hs : ∀ i, |s i| ≤ (1-ξ)/2) :
    Controlled (of fun i => row x i (s i)) ((N / ξ)^2 * N) := by sorry

/-- Uniform control for arbitrary averages of the two prescribed rows and
arbitrary small fixed shifts on all other rows. -/
theorem mixed_controlled (gx : Geometry x N) {ξ : ℝ} (hξ : 0 < ξ) (h1 : ξ ≤ 1)
    (U : Finset (Fin m)) (M : Matrix (Fin m) (Fin m) ℝ)
    (ha : ∀ i ∈ U, M i = (2 : ℝ)⁻¹ •
       (row x i (-((1-ξ)/2)) + row x i ((1-ξ)/2)))
    (hs : ∀ i ∉ U, ∃ s : ℝ, |s| ≤ (1-ξ)/2 ∧ M i = row x i s) :
    Controlled M ((N / ξ)^2 * N) := by sorry

theorem row_zero (hx : Function.Injective x) (i : Fin m) :
    row x i 0 = (1 : Matrix (Fin m) (Fin m) ℝ) i := by sorry

def restricted (M : Matrix (Fin m) (Fin m) ℝ) (J : Finset (Fin m)) : Matrix J J ℝ :=
  M.submatrix (fun i : J => i.val) (fun i : J => i.val)

def augmented (M : Matrix (Fin m) (Fin m) ℝ) (J : Finset (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  of fun i => if i ∈ J then M i else (1 : Matrix (Fin m) (Fin m) ℝ) i

theorem restricted_right_inverse {M : Matrix (Fin m) (Fin m) ℝ} {J : Finset (Fin m)}
    (h : IsUnit (augmented M J).det) :
    restricted M J * restricted (augmented M J)⁻¹ J = 1 := by sorry

theorem principal_bound (gx : Geometry x N) {ξ : ℝ} (hξ : 0 < ξ) (h1 : ξ ≤ 1)
    (p : Bits m) (U J : Finset (Fin m)) :
    IsUnit (restricted (A x ((1-ξ)/2) p U) J).det ∧
    ∀ i j, |(restricted (A x ((1-ξ)/2) p U) J)⁻¹ i j| ≤ (N / ξ)^2 * N := by sorry

def E (x : Nodes m) (a : ℝ) : Matrix (Fin m × Bool) (Fin m) ℝ :=
  of fun t => row x t.1 (signed a t.2)

/-- Euclidean operator norm bound, written as an inequality on every real vector. -/
def EuclideanLE {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ v : κ → ℝ, ∑ i, (M.mulVec v i)^2 ≤ B^2 * ∑ j, v j ^ 2

theorem euclidean_of_entries {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix ι κ ℝ} {B K : ℝ} (hB : 0 ≤ B)
    (hn : (Fintype.card ι : ℝ) ≤ B) (hm : (Fintype.card κ : ℝ) ≤ B)
    (hK : 0 ≤ K) (h : ∀ i j, |M i j| ≤ K) : EuclideanLE M (B*K) := by sorry

def shiftScale (N : ℝ) : ℝ := (1 - 1 / N^12) / 2

theorem shiftScale_bounds (hN : 2 ≤ N) :
    0 ≤ shiftScale N ∧ 2 * shiftScale N < 1 := by sorry

theorem E_norm (gx : Geometry x N) (hm : 2 * (m : ℝ) ≤ N) :
    EuclideanLE (E x (shiftScale N)) (N^3) := by sorry

theorem principal_norm (gx : Geometry x N) (hm : (m : ℝ) ≤ N)
    (p : Bits m) (U J : Finset (Fin m)) :
    IsUnit (restricted (A x (shiftScale N) p U) J).det ∧
    EuclideanLE (restricted (A x (shiftScale N) p U) J)⁻¹ (N^28) := by sorry

/-- Lemma C.3, with U the unknown positions and i the next position. -/
theorem lemma_C_3 (gx : Geometry x N) (hm : 2 * (m : ℝ) ≤ N)
    (p : Bits m) {U : Finset (Fin m)} {i : Fin m} (hi : i ∉ U) :
    let a := shiftScale N
    mass x a p (insert i U) = 2 ^ (insert i U).card * (A x a p (insert i U)).det / 2^m ∧
    mass x a (Function.update p i false) U / mass x a p (insert i U) =
      (E x a * (A x a p (insert i U))⁻¹) (i,false) i / 2 ∧
    (∀ J : Finset (Fin m), IsUnit (restricted (A x a p (insert i U)) J).det ∧
      EuclideanLE (restricted (A x a p (insert i U)) J)⁻¹ (N^28)) ∧
    EuclideanLE (E x a) (N^3) := by sorry

end Conditioning

section Stability

variable {R : Type*} [NormedRing R] [CompleteSpace R]

open scoped Ring

/-- A quantitative resolvent bound, including existence of the perturbed inverse.
The application to a received block uses η = 2/B⁶. -/
theorem perturb_inverse {M D : R} {B η : ℝ} (hm : IsUnit M) (hb : ‖M⁻¹ʳ‖ ≤ B)
    (he : ‖D‖ ≤ η) (hsmall : B*η ≤ 1/2) :
    IsUnit (M+D) ∧ ‖(M+D)⁻¹ʳ‖ ≤ 2*B ∧ ‖(M+D)⁻¹ʳ - M⁻¹ʳ‖ ≤ 2*B^2*η := by sorry

theorem rounding_resolvent {M D : R} {B : ℝ} (hm : IsUnit M) (hb : ‖M⁻¹ʳ‖ ≤ B)
    (hB : 2 ≤ B) (he : ‖D‖ ≤ 2 / B^6) :
    IsUnit (M+D) ∧ ‖(M+D)⁻¹ʳ‖ ≤ 2*B ∧ ‖(M+D)⁻¹ʳ - M⁻¹ʳ‖ ≤ 4 / B^4 := by sorry

/-- Propagation through the output E A⁻¹. Both the interpolation matrix and
the row-selected square system can be perturbed. -/
theorem output_perturbation {M D P T : R} {B η K : ℝ}
    (hm : IsUnit M) (hb : ‖M⁻¹ʳ‖ ≤ B) (hd : ‖D‖ ≤ η) (hsmall : B*η ≤ 1/2)
    (hp : ‖P‖ ≤ K) (ht : ‖T‖ ≤ η) :
    ‖(P+T)*(M+D)⁻¹ʳ - P*M⁻¹ʳ‖ ≤ (1 + K*B)*η*(2*B) := by sorry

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
    W = -sweep t * Y := by sorry

/-- Exact diagonal inverse block from both sweeps, for a right-hand side with identity
at this site and zero on the other sites. -/
theorem two_sweeps {l r : List (Site R)} {D X Y Z : R}
    (hl : Homogeneous l Y X) (hr : Homogeneous r Y Z) (hc : D*Y + X + Z = 1)
    (pl : pivots l) (pr : pivots r) (hp : IsUnit (D - sweep l - sweep r)) :
    Y = (D - sweep l - sweep r)⁻¹ʳ := by sorry

end Sweeps

section LocalExpansion

/-- Retain powers of the unshifted coordinates at one dyadic interval. -/
def moment (t v : Nodes m) (I : Finset (Fin m)) (k : ℕ) : ℝ :=
  ∑ j ∈ I, t j^k * v j

theorem merge_moments (t v : Nodes m) {I J : Finset (Fin m)} (h : Disjoint I J) (k : ℕ) :
    moment t v (I ∪ J) k = moment t v I k + moment t v J k := by sorry

theorem add_site (t v : Nodes m) {I : Finset (Fin m)} {j : Fin m}
    (h : j ∉ I) (k : ℕ) :
    moment t v (insert j I) k = t j^k * v j + moment t v I k := by sorry

/-- The binomial expansion expresses every needed local contribution through
the retained moments. -/
theorem local_power (t v : Nodes m) (I : Finset (Fin m)) (l d : ℝ) (k : ℕ) :
    (∑ j ∈ I, ((t j - l) / d)^k * v j) =
      ∑ r ∈ range (k+1), ((-l)^(k-r) * k.choose r / d^k) * moment t v I r := by sorry

theorem reciprocal_moments (t v : Nodes m) (I : Finset (Fin m)) (l d : ℝ) (L : ℕ) :
    (∑ j ∈ I, (∑ k ∈ range (L+1), ((t j - l) / d)^k) * v j) =
      ∑ k ∈ range (L+1),
        ∑ r ∈ range (k+1), ((-l)^(k-r) * k.choose r / d^k) * moment t v I r := by sorry

end LocalExpansion

section Dyadic

/-- For z < t the selected block has width 2^k. For a nonsingleton block
the displayed comparison is precisely the one-block lookahead l + 2w ≤ t. -/
abbrev eligible (t z k : ℕ) : Prop := k = 0 ∨ z / 2^k + 2 ≤ t / 2^k

def level (L t z : ℕ) : ℕ := Nat.findGreatest (eligible t z) L

theorem level_eligible (L t z : ℕ) : eligible t z (level L t z) := by sorry

theorem level_le (L t z : ℕ) : level L t z ≤ L := by sorry

theorem level_mono {t u : ℕ} (h : t ≤ u) (L z : ℕ) : level L t z ≤ level L u z := by sorry

theorem dyadic_parent {k l z y : ℕ} (h : k ≤ l) (he : z / 2^k = y / 2^k) :
    z / 2^l = y / 2^l := by sorry

theorem block_level_eq {L t z y : ℕ}
    (h : z / 2^(level L t z) = y / 2^(level L t z)) :
    level L t z = level L t y := by sorry

/-- Coalescence. Two positions in the same selected interval always remain
in a common interval at later sites. -/
theorem blocks_merge {L t u z y : ℕ} (htu : t ≤ u)
    (h : z / 2^(level L t z) = y / 2^(level L t z)) :
    level L u z = level L u y ∧
    z / 2^(level L u z) = y / 2^(level L u z) := by sorry

/-- Failure of the parent implies at most three occupied slots for any scale. -/
theorem slot_bound {L t z : ℕ} (hz : z < t) (ht : t ≤ 2^L) :
    let k := level L t z
    z / 2^k < t / 2^k ∧ t / 2^k ≤ z / 2^k + 3 := by sorry

/-- Bound on the number of selected dyadic intervals, uniformly in the list. -/
theorem block_count {L t : ℕ} (ht : t ≤ 2^L) :
    ((range t).image (fun z => (level L t z, z / 2^(level L t z)))).card ≤
      (L+1)*3 := by sorry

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
      ‖(P+T)*(M+D)⁻¹ʳ - P*M⁻¹ʳ‖ ≤ 1/N^20 := by sorry

theorem budget_bound (hN : 32 ≤ N) (hB : N^4 ≤ B) :
    1/N^20 + 4/B^4 + 1/B^6 ≤ 1/N^12 := by sorry

theorem clipped_error (hN : 32 ≤ N) (hB : N^4 ≤ B) {u a b c : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1)
    (ha : |a-u| ≤ 1 / N^20) (hb : |b-a| ≤ 4 / B^4) (hc : |c-b| ≤ 1 / B^6) :
    |max 0 (min c 1) - u| ≤ 1 / N^12 := by sorry

end Budget

section PrefixData

variable {x : Nodes m} {N : ℝ}

/-- A uses no bits from U, which may include the bit being predicted. -/
theorem agrees_off_free (x : Nodes m) (a : ℝ) {p q : Bits m} {U : Finset (Fin m)}
    (h : ∀ i ∉ U, p i = q i) : A x a p U = A x a q U := by sorry

theorem mass_positive (gx : Geometry x N) (p : Bits m) (U : Finset (Fin m)) :
    0 < mass x (shiftScale N) p U := by sorry

/-- The interpolated conditional at an arbitrary unobserved site i. -/
def estimate (x : Nodes m) (N : ℝ) (p : Bits m) (U : Finset (Fin m)) (i : Fin m) : ℝ :=
  (E x (shiftScale N) * (A x (shiftScale N) p (insert i U))⁻¹) (i,false) i / 2

theorem estimate_eq (gx : Geometry x N) (p : Bits m) {U : Finset (Fin m)} {i : Fin m}
    (hi : i ∉ U) :
    estimate x N p U i =
      mass x (shiftScale N) (Function.update p i false) U /
      mass x (shiftScale N) p (insert i U) := by sorry

theorem estimate_probability (gx : Geometry x N) (p : Bits m) {U : Finset (Fin m)}
    {i : Fin m} (hi : i ∉ U) : 0 < estimate x N p U i ∧ estimate x N p U i < 1 := by sorry

/-- A fixed-precision numerator. In the manuscript N is a power of two. -/
def numerator (x : Nodes m) (N : ℝ) (p : Bits m) (U : Finset (Fin m)) (i : Fin m) : ℕ :=
  ⌊estimate x N p U i * N^12⌋₊

theorem numerator_prefix (x : Nodes m) (N : ℝ) {p q : Bits m} {U : Finset (Fin m)}
    {i : Fin m} (h : ∀ j ∉ insert i U, p j = q j) :
    numerator x N p U i = numerator x N q U i := by sorry

/-- Exact-arithmetic accuracy and output range of a rounded interpolation query.
This statement does not assign a Boolean gate count to evaluating the query. -/
theorem numerator_error (gx : Geometry x N) (p : Bits m) {U : Finset (Fin m)}
    {i : Fin m} (hi : i ∉ U) :
    (numerator x N p U i : ℝ) < N^12 ∧
    |(numerator x N p U i : ℝ) / N^12 -
      mass x (shiftScale N) (Function.update p i false) U /
      mass x (shiftScale N) p (insert i U)| ≤ 1/N^12 := by sorry

end PrefixData

/-- Direct sums of independent lists preserve the common norm bound. The vector is
given in its block coordinates, allowing unequal lengths and empty lists. -/
theorem euclidean_direct_sum {ι : Type*} [Fintype ι]
    {α β : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (M : ∀ i, Matrix (α i) (β i) ℝ) {B : ℝ}
    (h : ∀ i, EuclideanLE (M i) B) (v : ∀ i, β i → ℝ) :
    (∑ i, ∑ j, ((M i).mulVec (v i) j)^2) ≤ B^2 * ∑ i, ∑ k, (v i k)^2 := by sorry

/-- Other independent list weights cancel out of a single-site conditional. -/
theorem independent_conditional {x : Nodes m} {N : ℝ} (gx : Geometry x N)
    (p : Bits m) {U : Finset (Fin m)} {i : Fin m} (hi : i ∉ U)
    {ι : Type*} [Fintype ι] (W : ι → ℝ) (hw : ∀ j, 0 < W j) :
    (mass x (shiftScale N) (Function.update p i false) U * ∏ j, W j) /
    (mass x (shiftScale N) p (insert i U) * ∏ j, W j) = estimate x N p U i := by sorry

section Kernel

variable {x : Nodes m} {N : ℝ}

def logShift (x : Nodes m) (i : Fin m) (s : ℝ) : ℝ :=
  ∑ k ∈ univ.erase i, (Real.log (x i+s-x k) - Real.log (x i-x k))

def kernelRow (i : Fin m) (s g : ℝ) (r : Nodes m) (j : Fin m) : ℝ :=
  Real.exp g * (if j = i then 1 else s * r j)

theorem shift_gap (gx : Geometry x N) {i j : Fin m} (hne : j ≠ i)
    {s : ℝ} (hs : |s| ≤ 1/2) : 1/2 ≤ |x i+s-x j| := by sorry

theorem diagonal_log_shift (gx : Geometry x N) (i : Fin m) {s : ℝ} (hs : |s| ≤ 1/2) :
    Real.exp (logShift x i s) = row x i s i := by sorry

/-- Exact local output from the logarithmic sum and reciprocal evaluation. -/
theorem kernel_identity (gx : Geometry x N) (i : Fin m) {s : ℝ} (hs : |s| ≤ 1/2)
    (j : Fin m) :
    kernelRow i s (logShift x i s) (fun k => 1 / (x i+s-x k)) j = row x i s j := by sorry

theorem logShift_error (x : Nodes m) (i : Fin m) (s : ℝ) (g h : Nodes m) {δ : ℝ}
    (hδ : 0 ≤ δ) (hm : (m : ℝ) ≤ N)
    (hg : ∀ j, j ≠ i → |g j - Real.log (x i+s-x j)| ≤ δ)
    (hh : ∀ j, j ≠ i → |h j - Real.log (x i-x j)| ≤ δ) :
    |(∑ j ∈ univ.erase i, (g j - h j)) - logShift x i s| ≤ N * (2 * δ) := by sorry

/-- C.5 entrywise stability, with a logarithmic error η and reciprocal error δ. -/
theorem kernel_error (gx : Geometry x N) (i : Fin m) {s g η δ : ℝ} (r : Nodes m)
    (hs : |s| ≤ 1/2) (hg : |g - logShift x i s| ≤ η) (ht : η ≤ 1) (hδ : 0 ≤ δ)
    (hr : ∀ k, k ≠ i → |r k - 1 / (x i+s-x k)| ≤ δ) (j : Fin m) :
    |kernelRow i s g r j - row x i s j| ≤ 2*η*N + 3*N*δ := by sorry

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
    EuclideanLE (assembled (shiftScale N) g r - E x (shiftScale N)) (1/N^80) := by sorry

end Kernel

end FourierSchur.Interpolation

end
end

-- Refinement
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (Matrix.of (fun (i j : Fin m) => x i ^ j.val + t * (x i + b) ^ j.val)).det := by sorry

variable [Nontrivial R]

theorem coefficient_determinant (x : Fin m → R) (b t : R) :
    (Matrix.of (fun (i j : Fin m) => x i ^ j.val + t * (x i + b) ^ j.val)).det =
      (1 + t) ^ m * (vandermonde x).det := by sorry

/-- Equation (C.1), valid without any restriction on x or the shift. -/
theorem generating_identity (x : Fin m → R) (b t : R) :
    ∑ z : Fin m → Bool, t ^ ones z * (vandermonde (moved x b z)).det =
      (1 + t) ^ m * (vandermonde x).det := by sorry

end

/-- The coefficient of t^k in (C.1). -/
theorem coefficient_identity (x : Fin m → ℝ) (b : ℝ) (k : ℕ) :
    ∑ z : Fin m → Bool with ones z = k, (vandermonde (moved x b z)).det =
      (m.choose k : ℝ) * (vandermonde x).det := by sorry

/-- Binary partition (4.3), and the rounded version in C.2. -/
def prob (x : Fin m → ℝ) (b : ℝ) (z : Fin m → Bool) : ℝ :=
  (vandermonde (moved x b z)).det / (2 ^ m * (vandermonde x).det)

theorem prob_sum (x : Fin m → ℝ) (hx : Function.Injective x) (b : ℝ) :
    ∑ z, prob x b z = 1 := by sorry

theorem binomial_count (x : Fin m → ℝ) (hx : Function.Injective x) (b : ℝ) (k : ℕ) :
    ∑ z with ones z = k, prob x b z = (m.choose k : ℝ) / 2 ^ m := by sorry

def Separated (x : Fin m → ℝ) : Prop := ∀ i j, i < j → x i + 1 ≤ x j

theorem Separated.strictMono {x : Fin m → ℝ} (hx : Separated x) : StrictMono x := by sorry

theorem separated_int (x : Fin m → ℤ) (hx : StrictMono x) :
    Separated (fun i => (x i : ℝ)) := by sorry

theorem det_pos {x : Fin m → ℝ} (hx : Separated x) :
    0 < (vandermonde x).det := by sorry

theorem moved_nonneg {x : Fin m → ℝ} (hx : Separated x) {b : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (z : Fin m → Bool) (i j : Fin m) (h : i < j) :
    0 ≤ moved x b z j - moved x b z i := by sorry

theorem prob_nonneg {x : Fin m → ℝ} (hx : Separated x) {b : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (z : Fin m → Bool) :
    0 ≤ prob x b z := by sorry

/-- A consecutive 10 destroys the Vandermonde determinant. -/
theorem forbidden {x : Fin m → ℝ} (z : Fin m → Bool) (i j : Fin m)
    (h : x j = x i + 1) (hi : z i = true) (hj : z j = false) :
    prob x 1 z = 0 := by sorry

def pairs (m : ℕ) : ℕ := ∑ i : Fin m, (Ioi i).card

theorem pairs_le (m : ℕ) : pairs m * 2 ≤ m ^ 2 := by sorry

theorem rounding_domination {x : Fin m → ℝ} (hx : Separated x) {ξ : ℝ}
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) (z : Fin m → Bool) :
    (1 - ξ) ^ pairs m * prob x 1 z ≤ prob x (1 - ξ) z := by sorry

theorem sqrt_overlap {p q c : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (h : c * p ≤ q) : c * p ≤ Real.sqrt p * Real.sqrt q := by sorry

/-- Error from softening the Vandermonde ratio. -/
theorem rounding_distance {x : Fin m → ℝ} (hx : Separated x) {ξ : ℝ}
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) :
    ∑ z, (Real.sqrt (prob x 1 z) - Real.sqrt (prob x (1-ξ) z)) ^ 2 ≤ (m : ℝ) ^ 2 * ξ := by sorry

theorem sqrt_difference_sq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Real.sqrt u - Real.sqrt v)^2 ≤ |u-v| := by sorry

theorem conditional_rotation_error {u v ξ : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (h : |u-v| ≤ ξ) :
    (Real.sqrt u - Real.sqrt v)^2 + (Real.sqrt (1-u) - Real.sqrt (1-v))^2 ≤ 2 * ξ := by sorry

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

theorem layer_zero (x : Fin m → ℝ) (z : Bits m) : layer x z 0 = prob x 1 (z 0) := by sorry

theorem first_difference {x : Fin m → ℝ} {z : Bits m} {h : ℕ} {i j : Fin m}
    (hx : x j ≠ x i) (hz : Before z h i j) :
    ∏ s ∈ range h, keyFactor x z s i j = 1 + 1 / (x j - x i) := by sorry

/-- (4.2), with x indexed in the proposed order. -/
def orderProb (x : Fin m → ℝ) : ℝ :=
  (m.factorial : ℝ)⁻¹ * ∏ i, ∏ j ∈ Ioi i, (1 + 1 / (x j - x i))

/-- For fixed distinct sorted keys, the full path weight factors as their
uniform sorted-key probability times the refinement order law. -/
theorem key_factorization {x : Fin m → ℝ} (hx : Function.Injective x) (z : Bits m) (h : ℕ)
    (hz : ∀ i j, i < j → Before z h i j) :
    ∏ r ∈ range h, layer x z r =
      (m.factorial : ℝ) / (2 ^ h) ^ m * orderProb x := by sorry

theorem forbidden_order {x : Fin m → ℝ} (i j : Fin m) (hij : i < j)
    (h : x i = x j + 1) : orderProb x = 0 := by sorry

end Keys

section FirstCell

/-- Recursively deleting the first box leaves the same order law. -/
theorem order_step (x : Fin (m+1) → ℝ) :
    orderProb x =
      ((m+1 : ℝ)⁻¹ * ∏ j : Fin m, (1 + 1 / (x j.succ - x 0))) *
        orderProb (fun j : Fin m => x j.succ) := by sorry

/-- One row's telescoping product, with no division by zero. -/
theorem row_telescope (a : ℝ) (n : ℕ) (ha : a ≠ 0)
    (h : ∀ k < n, a + (k : ℝ) ≠ 0) :
    ∏ k ∈ range n, (1 + 1 / (a + k)) = (a + n) / a := by sorry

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
      (∏ j, (a j + len j)) / ∏ j ∈ univ.erase i, a j := by sorry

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
      2 * ∑ a, if bad a then p a else 0 := by sorry

/-- Pairwise collision probabilities suffice. The bound uses the sharp
factor 1/2 from counting unordered pairs. -/
theorem collision_mass {K : Type*} [DecidableEq K] (keys : Ω → Fin m → K)
    (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (δ : ℝ) (hδ : 0 ≤ δ)
    (hpairs : ∀ i j, i < j → (∑ a, if keys a i = keys a j then p a else 0) ≤ δ)
    [DecidablePred (fun a => ¬Function.Injective (keys a))] :
    2 * (∑ a, if ¬Function.Injective (keys a) then p a else 0) ≤ (m : ℝ)^2 * δ := by sorry

end Collision

section Order

def singleBit (i : Fin m) : Fin m → Bool := fun j => decide (j = i)

theorem singleBit_ones (i : Fin m) : ones (singleBit i) = 1 := by sorry

theorem singleBit_unique (z : Fin m → Bool) (h : ones z = 1) :
    ∃ i, singleBit i = z := by sorry

theorem singleBit_sum (x : Fin m → ℝ) :
    ∑ i, (vandermonde (moved x (-1) (singleBit i))).det =
      m * (vandermonde x).det := by sorry

def weight (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∏ j ∈ univ.erase i, (1 + 1 / (x j - x i))

theorem singleBit_weight (x : Fin m → ℝ) (hx : Function.Injective x) (i : Fin m) :
    (vandermonde (moved x (-1) (singleBit i))).det / (vandermonde x).det = weight x i := by sorry

theorem weight_sum (x : Fin m → ℝ) (hx : Function.Injective x) :
    ∑ i, weight x i = m := by sorry

end Order

theorem weight_permutation (x : Fin (m+1) → ℝ) (π : Equiv.Perm (Fin (m+1))) :
    ∏ j : Fin m, (1 + 1 / (x (π j.succ) - x (π 0))) = weight x (π 0) := by sorry

theorem order_step_permutation (x : Fin (m+1) → ℝ) (π : Equiv.Perm (Fin (m+1))) :
    orderProb (x ∘ π) = ((m+1 : ℝ)⁻¹ * weight x (π 0)) *
      orderProb (fun j : Fin m => x (π j.succ)) := by sorry

theorem order_normalization (x : Fin m → ℝ) (hx : Function.Injective x) :
    ∑ π : Equiv.Perm (Fin m), orderProb (x ∘ π) = 1 := by sorry

theorem order_nonneg (x : Fin m → ℤ) (hx : Function.Injective x) :
    0 ≤ orderProb (fun i => (x i : ℝ)) := by sorry

theorem positive_refinement_unit (x : Fin m → ℤ) (hx : Function.Injective x) :
    ∑ π : Equiv.Perm (Fin m), (Real.sqrt (orderProb (fun i => (x (π i) : ℝ))))^2 = 1 := by sorry

/-- Re-index a distinct sorted key tuple by every possible order. The key
weight after summing the orders equals that for sorted uniform keys. -/
theorem distinct_keys_law {x : Fin m → ℝ} (hx : Function.Injective x) (z : Bits m) (h : ℕ)
    (hz : ∀ i j, i < j → Before z h i j) :
    ∑ π : Equiv.Perm (Fin m), ∏ r ∈ range h, layer (x ∘ π) z r =
      (m.factorial : ℝ) / (2 ^ h) ^ m := by sorry

section Decode

variable {G T : Type*} [Fintype G] [DecidableEq G]

/-- Writing G from the tableau and the retained sorted word. -/
def writeLabel (label : T → G) (x : T → ℝ) (g : G) (t : T) : ℝ :=
  if label t = g then x t else 0

theorem writeLabel_superposition (label : T → G) (v : G → T → ℝ)
    (supported : ∀ g t, v g t ≠ 0 → label t = g) (α : G → ℝ) (g : G) :
    writeLabel label (fun t => ∑ j, α j * v j t) g = α g • v g := by sorry

variable [Fintype T] [DecidableEq T]

theorem unprepare_isometry (U : Matrix T T ℝ) (hl : Uᵀ * U = 1) (hr : U * Uᵀ = 1)
    (x z : T → ℝ) :
    ∑ t, ((Uᵀ *ᵥ x) t - z t)^2 = ∑ t, (x t - (U *ᵥ z) t)^2 := by sorry

/-- Coherent error of the label-writing and inverse preparation steps of
Decode on arbitrary real superpositions at a fixed sorted-word label.
The register z can include all workspace. -/
theorem decode_error (label : T → G) (v : G → T → ℝ)
    (supported : ∀ g t, v g t ≠ 0 → label t = g) (α : G → ℝ)
    (hα : ∑ g, (α g)^2 = 1) (U : G → Matrix T T ℝ)
    (hl : ∀ g, (U g)ᵀ * U g = 1) (hr : ∀ g, U g * (U g)ᵀ = 1)
    (z : T → ℝ) (ε : ℝ) (he : ∀ g, ∑ t, (v g t - (U g *ᵥ z) t)^2 ≤ ε^2) :
    ∑ g, ∑ t, (((U g)ᵀ *ᵥ writeLabel label (fun s => ∑ j, α j * v j s) g) t -
      α g * z t)^2 ≤ ε^2 := by sorry

end Decode

section Uniform

variable {K : Type*} [DecidableEq K]

/-- With i≠j, exchanging c and key j in slot i is an involution, even
though the permutation used depends on the other slot. -/
def toggle (i j : Fin m) (c : K) (a : Fin m → K) : Fin m → K :=
  fun t => if t = i then Equiv.swap c (a j) (a i) else a t

theorem toggle_involution {i j : Fin m} (hij : i ≠ j) (c : K) :
    Function.Involutive (toggle i j c) := by sorry

variable [Fintype K] [Nonempty K]

def uniform (_a : Fin m → K) : ℝ := (1 : ℝ) / (Fintype.card K : ℝ)^m

omit [DecidableEq K] in
theorem uniform_mass : ∑ a : Fin m → K, uniform a = 1 := by sorry

theorem uniform_collision {i j : Fin m} (hij : i ≠ j) :
    (∑ a : Fin m → K, if a i = a j then uniform a else 0) =
      (1 : ℝ) / Fintype.card K := by sorry

/-- Lemma 4.3, error from the events with equal uniform keys.
The distribution q represents the target with the same amplitudes as
the sorted preparation on all collision-free assignments. -/
theorem uniform_collision_error (q : (Fin m → K) → ℝ) (hq : ∀ a, 0 ≤ q a)
    (h1 : ∑ a, q a = 1) (he : ∀ a, Function.Injective a → uniform a = q a) :
    (∑ a, (Real.sqrt (uniform a) - Real.sqrt (q a))^2) ≤
      (m : ℝ)^2 * (1 / (Fintype.card K : ℝ)) := by sorry

end Uniform

section Young

def orderedPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  univ.filter fun p => p.1 < p.2

def pairFactor (x : Fin m → ℝ) (p : Fin m × Fin m) : ℝ :=
  1 + 1 / (x p.2 - x p.1)

theorem order_pairs (x : Fin m → ℝ) :
    orderProb x = (m.factorial : ℝ)⁻¹ * ∏ p ∈ orderedPairs m, pairFactor x p := by sorry

/-- The ratio is stated without division. Either side may vanish. -/
theorem adjacent_balance (x : Fin m → ℝ) {i j : Fin m} (h : i.val + 1 = j.val) :
    (1 - 1 / (x j - x i)) * orderProb x =
      (1 + 1 / (x j - x i)) * orderProb (x ∘ Equiv.swap i j) := by sorry

theorem fixed_coordinate {a p q : ℝ} (hp : 0 ≤ p)
    (ha : -1 ≤ a) (ha' : a ≤ 1) (he : (1-a)*p = (1+a)*q) :
    a * Real.sqrt p + Real.sqrt (1 - a^2) * Real.sqrt q = Real.sqrt p := by sorry

/-- Equation (B.1) fixes the square-root order amplitudes on an equal
letter strip. The formula includes the adjacent-content boundary. -/
theorem positive_refinement_fixed (x : Fin m → ℤ) (hx : Function.Injective x)
    {i j : Fin m} (h : i.val + 1 = j.val) :
    let y := fun k => (x k : ℝ)
    let a := 1 / (y j - y i)
    a * Real.sqrt (orderProb y) +
      Real.sqrt (1 - a^2) * Real.sqrt (orderProb (y ∘ Equiv.swap i j)) =
      Real.sqrt (orderProb y) := by sorry

end Young

/-- Scaling n/N² plus the binary preparation errors for 4k bit keys.
The single-pass bound uses only half as many layers. -/
theorem key_error_budget {n N : ℝ} (hn : 0 ≤ n) (hN : 32 ≤ N)
    (k : ℕ) (hk : (2:ℝ)^k = N) :
    n / N^2 + 10 * (4 * (k : ℝ)) * n / N^6 ≤ 2*n / N^2 ∧
    n / N^2 + 20 * n * (k : ℝ) / N^6 ≤ 2*n / N^2 := by sorry

theorem refinement_tolerance {n N ε : ℝ} (hn : 0 ≤ n) (hN : 32 ≤ N)
    (hε : 32*n ≤ ε*N) (k : ℕ) (hk : (2:ℝ)^k = N) :
    n / N^2 + 10 * (4 * (k : ℝ)) * n / N^6 ≤ ε := by sorry

/-- The horizontal-strip interlacing condition suffices for all
denominator conditions in the coefficient formula. -/
theorem strip_coefficient {d : ℕ} (α ν : Fin d → ℕ) (i : Fin d)
    (hin : ∀ j, α j ≤ ν j) (hstrip : ∀ j k, j < k → ν k ≤ α j)
    (havail : α i < ν i) :
    let a := fun j => (α j : ℝ) - j.val - α i + i.val
    let l := fun j => ν j - α j
    ∏ j, rowFactor a l i j =
      (∏ j, ((ν j : ℝ) - j.val - α i + i.val)) / ∏ j ∈ univ.erase i, a j := by sorry

end FourierSchur.Refinement

end
end

-- C Two Minor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    |M.det| ≤ 2^(r*(b+Nat.clog 2 r)) := by sorry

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
    value M i j x y = ((border M i j x y).det:ℚ) / (M.submatrix i j).det := by sorry

theorem minor_size (M : Matrix α β ℤ) (i : ι → α) (j : ι → β) (x : α) (y : β)
    (h : (M.submatrix i j).det ≠ 0) (hM : ∀ u v, |M u v| ≤ 2^b) :
    let r := Fintype.card ι
    let limit := (2:ℤ)^((r+1)*(b+Nat.clog 2 (r+1)))
    let p := (border M i j x y).det
    let q := (M.submatrix i j).det
    q ≠ 0 ∧ value M i j x y = (p : ℚ)/q ∧ |p| ≤ limit ∧ |q| ≤ limit := by sorry

/-- Binary denominator clearing for the dyadic input matrix 2⁻ʷ M.
The same integer numerator works, with w additional denominator bits. -/
theorem dyadic (M : Matrix α β ℤ) (i : ι → α) (j : ι → β) (x : α) (y : β)
    (h : (M.submatrix i j).det ≠ 0) (w : ℕ) :
    let t := (2:ℚ)^w
    (M x y:ℚ) / t - ((t⁻¹ • rowBlock M j x) *
       (t⁻¹ • toRat (M.submatrix i j))⁻¹ * (t⁻¹ • colBlock M i y)) () () =
      ((border M i j x y).det:ℚ) / (↑((M.submatrix i j).det * (2:ℤ)^w) : ℚ) := by sorry

theorem reduced_ratio (p q : ℤ) (hq : q ≠ 0) :
    let v := (p : ℚ)/q
    |v.num| ≤ |p| ∧ (v.den:ℤ) ≤ |q| := by sorry

theorem reduced (M : Matrix α β ℤ) (i : ι → α) (j : ι → β) (x : α) (y : β)
    (h : (M.submatrix i j).det ≠ 0) (hM : ∀ u v, |M u v| ≤ 2^b) :
    let r := Fintype.card ι
    let limit := (2:ℤ)^((r+1)*(b+Nat.clog 2 (r+1)))
    let v := value M i j x y
    |v.num| ≤ limit ∧ (v.den:ℤ) ≤ limit := by sorry

end FourierSchur.CTwoMinor

end
end
