import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Complex.Basic
import Reference.Foundations.CircuitModel
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Order.Fin.Basic

-- Unitary Density
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Unitary matrices determine polynomial identities (B.3)

If an entire function on matrices vanishes on the unitary group, it vanishes
on every exponential. We use a one-dimensional complex line through each
exponent whose real points are skew adjoint. The inverse function theorem at
zero and analytic continuation on matrix space then give the required result.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.UnitaryDensity

open Filter NormedSpace
open scoped Topology Matrix.Norms.L2Operator

variable {k d : ℕ}

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Analytic uniqueness along the real line. -/
theorem zero_on_real (g : ℂ → ℂ) (hg : AnalyticOnNhd ℂ g Set.univ)
    (h : ∀ r : ℝ, g r = 0) : g = fun _ => 0 := by sorry

def path (X : Mat d) (z : ℂ) : Mat d :=
  (Complex.I * z) • (selfAdjointPart ℝ X : Mat d) + (skewAdjointPart ℝ X : Mat d)

theorem path_real (X : Mat d) (r : ℝ) : path X r ∈ skewAdjoint (Mat d) := by sorry

theorem path_end (X : Mat d) : path X (-Complex.I) = X := by sorry

theorem path_analytic (X : Mat d) (z : ℂ) : AnalyticAt ℂ (path X) z := by sorry

theorem vanish_exp (f : Mat d → ℂ) (hf : AnalyticOnNhd ℂ f Set.univ)
    (hU : ∀ U : unitary (Mat d), f U.val = 0) (X : Mat d) : f (exp X) = 0 := by sorry

theorem unitary_uniqueness (f : Mat d → ℂ) (hf : AnalyticOnNhd ℂ f Set.univ)
    (hU : ∀ U : unitary (Mat d), f U.val = 0) : f = fun _ => 0 := by sorry

theorem entry_analytic (i j : Fin d) (M : Mat d) :
    AnalyticAt ℂ (fun N : Mat d => N i j) M := by sorry

/-- Schur–Weyl application. Every linear functional of the entries of the
tensor power that annihilates all unitary tensor powers also annihilates
all complex matrix tensor powers, including singular matrices. -/
theorem unitary_density (f : (Matrix (Fin d) (Fin d) ℂ) → ℂ)
    (c : (Fin k → Fin d) → (Fin k → Fin d) → ℂ)
    (hf : ∀ M, f M = ∑ x, ∑ y, c x y * ∏ i : Fin k, M (x i) (y i))
    (hU : ∀ U : unitary (Matrix (Fin d) (Fin d) ℂ), f U.val = 0)
    (M : Matrix (Fin d) (Fin d) ℂ) : f M = 0 := by sorry

end FourierSchur.UnitaryDensity

end
end

-- Recursion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Section 3. Here p = τ − 2. The split uses quotient and remainder.
All sums count calls with multiplicity. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Recursion

def radius (m w : ℕ) : ℝ := min (w : ℝ) (Real.sqrt m)
def weight (p : ℝ) (m w : ℕ) : ℝ := m * radius m w ^ p

theorem radius_nonneg (m w : ℕ) : 0 ≤ radius m w := by sorry

theorem radius_le (m w : ℕ) : radius m w ^ 2 ≤ (m : ℝ) := by sorry

theorem radius_one {m w : ℕ} (hm : 1 ≤ m) (hw : 1 ≤ w) : 1 ≤ radius m w := by sorry

theorem radius_full (m : ℕ) : radius m m = Real.sqrt m := by sorry

theorem weight_full {p : ℝ} (hp : 0 < p) (m : ℕ) :
    weight p m m = (m : ℝ) ^ ((2 + p) / 2) := by sorry

theorem weight_le_full {p : ℝ} (hp : 0 < p) (m w : ℕ) :
    weight p m w ≤ (m : ℝ) ^ ((2+p)/2) := by sorry

theorem weight_lower {p : ℝ} (hp : 0 < p) {m w : ℕ} (hm : 1 ≤ m) (hw : 1 ≤ w) :
    (m : ℝ) ≤ weight p m w := by sorry

theorem direct {p : ℝ} (hp : 0 < p) {m w k : ℕ} (d : Fin k → ℕ)
    (hd : (∑ i, (d i : ℝ)) ≤ (m : ℝ) / 2) :
    (∑ i, weight p (d i) (min w (d i))) ≤ weight p m w / 2 := by sorry

theorem arithmetic {p B : ℝ} (hp : 0 < p) (hB : 1 ≤ B) {m w k : ℕ}
    (a : Fin k → ℕ) (ha : (∑ i, (a i : ℝ)^2) ≤ m * B)
    (hmax : ∀ i, (a i : ℝ) ≤ radius m w * B) :
    (∑ i, (a i : ℝ) ^ (2 + p)) ≤ weight p m w * (B * B ^ p) := by sorry

def segmentSize (u X : ℝ) : ℕ := max 1 ⌊u^2 / X⌋₊
def activeWeight (p : ℝ) (l : ℕ) : ℝ := if l ≤ 1 then 0 else weight p l l
def packed (f : ℕ → ℝ) (s n : ℕ) : ℝ := (n / s : ℕ) * f s + f (n % s)

theorem size_pos (u X : ℝ) : 0 < segmentSize u X := by sorry

theorem size_lower {u X : ℝ} (hx : 1 < X) :
    u^2 ≤ 2 * segmentSize u X * X := by sorry

theorem size_upper {u X : ℝ} (hx : 1 < X) (hs : 1 < segmentSize u X) :
    (segmentSize u X : ℝ) ≤ u^2 / X := by sorry

theorem size_lt {m w : ℕ} (hm : 2 ≤ m) {X : ℝ} (hx : 1 < X) :
    segmentSize (radius m w) X < m := by sorry

theorem repetitions {u X B : ℝ} (hx : 1 < X)
    {a : ℕ} (ha : (a:ℝ) ≤ u * B) :
    ((a^2 / segmentSize u X : ℕ) : ℝ) + 1 ≤ 1 + 2 * B^2 * X := by sorry

theorem active_le {p u X : ℝ} (hp : 0 < p) (hu : 0 ≤ u) (hx : 1 < X)
    {l : ℕ} (hl : l ≤ segmentSize u X) :
    activeWeight p l ≤ (l:ℝ) * (u^p / X^(p/2)) := by sorry

theorem packed_le {p u X : ℝ} (hp : 0 < p) (hu : 0 ≤ u) (hx : 1 < X) (n : ℕ) :
    packed (activeWeight p) (segmentSize u X) n ≤ (n:ℝ) * (u^p / X^(p/2)) := by sorry

/-- Equation (3.1) including the floor-zero case. -/
theorem four_calls {p B X : ℝ} (hp : 0 < p) (hx : 1 < X)
    (hd : 16 * B ≤ X ^ (p/2)) {m w k : ℕ} (a : Fin k → ℕ)
    (ha : (∑ i, (a i : ℝ)^2) ≤ m * B) :
    4 * (∑ i, packed (activeWeight p) (segmentSize (radius m w) X) (a i ^ 2)) ≤
      weight p m w / 4 := by sorry

/-- A node from Proposition 3.2. Calls of capacity 0 and 1 can be elided. -/
structure Node (m w : ℕ) (B : ℝ) where
  k : ℕ
  d : Fin k → ℕ
  j : ℕ
  a : Fin j → ℕ
  nontrivial : ∀ i, 2 ≤ d i
  half : (∑ i, (d i : ℝ)) ≤ (m:ℝ)/2
  mass : (∑ i, (a i : ℝ)^2) ≤ m * B
  bound : ∀ i, (a i : ℝ) ≤ radius m w * B

variable {m w n : ℕ} {B p X : ℝ}

def Node.children (D : Node m w B) (X : ℝ) (f : ℕ → ℕ → ℝ) : ℝ :=
  (∑ i, f (D.d i) (min w (D.d i))) +
  4 * ∑ i, packed (fun l => if l ≤ 1 then 0 else f l l)
    (segmentSize (radius m w) X) (D.a i ^ 2)

def Node.work (D : Node m w B) (p X : ℝ) : ℝ :=
  m * B + (∑ i, (((D.a i ^ 2 / segmentSize (radius m w) X : ℕ) : ℝ) + 1) *
    (D.a i : ℝ) ^ (2 + p)) * B

def overhead (p B X : ℝ) : ℝ := B + (1 + 2 * B^2 * X) * (B * B^p) * B

theorem contraction (D : Node m w B) (hp : 0 < p) (hx : 1 < X)
    (hd : 16 * B ≤ X ^ (p/2)) :
    D.children X (weight p) ≤ 3 * weight p m w / 4 := by sorry

theorem work_bound (D : Node m w B) (hp : 0 < p) (hx : 1 < X) (hb : 1 ≤ B)
    (hm : 2 ≤ m) (hw : 1 ≤ w) :
    D.work p X ≤ weight p m w * overhead p B X := by sorry

theorem child_lt (D : Node m w B) (hm : 2 ≤ m) (i : Fin D.k) : D.d i < m := by sorry

theorem children_scale (D : Node m w B) (X c : ℝ) (f : ℕ → ℕ → ℝ) :
    D.children X (fun l v => f l v * c) = D.children X f * c := by sorry

/-- The physical reduction must work for every admissible segmentation
parameter and child budgets. R m w g e bounds gates by g and error by e. -/
structure Reduces (R : ℕ → ℕ → ℝ → ℝ → Prop) (n : ℕ) (p B δ : ℝ) : Prop where
  mono : ∀ {m w g e g' e'}, R m w g e → g ≤ g' → e ≤ e' → R m w g' e'
  step : ∀ m w, 2 ≤ m → m ≤ n → 1 ≤ w → w ≤ m → ∃ D : Node m w B,
    ∀ X : ℝ, 1 < X → ∀ g e : ℕ → ℕ → ℝ,
      (∀ i, R (D.d i) (min w (D.d i))
        (g (D.d i) (min w (D.d i))) (e (D.d i) (min w (D.d i)))) →
      (∀ l, 2 ≤ l → l ≤ segmentSize (radius m w) X → R l l (g l l) (e l l)) →
      R m w (D.work p X + D.children X g) (δ + D.children X e)

theorem close {δ : ℝ} {R : ℕ → ℕ → ℝ → ℝ → Prop} (H : Reduces R n p B δ)
    (hp : 0 < p) (hb : 1 ≤ B) (hδ : 0 ≤ δ) (hx : 1 < X) (hd : 16*B ≤ X^(p/2))
    (hm : 2 ≤ m) (hmn : m ≤ n) (hw : 1 ≤ w) (hwm : w ≤ m) :
    R m w (weight p m w * (4 * overhead p B X)) (weight p m w * (4 * δ)) := by sorry

def divisor (p B : ℝ) : ℝ := B ^ (10/p)
def exponent (p : ℝ) : ℝ := 4 + p + 10/p

theorem divisor_bounds (hp : 0 < p) (hb : 2 ≤ B) :
    1 < divisor p B ∧ 16 * B ≤ divisor p B ^ (p/2) := by sorry

theorem overhead_le (hp : 0 < p) (hb : 2 ≤ B) :
    overhead p B (divisor p B) ≤ 4 * B ^ exponent p := by sorry

def tolerance (p L : ℝ) : ℝ := Real.exp (-(((2+p)/2 + 2) * L))

theorem error_budget {ε L : ℝ} (hp : 0 < p) (hn : 2 ≤ n)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hL : Real.log (2*n/ε) ≤ L) :
    (n:ℝ)^((2+p)/2) * (4 * tolerance p L) ≤ ε / 3 := by sorry

theorem fourier_bound {R : ℕ → ℕ → ℝ → ℝ → Prop} {ε L : ℝ}
    (H : Reduces R n p B (tolerance p L))
    (hp : 0 < p) (hb : 2 ≤ B) (hn : 2 ≤ n) (hw : 1 ≤ w) (hwn : w ≤ n)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hL : Real.log (2*n/ε) ≤ L) :
    R n w (weight p n w * (16 * B ^ exponent p)) (ε/3) := by sorry

end FourierSchur.Recursion

end
end

-- Rank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Rational matrix multiplication (2.2), §8

A rank witness comprises two families of rational linear forms and one
family of rational output matrices. Every input pair is quantified over.
The quoted external exponent estimate of [Pas26] is separated from the
infimum argument below.
-/
set_option autoImplicit false

noncomputable section
namespace FourierSchur.Rank

abbrev Mat (v : ℕ) := Matrix (Fin v) (Fin v) ℚ

def HasAlgorithm (v R : ℕ) : Prop :=
  ∃ (α β : Fin R → Mat v →ₗ[ℚ] ℚ) (γ : Fin R → Mat v),
    ∀ A B : Mat v, A * B = ∑ r, (α r A * β r B) • γ r

def bilinearRank (v : ℕ) : ℕ := sInf {R | HasAlgorithm v R}

def exponents : Set ℝ :=
  {t | ∃ v : ℕ, 2 ≤ v ∧ t = Real.logb (v : ℝ) (bilinearRank v)}

def omega : ℝ := sInf exponents

/-- The schoolbook bilinear identity indexed by triples of coordinates. -/
theorem schoolbook (v : ℕ) : HasAlgorithm v (v ^ 3) := by sorry

/-- Testing at right input 1 shows that the output vectors span all matrices. -/
theorem square_le_rank {v R : ℕ} (h : HasAlgorithm v R) : v ^ 2 ≤ R := by sorry

theorem optimal (v : ℕ) : HasAlgorithm v (bilinearRank v) := by sorry

theorem rank_le {v R : ℕ} (h : HasAlgorithm v R) : bilinearRank v ≤ R := by sorry

theorem rank_pos {v : ℕ} (hv : 2 ≤ v) : 0 < (bilinearRank v : ℝ) := by sorry

theorem exponents_nonempty : exponents.Nonempty := by sorry

theorem two_lower : (2 : ℝ) ∈ lowerBounds exponents := by sorry

theorem two_le_omega : 2 ≤ omega := by sorry

theorem omega_le_log {v : ℕ} (hv : 2 ≤ v) :
    omega ≤ Real.logb (v : ℝ) (bilinearRank v) := by sorry

theorem exists_algorithm {τ : ℝ} (h : omega < τ) :
    ∃ v R : ℕ, 2 ≤ v ∧ HasAlgorithm v R ∧ (R : ℝ) < (v : ℝ) ^ τ := by sorry

theorem omega_lt_of_algorithm {τ : ℝ} {v R : ℕ} (hv : 2 ≤ v) (ha : HasAlgorithm v R)
    (hr : (R : ℝ) < (v : ℝ) ^ τ) : omega < τ := by sorry

theorem omega_le_three : omega ≤ 3 := by sorry

/-- The exact finitary content of the external bilinear-rank bound in Lemma 8.3. -/
def RankEstimate (p : ℝ) : Prop :=
  ∀ τ : ℝ, p < τ → ∃ v R : ℕ, 2 ≤ v ∧ HasAlgorithm v R ∧ (R : ℝ) < (v : ℝ) ^ τ

theorem rankEstimate_iff {p : ℝ} : RankEstimate p ↔ omega ≤ p := by sorry

theorem omega_le_nine_quarters (h : RankEstimate (9 / 4)) : omega ≤ 9 / 4 := by sorry

/-- The small matrix containing the same entry of each block. -/
def slices {v : ℕ} {I : Type} (A : Matrix (Fin v × I) (Fin v × I) ℚ) (i j : I) : Mat v :=
  Matrix.of fun a b => A (a,i) (b,j)

/-- A fixed rational linear form, applied pointwise to the blocks. -/
def combine {v : ℕ} {I : Type} (f : Mat v →ₗ[ℚ] ℚ)
    (A : Matrix (Fin v × I) (Fin v × I) ℚ) : Matrix I I ℚ :=
  Matrix.of fun i j => f (slices A i j)

/-- The scalar identity remains valid for noncommuting matrix blocks.
The order of the two factors in each recursive call matters. -/
theorem block_identity {v R : ℕ} {I : Type} [Fintype I]
    {α β : Fin R → Mat v →ₗ[ℚ] ℚ} {γ : Fin R → Mat v}
    (alg : ∀ A B : Mat v, A * B = ∑ r, (α r A * β r B) • γ r)
    (X Y : Matrix (Fin v × I) (Fin v × I) ℚ) (i j : I) :
    slices (X * Y) i j =
      ∑ r, ((combine (α r) X * combine (β r) Y) i j) • γ r := by sorry

/-- Arithmetic charge on side v^k: a scalar multiplication costs one,
and a node adds c times the number of entries in a child block. -/
def arithmetic (v R c : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => R * arithmetic v R c k + c * (v ^ 2) ^ k

theorem padding {v a : ℕ} (hv : 2 ≤ v) (ha : 1 ≤ a) :
    a ≤ v ^ Nat.clog v a ∧ v ^ Nat.clog v a ≤ v * a := by sorry

/-- A strict rank gap absorbs the whole geometric sum, including the leaf cost. -/
theorem geometric_bound {v R : ℕ} {t : ℝ} (hs : v ^ 2 ≤ R)
    (hr : (R : ℝ) < t) (c k : ℕ) :
    (arithmetic v R c k : ℝ) ≤ (1 + (c : ℝ) / (t - R)) * t ^ k := by sorry

/-- Uniform in the input side and including rounding up to the next power of v. -/
theorem arithmetic_bound {τ : ℝ} (hτ : omega < τ) :
    ∃ v R : ℕ, 2 ≤ v ∧ HasAlgorithm v R ∧ (R : ℝ) < (v : ℝ) ^ τ ∧
      ∀ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ, 1 ≤ a →
        (arithmetic v R c (Nat.clog v a) : ℝ) ≤ C * (a : ℝ) ^ τ := by sorry

def indexEquiv (v k : ℕ) : Fin v × Fin (v ^ k) ≃ Fin (v ^ (k+1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' v k).symm)

/-- One recursive level, with all R child products retained until recombination. -/
def step {v R k : ℕ} (α β : Fin R → Mat v →ₗ[ℚ] ℚ) (γ : Fin R → Mat v)
    (recMul : Mat (v^k) → Mat (v^k) → Mat (v^k)) (X Y : Mat (v^(k+1))) : Mat (v^(k+1)) :=
  let e := indexEquiv v k
  let products := fun r => recMul (combine (α r) (X.submatrix e e))
    (combine (β r) (Y.submatrix e e))
  Matrix.of fun i j =>
    (∑ r, (products r (e.symm i).2 (e.symm j).2) • γ r) (e.symm i).1 (e.symm j).1

def recProduct {v R : ℕ} (α β : Fin R → Mat v →ₗ[ℚ] ℚ) (γ : Fin R → Mat v) :
    (k : ℕ) → Mat (v ^ k) → Mat (v ^ k) → Mat (v ^ k)
  | 0 => fun X Y => X * Y
  | k+1 => step (k := k) α β γ (recProduct α β γ k)

theorem recProduct_eq {v R : ℕ}
    {α β : Fin R → Mat v →ₗ[ℚ] ℚ} {γ : Fin R → Mat v}
    (alg : ∀ A B : Mat v, A * B = ∑ r, (α r A * β r B) • γ r)
    (k : ℕ) (X Y : Mat (v ^ k)) : recProduct α β γ k X Y = X * Y := by sorry

def pad {a : ℕ} (n : ℕ) (A : Mat a) : Mat n :=
  Matrix.of fun i j => if h : i.val < a ∧ j.val < a then A ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0

theorem crop_product {a n : ℕ} (h : a ≤ n) (A B : Mat a) :
    (pad n A * pad n B).submatrix (Fin.castLE h) (Fin.castLE h) = A * B := by sorry

abbrev ZMat (a : ℕ) := Matrix (Fin a) (Fin a) ℤ

/-- Use the padded algorithm to form an integer product. The final extraction
of numerators is justified by integrality, rather than rounding. -/
def integerProduct {v R a : ℕ} (hv : 2 ≤ v)
    (α β : Fin R → Mat v →ₗ[ℚ] ℚ) (γ : Fin R → Mat v) (X Y : ZMat a) : ZMat a :=
  let k := Nat.clog v a
  let lift := fun A : ZMat a => pad (v ^ k) (A.map (Int.castRingHom ℚ))
  let embed := Fin.castLE (Nat.le_pow_clog hv a)
  ((recProduct α β γ k (lift X) (lift Y)).submatrix embed embed).map Rat.num

theorem integerProduct_eq {v R a : ℕ} (hv : 2 ≤ v)
    {α β : Fin R → Mat v →ₗ[ℚ] ℚ} {γ : Fin R → Mat v}
    (alg : ∀ A B : Mat v, A * B = ∑ r, (α r A * β r B) • γ r)
    (X Y : ZMat a) : integerProduct hv α β γ X Y = X * Y := by sorry

/-- Compute, add to a separate output, then uncompute. The scratch
register need not be initialized for bijectivity. -/
def reversibleProduct {a : ℕ} (f : ZMat a → ZMat a → ZMat a) :
    (ZMat a × ZMat a × ZMat a × ZMat a) ≃ (ZMat a × ZMat a × ZMat a × ZMat a) where
  toFun
    | (X,Y,Z,W) => (X,Y,Z + (W + f X Y), (W + f X Y) - f X Y)
  invFun
    | (X,Y,Z,W) => (X,Y,Z - (W + f X Y), W)
  left_inv := by rintro ⟨X,Y,Z,W⟩; simp
  right_inv := by rintro ⟨X,Y,Z,W⟩; simp

theorem clean_product {v R a : ℕ} (hv : 2 ≤ v)
    {α β : Fin R → Mat v →ₗ[ℚ] ℚ} {γ : Fin R → Mat v}
    (alg : ∀ A B : Mat v, A * B = ∑ r, (α r A * β r B) • γ r)
    (X Y : ZMat a) :
    reversibleProduct (integerProduct hv α β γ) (X,Y,0,0) = (X,Y,X * Y,0) := by sorry

/-- Simultaneously clear all denominators of one fixed coefficient table. -/
theorem clear_table {I : Type} [Fintype I] (f : I → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ z : I → ℤ, ∀ i, (z i : ℚ) = D * f i := by sorry

def dot {v : ℕ} (z X : ZMat v) : ℤ := ∑ i, ∑ j, z i j * X i j

theorem clear_forms {v R : ℕ} (α : Fin R → Mat v →ₗ[ℚ] ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ z : Fin R → ZMat v, ∀ r X,
      (dot (z r) X : ℚ) = D * α r (X.map (Int.castRingHom ℚ)) := by sorry

/-- Every exact rational identity yields an integer one with a single
fixed positive divisor. This supplies exact divisions for recursive calls. -/
theorem integer_identity {v R : ℕ} (alg : HasAlgorithm v R) :
    ∃ d : ℕ, 0 < d ∧ ∃ a b c : Fin R → ZMat v,
      ∀ X Y : ZMat v, ∀ i j, (d : ℤ) * (X * Y) i j =
        ∑ r, dot (a r) X * dot (b r) Y * c r i j := by sorry

/-- A fixed integer linear combination adds a bounded number of bits.
The same estimate covers every partial sum. -/
theorem bit_growth {I : Type} [Fintype I] (z : I → ℤ) :
    ∃ b : ℕ, ∀ p : ℕ, ∀ x : I → ℤ, (∀ i, |x i| ≤ (2:ℤ)^p) →
      ∀ s : Finset I, |∑ i ∈ s, z i * x i| ≤ (2:ℤ)^(p+b) := by sorry

def zSlice {v : ℕ} {I : Type} (X : Matrix (Fin v × I) (Fin v × I) ℤ)
    (i j : I) : ZMat v := Matrix.of fun a b => X (a,i) (b,j)

def zCombine {v : ℕ} {I : Type} (c : ZMat v)
    (X : Matrix (Fin v × I) (Fin v × I) ℤ) : Matrix I I ℤ :=
  Matrix.of fun i j => dot c (zSlice X i j)

def ZIdentity {v R : ℕ} (d : ℕ) (a b c : Fin R → ZMat v) : Prop :=
  ∀ X Y : ZMat v, ∀ i j, (d : ℤ) * (X * Y) i j =
    ∑ r, dot (a r) X * dot (b r) Y * c r i j

theorem integer_block {v R d : ℕ} {I : Type} [Fintype I]
    {a b c : Fin R → ZMat v} (h : ZIdentity d a b c)
    (X Y : Matrix (Fin v × I) (Fin v × I) ℤ) (i j : I) (s t : Fin v) :
    (d : ℤ) * (X * Y) (s,i) (t,j) =
      ∑ r, (zCombine (a r) X * zCombine (b r) Y) i j * c r s t := by sorry

def zStep {v R k : ℕ} (d : ℕ) (a b c : Fin R → ZMat v)
    (child : ZMat (v^k) → ZMat (v^k) → ZMat (v^k))
    (X Y : ZMat (v^(k+1))) : ZMat (v^(k+1)) :=
  let e := indexEquiv v k
  let products := fun r => child (zCombine (a r) (X.submatrix e e))
    (zCombine (b r) (Y.submatrix e e))
  Matrix.of fun i j =>
    (∑ r, (products r (e.symm i).2 (e.symm j).2) * c r (e.symm i).1 (e.symm j).1) / (d : ℤ)

def zRecProduct {v R : ℕ} (d : ℕ) (a b c : Fin R → ZMat v) :
    (k : ℕ) → ZMat (v ^ k) → ZMat (v ^ k) → ZMat (v ^ k)
  | 0 => fun X Y => X * Y
  | k+1 => zStep (k := k) d a b c (zRecProduct d a b c k)

theorem zRecProduct_eq {v R d : ℕ} (hd : 0 < d)
    {a b c : Fin R → ZMat v} (h : ZIdentity d a b c)
    (k : ℕ) (X Y : ZMat (v ^ k)) : zRecProduct d a b c k X Y = X * Y := by sorry

/-- Counting one multiply and one accumulation per term, plus one
exact division per output. Coefficients are fixed at compiler time. -/
def localOps (v R : ℕ) : ℕ := 2 * R * (2 * v ^ 2) + v ^ 2 * (2 * R + 1)

theorem integer_arithmetic_bound {τ : ℝ} (hτ : omega < τ) :
    ∃ v R d : ℕ, 2 ≤ v ∧ 0 < d ∧ ∃ a b c : Fin R → ZMat v, ZIdentity d a b c ∧
      (∀ k : ℕ, ∀ X Y : ZMat (v ^ k), zRecProduct d a b c k X Y = X * Y) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        (arithmetic v R (localOps v R) (Nat.clog v n) : ℝ) ≤ C * (n : ℝ) ^ τ := by sorry

/-- One fixed bound suffices for all coefficient rows, even when only a
prefix of a row has been evaluated. -/
def RowSize {I : Type} [Fintype I] (B : ℕ) (z : I → ℤ) : Prop :=
  ∀ p : ℕ, ∀ x : I → ℤ, (∀ i, |x i| ≤ (2:ℤ)^p) →
    ∀ s : Finset I, |∑ i ∈ s, z i * x i| ≤ (2:ℤ)^(p+B)

theorem rowSize_mono {I : Type} [Fintype I] {z : I → ℤ} {b B : ℕ}
    (hz : RowSize b z) (hb : b ≤ B) : RowSize B z := by sorry

theorem rowSize_uniform {I J : Type} [Fintype I] [Fintype J] (z : J → I → ℤ) :
    ∃ B : ℕ, ∀ j, RowSize B (z j) := by sorry

def RowsFit {v R : ℕ} (B : ℕ) (a b c : Fin R → ZMat v) : Prop :=
  (∀ r, RowSize B (fun t : Fin v × Fin v => a r t.1 t.2)) ∧
  (∀ r, RowSize B (fun t : Fin v × Fin v => b r t.1 t.2)) ∧
  (∀ i j, RowSize B (fun r => c r i j))

theorem rowsFit_exists {v R : ℕ} (a b c : Fin R → ZMat v) :
    ∃ B : ℕ, RowsFit B a b c := by sorry

def Fits {n : ℕ} (p : ℕ) (X : ZMat n) : Prop := ∀ i j, |X i j| ≤ (2:ℤ)^p

theorem combine_fits {v n N p B : ℕ} {X : ZMat N} (hx : Fits p X)
    (e : Fin v × Fin n → Fin N) {a : ZMat v}
    (ha : RowSize B (fun t : Fin v × Fin v => a t.1 t.2)) :
    Fits (p+B) (zCombine a (X.submatrix e e)) := by sorry

/-- Every product output and every partial accumulation in a recombination
fits within the allocation. The predicate traverses the actual recursion. -/
def TraceFits {v R : ℕ} (d : ℕ) (a b c : Fin R → ZMat v) (w : ℕ) :
    (k : ℕ) → ZMat (v ^ k) → ZMat (v ^ k) → Prop
  | 0, X, Y => Fits w (X * Y)
  | k+1, X, Y =>
    let e := indexEquiv v k
    let U := fun r => zCombine (a r) (X.submatrix e e)
    let V := fun r => zCombine (b r) (Y.submatrix e e)
    let P := fun r => zRecProduct d a b c k (U r) (V r)
    (∀ r, TraceFits d a b c w k (U r) (V r)) ∧
    (∀ i j s t, ∀ S : Finset (Fin R), |∑ r ∈ S, c r s t * P r i j| ≤ (2:ℤ)^w) ∧
    Fits w (X * Y)

theorem fits_mono {n p w : ℕ} {X : ZMat n} (hx : Fits p X) (hp : p ≤ w) : Fits w X := by sorry

/-- Integer intermediates require at most 2p + 3B k bits of magnitude,
where B is fixed by the coefficient tables and k is the recursion depth. -/
theorem trace_bound {v R d B p w : ℕ} {a b c : Fin R → ZMat v}
    (hd : 0 < d) (h : ZIdentity d a b c) (hb : RowsFit B a b c)
    (k : ℕ) (X Y : ZMat (v ^ k)) (hx : Fits p X) (hy : Fits p Y)
    (hw : 2*p + 3*B*k ≤ w) :
    TraceFits d a b c w k X Y ∧ Fits (2*p + 3*B*k) (X * Y) := by sorry

def zPad {a : ℕ} (n : ℕ) (A : ZMat a) : ZMat n :=
  Matrix.of fun i j => if h : i.val < a ∧ j.val < a then A ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0

theorem zPad_fits {a p : ℕ} {X : ZMat a} (hx : Fits p X) (n : ℕ) : Fits p (zPad n X) := by sorry

theorem zCrop_product {a n : ℕ} (h : a ≤ n) (A B : ZMat a) :
    (zPad n A * zPad n B).submatrix (Fin.castLE h) (Fin.castLE h) = A * B := by sorry

def zProduct {v R n : ℕ} (hv : 2 ≤ v) (d : ℕ) (a b c : Fin R → ZMat v)
    (X Y : ZMat n) : ZMat n :=
  let k := Nat.clog v n
  let embed := Fin.castLE (Nat.le_pow_clog hv n)
  (zRecProduct d a b c k (zPad (v^k) X) (zPad (v^k) Y)).submatrix embed embed

theorem clean_integer_product {v R d n : ℕ} (hv : 2 ≤ v) (hd : 0 < d)
    {a b c : Fin R → ZMat v} (h : ZIdentity d a b c)
    (X Y : ZMat n) :
    reversibleProduct (zProduct hv d a b c) (X,Y,0,0) = (X,Y,X * Y,0) := by sorry

theorem width_bound {v : ℕ} (hv : 2 ≤ v) (p B n : ℕ) :
    2*p + 3*B*Nat.clog v n ≤ (2+3*B)*(p + Nat.clog 2 n) := by sorry

/-- Abstract arithmetic charge with degree-j bit cost per integer operation.
The constants depend on τ and j, independently of the two input sizes. -/
theorem weighted_charge {τ : ℝ} (hτ : omega < τ) (j : ℕ) :
    ∃ v R d : ℕ, ∃ hv : 2 ≤ v, 0 < d ∧ ∃ a b c : Fin R → ZMat v,
      ZIdentity d a b c ∧ ∃ B : ℕ, RowsFit B a b c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n p : ℕ, 1 ≤ n →
        (∀ X Y : ZMat n, Fits p X → Fits p Y →
          reversibleProduct (zProduct hv d a b c) (X,Y,0,0) = (X,Y,X * Y,0) ∧
          TraceFits d a b c ((2+3*B)*(p + Nat.clog 2 n)) (Nat.clog v n)
            (zPad (v ^ Nat.clog v n) X) (zPad (v ^ Nat.clog v n) Y)) ∧
        (arithmetic v R (localOps v R) (Nat.clog v n) : ℝ) *
          ((2 + 3*(B:ℝ)) * ((p:ℝ) + Nat.clog 2 n))^j ≤
            C * (n : ℝ)^τ * ((p:ℝ) + Nat.clog 2 n)^j := by sorry

end FourierSchur.Rank

end
end

-- Type A
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false

namespace FourierSchur.Orthogonality.TypeA
open Equiv

/-- The three local relations for a family of adjacent-generator matrices. -/
structure Relations {M : Type} [Monoid M] (n : ℕ) (s : ℕ → M) : Prop where
  inv : ∀ i, i + 1 < n → s i * s i = 1
  far : ∀ i j, i + 1 < j → j + 1 < n → s j * s i = s i * s j
  braid : ∀ i, i + 2 < n →
    s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1)

def Allowed (n t : ℕ) (w : List ℕ) : Prop := ∀ i ∈ w, t ≤ i ∧ i + 1 < n

def eval {M : Type} [Monoid M] (s : ℕ → M) (w : List ℕ) : M := (w.map s).prod

def move {M : Type} [Monoid M] (s : ℕ → M) (t : ℕ) : ℕ → M
  | 0 => 1
  | i+1 => if t ≤ i then s i * move s t i else 1

variable {n t i j : ℕ} {M : Type} [Monoid M] {s : ℕ → M}

theorem allowed_cons {w : List ℕ} :
    Allowed n t (j::w) ↔ (t ≤ j ∧ j + 1 < n) ∧ Allowed n t w := by sorry

theorem eval_cons (s : ℕ → M) (w : List ℕ) (j : ℕ) :
    eval s (j::w) = s j * eval s w := by sorry

theorem move_same (s : ℕ → M) (t : ℕ) : move s t t = 1 := by sorry

theorem move_succ (s : ℕ → M) (h : t ≤ i) : move s t (i+1) = s i * move s t i := by sorry

theorem move_after (r : Relations n s) (h : i < j) (hj : j + 1 < n) :
    s j * move s t i = move s t i * s j := by sorry

theorem move_before (r : Relations n s) (ht : t ≤ j) (h : j + 1 < i) (hi : i < n) :
    s j * move s t i = move s t i * s (j+1) := by sorry

/-- Split off the image of the smallest active label. The same residual word
works simultaneously in every monoid satisfying the local relations. -/
theorem factor (ht : t < n) (w : List ℕ) (hw : Allowed n t w) :
    ∃ i v, t ≤ i ∧ i < n ∧ Allowed n (t+1) v ∧
      ∀ {M : Type} [Monoid M] (s : ℕ → M), Relations n s →
        eval s w = move s t i * eval s v := by sorry

def adjacent (n i : ℕ) : Perm (Fin n) :=
  if h : i + 1 < n then swap ⟨i,by omega⟩ ⟨i+1,h⟩ else 1

theorem adjacent_eq (h : i + 1 < n) :
    adjacent n i = swap ⟨i,by omega⟩ ⟨i+1,h⟩ := by sorry

theorem adjacent_braid (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    swap x y * swap y z * swap x y = swap y z * swap x y * swap y z := by sorry

theorem adjacent_relations (n : ℕ) : Relations n (adjacent n) := by sorry

theorem eval_fixes {w : List ℕ} (h : Allowed n (t+1) w) (ht : t < n) :
    eval (adjacent n) w ⟨t,ht⟩ = ⟨t,ht⟩ := by sorry

theorem move_value (ht : t ≤ i) (hi : i < n) :
    move (adjacent n) t i ⟨t,by omega⟩ = ⟨i,hi⟩ := by sorry

theorem word_unique {t : ℕ} (r : Relations n s) (w v : List ℕ) (hw : Allowed n t w)
    (hv : Allowed n t v) (he : eval (adjacent n) w = eval (adjacent n) v) :
    eval s w = eval s v := by sorry

def generated (n : ℕ) : Submonoid (Perm (Fin n)) where
  carrier g := ∃ w, Allowed n 0 w ∧ eval (adjacent n) w = g
  one_mem' := ⟨[], by simp [Allowed], rfl⟩
  mul_mem' := by
    rintro _ _ ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩
    refine ⟨v ++ w, ?_, by simp [eval]⟩
    intro i hi
    exact (List.mem_append.mp hi).elim (hv i) (hw i)

theorem generated_swap_forward (x : Fin n) (i : ℕ) (hi : i < n) (hx : x.val ≤ i) :
    swap x (⟨i,hi⟩ : Fin n) ∈ generated n := by sorry

theorem generates (g : Perm (Fin n)) : ∃ w, Allowed n 0 w ∧ eval (adjacent n) w = g := by sorry

theorem adjacent_induction (P : Perm (Fin n) → Prop) (h1 : P 1)
    (hs : ∀ i j : Fin n, i.val + 1 = j.val → ∀ g, P g → P (swap i j * g))
    (g : Perm (Fin n)) : P g := by sorry

/-- The type A presentation, for matrices or any other monoid. -/
theorem lift_exists (r : Relations n s) :
    ∃ f : Perm (Fin n) →* M, ∀ i j : Fin n, i.val + 1 = j.val → f (swap i j) = s i.val := by sorry

end FourierSchur.Orthogonality.TypeA

end

-- Orthogonality
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Finite group Fourier analysis with both matrix indices retained.
B.9 and B.2 are proved using irreducibility in the sense of invariant subspaces.
The formula for the adjoint transform uses completeness only for the left inverse.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Orthogonality

open Matrix Representation
open scoped MonoidAlgebra

section Schur

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}

/-- B.9, the two-representation case. -/
theorem inter_zero [ρ.IsIrreducible] [σ.IsIrreducible] (hne : ¬ Nonempty (ρ.Equiv σ))
    (f : ρ.IntertwiningMap σ) : f = 0 := by sorry

/-- B.9, the endomorphism case. -/
theorem inter_scalar [ρ.IsIrreducible] [FiniteDimensional ℂ V] (f : ρ.IntertwiningMap ρ) :
    ∃ c : ℂ, f.toLinearMap = c • LinearMap.id := by sorry

end Schur

section MatrixCoefficients

variable {G I J : Type*} [Group G] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (ρ : G →* Matrix I I ℂ) (σ : G →* Matrix J J ℂ)

def rep : Representation ℂ G (I → ℂ) where
  toFun g := (ρ g).toLin'
  map_one' := by rw [map_one, toLin'_one]; rfl
  map_mul' g h := by rw [map_mul, toLin'_mul]; rfl

def Unitary : Prop := ∀ g, ρ (g⁻¹) = (ρ g)ᴴ

variable [Fintype G]

def twirl (B : Matrix I J ℂ) : Matrix I J ℂ :=
  ∑ g, ρ g * B * σ (g⁻¹)

theorem twirl_comm (B : Matrix I J ℂ) (h : G) :
    twirl ρ σ B * σ h = ρ h * twirl ρ σ B := by sorry

def twirlInter (B : Matrix I J ℂ) : (rep σ).IntertwiningMap (rep ρ) where
  toLinearMap := (twirl ρ σ B).toLin'
  isIntertwining' h := by
    change (twirl ρ σ B).toLin'.comp (σ h).toLin' = (ρ h).toLin'.comp (twirl ρ σ B).toLin'
    rw [← toLin'_mul, ← toLin'_mul, twirl_comm]

theorem twirl_entry (hu : Unitary σ) (i j : I) (u v : J) :
    twirl ρ σ (single j v 1) i u = ∑ g, ρ g i j * star (σ g u v) := by sorry

/-- B.2 for inequivalent summands. -/
theorem coefficients_ne [(rep ρ).IsIrreducible] [(rep σ).IsIrreducible]
    (hne : ¬ Nonempty ((rep σ).Equiv (rep ρ))) (hu : Unitary σ)
    (i j : I) (u v : J) : (∑ g, ρ g i j * star (σ g u v)) = 0 := by sorry

theorem twirl_trace (B : Matrix I I ℂ) : (twirl ρ ρ B).trace = (Fintype.card G : ℂ) * B.trace := by sorry

theorem twirl_scalar [(rep ρ).IsIrreducible] [Nonempty I] (B : Matrix I I ℂ) :
    twirl ρ ρ B = ((Fintype.card G : ℂ) * B.trace / Fintype.card I) • (1 : Matrix I I ℂ) := by sorry

/-- B.2 for one summand, prior to multiplication by the Fourier weights. -/
theorem coefficients_eq [(rep ρ).IsIrreducible] (hu : Unitary ρ) (i j u v : I) :
    (∑ g, ρ g i j * star (ρ g u v)) =
      if i = u ∧ j = v then (Fintype.card G : ℂ) / Fintype.card I else 0 := by sorry

end MatrixCoefficients

section Family

variable {G A : Type} [Group G] [Fintype G] {I : A → Type}
    [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    (ρ : (a : A) → G →* Matrix (I a) (I a) ℂ)

/-- A matrix entry is indexed by the representation and two basis labels. -/
abbrev Label (I : A → Type) := Σ a, I a × I a

def OrthogonalFamily : Prop :=
  (∀ a, (rep (ρ a)).IsIrreducible) ∧ (∀ a, Unitary (ρ a)) ∧
    ∀ a b, a ≠ b → ¬ Nonempty ((rep (ρ a)).Equiv (rep (ρ b)))

/-- The coefficient normalization for *counting* measure. -/
def weight (d n : ℕ) : ℂ := (Real.sqrt (d / (n : ℝ)) : ℂ)

theorem weight_sq (d n : ℕ) : weight d n * star (weight d n) = (d : ℂ) / n := by sorry

theorem weight_ne_zero {d n : ℕ} (hd : d ≠ 0) (hn : n ≠ 0) : weight d n ≠ 0 := by sorry

/-- Equation (2.3) for an arbitrary finite group. -/
def qft : Matrix (Label I) G ℂ := Matrix.of fun a g =>
  weight (Fintype.card (I a.1)) (Fintype.card G) * ρ a.1 g a.2.1 a.2.2

theorem row_pair (a b : A) (i j : I a) (u v : I b) :
    (qft ρ * (qft ρ)ᴴ) ⟨a,i,j⟩ ⟨b,u,v⟩ =
    weight (Fintype.card (I a)) (Fintype.card G) *
      star (weight (Fintype.card (I b)) (Fintype.card G)) *
      ∑ g, ρ a g i j * star (ρ b g u v) := by sorry

/-- B.2, weighted orthogonality. Completeness is unnecessary for this direction. -/
theorem qft_rows [DecidableEq A] (h : OrthogonalFamily ρ) :
    qft ρ * (qft ρ)ᴴ = 1 := by sorry

end Family

section Completeness

variable {G A : Type} [Group G] [Fintype G] {I : A → Type}
    [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    (ρ : (a : A) → G →* Matrix (I a) (I a) ℂ)

/-- It suffices to test completeness on simple submodules of the regular module.
No dimension sum or Fourier inversion is assumed. -/
def Exhaustive : Prop :=
  ∀ S : Submodule ℂ[G] ℂ[G], IsSimpleModule ℂ[G] S →
    ∃ a, Nonempty ((Representation.ofModule (k := ℂ) (G := G) S).Equiv (rep (ρ a)))

set_option backward.isDefEq.respectTransparency false in
/-- Completeness in the ordinary representation-theoretic sense suffices. -/
theorem exhaustive_of_all (h : ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ G V), σ.IsIrreducible → ∃ a, Nonempty (σ.Equiv (rep (ρ a)))) :
    Exhaustive ρ := by sorry

def elem (x : G → ℂ) : ℂ[G] := ∑ g, MonoidAlgebra.single g (x g)

omit [Group G] in
theorem elem_coeff (x : G → ℂ) (g : G) : (elem x).coeff g = x g := by sorry

theorem elem_action_zero (x : G → ℂ) (hx : qft ρ *ᵥ x = 0) (a : A) :
    (rep (ρ a)).asAlgebraHom (elem x) = 0 := by sorry

/-- The Fourier kernel annihilates every simple left ideal. -/
theorem elem_annihilates (hc : Exhaustive ρ) (x : G → ℂ) (hx : qft ρ *ᵥ x = 0)
    (S : Submodule ℂ[G] ℂ[G]) (hs : IsSimpleModule ℂ[G] S) :
    elem x ∈ S.annihilator := by sorry

theorem qft_kernel (hc : Exhaustive ρ) (x : G → ℂ) (hx : qft ρ *ᵥ x = 0) : x = 0 := by sorry

theorem qft_injective (hc : Exhaustive ρ) : Function.Injective (qft ρ).mulVec := by sorry

/-- B.2, completeness gives the adjoint as the inverse. -/
theorem qft_columns [Fintype A] [DecidableEq G] (h : OrthogonalFamily ρ) (hc : Exhaustive ρ) :
    (qft ρ)ᴴ * qft ρ = 1 := by sorry

theorem qft_inversion [Fintype A] (h : OrthogonalFamily ρ) (hc : Exhaustive ρ) (x : G → ℂ) :
    (qft ρ)ᴴ *ᵥ (qft ρ *ᵥ x) = x := by sorry

theorem inverse_qft_inversion [Fintype A] (h : OrthogonalFamily ρ) (y : Label I → ℂ) :
    qft ρ *ᵥ ((qft ρ)ᴴ *ᵥ y) = y := by sorry

end Completeness

section RealCoefficients

variable {G A : Type} [Group G] {I : A → Type}
    [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    (ρ : (a : A) → G →* Matrix (I a) (I a) ℝ)

def complexify (a : A) : G →* Matrix (I a) (I a) ℂ :=
  Complex.ofRealHom.mapMatrix.toMonoidHom.comp (ρ a)

theorem complexify_unitary (ho : ∀ a g, ρ a g⁻¹ = (ρ a g)ᵀ) (a : A) :
    Unitary (complexify ρ a) := by sorry

theorem complexify_orthogonal (ho : ∀ a g, ρ a g⁻¹ = (ρ a g)ᵀ)
    (hi : ∀ a, (rep (complexify ρ a)).IsIrreducible)
    (hne : ∀ a b, a ≠ b → ¬ Nonempty ((rep (complexify ρ a)).Equiv (rep (complexify ρ b)))) :
    OrthogonalFamily (complexify ρ) := by sorry

variable [Fintype G]

def realQft : Matrix (Label I) G ℝ := Matrix.of fun a g =>
  Real.sqrt ((Fintype.card (I a.1) : ℝ) / Fintype.card G) * ρ a.1 g a.2.1 a.2.2

theorem realQft_map : (realQft ρ).map Complex.ofRealHom = qft (complexify ρ) := by sorry

theorem realQft_map_transpose :
    (realQft ρ)ᵀ.map Complex.ofRealHom = (qft (complexify ρ))ᴴ := by sorry

theorem realQft_rows [DecidableEq A] (h : OrthogonalFamily (complexify ρ)) :
    realQft ρ * (realQft ρ)ᵀ = 1 := by sorry

theorem realQft_columns [Fintype A] [DecidableEq G] (h : OrthogonalFamily (complexify ρ))
    (hc : Exhaustive (complexify ρ)) : (realQft ρ)ᵀ * realQft ρ = 1 := by sorry

end RealCoefficients

section Normalized

variable {G A : Type} [Group G] [Fintype G] {I : A → Type}
    [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    (ρ : (a : A) → G →* Matrix (I a) (I a) ℂ)

/-- B.2 in its displayed normalization. Equality of labels is the product
of the three Kronecker deltas, including the representation label. -/
theorem schur_orthogonality [DecidableEq A] (h : OrthogonalFamily ρ)
    (a b : A) (i j : I a) (u v : I b) :
    (Fintype.card G : ℂ)⁻¹ * (∑ g, ρ a g i j * star (ρ b g u v)) =
      (if (Sigma.mk a (i,j) : Label I) = ⟨b,u,v⟩ then 1 else 0) / Fintype.card (I a) := by sorry

end Normalized

section CoherentLength

/-- A direct sum of square unitaries on different pairs of label types is
unitary. In (2.3), take lengths in `Fin (m+1)`, inputs to be permutations
and outputs to be tableau pairs, with one-dimensional length-zero spaces. -/
theorem coherent_unitary {K : Type} [Fintype K] [DecidableEq K]
    {X Y : K → Type} [∀ k, Fintype (X k)] [∀ k, Fintype (Y k)]
    [∀ k, DecidableEq (X k)] [∀ k, DecidableEq (Y k)]
    (F : (k : K) → Matrix (Y k) (X k) ℂ)
    (hc : ∀ k, (F k)ᴴ * F k = 1) (hr : ∀ k, F k * (F k)ᴴ = 1) :
    (blockDiagonal' F)ᴴ * blockDiagonal' F = 1 ∧
    blockDiagonal' F * (blockDiagonal' F)ᴴ = 1 := by sorry

end CoherentLength

section Hilbert

open WithLp

variable {G A : Type} [Group G] [Fintype G] {I : A → Type}
    [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    (ρ : (a : A) → G →* Matrix (I a) (I a) ℂ)

theorem orthonormal_coefficients (h : OrthogonalFamily ρ) :
    Orthonormal ℂ ((fun l : Label I => toLp 2 (qft ρ l)) : Label I → EuclideanSpace ℂ G) := by sorry

variable [Fintype A]

theorem label_card (h : OrthogonalFamily ρ) (hc : Exhaustive ρ) :
    Fintype.card (Label I) = Fintype.card G := by sorry

theorem dimension_sum (h : OrthogonalFamily ρ) (hc : Exhaustive ρ) :
    (∑ a, Fintype.card (I a) ^ 2) = Fintype.card G := by sorry

theorem coefficient_basis (h : OrthogonalFamily ρ) (hc : Exhaustive ρ) :
    ∃ b : OrthonormalBasis (Label I) ℂ (EuclideanSpace ℂ G),
      ∀ l g, b l g = qft ρ l g := by sorry

end Hilbert

section Isometry

open WithLp

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (F : Matrix Y X ℂ)

theorem inner_mulVec (hc : Fᴴ * F = 1) (x y : X → ℂ) :
    inner ℂ (toLp 2 (F *ᵥ x)) (toLp 2 (F *ᵥ y)) = inner ℂ (toLp 2 x) (toLp 2 y) := by sorry

theorem norm_mulVec (hc : Fᴴ * F = 1) (x : X → ℂ) :
    ‖toLp 2 (F *ᵥ x)‖ = ‖toLp 2 x‖ := by sorry

def asIsometry [DecidableEq Y] (hc : Fᴴ * F = 1) (hr : F * Fᴴ = 1) :
    EuclideanSpace ℂ X ≃ₗᵢ[ℂ] EuclideanSpace ℂ Y where
  toLinearMap := F.toEuclideanLin
  invFun y := toLp 2 (Fᴴ *ᵥ ofLp y)
  left_inv x := by
    change toLp 2 (Fᴴ *ᵥ (F *ᵥ ofLp x)) = x
    rw [Matrix.mulVec_mulVec, hc, Matrix.one_mulVec]
  right_inv y := by
    change toLp 2 (F *ᵥ (Fᴴ *ᵥ ofLp y)) = y
    rw [Matrix.mulVec_mulVec, hr, Matrix.one_mulVec]
  norm_map' x := norm_mulVec F hc (ofLp x)

end Isometry

end FourierSchur.Orthogonality

end
end

-- Laurent Character
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Dominant integral Weyl characters, including coincident coordinates

Twisting by a determinant character makes the weight nonnegative.
The resulting Schur expression agrees with the Weyl quotient on
distinct letters. A single perturbation argument extends all character
identities to arbitrary points of the complex torus.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Topology
open Filter FourierSchur.Branching
namespace FourierSchur.LaurentCharacter

variable {d : ℕ}

/-- An integral shift available also for the empty tuple. -/
def shift (l : Fin d → ℤ) : ℤ := ↑(∑ i, (l i).natAbs)

def partition (l : Fin d → ℤ) (i : Fin d) : ℕ := (shift l + l i).toNat

theorem partition_cast (l : Fin d → ℤ) (i : Fin d) :
    (partition l i : ℤ) = shift l + l i := by sorry

theorem partition_dominant (l : Fin d → ℤ) (hl : Antitone l) :
    Antitone (partition l) := by sorry

def value (l : Fin d → ℤ) (x : Fin d → ℂ) : ℂ :=
  (∏ i, x i) ^ (-shift l) * schur (partition l) x

theorem value_regular (l : Fin d → ℤ) (hl : Antitone l)
    (x : Fin d → ℂ) (hx : ∀ i, x i ≠ 0) (hi : Function.Injective x) :
    value l x = weyl l x := by sorry

theorem schur_continuous (l : Fin d → ℕ) : Continuous (schur (R := ℂ) l) := by sorry

theorem value_continuous (l : Fin d → ℤ) (x : Fin d → ℂ) (hx : ∀ i, x i ≠ 0) :
    ContinuousAt (value l) x := by sorry

theorem exterior_continuous (z : ℤ) (r : ℕ) (x : Fin d → ℂ) (hx : ∀ i, x i ≠ 0) :
    ContinuousAt (fun y => exterior y z r) x := by sorry

def perturb (x : Fin d → ℂ) (t : ℂ) (i : Fin d) : ℂ := x i + i.val * t

theorem perturb_limit (x : Fin d → ℂ) :
    Tendsto (perturb x) (𝓝[≠] (0 : ℂ)) (𝓝 x) := by sorry

theorem perturb_regular (x : Fin d → ℂ) (hx : ∀ i, x i ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), (∀ i, perturb x t i ≠ 0) ∧ Function.Injective (perturb x t) := by sorry

theorem extend_regular {f g : (Fin d → ℂ) → ℂ} {x : Fin d → ℂ} (hx : ∀ i, x i ≠ 0)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∀ y, (∀ i, y i ≠ 0) → Function.Injective y → f y = g y) : f x = g x := by sorry

def allowed (l : Fin d → ℤ) (z : ℤ) (r : ℕ) :=
  (subsets d r).filter (fun s => Antitone (l + bump s z))

theorem shifted_dominant (l : Fin d → ℤ) (hl : Antitone l) (c : ℤ) :
    Antitone (fun i => c + l i) := by sorry

theorem determinant_twist (l : Fin d → ℤ) (hl : Antitone l) (c : ℤ)
    (x : Fin d → ℂ) (hx : ∀ i, x i ≠ 0) :
    value (fun i => c + l i) x = (∏ i, x i) ^ c * value l x := by sorry

theorem dual (l : Fin d → ℤ) (hl : Antitone l) (x : Fin d → ℂ) (hx : ∀ i, x i ≠ 0) :
    value (dualWeight l) x = value l (fun i => (x i)⁻¹) := by sorry

theorem pieri (l : Fin d → ℤ) (hl : Antitone l) (z : ℤ) (hz : z = 1 ∨ z = -1)
    (r : ℕ) (x : Fin d → ℂ) (hx : ∀ i, x i ≠ 0) :
    value l x * exterior x z r = ∑ s ∈ allowed l z r, value (l + bump s z) x := by sorry

end FourierSchur.LaurentCharacter

end
end

-- Connectivity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Connectivity inside each equal-letter fiber

Order a filling by its entry positions. A descent relative to a second filling
must involve incomparable cells. If the two markings agree, the exchanged
entries are in the same letter block. Swapping removes the corresponding
inversion, while preserving all other pairwise orders. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Connectivity
open FourierSchur.Tableaux
open scoped Classical

variable {k d : ℕ} {s : Shape k}

/-- Any permutation of a finite chain other than the identity has an adjacent
descent. The formulation includes length zero. -/
theorem descent {σ : Equiv.Perm (Fin k)} (h : ¬ Monotone σ) :
    ∃ i j : Fin k, i.val + 1 = j.val ∧ σ j < σ i := by sorry

/-- Inversions between the two total orders on the same diagram. -/
def inversions (U T : SYT s) : Finset (Cell s × Cell s) :=
  Finset.univ.filter fun p => U.val p.1 < U.val p.2 ∧ T.val p.2 < T.val p.1

theorem mem_inversions {U T : SYT s} {x y : Cell s} :
    (x,y) ∈ inversions U T ↔ U.val x < U.val y ∧ T.val y < T.val x := by sorry

theorem inversion_drop (U V T : SYT s) (i j : Fin k)
    (hij : i.val + 1 = j.val) (hv : V.val = U.val.trans (Equiv.swap i j))
    (hd : T.val (U.val.symm j) < T.val (U.val.symm i)) :
    inversions V T ⊂ inversions U T := by sorry

/-- A legal exchange strictly reducing the discrepancy with the target, without
changing the letters assigned to cells. -/
theorem improve (μ : Word k d) (hμ : Monotone μ) (U T : SYT s) (hne : U ≠ T)
    (h : μ ∘ U.val = μ ∘ T.val) :
    ∃ (V : SYT s) (i j : Fin k), i.val + 1 = j.val ∧ μ i = μ j ∧
      V.val = U.val.trans (Equiv.swap i j) ∧ μ ∘ V.val = μ ∘ T.val ∧
      (inversions V T).card < (inversions U T).card := by sorry

/-- Connectedness of all standard refinements of a fixed marking, without
assuming column strictness of that marking. -/
theorem same_marking (μ : Word k d) (hμ : Monotone μ) (P : SYT s → Prop)
    (step : ∀ (X Y : SYT s) (i j : Fin k), i.val + 1 = j.val → μ i = μ j →
      Y.val = X.val.trans (Equiv.swap i j) → (P X ↔ P Y))
    (U T : SYT s) (h : μ ∘ U.val = μ ∘ T.val) : P U ↔ P T := by sorry

end FourierSchur.Connectivity

end
end
