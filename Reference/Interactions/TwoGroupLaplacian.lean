import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Reference.Interactions.CollectiveOperators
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
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖kernel g s x‖ = Real.exp (-s*x) * ‖g x‖ := by sorry

theorem norm_moment (g : ℝ → ℂ) (s : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ‖moment g s x‖ = x * Real.exp (-s*x) * ‖g x‖ := by sorry

theorem Bounded.measurable (h : Bounded g) (s : ℝ) :
    AEStronglyMeasurable (kernel g s) (volume.restrict (Ioi 0)) := by sorry

theorem Bounded.integrable (h : Bounded g) (hs : 0 < s) :
    IntegrableOn (kernel g s) (Ioi 0) := by sorry

theorem measure_bound {a : ℝ} (ha : 0 < a) (C : ℝ) :
    IntegrableOn (fun x => x * Real.exp (-a*x) * C) (Ioi (0:ℝ)) := by sorry

theorem kernel_deriv (g : ℝ → ℂ) (x a : ℝ) :
    HasDerivAt (fun s => kernel g s x) (moment g a x) a := by sorry

theorem Bounded.lap_deriv (h : Bounded g) (hs : 0 < s) :
    IntegrableOn (moment g s) (Ioi 0) ∧
    HasDerivAt (lap g) (∫ x in Ioi (0:ℝ), moment g s x) s := by sorry

theorem Bounded.at_zero (h : Bounded g) (s : ℝ) :
    ContinuousWithinAt (moment g s) (Ici 0) 0 := by sorry

theorem Bounded.at_infinity (h : Bounded g) (hs : 0 < s) :
    Tendsto (moment g s) atTop (𝓝 0) := by sorry

end FourierSchur.TwoGroupsLaplace

end
end

-- Transport Bracket
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem Signed.mul {p q : S → ℂ} (hp : Signed p) (hq : Signed q) : Signed (p * q) := by sorry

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

theorem Cost.nonneg (h : Cost E δ n c M) : 0 ≤ c := by sorry

theorem ham_trace (E : S → I → I → R) (δ : ℂ) (p q : S → ℂ) (a b : I → ℂ) :
    δ • ham E δ p q a b =
      (factor E δ p * dress a b (factor E δ q)).trace := by sorry

theorem Generator.trace {x : R} (h : Generator E δ x) :
    ∃ M : Matrix I I R, Cost E δ 2 1 M ∧ δ • x = M.trace := by sorry

omit [Algebra ℂ R] in
theorem delta_trace (x : R) (M : Matrix I I R) :
    bracket x M.trace = (delta x M).trace := by sorry

omit [Algebra ℂ R] in
theorem delta_mul (x : R) (M N : Matrix I I R) :
    delta x (M*N) = delta x M * N + M * delta x N := by sorry

omit [Fintype I] [Algebra ℂ R] in
theorem delta_add (x : R) (M N : Matrix I I R) :
    delta x (M+N) = delta x M + delta x N := by sorry

omit [Fintype I] [Algebra ℂ R] in
theorem delta_sub (x : R) (M N : Matrix I I R) :
    delta x (M-N) = delta x M - delta x N := by sorry

omit [Fintype I] in
theorem delta_dress (x : R) (a b : I → ℂ) (M : Matrix I I R) :
    delta x (dress a b M) = dress a b (delta x M) := by sorry

omit [Fintype I] in
theorem delta_average {J : Type} [Fintype J] (x : R) (t : J → ℂ) (N : J → Matrix I I R) :
    delta x (∑ j, t j • N j) = ∑ j, t j • delta x (N j) := by sorry

omit [Fintype I] in
theorem delta_sum_left {J : Type} [Fintype J] (x : J → R) (t : J → ℂ) (N : Matrix I I R) :
    delta (∑ j, t j • x j) N = ∑ j, t j • delta (x j) N := by sorry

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
        (weighted (fun u v => a v * b u) (mask E Finset.univ q)) i j := by sorry

theorem delta_factor (hE : Laws E) (p q v : S → ℂ) (hd : ∀ i, p i * q i = 0)
    (a b : I → ℂ) (δ : ℂ) :
    delta (ham E δ p q a b) (factor E δ v) =
      (factor E δ (p*v) * dress a b (factor E δ q) -
        dress a b (factor E δ q) * factor E δ (p*v)) +
      (factor E δ (q*v) * dress b a (factor E δ p) -
        dress b a (factor E δ p) * factor E δ (q*v)) := by sorry

theorem Generator.factor_cost (hE : Laws E) {x : R} (h : Generator E δ x)
    {v : S → ℂ} (hv : Signed v) :
    Cost E δ 2 4 (delta x (factor E δ v)) := by sorry

theorem Cost.differentiate (hE : Laws E) {x : R} (hx : Generator E δ x)
    (h : Cost E δ n c M) : Cost E δ (n+1) (4*n*c) (delta x M) := by sorry

def nested (x : R) (l : List R) := l.foldr bracket x

theorem nested_trace (hE : Laws E) {x : R} (hx : Generator E δ x)
    (l : List R) (hl : ∀ y ∈ l, Generator E δ y) :
    ∃ N : Matrix I I R,
      Cost E δ (l.length+2) (4^l.length * (l.length+1).factorial) N ∧
      δ • nested x l = N.trace := by sorry

end FourierSchur.TransportBracket

end
end

-- Dyadic Counts
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact capacities and level count in Lemma F.6 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DyadicCounts
open FourierSchur.Dyadic Finset

/-- The unpadded number of pairs in level d. -/
def blocks (n : ℕ) (d : Fin n) : ℕ := 2^(n-1-d.val)

theorem children_cover (n : ℕ) (d : Fin n) :
    2 * blocks n d * 2^d.val = 2^n := by sorry

theorem interval_criterion (x z d : ℕ) :
    x / 2^d = z ↔ x ∈ Ico (z*2^d) ((z+1)*2^d) := by sorry

def half (n : ℕ) (d : Fin n) (z : ℕ) : Finset (Fin (2^n)) :=
  univ.filter fun i => i.val / 2^d.val = z

theorem half_image (n : ℕ) (d : Fin n) (z : ℕ) (hz : z < 2*blocks n d) :
    (half n d z).image Fin.val = Ico (z*2^d.val) ((z+1)*2^d.val) := by sorry

theorem half_card (n : ℕ) (d : Fin n) (z : ℕ) (hz : z < 2*blocks n d) :
    (half n d z).card = 2^d.val := by sorry

theorem half_empty (n : ℕ) (d : Fin n) (z : ℕ) (hz : 2*blocks n d ≤ z) :
    half n d z = ∅ := by sorry

theorem left_count (n : ℕ) (d : Fin n) (a : Fin (2^n)) :
    (univ.filter fun i => p n d a i ≠ 0).card = if a.val < blocks n d then 2^d.val else 0 := by sorry

theorem right_count (n : ℕ) (d : Fin n) (a : Fin (2^n)) :
    (univ.filter fun i => q n d a i ≠ 0).card = if a.val < blocks n d then 2^d.val else 0 := by sorry

theorem level_complete (n : ℕ) (d : Fin n) (i : Fin (2^n)) :
    ∃! a : Fin (2^n), p n d a i ≠ 0 ∨ q n d a i ≠ 0 := by sorry

theorem geometric_count (n : ℕ) : (∑ d ∈ range n, 2^d) + 1 = (2:ℕ)^n := by sorry

/-- There are exactly 2^n−1 nonempty dyadic rectangles across all levels. -/
theorem total_count (n : ℕ) : (∑ d : Fin n, blocks n d) + 1 = 2^n := by sorry

/-- Across one simultaneous layer the total occupied capacity is 2^n. -/
theorem layer_count (n : ℕ) (d : Fin n) :
    (∑ _a : Fin (blocks n d), (2^d.val + 2^d.val)) = 2^n := by sorry

/-- Non-power-of-two lengths, including the exact exponent budget. -/
theorem padded_length {m : ℕ} (hm : 0 < m) :
    m ≤ 2 ^ Nat.clog 2 m ∧ 2 ^ Nat.clog 2 m ≤ 2*m := by sorry

theorem levels_budget {m : ℕ} (hm : 0 < m) {c L : ℝ} (h : (m:ℝ) ≤ Real.exp (c*L)) :
    (Nat.clog 2 m : ℝ) ≤ c*L/Real.log 2 + 1 := by sorry

end FourierSchur.DyadicCounts

end
end

-- Sign Average
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (ε : A → Bool) (i : S) : signed (signs p ε i) := by sorry

theorem signs_disjoint (p q : A → S → ℂ) (h : ∀ a b i, p a i * q b i = 0)
    (ε : A → Bool) (i : S) : signs p ε i * signs q ε i = 0 := by sorry

variable [DecidableEq A]

def weight (_ : A → Bool) : ℂ := (Fintype.card (A → Bool) : ℂ)⁻¹

theorem weight_norm (A : Type*) [Fintype A] [DecidableEq A] :
    (∑ ε : A → Bool, ‖weight ε‖) ≤ 1 := by sorry

theorem covariance (a b : A) :
    (∑ ε : A → Bool, weight ε * (χ ε a * χ ε b)) = if a = b then 1 else 0 := by sorry

variable [Ring R] [Algebra ℂ R]

theorem sign_product (X Y : A → R) :
    (∑ ε : A → Bool, weight ε •
      ((∑ a, χ ε a • X a) * (∑ b, χ ε b • Y b))) = ∑ a, X a * Y a := by sorry

variable [Fintype S] [Fintype I]

omit [DecidableEq A] [Fintype I] in
theorem mask_signs (E : S → I → I → R) (p : A → S → ℂ) (ε : A → Bool) (i j : I) :
    mask E univ (signs p ε) i j = ∑ a, χ ε a • mask E univ (p a) i j := by sorry

theorem average (E : S → I → I → R) (w : I → I → ℂ) (p q : A → S → ℂ) :
    (∑ a, coupled w (mask E univ (p a)) (mask E univ (q a))) =
      ∑ ε : A → Bool, weight ε •
        coupled w (mask E univ (signs p ε)) (mask E univ (signs q ε)) := by sorry

end FourierSchur.SignAverage

end
end

-- Infinity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := by sorry

theorem primitive_bound (P Q : A) (x : ℝ) :
    ‖primitive P Q x‖ ≤ ‖P‖ + ‖Q‖ := by sorry

theorem field_bound (B P Q : A) (x : ℝ) :
    ‖field B P Q x‖ ≤ ‖B‖ + ‖P‖ + ‖Q‖ := by sorry

theorem remainder_bound (B P Q : A) (x : ℝ) :
    ‖remainder B P Q x‖ ≤ (‖P‖ + ‖Q‖) * (1 + 2 * ‖B‖ + ‖P‖ + ‖Q‖) := by sorry

theorem positive_mode (x : ℝ) :
    HasDerivAt (fun y => cis y * (-Complex.I)) (cis x) x := by sorry

theorem negative_mode (x : ℝ) :
    HasDerivAt (fun y => cis (-y) * Complex.I) (cis (-x)) x := by sorry

theorem primitive_deriv (B P Q : A) (x : ℝ) :
    HasDerivAt (primitive P Q) (field B P Q x - B) x := by sorry

theorem frame_unitary (B : A) (hB : star B = -B) (t : ℝ) : frame B t ∈ unitary A := by sorry

theorem frame_deriv (B : A) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (frame B) (t⁻¹ • (frame B t * B)) t := by sorry

theorem reciprocal_deriv (U : ℝ → A) {t : ℝ} (ht : 0 < t) (H : A)
    (hu : HasDerivAt U ((t⁻¹)⁻¹ • (H * U t⁻¹)) t⁻¹) :
    HasDerivAt (fun u : ℝ => U u⁻¹) (-(t⁻¹) • (H * U t⁻¹)) t := by sorry

theorem scaled_primitive_deriv (B P Q : A) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => u • primitive P Q u⁻¹)
      (primitive P Q t⁻¹ - t⁻¹ • (field B P Q t⁻¹ - B)) t := by sorry

/-- Exact cancellation of the reciprocal-time singularities in the product rule. -/
theorem cancellation (W B H T V : A) {t : ℝ} (ht : 0 < t) :
    (t⁻¹ • (W*B) * V + W * (-(t⁻¹) • (H*V))) -
      ((t⁻¹ • (W*B) * (t • T) + W * (T - t⁻¹ • (H-B))) * V +
        W * (t • T) * (-(t⁻¹) • (H*V))) =
      W * (T*H - B*T - T) * V := by sorry

theorem compensated_deriv (B P Q : A) (U : ℝ → A) {t : ℝ} (ht : 0 < t)
    (hd : HasDerivAt U ((t⁻¹)⁻¹ • (field B P Q t⁻¹ * U t⁻¹)) t⁻¹) :
    HasDerivAt (framed B U - correction B P Q U)
      (frame B t * remainder B P Q t⁻¹ * U t⁻¹) t := by sorry

theorem sandwich_norm {W V : A} (hW : W ∈ unitary A) (hV : V ∈ unitary A) (Z : A) :
    ‖W * Z * V‖ = ‖Z‖ := by sorry

theorem correction_bound (B P Q : A) (U : ℝ → A) (hB : star B = -B) {t : ℝ}
    (ht : 0 < t) (hU : U t⁻¹ ∈ unitary A) :
    ‖correction B P Q U t‖ ≤ (‖P‖ + ‖Q‖) * t := by sorry

/-- The infinite regularized endpoint in F.1, in reciprocal coordinates.
The explicit quadratic bound applies to every unitary solution with skew
constant residue and first positive and negative modes. -/
theorem infinite_endpoint (B P Q : A) (U : ℝ → A) (hB : star B = -B)
    (hu : ∀ x : ℝ, 0 < x → U x ∈ unitary A)
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt U (x⁻¹ • (field B P Q x * U x)) x) :
    ∃ u ∈ unitary A, Tendsto (framed B U) (𝓝[>] 0) (𝓝 u) ∧
      ∀ t ∈ Set.Ioc (0 : ℝ) (1/2), ‖framed B U t - u‖ ≤
        ((‖P‖ + ‖Q‖) * (2 + 2*‖B‖ + ‖P‖ + ‖Q‖)) * t := by sorry

end FourierSchur.Infinity

end
end

-- Phase Log
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem omega_open (K : ℝ) : IsOpen (Ω K) := by sorry

theorem omega_zero (hK : 0 < K) : (0 : ℂ) ∈ Ω K := by sorry

theorem omega_real (hK : 0 < K) {a : ℝ} (ha : a ∈ Icc (-1:ℝ) 0) : (a : ℂ) ∈ Ω K := by sorry

theorem omega_conj {z : ℂ} (hz : z ∈ Ω K) : conj z ∈ Ω K := by sorry

theorem omega_star (hK : 0 < K) : StarConvex ℝ (0 : ℂ) (Ω K) := by sorry

theorem omega_connected (hK : 0 < K) : IsPreconnected (Ω K) := by sorry

theorem reflect (hK : 0 < K) (hf : DifferentiableOn ℂ f (Ω K))
    (hu : ∀ a ∈ Icc (-1:ℝ) 0, ‖f a‖ = 1) :
    ∀ z ∈ Ω K, f z * conj (f (conj z)) = 1 := by sorry

theorem nonzero (hK : 0 < K) (hf : DifferentiableOn ℂ f (Ω K))
    (hu : ∀ a ∈ Icc (-1:ℝ) 0, ‖f a‖ = 1) : ∀ z ∈ Ω K, f z ≠ 0 := by sorry

/-- A continuous logarithm is holomorphic locally, even where the image
    crosses the negative real axis. -/
theorem analytic_lift {s : Set ℂ} (ho : IsOpen s) (hf : DifferentiableOn ℂ f s)
    (hc : ContinuousOn L s) (he : ∀ z ∈ s, Complex.exp (L z) = f z) :
    DifferentiableOn ℂ L s := by sorry

theorem global_log (hK : 0 < K) (hf : DifferentiableOn ℂ f (Ω K))
    (h0 : f 0 = 1) (hu : ∀ a ∈ Icc (-1:ℝ) 0, ‖f a‖ = 1) :
    ∃ L : ℂ → ℂ, L 0 = 0 ∧ DifferentiableOn ℂ L (Ω K) ∧
      ∀ z ∈ Ω K, Complex.exp (L z) = f z := by sorry

end FourierSchur.PhaseLog

end
end

-- Two Groups
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem osc_norm (b x : ℝ) : ‖osc b x‖ = 1 := by sorry

theorem osc_cancel (b x : ℝ) : osc (-b) x * osc b x = 1 := by sorry

theorem osc_neg (b x : ℝ) : osc (-b) x = star (osc b x) := by sorry

theorem osc_deriv (b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (osc b) (I*b/x * osc b x) x := by sorry

theorem frequency_deriv (b x : ℝ) :
    HasDerivAt (fun y => cis (b*y)) (I*b * cis (b*x)) x := by sorry

theorem const_on_pos {f : ℝ → ℂ} (hf : ∀ x > (0:ℝ), HasDerivAt f 0 x)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : f x = f y := by sorry

variable {ι : Type*} [Fintype ι]

def mult (d : ι → ℤ) (j : ι) : ℕ := (univ.filter (fun l => d l = d j)).card

def speed (d : ι → ℤ) (u : ℝ) (f : ι → ℝ → ℂ) (j : ι) (x : ℝ) : ℂ :=
  I * d j * f j x + I * u / x * ∑ l, f l x

structure Solution (d : ι → ℤ) (u : ℝ) (f : ι → ℝ → ℂ) : Prop where
  deriv : ∀ j x, 0 < x → HasDerivAt (f j) (speed d u f j x) x
  incoming : ∀ j, Tendsto (f j - osc (Fintype.card ι * u)) (𝓝[>] 0) (𝓝 0)

variable {d : ι → ℤ} {u : ℝ} {f : ι → ℝ → ℂ}

theorem Solution.equal (h : Solution d u f) {j l : ι} (he : d j = d l)
    (x : ℝ) (hx : 0 < x) : f j x = f l x := by sorry

theorem energy_term (d : ι → ℤ) (u : ℝ) (f : ι → ℝ → ℂ) (x : ℝ) (j : ι) :
    star (speed d u f j x) * f j x + star (f j x) * speed d u f j x =
      -I * u / x * star (∑ l, f l x) * f j x + star (f j x) * (I*u/x * ∑ l, f l x) := by sorry

theorem Solution.energy_deriv (h : Solution d u f) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => ∑ j, star (f j y) * f j y) 0 x := by sorry

theorem Solution.energy (h : Solution d u f) {x : ℝ} (hx : 0 < x) :
    ∑ j, ‖f j x‖^2 = ∑ j, ‖f j 1‖^2 := by sorry

theorem Solution.bounded (h : Solution d u f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j x, 0 < x → ‖f j x‖ ≤ C := by sorry

def gauged (a : ℝ) (f : ι → ℝ → ℂ) (j : ι) (x : ℝ) := cis (-a*x) * f j x

omit [Fintype ι] in
theorem gauged_norm (a x : ℝ) (f : ι → ℝ → ℂ) (j : ι) : ‖gauged a f j x‖ = ‖f j x‖ := by sorry

theorem Solution.gauge (h : Solution d u f) (a : ℝ) (j : ι) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (gauged a f j) (-I * (a - (d j:ℂ)) * gauged a f j x +
      I*u/x * ∑ l, gauged a f l x) x := by sorry

end FourierSchur.TwoGroups

end
end

-- Two Groups Edge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (↑(1:ℝ) * B + (x:ℂ) * ((-(x ^ 2)⁻¹ : ℝ) • (A + C / (↑x⁻¹ : ℂ)))) = C - B := by sorry

theorem reciprocal {t : ℝ} (ht : 0 < t)
    (hf : HasDerivAt f (w t⁻¹ / (↑t⁻¹ : ℂ)) t⁻¹)
    (hg : HasDerivAt g (w t⁻¹ + r t⁻¹ / (↑t⁻¹ : ℂ)) t⁻¹) :
    HasDerivAt ((fun x : ℝ => f x⁻¹) - (fun x : ℝ => (x:ℂ) * g x⁻¹))
      (r t⁻¹ - g t⁻¹) t := by sorry

theorem limit {B D : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hf : ∀ x : ℝ, 0 < x → HasDerivAt f (w x / x) x)
    (hg : ∀ x : ℝ, 0 < x → HasDerivAt g (w x + r x / x) x)
    (hbg : ∀ x : ℝ, 0 < x → ‖g x‖ ≤ B) (hdr : ∀ x : ℝ, 0 < x → ‖r x‖ ≤ D) :
    ∃ c : ℂ, Tendsto f atTop (𝓝 c) := by sorry

end FourierSchur.TwoGroupsEdge

end
end

-- Dyadic Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Generator E δ (∑ i, ham E δ (p i) (q i) a b) := by sorry

/-- Sums of couplings only depend on the ordered site-pair coefficient. -/
theorem ham_congr (E : S → I → I → R) (δ : ℂ) (a b : I → ℂ)
    (p q : J → S → ℂ) (u v : K → S → ℂ)
    (h : ∀ s t, (∑ i, p i s * q i t) = ∑ i, u i s * v i t) :
    (∑ i, ham E δ (p i) (q i) a b) = ∑ i, ham E δ (u i) (v i) a b := by sorry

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
    (j : Fin (2^n)) : Signed (oneBlock f x j) := by sorry

omit [Fintype S] in
theorem oneBlock_unique (f : S → Fin (2^n)) (x : S → ℂ) (i j : Fin (2^n)) (s : S) :
    oneBlock f x i s ≠ 0 → oneBlock f x j s ≠ 0 → i = j := by sorry

theorem sibling_generator (E : S → I → I → R) (δ : ℂ) {a b : I → ℂ}
    (ha : Small a) (hb : Small b)
    (f : S → Fin (2^n)) {x y : S → ℂ} (hx : Signed x) (hy : Signed y)
    (hd : ∀ s, x s * y s = 0) :
    Generator E δ (∑ j, ham E δ (oneBlock f x j) (oneBlock f y j) a b) := by sorry

theorem layer_generator (E : S → I → I → R) (δ : ℂ) {a b : I → ℂ}
    (ha : Small a) (hb : Small b)
    (f : S → Fin (2^n)) {u x : S → ℂ} (hu : Signed u) (hx : Signed x) (d : Fin n) :
    Generator E δ (layer E δ a b f u x d) := by sorry

/-- The prefix interactions at one reassociation level are exactly n
    simultaneous layers. The proof is valid for arbitrary phases. -/
theorem regroup (E : S → I → I → R) (δ : ℂ) (a b : I → ℂ)
    (f : S → Fin (2^n)) (u x : S → ℂ) :
    (∑ j, ham E δ (preceding f u j) (oneBlock f x j) a b) =
      ∑ d, layer E δ a b f u x d := by sorry

end FourierSchur.DyadicPrefix

end
end

-- Mode Decomposition
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    number E n * E i = (n i : ℂ) • E i := by sorry

theorem number_self {E : ι → A} (hE : Resolution E) (n : ι → ℤ) :
    star (number E n) = number E n := by sorry

theorem rotation_unitary (N : A) (hN : star N = N) (x : ℝ) :
    rotation N x ∈ unitary A := by sorry

theorem rotation_deriv (N : A) (x : ℝ) :
    HasDerivAt (rotation N) (rotation N x * (Complex.I • N)) x := by sorry

theorem rotation_on_block {E : ι → A} (hE : Resolution E) (n : ι → ℤ) (i : ι) (x : ℝ) :
    rotation (number E n) x * E i = cis (x * (n i : ℝ)) • E i := by sorry

theorem spectral_exp {E : ι → A} (hE : Resolution E) (n : ι → ℤ) (x : ℝ) :
    rotation (number E n) x = phase E n x := by sorry

theorem mode_star {E : ι → A} (hE : Resolution E) (n : ι → ℤ) (H : A)
    (hH : star H = -H) (d : ℤ) : star (mode E n H d) = -mode E n H (-d) := by sorry

theorem mode_zero_star {E : ι → A} (hE : Resolution E) (n : ι → ℤ) (H : A)
    (hH : star H = -H) : star (mode E n H 0) = -mode E n H 0 := by sorry

theorem mode_one_star {E : ι → A} (hE : Resolution E) (n : ι → ℤ) (H : A)
    (hH : star H = -H) : star (mode E n H 1) = -mode E n H (-1) := by sorry

theorem mode_component (v : A) (m k : ℤ) (x : ℝ) (hv : 1 < |m-k| → v = 0) :
    (cis (x*m) * cis (-x*k)) • v =
      (if m-k = 0 then v else 0) +
      cis x • (if m-k = 1 then v else 0) +
      cis (-x) • (if m-k = -1 then v else 0) := by sorry

theorem phase_decompose {E : ι → A} {n : ι → ℤ} {H : A}
    (ha : Adjacent E n H) (x : ℝ) :
    phase E n x * H * phase E n (-x) =
      field (mode E n H 0) (mode E n H 1) (mode E n H (-1)) x := by sorry

theorem decomposition {E : ι → A} (hE : Resolution E) {n : ι → ℤ} {H : A}
    (ha : Adjacent E n H) (x : ℝ) :
    rotation (number E n) x * H * rotation (number E n) (-x) =
      field (mode E n H 0) (mode E n H 1) (mode E n H (-1)) x := by sorry

theorem field_at_zero (B P Q : A) : field B P Q 0 = B + P + Q := by sorry

theorem field_at_pi (B P Q : A) : field B P Q π = B - P - Q := by sorry

theorem field_at_half_pi (B P Q : A) :
    field B P Q (π/2) = B + Complex.I • (P-Q) := by sorry

theorem field_at_neg_half_pi (B P Q : A) :
    field B P Q (-(π/2)) = B - Complex.I • (P-Q) := by sorry

theorem split_bound {V W : A} {M : ℝ} (hp : ‖V+W‖ ≤ M) (hm : ‖V-W‖ ≤ M) :
    ‖V‖ ≤ M ∧ ‖W‖ ≤ M := by sorry

/-- A dimension-independent extraction bound from the four samples 0, π and ±π/2. -/
theorem field_bounds (B P Q : A) (M : ℝ) (h : ∀ x, ‖field B P Q x‖ ≤ M) :
    ‖B‖ ≤ M ∧ ‖P‖ ≤ M ∧ ‖Q‖ ≤ M := by sorry

theorem mode_bounds {E : ι → A} (hE : Resolution E) {n : ι → ℤ} {H : A}
    (ha : Adjacent E n H) : ‖mode E n H 0‖ ≤ ‖H‖ ∧ ‖mode E n H 1‖ ≤ ‖H‖ ∧
      ‖mode E n H (-1)‖ ≤ ‖H‖ := by sorry

theorem mode_sum {E : ι → A} (hE : Resolution E) {n : ι → ℤ} {H : A}
    (ha : Adjacent E n H) : mode E n H 0 + mode E n H 1 + mode E n H (-1) = H := by sorry

/-- The reciprocal-endpoint estimate of Lemma F.1 for the original conjugated
generator, with constant 2‖H‖(2+4‖H‖), no dependence on the number of blocks. -/
theorem rotated_endpoint {E : ι → A} (hE : Resolution E) {n : ι → ℤ} {H : A}
    (ha : Adjacent E n H) (hH : star H = -H) (U : ℝ → A)
    (hu : ∀ x : ℝ, 0 < x → U x ∈ unitary A)
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt U (x⁻¹ •
      (rotation (number E n) x * H * rotation (number E n) (-x) * U x)) x) :
    ∃ u ∈ unitary A, Filter.Tendsto (framed (mode E n H 0) U) (nhdsWithin 0 (Set.Ioi 0))
      (nhds u) ∧ ∀ t ∈ Set.Ioc (0 : ℝ) (1/2), ‖framed (mode E n H 0) U t - u‖ ≤
        (2 * ‖H‖ * (2 + 4 * ‖H‖)) * t := by sorry

end FourierSchur.ModeDecomposition

end
end

-- Two Groups Abel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (∫ x : ℝ in Ioi 0, (Real.exp (-x):ℂ) * osc b x * c) = gamma b * c := by sorry

theorem rescale_integral (g : ℝ → ℂ) (b : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ x in Ioi (0:ℝ), rescaled g b s x) = osc b s * (s * lap g s) := by sorry

theorem rescale_point (g : ℝ → ℂ) (b : ℝ) {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    rescaled g b s x = (Real.exp (-x):ℂ) * osc b x * (osc (-b) (s⁻¹*x) * g (s⁻¹*x)) := by sorry

theorem limit {g : ℝ → ℂ} (hg : Bounded g) {b : ℝ} {c : ℂ}
    {L F : Filter ℝ} [F.IsCountablyGenerated]
    (hs : ∀ᶠ s in F, 0 < s)
    (ht : ∀ x : ℝ, 0 < x → Tendsto (fun s : ℝ => s⁻¹*x) F L)
    (hc : Tendsto (fun x => osc (-b) x * g x) L (𝓝 c)) :
    Tendsto (fun s => osc b s * (s * lap g s)) F (𝓝 (gamma b * c)) := by sorry

theorem at_zero {g : ℝ → ℂ} (hg : Bounded g) {b : ℝ} {c : ℂ}
    (hc : Tendsto (fun x => osc (-b) x * g x) atTop (𝓝 c)) :
    Tendsto (fun s => osc b s * (s * lap g s)) (𝓝[>] 0) (𝓝 (gamma b * c)) := by sorry

theorem at_infinity {g : ℝ → ℂ} (hg : Bounded g) {b : ℝ} {c : ℂ}
    (hc : Tendsto (fun x => osc (-b) x * g x) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun s => osc b s * (s * lap g s)) atTop (𝓝 (gamma b * c)) := by sorry

end FourierSchur.TwoGroupsAbel

end
end

-- Two Groups Integral
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    HasDerivAt (pole d a j) 1 s := by sorry

omit [Fintype ι] in
theorem pole_re (d : ι → ℤ) (a : ℝ) (j : ι) (s : ℝ) : (pole d a j s).re = s := by sorry

theorem bounded (h : Solution d u f) (a : ℝ) (j : ι) : Bounded (gauged a f j) := by sorry

theorem integrand (h : Solution d u f) (a s : ℝ) (j : ι) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (moment (gauged a f j) s)
      (-kernel (gauged a f j) s x - pole d a j s * moment (gauged a f j) s x -
        I*u * ∑ l, kernel (gauged a f l) s x) x := by sorry

theorem by_parts (h : Solution d u f) (a : ℝ) (j : ι) {s : ℝ} (hs : 0 < s) :
    -lap (gauged a f j) s - pole d a j s * (∫ x in Ioi (0:ℝ), moment (gauged a f j) s x) -
      I*u * ∑ l, lap (gauged a f l) s = 0 := by sorry

theorem equation (h : Solution d u f) (a : ℝ) (j : ι) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (product d a f j) (-I*u * ∑ l, lap (gauged a f l) s) s := by sorry

end FourierSchur.TwoGroupsIntegral

end
end

-- Two Groups Wave
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    HasDerivAt (amp d u f j l) (gap d j l * amp d u f j l x + rest d u f j l x / x) x := by sorry

theorem amp_norm (d : ι → ℤ) (u : ℝ) (f : ι → ℝ → ℂ) (j l : ι) (x : ℝ) :
    ‖amp d u f j l x‖ = ‖f l x‖ := by sorry

theorem resonant (h : Solution d u f) (j : ι) (x : ℝ) (hx : 0 < x) :
    (∑ l ∈ univ.filter (fun l => d l = d j), amp d u f j l x) =
      (mult d j:ℂ) * amp d u f j j x := by sorry

theorem decomposition (h : Solution d u f) (j : ι) (x : ℝ) (hx : 0 < x) :
    (∑ l, weight d u j l * (gap d j l * amp d u f j l x)) = rest d u f j j x := by sorry

theorem combine_deriv (h : Solution d u f) (j : ι) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (combine (weight d u j) (amp d u f j))
      (rest d u f j j x + combine (weight d u j) (rest d u f j) x / x) x := by sorry

theorem combine_bound {g : ι → ℝ → ℂ} (c : ι → ℂ) {C : ℝ} (hc : 0 ≤ C)
    (hg : ∀ l x, 0 < x → ‖g l x‖ ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℝ, 0 < x → ‖combine c g x‖ ≤ D := by sorry

theorem rest_bound (h : Solution d u f) (j : ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l x, 0 < x → ‖rest d u f j l x‖ ≤ C := by sorry

theorem outgoing (h : Solution d u f) (j : ι) :
    ∃ c : ℂ, Tendsto (amp d u f j j) atTop (𝓝 c) := by sorry

end FourierSchur.TwoGroupsWave

end
end

-- Comb Commute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    mask E univ (c • p) i j = c • mask E univ p i j := by sorry

variable [DecidableEq I]

/-- A full-alphabet coupling commutes with every collective entry whose
    site mask is constant across both participating blocks. -/
theorem total_invariant (hE : Laws E) {p q : S → ℂ} (hd : ∀ s, p s * q s = 0)
    {v : S → ℂ} {c : ℂ} (hp : p * v = c • p) (hq : q * v = c • q)
    (i j : I) : Commute (ham E δ p q 1 1) (mask E univ v i j) := by sorry

def left (f : S → Fin (2^n)) (x : S → ℂ) (j : Fin (2^n)) (k : Bool) : S → ℂ :=
  if k then oneBlock f x j else preceding f 1 j

def right (f : S → Fin (2^n)) (x y : S → ℂ) (j : Fin (2^n)) (k : Bool) : S → ℂ :=
  if k then oneBlock f y j else oneBlock f x j

omit [Fintype S] in
theorem earlier_left (f : S → Fin (2^n)) (x : S → ℂ) (i : Fin (2^n)) (k : Bool)
    {s : S} (h : i < f s) : left f x i k s = 0 := by sorry

omit [Fintype S] in
theorem earlier_right (f : S → Fin (2^n)) (x y : S → ℂ) (i : Fin (2^n)) (k : Bool)
    {s : S} (h : i < f s) : right f x y i k s = 0 := by sorry

omit [Fintype S] in
theorem later_left (f : S → Fin (2^n)) (x p : S → ℂ) {i j : Fin (2^n)} (hij : i < j)
    (hp : ∀ {s}, i < f s → p s = 0) (l : Bool) :
    p * left f x j l = (if l then (0 : ℂ) else 1) • p := by sorry

omit [Fintype S] in
theorem later_right (f : S → Fin (2^n)) (x y p : S → ℂ) {i j : Fin (2^n)} (hij : i < j)
    (hp : ∀ {s}, i < f s → p s = 0) (l : Bool) :
    p * right f x y j l = (0 : ℂ) • p := by sorry

omit [Fintype S] in
theorem disjoint (f : S → Fin (2^n)) {x y : S → ℂ} (hd : ∀ s, x s * y s = 0)
    (i : Fin (2^n)) (k : Bool) (s : S) : left f x i k s * right f x y i k s = 0 := by sorry

/-- All four cross commutators between the two residues of distinct
    same-level rebracketings vanish. -/
theorem rotations (hE : Laws E) (f : S → Fin (2^n)) {x y : S → ℂ}
    (hd : ∀ s, x s * y s = 0) {i j : Fin (2^n)} (hij : i < j) (k l : Bool) :
    Commute (ham E δ (left f x i k) (right f x y i k) 1 1)
      (ham E δ (left f x j l) (right f x y j l) 1 1) := by sorry

/-- The union of one pair of supports is disjoint from the other union. -/
def apart {T : Type} (p q u v : T → ℂ) : Prop :=
  ∀ t, (p t ≠ 0 ∨ q t ≠ 0) → u t = 0 ∧ v t = 0

theorem cross {T : Type} {p q u v : T → ℂ} (h : apart p q u v) (t : T) :
    (p t * u t = 0 ∧ p t * v t = 0) ∧ (q t * u t = 0 ∧ q t * v t = 0) := by sorry

omit [Fintype I] in
theorem different_letters (hE : Laws E) (p q : S → ℂ) {i j k l : I}
    (hil : i ≠ l) (hkj : k ≠ j) :
    Commute (mask E univ p i j) (mask E univ q k l) := by sorry

/-- Independent support along either axis suffices for two diagonally
    phased couplings to commute. -/
theorem rectangles (hE : Laws E) (δ ε : ℂ) {p q u v : S → ℂ} {a b c d : I → ℂ}
    (h : apart p q u v ∨ apart a b c d) :
    Commute (ham E δ p q a b) (ham E ε u v c d) := by sorry

/-- Set-support version for a coarsened site alphabet. -/
theorem disjoint_rectangles (hE : Laws E) (δ ε : ℂ)
    {p q u v : S → ℂ} {a b c d : I → ℂ}
    {A B : Set S} {X Y : Set I}
    (hp : ∀ s, s ∉ A → p s = 0 ∧ q s = 0) (hu : ∀ s, s ∉ B → u s = 0 ∧ v s = 0)
    (ha : ∀ i, i ∉ X → a i = 0 ∧ b i = 0) (hc : ∀ i, i ∉ Y → c i = 0 ∧ d i = 0)
    (hd : Disjoint (A ×ˢ X) (B ×ˢ Y)) :
    Commute (ham E δ p q a b) (ham E ε u v c d) := by sorry

end FourierSchur.CombCommute

end
end

-- Connection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem clip_bound (x : A) : ‖clip x‖ ≤ 2 := by sorry

theorem clip_lipschitz (x y : A) : ‖clip x - clip y‖ ≤ 4 * ‖x-y‖ := by sorry

theorem compact_picard {a b s : ℝ} (hs : s ∈ Icc a b) (H : ℝ → A)
    (hc : ContinuousOn H (Icc a b)) :
    ∃ U : ℝ → A, U s = 1 ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt U (H t * clip (U t)) (Icc a b) t := by sorry

/-- The mixed Gram operator is a first integral for any pair of solutions. -/
theorem mixed_gram {U V H : ℝ → A} {S : Set ℝ} (ho : IsOpen S) (hc : IsPreconnected S)
    (hH : ∀ t ∈ S, star (H t) = -H t)
    (hU : ∀ t ∈ S, HasDerivAt U (H t * U t) t)
    (hV : ∀ t ∈ S, HasDerivAt V (H t * V t) t)
    {t s : ℝ} (ht : t ∈ S) (hs : s ∈ S) : star (U t) * V t = star (U s) * V s := by sorry

theorem propagator_unitary {U H : ℝ → A} {S : Set ℝ} (ho : IsOpen S)
    (hc : IsPreconnected S) (hH : ∀ t ∈ S, star (H t) = -H t)
    (hU : ∀ t ∈ S, HasDerivAt U (H t * U t) t)
    {s : ℝ} (hs : s ∈ S) (hs₀ : U s = 1) (t : ℝ) (ht : t ∈ S) :
    U t ∈ unitary A := by sorry

theorem propagator_unique {U V H : ℝ → A} {S : Set ℝ} (ho : IsOpen S)
    (hc : IsPreconnected S) (hH : ∀ t ∈ S, star (H t) = -H t)
    (hU : ∀ t ∈ S, HasDerivAt U (H t * U t) t)
    (hV : ∀ t ∈ S, HasDerivAt V (H t * V t) t)
    {s : ℝ} (hs : s ∈ S) (hs₀ : U s = 1) (hs₁ : V s = 1) (t : ℝ) (ht : t ∈ S) :
    U t = V t := by sorry

theorem compact_propagator [Nontrivial A] {a b s : ℝ} (hs : s ∈ Ioo a b) (H : ℝ → A)
    (hc : ContinuousOn H (Icc a b)) (hH : ∀ t ∈ Ioo a b, star (H t) = -H t) :
    ∃ U : ℝ → A, U s = 1 ∧ ∀ t ∈ Ioo a b, HasDerivAt U (H t * U t) t := by sorry

/-- Extend compact solutions across all compact subintervals containing s. -/
theorem propagator [Nontrivial A] (S : Set ℝ) (s : ℝ) (hs : s ∈ S) (H : ℝ → A)
    (hc : ContinuousOn H S) (hH : ∀ t ∈ S, star (H t) = -H t)
    (cover : ∀ t ∈ S, ∃ a b, s ∈ Ioo a b ∧ t ∈ Ioo a b ∧ Icc a b ⊆ S) :
    ∃ U : ℝ → A, U s = 1 ∧ (∀ t ∈ S, U t ∈ unitary A) ∧
      ∀ t ∈ S, HasDerivAt U (H t * U t) t := by sorry

/-- Remove the residue frame at a finite pole. The residue is skew-adjoint
    and already includes the factor -ih. -/
def stripped (B : A) (U : ℝ → A) (t : ℝ) : A :=
  NormedSpace.exp ((-Real.log t) • B) * U t

theorem stripped_unitary (B : A) (U : ℝ → A)
    (hB : star B = -B) {t : ℝ} (hu : U t ∈ unitary A) : stripped B U t ∈ unitary A := by sorry

theorem stripped_deriv (B R : A) (U : ℝ → A) {t : ℝ} (ht : 0 < t)
    (hd : HasDerivAt U ((t⁻¹ • B + R) * U t) t) :
    HasDerivAt (stripped B U)
      (NormedSpace.exp ((-Real.log t) • B) * (R * U t)) t := by sorry

theorem stripped_limit (B : A) (U : ℝ → A) (hB : star B = -B) {a K : ℝ} (ha : 0 < a)
    (hK : 0 ≤ K) (hu : ∀ t ∈ Ioc 0 a, U t ∈ unitary A)
    (hd : ∀ t ∈ Ioc 0 a, ∃ R : A, ‖R‖ ≤ K ∧ HasDerivAt U ((t⁻¹ • B + R) * U t) t) :
    ∃ u ∈ unitary A, Tendsto (stripped B U) (𝓝[>] 0) (𝓝 u) ∧
      ∀ t ∈ Ioc 0 a, ‖stripped B U t - u‖ ≤ K*t := by sorry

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
    Regularized F G (C+D) := by sorry

def phi (X Y : A) (t : ℝ) : A := t⁻¹ • X + (t-1)⁻¹ • Y

theorem phi_cover (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ a b : ℝ, (1/2 : ℝ) ∈ Ioo a b ∧ t ∈ Ioo a b ∧ Icc a b ⊆ Ioo (0:ℝ) 1 := by sorry

theorem phi_finite (X Y : A) (U : ℝ → A) (hX : star X = -X)
    (hu : ∀ t ∈ Ioo (0:ℝ) 1, U t ∈ unitary A)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt U (phi X Y t * U t) t) :
    ∃ u ∈ unitary A, Tendsto (stripped X U) (𝓝[>] 0) (𝓝 u) ∧
      ∀ t ∈ Ioc (0:ℝ) (1/2), ‖stripped X U t - u‖ ≤ 2*‖Y‖*t := by sorry

theorem reflected_phi (X Y : A) (U : ℝ → A)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt U (phi X Y t * U t) t)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun r => U (1-r)) (phi Y X t * U (1-t)) t := by sorry

/-- Existence, unitarity and linear truncation error for the two-pole connection
    (6.2), stated in terms of the skew-adjoint residues X and Y. -/
theorem phi_regularization [Nontrivial A] (X Y : A) (hX : star X = -X) (hY : star Y = -Y) :
    ∃ U : ℝ → A, U (1/2) = 1 ∧ (∀ t ∈ Ioo (0:ℝ) 1, U t ∈ unitary A) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt U (phi X Y t * U t) t) ∧
      Regularized (stripped X U) (stripped Y (fun t => U (1-t))) (2*‖Y‖+2*‖X‖) := by sorry

/-- The two nonconstant modes of (6.3) after conjugating by the number
    operator. The residue already includes the factor −ih. -/
def twist (B P Q : A) (t : ℝ) : A := t⁻¹ • Infinity.field B P Q t

theorem oscillation_bound (t : ℝ) : ‖cis t - 1‖ ≤ |t| := by sorry

theorem twist_remainder (B P Q : A) {t : ℝ} (ht : 0 < t) :
    ‖twist B P Q t - t⁻¹ • (B + P + Q)‖ ≤ ‖P‖ + ‖Q‖ := by sorry

theorem twist_skew (B P Q : A) (hB : star B = -B) (hP : star P = -Q) (t : ℝ) :
    star (twist B P Q t) = -twist B P Q t := by sorry

theorem twist_cover (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
    ∃ a b : ℝ, (1:ℝ) ∈ Ioo a b ∧ t ∈ Ioo a b ∧ Icc a b ⊆ Ioi (0:ℝ) := by sorry

def twistCost (B P Q : A) : ℝ :=
  (‖P‖+‖Q‖) + ((‖P‖+‖Q‖) * (2+2*‖B‖+‖P‖+‖Q‖))

/-- The full regularized half-line transport for a constant mode and
    frequencies +1 and −1. No analytic existence hypothesis on U is needed. -/
theorem twist_regularization [Nontrivial A] (B P Q : A) (hB : star B = -B) (hP : star P = -Q) :
    ∃ U : ℝ → A, U 1 = 1 ∧ (∀ t > (0:ℝ), U t ∈ unitary A) ∧
      (∀ t > (0:ℝ), HasDerivAt U (twist B P Q t * U t) t) ∧
      Regularized (stripped (B+P+Q) U) (Infinity.framed B U) (twistCost B P Q) := by sorry

open FourierSchur.ModeDecomposition

/-- The generator −ihH. -/
def residue (h : ℝ) (H : A) : A := (-Complex.I) • (h • H)

theorem residue_skew (h : ℝ) {H : A} (hH : IsSelfAdjoint H) :
    star (residue h H) = -residue h H := by sorry

theorem residue_norm (h : ℝ) (H : A) : ‖residue h H‖ = |h| *‖H‖ := by sorry

theorem regularized_mono {F G : ℝ → A} {C D : ℝ} (h : Regularized F G C)
    (hle : C ≤ D) : Regularized F G D := by sorry

/-- Lemma F.1 for (6.2), including existence of a unitary fundamental solution,
    both endpoint frames and a dimension-independent numerical constant. -/
theorem lemma_F_1_phi [Nontrivial A] (h : ℝ) (H K : A)
    (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K) :
    ∃ U : ℝ → A, U (1/2) = 1 ∧ (∀ t ∈ Ioo (0:ℝ) 1, U t ∈ unitary A) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt U (phi (residue h H) (residue h K) t * U t) t) ∧
      Regularized (stripped (residue h H) U) (stripped (residue h K) (fun t => U (1-t)))
        (2*|h| * (‖H‖ + ‖K‖)) := by sorry

variable {ι : Type*}

theorem adjacent_residue {E : ι → A} {n : ι → ℤ} {H : A} (h : ℝ) (ha : Adjacent E n H) :
    Adjacent E n (residue h H) := by sorry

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
        (2*(|h| * ‖H‖)*(3+4*(|h| * ‖H‖))) := by sorry

theorem phi_budget {h M X Y : ℝ} (hh : |h| ≤ 1) (hX : X ≤ M) (hY : Y ≤ M)
    (hp : 0 ≤ X) (hq : 0 ≤ Y) : 2*|h| * (X+Y) ≤ 4*M := by sorry

theorem twist_budget {h M X : ℝ} (hh : |h| ≤ 1) (hX : X ≤ M) (hp : 0 ≤ X) (hm : 1 ≤ M) :
    2*(|h| * X)*(3+4*(|h| * X)) ≤ 14*M^2 := by sorry

theorem exp_budget {h c L : ℝ} (hh : h ∈ Icc (-1:ℝ) 0)
    (hc : 0 ≤ c) (hL : 0 ≤ L) (X : ℝ) (hp : 0 ≤ X) (hX : X ≤ Real.exp (c*L)) :
    2*(|h| * X)*(3+4*(|h| * X)) ≤ 14*Real.exp (2*c*L) := by sorry

end FourierSchur.Connection

end
end
