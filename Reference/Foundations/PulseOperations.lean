import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Positivity

-- Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Appendix G. Polygon cancellation in a noncommutative algebra

The phase origin of the polygon is allowed to vary. Its degree-n coefficient has
Fourier frequencies of absolute value at most n. Rotating the origin by two
vertices conjugates the product. Thus the first nonconstant coefficient in
the formal variable has period two and must be constant in the origin if
n < L. At the half-vertex origin the factors cancel in mirror pairs.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Pulse

open Finset PowerSeries
open scoped Real

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Fourier mode on a circle of circumference 2L. -/
def wave (L : ℕ) (m : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (m * x / L * (π * Complex.I))

theorem wave_add (L : ℕ) (m : ℤ) (x y : ℝ) :
    wave L m (x + y) = wave L m x * wave L m y := by sorry

theorem wave_mul (L : ℕ) (i j : ℤ) (x : ℝ) :
    wave L (i+j) x = wave L i x * wave L j x := by sorry

theorem wave_average_zero {L : ℕ} {m : ℤ} (hm : m.natAbs < L) (hn : m ≠ 0) :
    ∑ j ∈ range L, wave L m (2 * j) = 0 := by sorry

/-- Finite Fourier support, with coefficients in an arbitrary complex algebra. -/
inductive Band (L d : ℕ) : (ℝ → A) → Prop
  | atom (m : ℤ) (hm : m.natAbs ≤ d) (a : A) : Band L d (fun t => wave L m t • a)
  | plus {f g : ℝ → A} : Band L d f → Band L d g → Band L d (fun t => f t + g t)

variable {L d e : ℕ} {f g : ℝ → A}

theorem Band.const (L d : ℕ) (a : A) : Band L d (fun _ => a) := by sorry

theorem Band.sum {ι : Type*} {u : Finset ι} {a : ι → ℝ → A}
    (ha : ∀ i ∈ u, Band L d (a i)) :
    Band L d (fun t => ∑ i ∈ u, a i t) := by sorry

theorem Band.mul (hf : Band L d f) (hg : Band L e g) :
    Band L (d+e) (fun t => f t * g t) := by sorry

theorem Band.smul_const {p : ℝ → ℂ} (hp : Band L d p) (a : A) :
    Band L d (fun t => p t • a) := by sorry

theorem Band.pow {p : ℝ → ℂ} (hp : Band L 1 p) (n : ℕ) :
    Band L n (fun t => p t ^ n) := by sorry

theorem Band.average (hf : Band L d f) (hd : d < L) (x y : ℝ) :
    ∑ j ∈ range L, f (x + 2*j) = ∑ j ∈ range L, f (y + 2*j) := by sorry

theorem Band.unique (hf : Band L d f) (hd : d < L) (h : ∀ t, f (t+2) = f t)
    (x y : ℝ) : f x = f y := by sorry

/-- The squared sine multiplier at a possibly fractional vertex. -/
def node (L : ℕ) (t : ℝ) : ℂ := (Real.sin (π*t/(2*L)) : ℂ)^2

theorem node_fourier (L : ℕ) (x : ℝ) :
    node L x = 1/2 + wave L 1 x * (-1/4) + wave L (-1) x * (-1/4) := by sorry

theorem node_band (L : ℕ) (a : ℝ) : Band L 1 (fun t => node L (t+a)) := by sorry

/-- Central substitution z ↦ c z. This also works for noncommutative coefficients. -/
def dilate (c : ℂ) : PowerSeries A →+* PowerSeries A where
  toFun p := mk fun n => c^n • coeff n p
  map_zero' := by ext; simp
  map_one' := by
    ext n
    simp only [coeff_mk, coeff_one]
    split <;> simp_all
  map_add' := by intro p q; ext; simp [smul_add]
  map_mul' := by
    intro p q
    ext n
    simp only [coeff_mk, coeff_mul, Finset.smul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [smul_mul_smul_comm, ← pow_add, mem_antidiagonal.mp hi]

theorem coeff_dilate (p : PowerSeries A) (c : ℂ) (n : ℕ) :
    coeff n (dilate c p) = c^n • coeff n p := by sorry

theorem constant_dilate (p : PowerSeries A) (c : ℂ) :
    constantCoeff (dilate c p) = constantCoeff p := by sorry

theorem dilate_zero (p : PowerSeries A) (h : constantCoeff p = 1) :
    dilate 0 p = 1 := by sorry

section Product
variable {M : Type*} [Monoid M]

/-- Ordered product from the zeroth term to the (n−1)-th. -/
def ordered (f : ℕ → M) : ℕ → M
  | 0 => 1
  | n+1 => f 0 * ordered (fun i => f (i+1)) n

theorem ordered_add (f : ℕ → M) (m n : ℕ) :
    ordered f (m+n) = ordered f m * ordered (fun i => f (i+m)) n := by sorry

theorem ordered_reflect (f : ℕ → M) (n : ℕ)
    (h : ∀ i j, i+j+1 = 2*n → f i * f j = 1) :
    ordered f (2*n) = 1 := by sorry

end Product

/-- A family of formal series with frequency support controlled degree by degree. -/
def Filtered (L : ℕ) (p : ℝ → PowerSeries A) : Prop :=
  ∀ n, Band L n (fun t => coeff n (p t))

theorem Filtered.mul {p q : ℝ → PowerSeries A} (hp : Filtered L p) (hq : Filtered L q) :
    Filtered L (fun t => p t * q t) := by sorry

theorem filtered_ordered (p : ℝ → ℕ → PowerSeries A)
    (hf : ∀ i, Filtered L (fun t => p t i)) (m : ℕ) :
    Filtered L (fun t => ordered (p t) m) := by sorry

/-- Alternating signs. j=0 gives an inverse factor. -/
def signed (p : PowerSeries A) (j : ℕ) : PowerSeries A :=
  if j % 2 = 0 then invOfUnit p 1 else p

def vertex (p : PowerSeries A) (L : ℕ) (t : ℝ) (j : ℕ) : PowerSeries A :=
  dilate (node L (t+j)) (signed p j)

def polygon (p : PowerSeries A) (L : ℕ) (t : ℝ) : PowerSeries A :=
  ordered (vertex p L t) (2*L)

theorem polygon_filtered (p : PowerSeries A) (L : ℕ) : Filtered L (polygon p L) := by sorry

theorem node_reflect (hL : 0 < L) {x y : ℝ} (h : x+y = 2*L) :
    node L x = node L y := by sorry

theorem polygon_half (p : PowerSeries A) (hp : constantCoeff p = 1) (hL : 0 < L) :
    polygon p L (1/2) = 1 := by sorry

theorem node_period (hL : 0 < L) (x : ℝ) : node L (x + 2*L) = node L x := by sorry

theorem vertex_shift (p : PowerSeries A) (L : ℕ) (t : ℝ) (j : ℕ) :
    vertex p L t (j+2) = vertex p L (t+2) j := by sorry

theorem vertex_period (p : PowerSeries A) (hL : 0 < L) (t : ℝ) (j : ℕ) :
    vertex p L t (j+2*L) = vertex p L t j := by sorry

theorem vertex_const (p : PowerSeries A) (hp : constantCoeff p = 1)
    (L : ℕ) (t : ℝ) (j : ℕ) : constantCoeff (vertex p L t j) = 1 := by sorry

theorem polygon_rotation (p : PowerSeries A) (hL : 0 < L) (t : ℝ) :
    polygon p L t * ordered (vertex p L t) 2 =
      ordered (vertex p L t) 2 * polygon p L (t+2) := by sorry

omit [Algebra ℂ A] in
/-- If a product begins with a constant term one, rotating its factors does not
change the first possibly nonzero coefficient of its difference from one. -/
theorem leading_equal (p q r : PowerSeries A) (n : ℕ)
    (h : p*r = r*q) (hr : constantCoeff r = 1)
    (hp : ∀ j < n, coeff j p = coeff j 1)
    (hq : ∀ j < n, coeff j q = coeff j 1) : coeff n p = coeff n q := by sorry

theorem polygon_coeff (p : PowerSeries A) (hp : constantCoeff p = 1)
    (n : ℕ) (hn : n < L) (t : ℝ) : coeff n (polygon p L t) = coeff n 1 := by sorry

/-- Lemma G.2. The 2L−1 factors in increasing order, with odd vertices
carrying R and even vertices carrying its inverse, agree with 1 modulo z^L. -/
theorem polygon_cancellation (p : PowerSeries A) (hp : constantCoeff p = 1)
    (hL : 0 < L) :
    (X : PowerSeries A)^L ∣
      ordered (fun j => dilate (node L (j+1)) (signed p (j+1))) (2*L-1) - 1 := by sorry

theorem ordered_telescope {M : Type*} [Monoid M] (f : ℕ → M) (c : ℕ → Mˣ) (m : ℕ) :
    ordered (fun j => ↑(c j) * f j * ↑(c (j+1))⁻¹) m =
      ↑(c 0) * ordered f m * ↑(c m)⁻¹ := by sorry

theorem dilate_C (c : ℂ) (u : A) : dilate c (C u) = C u := by sorry

omit [Algebra ℂ A] in
theorem normalized_inverse (q : PowerSeries A) (u : Aˣ) (hq : constantCoeff q = u) :
    invOfUnit (q * C (↑u⁻¹ : A)) 1 = C (↑u : A) * invOfUnit q u := by sorry

/-- An unnormalized polynomial Q can be used directly in the signed word. -/
def extrapolate (q : PowerSeries A) (u : Aˣ) (L : ℕ) : PowerSeries A :=
  ordered (fun j => dilate (node L (j+1)) (if (j+1)%2 = 0 then invOfUnit q u else q))
    (2*L-1)

theorem normalized_product (q : PowerSeries A) (u : Aˣ) (hq : constantCoeff q = u)
    (hL : 0 < L) :
    ordered (fun j => dilate (node L (j+1)) (signed (q*C (↑u⁻¹ : A)) (j+1))) (2*L-1) =
      extrapolate q u L * C (↑u⁻¹ : A) := by sorry

/-- The formal matching step in Theorem G.1. Q(0) is an arbitrary unit. -/
theorem extrapolate_matches (q : PowerSeries A) (u : Aˣ) (hq : constantCoeff q = u)
    (hL : 0 < L) : (X : PowerSeries A)^L ∣ extrapolate q u L - C (↑u : A) := by sorry

section Schedule

/-- The real scale attached to the j-th vertex. -/
def scale (L j : ℕ) (z : ℝ) : ℝ := z * Real.sin (π*j/(2*L))^2

theorem scale_node (L j : ℕ) (z : ℝ) : (scale L j z : ℂ) = z * node L j := by sorry

theorem node_lower_half (hL : 0 < L) {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ L) :
    1 / L ≤ Real.sin (π*x/(2*L)) := by sorry

theorem scale_bounds {j : ℕ} {z : ℝ} (hz : 0 < z) (hj : 0 < j) (hj' : j < 2*L) :
    z / L^2 ≤ scale L j z ∧ scale L j z ≤ z := by sorry

/-- Algorithm G.1, line 1. -/
def steps (L k : ℕ) (z : ℝ) : ℕ := ⌈2 * ((L:ℝ)^2/z)^(k+1)⌉₊

/-- The initial grid point lies before the support of the seed, uniformly in ν. -/
theorem grid_starts {j : ℕ} {z ν : ℝ} (hz : 0 < z) (hν : 0 ≤ ν)
    (hj : 0 < j) (hj' : j < 2*L) (k : ℕ) {e : ℝ} (he : e ≤ 1) :
    e - steps L k z * scale L j z ^ k * (1/(1+ν) + scale L j z) ≤ -1 := by sorry

/-- A pulse stores a generator index and an unscaled signed duration. -/
abbrev Word (ι : Type*) := List (ι × ℝ)

variable {ι : Type*}

def reverseWord (v : Word ι) : Word ι := v.reverse.map (fun p => (p.1, -p.2))

/-- Increasing m from left to right corresponds to *prepending* a seed
at each iteration of the descending loop. -/
def gridWord (S : ℝ → ℝ → ℝ → ℝ → Word ι) (J k : ℕ) (ν e w : ℝ) : Word ι :=
  let x := 1/(1+ν) + w
  let b := ν/(1+ν)
  let h := w^k
  (List.range J).flatMap fun (m : ℕ) =>
    S (max (-1) (e - (m+1:ℝ)*h*x)) (ν*e - (m+1:ℝ)*h*b) x w

def ratioWord (S : ℝ → ℝ → ℝ → ℝ → Word ι) (J k : ℕ) (ν w : ℝ) : Word ι :=
  gridWord S J k ν 1 w ++ reverseWord (gridWord S J k ν 0 w)

/-- Algorithm G.1 with the supplied seed S. The input z is L⁻ᴮ. -/
def pulseWord (S : ℝ → ℝ → ℝ → ℝ → Word ι) (L k : ℕ) (ν z : ℝ) : Word ι :=
  (List.range (2*L-1)).flatMap fun i =>
    let v := ratioWord S (steps L k z) k ν (scale L (i+1) z)
    if (i+1)%2 = 0 then reverseWord v else v

/-- Taking f = 1 counts pulses, taking f = id charges their absolute duration. -/
def charge (f : ℝ → ℝ) (v : Word ι) : ℝ := (v.map fun p => f |p.2|).sum

theorem charge_reverse (f : ℝ → ℝ) (v : Word ι) :
    charge f (reverseWord v) = charge f v := by sorry

theorem charge_append (f : ℝ → ℝ) (v w : Word ι) :
    charge f (v ++ w) = charge f v + charge f w := by sorry

theorem charge_flatMap (f : ℝ → ℝ) (g : ℕ → Word ι) {C : ℝ}
    (n : ℕ) (h : ∀ j < n, charge f (g j) ≤ C) :
    charge f ((List.range n).flatMap g) ≤ n*C := by sorry

/-- Only sampled times and amplitudes have to obey the seed cost bound. -/
def SeedBound (f : ℝ → ℝ) (S : ℝ → ℝ → ℝ → ℝ → Word ι) (C : ℝ) : Prop :=
  ∀ t θ x w, -1 ≤ t → t ≤ 1 → 0 ≤ x → x ≤ 2 → 0 ≤ w → w ≤ 1 →
    charge f (S t θ x w) ≤ C

theorem charge_grid (f : ℝ → ℝ) (S : ℝ → ℝ → ℝ → ℝ → Word ι)
    {C : ℝ} (hc : SeedBound f S C)
    (J k : ℕ) {ν e w : ℝ} (hν : 0 ≤ ν) (he : e ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    charge f (gridWord S J k ν e w) ≤ J*C := by sorry

theorem charge_schedule (f : ℝ → ℝ) (S : ℝ → ℝ → ℝ → ℝ → Word ι)
    {C : ℝ} (hc : SeedBound f S C)
    (L k : ℕ) {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 < z) (hz' : z ≤ 1) :
    charge f (pulseWord S L k ν z) ≤ ((2*L-1 : ℕ) : ℝ) * (2 * (steps L k z * C)) := by sorry

/-- Seed for k = 1. The list fixes the order of the generators. -/
def linearSeed (g : ℝ → ℝ) (a : ι → ℝ → ℝ → ℝ) (indices : List ι)
    (t θ x w : ℝ) : Word ι :=
  indices.map fun i => (i, x*w*g t*a i t θ)

/-- Syntax tree of one term in the k = 4 seed. -/
inductive Tree (ι : Type*)
  | letter (i : ι)
  | fork (p q : Tree ι)

/-- c is applied to the first leaf alone before expanding inverses. -/
def compile : Tree ι → ℝ → ℝ → Word ι
  | .letter i, c, w => [(i,c*w)]
  | .fork p q, c, w =>
      let u := compile p c w
      let v := compile q 1 w
      u ++ v ++ reverseWord u ++ reverseWord v

def bracketSeed (g : ℝ → ℝ) (terms : List (ℝ × Tree ι))
    (t _θ x w : ℝ) : Word ι :=
  terms.flatMap fun term => compile term.2 (x*g t*term.1) w

/-- Evaluating a pulse in any group uses only the inverse law for negative angles. -/
def run {M : Type*} [Group M] (U : ι → ℝ → M) (v : Word ι) : M :=
  (v.map fun p => U p.1 p.2).prod

theorem run_append {M : Type*} [Group M] (U : ι → ℝ → M) (u v : Word ι) :
    run U (u ++ v) = run U u * run U v := by sorry

theorem run_reverse {M : Type*} [Group M] (U : ι → ℝ → M)
    (h : ∀ i t, U i (-t) = (U i t)⁻¹) (v : Word ι) : run U (reverseWord v) = (run U v)⁻¹ := by sorry

theorem run_compile {M : Type*} [Group M] (U : ι → ℝ → M)
    (h : ∀ i t, U i (-t) = (U i t)⁻¹) (p q : Tree ι) (c w : ℝ) :
    run U (compile (.fork p q) c w) =
      run U (compile p c w) * run U (compile q 1 w) *
        (run U (compile p c w))⁻¹ * (run U (compile q 1 w))⁻¹ := by sorry

theorem charge_compile (f : ℝ → ℝ) (p q : Tree ι) (c w : ℝ) :
    charge f (compile (.fork p q) c w) =
      2 * (charge f (compile p c w) + charge f (compile q 1 w)) := by sorry

/-- Count of compiled pulses, including the two inverse words at every bracket. -/
def count : Tree ι → ℕ
  | .letter _ => 1
  | .fork p q => 2 * (count p + count q)

theorem compile_count (p : Tree ι) (c w : ℝ) :
    (compile p c w).length = count p := by sorry

end Schedule

section Dynkin

/-- A formal homogeneous Lie polynomial of degree n, with the free
associative expansion represented by its syntax tree. -/
inductive LieForm (ι : Type*) : ℕ → Type _
  | letter (i : ι) : LieForm ι 1
  | bracket {m n : ℕ} : LieForm ι m → LieForm ι n → LieForm ι (m+n)
  | plus {n : ℕ} : LieForm ι n → LieForm ι n → LieForm ι n
  | scaleBy {n : ℕ} : ℂ → LieForm ι n → LieForm ι n

variable {ι : Type*} {n : ℕ}

def bracket (a b : A) : A := a*b-b*a

/-- Ordinary evaluation in the coefficient algebra. -/
def LieForm.value (x : ι → A) : ∀ {n}, LieForm ι n → A
  | _, .letter i => x i
  | _, .bracket p q => Pulse.bracket (p.value x) (q.value x)
  | _, .plus p q => p.value x + q.value x
  | _, .scaleBy c p => c • p.value x

/-- Act by replacing a word i₁…iₘ by ad(Xᵢ₁) ⋯ ad(Xᵢₘ). -/
def LieForm.act (x : ι → A) : ∀ {n}, LieForm ι n → A → A
  | _, .letter i, b => Pulse.bracket (x i) b
  | _, .bracket p q, b => p.act x (q.act x b) - q.act x (p.act x b)
  | _, .plus p q, b => p.act x b + q.act x b
  | _, .scaleBy c p, b => c • p.act x b

/-- Right-nest all monomials linearly. In a product AB with nonempty B, the
letters of A act by nested adjoints on the right-nesting of B. -/
def LieForm.rightNest (x : ι → A) : ∀ {n}, LieForm ι n → A
  | _, .letter i => x i
  | _, .bracket p q => p.act x (q.rightNest x) - q.act x (p.rightNest x)
  | _, .plus p q => p.rightNest x + q.rightNest x
  | _, .scaleBy c p => c • p.rightNest x

theorem adjoint_action (x : ι → A) (p : LieForm ι n) (b : A) :
    p.act x b = bracket (p.value x) b := by sorry

/-- The homogeneous Dynkin identity used in the proof of G.4. -/
theorem dynkin (x : ι → A) (p : LieForm ι n) :
    p.rightNest x = (n : ℂ) • p.value x := by sorry

end Dynkin

section Grid

/-- Finite Neumann series from (G.3). -/
def neumann {B : Type*} [AddCommMonoid B] (T : B →+ B) (a : B) (L : ℕ) : B :=
  ∑ i ∈ range (L+1), (⇑T)^[i] a

/-- The degree filtration makes the finite series solve the exact fixed-point
equation. In (G.3) a is the empty word and F i means degree at least i. -/
theorem neumann_fixed {B : Type*} [AddCommMonoid B] (T : B →+ B) (a : B)
    (F : ℕ → B → Prop) (ha : F 0 a) (hT : ∀ i b, F i b → F (i+1) (T b))
    (hcut : ∀ b, F (L+1) b → b = 0) :
    neumann T a L = a + T (neumann T a L) := by sorry

/-- The group commutator identity used to compile a bracket by four words. -/
theorem bracket_seed {R : Type*} [Ring R] (p q : Rˣ) :
    (↑p : R) * ↑q * ↑p⁻¹ * ↑q⁻¹ - 1 =
      ((↑p - 1 : R) * (↑q - 1) - (↑q - 1) * (↑p - 1)) * ↑p⁻¹ * ↑q⁻¹ := by sorry

/-- Central powers divide the product with additive order, without assuming
commutativity of the coefficients. -/
theorem order_mul {R : Type*} [Ring R] {p q : PowerSeries R} {m n : ℕ}
    (hp : X^m ∣ p) (hq : X^n ∣ q) : X^(m+n) ∣ p*q := by sorry

theorem order_bracket {R : Type*} [Ring R] (p q : (PowerSeries R)ˣ) {m n : ℕ}
    (hp : X^m ∣ (↑p : PowerSeries R) - 1) (hq : X^n ∣ (↑q : PowerSeries R) - 1) :
    X^(m+n) ∣ (↑p : PowerSeries R) * (↑q : PowerSeries R) *
      (↑p⁻¹ : PowerSeries R) * (↑q⁻¹ : PowerSeries R) - 1 := by sorry

/-- Multiplying two words of the same order preserves the order. -/
theorem order_product {R : Type*} [Ring R] {p q : PowerSeries R} {m : ℕ}
    (hp : X^m ∣ p-1) (hq : X^m ∣ q-1) : X^m ∣ p*q-1 := by sorry

/-- The time-ordered defect identity for line 8 of Algorithm G.1. -/
theorem defect_identity {R : Type*} [Ring R] (S E : ℕ → R) (J : ℕ) :
    E 0 - ordered S J * E J =
      ∑ i ∈ range J, ordered S i * (E i - S i * E (i+1)) := by sorry

variable {R : Type*} [NormedRing R]

/-- A uniform local error δ and bounded partial products M yield the
grid-endpoint error bound JMδ. No commutativity or isometry is required. -/
theorem grid_defect (S E : ℕ → R) (J : ℕ) {M δ : ℝ}
    (hM : 0 ≤ M) (h0 : E J = 1)
    (hS : ∀ i < J, ‖ordered S i‖ ≤ M)
    (hE : ∀ i < J, ‖E i - S i * E (i+1)‖ ≤ δ) :
    ‖E 0 - ordered S J‖ ≤ J * (M*δ) := by sorry

/-- Endpoint quotients: both endpoint errors enter with explicit constants. -/
theorem ratio_defect (a b c d bi di : R) (hb : b*bi = 1) (hd : di*d = 1) :
    ‖a*bi-c*di‖ ≤ (‖a-c‖ + ‖c*di‖ * ‖d-b‖) * ‖bi‖ := by sorry

/-- The final loss in the grid estimate is at most four powers of w. -/
theorem grid_power {w z xh : ℝ} (hL : 4 ≤ L) (hw : 0 < w)
    (hwz : w ≤ z) (hz : z ≤ 1) (hx : w^4 ≤ xh) :
    w^(2*L)/xh ≤ z^L := by sorry

/-- Control of the inverse from the perturbation radius. -/
theorem inverse_stable (u v ui vi : R) (hu : ui*u = 1) (hv : v*vi = 1)
    (hui : ‖ui‖ ≤ 2) (he : ‖u-v‖ ≤ 1/4) : ‖vi‖ ≤ 4 := by sorry

/-- Loss in the right logarithmic derivative in the truncated normed algebra.
D is the degree operator, bounded in norm by L. -/
theorem logarithmic_defect (D : R →+ R) (hD : ∀ x, ‖D x‖ ≤ L * ‖x‖)
    (u v ui vi : R) (hu : ui*u = 1) (hv : v*vi = 1) (hu' : ‖u‖ ≤ 2)
    (hui : ‖ui‖ ≤ 2) (he : ‖v-u‖ ≤ 1/4) :
    ‖D v * vi - D u * ui‖ ≤ (20:ℝ) * L * ‖v-u‖ := by sorry

/-- Formal matching bounds the error of each finite evaluation by the
weighted coefficient norm times the extrapolation factor. -/
theorem weighted_tail {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    (q : PowerSeries E) (hq : X^L ∣ q)
    {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : ‖z‖ ≤ ρ) (I : Finset ℕ) :
    ‖∑ j ∈ I, z^j • coeff j q‖ ≤ (‖z‖ / ρ)^L * ∑ j ∈ I, ρ^j * ‖coeff j q‖ := by sorry

end Grid

section Transfer

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- G.4, final integration step. F is the orbit of V⁻¹U, D i is the action of
the degree-(i+1) Lie coefficient after conjugating by V⁻¹, and R is the
difference of the two remainders. M accounts for the moment and weight loss
per letter. W bounds the exponential-in-L loss. -/
theorem transfer (F R : ℝ → B) (D : ℕ → ℝ → B) (c : ℕ → ℝ) {M W δ s : ℝ}
    (hM : 0 ≤ M) (hW : 0 ≤ W) (hc : ∀ i < L, 0 ≤ c i)
    (hs : |s| * M ≤ 1)
    (hF : ∀ t, |t| ≤ |s| → HasDerivAt F
      ((∑ i ∈ range L, t^i • D i t) + R t) t)
    (hD : ∀ t, |t| ≤ |s| → ∀ i < L, ‖D i t‖ ≤ M^(i+1) * (W * c i))
    (hR : ∀ t, |t| ≤ |s| → ‖R t‖ ≤ δ) :
    ‖F s - F 0‖ ≤ (M * (W * ∑ i ∈ range L, c i) + δ) * |s| := by sorry

/-- Explicit finite-L version of the final exponential estimate. One can take
r=L⁻², M to dominate all per-generator losses, W=e^(O(L)), and K to absorb
the fixed constant in the differentiated weighted coefficient bound. -/
theorem exponential_error {M W δ s r K A₀ Z c : ℝ}
    (hL : 1 ≤ L) (hM : 0 ≤ M) (hW : 0 ≤ W) (hK : 0 ≤ K)
    (hs : |s| * M ≤ r) (hr : r * L ≤ 1)
    (hc : c ≤ K * L * r^L)
    (hδ : δ ≤ W * M * (|s| * M)^L)
    (hZ : W*(K+1) ≤ Real.exp (Z*L)) (hA : r ≤ Real.exp (-A₀-Z)) :
    (M*(W*c)+δ)*|s| ≤ Real.exp (-A₀*L) := by sorry

end Transfer

end FourierSchur.Pulse

end
end

-- Free Words
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Appendix G. The weighted word norm

We retain the length coordinate as the central series variable. A word of length
`d` occurs in coefficient `d`. Distinct words in that coefficient are not
identified even when they are permutations of one another. The seminorm on
the ambient series only reads the coefficients through degree `L`.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

open Finset PowerSeries

abbrev Poly (ι : Type*) := MonoidAlgebra ℂ (FreeMonoid ι)

abbrev Series (ι : Type*) := PowerSeries (Poly ι)

variable {ι : Type*}

def letter (i : ι) : Poly ι := .single (FreeMonoid.of i) 1

/-- Unweighted ℓ¹ mass on the free associative algebra. -/
def mass (f : Poly ι) : ℝ := ∑ w ∈ f.coeff.support, ‖f.coeff w‖

theorem mass_nonneg (f : Poly ι) : 0 ≤ mass f := by sorry

@[simp]
theorem mass_zero : mass (0 : Poly ι) = 0 := by sorry

theorem mass_eq_sum (f : Poly ι) {s : Finset (FreeMonoid ι)} (h : f.coeff.support ⊆ s) :
    mass f = ∑ w ∈ s, ‖f.coeff w‖ := by sorry

@[simp]
theorem mass_eq_zero (f : Poly ι) : mass f = 0 ↔ f = 0 := by sorry

@[simp]
theorem mass_single (w : FreeMonoid ι) (z : ℂ) :
    mass (MonoidAlgebra.single w z) = ‖z‖ := by sorry

@[simp]
theorem mass_one : mass (1 : Poly ι) = 1 := by sorry

@[simp]
theorem mass_letter (i : ι) : mass (letter i) = 1 := by sorry

theorem mass_add (f g : Poly ι) : mass (f + g) ≤ mass f + mass g := by sorry

theorem mass_smul (z : ℂ) (f : Poly ι) : mass (z • f) = ‖z‖ * mass f := by sorry

@[simp]
theorem mass_neg (f : Poly ι) : mass (-f) = mass f := by sorry

theorem mass_nsmul (n : ℕ) (f : Poly ι) : mass (n • f) = n * mass f := by sorry

theorem mass_sum {α : Type*} (s : Finset α) (f : α → Poly ι) :
    mass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mass (f i) := by sorry

theorem mass_mul (f g : Poly ι) : mass (f * g) ≤ mass f * mass g := by sorry

variable {L : ℕ} {ρ : ℝ}

/-- Summing triangular Cauchy products up to L only drops nonnegative
terms from the full square. This does not require commutative coefficients. -/
theorem triangle_sum (L : ℕ) (f g : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    ∑ n ∈ range (L+1), ∑ p ∈ antidiagonal n, f p.1 * g p.2 ≤
      (∑ i ∈ range (L+1), f i) * ∑ i ∈ range (L+1), g i := by sorry

/-- Weighted ℓ¹ mass of the truncation to orders 0 through L, inclusive. -/
def weight (L : ℕ) (ρ : ℝ) (u : Series ι) : ℝ :=
  ∑ n ∈ range (L+1), ρ^n * mass (coeff n u)

theorem weight_nonneg (hρ : 0 ≤ ρ) (u : Series ι) : 0 ≤ weight L ρ u := by sorry

@[simp]
theorem weight_zero : weight L ρ (0 : Series ι) = 0 := by sorry

@[simp]
theorem weight_one : weight L ρ (1 : Series ι) = 1 := by sorry

theorem weight_add (hρ : 0 ≤ ρ) (u v : Series ι) :
    weight L ρ (u+v) ≤ weight L ρ u + weight L ρ v := by sorry

theorem weight_smul (z : ℂ) (u : Series ι) :
    weight L ρ (z • u) = ‖z‖ * weight L ρ u := by sorry

@[simp]
theorem weight_neg (u : Series ι) : weight L ρ (-u) = weight L ρ u := by sorry

theorem weight_mul (hρ : 0 ≤ ρ) (u v : Series ι) :
    weight L ρ (u*v) ≤ weight L ρ u * weight L ρ v := by sorry

end FourierSchur.FreeWords

end
end

-- Transfer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Occupied-level labels (§4.5), exterior complements (I.1), direct-call
transfer (I.2), and the arithmetic of the comparison in Appendix J. -/
set_option autoImplicit false
namespace FourierSchur.Transfer

section Labels
/- A row is represented by its weakly increasing list of zero-based letter ranks.
   The occupied alphabet, kept separately, converts ranks to actual letters. -/
def cutoff (xs : List ℕ) (k : ℕ) : ℕ :=
  (xs.filter fun x => x ≤ k).length

theorem cutoff_terminal {xs : List ℕ} {k : ℕ} (h : ∀ x ∈ xs, x ≤ k) :
    cutoff xs k = xs.length := by sorry

theorem cutoff_cell {xs : List ℕ} (hs : xs.Pairwise (· ≤ ·)) (k j : ℕ)
    (hj : j < xs.length) : j < cutoff xs k ↔ xs[j] ≤ k := by sorry

/-- Recover the unique letter whose interval contains cell j. The cardinality
counts the ranks with a right endpoint at or before the zero-based cell. -/
def cellRank (R : ℕ) (gt : ℕ → ℕ) (j : ℕ) : ℕ :=
  ((Finset.range R).filter fun i => gt i ≤ j).card

theorem cellRank_cutoff {xs : List ℕ} {R : ℕ}
    (hs : xs.Pairwise (· ≤ ·)) (hr : ∀ x ∈ xs, x < R)
    {j : ℕ} (hj : j < xs.length) : cellRank R (cutoff xs) j = xs[j] := by sorry

def decodeRow (R : ℕ) (gt : ℕ → ℕ) : List ℕ :=
  (List.range (gt (R - 1))).map (cellRank R gt)

theorem row_roundtrip {R : ℕ} {xs : List ℕ}
    (hs : xs.Pairwise (· ≤ ·)) (hr : ∀ x ∈ xs, x < R) :
    decodeRow R (cutoff xs) = xs := by sorry

def levels {R : ℕ} (t : Fin R → List ℕ) : Fin R → ℕ → ℕ :=
  fun i => cutoff (t i)

def cells {R : ℕ} (gt : Fin R → ℕ → ℕ) : Fin R → List ℕ :=
  fun i => decodeRow R (gt i)

theorem occupied_roundtrip {R : ℕ} (t : Fin R → List ℕ)
    (hs : ∀ i, (t i).Pairwise (· ≤ ·)) (hr : ∀ i x, x ∈ t i → x < R) :
    cells (levels t) = t := by sorry

theorem alphabet_join {α : Type} {R : ℕ} (x : Fin R → List α)
    (rank : α → ℕ) (letter : ℕ → α)
    (h : ∀ i a, a ∈ x i → letter (rank a) = a)
    (hs : ∀ i, ((x i).map rank).Pairwise (· ≤ ·))
    (hr : ∀ i a, a ∈ x i → rank a < R) :
    (fun i => (cells (levels (fun k => (x k).map rank)) i).map letter) = x := by sorry

/-- A genuinely finite array of R rows and R levels. -/
def toGrid {R : ℕ} (A : List ℕ) (x : Fin R → List ℕ) : Fin R → Fin R → ℕ :=
  fun i k => cutoff ((x i).map fun a => A.idxOf a) k.val

def fromGrid {R : ℕ} (A : List ℕ) (g : Fin R → Fin R → ℕ) : Fin R → List ℕ :=
  fun i => (decodeRow R (fun k => if h : k < R then g i ⟨k, h⟩ else 0)).map
    (fun k => A[k]?.getD 0)

theorem decode_congr {R : ℕ} (hR : 0 < R) (f g : ℕ → ℕ) (h : ∀ k, k < R → f k = g k) :
    decodeRow R f = decodeRow R g := by sorry

theorem alphabet_ranked {A xs : List ℕ} (hA : A.Pairwise (· < ·))
    (hs : xs.Pairwise (· ≤ ·)) (hsub : ∀ a ∈ xs, a ∈ A) :
    (xs.map fun a => A.idxOf a).Pairwise (· ≤ ·) := by sorry

/-- Lemma 4.5, lossless conversion with sorted occupied alphabet A.
Column strictness is unnecessary for recovering the cells. -/
theorem grid_roundtrip {R : ℕ} (x : Fin R → List ℕ) (A : List ℕ)
    (hA : A.Pairwise (· < ·)) (hlen : A.length ≤ R)
    (hs : ∀ i, (x i).Pairwise (· ≤ ·)) (hsub : ∀ i a, a ∈ x i → a ∈ A) :
    fromGrid A (toGrid A x) = x := by sorry

theorem grid_on_image {R : ℕ} (x : Fin R → List ℕ) (A : List ℕ)
    (hA : A.Pairwise (· < ·)) (hlen : A.length ≤ R)
    (hs : ∀ i, (x i).Pairwise (· ≤ ·)) (hsub : ∀ i a, a ∈ x i → a ∈ A) :
    toGrid A (fromGrid A (toGrid A x)) = toGrid A x := by sorry

def occupied {R : ℕ} (x : Fin R → List ℕ) : Finset ℕ :=
  Finset.univ.biUnion fun i => (x i).toFinset

def encode {R : ℕ} (x : Fin R → List ℕ) : List ℕ × (Fin R → Fin R → ℕ) :=
  ((occupied x).sort, toGrid (occupied x).sort x)

def decode {R : ℕ} (g : List ℕ × (Fin R → Fin R → ℕ)) : Fin R → List ℕ :=
  fromGrid g.1 g.2

theorem occupied_bound {n d : ℕ} (x : Fin (min n d) → List ℕ)
    (hn : (∑ i, (x i).length) = n) (hd : ∀ i a, a ∈ x i → a < d) :
    (occupied x).card ≤ min n d := by sorry

/-- Exact encoding and decoding of the complete occupied-level GT label,
including the sorted occupied alphabet itself. -/
theorem label_roundtrip {n d : ℕ} (x : Fin (min n d) → List ℕ)
    (hn : (∑ i, (x i).length) = n) (hd : ∀ i a, a ∈ x i → a < d)
    (hs : ∀ i, (x i).Pairwise (· ≤ ·)) :
    decode (encode x) = x ∧ encode (decode (encode x)) = encode x := by sorry

end Labels

noncomputable section
section Exterior
/- Pullbacks of creation, annihilation and complement on test functions on the
   occupation basis. Thus the rightmost operator on kets is applied first.
   The sign of the complement differs from sgn(I,Iᶜ) by a constant on each
   exterior degree, which cancels when conjugating number-preserving units. -/
variable {N : ℕ}
abbrev Test (N : ℕ) := Finset (Fin N) → ℂ

def signAt (u : Fin N) (I : Finset (Fin N)) : ℂ :=
  (-1) ^ (I.filter (· < u)).card

def signAll (I : Finset (Fin N)) : ℂ :=
  ∏ i ∈ I, (-1) ^ i.val

def create (u : Fin N) (f : Test N) : Test N :=
  fun I => if u ∈ I then 0 else signAt u I * f (insert u I)

def remove (u : Fin N) (f : Test N) : Test N :=
  fun I => if u ∈ I then signAt u I * f (I.erase u) else 0

def dual (f : Test N) : Test N := fun I => signAll I * f Iᶜ

def unitOp (u v : Fin N) (f : Test N) : Test N := remove v (create u f)

theorem signAt_sq (u : Fin N) (I : Finset (Fin N)) : signAt u I * signAt u I = 1 := by sorry

theorem signAt_compl (u : Fin N) (I : Finset (Fin N)) :
    signAt u I * signAt u Iᶜ = (-1 : ℂ) ^ u.val := by sorry

theorem signAt_insert {u v : Fin N} {I : Finset (Fin N)} (hv : v ∉ I) :
    signAt u (insert v I) = if v < u then -signAt u I else signAt u I := by sorry

theorem signAt_erase {u v : Fin N} {I : Finset (Fin N)} (hv : v ∈ I) :
    signAt u (I.erase v) = if v < u then -signAt u I else signAt u I := by sorry

theorem dual_create (u : Fin N) (f : Test N) : create u (dual f) = dual (remove u f) := by sorry

theorem dual_remove (u : Fin N) (f : Test N) : remove u (dual f) = dual (create u f) := by sorry

theorem car (u v : Fin N) (f : Test N) (I : Finset (Fin N)) :
    create v (remove u f) I + remove u (create v f) I = if u = v then f I else 0 := by sorry

/-- Exterior complement intertwines E_uv with δ_uv − E_vu (I.1). -/
theorem exterior_intertwining (u v : Fin N) (f : Test N) (I : Finset (Fin N)) :
    unitOp u v (dual f) I = (if u = v then dual f I else 0) - dual (unitOp v u f) I := by sorry

/-- An adjoint cross-block move annihilates the alternating vacuum. -/
theorem empty_annihilates {I : Finset (Fin N)} {u : Fin N} (v : Fin N) (hu : u ∉ I)
    (f : Test N) : unitOp v u f I = 0 := by sorry

theorem move_apply {I : Finset (Fin N)} {u v : Fin N} (hu : u ∉ I) (hv : v ∈ I)
    (f : Test N) :
    unitOp u v f I = signAt v I * (signAt u (I.erase v) * f (insert u (I.erase v))) := by sorry

/-- Only a matching adjoint undoes a move from an occupied to an empty row.
The two removal/insertion signs then cancel. -/
theorem reverse_move {I : Finset (Fin N)} {u v a b : Fin N}
    (hu : u ∉ I) (ha : a ∉ I) (hv : v ∈ I) (hb : b ∈ I) (f : Test N) :
    unitOp u v (unitOp b a f) I = if a = u ∧ b = v then f I else 0 := by sorry

abbrev Config (N r : ℕ) := Fin r → Finset (Fin N)
def copyUnit {r : ℕ} (t : Fin r) (u v : Fin N) (f : Config N r → ℂ) (x : Config N r) : ℂ :=
  unitOp u v (fun J => f (Function.update x t J)) (x t)

theorem reverse_copy {r : ℕ} (s t : Fin r) {I : Finset (Fin N)} {u v a b : Fin N}
    (hu : u ∉ I) (ha : a ∉ I) (hv : v ∈ I) (hb : b ∈ I) (f : Config N r → ℂ) :
    copyUnit s u v (copyUnit t b a f) (fun _ => I) =
      if t = s then (if a = u ∧ b = v then f (fun _ => I) else 0) else 0 := by sorry

/-- Expansion of the product of the two collective blocks. There are r²
terms before contraction and r surviving terms when the letters match. -/
theorem vacuum_contraction {r : ℕ} (hr : 0 < r)
    {I : Finset (Fin N)} {u v a b : Fin N}
    (hu : u ∉ I) (ha : a ∉ I) (hv : v ∈ I) (hb : b ∈ I) (f : Config N r → ℂ) :
    (∑ s : Fin r, ∑ t : Fin r, copyUnit s u v (copyUnit t b a f) (fun _ => I)) / (r : ℂ) ^ 2 =
      if a = u ∧ b = v then f (fun _ => I) / r else 0 := by sorry

/-- A scalar matrix coefficient of the coupling after complementing all r
copies. Each copy contributes the negative data trace on the diagonal. -/
theorem complement_coupling {r : ℕ} (hr : 0 < r) (A C : Fin N → Fin N → ℂ)
    (ng : ℂ) (htr : ∑ u, A u u = ng) :
    -(∑ u, ∑ v, A u v * ((if u = v then (r : ℂ) else 0) - C v u)) / r =
       (∑ u, ∑ v, A u v * C v u) / r - ng := by sorry

theorem corrected_phase (t ng x : ℂ) :
    Complex.exp (-Complex.I * t * (x - ng)) =
      Complex.exp (Complex.I * t * ng) * Complex.exp (-Complex.I * t * x) := by sorry

end Exterior

section DirectTransfer
/- Capacities of zero and one and one-letter scalar phases may be
   compiled into the local term. The call index types count multiplicities. -/

def radius (m w : ℕ) : ℝ := min (w : ℝ) (Real.sqrt m)
def weight (p : ℝ) (m w : ℕ) : ℝ := m * radius m w ^ (p - 2)
def factor (p B S : ℝ) : ℝ := B + B * B ^ (p - 2) * S

structure Step (m w : ℕ) (B : ℝ) where
  nf : ℕ
  ns : ℕ
  child : Fin nf → ℕ
  dim : Fin ns → ℕ
  childPos : ∀ i, 1 ≤ child i
  dimLarge : ∀ j, 2 ≤ dim j
  half : ∑ i, (child i : ℝ) ≤ (m : ℝ) / 2
  budget : ∑ j, (dim j : ℝ) ^ 2 ≤ (m : ℝ) * B
  cap : ∀ j, (dim j : ℝ) ≤ radius m w * B

variable {m w n : ℕ} {p B S η δ : ℝ}

theorem radius_mono {m' w' : ℕ} (hm : m' ≤ m) (hw : w' ≤ w) :
    radius m' w' ≤ radius m w := by sorry

theorem weight_large (hp : 2 ≤ p) (hm : 1 ≤ m) (hw : 1 ≤ w) :
    (m : ℝ) ≤ weight p m w := by sorry

theorem weight_full (m : ℕ) (hm : 1 ≤ m) (p : ℝ) :
    weight p m m = (m : ℝ) ^ (p / 2) := by sorry

theorem weight_linear (m w : ℕ) : weight 2 m w = m := by sorry

theorem Step.decrease (s : Step m w B) (hm : 1 ≤ m) (i : Fin s.nf) : s.child i < m := by sorry

theorem Step.children (s : Step m w B) (hp : 2 ≤ p) (hm : 1 ≤ m) :
    ∑ i, weight p (s.child i) (min w (s.child i)) ≤ weight p m w / 2 := by sorry

theorem Step.swap_cost (s : Step m w B) (hp : 2 ≤ p) (hB : 0 ≤ B) :
    ∑ j, (s.dim j : ℝ) ^ p ≤ weight p m w * B * B ^ (p - 2) := by sorry

theorem Step.swap_error (s : Step m w B) (hδ : 0 ≤ δ) :
    (∑ _j : Fin s.ns, δ) ≤ (m : ℝ) * B * δ := by sorry

abbrev FourBudget := ℕ → ℕ → ℝ → ℝ → Prop
abbrev SwapBudget := ℕ → ℝ → ℝ → Prop

/-- Alternative branch of Proposition 3.2, written as a local composition rule.
The arguments of each predicate end in upper bounds for gates and clean error.
The global bound B absorbs the common polynomial in L. -/
def DirectReduction (F : FourBudget) (H : SwapBudget) (n : ℕ) (B η δ : ℝ) : Prop :=
  ∀ m w, 1 ≤ m → m ≤ n → 1 ≤ w → w ≤ m →
  ∃ s : Step m w B, ∀ (g e : Fin s.nf → ℝ) (c : Fin s.ns → ℝ),
    (∀ i, F (s.child i) (min w (s.child i)) (g i) (e i)) →
    (∀ j, H (s.dim j) (c j) δ) →
    F m w ((m : ℝ) * B + (∑ j, c j) + ∑ i, g i)
          (η + (∑ _j : Fin s.ns, δ) + ∑ i, e i)

/-- Resource transfer with clean-error accounting. There are no segmented
Fourier calls in this reduction. No strict inequality p > 2 is needed. -/
theorem direct_transfer {F : FourBudget} {H : SwapBudget}
    (hp : 2 ≤ p) (hB : 0 ≤ B) (hS : 0 ≤ S) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (he : (n : ℝ) * B * δ ≤ η)
    (monoF : ∀ {m w g e g' e'}, F m w g e → g ≤ g' → e ≤ e' → F m w g' e')
    (reduce : DirectReduction F H n B η δ)
    (swap : ∀ a : ℕ, 2 ≤ a → H a ((a : ℝ) ^ p * S) δ)
    (hm : 1 ≤ m) (hmn : m ≤ n) (hw : 1 ≤ w) (hwm : w ≤ m) :
    F m w (2 * weight p m w * factor p B S) (4 * m * η) := by sorry

/-- Cost factor remains a power of the common logarithm. -/
theorem factor_polylog {L C D : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hp : 2 ≤ p) :
    factor p (L ^ C) (L ^ D) ≤ 2 * L ^ (C * (p - 1) + D) := by sorry

/-- At the top level the transfer recovers all three functional forms.
Hgt incorporates the transposition overhead T*n. Sch incorporates the extra
one-call Schur reduction with overhead U*n*b and two error shares. -/
theorem transfer_three_bounds {F Hgt Sch : FourBudget} {H : SwapBudget}
    {d : ℕ} {T U b ε : ℝ}
    (hp : 2 ≤ p) (hB : 0 ≤ B) (hS : 0 ≤ S) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (he : (n : ℝ) * B * δ ≤ η) (he' : 4 * (n : ℝ) * η ≤ ε / 3)
    (monoF : ∀ {m w g e g' e'}, F m w g e → g ≤ g' → e ≤ e' → F m w g' e')
    (reduce : DirectReduction F H n B η δ)
    (swap : ∀ a : ℕ, 2 ≤ a → H a ((a : ℝ) ^ p * S) δ)
    (transpose : ∀ w' g, F n w' g (ε / 3) → Hgt n w' (g + n * T) (ε / 3))
    (schur : ∀ g, Hgt n (min d n) g (ε / 3) → Sch n d (g + n * b * U) ε)
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hw : 1 ≤ w) (hwn : w ≤ n) :
    F n n (2 * (n : ℝ) ^ (p / 2) * factor p B S) (ε / 3) ∧
    F n w (2 * weight p n w * factor p B S) (ε / 3) ∧
    Hgt n w (2 * weight p n w * factor p B S + n * T) (ε / 3) ∧
    Sch n d (2 * weight p n d * factor p B S + n * T + n * b * U) ε := by sorry

end DirectTransfer

section Comparison
/-- Prefix-partition counts on an entry-ordered tableau recording the row of
each cell. The column is recovered from the new length of the changed row. -/
def pathCount (rows : List ℕ) (k i : ℕ) : ℕ :=
  ((rows.take k).filter fun x => x = i).length

theorem prefix_difference (rows : List ℕ) {k : ℕ} (hk : k < rows.length) (i : ℕ) :
    pathCount rows (k + 1) i = pathCount rows k i + if rows[k] = i then 1 else 0 := by sorry

theorem prefix_row (rows : List ℕ) {k R : ℕ} (hk : k < rows.length) (hR : rows[k] < R) :
    ((Finset.range R).filter fun i => pathCount rows k i < pathCount rows (k+1) i) =
      {rows[k]} := by sorry

/-- Polynomial alphabet bound for the number of bits per letter. -/
theorem letter_bits {d n c : ℝ} (hn : 1 < n) (hd : 1 < d) (h : d ≤ n ^ c) :
    (⌈Real.logb 2 d⌉₊ : ℝ) < c * Real.logb 2 n + 1 := by sorry

/-- Cost of converting both the semistandard and the standard label. -/
theorem label_conversion_cost {n R b L : ℝ} (hn : 1 ≤ n) (hR : 0 ≤ R)
    (hr : R ≤ n) (hb : b ≤ L) :
    R ^ 2 + n * R + n * b ≤ n ^ 2 * (2 + max L 0) := by sorry

/-- For fixed alphabet the BCH gate expression and both label conversions
carry only a linear factor in n. -/
theorem bch_fixed {d n b : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d) :
    n * min n d ^ 4 + (min n d ^ 2 + n * min n d + n * b) ≤
      n * (d ^ 4 + 2 * d + b) := by sorry

/-- RRZ substitution in the corrected Krovi reduction. A common upper bound
L absorbs constants and powers of logarithms in the three stages. -/
theorem krovi_rrz {n L g f c : ℝ} (hn : 1 ≤ n) (hL : 0 ≤ L)
    (hg : g ≤ n ^ 3 * L) (hf : f ≤ n ^ (5 / 2 : ℝ) * L)
    (hc : c ≤ n ^ 2 * L) : g + f + c ≤ 3 * n ^ 3 * L := by sorry

theorem comparison_error {ε d a b c : ℝ}
    (ha : a ≤ ε / 6) (hb : b ≤ ε / 6) (hc : c ≤ ε / 6)
    (hd : d ≤ 2 * (a + b + c)) : d ≤ ε := by sorry

end Comparison
end
end FourierSchur.Transfer

end
