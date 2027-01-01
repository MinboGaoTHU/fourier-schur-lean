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
    wave L m (x + y) = wave L m x * wave L m y := by
  simp only [wave, Complex.ofReal_add, ← Complex.exp_add]
  congr 1
  ring

theorem wave_mul (L : ℕ) (i j : ℤ) (x : ℝ) :
    wave L (i+j) x = wave L i x * wave L j x := by
  simp only [wave, Int.cast_add, ← Complex.exp_add]
  congr 1
  ring

theorem wave_average_zero {L : ℕ} {m : ℤ} (hm : m.natAbs < L) (hn : m ≠ 0) :
    ∑ j ∈ range L, wave L m (2 * j) = 0 := by
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hw : ∀ j : ℕ, wave L m (2 * j) = wave L m 2 ^ j := by
    intro j
    simp only [wave, Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hz : wave L m 2 ^ L = 1 := by
    rw [← hw, wave, Complex.exp_eq_one_iff]
    refine ⟨m, ?_⟩
    push_cast
    field_simp
  have hne : wave L m 2 ≠ 1 := by
    intro h
    obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
    push_cast at hk
    have hmk : (m : ℂ) = L * (k : ℂ) := by
      field_simp [Complex.I_ne_zero] at hk
      linear_combination hk
    have hdiv : (L : ℤ) ∣ m := ⟨k, by exact_mod_cast hmk⟩
    exact hm.not_ge (Int.natAbs_le_of_dvd_ne_zero hdiv hn)
  simp_rw [hw]
  exact (mul_eq_zero.mp ((geom_sum_mul _ _).trans (sub_eq_zero.mpr hz))).resolve_right
    (sub_ne_zero.mpr hne)

/-- Finite Fourier support, with coefficients in an arbitrary complex algebra. -/
inductive Band (L d : ℕ) : (ℝ → A) → Prop
  | atom (m : ℤ) (hm : m.natAbs ≤ d) (a : A) : Band L d (fun t => wave L m t • a)
  | plus {f g : ℝ → A} : Band L d f → Band L d g → Band L d (fun t => f t + g t)

variable {L d e : ℕ} {f g : ℝ → A}

theorem Band.const (L d : ℕ) (a : A) : Band L d (fun _ => a) := by
  simpa [wave] using Band.atom (L := L) (d := d) 0 (by simp) a

theorem Band.sum {ι : Type*} {u : Finset ι} {a : ι → ℝ → A}
    (ha : ∀ i ∈ u, Band L d (a i)) :
    Band L d (fun t => ∑ i ∈ u, a i t) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using Band.const L d (0 : A)
  | @insert i u hi ih =>
    simp only [sum_insert hi]
    exact Band.plus (ha _ (mem_insert_self ..)) (ih fun j hj => ha j (mem_insert_of_mem hj))

theorem Band.mul (hf : Band L d f) (hg : Band L e g) :
    Band L (d+e) (fun t => f t * g t) := by
  induction hf with
  | plus h₁ h₂ ih₁ ih₂ =>
    simp only [add_mul]
    exact ih₁.plus ih₂
  | atom i hi a =>
    induction hg with
    | plus h₁ h₂ ih₁ ih₂ =>
      simp only [mul_add]
      exact ih₁.plus ih₂
    | atom j hj b =>
      simpa only [wave_mul, smul_mul_smul_comm] using
        Band.atom (L := L) (i+j) ((Int.natAbs_add_le ..).trans (Nat.add_le_add hi hj)) (a*b)

theorem Band.smul_const {p : ℝ → ℂ} (hp : Band L d p) (a : A) :
    Band L d (fun t => p t • a) := by
  induction hp with
  | plus h₁ h₂ ih₁ ih₂ =>
    simp only [add_smul]
    exact ih₁.plus ih₂
  | atom m hm b =>
    simpa only [smul_eq_mul, mul_smul] using Band.atom (L := L) m hm (b • a)

theorem Band.pow {p : ℝ → ℂ} (hp : Band L 1 p) (n : ℕ) :
    Band L n (fun t => p t ^ n) := by
  induction n with
  | zero => simpa using Band.const L 0 (1 : ℂ)
  | succ n ih => simpa only [pow_succ] using ih.mul hp

theorem Band.average (hf : Band L d f) (hd : d < L) (x y : ℝ) :
    ∑ j ∈ range L, f (x + 2*j) = ∑ j ∈ range L, f (y + 2*j) := by
  induction hf with
  | plus h₁ h₂ ih₁ ih₂ => simp only [sum_add_distrib, ih₁, ih₂]
  | atom m hm a =>
    by_cases h : m = 0
    · simp [h, wave]
    simp only [wave_add, ← Finset.sum_smul, ← Finset.mul_sum,
      wave_average_zero (hm.trans_lt hd) h, mul_zero]

theorem Band.unique (hf : Band L d f) (hd : d < L) (h : ∀ t, f (t+2) = f t)
    (x y : ℝ) : f x = f y := by
  have hi : ∀ (t : ℝ) (j : ℕ), f (t + 2*j) = f t := by
    intro t j
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, h, ih]
  have he := hf.average hd x y
  simp only [hi, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℂ] at he
  exact (smul_right_injective A (show (L : ℂ) ≠ 0 by exact_mod_cast (show L ≠ 0 by omega))) he

/-- The squared sine multiplier at a possibly fractional vertex. -/
def node (L : ℕ) (t : ℝ) : ℂ := (Real.sin (π*t/(2*L)) : ℂ)^2

theorem node_fourier (L : ℕ) (x : ℝ) :
    node L x = 1/2 + wave L 1 x * (-1/4) + wave L (-1) x * (-1/4) := by
  let t : ℂ := ↑(π*x/(2*L) : ℝ)
  have hw : wave L 1 x = Complex.exp (2*t*Complex.I) := by
    simp only [wave, t]
    push_cast
    congr 1
    ring
  have hw' : wave L (-1) x = Complex.exp (-(2*t)*Complex.I) := by
    simp only [wave, t]
    push_cast
    congr 1
    ring
  rw [hw, hw', node, Complex.ofReal_sin]
  have h := Complex.cos_two_mul_eq_one_sub t
  rw [Complex.cos] at h
  change Complex.sin t ^ 2 = _
  linear_combination h / 2

theorem node_band (L : ℕ) (a : ℝ) : Band L 1 (fun t => node L (t+a)) := by
  simp only [node_fourier, wave_add, mul_assoc]
  exact ((Band.const L 1 _).plus (Band.atom 1 (by decide) _)).plus
    (Band.atom (-1) (by decide) _)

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
    coeff n (dilate c p) = c^n • coeff n p := coeff_mk n (fun i => c^i • coeff i p)

theorem constant_dilate (p : PowerSeries A) (c : ℂ) :
    constantCoeff (dilate c p) = constantCoeff p := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_dilate, pow_zero, one_smul,
    coeff_zero_eq_constantCoeff_apply]

theorem dilate_zero (p : PowerSeries A) (h : constantCoeff p = 1) :
    dilate 0 p = 1 := by
  ext n
  rw [coeff_dilate, coeff_one]
  split
  · subst n; simp [h]
  · simp [zero_pow (by assumption : n ≠ 0)]

section Product
variable {M : Type*} [Monoid M]

/-- Ordered product from the zeroth term to the (n−1)-th. -/
def ordered (f : ℕ → M) : ℕ → M
  | 0 => 1
  | n+1 => f 0 * ordered (fun i => f (i+1)) n

theorem ordered_add (f : ℕ → M) (m n : ℕ) :
    ordered f (m+n) = ordered f m * ordered (fun i => f (i+m)) n := by
  induction m generalizing f with
  | zero => simp [ordered]
  | succ m ih =>
    rw [Nat.succ_add, ordered, ih, ordered, mul_assoc]
    rfl

theorem ordered_reflect (f : ℕ → M) (n : ℕ)
    (h : ∀ i j, i+j+1 = 2*n → f i * f j = 1) :
    ordered f (2*n) = 1 := by
  induction n generalizing f with
  | zero => simp [ordered]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, ordered, ordered_add _ (2*n) 1,
      ih _ (fun i j hij => h (i+1) (j+1) (by omega)), one_mul, ordered, ordered, mul_one]
    exact h _ _ (by omega)

end Product

/-- A family of formal series with frequency support controlled degree by degree. -/
def Filtered (L : ℕ) (p : ℝ → PowerSeries A) : Prop :=
  ∀ n, Band L n (fun t => coeff n (p t))

theorem Filtered.mul {p q : ℝ → PowerSeries A} (hp : Filtered L p) (hq : Filtered L q) :
    Filtered L (fun t => p t * q t) := by
  intro n
  simp only [coeff_mul]
  refine Band.sum fun i hi => ?_
  exact (mem_antidiagonal.mp hi) ▸ (hp i.1).mul (hq i.2)

theorem filtered_ordered (p : ℝ → ℕ → PowerSeries A)
    (hf : ∀ i, Filtered L (fun t => p t i)) (m : ℕ) :
    Filtered L (fun t => ordered (p t) m) := by
  induction m generalizing p with
  | zero => exact fun n => Band.const L n (coeff n 1)
  | succ m ih =>
    exact (hf 0).mul (ih (fun t i => p t (i+1)) (fun i => hf (i+1)))

/-- Alternating signs. j=0 gives an inverse factor. -/
def signed (p : PowerSeries A) (j : ℕ) : PowerSeries A :=
  if j % 2 = 0 then invOfUnit p 1 else p

def vertex (p : PowerSeries A) (L : ℕ) (t : ℝ) (j : ℕ) : PowerSeries A :=
  dilate (node L (t+j)) (signed p j)

def polygon (p : PowerSeries A) (L : ℕ) (t : ℝ) : PowerSeries A :=
  ordered (vertex p L t) (2*L)

theorem polygon_filtered (p : PowerSeries A) (L : ℕ) : Filtered L (polygon p L) := by
  apply filtered_ordered
  intro j n
  simp only [vertex, coeff_dilate]
  exact ((node_band L j).pow n).smul_const _

theorem node_reflect (hL : 0 < L) {x y : ℝ} (h : x+y = 2*L) :
    node L x = node L y := by
  have hn : (L : ℝ) ≠ 0 := by positivity
  have he : π*x/(2*L) = π - π*y/(2*L) := by
    rw [show x = 2*L-y by linarith]
    field_simp
  rw [node, node, he, Real.sin_pi_sub]

theorem polygon_half (p : PowerSeries A) (hp : constantCoeff p = 1) (hL : 0 < L) :
    polygon p L (1/2) = 1 := by
  refine ordered_reflect (vertex p L (1/2)) L fun i j hij => ?_
  have ht : (1/2 + (i : ℝ)) + (1/2 + (j : ℝ)) = 2*L := by
    have : (i : ℝ) + (j : ℝ) + 1 = 2*L := by exact_mod_cast hij
    linarith
  rw [vertex, vertex, node_reflect hL ht, ← map_mul]
  by_cases hi : i%2 = 0
  · rw [signed, signed, if_pos hi, if_neg (by omega : j%2 ≠ 0),
      invOfUnit_mul _ _ hp, map_one]
  · rw [signed, signed, if_neg hi, if_pos (by omega : j%2 = 0),
      mul_invOfUnit _ _ hp, map_one]

theorem node_period (hL : 0 < L) (x : ℝ) : node L (x + 2*L) = node L x := by
  have hn : (L : ℝ) ≠ 0 := by positivity
  have he : π*(x+2*L)/(2*L) = π*x/(2*L) + π := by
    field_simp
  rw [node, node, he, Real.sin_add_pi, Complex.ofReal_neg, neg_sq]

theorem vertex_shift (p : PowerSeries A) (L : ℕ) (t : ℝ) (j : ℕ) :
    vertex p L t (j+2) = vertex p L (t+2) j := by
  simp only [vertex, signed, show (j+2)%2 = j%2 by omega, Nat.cast_add, Nat.cast_ofNat]
  rw [show t + (j + 2) = t + 2 + j by ring]

theorem vertex_period (p : PowerSeries A) (hL : 0 < L) (t : ℝ) (j : ℕ) :
    vertex p L t (j+2*L) = vertex p L t j := by
  simp only [vertex, signed, show (j+2*L)%2 = j%2 by omega, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, ← add_assoc, node_period hL]

theorem vertex_const (p : PowerSeries A) (hp : constantCoeff p = 1)
    (L : ℕ) (t : ℝ) (j : ℕ) : constantCoeff (vertex p L t j) = 1 := by
  rw [vertex, constant_dilate, signed]
  split <;> simp [hp]

theorem polygon_rotation (p : PowerSeries A) (hL : 0 < L) (t : ℝ) :
    polygon p L t * ordered (vertex p L t) 2 =
      ordered (vertex p L t) 2 * polygon p L (t+2) := by
  have h := ordered_add (vertex p L t) (2*L) 2
  simp only [vertex_period p hL] at h
  rw [polygon, ← h, Nat.add_comm, ordered_add, polygon]
  simp only [vertex_shift]

omit [Algebra ℂ A] in
/-- If a product begins with a constant term one, rotating its factors does not
change the first possibly nonzero coefficient of its difference from one. -/
theorem leading_equal (p q r : PowerSeries A) (n : ℕ)
    (h : p*r = r*q) (hr : constantCoeff r = 1)
    (hp : ∀ j < n, coeff j p = coeff j 1)
    (hq : ∀ j < n, coeff j q = coeff j 1) : coeff n p = coeff n q := by
  have hl : coeff n ((p-1)*r) = coeff n (p-1) := by
    rw [coeff_mul, sum_eq_single (n,0)]
    · simp [hr]
    · intro i hi hn
      have hlt : i.1 < n := by
        have := mem_antidiagonal.mp hi
        obtain ⟨a,b⟩ := i
        simp at *
        omega
      simp [hp _ hlt]
    · simp
  have hh : coeff n (r*(q-1)) = coeff n (q-1) := by
    rw [coeff_mul, sum_eq_single (0,n)]
    · simp [hr]
    · intro i hi hn
      have hlt : i.2 < n := by
        have := mem_antidiagonal.mp hi
        obtain ⟨a,b⟩ := i
        simp at *
        omega
      simp [hq _ hlt]
    · simp
  have he : (p-1)*r = r*(q-1) := by rw [sub_mul, mul_sub, h, one_mul, mul_one]
  rw [he] at hl
  simpa only [map_sub, sub_left_inj] using hl.symm.trans hh

theorem polygon_coeff (p : PowerSeries A) (hp : constantCoeff p = 1)
    (n : ℕ) (hn : n < L) (t : ℝ) : coeff n (polygon p L t) = coeff n 1 := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    have hL : 0 < L := by omega
    have hper : ∀ x, coeff n (polygon p L (x+2)) = coeff n (polygon p L x) := by
      intro x
      symm
      apply leading_equal _ _ _ _ (polygon_rotation p hL x)
      · simp [ordered, vertex_const p hp]
      · exact fun j hj => ih j hj (hj.trans hn) _
      · exact fun j hj => ih j hj (hj.trans hn) _
    exact ((polygon_filtered p L n).unique hn hper t (1/2)).trans
      (congrArg (coeff n) (polygon_half p hp hL))

/-- Lemma G.2. The 2L−1 factors in increasing order, with odd vertices
carrying R and even vertices carrying its inverse, agree with 1 modulo z^L. -/
theorem polygon_cancellation (p : PowerSeries A) (hp : constantCoeff p = 1)
    (hL : 0 < L) :
    (X : PowerSeries A)^L ∣
      ordered (fun j => dilate (node L (j+1)) (signed p (j+1))) (2*L-1) - 1 := by
  rw [X_pow_dvd_iff]
  intro n hn
  have h := polygon_coeff p hp n hn 0
  rw [polygon, show 2*L = (2*L-1)+1 by omega, ordered] at h
  have hz : vertex p L 0 0 = 1 := by
    rw [vertex, show node L (0+↑(0 : ℕ)) = 0 by simp [node]]
    exact dilate_zero _ (by simp [signed])
  rw [hz, one_mul] at h
  rw [map_sub, sub_eq_zero]
  simpa only [vertex, zero_add, Nat.cast_add, Nat.cast_one] using h

theorem ordered_telescope {M : Type*} [Monoid M] (f : ℕ → M) (c : ℕ → Mˣ) (m : ℕ) :
    ordered (fun j => ↑(c j) * f j * ↑(c (j+1))⁻¹) m =
      ↑(c 0) * ordered f m * ↑(c m)⁻¹ := by
  induction m generalizing f c with
  | zero => simp [ordered]
  | succ m ih =>
    rw [ordered, ordered, ih (fun j => f (j+1)) (fun j => c (j+1))]
    simp [mul_assoc]

theorem dilate_C (c : ℂ) (u : A) : dilate c (C u) = C u := by
  ext n
  rw [coeff_dilate, coeff_C]
  split
  · subst n; simp
  · simp

omit [Algebra ℂ A] in
theorem normalized_inverse (q : PowerSeries A) (u : Aˣ) (hq : constantCoeff q = u) :
    invOfUnit (q * C (↑u⁻¹ : A)) 1 = C (↑u : A) * invOfUnit q u := by
  have hh : constantCoeff (q * C (↑u⁻¹ : A)) = (↑(1 : Aˣ) : A) := by simp [hq]
  have hr : q * C (↑u⁻¹ : A) * (C (↑u : A) * invOfUnit q u) = 1 := by
    rw [mul_assoc, ← mul_assoc (C _), ← map_mul, Units.inv_mul, map_one, one_mul,
      mul_invOfUnit _ _ hq]
  exact left_inv_eq_right_inv (invOfUnit_mul _ _ hh) hr

/-- An unnormalized polynomial Q can be used directly in the signed word. -/
def extrapolate (q : PowerSeries A) (u : Aˣ) (L : ℕ) : PowerSeries A :=
  ordered (fun j => dilate (node L (j+1)) (if (j+1)%2 = 0 then invOfUnit q u else q))
    (2*L-1)

theorem normalized_product (q : PowerSeries A) (u : Aˣ) (hq : constantCoeff q = u)
    (hL : 0 < L) :
    ordered (fun j => dilate (node L (j+1)) (signed (q*C (↑u⁻¹ : A)) (j+1))) (2*L-1) =
      extrapolate q u L * C (↑u⁻¹ : A) := by
  let c : ℕ → (PowerSeries A)ˣ :=
    fun j => if (j+1)%2 = 0 then Units.map C.toMonoidHom u else 1
  let f : ℕ → PowerSeries A :=
    fun j => dilate (node L (j+1)) (if (j+1)%2 = 0 then invOfUnit q u else q)
  have he : (fun j : ℕ => dilate (node L (j+1)) (signed (q*C (↑u⁻¹ : A)) (j+1))) =
      (fun j => ↑(c j) * f j * ↑(c (j+1))⁻¹) := by
    funext j
    by_cases hj : (j+1)%2 = 0
    · simp [c, f, signed, hj, show (j+1+1)%2 ≠ 0 by omega, normalized_inverse q u hq,
        dilate_C]
    · simp [c, f, signed, hj, show (j+1+1)%2 = 0 by omega, dilate_C]
  rw [he, ordered_telescope]
  have hm : (2*L-1+1)%2 = 0 := by omega
  simp [c, hm, f, extrapolate]

/-- The formal matching step in Theorem G.1. Q(0) is an arbitrary unit. -/
theorem extrapolate_matches (q : PowerSeries A) (u : Aˣ) (hq : constantCoeff q = u)
    (hL : 0 < L) : (X : PowerSeries A)^L ∣ extrapolate q u L - C (↑u : A) := by
  have hp : constantCoeff (q * C (↑u⁻¹ : A)) = 1 := by simp [hq]
  have h := polygon_cancellation _ hp hL
  rw [normalized_product q u hq hL] at h
  have h' := dvd_mul_of_dvd_left h (C (↑u : A))
  rw [sub_mul, one_mul, mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one] at h'
  exact h'

section Schedule

/-- The real scale attached to the j-th vertex. -/
def scale (L j : ℕ) (z : ℝ) : ℝ := z * Real.sin (π*j/(2*L))^2

theorem scale_node (L j : ℕ) (z : ℝ) : (scale L j z : ℂ) = z * node L j := by
  simp [scale, node]

theorem node_lower_half (hL : 0 < L) {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ L) :
    1 / L ≤ Real.sin (π*x/(2*L)) := by
  have h : (0:ℝ) < L := by exact_mod_cast hL
  have h1 := Real.le_sin_mul (x := x / L) (by positivity) ((div_le_one h).mpr hx')
  rw [show π / 2 * (x/L) = π*x/(2*L) by ring] at h1
  exact (div_le_div_of_nonneg_right hx h.le).trans h1

theorem scale_bounds {j : ℕ} {z : ℝ} (hz : 0 < z) (hj : 0 < j) (hj' : j < 2*L) :
    z / L^2 ≤ scale L j z ∧ scale L j z ≤ z := by
  have hL : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hjr : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hjr' : (j:ℝ)+1 ≤ 2*L := by exact_mod_cast (show j+1 ≤ 2*L by omega)
  have hs : 1 / L ≤ Real.sin (π*j/(2*L)) := by
    by_cases he : (j : ℝ) ≤ L
    · exact node_lower_half (by omega) hjr he
    have ha := node_lower_half (L := L) (by omega) (x := 2*L-j) (by linarith) (by linarith)
    rw [show π*(2*L-j)/(2*L) = π-π*j/(2*L) by field_simp, Real.sin_pi_sub] at ha
    exact ha
  constructor
  · rw [scale, show z / (L : ℝ)^2 = z * (1/L)^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) hz.le
  · apply mul_le_of_le_one_right hz.le
    exact Real.sin_sq_le_one _

/-- Algorithm G.1, line 1. -/
def steps (L k : ℕ) (z : ℝ) : ℕ := ⌈2 * ((L:ℝ)^2/z)^(k+1)⌉₊

/-- The initial grid point lies before the support of the seed, uniformly in ν. -/
theorem grid_starts {j : ℕ} {z ν : ℝ} (hz : 0 < z) (hν : 0 ≤ ν)
    (hj : 0 < j) (hj' : j < 2*L) (k : ℕ) {e : ℝ} (he : e ≤ 1) :
    e - steps L k z * scale L j z ^ k * (1/(1+ν) + scale L j z) ≤ -1 := by
  have hL : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hs := (scale_bounds hz hj hj').1
  have hp : 0 < scale L j z := lt_of_lt_of_le (by positivity) hs
  have hstep : 2 ≤ (steps L k z : ℝ) * scale L j z ^ k * (1/(1+ν) + scale L j z) := by
    calc
      (2:ℝ) = (2 * ((L:ℝ)^2/z)^(k+1)) * (z/L^2)^(k+1) := by
        rw [mul_assoc, ← mul_pow]
        field_simp
        simp
      _ ≤ (steps L k z : ℝ) * scale L j z ^ (k+1) :=
        mul_le_mul (Nat.le_ceil _) (pow_le_pow_left₀ (by positivity) hs (k+1))
          (by positivity) (by positivity)
      _ ≤ _ := by
        rw [pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  linarith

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
    charge f (reverseWord v) = charge f v := by
  simp [charge, reverseWord, Function.comp_def]

theorem charge_append (f : ℝ → ℝ) (v w : Word ι) :
    charge f (v ++ w) = charge f v + charge f w := by simp [charge]

theorem charge_flatMap (f : ℝ → ℝ) (g : ℕ → Word ι) {C : ℝ}
    (n : ℕ) (h : ∀ j < n, charge f (g j) ≤ C) :
    charge f ((List.range n).flatMap g) ≤ n*C := by
  induction n with
  | zero => simp [charge]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, charge_append, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

/-- Only sampled times and amplitudes have to obey the seed cost bound. -/
def SeedBound (f : ℝ → ℝ) (S : ℝ → ℝ → ℝ → ℝ → Word ι) (C : ℝ) : Prop :=
  ∀ t θ x w, -1 ≤ t → t ≤ 1 → 0 ≤ x → x ≤ 2 → 0 ≤ w → w ≤ 1 →
    charge f (S t θ x w) ≤ C

theorem charge_grid (f : ℝ → ℝ) (S : ℝ → ℝ → ℝ → ℝ → Word ι)
    {C : ℝ} (hc : SeedBound f S C)
    (J k : ℕ) {ν e w : ℝ} (hν : 0 ≤ ν) (he : e ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    charge f (gridWord S J k ν e w) ≤ J*C := by
  have h₀ : 0 ≤ 1/(1+ν)+w := by positivity
  have h₁ : 1/(1+ν)+w ≤ 2 := by
    have : 1/(1+ν) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  dsimp only [gridWord]
  apply charge_flatMap
  intro j _
  refine hc _ _ _ _ (le_max_left _ _) ?_ h₀ h₁ hw hw'
  have hj : 0 ≤ ((j : ℝ) + 1) * w^k * (1/(1+ν)+w) := by positivity
  exact max_le (by norm_num) ((sub_le_self e hj).trans he)

theorem charge_schedule (f : ℝ → ℝ) (S : ℝ → ℝ → ℝ → ℝ → Word ι)
    {C : ℝ} (hc : SeedBound f S C)
    (L k : ℕ) {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 < z) (hz' : z ≤ 1) :
    charge f (pulseWord S L k ν z) ≤ ((2*L-1 : ℕ) : ℝ) * (2 * (steps L k z * C)) := by
  unfold pulseWord
  apply charge_flatMap
  intro j hj
  dsimp
  have hs := scale_bounds (L := L) (j := j+1) hz (by omega) (by omega)
  have hw : 0 ≤ scale L (j+1) z := le_trans (by positivity) hs.1
  have hw' := hs.2.trans hz'
  have h : charge f (ratioWord S (steps L k z) k ν (scale L (j+1) z)) ≤
      2 * (steps L k z * C) := by
    rw [ratioWord, charge_append, charge_reverse, two_mul]
    exact add_le_add (charge_grid f S hc _ _ hν le_rfl hw hw')
      (charge_grid f S hc _ _ hν zero_le_one hw hw')
  split
  · rw [charge_reverse]; exact h
  · exact h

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
    run U (u ++ v) = run U u * run U v := by simp [run]

theorem run_reverse {M : Type*} [Group M] (U : ι → ℝ → M)
    (h : ∀ i t, U i (-t) = (U i t)⁻¹) (v : Word ι) : run U (reverseWord v) = (run U v)⁻¹ := by
  induction v with
  | nil => simp [run, reverseWord]
  | cons p v ih =>
    rw [show reverseWord (p :: v) = reverseWord v ++ [(p.1,-p.2)] by simp [reverseWord],
      run_append, ih]
    simp [run, h]

theorem run_compile {M : Type*} [Group M] (U : ι → ℝ → M)
    (h : ∀ i t, U i (-t) = (U i t)⁻¹) (p q : Tree ι) (c w : ℝ) :
    run U (compile (.fork p q) c w) =
      run U (compile p c w) * run U (compile q 1 w) *
        (run U (compile p c w))⁻¹ * (run U (compile q 1 w))⁻¹ := by
  simp only [compile, run_append, run_reverse U h]

theorem charge_compile (f : ℝ → ℝ) (p q : Tree ι) (c w : ℝ) :
    charge f (compile (.fork p q) c w) =
      2 * (charge f (compile p c w) + charge f (compile q 1 w)) := by
  simp only [compile, charge_append, charge_reverse]
  ring

/-- Count of compiled pulses, including the two inverse words at every bracket. -/
def count : Tree ι → ℕ
  | .letter _ => 1
  | .fork p q => 2 * (count p + count q)

theorem compile_count (p : Tree ι) (c w : ℝ) :
    (compile p c w).length = count p := by
  induction p generalizing c with
  | letter => simp [compile, count]
  | fork p q ih₁ ih₂ =>
    simp only [compile, count, List.length_append, reverseWord, List.length_map, List.length_reverse,
      ih₁, ih₂]
    omega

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
    p.act x b = bracket (p.value x) b := by
  induction p generalizing b with
  | letter => rfl
  | bracket p q ih₁ ih₂ =>
    simp only [LieForm.act, LieForm.value, ih₁, ih₂, bracket]
    noncomm_ring
  | plus p q ih₁ ih₂ =>
    simp only [LieForm.act, LieForm.value, ih₁, ih₂, bracket]
    noncomm_ring
  | scaleBy c p ih =>
    simp only [LieForm.act, LieForm.value, ih, bracket, smul_sub, smul_mul_assoc, mul_smul_comm]

/-- The homogeneous Dynkin identity used in the proof of G.4. -/
theorem dynkin (x : ι → A) (p : LieForm ι n) :
    p.rightNest x = (n : ℂ) • p.value x := by
  induction p with
  | letter => simp [LieForm.rightNest, LieForm.value]
  | @bracket m n p q ih₁ ih₂ =>
    simp only [LieForm.rightNest, adjoint_action, ih₁, ih₂, LieForm.value, bracket, Nat.cast_add,
      smul_mul_assoc, mul_smul_comm, add_smul, smul_sub]
    abel
  | plus p q ih₁ ih₂ =>
    simp only [LieForm.rightNest, ih₁, ih₂, LieForm.value, smul_add]
  | scaleBy c p ih =>
    simp only [LieForm.rightNest, ih, LieForm.value]
    exact smul_comm ..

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
    neumann T a L = a + T (neumann T a L) := by
  have h : ∀ i, F i ((⇑T)^[i] a) := by
    intro i
    induction i with
    | zero => exact ha
    | succ i ih => rw [Function.iterate_succ_apply']; exact hT i _ ih
  have hn := hcut _ (h (L+1))
  calc
    neumann T a L = ∑ i ∈ range (L+1+1), (⇑T)^[i] a := by
      rw [sum_range_succ, hn, add_zero, neumann]
    _ = a + T (neumann T a L) := by
      rw [sum_range_succ', neumann, map_sum, add_comm]
      simp only [Function.iterate_zero_apply, Function.iterate_succ_apply']

/-- The group commutator identity used to compile a bracket by four words. -/
theorem bracket_seed {R : Type*} [Ring R] (p q : Rˣ) :
    (↑p : R) * ↑q * ↑p⁻¹ * ↑q⁻¹ - 1 =
      ((↑p - 1 : R) * (↑q - 1) - (↑q - 1) * (↑p - 1)) * ↑p⁻¹ * ↑q⁻¹ := by
  have h : (↑p - 1 : R) * (↑q - 1) - (↑q - 1) * (↑p - 1) =
      (↑p : R) * ↑q - ↑q * ↑p := by noncomm_ring
  rw [h, sub_mul, sub_mul, mul_assoc (↑q : R), Units.mul_inv, mul_one, Units.mul_inv]

/-- Central powers divide the product with additive order, without assuming
commutativity of the coefficients. -/
theorem order_mul {R : Type*} [Ring R] {p q : PowerSeries R} {m n : ℕ}
    (hp : X^m ∣ p) (hq : X^n ∣ q) : X^(m+n) ∣ p*q := by
  obtain ⟨p, rfl⟩ := hp
  obtain ⟨q, rfl⟩ := hq
  refine ⟨p*q, ?_⟩
  rw [pow_add, mul_assoc, ← mul_assoc p, ← PowerSeries.X_pow_mul]
  simp only [mul_assoc]

theorem order_bracket {R : Type*} [Ring R] (p q : (PowerSeries R)ˣ) {m n : ℕ}
    (hp : X^m ∣ (↑p : PowerSeries R) - 1) (hq : X^n ∣ (↑q : PowerSeries R) - 1) :
    X^(m+n) ∣ (↑p : PowerSeries R) * (↑q : PowerSeries R) *
      (↑p⁻¹ : PowerSeries R) * (↑q⁻¹ : PowerSeries R) - 1 := by
  rw [bracket_seed]
  have h := order_mul hq hp
  rw [Nat.add_comm] at h
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_sub (order_mul hp hq) h) _) _

/-- Multiplying two words of the same order preserves the order. -/
theorem order_product {R : Type*} [Ring R] {p q : PowerSeries R} {m : ℕ}
    (hp : X^m ∣ p-1) (hq : X^m ∣ q-1) : X^m ∣ p*q-1 := by
  rw [show p*q-1 = (p-1)*q + (q-1) by noncomm_ring]
  exact dvd_add (dvd_mul_of_dvd_left hp _) hq

/-- The time-ordered defect identity for line 8 of Algorithm G.1. -/
theorem defect_identity {R : Type*} [Ring R] (S E : ℕ → R) (J : ℕ) :
    E 0 - ordered S J * E J =
      ∑ i ∈ range J, ordered S i * (E i - S i * E (i+1)) := by
  induction J with
  | zero => simp [ordered]
  | succ J ih =>
    rw [sum_range_succ, ← ih, ordered_add S J 1, ordered, ordered, mul_one, zero_add]
    noncomm_ring

variable {R : Type*} [NormedRing R]

/-- A uniform local error δ and bounded partial products M yield the
grid-endpoint error bound JMδ. No commutativity or isometry is required. -/
theorem grid_defect (S E : ℕ → R) (J : ℕ) {M δ : ℝ}
    (hM : 0 ≤ M) (h0 : E J = 1)
    (hS : ∀ i < J, ‖ordered S i‖ ≤ M)
    (hE : ∀ i < J, ‖E i - S i * E (i+1)‖ ≤ δ) :
    ‖E 0 - ordered S J‖ ≤ J * (M*δ) := by
  have h := defect_identity S E J
  rw [h0, mul_one] at h
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ i ∈ range J, ‖ordered S i * (E i - S i * E (i+1))‖ ≤ M*δ := by
    intro i hi
    exact (norm_mul_le _ _).trans (mul_le_mul (hS i (mem_range.mp hi))
      (hE i (mem_range.mp hi)) (norm_nonneg _) hM)
  simpa using Finset.sum_le_sum hb

/-- Endpoint quotients: both endpoint errors enter with explicit constants. -/
theorem ratio_defect (a b c d bi di : R) (hb : b*bi = 1) (hd : di*d = 1) :
    ‖a*bi-c*di‖ ≤ (‖a-c‖ + ‖c*di‖ * ‖d-b‖) * ‖bi‖ := by
  have h : a*bi-c*di = ((a-c) + c*di*(d-b))*bi := by
    rw [mul_sub, mul_assoc c di d, hd, mul_one, add_mul, sub_mul, sub_mul,
      mul_assoc (c*di) b bi, hb, mul_one]
    abel
  rw [h]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))) (norm_nonneg _))

/-- The final loss in the grid estimate is at most four powers of w. -/
theorem grid_power {w z xh : ℝ} (hL : 4 ≤ L) (hw : 0 < w)
    (hwz : w ≤ z) (hz : z ≤ 1) (hx : w^4 ≤ xh) :
    w^(2*L)/xh ≤ z^L := by
  have hx' : 0 < xh := lt_of_lt_of_le (by positivity) hx
  rw [div_le_iff₀ hx']
  calc
    w^(2*L) ≤ w^(L+4) := pow_le_pow_of_le_one hw.le (hwz.trans hz) (by omega)
    _ = w^L * w^4 := pow_add _ _ _
    _ ≤ z^L * xh := mul_le_mul (pow_le_pow_left₀ hw.le hwz L) hx (by positivity)
      (pow_nonneg (hw.le.trans hwz) _)

/-- Control of the inverse from the perturbation radius. -/
theorem inverse_stable (u v ui vi : R) (hu : ui*u = 1) (hv : v*vi = 1)
    (hui : ‖ui‖ ≤ 2) (he : ‖u-v‖ ≤ 1/4) : ‖vi‖ ≤ 4 := by
  have hi : vi = ui + ui*(u-v)*vi := by
    rw [mul_sub, hu, sub_mul, one_mul, mul_assoc ui v vi, hv, mul_one]
    abel
  have hb : ‖ui*(u-v)‖ ≤ 2*(1/4:ℝ) :=
    (norm_mul_le _ _).trans (mul_le_mul hui he (norm_nonneg _) (by norm_num))
  have h : ‖vi‖ ≤ 2 + 2*(1/4:ℝ)*‖vi‖ := by
    calc
      _ = ‖ui + ui*(u-v)*vi‖ := congrArg norm hi
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hui ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg vi))))
  linarith

/-- Loss in the right logarithmic derivative in the truncated normed algebra.
D is the degree operator, bounded in norm by L. -/
theorem logarithmic_defect (D : R →+ R) (hD : ∀ x, ‖D x‖ ≤ L * ‖x‖)
    (u v ui vi : R) (hu : ui*u = 1) (hv : v*vi = 1) (hu' : ‖u‖ ≤ 2)
    (hui : ‖ui‖ ≤ 2) (he : ‖v-u‖ ≤ 1/4) :
    ‖D v * vi - D u * ui‖ ≤ (20:ℝ) * L * ‖v-u‖ := by
  have hvi := inverse_stable u v ui vi hu hv hui (by rwa [norm_sub_rev])
  have hdu : ‖D u * ui‖ ≤ (L:ℝ) * 2 * (2:ℝ) :=
    (norm_mul_le _ _).trans (mul_le_mul
      ((hD u).trans (mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg L)))
      hui (norm_nonneg _) (by positivity))
  refine (ratio_defect (D v) v (D u) u vi ui hv hu).trans ?_
  rw [← map_sub, norm_sub_rev u v]
  calc
    _ ≤ (L * ‖v-u‖ + (L:ℝ) * 2 * 2 * ‖v-u‖) * 4 :=
      mul_le_mul (add_le_add (hD _)
        (mul_le_mul_of_nonneg_right hdu (norm_nonneg _))) hvi (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Formal matching bounds the error of each finite evaluation by the
weighted coefficient norm times the extrapolation factor. -/
theorem weighted_tail {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    (q : PowerSeries E) (hq : X^L ∣ q)
    {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : ‖z‖ ≤ ρ) (I : Finset ℕ) :
    ‖∑ j ∈ I, z^j • coeff j q‖ ≤ (‖z‖ / ρ)^L * ∑ j ∈ I, ρ^j * ‖coeff j q‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j < L
  · simp [X_pow_dvd_iff.mp hq j hj]
  rw [norm_smul, norm_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖z‖^j = (‖z‖/ρ)^j * ρ^j := by rw [← mul_pow, div_mul_cancel₀ _ hρ.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by positivity) ((div_le_one hρ).mpr hz) (le_of_not_gt hj))
      (by positivity)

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
    ‖F s - F 0‖ ≤ (M * (W * ∑ i ∈ range L, c i) + δ) * |s| := by
  let I := Set.Icc (-|s|) |s|
  let G := fun t : ℝ => (∑ i ∈ range L, t^i • D i t) + R t
  have hf : ∀ t ∈ I, HasDerivWithinAt F (G t) I t :=
    fun t ht => (hF t (abs_le.mpr ht)).hasDerivWithinAt
  have hg : ∀ t ∈ I, ‖G t‖ ≤ M * (W * ∑ i ∈ range L, c i) + δ := by
    intro t ht
    have ht' : |t| ≤ |s| := abs_le.mpr ht
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_) (hR t ht'))
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    calc
      |t|^i * ‖D i t‖ ≤ |t|^i * (M^(i+1) * (W * c i)) :=
        mul_le_mul_of_nonneg_left (hD t ht' i (mem_range.mp hi)) (by positivity)
      _ = (|t| * M)^i * (M*(W*c i)) := by rw [mul_pow, pow_succ]; ring
      _ ≤ M*(W*c i) := by
        have htm := (mul_le_mul_of_nonneg_right ht' hM).trans hs
        exact mul_le_of_le_one_left (mul_nonneg hM (mul_nonneg hW (hc _ (mem_range.mp hi))))
          (pow_le_one₀ (by positivity) htm)
  have h0 : (0:ℝ) ∈ I := abs_le.mp (by simp)
  have hs' : s ∈ I := abs_le.mp le_rfl
  simpa [Real.norm_eq_abs] using
    (convex_Icc (-|s|) |s|).norm_image_sub_le_of_norm_hasDerivWithin_le hf hg h0 hs'

/-- Explicit finite-L version of the final exponential estimate. One can take
r=L⁻², M to dominate all per-generator losses, W=e^(O(L)), and K to absorb
the fixed constant in the differentiated weighted coefficient bound. -/
theorem exponential_error {M W δ s r K A₀ Z c : ℝ}
    (hL : 1 ≤ L) (hM : 0 ≤ M) (hW : 0 ≤ W) (hK : 0 ≤ K)
    (hs : |s| * M ≤ r) (hr : r * L ≤ 1)
    (hc : c ≤ K * L * r^L)
    (hδ : δ ≤ W * M * (|s| * M)^L)
    (hZ : W*(K+1) ≤ Real.exp (Z*L)) (hA : r ≤ Real.exp (-A₀-Z)) :
    (M*(W*c)+δ)*|s| ≤ Real.exp (-A₀*L) := by
  have hr0 : 0 ≤ r := (mul_nonneg (abs_nonneg s) hM).trans hs
  have hrs : r ≤ 1 := le_trans (le_mul_of_one_le_right hr0
    (by exact_mod_cast hL : (1:ℝ) ≤ L)) hr
  calc
    _ ≤ (M*(W*(K*L*r^L)) + W*M*r^L)*|s| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg s)
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hW) hM)
        (hδ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs L)
          (by positivity)))
    _ = W*(K*(|s| * M*L)+|s| * M)*r^L := by ring
    _ ≤ W*(K+1)*r^L := by
      have h₁ := (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg L)).trans hr
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_right hK h₁)
        (hs.trans hrs)) hW
    _ ≤ Real.exp (Z*L) * Real.exp (-A₀-Z)^L :=
      mul_le_mul hZ (pow_le_pow_left₀ hr0 hA _) (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

end Transfer

end FourierSchur.Pulse

end
end

-- Free Words
section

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

theorem mass_nonneg (f : Poly ι) : 0 ≤ mass f := by
  exact sum_nonneg (fun _ _ => norm_nonneg _)

@[simp]
theorem mass_zero : mass (0 : Poly ι) = 0 := by
  simp [mass]

theorem mass_eq_sum (f : Poly ι) {s : Finset (FreeMonoid ι)} (h : f.coeff.support ⊆ s) :
    mass f = ∑ w ∈ s, ‖f.coeff w‖ := by
  refine sum_subset h (fun w _ hw => ?_)
  rw [Finsupp.notMem_support_iff.mp hw, norm_zero]

@[simp]
theorem mass_eq_zero (f : Poly ι) : mass f = 0 ↔ f = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact mass_zero⟩
  apply MonoidAlgebra.coeff_eq_zero.mp
  ext w
  by_contra hw
  have hm : w ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hw
  have hle : ‖f.coeff w‖ ≤ mass f := single_le_sum (fun _ _ => norm_nonneg _) hm
  exact (norm_pos_iff.mpr hw).not_ge (hle.trans h.le)

@[simp]
theorem mass_single (w : FreeMonoid ι) (z : ℂ) :
    mass (MonoidAlgebra.single w z) = ‖z‖ := by
  change (Finsupp.single w z).sum (fun _ z => ‖z‖) = ‖z‖
  exact Finsupp.sum_single_index (norm_zero)

@[simp]
theorem mass_one : mass (1 : Poly ι) = 1 := by
  rw [MonoidAlgebra.one_def, mass_single, norm_one]

@[simp]
theorem mass_letter (i : ι) : mass (letter i) = 1 := by
  rw [letter, mass_single, norm_one]

theorem mass_add (f g : Poly ι) : mass (f + g) ≤ mass f + mass g := by
  classical
  let s := f.coeff.support ∪ g.coeff.support
  have hf : f.coeff.support ⊆ s := subset_union_left
  have hg : g.coeff.support ⊆ s := subset_union_right
  have ht : (f+g).coeff.support ⊆ s := Finsupp.support_add
  rw [mass_eq_sum _ hf, mass_eq_sum _ hg, mass_eq_sum _ ht, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => norm_add_le _ _

theorem mass_smul (z : ℂ) (f : Poly ι) : mass (z • f) = ‖z‖ * mass f := by
  have h : (z • f).coeff.support ⊆ f.coeff.support := by
    intro w
    contrapose!
    simp only [Finsupp.notMem_support_iff, MonoidAlgebra.coeff_smul_apply]
    intro hw
    rw [hw, smul_zero]
  rw [mass_eq_sum _ h, mass, Finset.mul_sum]
  exact sum_congr rfl (fun _ _ => norm_mul _ _)

@[simp]
theorem mass_neg (f : Poly ι) : mass (-f) = mass f := by
  simpa using mass_smul (-1) f

theorem mass_nsmul (n : ℕ) (f : Poly ι) : mass (n • f) = n * mass f := by
  rw [← Nat.cast_smul_eq_nsmul ℂ, mass_smul, Complex.norm_natCast]

theorem mass_sum {α : Type*} (s : Finset α) (f : α → Poly ι) :
    mass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (mass_add _ _).trans (add_le_add le_rfl ih)

theorem mass_mul (f g : Poly ι) : mass (f * g) ≤ mass f * mass g := by
  rw [MonoidAlgebra.mul_def]
  simp only [Finsupp.sum]
  refine (mass_sum _ _).trans ?_
  rw [mass, Finset.sum_mul]
  refine sum_le_sum fun w _ => (mass_sum _ _).trans ?_
  rw [mass, Finset.mul_sum]
  simp only [mass_single, norm_mul, le_refl]

variable {L : ℕ} {ρ : ℝ}

/-- Summing triangular Cauchy products up to L only drops nonnegative
terms from the full square. This does not require commutative coefficients. -/
theorem triangle_sum (L : ℕ) (f g : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    ∑ n ∈ range (L+1), ∑ p ∈ antidiagonal n, f p.1 * g p.2 ≤
      (∑ i ∈ range (L+1), f i) * ∑ i ∈ range (L+1), g i := by
  let t := range (L+1) ×ˢ range (L+1)
  have hs (n : ℕ) (hn : n ∈ range (L+1)) : antidiagonal n =
      t.filter (fun p : ℕ × ℕ => p.1 + p.2 = n) := by
    ext ⟨i,j⟩
    simp only [mem_antidiagonal, t, mem_filter, mem_product, mem_range] at *
    omega
  calc
    _ = ∑ n ∈ range (L+1), ∑ p ∈ t, if p.1+p.2 = n then f p.1 * g p.2 else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [hs n hn, sum_filter]
    _ ≤ ∑ p ∈ t, f p.1 * g p.2 := by
      rw [sum_comm]
      refine sum_le_sum fun p _ => ?_
      rw [sum_ite_eq]
      split
      · exact le_rfl
      · exact mul_nonneg (hf _) (hg _)
    _ = _ := by
      unfold t
      rw [sum_product' _ _ (fun x y => f x * g y)]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Weighted ℓ¹ mass of the truncation to orders 0 through L, inclusive. -/
def weight (L : ℕ) (ρ : ℝ) (u : Series ι) : ℝ :=
  ∑ n ∈ range (L+1), ρ^n * mass (coeff n u)

theorem weight_nonneg (hρ : 0 ≤ ρ) (u : Series ι) : 0 ≤ weight L ρ u := by
  exact sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg hρ _) (mass_nonneg _))

@[simp]
theorem weight_zero : weight L ρ (0 : Series ι) = 0 := by
  simp [weight]

@[simp]
theorem weight_one : weight L ρ (1 : Series ι) = 1 := by
  rw [weight, sum_range_succ']
  simp [coeff_one]

theorem weight_add (hρ : 0 ≤ ρ) (u v : Series ι) :
    weight L ρ (u+v) ≤ weight L ρ u + weight L ρ v := by
  simp only [weight, ← sum_add_distrib, ← mul_add, map_add]
  exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (mass_add _ _) (pow_nonneg hρ n)

theorem weight_smul (z : ℂ) (u : Series ι) :
    weight L ρ (z • u) = ‖z‖ * weight L ρ u := by
  simp only [weight, coeff_smul, mass_smul, Finset.mul_sum]
  exact sum_congr rfl fun n _ => mul_left_comm _ _ _

@[simp]
theorem weight_neg (u : Series ι) : weight L ρ (-u) = weight L ρ u := by
  simp [weight]

theorem weight_mul (hρ : 0 ≤ ρ) (u v : Series ι) :
    weight L ρ (u*v) ≤ weight L ρ u * weight L ρ v := by
  let F := fun (a : Series ι) n => ρ^n * mass (coeff n a)
  have hF (a : Series ι) (n : ℕ) : 0 ≤ F a n :=
    mul_nonneg (pow_nonneg hρ _) (mass_nonneg _)
  refine le_trans ?_ (triangle_sum L _ _ (hF u) (hF v))
  unfold weight
  refine sum_le_sum fun n _ => ?_
  rw [coeff_mul]
  refine (mul_le_mul_of_nonneg_left (mass_sum _ _) (pow_nonneg hρ n)).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun p hp => ?_
  refine (mul_le_mul_of_nonneg_left (mass_mul _ _) (pow_nonneg hρ n)).trans ?_
  rw [← mem_antidiagonal.mp hp, pow_add]
  exact le_of_eq (mul_mul_mul_comm _ _ _ _)

end FourierSchur.FreeWords

end
end

-- Transfer
section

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
    cutoff xs k = xs.length := by
  exact List.length_filter_eq_length_iff.mpr fun x hx => decide_eq_true (h x hx)

theorem cutoff_cell {xs : List ℕ} (hs : xs.Pairwise (· ≤ ·)) (k j : ℕ)
    (hj : j < xs.length) : j < cutoff xs k ↔ xs[j] ≤ k := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hs
    by_cases hk : a ≤ k
    · have eq : cutoff (a :: xs) k = cutoff xs k + 1 := by simp [cutoff, hk]
      rw [eq]
      cases j with
      | zero => simp [hk]
      | succ j =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
        simpa using ih ht j hj
    · have no : ∀ x ∈ a :: xs, ¬x ≤ k := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hk
        · exact fun h => hk ((ha x hx).trans h)
      have empty : ((a :: xs).filter fun x => decide (x ≤ k)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx => by simp [no x hx]
      have hj' := no _ (List.getElem_mem hj)
      simp [cutoff, empty, hj']

/-- Recover the unique letter whose interval contains cell j. The cardinality
counts the ranks with a right endpoint at or before the zero-based cell. -/
def cellRank (R : ℕ) (gt : ℕ → ℕ) (j : ℕ) : ℕ :=
  ((Finset.range R).filter fun i => gt i ≤ j).card

theorem cellRank_cutoff {xs : List ℕ} {R : ℕ}
    (hs : xs.Pairwise (· ≤ ·)) (hr : ∀ x ∈ xs, x < R)
    {j : ℕ} (hj : j < xs.length) : cellRank R (cutoff xs) j = xs[j] := by
  have hR : xs[j] < R := hr _ (List.getElem_mem hj)
  have eq : ((Finset.range R).filter fun i => cutoff xs i ≤ j) = Finset.range xs[j] := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    have := cutoff_cell hs i j hj
    omega
  rw [cellRank, eq, Finset.card_range]

def decodeRow (R : ℕ) (gt : ℕ → ℕ) : List ℕ :=
  (List.range (gt (R - 1))).map (cellRank R gt)

theorem row_roundtrip {R : ℕ} {xs : List ℕ}
    (hs : xs.Pairwise (· ≤ ·)) (hr : ∀ x ∈ xs, x < R) :
    decodeRow R (cutoff xs) = xs := by
  have hlen : cutoff xs (R - 1) = xs.length :=
    cutoff_terminal fun x hx => Nat.le_sub_one_of_lt (hr x hx)
  unfold decodeRow
  rw [hlen]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [cellRank_cutoff hs hr hj]

def levels {R : ℕ} (t : Fin R → List ℕ) : Fin R → ℕ → ℕ :=
  fun i => cutoff (t i)

def cells {R : ℕ} (gt : Fin R → ℕ → ℕ) : Fin R → List ℕ :=
  fun i => decodeRow R (gt i)

theorem occupied_roundtrip {R : ℕ} (t : Fin R → List ℕ)
    (hs : ∀ i, (t i).Pairwise (· ≤ ·)) (hr : ∀ i x, x ∈ t i → x < R) :
    cells (levels t) = t := by
  funext i
  exact row_roundtrip (hs i) (hr i)

theorem alphabet_join {α : Type} {R : ℕ} (x : Fin R → List α)
    (rank : α → ℕ) (letter : ℕ → α)
    (h : ∀ i a, a ∈ x i → letter (rank a) = a)
    (hs : ∀ i, ((x i).map rank).Pairwise (· ≤ ·))
    (hr : ∀ i a, a ∈ x i → rank a < R) :
    (fun i => (cells (levels (fun k => (x k).map rank)) i).map letter) = x := by
  have H : ∀ i u, u ∈ (x i).map rank → u < R := by
    intro i u hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    exact hr i a ha
  funext i
  rw [occupied_roundtrip _ hs H, List.map_map]
  exact List.map_congr_left (f := letter ∘ rank) (g := id) (fun a ha => h i a ha) |>.trans
    (List.map_id _)

/-- A genuinely finite array of R rows and R levels. -/
def toGrid {R : ℕ} (A : List ℕ) (x : Fin R → List ℕ) : Fin R → Fin R → ℕ :=
  fun i k => cutoff ((x i).map fun a => A.idxOf a) k.val

def fromGrid {R : ℕ} (A : List ℕ) (g : Fin R → Fin R → ℕ) : Fin R → List ℕ :=
  fun i => (decodeRow R (fun k => if h : k < R then g i ⟨k, h⟩ else 0)).map
    (fun k => A[k]?.getD 0)

theorem decode_congr {R : ℕ} (hR : 0 < R) (f g : ℕ → ℕ) (h : ∀ k, k < R → f k = g k) :
    decodeRow R f = decodeRow R g := by
  have hrank : cellRank R f = cellRank R g := by
    funext j
    unfold cellRank
    congr 1
    exact Finset.filter_congr (fun k hk => by rw [h k (Finset.mem_range.mp hk)])
  rw [decodeRow, decodeRow, hrank, h _ (by omega : R - 1 < R)]

theorem alphabet_ranked {A xs : List ℕ} (hA : A.Pairwise (· < ·))
    (hs : xs.Pairwise (· ≤ ·)) (hsub : ∀ a ∈ xs, a ∈ A) :
    (xs.map fun a => A.idxOf a).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  apply hs.imp_of_mem
  intro a b ha hb hab
  by_contra! h
  have ha' := List.idxOf_lt_length_of_mem (hsub a ha)
  have hb' := List.idxOf_lt_length_of_mem (hsub b hb)
  have hh := hA.rel_get_of_lt (a := ⟨A.idxOf b, hb'⟩) (b := ⟨A.idxOf a, ha'⟩) h
  simp only [List.get_eq_getElem, List.getElem_idxOf] at hh
  exact not_lt_of_ge hab hh

/-- Lemma 4.5, lossless conversion with sorted occupied alphabet A.
Column strictness is unnecessary for recovering the cells. -/
theorem grid_roundtrip {R : ℕ} (x : Fin R → List ℕ) (A : List ℕ)
    (hA : A.Pairwise (· < ·)) (hlen : A.length ≤ R)
    (hs : ∀ i, (x i).Pairwise (· ≤ ·)) (hsub : ∀ i a, a ∈ x i → a ∈ A) :
    fromGrid A (toGrid A x) = x := by
  funext i
  have hR : 0 < R := Nat.zero_le i.val |>.trans_lt i.isLt
  have hrows : ∀ j, ((x j).map fun a => A.idxOf a).Pairwise (· ≤ ·) :=
    fun j => alphabet_ranked hA (hs j) (hsub j)
  have hr : ∀ j a, a ∈ x j → A.idxOf a < R := fun j a ha =>
    (List.idxOf_lt_length_of_mem (hsub j a ha)).trans_le hlen
  have hl : ∀ j a, a ∈ x j → A[A.idxOf a]?.getD 0 = a := by
    intro j a ha
    simp [List.getElem?_idxOf (hsub j a ha)]
  unfold fromGrid
  rw [decode_congr hR _ (cutoff ((x i).map fun a => A.idxOf a)) (by
    intro k hk
    simp [hk, toGrid])]
  exact congrFun (alphabet_join x (fun a => A.idxOf a) (fun k => A[k]?.getD 0) hl hrows hr) i

theorem grid_on_image {R : ℕ} (x : Fin R → List ℕ) (A : List ℕ)
    (hA : A.Pairwise (· < ·)) (hlen : A.length ≤ R)
    (hs : ∀ i, (x i).Pairwise (· ≤ ·)) (hsub : ∀ i a, a ∈ x i → a ∈ A) :
    toGrid A (fromGrid A (toGrid A x)) = toGrid A x := by
  rw [grid_roundtrip x A hA hlen hs hsub]

def occupied {R : ℕ} (x : Fin R → List ℕ) : Finset ℕ :=
  Finset.univ.biUnion fun i => (x i).toFinset

def encode {R : ℕ} (x : Fin R → List ℕ) : List ℕ × (Fin R → Fin R → ℕ) :=
  ((occupied x).sort, toGrid (occupied x).sort x)

def decode {R : ℕ} (g : List ℕ × (Fin R → Fin R → ℕ)) : Fin R → List ℕ :=
  fromGrid g.1 g.2

theorem occupied_bound {n d : ℕ} (x : Fin (min n d) → List ℕ)
    (hn : (∑ i, (x i).length) = n) (hd : ∀ i a, a ∈ x i → a < d) :
    (occupied x).card ≤ min n d := by
  apply le_min
  · calc
      _ ≤ ∑ i, (x i).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ i, (x i).length := Finset.sum_le_sum fun i _ => (x i).toFinset_card_le
      _ = n := hn
  · have h : occupied x ⊆ Finset.range d := by
      intro a ha
      obtain ⟨i, _, hmem⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_range.mpr (hd i a (List.mem_toFinset.mp hmem))
    exact (Finset.card_le_card h).trans (Finset.card_range d).le

/-- Exact encoding and decoding of the complete occupied-level GT label,
including the sorted occupied alphabet itself. -/
theorem label_roundtrip {n d : ℕ} (x : Fin (min n d) → List ℕ)
    (hn : (∑ i, (x i).length) = n) (hd : ∀ i a, a ∈ x i → a < d)
    (hs : ∀ i, (x i).Pairwise (· ≤ ·)) :
    decode (encode x) = x ∧ encode (decode (encode x)) = encode x := by
  have h : decode (encode x) = x := by
    refine grid_roundtrip x (occupied x).sort (Finset.sortedLT_sort _).pairwise ?_ hs ?_
    · rw [Finset.length_sort]
      exact occupied_bound x hn hd
    · intro i a ha
      rw [Finset.mem_sort]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr ha⟩
  exact ⟨h, congrArg encode h⟩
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

theorem signAt_sq (u : Fin N) (I : Finset (Fin N)) : signAt u I * signAt u I = 1 := by
  simp [signAt, ← mul_pow]

theorem signAt_compl (u : Fin N) (I : Finset (Fin N)) :
    signAt u I * signAt u Iᶜ = (-1 : ℂ) ^ u.val := by
  have he : (I.filter (· < u)) ∪ (Iᶜ.filter (· < u)) = Finset.Iio u := by
    ext i
    by_cases hi : i ∈ I <;> simp [hi]
  have hd : Disjoint (I.filter (· < u)) (Iᶜ.filter (· < u)) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hi'
    exact Finset.mem_compl.mp (Finset.mem_filter.mp hi').1 (Finset.mem_filter.mp hi).1
  rw [signAt, signAt, ← pow_add, ← Finset.card_union_of_disjoint hd, he, Fin.card_Iio]

theorem signAt_insert {u v : Fin N} {I : Finset (Fin N)} (hv : v ∉ I) :
    signAt u (insert v I) = if v < u then -signAt u I else signAt u I := by
  by_cases h : v < u
  · simp [signAt, Finset.filter_insert, hv, h, pow_succ]
  · simp [signAt, Finset.filter_insert, h]

theorem signAt_erase {u v : Fin N} {I : Finset (Fin N)} (hv : v ∈ I) :
    signAt u (I.erase v) = if v < u then -signAt u I else signAt u I := by
  have h := signAt_insert (u := u) (Finset.notMem_erase v I)
  rw [Finset.insert_erase hv] at h
  by_cases h' : v < u <;> simp [h'] at h ⊢ <;> simp [h]

theorem dual_create (u : Fin N) (f : Test N) : create u (dual f) = dual (remove u f) := by
  funext I
  by_cases hu : u ∈ I
  · simp [create, dual, remove, hu]
  · have h : signAll (insert u I) = (-1 : ℂ) ^ u.val * signAll I := Finset.prod_insert hu
    simp only [create, dual, remove, Finset.mem_compl, hu, if_true, if_false,
      not_false_eq_true, Finset.compl_insert, h, ← signAt_compl u I]
    calc
      _ = (signAt u I * signAt u I) *
          (signAll I * (signAt u Iᶜ * f (Iᶜ.erase u))) := by ring
      _ = _ := by rw [signAt_sq, one_mul]

theorem dual_remove (u : Fin N) (f : Test N) : remove u (dual f) = dual (create u f) := by
  funext I
  by_cases hu : u ∈ I
  · have h : (-1 : ℂ) ^ u.val * signAll (I.erase u) = signAll I :=
      Finset.mul_prod_erase I (fun i => (-1 : ℂ) ^ i.val) hu
    simp only [create, dual, remove, Finset.mem_compl, hu, if_true, if_false,
      not_true_eq_false, Finset.compl_erase, ← h, ← signAt_compl u I]
    symm
    calc
      _ = (signAt u Iᶜ * signAt u Iᶜ) *
          (signAt u I * (signAll (I.erase u) * f (insert u Iᶜ))) := by ring
      _ = _ := by rw [signAt_sq, one_mul]
  · simp [create, dual, remove, hu]

theorem car (u v : Fin N) (f : Test N) (I : Finset (Fin N)) :
    create v (remove u f) I + remove u (create v f) I = if u = v then f I else 0 := by
  by_cases huv : u = v
  · subst v
    by_cases hu : u ∈ I
    · simp [create, remove, hu, signAt_erase hu, Finset.insert_erase hu, ← mul_assoc, signAt_sq]
    · simp [create, remove, hu, signAt_insert hu, Finset.erase_insert hu, ← mul_assoc, signAt_sq]
  by_cases hv : v ∈ I
  · simp [create, remove, huv, Ne.symm huv, hv]
  by_cases hu : u ∈ I
  · have hset : (insert v I).erase u = insert v (I.erase u) := by
      ext x
      by_cases hx : x = v <;> simp [hx, Ne.symm huv]
    rcases lt_or_gt_of_ne huv with h | h
    · simp [create, remove, huv, Ne.symm huv, hv, hu, hset, signAt_insert hv,
        signAt_erase hu, h, not_lt.mpr h.le]
      ring
    · simp [create, remove, huv, Ne.symm huv, hv, hu, hset, signAt_insert hv,
        signAt_erase hu, h, not_lt.mpr h.le]
      ring
  · simp [create, remove, huv, hv, hu]

/-- Exterior complement intertwines E_uv with δ_uv − E_vu (I.1). -/
theorem exterior_intertwining (u v : Fin N) (f : Test N) (I : Finset (Fin N)) :
    unitOp u v (dual f) I = (if u = v then dual f I else 0) - dual (unitOp v u f) I := by
  rw [unitOp, dual_create, dual_remove, eq_sub_iff_add_eq, unitOp, dual, dual, dual, ← mul_add, car]
  split <;> simp
/-- An adjoint cross-block move annihilates the alternating vacuum. -/
theorem empty_annihilates {I : Finset (Fin N)} {u : Fin N} (v : Fin N) (hu : u ∉ I)
    (f : Test N) : unitOp v u f I = 0 := by
  simp [unitOp, remove, hu]

theorem move_apply {I : Finset (Fin N)} {u v : Fin N} (hu : u ∉ I) (hv : v ∈ I)
    (f : Test N) :
    unitOp u v f I = signAt v I * (signAt u (I.erase v) * f (insert u (I.erase v))) := by
  simp [unitOp, remove, create, hu, hv]

/-- Only a matching adjoint undoes a move from an occupied to an empty row.
The two removal/insertion signs then cancel. -/
theorem reverse_move {I : Finset (Fin N)} {u v a b : Fin N}
    (hu : u ∉ I) (ha : a ∉ I) (hv : v ∈ I) (hb : b ∈ I) (f : Test N) :
    unitOp u v (unitOp b a f) I = if a = u ∧ b = v then f I else 0 := by
  rw [move_apply hu hv]
  have hx : u ∉ I.erase v := by simp [hu]
  by_cases he : a = u
  · subst a
    by_cases he' : b = v
    · subst b
      have hnot : v ∉ insert u (I.erase v) := by
        have : v ≠ u := by rintro rfl; contradiction
        simp [this]
      rw [move_apply hnot (Finset.mem_insert_self _ _), Finset.erase_insert hx,
        Finset.insert_erase hv, signAt_insert (u := u) hx, signAt_erase (u := v) hv]
      simp only [lt_self_iff_false, if_false, and_self, if_true]
      rw [← mul_assoc (signAt u (I.erase v)), signAt_sq, one_mul, ← mul_assoc, signAt_sq, one_mul]
    · simp [unitOp, remove, create, Finset.erase_insert hx, hb, he']
  · have hnot : a ∉ insert u (I.erase v) := by simp [he, ha]
    rw [empty_annihilates _ hnot]
    simp [he]

abbrev Config (N r : ℕ) := Fin r → Finset (Fin N)
def copyUnit {r : ℕ} (t : Fin r) (u v : Fin N) (f : Config N r → ℂ) (x : Config N r) : ℂ :=
  unitOp u v (fun J => f (Function.update x t J)) (x t)

theorem reverse_copy {r : ℕ} (s t : Fin r) {I : Finset (Fin N)} {u v a b : Fin N}
    (hu : u ∉ I) (ha : a ∉ I) (hv : v ∈ I) (hb : b ∈ I) (f : Config N r → ℂ) :
    copyUnit s u v (copyUnit t b a f) (fun _ => I) =
      if t = s then (if a = u ∧ b = v then f (fun _ => I) else 0) else 0 := by
  by_cases he : t = s
  · subst t
    simp only [copyUnit, Function.update_self, Function.update_idem,
      reverse_move hu ha hv hb, if_true]
    rw [show Function.update (fun _ : Fin r => I) s I = (fun _ => I) from
      Function.update_eq_self s (fun _ => I)]
  · simp only [copyUnit, Function.update_of_ne he, empty_annihilates b ha, he, if_false]
    rw [move_apply hu hv]
    simp

/-- Expansion of the product of the two collective blocks. There are r²
terms before contraction and r surviving terms when the letters match. -/
theorem vacuum_contraction {r : ℕ} (hr : 0 < r)
    {I : Finset (Fin N)} {u v a b : Fin N}
    (hu : u ∉ I) (ha : a ∉ I) (hv : v ∈ I) (hb : b ∈ I) (f : Config N r → ℂ) :
    (∑ s : Fin r, ∑ t : Fin r, copyUnit s u v (copyUnit t b a f) (fun _ => I)) / (r : ℂ) ^ 2 =
      if a = u ∧ b = v then f (fun _ => I) / r else 0 := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  simp [reverse_copy _ _ hu ha hv hb, nsmul_eq_mul]
  split
  · rw [sq, mul_div_mul_left _ _ hr']
  · simp

/-- A scalar matrix coefficient of the coupling after complementing all r
copies. Each copy contributes the negative data trace on the diagonal. -/
theorem complement_coupling {r : ℕ} (hr : 0 < r) (A C : Fin N → Fin N → ℂ)
    (ng : ℂ) (htr : ∑ u, A u u = ng) :
    -(∑ u, ∑ v, A u v * ((if u = v then (r : ℂ) else 0) - C v u)) / r =
       (∑ u, ∑ v, A u v * C v u) / r - ng := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, ← Finset.sum_mul, htr]
  rw [neg_sub, sub_div, mul_div_cancel_right₀ _ hr']

theorem corrected_phase (t ng x : ℂ) :
    Complex.exp (-Complex.I * t * (x - ng)) =
      Complex.exp (Complex.I * t * ng) * Complex.exp (-Complex.I * t * x) := by
  rw [← Complex.exp_add]
  congr 1
  ring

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
    radius m' w' ≤ radius m w := by
  exact min_le_min (by exact_mod_cast hw) (Real.sqrt_le_sqrt (by exact_mod_cast hm))

theorem weight_large (hp : 2 ≤ p) (hm : 1 ≤ m) (hw : 1 ≤ w) :
    (m : ℝ) ≤ weight p m w := by
  have hu : 1 ≤ radius m w := by
    have h : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact le_min (by exact_mod_cast hw) (by simpa using Real.sqrt_le_sqrt h)
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hu (sub_nonneg.mpr hp))

theorem weight_full (m : ℕ) (hm : 1 ≤ m) (p : ℝ) :
    weight p m m = (m : ℝ) ^ (p / 2) := by
  have h : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hs : Real.sqrt m ≤ (m : ℝ) := Real.sqrt_le_self_iff.mpr (.inr h)
  have hx : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith)
  rw [weight, radius, min_eq_right hs, Real.rpow_div_two_eq_sqrt p (by positivity),
      Real.rpow_sub hx, Real.rpow_two, Real.sq_sqrt (by positivity)]
  exact mul_div_cancel₀ _ (by linarith : (m : ℝ) ≠ 0)

theorem weight_linear (m w : ℕ) : weight 2 m w = m := by simp [weight]

theorem Step.decrease (s : Step m w B) (hm : 1 ≤ m) (i : Fin s.nf) : s.child i < m := by
  have h : (s.child i : ℝ) ≤ (m : ℝ) / 2 :=
    le_trans (Finset.single_le_sum (f := fun k => (s.child k : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)) s.half
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have : (s.child i : ℝ) < m := by linarith
  exact_mod_cast this

theorem Step.children (s : Step m w B) (hp : 2 ≤ p) (hm : 1 ≤ m) :
    ∑ i, weight p (s.child i) (min w (s.child i)) ≤ weight p m w / 2 := by
  have hr : 0 ≤ radius m w := by unfold radius; positivity
  calc
    _ ≤ ∑ i, (s.child i : ℝ) * radius m w ^ (p - 2) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by unfold radius; positivity)
          (radius_mono (s.decrease hm i).le (min_le_left _ _)) (sub_nonneg.mpr hp))
        (Nat.cast_nonneg _)
    _ = (∑ i, (s.child i : ℝ)) * radius m w ^ (p - 2) := (Finset.sum_mul _ _ _).symm
    _ ≤ ((m : ℝ) / 2) * radius m w ^ (p - 2) :=
      mul_le_mul_of_nonneg_right s.half (by positivity)
    _ = _ := by unfold weight; ring

theorem Step.swap_cost (s : Step m w B) (hp : 2 ≤ p) (hB : 0 ≤ B) :
    ∑ j, (s.dim j : ℝ) ^ p ≤ weight p m w * B * B ^ (p - 2) := by
  have hr : 0 ≤ radius m w := by unfold radius; positivity
  calc
    _ ≤ ∑ j, (s.dim j : ℝ) ^ 2 * (radius m w * B) ^ (p - 2) := by
      apply Finset.sum_le_sum
      intro j _
      have h : (2 : ℝ) ≤ s.dim j := by exact_mod_cast s.dimLarge j
      have hx : (0 : ℝ) < s.dim j := by linarith
      have eq : (s.dim j : ℝ) ^ p = (s.dim j : ℝ) ^ 2 * (s.dim j : ℝ) ^ (p - 2) := by
        rw [← Real.rpow_two, ← Real.rpow_add hx, show 2 + (p - 2) = p by ring]
      rw [eq]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hx.le (s.cap j) (sub_nonneg.mpr hp)) (by positivity)
    _ = (∑ j, (s.dim j : ℝ) ^ 2) * (radius m w * B) ^ (p - 2) := (Finset.sum_mul _ _ _).symm
    _ ≤ ((m : ℝ) * B) * (radius m w * B) ^ (p - 2) :=
      mul_le_mul_of_nonneg_right s.budget (by positivity)
    _ = _ := by rw [Real.mul_rpow hr hB, weight]; ring

theorem Step.swap_error (s : Step m w B) (hδ : 0 ≤ δ) :
    (∑ _j : Fin s.ns, δ) ≤ (m : ℝ) * B * δ := by
  calc
    _ ≤ ∑ j, (s.dim j : ℝ) ^ 2 * δ := by
      apply Finset.sum_le_sum
      intro j _
      have h : (2 : ℝ) ≤ s.dim j := by exact_mod_cast s.dimLarge j
      exact le_mul_of_one_le_left hδ (by nlinarith)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right s.budget hδ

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
    F m w (2 * weight p m w * factor p B S) (4 * m * η) := by
  induction m using Nat.strong_induction_on generalizing w with
  | h m ih =>
    obtain ⟨s, hs⟩ := reduce m w hm hmn hw hwm
    have hk : 0 ≤ factor p B S := by unfold factor; positivity
    apply monoF (hs (fun i => 2 * weight p (s.child i) (min w (s.child i)) * factor p B S)
        (fun i => 4 * (s.child i : ℝ) * η) (fun j => (s.dim j : ℝ) ^ p * S)
        (fun i => ih _ (s.decrease hm i) (s.childPos i) ((s.decrease hm i).le.trans hmn)
          (le_min hw (s.childPos i)) (min_le_right _ _)) (fun j => swap _ (s.dimLarge j)))
    · rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      calc
        _ ≤ weight p m w * B + weight p m w * B * B ^ (p - 2) * S +
            2 * (weight p m w / 2) * factor p B S :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right (weight_large hp hm hw) hB)
            (mul_le_mul_of_nonneg_right (s.swap_cost hp hB) hS))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (s.children hp hm) (by norm_num)) hk)
        _ = _ := by unfold factor; ring
    · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hsδ : (∑ _j : Fin s.ns, δ) ≤ η := by
        apply (s.swap_error hδ).trans
        apply le_trans _ he
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) hB) hδ
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      calc
        _ ≤ η + η + 4 * ((m : ℝ) / 2) * η :=
          add_le_add (add_le_add le_rfl hsδ)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s.half (by norm_num)) hη)
        _ ≤ _ := by nlinarith

/-- Cost factor remains a power of the common logarithm. -/
theorem factor_polylog {L C D : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hp : 2 ≤ p) :
    factor p (L ^ C) (L ^ D) ≤ 2 * L ^ (C * (p - 1) + D) := by
  have hL' : 0 < L := by linarith
  have h : C ≤ C * (p - 1) + D := by nlinarith
  have he : L ^ C * (L ^ C) ^ (p - 2) * L ^ D = L ^ (C * (p - 1) + D) := by
    rw [← Real.rpow_mul hL'.le, ← Real.rpow_add hL', ← Real.rpow_add hL']
    congr 1
    ring
  unfold factor
  rw [he, two_mul]
  exact add_le_add_left (Real.rpow_le_rpow_of_exponent_le hL h) _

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
    Sch n d (2 * weight p n d * factor p B S + n * T + n * b * U) ε := by
  have h : ∀ u, 1 ≤ u → u ≤ n →
      F n u (2 * weight p n u * factor p B S) (ε / 3) :=
    fun u hu hu' => monoF (direct_transfer hp hB hS hδ hη he monoF reduce swap hn le_rfl hu hu')
      le_rfl he'
  refine ⟨?_, h w hw hwn, transpose _ _ (h w hw hwn), ?_⟩
  · rw [← weight_full n hn p]
    exact h n hn le_rfl
  · have haux : weight p n (min d n) = weight p n d := by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [weight, weight, radius, radius, Nat.cast_min, min_assoc,
        min_eq_right (Real.sqrt_le_self_iff.mpr (.inr hn'))]
    have hsmall := h (min d n) (le_min hd hn) (min_le_right _ _)
    rw [haux] at hsmall
    exact schur _ (transpose _ _ hsmall)

end DirectTransfer

section Comparison
/-- Prefix-partition counts on an entry-ordered tableau recording the row of
each cell. The column is recovered from the new length of the changed row. -/
def pathCount (rows : List ℕ) (k i : ℕ) : ℕ :=
  ((rows.take k).filter fun x => x = i).length

theorem prefix_difference (rows : List ℕ) {k : ℕ} (hk : k < rows.length) (i : ℕ) :
    pathCount rows (k + 1) i = pathCount rows k i + if rows[k] = i then 1 else 0 := by
  unfold pathCount
  rw [List.take_succ_eq_append_getElem hk, List.filter_append, List.length_append]
  congr 1
  by_cases hi : rows[k] = i <;> simp [hi]

theorem prefix_row (rows : List ℕ) {k R : ℕ} (hk : k < rows.length) (hR : rows[k] < R) :
    ((Finset.range R).filter fun i => pathCount rows k i < pathCount rows (k+1) i) =
      {rows[k]} := by
  ext i
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, prefix_difference rows hk]
  by_cases hi : rows[k] = i
  · subst i
    simp [hR]
  · simp [hi, Ne.symm hi]

/-- Polynomial alphabet bound for the number of bits per letter. -/
theorem letter_bits {d n c : ℝ} (hn : 1 < n) (hd : 1 < d) (h : d ≤ n ^ c) :
    (⌈Real.logb 2 d⌉₊ : ℝ) < c * Real.logb 2 n + 1 := by
  have hpos : 0 < Real.logb 2 d := Real.logb_pos (by norm_num) hd
  have he := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num) (by linarith : 0 < d) h
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by linarith : 0 < n)] at he
  exact (Nat.ceil_lt_add_one hpos.le).trans_le (add_le_add_left he _)

/-- Cost of converting both the semistandard and the standard label. -/
theorem label_conversion_cost {n R b L : ℝ} (hn : 1 ≤ n) (hR : 0 ≤ R)
    (hr : R ≤ n) (hb : b ≤ L) :
    R ^ 2 + n * R + n * b ≤ n ^ 2 * (2 + max L 0) := by
  have h0 : 0 ≤ n := by linarith
  have h1 : n * b ≤ n * max L 0 :=
    mul_le_mul_of_nonneg_left (hb.trans (le_max_left _ _)) h0
  have h2 : n * max L 0 ≤ n ^ 2 * max L 0 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (le_max_right _ _)
  nlinarith

/-- For fixed alphabet the BCH gate expression and both label conversions
carry only a linear factor in n. -/
theorem bch_fixed {d n b : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d) :
    n * min n d ^ 4 + (min n d ^ 2 + n * min n d + n * b) ≤
      n * (d ^ 4 + 2 * d + b) := by
  have h0 : 0 ≤ min n d := le_min hn hd
  have h1 : min n d ^ 4 ≤ d ^ 4 := pow_le_pow_left₀ h0 (min_le_right _ _) _
  have h2 := mul_le_mul_of_nonneg_left h1 hn
  have h3 := mul_le_mul_of_nonneg_left (min_le_right n d) hn
  have h4 := mul_le_mul_of_nonneg_right (min_le_left n d) h0
  nlinarith

/-- RRZ substitution in the corrected Krovi reduction. A common upper bound
L absorbs constants and powers of logarithms in the three stages. -/
theorem krovi_rrz {n L g f c : ℝ} (hn : 1 ≤ n) (hL : 0 ≤ L)
    (hg : g ≤ n ^ 3 * L) (hf : f ≤ n ^ (5 / 2 : ℝ) * L)
    (hc : c ≤ n ^ 2 * L) : g + f + c ≤ 3 * n ^ 3 * L := by
  have h1 : n ^ (5 / 2 : ℝ) ≤ n ^ 3 := by
    rw [← Real.rpow_natCast n 3]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have h2 : n ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ hn (by decide)
  linarith [mul_le_mul_of_nonneg_right h1 hL, mul_le_mul_of_nonneg_right h2 hL]

theorem comparison_error {ε d a b c : ℝ}
    (ha : a ≤ ε / 6) (hb : b ≤ ε / 6) (hc : c ≤ ε / 6)
    (hd : d ≤ 2 * (a + b + c)) : d ≤ ε := by linarith
end Comparison
end
end FourierSchur.Transfer

end
