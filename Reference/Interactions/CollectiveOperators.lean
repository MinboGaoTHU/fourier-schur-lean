import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Algebra.BigOperators.Module
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.LinearCombination

-- Collective
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Collective interactions
Sections 2.2, 7.1 and Appendix F.  Operators are multiplied in composition order.
The concrete word model uses linear operators on finitely supported vectors.
The auxiliary calculations take place in a star algebra, so that they are valid
algebraically on a common invariant domain without assuming boundedness.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Collective

def bracket {R : Type*} [Ring R] (X Y : R) : R := X * Y - Y * X

def UnitsLaw {I R : Type*} [DecidableEq I] [Ring R] (E : I → I → R) : Prop :=
  ∀ i j k l, bracket (E i j) (E k l) =
    (if j = k then E i l else 0) - (if l = i then E k j else 0)

def swapSum {I R : Type*} [Fintype I] [Ring R] (A B : I → I → R) : R :=
  ∑ u, ∑ v, A v u * B u v

def contractSum {I R : Type*} [Fintype I] [Ring R] (A B : I → I → R) : R :=
  ∑ u, ∑ v, A v u * B v u

def dual {I R : Type*} [Ring R] (E : I → I → R) : I → I → R := fun i j => -(E j i)

theorem dual_law {I R : Type*} [DecidableEq I] [Ring R] {E : I → I → R}
    (h : UnitsLaw E) : UnitsLaw (dual E) := by sorry

theorem swapSum_dual {I R : Type*} [Fintype I] [Ring R] (A B : I → I → R) :
    swapSum A (dual B) = -contractSum A B := by sorry

theorem bracket_sum_left {A R : Type*} [Ring R] (s : Finset A) (f : A → R) (y : R) :
    bracket (∑ a ∈ s, f a) y = ∑ a ∈ s, bracket (f a) y := by sorry

theorem bracket_sum_right {A R : Type*} [Ring R] (s : Finset A) (x : R) (f : A → R) :
    bracket x (∑ a ∈ s, f a) = ∑ a ∈ s, bracket x (f a) := by sorry

theorem sum_ite_sub {S R : Type*} [Ring R] (s : Finset S)
    (p q : Prop) [Decidable p] [Decidable q] (f g : S → R) :
    (∑ a ∈ s, ((if p then f a else 0) - if q then g a else 0)) =
      (if p then ∑ a ∈ s, f a else 0) - if q then ∑ a ∈ s, g a else 0 := by sorry

section Words
variable {S I : Type*} [DecidableEq S] [DecidableEq I]

abbrev WordSpace (S I : Type*) := (S → I) →₀ ℂ
abbrev WordOp (S I : Type*) := Module.End ℂ (WordSpace S I)

def ket (x : S → I) : WordSpace S I := Finsupp.single x 1

omit [DecidableEq S] [DecidableEq I] in
theorem ket_ext {X Y : WordOp S I} (h : ∀ x, X (ket x) = Y (ket x)) : X = Y := by sorry

def site (a : S) (u v : I) : WordOp S I :=
  Finsupp.lift (WordSpace S I) ℂ (S → I) fun x =>
    if v = x a then ket (Function.update x a u) else 0

theorem site_ket (a : S) (u v : I) (x : S → I) :
    site a u v (ket x) = if v = x a then ket (Function.update x a u) else 0 := by sorry

theorem site_mul (a : S) (u v i j : I) :
    site a u v * site a i j = if v = i then site a u j else 0 := by sorry

theorem site_commute {a b : S} (hab : a ≠ b) (u v i j : I) :
    Commute (site a u v) (site b i j) := by sorry

/-- (2.8) with an arbitrary retained set of occupied sites. -/
def units (s : Finset S) (u v : I) : WordOp S I := ∑ a ∈ s, site a u v

theorem units_law (s : Finset S) : UnitsLaw (units (I := I) s) := by sorry

variable [Fintype I]

theorem site_trace (a : S) : ∑ i : I, site a i i = 1 := by sorry

theorem units_trace (s : Finset S) : ∑ i : I, units s i i = (s.card : WordOp S I) := by sorry

theorem swap_site_ket {a b : S} (hab : a ≠ b) (x : S → I) :
    swapSum (site a) (site b) (ket x) =
      ket (Function.update (Function.update x b (x a)) a (x b)) := by sorry

theorem contract_site_ket {a b : S} (hab : a ≠ b) (x : S → I) :
    contractSum (site a) (site b) (ket x) =
      if x b = x a then ∑ v : I, ket (Function.update (Function.update x b v) a v) else 0 := by sorry

theorem swap_decomp (s t : Finset S) :
    swapSum (units (I := I) s) (units t) =
      ∑ a ∈ s, ∑ b ∈ t, swapSum (site a) (site b) := by sorry

theorem contract_decomp (s t : Finset S) :
    contractSum (units (I := I) s) (units t) =
      ∑ a ∈ s, ∑ b ∈ t, contractSum (site a) (site b) := by sorry

end Words

section Auxiliary
variable {I R : Type*} [DecidableEq I] [Ring R] [StarRing R]
  [Algebra ℂ R] [StarModule ℂ R] {r g : ℕ}

/-- The nonzero summands of F₁ W F₂ are indexed by the common
within-group coordinate. W is the matrix of group weights pulled
back along the two group indices. -/
def mixed (W : I → I → ℂ) (F : I → Fin r → R) (G : Fin r → I → R)
    (u v : I) : R :=
  W u v • ∑ k, F u k * G k v

omit [DecidableEq I] in
theorem mixed_adjoint_zero (W : I → I → ℂ) (F : I → Fin r → R)
    (G : Fin r → I → R) (Ω : R) (h : ∀ u k, star (F u k) * Ω = 0) (u v : I) :
    star (mixed W F G u v) * Ω = 0 := by sorry

omit [StarModule ℂ R] in
theorem matching_creators (F : I → Fin r → R) (G : Fin r → I → R)
    (Ω : R)
    (hF : ∀ u k i l, star (F u k) * F i l * Ω =
      if u = i ∧ k = l then (r : ℂ)⁻¹ • Ω else 0)
    (hG : ∀ k v l j, star (G k v) * G l j * Ω =
      if k = l ∧ v = j then (r : ℂ)⁻¹ • Ω else 0)
    (hind : ∀ u k i l m v, Commute (star (F u k) * F i l) (G m v))
    (u v i j : I) (k l : Fin r) :
    star (F u k * G k v) * (F i l * G l j) * Ω =
      if u = i ∧ v = j ∧ k = l then ((r : ℂ)⁻¹ * (r : ℂ)⁻¹) • Ω else 0 := by sorry

/-- Covariance in (7.5). The only fact about the Walsh signs used
here is that their squared moduli equal 1/g. -/
theorem mixed_covariance (hr : r ≠ 0) (W : I → I → ℂ)
    (hW : ∀ u v, star (W u v) * W u v = (g : ℂ)⁻¹)
    (F : I → Fin r → R) (G : Fin r → I → R) (Ω : R)
    (hF : ∀ u k i l, star (F u k) * F i l * Ω =
      if u = i ∧ k = l then (r : ℂ)⁻¹ • Ω else 0)
    (hG : ∀ k v l j, star (G k v) * G l j * Ω =
      if k = l ∧ v = j then (r : ℂ)⁻¹ • Ω else 0)
    (hind : ∀ u k i l m v, Commute (star (F u k) * F i l) (G m v))
    (u v i j : I) :
    star (mixed W F G u v) * mixed W F G i j * Ω =
      if u = i ∧ v = j then ((g : ℂ) * r)⁻¹ • Ω else 0 := by sorry

end Auxiliary

section Coupling
variable {I R : Type*} [Fintype I] [Ring R]

/-- The alphabet trace r Tr(T Z), written with the two transposes cancelled. -/
def J (A V : I → I → R) : R := ∑ u, ∑ v, A u v * V u v

def Independent (A V : I → I → R) : Prop := ∀ u v i j, Commute (A u v) (V i j)

variable [StarRing R]
def AdjointUnits (A : I → I → R) : Prop := ∀ u v, star (A u v) = A v u

omit [Fintype I] in
theorem adjoint_dual {A : I → I → R} (hA : AdjointUnits A) : AdjointUnits (dual A) := by sorry

omit [Fintype I] in
theorem independent_star {A V : I → I → R} (hA : AdjointUnits A)
    (h : Independent A V) (u v i j : I) : Commute (star (V i j)) (A u v) := by sorry

theorem adjoint_J {A V : I → I → R} (hA : AdjointUnits A) (h : Independent A V) :
    star (J A V) = ∑ u, ∑ v, A v u * star (V u v) := by sorry

theorem annihilate_J {A V : I → I → R} (hA : AdjointUnits A) (h : Independent A V)
    (Ω : R) (hV : ∀ u v, star (V u v) * Ω = 0) :
    star (J A V) * Ω = 0 := by sorry

variable [DecidableEq I] [Algebra ℂ R] [StarModule ℂ R]

def Covariance (V : I → I → R) (Ω : R) (c : ℂ) : Prop :=
  ∀ u v i j, star (V u v) * V i j * Ω =
    if u = i ∧ v = j then c • Ω else 0

omit [Fintype I] [StarModule ℂ R] in
theorem contract_term {A B V : I → I → R} {Ω : R} {c : ℂ}
    (hB : AdjointUnits B) (hBV : Independent B V) (hV : Covariance V Ω c)
    (u v i j : I) :
    A v u * star (V u v) * (B i j * V i j) * Ω =
      if u = i ∧ v = j then c • (A v u * B u v * Ω) else 0 := by sorry

omit [StarModule ℂ R] in
theorem bracket_J {A B V : I → I → R} {Ω : R} {c : ℂ}
    (hA : AdjointUnits A) (hB : AdjointUnits B)
    (hAV : Independent A V) (hBV : Independent B V)
    (h0 : ∀ u v, star (V u v) * Ω = 0) (hV : Covariance V Ω c) :
    bracket (star (J A V)) (J B V) * Ω = c • (swapSum A B * Ω) := by sorry

def hermitianPart (X : R) : R := (2 : ℂ)⁻¹ • (X + star X)

omit [StarModule ℂ R] in
/-- (7.5) in the set-0 block. Ω acts on the right, hence this is an
operator identity on the entire vacuum sector, including superpositions. -/
theorem vacuum_coupling {A B V : I → I → R} {Ω : R} {c : ℂ}
    (hA : AdjointUnits A) (hB : AdjointUnits B)
    (hAV : Independent A V) (hBV : Independent B V) (hAB : Independent A B)
    (h0 : ∀ u v, star (V u v) * Ω = 0) (hV : Covariance V Ω c) :
    hermitianPart (bracket (star (J A V)) (J B V)) * Ω = c • (swapSum A B * Ω) := by sorry

end Coupling

section Blocks
variable {I R : Type*} [Ring R]

theorem bracket_pairs (a b f g : R) (hag : Commute a g) (hbf : Commute b f)
    (hfg : Commute f g) :
    bracket (a * f) (b * g) = bracket a b * (f * g) := by sorry

def block (A : I ⊕ I → I ⊕ I → R) (a b : I → I ⊕ I) : I → I → R :=
  fun u v => A (a u) (b v)

variable [Fintype I]

def compose (F G : I → I → R) : I → I → R := fun u v => ∑ k, F u k * G k v

def pulsePair (A : I ⊕ I → I ⊕ I → R) (F G : I → I → R) : R :=
  bracket (J (block A Sum.inl Sum.inr) F) (J (block A Sum.inr Sum.inl) G)

variable [DecidableEq I]

omit [Fintype I] in
theorem block_pair_entry {A : I ⊕ I → I ⊕ I → R} {F G : I → I → R}
    (hA : UnitsLaw A) (hag : Independent (block A Sum.inl Sum.inr) G)
    (hbf : Independent (block A Sum.inr Sum.inl) F) (hfg : Independent F G)
    (u k l v : I) :
    bracket (block A Sum.inl Sum.inr u k * F u k) (block A Sum.inr Sum.inl l v * G l v) =
      (if k = l then block A Sum.inl Sum.inl u v * (F u k * G l v) else 0) -
      (if v = u then block A Sum.inr Sum.inr l k * (G l v * F u k) else 0) := by sorry

/-- The inner commutator. The second (unoccupied) block is retained. -/
theorem pulsePair_blocks {A : I ⊕ I → I ⊕ I → R} {F G : I → I → R}
    (hA : UnitsLaw A) (hag : Independent (block A Sum.inl Sum.inr) G)
    (hbf : Independent (block A Sum.inr Sum.inl) F) (hfg : Independent F G) :
    pulsePair A F G =
      J (block A Sum.inl Sum.inl) (compose F G) - J (block A Sum.inr Sum.inr) (compose G F) := by sorry

end Blocks

section Restriction
variable {I R : Type*} [Ring R] [StarRing R]

theorem adjoint_sub_bracket {x y z w P Ω : R} (hy : Commute P y)
    (h0 : star x * Ω = 0) (hP : star P = P) (hp : P * Ω = Ω)
    (hz : P * z = 0) (hw : w * P = 0) :
    bracket (star (x - z)) (y - w) * Ω = bracket (star x) y * Ω := by sorry

variable [Fintype I] [DecidableEq I] [Algebra ℂ R]

/-- A block action for one data word. P is the projection on set-0
data and Ω selects that sector with auxiliary vacuum. -/
structure InputBlock (A : I ⊕ I → I ⊕ I → R) (F G : I → I → R) (P : R) : Prop where
  law : UnitsLaw A
  upper : Independent (block A Sum.inl Sum.inr) G
  lower : Independent (block A Sum.inr Sum.inl) F
  adj : AdjointUnits (block A Sum.inl Sum.inl)
  active : Independent (block A Sum.inl Sum.inl) (compose F G)
  preserves : Commute P (J (block A Sum.inl Sum.inl) (compose F G))
  vanishesL : P * J (block A Sum.inr Sum.inr) (compose G F) = 0
  vanishesR : J (block A Sum.inr Sum.inr) (compose G F) * P = 0

omit [Algebra ℂ R] in
theorem restricted_bracket {A B : I ⊕ I → I ⊕ I → R} {F G : I → I → R} {P Ω : R}
    (hA : InputBlock A F G P) (hB : InputBlock B F G P)
    (hFG : Independent F G) (hP : star P = P) (hp : P * Ω = Ω)
    (h0 : ∀ u v, star (compose F G u v) * Ω = 0) :
    bracket (star (pulsePair A F G)) (pulsePair B F G) * Ω =
      bracket (star (J (block A Sum.inl Sum.inl) (compose F G)))
        (J (block B Sum.inl Sum.inl) (compose F G)) * Ω := by sorry

/-- (7.5) as an equality of nested commutators on the vacuum sector.
A dual second word gives the negative contraction by swapSum_dual. -/
theorem fourfold_commutator {A B : I ⊕ I → I ⊕ I → R} {F G : I → I → R}
    {P Ω : R} {c : ℂ}
    (hA : InputBlock A F G P) (hB : InputBlock B F G P)
    (hAB : Independent (block A Sum.inl Sum.inl) (block B Sum.inl Sum.inl))
    (hFG : Independent F G) (hP : star P = P) (hp : P * Ω = Ω)
    (h0 : ∀ u v, star (compose F G u v) * Ω = 0)
    (hV : Covariance (compose F G) Ω c) :
    hermitianPart (bracket (star (pulsePair A F G)) (pulsePair B F G)) * Ω =
      c • (swapSum (block A Sum.inl Sum.inl) (block B Sum.inl Sum.inl) * Ω) := by sorry

end Restriction

section Masks
variable {I R : Type*} [DecidableEq I] [Ring R] [Algebra ℂ R]

/-- Matrix-unit relation after transposition and intersection of the masks.
For unnormalised sums P and V, X is the sum for their pointwise product. -/
def Overlap (P V X : I → I → R) : Prop :=
  ∀ i j a b, bracket (P i j) (V a b) =
    (if i = b then X a j else 0) - (if a = j then X i b else 0)

omit [Algebra ℂ R] in
theorem overlapped_transpose {A : I → I → R} (hA : UnitsLaw A) :
    Overlap (fun i j => A j i) (fun i j => A j i) (fun i j => A j i) := by sorry

omit [Algebra ℂ R] in
theorem bracket_mul_right (p q v : R) :
    bracket (p * q) v = bracket p v * q + p * bracket q v := by sorry

theorem bracket_scale_left (c : ℂ) (x y : R) :
    bracket (c • x) y = c • bracket x y := by sorry

variable [Fintype I]
/-- The unnormalised Hamiltonian. Diagonal phases U give
w i j = U j j times the conjugate of U i i. -/
def coupled (w : I → I → ℂ) (P Q : I → I → R) : R :=
  ∑ i, ∑ j, w i j • (P i j * Q j i)

def weighted (w : I → I → ℂ) (Q : I → I → R) : I → I → R :=
  fun i j => w j i • Q i j

def alphabetBracket (P Q : I → I → R) : I → I → R :=
  fun a b => compose P Q a b - compose Q P a b

theorem bracket_coupled_first {P V X Q : I → I → R}
    (hP : Overlap P V X) (hXQ : Independent X Q)
    (w : I → I → ℂ) (a b : I) :
    ∑ i, ∑ j, w i j • (bracket (P i j) (V a b) * Q j i) =
      alphabetBracket X (weighted w Q) a b := by sorry

/-- Formula (F.6) with the common powers of D cleared. -/
theorem bracket_coupled {P Q V X Y : I → I → R}
    (hP : Overlap P V X) (hQ : Overlap Q V Y)
    (hXQ : Independent X Q) (hYP : Independent Y P)
    (w : I → I → ℂ) (a b : I) :
    bracket (coupled w P Q) (V a b) =
      alphabetBracket X (weighted w Q) a b +
      alphabetBracket Y (weighted (fun i j => w j i) P) a b := by sorry

end Masks

section Spectral

def casimirTerm (b i l : ℝ) : ℝ := l * (l + b + 1 - 2 * i)

/-- Casimir differences in the two one-letter Pieri decompositions. -/
theorem casimir_steps (b i l : ℝ) :
    casimirTerm b i (l + 1) - casimirTerm b i l - b = 2 * (l + 1 - i) ∧
    casimirTerm b i (l - 1) - casimirTerm b i l - b = -2 * (l + b - i) := by sorry

theorem eigenvalue_bounds {b w i l : ℝ} (hi : 1 ≤ i) (hib : i ≤ b)
    (hl : 0 ≤ l) (hlw : l ≤ w) :
    |l + 1 - i| ≤ max (b - 1) w ∧ 0 ≤ l + b - i ∧ l + b - i ≤ b + w - 1 := by sorry

/-- Squared norms, positivity and form estimates in a Pieri eigenbasis.
The weights are squared moduli of the coordinates of an arbitrary
vector. The index set can include multiplicities and reference copies. -/
theorem pieri_forms {T : Type*} [Fintype T] {b w : ℝ} (i l p : T → ℝ)
    (hi : ∀ t, 1 ≤ i t) (hib : ∀ t, i t ≤ b)
    (hl : ∀ t, 0 ≤ l t) (hlw : ∀ t, l t ≤ w) (hp : ∀ t, 0 ≤ p t) :
    (∑ t, (l t + 1 - i t)^2 * p t) ≤ (max (b - 1) w)^2 * ∑ t, p t ∧
    0 ≤ (∑ t, (l t + b - i t) * p t) ∧
    (∑ t, (l t + b - i t) * p t) ≤ (b + w - 1) * ∑ t, p t ∧
    (∑ t, (l t + b - i t)^2 * p t) ≤ (b + w) * ∑ t, (l t + b - i t) * p t := by sorry

/-- Partial trace step of (F.3), with the trace identity for the
first moment and the pointwise second-moment bound exposed. -/
theorem partial_trace_form {I : Type*} [Fintype I] (e e₂ : I → ℝ)
    (b w N normSq : ℝ) (htr : ∑ i, e i = N * normSq)
    (hs : ∀ i, e₂ i ≤ (b + w) * e i) :
    ∑ i, e₂ i ≤ (b + w) * N * normSq := by sorry

end Spectral

section Lie
variable {R : Type*} [Ring R] [Algebra ℂ R]

def complexPulse (x y : R) : R := x + Complex.I • y

theorem quadratic_components (a b c d : R) :
    bracket (complexPulse a b) (complexPulse c d) =
      complexPulse (bracket a c - bracket b d) (bracket a d + bracket b c) := by sorry

variable [StarRing R] [StarModule ℂ R]

theorem star_complexPulse {x y : R} (hx : star x = -x) (hy : star y = -y) :
    star (complexPulse x y) = complexPulse (-x) y := by sorry

omit [Algebra ℂ R] [StarModule ℂ R] in
theorem skew_bracket {x y : R} (hx : star x = -x) (hy : star y = -y) :
    star (bracket x y) = -bracket x y := by sorry

omit [Algebra ℂ R] [StarModule ℂ R] in
theorem skew_components {a b c d : R}
    (ha : star a = -a) (hb : star b = -b) (hc : star c = -c) (hd : star d = -d) :
    star (bracket a c - bracket b d) = -(bracket a c - bracket b d) ∧
    star (bracket a d + bracket b c) = -(bracket a d + bracket b c) := by sorry

theorem real_lie_cross {x y z w : R}
    (hx : star x = -x) (hy : star y = -y) (hz : star z = -z) (hw : star w = -w) :
    (-Complex.I) • hermitianPart (bracket (star (complexPulse x y)) (complexPulse z w)) =
      bracket y z - bracket x w := by sorry

/-- A real Lie polynomial of degree four, with eight monomials after
distributing. Each of the input operators is a skew-adjoint generator. -/
theorem degree_four_lie {a b c d e f g h : R}
    (ha : star a = -a) (hb : star b = -b) (hc : star c = -c) (hd : star d = -d)
    (he : star e = -e) (hf : star f = -f) (hg : star g = -g) (hh : star h = -h) :
    (-Complex.I) • hermitianPart
      (bracket (star (bracket (complexPulse a b) (complexPulse c d)))
        (bracket (complexPulse e f) (complexPulse g h))) =
      bracket (bracket a d + bracket b c) (bracket e g - bracket f h) -
      bracket (bracket a c - bracket b d) (bracket e h + bracket f g) := by sorry

end Lie

section MaskConstruction
variable {I S R : Type*} [DecidableEq I] [Ring R] [Algebra ℂ R]

def mask (E : S → I → I → R) (s : Finset S) (p : S → ℂ) : I → I → R :=
  fun i j => ∑ c ∈ s, p c • E c j i

theorem bracket_scales (a b : ℂ) (x y : R) :
    bracket (a • x) (b • y) = (a * b) • bracket x y := by sorry

theorem masks_overlap {E : S → I → I → R}
    (hlaw : ∀ c, UnitsLaw (E c)) (hind : ∀ c d, c ≠ d → Independent (E c) (E d))
    (s : Finset S) (p v : S → ℂ) : Overlap (mask E s p) (mask E s v) (mask E s (p * v)) := by sorry

omit [DecidableEq I] in
theorem disjoint_masks {E : S → I → I → R}
    (hind : ∀ c d, c ≠ d → Independent (E c) (E d))
    (s : Finset S) (p q : S → ℂ) (h : ∀ c ∈ s, p c * q c = 0) :
    Independent (mask E s p) (mask E s q) := by sorry

variable [Fintype I]

theorem masked_derivation {E : S → I → I → R}
    (hlaw : ∀ c, UnitsLaw (E c)) (hind : ∀ c d, c ≠ d → Independent (E c) (E d))
    (s : Finset S) (p q v : S → ℂ) (h : ∀ c ∈ s, p c * q c = 0)
    (w : I → I → ℂ) (a b : I) :
    bracket (coupled w (mask E s p) (mask E s q)) (mask E s v a b) =
      alphabetBracket (mask E s (p * v)) (weighted w (mask E s q)) a b +
      alphabetBracket (mask E s (q * v)) (weighted (fun i j => w j i) (mask E s p)) a b := by sorry

end MaskConstruction

section Walsh
variable {R : Type*} [Ring R] [Algebra ℂ R] {g r : ℕ}

abbrev Letters (g r : ℕ) := Fin g × Fin r

def upperBlock (F : Letters g r → Fin r → R) (u k : Letters g r) : R :=
  if k.1 = u.1 then F u k.2 else 0

def lowerBlock (W : Fin g → Fin g → ℂ) (G : Fin r → Letters g r → R)
    (k v : Letters g r) : R :=
  W k.1 v.1 • G k.2 v

theorem block_product (F : Letters g r → Fin r → R) (G : Fin r → Letters g r → R)
    (W : Fin g → Fin g → ℂ) :
    compose (upperBlock F) (lowerBlock W G) = mixed (fun u v => W u.1 v.1) F G := by sorry

variable [StarRing R] [StarModule ℂ R]

/-- (7.5), with the two original (unmixed) families of creation
operators. The only assumptions on their auxiliary action are those
for the vacuum and the independence of the two families. -/
theorem grouped_commutator (hr : r ≠ 0) (W : Fin g → Fin g → ℂ)
    (hW : ∀ u v, star (W u v) * W u v = (g : ℂ)⁻¹)
    (F : Letters g r → Fin r → R) (G : Fin r → Letters g r → R) (P Ω : R)
    (h0 : ∀ u k, star (F u k) * Ω = 0)
    (hF : ∀ u k i l, star (F u k) * F i l * Ω =
      if u = i ∧ k = l then (r : ℂ)⁻¹ • Ω else 0)
    (hG : ∀ k v l j, star (G k v) * G l j * Ω =
      if k = l ∧ v = j then (r : ℂ)⁻¹ • Ω else 0)
    (hind : ∀ u k i l m v, Commute (star (F u k) * F i l) (G m v))
    (A B : Letters g r ⊕ Letters g r → Letters g r ⊕ Letters g r → R)
    (hA : InputBlock A (upperBlock F) (lowerBlock W G) P)
    (hB : InputBlock B (upperBlock F) (lowerBlock W G) P)
    (hAB : Independent (block A Sum.inl Sum.inl) (block B Sum.inl Sum.inl))
    (hFG : Independent (upperBlock F) (lowerBlock W G))
    (hP : star P = P) (hp : P * Ω = Ω) :
    hermitianPart (bracket (star (pulsePair A (upperBlock F) (lowerBlock W G)))
      (pulsePair B (upperBlock F) (lowerBlock W G))) * Ω =
      ((g : ℂ) * r)⁻¹ • (swapSum (block A Sum.inl Sum.inl) (block B Sum.inl Sum.inl) * Ω) := by sorry

end Walsh

section Fields
variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]

/-- Skew generator of (7.4) for the field X and the chosen phase. -/
def fieldPulse (c : ℂ) (X : R) : R := (-Complex.I) • (c • X + star (c • X))

theorem fieldPulse_skew (c : ℂ) (X : R) :
    star (fieldPulse c X) = -fieldPulse c X := by sorry

theorem fieldPulse_i (X : R) : fieldPulse Complex.I X = X - star X := by sorry

omit [StarModule ℂ R] in
theorem fieldPulse_one (X : R) : fieldPulse 1 X = -Complex.I • (X + star X) := by sorry

/-- Before the real scalar factor 1/(2√2), each linear creation
block is a complex combination of the four physical pulses. -/
theorem field_to_creation (Q P : R) :
    complexPulse (fieldPulse Complex.I Q + fieldPulse 1 P)
      (fieldPulse 1 Q - fieldPulse Complex.I P) =
      (2 : ℂ) • (Q - Complex.I • P) := by sorry

end Fields

end FourierSchur.Collective

end
end

-- Dyadic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Dyadic splitting of the strictly upper triangular interaction (F.6)
The two masks are the left and right halves of a consecutive dyadic interval.
One summation index is padded to a common size across levels. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Dyadic
open Finset

def p (n : ℕ) (d : Fin n) (a i : Fin (2^n)) : ℂ :=
  if i.val / 2^d.val = 2*a.val then 1 else 0

def q (n : ℕ) (d : Fin n) (a i : Fin (2^n)) : ℂ :=
  if i.val / 2^d.val = 2*a.val+1 then 1 else 0

theorem p_binary (n : ℕ) (d : Fin n) (a i : Fin (2^n)) :
    p n d a i = 0 ∨ p n d a i = 1 := by sorry

theorem q_binary (n : ℕ) (d : Fin n) (a i : Fin (2^n)) :
    q n d a i = 0 ∨ q n d a i = 1 := by sorry

theorem left_unique (n : ℕ) (d : Fin n) (a b i : Fin (2^n)) :
    p n d a i ≠ 0 → p n d b i ≠ 0 → a = b := by sorry

theorem right_unique (n : ℕ) (d : Fin n) (a b i : Fin (2^n)) :
    q n d a i ≠ 0 → q n d b i ≠ 0 → a = b := by sorry

theorem disjoint (n : ℕ) (d : Fin n) (a b i : Fin (2^n)) :
    p n d a i * q n d b i = 0 := by sorry

/-- The contribution of one level equals the difference of the two
    consecutive coarsenings. This identifies the highest differing bit. -/
theorem level_difference (n : ℕ) (i j : Fin (2^n)) (d : Fin n) :
    (∑ a : Fin (2^n), p n d a i * q n d a j) =
      (if i.val / 2^d.val < j.val / 2^d.val then (1:ℂ) else 0) -
      (if i.val / 2^(d.val+1) < j.val / 2^(d.val+1) then (1:ℂ) else 0) := by sorry

theorem triangular (n : ℕ) (i j : Fin (2^n)) :
    (if i < j then (1:ℂ) else 0) =
      ∑ d : Fin n, ∑ a : Fin (2^n), p n d a i * q n d a j := by sorry

end FourierSchur.Dyadic

end
end

-- Moments
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Concrete estimates for §7 and Appendix H. The polynomial bounds below are explicit
and do not suppress any factors depending on the data size. -/

set_option autoImplicit false

namespace FourierSchur.Moments

open Finset
open scoped RealInnerProductSpace
noncomputable section

section Routing

/-- In (7.2), write s = 2^p. This exponent rounds K/s up to a power of two,
with clipping to [1,s]. -/
def groupBits (K p : ℕ) : ℕ := min p (Nat.clog 2 K - p)
def groupSize (K p : ℕ) : ℕ := 2 ^ groupBits K p
def groupCount (K p : ℕ) : ℕ := 2 ^ (p - groupBits K p)

theorem group_partition (K p : ℕ) :
    groupCount K p * groupSize K p = 2 ^ p := by sorry

theorem sparse_group_size {K p : ℕ} (h : K ≤ 2 ^ p) : groupSize K p = 1 := by sorry

/-- Clipping does not lose letters under the Schur width and alphabet constraints. -/
theorem padded_capacity {K p j D n : ℕ} (hj : j ≤ D) (hD : D ≤ 2 ^ p)
    (hK : n ≤ K) (hshape : n ≤ j * D) :
    n ≤ 2 ^ p * groupSize K p := by sorry

theorem dyadic_upper {K : ℕ} (h : 1 ≤ K) : 2 ^ Nat.clog 2 K ≤ 2 * K := by sorry

theorem dense_capacity {K p : ℕ} (h : 2 ^ p ≤ K) :
    2 ^ p * groupSize K p ≤ 2 * K := by sorry

/-- The max-b bound of (7.1), multiplied through by D to avoid a rounded quotient.
Here T is the integer cutoff ⌈L^C*⌉. -/
theorem alphabet_bound {K p D : ℕ} (T : ℕ) (hD : D ≤ 2 ^ p) :
    D * (2 * groupSize K p * T) ≤ 4 * max D K * T := by sorry

def slots (K p h : ℕ) : ℕ := if 2 ^ p ≤ K then groupCount K p else h * K

/-- Weighted call count including all controlled calls in Algorithm 7.2.
The number of compiled pulses M may include repetitions of Algorithm 7.1. -/
theorem pulse_call_weight (K p h T M q : ℕ) :
    M * q * slots K p h * (2 * groupSize K p * T)^2 ≤
      K * (4 * (2 + h) * M * q * T^2) := by sorry

/-- Any sparse-address table that can only acquire addresses from the active group list
stays within the allocated space, also when some previously active modes vanish. -/
theorem sparse_table {ι : Type*} [DecidableEq ι] {K h : ℕ}
    (table active : ℕ → Finset ι) (he : table 0 = ∅)
    (hadd : ∀ i < h, table (i + 1) ⊆ table i ∪ active i)
    (hbound : ∀ i < h, (active i).card ≤ K) : (table h).card ≤ h * K := by sorry

theorem good_length {k r T w : ℕ} (hT : 1 ≤ T)
    (hk : k ≤ 2 * r * w) (hw : w ≤ r * T) : k ≤ (2 * r * T)^2 := by sorry

/-- Matrix norm margin before and after digital rounding. -/
theorem grouped_promise {z t q T e : ℝ} (hz : 0 ≤ z) (hbound : z ≤ T)
    (ht : |t| ≤ 1) (hq : 0 < q) (hq' : 2*T ≤ q) (he : e ≤ 1/2) :
    |t| * z / q ≤ 1/2 ∧ |t| * z / q + e ≤ 1 := by sorry

end Routing

section Error

variable {ι E : Type*} [NormedAddCommGroup E]

/-- The parity average in §7 for a padded contraction applied to an input
supported in the original alphabet. Each surviving summand is indexed by its
created letter. The outside summands have odd parity on the first word. -/
theorem parity_average [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    (V : E →ₗ[ℝ] E) (x : ι → E) (S : Finset ι)
    (hsign : ∀ i, V (x i) = if i ∈ S then x i else -x i) :
    (∑ i, x i) + V (∑ i, x i) = (∑ i ∈ S, x i) + ∑ i ∈ S, x i := by sorry

/-- Spectral Markov estimate in finite sectors. The real observable value y
dominates the largest bad-group parameter (width/r or coordinate norm).
The right side is the squared norm of the 2L-th moment on the whole state. -/
theorem moment_tail (L : ℕ) (B S : Finset ι) (hB : B ⊆ S)
    (x : ι → E) (y : ι → ℝ) {T : ℝ} (hT : 0 ≤ T) (hbad : ∀ i ∈ B, T ≤ y i) :
    T ^ (4 * L) * (∑ i ∈ B, ‖x i‖ ^ 2) ≤
      ∑ i ∈ S, (y i ^ (2 * L) * ‖x i‖) ^ 2 := by sorry

/-- Algorithm 7.2 only has to approximate the promised subspace. A unitary
extension on bad sectors adds at most twice their amplitude. -/
theorem total_pulse_error [NormedSpace ℝ E] (A B : E →ₗᵢ[ℝ] E)
    (good bad : E) {δ : ℝ} (hg : ‖A good - B good‖ ≤ δ) :
    ‖A (good + bad) - B (good + bad)‖ ≤ δ + 2 * ‖bad‖ := by sorry

/-- Algorithm 7.1: per-pulse estimates are needed only on the ideal intermediate
states. The bound includes the seed and vacuum if those are components of E. -/
theorem compiled_error {M : ℕ} (exactState actual : ℕ → E) (pulse : ℕ → E → E)
    (δ : ℕ → ℝ) (he : actual 0 = exactState 0)
    (hstep : ∀ i < M, actual (i+1) = pulse i (actual i))
    (hiso : ∀ i < M, ∀ x y, ‖pulse i x - pulse i y‖ ≤ ‖x-y‖)
    (herr : ∀ i < M, ‖pulse i (exactState i) - exactState (i+1)‖ ≤ δ i) :
    ‖actual M - exactState M‖ ≤ ∑ i ∈ range M, δ i := by sorry

end Error

section Design

/-- Entry of the degree-u moment operator U^⊗u ⊗ conjugate(U)^⊗u.
Indices i,k form the row, j,l the column. -/
def momentEntry {ι : Type*} {u : ℕ} (U : ι → ι → ℂ)
    (i k j l : Fin u → ι) : ℂ :=
  (∏ a, U (i a) (j a)) * star (∏ a, U (k a) (l a))

theorem moment_entry_formula {ι : Type*} {u : ℕ} (U : ι → ι → ℂ)
    (i k j l : Fin u → ι) :
    momentEntry U i k j l = ∏ a, U (i a) (j a) * star (U (k a) (l a)) := by sorry

/-- Testing a moment bound on two unit vectors. The vectors are standard
matrix units when the Hilbert space is given its Hilbert-Schmidt structure. -/
theorem test_moment_channel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ν haar : E → E) (x y : E) {δ : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : ∀ v, ‖ν v - haar v‖ ≤ δ * ‖v‖) :
    ‖inner ℂ y (ν x) - inner ℂ y (haar x)‖ ≤ δ := by sorry

/-- H.2: replacing Haar by an entrywise approximate design in a finite
monomial expansion costs coefficient ℓ¹ mass times design tolerance. -/
theorem design_replacement {α : Type*} (s : Finset α) (c ν haar : α → ℂ)
    {δ : ℝ} (h : ∀ i ∈ s, ‖ν i - haar i‖ ≤ δ) :
    ‖(∑ i ∈ s, c i * ν i) - ∑ i ∈ s, c i * haar i‖ ≤
      (∑ i ∈ s, ‖c i‖) * δ := by sorry

end Design

section Initial

variable {β α ι E : Type*} [Fintype β] [DecidableEq β] [DecidableEq ι]

/-- The expansion on the left of (H.2), allowing operator-valued coefficients. -/
def permutationExpansion [AddCommMonoid E] (c : Equiv.Perm β → E) (i k : β → ι) : E :=
  ∑ σ, if ∀ j, i j = k (σ j) then c σ else 0

/-- Disjoint test blocks isolate exactly one operator coefficient. -/
theorem isolate [AddCommMonoid E] (c : Equiv.Perm β → E) (π : Equiv.Perm β)
    (i : β → ι) (hi : Function.Injective i) :
    permutationExpansion c i (i ∘ π.symm) = c π := by sorry

/-- The second formula of (H.2), cleared of the denominator a^b. An injection
e labels the b pairwise disjoint test sets, each of cardinality a. -/
theorem isolate_average [Fintype α] [AddCommMonoid E] (c : Equiv.Perm β → E)
    (π : Equiv.Perm β) (e : β × α ↪ ι) :
    (∑ z : β → α, permutationExpansion c (fun j => e (j,z j))
      ((fun j => e (j,z j)) ∘ π.symm)) =
      (Fintype.card α ^ Fintype.card β) • c π := by sorry

end Initial

section Coefficients

/-- Normalization step of (H.2), with k = |π|. C collects the reordering
and cycle factors. Multiplying by r^k keeps the dependence explicit. -/
theorem normalize_cycle {a r s C v : ℝ} {b k : ℕ}
    (hbk : k ≤ b) (ha : 0 < a) (hr : 0 < r) (hs : 0 ≤ s)
    (hC : 0 ≤ C) (hsize : s ≤ 2 * b * a)
    (hcycle : (a * r)^b * v ≤ C * s^b * r^(b-k)) :
    v * r^k ≤ C * (2 * b : ℝ)^b := by sorry

/-- Loop accounting after endpoint reconnection and the group-index tour. -/
theorem loop_weight {r g : ℝ} {p v loops components u : ℕ}
    (hr : 1 ≤ r) (hg : 1 ≤ g)
    (hpos : loops ≤ p + v + 1) (hgroups : components ≤ 2*u + 1) :
    r^loops * g^components / (r^p * r^v) ≤ (r*g) * g^(2*u) := by sorry

/-- Independent diagonal signs identify repeated visits to one group index.
Use the unnormalized sum so that the equality also works for a singleton alphabet. -/
def signAt {ι : Type*} (z : ι → Bool) (i : ι) : ℝ := if z i then -1 else 1

theorem diagonal_sign_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (∑ z : ι → Bool, signAt z i * signAt z j) =
      if i = j then (Fintype.card (ι → Bool) : ℝ) else 0 := by sorry

/-- The Hilbert-space sum norm in (H.1) controls the trace (squared form). -/
theorem trace_energy {E ι : Type*} [NormedAddCommGroup E] [Fintype ι] (P : ι → ι → E) :
    ‖∑ i, P i i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ∑ j, ‖P i j‖ ^ 2 := by sorry

end Coefficients

section Propagation

/-- Quantitative bootstrap of the weighted coefficient recurrence in H.3.
A total absolute duration at most 1/(2+16R) suffices. -/
theorem coefficient_propagation {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    {h : ℕ} (v : ℕ → ℝ) (hinit : v 0 ≤ R) (hnn : ∀ i, 0 ≤ v i)
    (hstep : ∀ i < h, v (i+1) ≤ (1+T) * v i * Real.exp (4*T*v i))
    (hsmall : h * (T * (1+8*R)) ≤ 1/2) : ∀ i ≤ h, v i ≤ 2*R := by sorry

/-- The first defect rule (H.4). E maps a truncated polynomial to its
entry vector on the initial state, and W is the polynomial weight. -/
theorem defect_product {P E : Type*} [NormedAddCommGroup E]
    (eval : P → E) (W : P → ℝ) (A B : E → E) (a b : P → P)
    {δA δB normA weightB : ℝ} (hA : 0 ≤ normA) (hδ : 0 ≤ δA)
    (hlip : ∀ x y, ‖A x - A y‖ ≤ normA * ‖x-y‖)
    (ha : ∀ p, ‖A (eval p) - eval (a p)‖ ≤ δA * W p)
    (hb : ∀ p, ‖B (eval p) - eval (b p)‖ ≤ δB * W p)
    (hw : ∀ p, W (b p) ≤ weightB * W p) (p : P) :
    ‖A (B (eval p)) - eval (a (b p))‖ ≤ (normA*δB + weightB*δA) * W p := by sorry

/-- The summation loss in the pinching defect rule (H.4). -/
theorem defect_pinching {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (A B : ι → E) {δ : ℝ} (h : ∀ i, ‖A i - B i‖ ≤ δ) :
    ‖(∑ i, A i) - ∑ i, B i‖ ≤ Fintype.card ι * δ := by sorry

/-- Passage from the weak truncation estimate to the norm of the exact
trace vector. The argument only needs a one-sided bound on the real part. -/
theorem weak_to_strong {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w : E) {e : ℝ} (he : 0 ≤ e) (hdefect : inner ℝ v (v-w) ≤ e^2) :
    ‖v‖ ≤ ‖w‖ + e := by sorry

/-- Last defect estimate of (H.4), after differentiating the hybrid path
v ↦ exp(i(t-v)Z) E(exp(iv Ẑ)P). Here p(v) is the polynomial suffix and
D(p) is the vector defect for the generator. -/
theorem defect_exponential {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : P → ℝ) (p : ℝ → P) (D : P → E) (U : ℝ → E → E) (f : ℝ → E)
    {δ z t : ℝ} (hδ : 0 ≤ δ) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hd : ∀ v ∈ Set.Icc 0 t, HasDerivAt f (U v (D (p v))) v)
    (hu : ∀ v x, ‖U v x‖ ≤ ‖x‖)
    (hD : ∀ r, ‖D r‖ ≤ δ * W r)
    (hp : ∀ v ∈ Set.Icc 0 t, W (p v) ≤ Real.exp (v*z)) :
    ‖f t - f 0‖ ≤ t * Real.exp (t*z) * δ := by sorry

/-- A per-step factor c for the accumulated (H.4) defects gives c^h times
the initial truncation estimate. -/
theorem defect_iteration {h m : ℕ} {c R : ℝ} (hc : 0 ≤ c)
    (δ : ℕ → ℝ) (hinit : δ 0 ≤ c / R^m)
    (hstep : ∀ i < h, δ (i+1) ≤ c * δ i) :
    δ h ≤ c^(h+1) / R^m := by sorry

/-- Replace successive factors in the weak error term. Each d i is a
generator defect applied to the corresponding truncated suffix. -/
theorem trace_replacement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (v w : E) (B d : Fin n → E) {C δ e : ℝ}
    (hC : 0 ≤ C) (he : 0 ≤ e)
    (hid : inner ℝ v (v-w) = ∑ i, inner ℝ (B i) (d i))
    (hB : ∀ i, ‖B i‖ ≤ C) (hd : ∀ i, ‖d i‖ ≤ δ)
    (hbudget : n * (C*δ) ≤ e^2) :
    ‖v‖ ≤ ‖w‖ + e := by sorry

end Propagation

section Assembly

/-- Algorithms 7.1–7.2. On finite orthogonal spectral sectors, a uniform
2L-th moment bound along the ideal trajectory and a promised-region
implementation bound give an error bound for the total compiled sequence.
The dimensions may include the retained seed and reference registers. -/
theorem grouped_sequence {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M L : ℕ} {T B δ : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (ideal compiled : ℕ → E →ₗᵢ[ℝ] E)
    (v u good bad : ℕ → E) (x : ℕ → ι → E) (y : ℕ → ι → ℝ)
    (A S : ℕ → Finset ι)
    (hinit : u 0 = v 0)
    (hv : ∀ i < M, v (i+1) = ideal i (v i))
    (hu : ∀ i < M, u (i+1) = compiled i (u i))
    (hsplit : ∀ i < M, v i = good i + bad i)
    (hg : ∀ i < M, ‖compiled i (good i) - ideal i (good i)‖ ≤ δ)
    (horth : ∀ i < M, ‖bad i‖^2 = ∑ j ∈ A i, ‖x i j‖^2)
    (hs : ∀ i < M, A i ⊆ S i)
    (ha : ∀ i < M, ∀ j ∈ A i, T ≤ y i j)
    (hmoment : ∀ i < M, (∑ j ∈ S i, (y i j ^ (2 * L) * ‖x i j‖)^2) ≤ B^2) :
    ‖u M - v M‖ ≤ M * (δ + 2 * (B / T^(2*L))) := by sorry

/-- H.2: summing the terms after the normalized data, auxiliary and loop
estimates. The total nonnegative multiplicity C includes the factorial
bounds. The design estimate is allowed a second copy of the Haar budget. -/
theorem initial_assembly {ι : Type*} (S : Finset ι) (d w : ι → ℝ)
    (p a l k : ι → ℕ) {r g C design : ℝ} {u : ℕ}
    (hr : 1 ≤ r) (hg : 1 ≤ g)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hc : (∑ i ∈ S, w i) ≤ C)
    (hl : ∀ i ∈ S, l i ≤ p i + a i + 1)
    (hk : ∀ i ∈ S, k i ≤ 2*u + 1)
    (hd : ∀ i ∈ S, |d i| ≤ w i * (r^(l i) * g^(k i) / (r^(p i) * r^(a i))))
    (he : |design - ∑ i ∈ S, d i| ≤ C * ((r*g) * g^(2*u))) :
    design ≤ 2 * (r*g) * C * g^(2*u) := by sorry

end Assembly

section Paired

variable {ι : Type*} [Fintype ι]

/-- One selected site from each word. Other tensor factors can be held
fixed when taking amplitudes. -/
def paired (U V x : ι → ι → ℂ) (i j : ι) : ℂ :=
  ∑ a, ∑ b, U i a * V j b * x a b

def swapped (x : ι → ι → ℂ) (i j : ι) : ℂ := x j i

theorem swap_invariant (U x : ι → ι → ℂ) :
    swapped (paired U U x) = paired U U (swapped x) := by sorry

variable [DecidableEq ι]

def contracted (x : ι → ι → ℂ) (i j : ι) : ℂ :=
  if i = j then ∑ a, x a a else 0

theorem paired_trace (U V x : ι → ι → ℂ)
    (hcol : ∀ a b, (∑ i, U i a * V i b) = if a = b then 1 else 0) :
    (∑ i, paired U V x i i) = ∑ i, x i i := by sorry

/-- Dual paired basis invariance of the contraction interaction. The two
orthogonality identities hold for V = conjugate(U), U unitary. -/
theorem contraction_invariant (U V x : ι → ι → ℂ)
    (hcol : ∀ a b, (∑ i, U i a * V i b) = if a = b then 1 else 0)
    (hrow : ∀ i j, (∑ a, U i a * V j a) = if i = j then 1 else 0) :
    contracted (paired U V x) = paired U V (contracted x) := by sorry

/-- Coherent seed cleanup. B is the controlled preparation on the data,
and the seed amplitudes are retained throughout the ideal step. -/
theorem seed_cleanup {E ζ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : ζ → E ≃ₗᵢ[ℂ] E) (a : ζ → ℂ) (evolve : E →ₗ[ℂ] E)
    (h : ∀ z x, evolve (B z x) = B z (evolve x)) (x : E) :
    (fun z => (B z).symm (evolve (a z • B z x))) =
    (fun z => a z • evolve x) := by sorry

end Paired

end
end FourierSchur.Moments

end

-- Transport
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent transport
Explicit nodes, discrete trigonometric cancellation and error control in §6.
The pointwise error in this file includes complex phases.
-/
set_option autoImplicit false

noncomputable section
namespace FourierSchur.Transport
open Finset Matrix
open scoped Real Polynomial

def θ (p j : ℕ) : ℝ := Real.pi * j / p

def node (a b : ℝ) (p j : ℕ) : ℝ :=
  a + (b - a) * (Real.sin (θ p j / 2)) ^ 2

theorem node_affine (a b : ℝ) (p j : ℕ) :
    node a b p j = (a+b)/2 + (a-b)/2 * Real.cos (θ p j) := by sorry

theorem fourier_vanish {N k : ℕ} (hk : 0 < k) (hl : k < N) :
    (∑ j ∈ range N, Complex.exp (2 * Real.pi * Complex.I * k / N) ^ j) = 0 := by sorry

theorem alternating_cos {p k : ℕ} (hk : k < p) :
    (∑ j ∈ range (2*p), (-1 : ℝ) ^ j * Real.cos (k * θ p j)) = 0 := by sorry

theorem cos_product (k : ℕ) (x : ℝ) :
    Real.cos (k*x) * Real.cos x =
      (Real.cos ((k+1 : ℕ)*x) + Real.cos ((if k = 0 then 1 else k-1 : ℕ)*x))/2 := by sorry

theorem alternating_power (a b : ℝ) (p d k : ℕ) (h : d+k < p) :
    (∑ j ∈ range (2*p),
      (-1 : ℝ)^j * Real.cos (k * θ p j) * (node a b p j)^d) = 0 := by sorry

theorem alternating_polynomial (a b : ℝ) {p : ℕ} {P : ℝ[X]} (h : P.natDegree < p) :
    (∑ j ∈ range (2*p), (-1 : ℝ)^j * P.eval (node a b p j)) = 0 := by sorry

theorem reflected_node (a b : ℝ) {p j : ℕ} (hp : 0 < p) (hj : j ≤ 2*p) :
    node a b p (2*p-j) = node a b p j := by sorry

theorem reflected_sign {p j : ℕ} (hj : j ≤ 2*p) :
    (-1 : ℝ)^(2*p-j) = (-1 : ℝ)^j := by sorry

theorem paired_sum (f : ℕ → ℝ) {p : ℕ} (hp : 0 < p)
    (hf : ∀ j ≤ 2*p, f (2*p-j) = f j) :
    (∑ j ∈ range (2*p), f j) =
       f 0 + f p + 2 * ∑ j ∈ range (p-1), f (j+1) := by sorry

/-- Alternating sum over the p-1 internal nodes in equation (6.5). -/
def increment (f : ℝ → ℝ) (a b : ℝ) (p : ℕ) : ℝ :=
  2 * ∑ j ∈ range (p-1), (-1 : ℝ)^j * f (node a b p (j+1))

/-- The full polynomial identity (6.4), including both endpoints. -/
theorem eq_6_4 (a b : ℝ) {p : ℕ} (hp : Odd p) (P : ℝ[X]) (hP : P.natDegree < p) :
    P.eval b - P.eval a + increment P.eval a b p = 0 := by sorry

/-- The remainder is required only along the parameter segment. -/
def LocalApprox (f : ℝ → ℝ) (p : ℕ) (E a b : ℝ) : Prop :=
  ∃ P : ℝ[X], P.natDegree < p ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
    |f (a + (b-a) * t) - P.eval (a + (b-a) * t)| ≤ E

theorem piece_error (f : ℝ → ℝ) {p : ℕ} (hp : Odd p) {a b E : ℝ}
    (h : LocalApprox f p E a b) :
    |f b - f a + increment f a b p| ≤ 2 * p * E := by sorry

theorem total_error (f : ℝ → ℝ) (t : ℕ → ℝ) {m p : ℕ} (hp : Odd p)
    (h0 : f (t 0) = 0) {E : ℝ}
    (he : ∀ i < m, LocalApprox f p E (t i) (t (i+1))) :
    |f (t m) + ∑ i ∈ range m, increment f (t i) (t (i+1)) p| ≤ m * (2 * p * E) := by sorry

def cis (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by sorry

theorem cis_star (x : ℝ) : star (cis x) = cis (-x) := by sorry

theorem cis_neg_mul (x : ℝ) : cis (-x) * cis x = 1 := by sorry

section Product
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Q (S : Matrix ι ι ℂ) : Matrix ι ι ℂ := Sᵀ * S

/-- Real source and target vectors make Q diagonal on input lines, with double phase. -/
theorem Q_on_line {S : Matrix ι ι ℂ} (hS : Sᴴ * S = 1)
    {v w : ι → ℂ} (hv : star v = v) (hw : star w = w)
    {x : ℝ} (h : S *ᵥ v = cis x • w) :
    Q S *ᵥ v = cis (2*x) • v := by sorry

def signedQ (j : ℕ) (S : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  if Even j then Q S else (Q S)ᴴ

theorem signedQ_on_line (j : ℕ) {S : Matrix ι ι ℂ} (hS : Sᴴ * S = 1)
    {v w : ι → ℂ} (hv : star v = v) (hw : star w = w)
    {x : ℝ} (h : S *ᵥ v = cis x • w) :
    signedQ j S *ᵥ v = cis (2*((-1 : ℝ)^j * x)) • v := by sorry

/-- Compose matrices in the order of application. -/
def sequence (A : ℕ → Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | i+1 => A i * sequence A i

theorem sequence_on_line (A : ℕ → Matrix ι ι ℂ) (v : ι → ℂ) (f : ℕ → ℝ)
    (h : ∀ i, A i *ᵥ v = cis (f i) • v) (m : ℕ) :
    sequence A m *ᵥ v = cis (∑ i ∈ range m, f i) • v := by sorry

def piece (S : ℝ → Matrix ι ι ℂ) (a b : ℝ) (p : ℕ) : Matrix ι ι ℂ :=
  sequence (fun j => signedQ j (S (node a b p (j+1)))) (p-1)

def corrected (S : ℝ → Matrix ι ι ℂ) (t : ℕ → ℝ) (m p : ℕ) : Matrix ι ι ℂ :=
  S (t m) * sequence (fun i => piece S (t i) (t (i+1)) p) m

/-- Exact action of (6.5), for arbitrary subdivisions and phase functions. -/
theorem eq_6_5 {S : ℝ → Matrix ι ι ℂ} {v : ι → ℂ} {w : ℝ → ι → ℂ} {f : ℝ → ℝ}
    (hS : ∀ a, (S a)ᴴ * S a = 1) (hv : star v = v) (hw : ∀ a, star (w a) = w a)
    (h : ∀ a, S a *ᵥ v = cis (f a) • w a) (t : ℕ → ℝ) (m p : ℕ) :
    corrected S t m p *ᵥ v =
      cis (f (t m) + ∑ i ∈ range m, increment f (t i) (t (i+1)) p) • w (t m) := by sorry

/-- Quantitative pointwise phase correction, conditional on local polynomial approximation. -/
theorem lemma_6_4_remainder {S : ℝ → Matrix ι ι ℂ} {v : ι → ℂ} {w : ℝ → ι → ℂ}
    {f : ℝ → ℝ} (hS : ∀ a, (S a)ᴴ * S a = 1) (hv : star v = v)
    (hw : ∀ a, star (w a) = w a) (h : ∀ a, S a *ᵥ v = cis (f a) • w a)
    (t : ℕ → ℝ) (m p : ℕ) (hp : Odd p) (h0 : f (t 0) = 0) {E : ℝ}
    (he : ∀ i < m, LocalApprox f p E (t i) (t (i+1))) :
    ∃ z : ℂ, corrected S t m p *ᵥ v = z • w (t m) ∧ ‖z - 1‖ ≤ 2 * m * p * E := by sorry

end Product

/-- The parameter region of Appendix F. -/
def Ω (K : ℝ) : Set ℂ :=
  {z | (‖z‖ < 2 ∧ |z.im| < |z.re|) ∨ ‖z‖ < 1 / (8*K)}

/-- On each dyadic piece [a,2a] the interpolation disk is contained in Ω. -/
theorem dyadic_disk {a K : ℝ} (ha : |a| ≤ 1/2) {z : ℂ}
    (hz : ‖z - ((3*a/2:ℝ):ℂ)‖ < 3*|a|/4) : z ∈ Ω K := by sorry

theorem final_disk {a K : ℝ} (hK : 0 < K) (ha : |a| ≤ 1/(32*K)) {z : ℂ}
    (hz : ‖z - ((a/2:ℝ):ℂ)‖ < 3*|a|/4) : z ∈ Ω K := by sorry

/-- Resolvent estimate used in both endpoint recursions in the proof of F.4. -/
theorem resolvent_lower {K μ j : ℝ} (hK : 0 < K) (hμ : |μ| ≤ 2*K) (hj : 1 ≤ j)
    {z : ℂ} (hz : z ∈ Ω K) : j/2 ≤ ‖(j : ℂ) + Complex.I * z * μ‖ := by sorry

theorem resolvent_upper {K μ j : ℝ} (hK : 0 < K) (hμ : |μ| ≤ 2*K) (hj : 1 ≤ j)
    {z : ℂ} (hz : z ∈ Ω K) : ‖((j : ℂ) + Complex.I * z * μ)⁻¹‖ ≤ 2/j := by sorry

open Filter Topology

section Endpoint
variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- A Cauchy estimate measured in endpoint distance yields a limiting value in
    any closed target (in particular the unitary group), retaining the same error. -/
theorem endpoint_limit {S : Set E} (hS : IsClosed S) {a C : ℝ} (ha : 0 < a)
    (f : ℝ → E) (hs : ∀ x ∈ Set.Ioc 0 a, f x ∈ S)
    (hf : ∀ x ∈ Set.Ioc 0 a, ∀ y ∈ Set.Ioc 0 a, ‖f x - f y‖ ≤ C*x + C*y) :
    ∃ u ∈ S, Tendsto f (𝓝[>] 0) (𝓝 u) ∧ ∀ x ∈ Set.Ioc 0 a, ‖f x - u‖ ≤ C*x := by sorry

/-- At a finite pole a uniform derivative bound after removing the endpoint frame
    gives F.1's linear truncation error. -/
theorem finite_endpoint [NormedSpace ℝ E] {S : Set E} (hS : IsClosed S) {a C : ℝ} (ha : 0 < a)
    (hC : 0 ≤ C) (f : ℝ → E) (hs : ∀ x ∈ Set.Ioc 0 a, f x ∈ S)
    (hf : ∀ x ∈ Set.Ioc 0 a, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ Set.Ioc 0 a, ‖deriv f x‖ ≤ C) :
    ∃ u ∈ S, Tendsto f (𝓝[>] 0) (𝓝 u) ∧ ∀ x ∈ Set.Ioc 0 a, ‖f x - u‖ ≤ C*x := by sorry

end Endpoint

section Flatness
variable {A : Type*} [Ring A]

def bracket (X Y : A) : A := X*Y - Y*X

theorem br_add_left (X Y Z : A) : bracket (X + Y) Z = bracket X Z + bracket Y Z := by sorry

theorem br_add_right (X Y Z : A) : bracket X (Y + Z) = bracket X Y + bracket X Z := by sorry

variable [Algebra ℝ A]

theorem br_smul_left (u : ℝ) (X Y : A) : bracket (u • X) Y = u • bracket X Y := by sorry

theorem br_smul_right (u : ℝ) (X Y : A) : bracket X (u • Y) = u • bracket X Y := by sorry

/-- Commuting coefficients of the logarithmic two-variable connection of F.2.
    Here P, Q, R are the three residues including the common factor h. -/
theorem binary_twist_flatness (N M P Q R : A) (hnm : bracket N M = 0)
    (hnq : bracket N Q = 0) (hpm : bracket P M = 0)
    (hnr : bracket (N + M) R = 0) (hp : bracket P (Q + R) = 0)
    (hq : bracket Q (P + R) = 0) {x y : ℝ} (hy : 0 < y) (hx : y < x) :
    bracket (N + y⁻¹ • P + (-(x-y)⁻¹) • R)
      (M + x⁻¹ • Q + (x-y)⁻¹ • R) = 0 := by sorry

end Flatness

/-- For two consecutive eigenvalues the signed multiplicity at j is simply
    the sum of eigenvalue differences. -/
theorem two_groups {ι : Type*} [Fintype ι] (d : ι → ℤ) (b : ℤ)
    (hd : ∀ i, d i = b ∨ d i = b+1) (j : ι) :
    (∑ i, Int.sign (d j - d i)) = Fintype.card ι * d j - ∑ i, d i := by sorry

/-- Local factor in (F.2). G k stands for Γ(1+i k u). -/
def ratio (G : ℕ → ℂ) (u : ℝ) (p m : ℕ) (d : ℝ) : ℂ :=
  G p / G m * (Real.exp (Real.pi*u/2 * d) : ℝ)

theorem ratio_chain (G : ℕ → ℂ) (u : ℝ) (p m k : ℕ) (a b : ℝ)
    (hm : G m ≠ 0) :
    ratio G u p m a * ratio G u m k b = ratio G u p k (a+b) := by sorry

/-- Along an alphabet bisection the factor left after telescoping has
    exponent 2j-s-1 in one-based coordinates. -/
theorem bisection_factors (G : ℕ → ℂ) (u : ℝ) (p m : ℕ) (j offset : ℝ)
    (hm : G m ≠ 0) :
    ratio G u p m (2*offset + m - p) * ratio G u m 1 (2*j - m - 1) =
      ratio G u p 1 (2*(offset+j) - p - 1) := by sorry

/-- The resulting diagonal amplitudes are geometric, with consecutive
    ratio exp(πh). -/
theorem ratio_successor (G : ℕ → ℂ) (h : ℝ) (s : ℕ) (j : ℝ) :
    ratio G h s 1 (2*(j+1) - s - 1) =
      ratio G h s 1 (2*j - s - 1) * (Real.exp (Real.pi*h) : ℝ) := by sorry

theorem two_site_ratio (G : ℕ → ℂ) (h : ℝ) :
    ratio G (-h) 2 1 1 = ratio G (-h) 2 1 (-1) * (Real.exp (-Real.pi*h) : ℝ) := by sorry

def angle : ℝ := 2 * Real.pi / 3
def weight (x θ : ℝ) : ℝ := (1 + 2 * Real.cos (x-θ)) / 3

theorem weight_identities (x : ℝ) :
    (weight x 0 + weight x angle + weight x (2*angle) = 1) ∧
    (weight x 0 * Real.cos 0 + weight x angle * Real.cos angle +
      weight x (2*angle) * Real.cos (2*angle) = Real.cos x) ∧
    (weight x 0 * Real.sin 0 + weight x angle * Real.sin angle +
      weight x (2*angle) * Real.sin (2*angle) = Real.sin x) := by sorry

/-- Three-angle interpolation (F.4) for any operator-valued first harmonic. -/
theorem eq_F_4 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : ℝ → E) (A B C : E)
    (hX : ∀ θ, X θ = A + Real.cos θ • B + Real.sin θ • C) (x : ℝ) :
    X x = weight x 0 • X 0 + weight x angle • X angle +
      weight x (2*angle) • X (2*angle) := by sorry

theorem capacity_charge {M K D r : ℕ} (hD : r ≤ D) (hK : K ≤ M) :
    K*r ≤ M*D := by sorry

/-- The routing estimate in the proof of Lemma 6.1. Each pair charged to
    capacity K occupies more than half its capacity. -/
theorem route_slots {ι : Type*} [Fintype ι] (m : ι → ℕ) (K M : ℕ) (hK : 0 < K)
    (occ : ∀ i, K < 2 * m i) (budget : ∑ i, m i ≤ 2*M) :
    Fintype.card ι ≤ 4*M/K := by sorry

section Boundary
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integration-by-parts estimate near the infinite endpoint in reciprocal
    coordinates. A boundary term of size Cx and a differentiated remainder
    bounded by D together give an error of at most (C+D)x. -/
theorem compensated_endpoint [CompleteSpace E] {S : Set E} (hS : IsClosed S) {a C D : ℝ}
    (ha : 0 < a) (hD : 0 ≤ D) (f g : ℝ → E) (hs : ∀ x ∈ Set.Ioc 0 a, f x ∈ S)
    (hg : ∀ x ∈ Set.Ioc 0 a, ‖g x‖ ≤ C*x)
    (hd : ∀ x ∈ Set.Ioc 0 a, ∃ r : E, HasDerivAt (f-g) r x ∧ ‖r‖ ≤ D) :
    ∃ u ∈ S, Tendsto f (𝓝[>] 0) (𝓝 u) ∧ ∀ x ∈ Set.Ioc 0 a, ‖f x - u‖ ≤ (C+D)*x := by sorry

/-- Product rule behind the compensation. The fast phase derivative may
    be unbounded. The assumptions only control the slow terms. -/
theorem boundary_product [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {x C D : ℝ} (hx : 0 < x) {f B : ℝ → E} {g : ℝ → ℂ}
    {g' : ℂ} {B' R : E} (hg : HasDerivAt g g' x) (hB : HasDerivAt B B' x)
    (hf : HasDerivAt f (g' • B x + R) x) (hg' : ‖g x‖ ≤ x)
    (hb : ‖B x‖ ≤ C) (hb' : x * ‖B'‖ ≤ C) (hr : ‖R‖ ≤ D) :
    ‖(g • B) x‖ ≤ C*x ∧ ∃ r : E, HasDerivAt (f - g • B) r x ∧ ‖r‖ ≤ C+D := by sorry

end Boundary

section Connections
variable {ι σ α : Type*}

/-- Defining and negative-transposed dual actions in Definition 6.2, given
    the matrix units localized at the individual sites. -/
def siteSum (E : σ → α → α → Matrix ι ι ℂ) (dual : σ → Bool)
    (A : Finset σ) (u v : α) : Matrix ι ι ℂ :=
  ∑ a ∈ A, if dual a then -E a v u else E a u v

def upperCount (F : α → α → Matrix ι ι ℂ) (upper : Finset α) : Matrix ι ι ℂ :=
  ∑ u ∈ upper, F u u

def coupling [Fintype ι] (F G : α → α → Matrix ι ι ℂ) (I : Finset α) : Matrix ι ι ℂ :=
  ∑ u ∈ I, ∑ v ∈ I, F u v * G v u

/-- The conjugation in (6.3) in the eigenbasis of the number operator. -/
def rotated (H : Matrix ι ι ℂ) (n : ι → ℤ) (x : ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => cis (x * ((n i : ℝ) - n j)) * H i j

/-- Entrywise form of the two regular singular ODEs before endpoint framing. -/
def solvesPhi [Fintype ι] (A B : Matrix ι ι ℂ) (h : ℝ) (Y : ℝ → Matrix ι ι ℂ) : Prop :=
  ∀ x ∈ Set.Ioo (0:ℝ) 1, ∀ i j, HasDerivAt (fun t => Y t i j)
    (-Complex.I * h * ((A * Y x) i j / x + (B * Y x) i j / (x-1))) x

def solvesC [Fintype ι] (H : Matrix ι ι ℂ) (n : ι → ℤ) (h : ℝ) (Y : ℝ → Matrix ι ι ℂ) : Prop :=
  ∀ x > (0:ℝ), ∀ i j, HasDerivAt (fun t => Y t i j)
    (-Complex.I * h / x * (rotated H n x * Y x) i j) x

theorem gap_modes (u : ℝ) (h : u = 0 ∨ u = 1 ∨ u = -1) (z : ℂ) :
    ∃ A B C : ℂ, ∀ x : ℝ, cis (x*u)*z = A + Real.cos x • B + Real.sin x • C := by sorry

theorem rotated_F_4 (H : Matrix ι ι ℂ) (n : ι → ℤ)
    (h : ∀ i j, H i j ≠ 0 → |n i - n j| ≤ 1) (x : ℝ) :
    rotated H n x = weight x 0 • rotated H n 0 + weight x angle • rotated H n angle +
      weight x (2*angle) • rotated H n (2*angle) := by sorry

end Connections

/-- Equality of coordinates in each eigenvalue group of Lemma F.3.
    The common forcing cancels, and the incoming difference vanishes. -/
theorem forced_equal {f g B : ℝ → ℂ} (d : ℂ)
    (hf : ∀ x > 0, HasDerivAt f (d * f x + B x) x)
    (hg : ∀ x > 0, HasDerivAt g (d * g x + B x) x)
    (hi : Tendsto (f-g) (𝓝[>] 0) (𝓝 0)) (x : ℝ) (hx : 0 < x) :
    f x = g x := by sorry

/-- The scalar ODE in F.3 reduces to one unknown per eigenvalue. -/
theorem equal_group_coordinates {ι : Type*} [Fintype ι]
    (d : ι → ℤ) (u : ℝ) (f : ι → ℝ → ℂ)
    (hf : ∀ j x, 0 < x → HasDerivAt (f j)
      (Complex.I * d j * f j x + Complex.I * u / x * ∑ k, f k x) x)
    (a : ℝ → ℂ) (h0 : ∀ j, Tendsto (f j - a) (𝓝[>] 0) (𝓝 0))
    {j k : ι} (he : d j = d k) (x : ℝ) (hx : 0 < x) :
    f j x = f k x := by sorry

/-- A norm-continuous idempotent on a connected parameter set that starts
    at zero remains zero. This applies to each restricted prefix projector. -/
theorem prefix_zero {A : Type*} [NormedRing A] {s : Set ℝ} (hs : IsPreconnected s)
    (P : ℝ → A) (hc : ContinuousOn P s) (hp : ∀ t ∈ s, P t * P t = P t)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (h0 : P a = 0) : P b = 0 := by sorry

theorem prefix_identity {A : Type*} [NormedRing A] {s : Set ℝ} (hs : IsPreconnected s)
    (P : ℝ → A) (hc : ContinuousOn P s) (hp : ∀ t ∈ s, P t * P t = P t)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (h1 : P a = 1) : P b = 1 := by sorry

/-- The Hilbert-Schmidt estimate for the inverse commutator in an
    eigenbasis. The frequency on the (u,v) entry is λ u − λ v. -/
theorem resolvent_hs {ι : Type*} [Fintype ι] {K j : ℝ} (hK : 0 < K) (hj : 1 ≤ j)
    {z : ℂ} (hz : z ∈ Ω K) (eig : ι → ℝ) (hEig : ∀ u, |eig u| ≤ K)
    (B : Matrix ι ι ℂ) :
    (∑ u, ∑ v, ‖((j : ℂ) + Complex.I * z * ((eig u - eig v : ℝ) : ℂ))⁻¹ * B u v‖ ^ 2) ≤
      (2/j)^2 * ∑ u, ∑ v, ‖B u v‖ ^ 2 := by sorry

/-- Truncating the normalized Taylor series on a piece. The disk radius is
    three quarters of the length, giving the ratio 2/3 on the real segment. -/
theorem local_series_approx (f : ℝ → ℝ) (Y : ℝ[X]) (hy : Y.natDegree ≤ 1)
    (c : ℕ → ℝ) {C a b : ℝ} (hc : ∀ i, |c i| ≤ C)
    (hr : ∀ t ∈ Set.Icc (0:ℝ) 1, |Y.eval (a+(b-a)*t)| ≤ 2/3)
    (hs : ∀ t ∈ Set.Icc (0:ℝ) 1,
      HasSum (fun n => c n * (Y.eval (a+(b-a)*t))^n) (f (a+(b-a)*t)))
    (p : ℕ) (hp : 0 < p) : LocalApprox f p (3*C*(2/3)^p) a b := by sorry

end FourierSchur.Transport

end
end
