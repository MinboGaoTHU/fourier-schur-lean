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
    (h : UnitsLaw E) : UnitsLaw (dual E) := by
  intro i j k l
  have h' := h j i l k
  simp only [dual, bracket, neg_mul_neg] at *
  rw [h']
  simp only [@eq_comm _ i l, @eq_comm _ k j]
  split_ifs <;> abel

theorem swapSum_dual {I R : Type*} [Fintype I] [Ring R] (A B : I → I → R) :
    swapSum A (dual B) = -contractSum A B := by
  simp [swapSum, dual, contractSum, Finset.sum_neg_distrib]

theorem bracket_sum_left {A R : Type*} [Ring R] (s : Finset A) (f : A → R) (y : R) :
    bracket (∑ a ∈ s, f a) y = ∑ a ∈ s, bracket (f a) y := by
  simp [bracket, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

theorem bracket_sum_right {A R : Type*} [Ring R] (s : Finset A) (x : R) (f : A → R) :
    bracket x (∑ a ∈ s, f a) = ∑ a ∈ s, bracket x (f a) := by
  simp [bracket, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

theorem sum_ite_sub {S R : Type*} [Ring R] (s : Finset S)
    (p q : Prop) [Decidable p] [Decidable q] (f g : S → R) :
    (∑ a ∈ s, ((if p then f a else 0) - if q then g a else 0)) =
      (if p then ∑ a ∈ s, f a else 0) - if q then ∑ a ∈ s, g a else 0 := by
  rw [Finset.sum_sub_distrib]
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

section Words
variable {S I : Type*} [DecidableEq S] [DecidableEq I]

abbrev WordSpace (S I : Type*) := (S → I) →₀ ℂ
abbrev WordOp (S I : Type*) := Module.End ℂ (WordSpace S I)

def ket (x : S → I) : WordSpace S I := Finsupp.single x 1

omit [DecidableEq S] [DecidableEq I] in
theorem ket_ext {X Y : WordOp S I} (h : ∀ x, X (ket x) = Y (ket x)) : X = Y := by
  exact (Finsupp.lift (WordSpace S I) ℂ (S → I)).symm.injective (funext h)

def site (a : S) (u v : I) : WordOp S I :=
  Finsupp.lift (WordSpace S I) ℂ (S → I) fun x =>
    if v = x a then ket (Function.update x a u) else 0

theorem site_ket (a : S) (u v : I) (x : S → I) :
    site a u v (ket x) = if v = x a then ket (Function.update x a u) else 0 := by
  simp [site, ket]

theorem site_mul (a : S) (u v i j : I) :
    site a u v * site a i j = if v = i then site a u j else 0 := by
  apply ket_ext
  intro x
  by_cases hv : v = i <;> by_cases hj : j = x a <;>
    simp [Module.End.mul_apply, hv, hj, site_ket, Function.update_idem]

theorem site_commute {a b : S} (hab : a ≠ b) (u v i j : I) :
    Commute (site a u v) (site b i j) := by
  apply ket_ext
  intro x
  by_cases hv : v = x a <;> by_cases hj : j = x b <;>
    simp [Module.End.mul_apply, hv, hj, site_ket, Function.update_of_ne hab,
      Function.update_of_ne hab.symm, Function.update_comm hab]

/-- (2.8) with an arbitrary retained set of occupied sites. -/
def units (s : Finset S) (u v : I) : WordOp S I := ∑ a ∈ s, site a u v

theorem units_law (s : Finset S) : UnitsLaw (units (I := I) s) := by
  intro i j k l
  unfold units
  rw [bracket_sum_left]
  have hl : ∀ a ∈ s, bracket (site a i j) (∑ b ∈ s, site b k l) =
      (if j = k then site a i l else 0) - (if l = i then site a k j else 0) := by
    intro a ha
    rw [bracket_sum_right, Finset.sum_eq_single_of_mem a ha]
    · rw [bracket, site_mul, site_mul]
    intro b _ hba
    exact sub_eq_zero.mpr (site_commute hba.symm i j k l)
  rw [Finset.sum_congr rfl hl]
  exact sum_ite_sub s (j = k) (l = i) (fun a => site a i l) (fun a => site a k j)

variable [Fintype I]

theorem site_trace (a : S) : ∑ i : I, site a i i = 1 := by
  apply ket_ext
  intro x
  simp [LinearMap.sum_apply, site_ket]

theorem units_trace (s : Finset S) : ∑ i : I, units s i i = (s.card : WordOp S I) := by
  unfold units
  rw [Finset.sum_comm]
  simp [site_trace]

theorem swap_site_ket {a b : S} (hab : a ≠ b) (x : S → I) :
    swapSum (site a) (site b) (ket x) =
      ket (Function.update (Function.update x b (x a)) a (x b)) := by
  simp [swapSum, LinearMap.sum_apply, Module.End.mul_apply, site_ket,
    Function.update_of_ne hab, apply_ite]

theorem contract_site_ket {a b : S} (hab : a ≠ b) (x : S → I) :
    contractSum (site a) (site b) (ket x) =
      if x b = x a then ∑ v : I, ket (Function.update (Function.update x b v) a v) else 0 := by
  unfold contractSum
  rw [LinearMap.sum_apply, Finset.sum_eq_single (x b)]
  · split <;> simp [LinearMap.sum_apply, Module.End.mul_apply, site_ket,
      *]
  · intro i _ hi
    simp [LinearMap.sum_apply, Module.End.mul_apply, site_ket, hi]
  · simp

theorem swap_decomp (s t : Finset S) :
    swapSum (units (I := I) s) (units t) =
      ∑ a ∈ s, ∑ b ∈ t, swapSum (site a) (site b) := by
  simp only [swapSum, units, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := s)]
  conv_lhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem contract_decomp (s t : Finset S) :
    contractSum (units (I := I) s) (units t) =
      ∑ a ∈ s, ∑ b ∈ t, contractSum (site a) (site b) := by
  simp only [contractSum, units, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := s)]
  conv_lhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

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
    star (mixed W F G u v) * Ω = 0 := by
  simp [mixed, star_smul, Finset.sum_mul, mul_assoc, h]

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
      if u = i ∧ v = j ∧ k = l then ((r : ℂ)⁻¹ * (r : ℂ)⁻¹) • Ω else 0 := by
  rw [star_mul, mul_assoc (star (G k v)), mul_assoc (star (G k v)),
    ← mul_assoc (star (F u k)) (F i l),
    (hind u k i l l j).eq, mul_assoc (G l j), hF]
  by_cases hu : u = i <;> by_cases hv : v = j <;> by_cases hk : k = l <;>
    simp [hu, hv, hk, ← mul_assoc, hG, smul_smul]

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
      if u = i ∧ v = j then ((g : ℂ) * r)⁻¹ • Ω else 0 := by
  simp only [mixed, star_smul, star_sum, smul_mul_assoc, mul_smul_comm,
    Finset.sum_mul, Finset.mul_sum, matching_creators F G Ω hF hG hind]
  by_cases hu : u = i <;> by_cases hv : v = j <;> simp [hu, hv]
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [mul_comm (W i j), show starRingEnd ℂ (W i j) * W i j = (g : ℂ)⁻¹ from hW i j]
  have h : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  field_simp

end Auxiliary

section Coupling
variable {I R : Type*} [Fintype I] [Ring R]

/-- The alphabet trace r Tr(T Z), written with the two transposes cancelled. -/
def J (A V : I → I → R) : R := ∑ u, ∑ v, A u v * V u v

def Independent (A V : I → I → R) : Prop := ∀ u v i j, Commute (A u v) (V i j)

variable [StarRing R]
def AdjointUnits (A : I → I → R) : Prop := ∀ u v, star (A u v) = A v u

omit [Fintype I] in
theorem adjoint_dual {A : I → I → R} (hA : AdjointUnits A) : AdjointUnits (dual A) := by
  intro u v
  simp [dual, hA v u]

omit [Fintype I] in
theorem independent_star {A V : I → I → R} (hA : AdjointUnits A)
    (h : Independent A V) (u v i j : I) : Commute (star (V i j)) (A u v) := by
  have h' := congrArg star (h v u i j).eq
  simpa [star_mul, hA v u, commute_iff_eq] using h'

theorem adjoint_J {A V : I → I → R} (hA : AdjointUnits A) (h : Independent A V) :
    star (J A V) = ∑ u, ∑ v, A v u * star (V u v) := by
  simp only [J, star_sum, star_mul, hA _ _]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    (independent_star hA h v u u v).eq

theorem annihilate_J {A V : I → I → R} (hA : AdjointUnits A) (h : Independent A V)
    (Ω : R) (hV : ∀ u v, star (V u v) * Ω = 0) :
    star (J A V) * Ω = 0 := by
  simp [adjoint_J hA h, Finset.sum_mul, mul_assoc, hV]

variable [DecidableEq I] [Algebra ℂ R] [StarModule ℂ R]

def Covariance (V : I → I → R) (Ω : R) (c : ℂ) : Prop :=
  ∀ u v i j, star (V u v) * V i j * Ω =
    if u = i ∧ v = j then c • Ω else 0

omit [Fintype I] [StarModule ℂ R] in
theorem contract_term {A B V : I → I → R} {Ω : R} {c : ℂ}
    (hB : AdjointUnits B) (hBV : Independent B V) (hV : Covariance V Ω c)
    (u v i j : I) :
    A v u * star (V u v) * (B i j * V i j) * Ω =
      if u = i ∧ v = j then c • (A v u * B u v * Ω) else 0 := by
  rw [mul_assoc (A v u), (independent_star hB hBV i j u v).left_comm,
    ← mul_assoc (A v u), mul_assoc (A v u * B i j), hV u v i j]
  by_cases hu : u = i <;> by_cases hv : v = j <;>
    simp [hu, hv, mul_assoc]

omit [StarModule ℂ R] in
theorem bracket_J {A B V : I → I → R} {Ω : R} {c : ℂ}
    (hA : AdjointUnits A) (hB : AdjointUnits B)
    (hAV : Independent A V) (hBV : Independent B V)
    (h0 : ∀ u v, star (V u v) * Ω = 0) (hV : Covariance V Ω c) :
    bracket (star (J A V)) (J B V) * Ω = c • (swapSum A B * Ω) := by
  rw [bracket, sub_mul, mul_assoc (J B V), annihilate_J hA hAV Ω h0, mul_zero, sub_zero,
    adjoint_J hA hAV]
  simp only [J, Finset.sum_mul, Finset.mul_sum, contract_term (A := A) hB hBV hV]
  simp [ite_and, swapSum, Finset.sum_mul, Finset.smul_sum]

def hermitianPart (X : R) : R := (2 : ℂ)⁻¹ • (X + star X)

omit [StarModule ℂ R] in
/-- (7.5) in the set-0 block. Ω acts on the right, hence this is an
operator identity on the entire vacuum sector, including superpositions. -/
theorem vacuum_coupling {A B V : I → I → R} {Ω : R} {c : ℂ}
    (hA : AdjointUnits A) (hB : AdjointUnits B)
    (hAV : Independent A V) (hBV : Independent B V) (hAB : Independent A B)
    (h0 : ∀ u v, star (V u v) * Ω = 0) (hV : Covariance V Ω c) :
    hermitianPart (bracket (star (J A V)) (J B V)) * Ω = c • (swapSum A B * Ω) := by
  have hs : star (bracket (star (J A V)) (J B V)) = bracket (star (J B V)) (J A V) := by
    simp [bracket, star_mul]
  have hc : swapSum B A = swapSum A B := by
    unfold swapSum
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => (hAB v u u v).symm.eq
  rw [hermitianPart, hs, smul_mul_assoc, add_mul, bracket_J hA hB hAV hBV h0 hV,
    bracket_J hB hA hBV hAV h0 hV, hc, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

end Coupling

section Blocks
variable {I R : Type*} [Ring R]

theorem bracket_pairs (a b f g : R) (hag : Commute a g) (hbf : Commute b f)
    (hfg : Commute f g) :
    bracket (a * f) (b * g) = bracket a b * (f * g) := by
  rw [bracket, bracket, sub_mul, mul_assoc a f, mul_assoc b g,
    hbf.symm.left_comm, hag.symm.left_comm, hfg.symm.eq, mul_assoc a b, mul_assoc b a]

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
      (if v = u then block A Sum.inr Sum.inr l k * (G l v * F u k) else 0) := by
  rw [bracket_pairs _ _ _ _ (hag u k l v) (hbf l v u k) (hfg u k l v)]
  unfold block
  rw [hA _ _ _ _, sub_mul]
  simp [ite_mul, (hfg u k l v).eq]

/-- The inner commutator. The second (unoccupied) block is retained. -/
theorem pulsePair_blocks {A : I ⊕ I → I ⊕ I → R} {F G : I → I → R}
    (hA : UnitsLaw A) (hag : Independent (block A Sum.inl Sum.inr) G)
    (hbf : Independent (block A Sum.inr Sum.inl) F) (hfg : Independent F G) :
    pulsePair A F G =
      J (block A Sum.inl Sum.inl) (compose F G) - J (block A Sum.inr Sum.inr) (compose G F) := by
  simp only [pulsePair, J, bracket_sum_left, bracket_sum_right,
    block_pair_entry hA hag hbf hfg, Finset.sum_sub_distrib]
  congr 1
  · simp [compose, Finset.mul_sum]
    conv_lhs =>
      arg 2; ext
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · simp [compose, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
end Blocks

section Restriction
variable {I R : Type*} [Ring R] [StarRing R]

theorem adjoint_sub_bracket {x y z w P Ω : R} (hy : Commute P y)
    (h0 : star x * Ω = 0) (hP : star P = P) (hp : P * Ω = Ω)
    (hz : P * z = 0) (hw : w * P = 0) :
    bracket (star (x - z)) (y - w) * Ω = bracket (star x) y * Ω := by
  have hz' : star z * P = 0 := by
    simpa [star_mul, hP] using congrArg star hz
  have h1 : star z * Ω = 0 := by rw [← hp, ← mul_assoc, hz', zero_mul]
  have h2 : w * Ω = 0 := by rw [← hp, ← mul_assoc, hw, zero_mul]
  have h3 : star z * (y * Ω) = 0 := by
    rw [← hp, ← hy.left_comm, ← mul_assoc, hz', zero_mul]
  rw [bracket, bracket, star_sub, sub_mul, sub_mul (star x * y), mul_assoc (_ - _),
    mul_assoc (_ - _), mul_assoc (star x), mul_assoc y, sub_mul y, h2,
    sub_zero, sub_mul, h3, sub_zero, sub_mul (star x) (star z), h0, h1, sub_zero, mul_zero, mul_zero]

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
        (J (block B Sum.inl Sum.inl) (compose F G)) * Ω := by
  rw [pulsePair_blocks hA.law hA.upper hA.lower hFG,
    pulsePair_blocks hB.law hB.upper hB.lower hFG]
  exact adjoint_sub_bracket hB.preserves (annihilate_J hA.adj hA.active Ω h0)
    hP hp hA.vanishesL hB.vanishesR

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
      c • (swapSum (block A Sum.inl Sum.inl) (block B Sum.inl Sum.inl) * Ω) := by
  rw [← vacuum_coupling hA.adj hB.adj hA.active hB.active hAB h0 hV]
  have hs (x y : R) : star (bracket (star x) y) = bracket (star y) x := by
    simp [bracket, star_mul]
  simp only [hermitianPart, hs, smul_mul_assoc, add_mul,
    restricted_bracket hA hB hFG hP hp h0, restricted_bracket hB hA hFG hP hp h0]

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
    Overlap (fun i j => A j i) (fun i j => A j i) (fun i j => A j i) := by
  intro i j a b
  exact hA j i b a

omit [Algebra ℂ R] in
theorem bracket_mul_right (p q v : R) :
    bracket (p * q) v = bracket p v * q + p * bracket q v := by
  unfold bracket
  noncomm_ring

theorem bracket_scale_left (c : ℂ) (x y : R) :
    bracket (c • x) y = c • bracket x y := by
  rw [bracket, bracket, smul_mul_assoc, mul_smul_comm, smul_sub]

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
      alphabetBracket X (weighted w Q) a b := by
  simp only [hP _ _ _ _, sub_mul, ite_mul, zero_mul, smul_sub, Finset.sum_sub_distrib,
    alphabetBracket, compose, weighted, mul_smul_comm, smul_mul_assoc]
  congr 1
  · rw [Finset.sum_comm]
    simp
  · simp
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z => w i a • z) (hXQ i b a i).eq

/-- Formula (F.6) with the common powers of D cleared. -/
theorem bracket_coupled {P Q V X Y : I → I → R}
    (hP : Overlap P V X) (hQ : Overlap Q V Y)
    (hXQ : Independent X Q) (hYP : Independent Y P)
    (w : I → I → ℂ) (a b : I) :
    bracket (coupled w P Q) (V a b) =
      alphabetBracket X (weighted w Q) a b +
      alphabetBracket Y (weighted (fun i j => w j i) P) a b := by
  simp only [coupled, bracket_sum_left, bracket_scale_left, bracket_mul_right,
    smul_add, Finset.sum_add_distrib]
  rw [bracket_coupled_first hP hXQ, ← bracket_coupled_first hQ hYP]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hQ j i a b]
  split_ifs <;> simp [sub_mul, mul_sub, (hYP _ _ _ _).eq]

end Masks

section Spectral

def casimirTerm (b i l : ℝ) : ℝ := l * (l + b + 1 - 2 * i)

/-- Casimir differences in the two one-letter Pieri decompositions. -/
theorem casimir_steps (b i l : ℝ) :
    casimirTerm b i (l + 1) - casimirTerm b i l - b = 2 * (l + 1 - i) ∧
    casimirTerm b i (l - 1) - casimirTerm b i l - b = -2 * (l + b - i) := by
  unfold casimirTerm
  constructor <;> ring

theorem eigenvalue_bounds {b w i l : ℝ} (hi : 1 ≤ i) (hib : i ≤ b)
    (hl : 0 ≤ l) (hlw : l ≤ w) :
    |l + 1 - i| ≤ max (b - 1) w ∧ 0 ≤ l + b - i ∧ l + b - i ≤ b + w - 1 := by
  have h₁ : b - 1 ≤ max (b - 1) w := le_max_left _ _
  have h₂ : w ≤ max (b - 1) w := le_max_right _ _
  rw [abs_le]
  constructor <;> constructor <;> linarith

/-- Squared norms, positivity and form estimates in a Pieri eigenbasis.
The weights are squared moduli of the coordinates of an arbitrary
vector. The index set can include multiplicities and reference copies. -/
theorem pieri_forms {T : Type*} [Fintype T] {b w : ℝ} (i l p : T → ℝ)
    (hi : ∀ t, 1 ≤ i t) (hib : ∀ t, i t ≤ b)
    (hl : ∀ t, 0 ≤ l t) (hlw : ∀ t, l t ≤ w) (hp : ∀ t, 0 ≤ p t) :
    (∑ t, (l t + 1 - i t)^2 * p t) ≤ (max (b - 1) w)^2 * ∑ t, p t ∧
    0 ≤ (∑ t, (l t + b - i t) * p t) ∧
    (∑ t, (l t + b - i t) * p t) ≤ (b + w - 1) * ∑ t, p t ∧
    (∑ t, (l t + b - i t)^2 * p t) ≤ (b + w) * ∑ t, (l t + b - i t) * p t := by
  have h t := eigenvalue_bounds (hi t) (hib t) (hl t) (hlw t)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right ?_ (hp t)
    exact sq_le_sq.2 ((h t).1.trans (le_abs_self _))
  · exact Finset.sum_nonneg fun t _ => mul_nonneg (h t).2.1 (hp t)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (h t).2.2 (hp t)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [(h t).2.2]) (mul_nonneg (h t).2.1 (hp t))

/-- Partial trace step of (F.3), with the trace identity for the
first moment and the pointwise second-moment bound exposed. -/
theorem partial_trace_form {I : Type*} [Fintype I] (e e₂ : I → ℝ)
    (b w N normSq : ℝ) (htr : ∑ i, e i = N * normSq)
    (hs : ∀ i, e₂ i ≤ (b + w) * e i) :
    ∑ i, e₂ i ≤ (b + w) * N * normSq := by
  rw [mul_assoc, ← htr, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hs i

end Spectral

section Lie
variable {R : Type*} [Ring R] [Algebra ℂ R]

def complexPulse (x y : R) : R := x + Complex.I • y

theorem quadratic_components (a b c d : R) :
    bracket (complexPulse a b) (complexPulse c d) =
      complexPulse (bracket a c - bracket b d) (bracket a d + bracket b c) := by
  simp only [complexPulse, bracket, add_mul, mul_add, smul_add, smul_sub,
    smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

variable [StarRing R] [StarModule ℂ R]

theorem star_complexPulse {x y : R} (hx : star x = -x) (hy : star y = -y) :
    star (complexPulse x y) = complexPulse (-x) y := by
  have hi : star Complex.I = -Complex.I := Complex.conj_I
  rw [complexPulse, star_add, star_smul, hi, hx, hy, neg_smul, smul_neg, neg_neg]
  rfl

omit [Algebra ℂ R] [StarModule ℂ R] in
theorem skew_bracket {x y : R} (hx : star x = -x) (hy : star y = -y) :
    star (bracket x y) = -bracket x y := by
  simp [bracket, star_mul, hx, hy]

omit [Algebra ℂ R] [StarModule ℂ R] in
theorem skew_components {a b c d : R}
    (ha : star a = -a) (hb : star b = -b) (hc : star c = -c) (hd : star d = -d) :
    star (bracket a c - bracket b d) = -(bracket a c - bracket b d) ∧
    star (bracket a d + bracket b c) = -(bracket a d + bracket b c) := by
  rw [star_sub, star_add, skew_bracket ha hc, skew_bracket hb hd,
    skew_bracket ha hd, skew_bracket hb hc]
  constructor <;> abel

theorem real_lie_cross {x y z w : R}
    (hx : star x = -x) (hy : star y = -y) (hz : star z = -z) (hw : star w = -w) :
    (-Complex.I) • hermitianPart (bracket (star (complexPulse x y)) (complexPulse z w)) =
      bracket y z - bracket x w := by
  have hstar (u v : R) : star (bracket (star u) v) = bracket (star v) u := by
    simp [bracket, star_mul]
  rw [hermitianPart, hstar, star_complexPulse hx hy, star_complexPulse hz hw,
    quadratic_components, quadratic_components]
  have h :
      complexPulse (bracket (-x) z - bracket y w) (bracket (-x) w + bracket y z) +
        complexPulse (bracket (-z) x - bracket w y) (bracket (-z) y + bracket w x) =
        (2 : ℂ) • (Complex.I • (bracket y z - bracket x w)) := by
    rw [two_smul]
    simp only [complexPulse, bracket, neg_mul, mul_neg, smul_add, smul_sub, smul_neg]
    abel
  rw [h, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0), smul_smul,
    neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- A real Lie polynomial of degree four, with eight monomials after
distributing. Each of the input operators is a skew-adjoint generator. -/
theorem degree_four_lie {a b c d e f g h : R}
    (ha : star a = -a) (hb : star b = -b) (hc : star c = -c) (hd : star d = -d)
    (he : star e = -e) (hf : star f = -f) (hg : star g = -g) (hh : star h = -h) :
    (-Complex.I) • hermitianPart
      (bracket (star (bracket (complexPulse a b) (complexPulse c d)))
        (bracket (complexPulse e f) (complexPulse g h))) =
      bracket (bracket a d + bracket b c) (bracket e g - bracket f h) -
      bracket (bracket a c - bracket b d) (bracket e h + bracket f g) := by
  rw [quadratic_components, quadratic_components]
  have h₁ := skew_components ha hb hc hd
  have h₂ := skew_components he hf hg hh
  exact real_lie_cross h₁.1 h₁.2 h₂.1 h₂.2
end Lie

section MaskConstruction
variable {I S R : Type*} [DecidableEq I] [Ring R] [Algebra ℂ R]

def mask (E : S → I → I → R) (s : Finset S) (p : S → ℂ) : I → I → R :=
  fun i j => ∑ c ∈ s, p c • E c j i

theorem bracket_scales (a b : ℂ) (x y : R) :
    bracket (a • x) (b • y) = (a * b) • bracket x y := by
  rw [bracket_scale_left, bracket, bracket, mul_smul_comm, smul_mul_assoc,
    ← smul_sub, smul_smul]

theorem masks_overlap {E : S → I → I → R}
    (hlaw : ∀ c, UnitsLaw (E c)) (hind : ∀ c d, c ≠ d → Independent (E c) (E d))
    (s : Finset S) (p v : S → ℂ) : Overlap (mask E s p) (mask E s v) (mask E s (p * v)) := by
  intro i j a b
  unfold mask
  rw [bracket_sum_left]
  have hs : ∀ c ∈ s, bracket (p c • E c j i) (∑ d ∈ s, v d • E d b a) =
      (if i = b then (p * v) c • E c j a else 0) -
      (if a = j then (p * v) c • E c b i else 0) := by
    intro c hc
    rw [bracket_sum_right, Finset.sum_eq_single_of_mem c hc]
    · rw [bracket_scales, hlaw c j i b a, smul_sub, Pi.mul_apply]
      split_ifs <;> simp
    intro d _ hdc
    rw [bracket_scales, bracket, (hind c d hdc.symm j i b a).eq, sub_self, smul_zero]
  rw [Finset.sum_congr rfl hs]
  exact sum_ite_sub s (i = b) (a = j) _ _

omit [DecidableEq I] in
theorem disjoint_masks {E : S → I → I → R}
    (hind : ∀ c d, c ≠ d → Independent (E c) (E d))
    (s : Finset S) (p q : S → ℂ) (h : ∀ c ∈ s, p c * q c = 0) :
    Independent (mask E s p) (mask E s q) := by
  intro i j a b
  apply sub_eq_zero.mp
  change bracket (mask E s p i j) (mask E s q a b) = 0
  unfold mask
  rw [bracket_sum_left]
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [bracket_sum_right]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [bracket_scales]
  by_cases e : c = d
  · subst d
    rw [h c hc, zero_smul]
  · rw [bracket, (hind c d e j i b a).eq, sub_self, smul_zero]

variable [Fintype I]

theorem masked_derivation {E : S → I → I → R}
    (hlaw : ∀ c, UnitsLaw (E c)) (hind : ∀ c d, c ≠ d → Independent (E c) (E d))
    (s : Finset S) (p q v : S → ℂ) (h : ∀ c ∈ s, p c * q c = 0)
    (w : I → I → ℂ) (a b : I) :
    bracket (coupled w (mask E s p) (mask E s q)) (mask E s v a b) =
      alphabetBracket (mask E s (p * v)) (weighted w (mask E s q)) a b +
      alphabetBracket (mask E s (q * v)) (weighted (fun i j => w j i) (mask E s p)) a b := by
  apply bracket_coupled (masks_overlap hlaw hind s p v) (masks_overlap hlaw hind s q v)
  · apply disjoint_masks hind
    intro c hc
    rw [Pi.mul_apply, mul_right_comm, h c hc, zero_mul]
  · apply disjoint_masks hind
    intro c hc
    rw [Pi.mul_apply, mul_right_comm, mul_comm (q c), h c hc, zero_mul]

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
    compose (upperBlock F) (lowerBlock W G) = mixed (fun u v => W u.1 v.1) F G := by
  funext u v
  unfold compose
  rw [Fintype.sum_prod_type_right]
  simp [upperBlock, lowerBlock, mixed, Finset.smul_sum, ite_mul]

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
      ((g : ℂ) * r)⁻¹ • (swapSum (block A Sum.inl Sum.inl) (block B Sum.inl Sum.inl) * Ω) := by
  apply fourfold_commutator hA hB hAB hFG hP hp
  · rw [block_product]
    exact mixed_adjoint_zero _ F G Ω h0
  · rw [block_product]
    exact mixed_covariance hr _ (fun u v => hW u.1 v.1) F G Ω hF hG hind

end Walsh

section Fields
variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]

/-- Skew generator of (7.4) for the field X and the chosen phase. -/
def fieldPulse (c : ℂ) (X : R) : R := (-Complex.I) • (c • X + star (c • X))

theorem fieldPulse_skew (c : ℂ) (X : R) :
    star (fieldPulse c X) = -fieldPulse c X := by
  have hi : star Complex.I = -Complex.I := Complex.conj_I
  rw [fieldPulse, star_smul, star_neg, hi, neg_neg, star_add, star_star, add_comm, neg_smul, neg_neg]

theorem fieldPulse_i (X : R) : fieldPulse Complex.I X = X - star X := by
  have hi : star Complex.I = -Complex.I := Complex.conj_I
  rw [fieldPulse, star_smul, hi, neg_smul Complex.I (star X), ← sub_eq_add_neg, ← smul_sub,
    smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

omit [StarModule ℂ R] in
theorem fieldPulse_one (X : R) : fieldPulse 1 X = -Complex.I • (X + star X) := by
  rw [fieldPulse, one_smul]

/-- Before the real scalar factor 1/(2√2), each linear creation
block is a complex combination of the four physical pulses. -/
theorem field_to_creation (Q P : R) :
    complexPulse (fieldPulse Complex.I Q + fieldPulse 1 P)
      (fieldPulse 1 Q - fieldPulse Complex.I P) =
      (2 : ℂ) • (Q - Complex.I • P) := by
  rw [complexPulse, fieldPulse_i, fieldPulse_i, fieldPulse_one, fieldPulse_one, two_smul]
  simp only [neg_smul, smul_add, smul_sub, smul_neg, smul_smul, Complex.I_mul_I, one_smul]
  abel

end Fields

end FourierSchur.Collective

end
end

-- Dyadic
section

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
    p n d a i = 0 ∨ p n d a i = 1 := by
  unfold p
  split <;> simp

theorem q_binary (n : ℕ) (d : Fin n) (a i : Fin (2^n)) :
    q n d a i = 0 ∨ q n d a i = 1 := by
  unfold q
  split <;> simp

theorem left_unique (n : ℕ) (d : Fin n) (a b i : Fin (2^n)) :
    p n d a i ≠ 0 → p n d b i ≠ 0 → a = b := by
  simp only [p,ne_eq,ite_eq_right_iff, one_ne_zero, imp_false, not_not]
  intro ha hb
  exact Fin.ext (by omega)

theorem right_unique (n : ℕ) (d : Fin n) (a b i : Fin (2^n)) :
    q n d a i ≠ 0 → q n d b i ≠ 0 → a = b := by
  simp only [q,ne_eq,ite_eq_right_iff, one_ne_zero, imp_false, not_not]
  intro ha hb
  exact Fin.ext (by omega)

theorem disjoint (n : ℕ) (d : Fin n) (a b i : Fin (2^n)) :
    p n d a i * q n d b i = 0 := by
  unfold p q
  split <;> split <;> first | omega | simp

/-- The contribution of one level equals the difference of the two
    consecutive coarsenings. This identifies the highest differing bit. -/
theorem level_difference (n : ℕ) (i j : Fin (2^n)) (d : Fin n) :
    (∑ a : Fin (2^n), p n d a i * q n d a j) =
      (if i.val / 2^d.val < j.val / 2^d.val then (1:ℂ) else 0) -
      (if i.val / 2^(d.val+1) < j.val / 2^(d.val+1) then (1:ℂ) else 0) := by
  let a : Fin (2^n) := ⟨(i.val / 2^d.val) / 2,
    (Nat.div_le_self _ _).trans_lt ((Nat.div_le_self _ _).trans_lt i.isLt)⟩
  rw [Finset.sum_eq_single a]
  · rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    simp only [p,q,a]
    split_ifs <;> first | omega | simp
  · intro b _ hb
    have h : i.val / 2^d.val ≠ 2*b.val := by
      intro he
      apply hb
      apply Fin.ext
      simp only [a]
      omega
    simp [p,h]
  · simp

theorem triangular (n : ℕ) (i j : Fin (2^n)) :
    (if i < j then (1:ℂ) else 0) =
      ∑ d : Fin n, ∑ a : Fin (2^n), p n d a i * q n d a j := by
  let f : ℕ → ℂ := fun k => if i.val / 2^k < j.val / 2^k then 1 else 0
  calc
    _ = f 0 - f n := by
      simp [f,Nat.div_eq_of_lt i.isLt,Nat.div_eq_of_lt j.isLt]
    _ = ∑ d ∈ range n, (f d - f (d+1)) := (Finset.sum_range_sub' f n).symm
    _ = ∑ d : Fin n, (f d.val - f (d.val+1)) :=
      (Fin.sum_univ_eq_sum_range (fun d => f d - f (d+1)) n).symm
    _ = _ := Finset.sum_congr rfl (fun d _ => (level_difference n i j d).symm)

end FourierSchur.Dyadic

end
end

-- Moments
section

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
    groupCount K p * groupSize K p = 2 ^ p := by
  unfold groupCount groupSize groupBits
  rw [← pow_add, Nat.sub_add_cancel (min_le_left p _)]

theorem sparse_group_size {K p : ℕ} (h : K ≤ 2 ^ p) : groupSize K p = 1 := by
  have hc : Nat.clog 2 K ≤ p := Nat.clog_le_of_le_pow h
  simp [groupSize, groupBits, Nat.sub_eq_zero_of_le hc]

/-- Clipping does not lose letters under the Schur width and alphabet constraints. -/
theorem padded_capacity {K p j D n : ℕ} (hj : j ≤ D) (hD : D ≤ 2 ^ p)
    (hK : n ≤ K) (hshape : n ≤ j * D) :
    n ≤ 2 ^ p * groupSize K p := by
  unfold groupSize groupBits
  rcases le_total p (Nat.clog 2 K - p) with h | h
  · rw [min_eq_left h]
    exact hshape.trans (Nat.mul_le_mul (hj.trans hD) hD)
  · rw [min_eq_right h, ← pow_add]
    exact hK.trans ((Nat.le_pow_clog (by decide : 1 < 2) K).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))

theorem dyadic_upper {K : ℕ} (h : 1 ≤ K) : 2 ^ Nat.clog 2 K ≤ 2 * K := by
  rcases eq_or_lt_of_le h with h | h
  · subst K
    simp
  · have pos := Nat.clog_pos (by decide : 1 < 2) h
    have pred := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    calc
      2 ^ Nat.clog 2 K = 2 * 2 ^ (Nat.clog 2 K).pred := by
        rw [mul_comm, ← pow_succ]
        congr 1
        exact (Nat.succ_pred_eq_of_pos pos).symm
      _ ≤ 2 * K := Nat.mul_le_mul_left _ pred.le

theorem dense_capacity {K p : ℕ} (h : 2 ^ p ≤ K) :
    2 ^ p * groupSize K p ≤ 2 * K := by
  have hpc : p ≤ Nat.clog 2 K :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (h.trans (Nat.le_pow_clog (by decide : 1 < 2) K))
  have hs : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
  unfold groupSize groupBits
  rw [← pow_add]
  apply le_trans _ (dyadic_upper (hs.trans h))
  apply Nat.pow_le_pow_right (by decide)
  omega

/-- The max-b bound of (7.1), multiplied through by D to avoid a rounded quotient.
Here T is the integer cutoff ⌈L^C*⌉. -/
theorem alphabet_bound {K p D : ℕ} (T : ℕ) (hD : D ≤ 2 ^ p) :
    D * (2 * groupSize K p * T) ≤ 4 * max D K * T := by
  have hr : D * groupSize K p ≤ 2 * max D K := by
    rcases le_total (2 ^ p) K with h | h
    · exact (Nat.mul_le_mul_right _ hD).trans
        ((dense_capacity h).trans (Nat.mul_le_mul_left _ (le_max_right D K)))
    · rw [sparse_group_size h, mul_one]
      omega
  calc
    _ = 2 * (D * groupSize K p) * T := by ring
    _ ≤ 2 * (2 * max D K) * T := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)
    _ = _ := by ring

def slots (K p h : ℕ) : ℕ := if 2 ^ p ≤ K then groupCount K p else h * K

/-- Weighted call count including all controlled calls in Algorithm 7.2.
The number of compiled pulses M may include repetitions of Algorithm 7.1. -/
theorem pulse_call_weight (K p h T M q : ℕ) :
    M * q * slots K p h * (2 * groupSize K p * T)^2 ≤
      K * (4 * (2 + h) * M * q * T^2) := by
  have hslots : slots K p h * (groupSize K p)^2 ≤ (2 + h) * K := by
    unfold slots
    split
    next hK =>
      rw [sq, ← mul_assoc, group_partition]
      exact (dense_capacity hK).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    next hK =>
      rw [sparse_group_size (le_of_not_ge hK), one_pow, mul_one]
      exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  calc
    _ = (slots K p h * (groupSize K p)^2) * (4 * M * q * T^2) := by ring
    _ ≤ ((2+h) * K) * (4 * M * q * T^2) := Nat.mul_le_mul_right _ hslots
    _ = _ := by ring

/-- Any sparse-address table that can only acquire addresses from the active group list
stays within the allocated space, also when some previously active modes vanish. -/
theorem sparse_table {ι : Type*} [DecidableEq ι] {K h : ℕ}
    (table active : ℕ → Finset ι) (he : table 0 = ∅)
    (hadd : ∀ i < h, table (i + 1) ⊆ table i ∪ active i)
    (hbound : ∀ i < h, (active i).card ≤ K) : (table h).card ≤ h * K := by
  suffices ∀ i ≤ h, (table i).card ≤ i * K from this h le_rfl
  intro i
  induction i with
  | zero => simp [he]
  | succ i ih =>
    intro hi
    rw [Nat.succ_mul]
    have lt : i < h := hi
    exact (card_le_card (hadd i lt)).trans
      ((card_union_le _ _).trans (Nat.add_le_add (ih lt.le) (hbound i lt)))

theorem good_length {k r T w : ℕ} (hT : 1 ≤ T)
    (hk : k ≤ 2 * r * w) (hw : w ≤ r * T) : k ≤ (2 * r * T)^2 := by
  calc
    _ ≤ 2 * r * (r * T) := hk.trans (Nat.mul_le_mul_left _ hw)
    _ ≤ 2 * r * (r * T) * (2 * T) := Nat.le_mul_of_pos_right _ (by omega)
    _ = _ := by ring

/-- Matrix norm margin before and after digital rounding. -/
theorem grouped_promise {z t q T e : ℝ} (hz : 0 ≤ z) (hbound : z ≤ T)
    (ht : |t| ≤ 1) (hq : 0 < q) (hq' : 2*T ≤ q) (he : e ≤ 1/2) :
    |t| * z / q ≤ 1/2 ∧ |t| * z / q + e ≤ 1 := by
  have h : |t| * z / q ≤ 1/2 := by
    rw [div_le_iff₀ hq]
    linarith [mul_le_of_le_one_left hz ht]
  exact ⟨h, by linarith⟩

end Routing

section Error

variable {ι E : Type*} [NormedAddCommGroup E]

/-- The parity average in §7 for a padded contraction applied to an input
supported in the original alphabet. Each surviving summand is indexed by its
created letter. The outside summands have odd parity on the first word. -/
theorem parity_average [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    (V : E →ₗ[ℝ] E) (x : ι → E) (S : Finset ι)
    (hsign : ∀ i, V (x i) = if i ∈ S then x i else -x i) :
    (∑ i, x i) + V (∑ i, x i) = (∑ i ∈ S, x i) + ∑ i ∈ S, x i := by
  rw [map_sum, ← sum_add_distrib]
  calc
    _ = ∑ i ∈ (univ.filter fun i => i ∈ S), (x i + x i) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [hsign, hi]
    _ = _ := by simp [sum_add_distrib]

/-- Spectral Markov estimate in finite sectors. The real observable value y
dominates the largest bad-group parameter (width/r or coordinate norm).
The right side is the squared norm of the 2L-th moment on the whole state. -/
theorem moment_tail (L : ℕ) (B S : Finset ι) (hB : B ⊆ S)
    (x : ι → E) (y : ι → ℝ) {T : ℝ} (hT : 0 ≤ T) (hbad : ∀ i ∈ B, T ≤ y i) :
    T ^ (4 * L) * (∑ i ∈ B, ‖x i‖ ^ 2) ≤
      ∑ i ∈ S, (y i ^ (2 * L) * ‖x i‖) ^ 2 := by
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hB (fun i _ _ => sq_nonneg _))
  apply sum_le_sum
  intro i hi
  rw [mul_pow, ← pow_mul, show 2 * L * 2 = 4 * L by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT (hbad i hi) _) (sq_nonneg _)

/-- Algorithm 7.2 only has to approximate the promised subspace. A unitary
extension on bad sectors adds at most twice their amplitude. -/
theorem total_pulse_error [NormedSpace ℝ E] (A B : E →ₗᵢ[ℝ] E)
    (good bad : E) {δ : ℝ} (hg : ‖A good - B good‖ ≤ δ) :
    ‖A (good + bad) - B (good + bad)‖ ≤ δ + 2 * ‖bad‖ := by
  rw [map_add, map_add, add_sub_add_comm]
  apply (norm_add_le _ _).trans
  apply add_le_add hg
  simpa [two_mul] using (norm_sub_le (A bad) (B bad))

/-- Algorithm 7.1: per-pulse estimates are needed only on the ideal intermediate
states. The bound includes the seed and vacuum if those are components of E. -/
theorem compiled_error {M : ℕ} (exactState actual : ℕ → E) (pulse : ℕ → E → E)
    (δ : ℕ → ℝ) (he : actual 0 = exactState 0)
    (hstep : ∀ i < M, actual (i+1) = pulse i (actual i))
    (hiso : ∀ i < M, ∀ x y, ‖pulse i x - pulse i y‖ ≤ ‖x-y‖)
    (herr : ∀ i < M, ‖pulse i (exactState i) - exactState (i+1)‖ ≤ δ i) :
    ‖actual M - exactState M‖ ≤ ∑ i ∈ range M, δ i := by
  suffices ∀ j ≤ M, ‖actual j - exactState j‖ ≤ ∑ i ∈ range j, δ i from this M le_rfl
  intro j
  induction j with
  | zero => simp [he]
  | succ j ih =>
    intro hj
    rw [hstep j hj, sum_range_succ]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (pulse j (exactState j)) _).trans
    exact add_le_add ((hiso j hj _ _).trans (ih (Nat.le_of_lt hj))) (herr j hj)

end Error

section Design

/-- Entry of the degree-u moment operator U^⊗u ⊗ conjugate(U)^⊗u.
Indices i,k form the row, j,l the column. -/
def momentEntry {ι : Type*} {u : ℕ} (U : ι → ι → ℂ)
    (i k j l : Fin u → ι) : ℂ :=
  (∏ a, U (i a) (j a)) * star (∏ a, U (k a) (l a))

theorem moment_entry_formula {ι : Type*} {u : ℕ} (U : ι → ι → ℂ)
    (i k j l : Fin u → ι) :
    momentEntry U i k j l = ∏ a, U (i a) (j a) * star (U (k a) (l a)) := by
  simp [momentEntry, prod_mul_distrib, star_prod]

/-- Testing a moment bound on two unit vectors. The vectors are standard
matrix units when the Hilbert space is given its Hilbert-Schmidt structure. -/
theorem test_moment_channel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ν haar : E → E) (x y : E) {δ : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : ∀ v, ‖ν v - haar v‖ ≤ δ * ‖v‖) :
    ‖inner ℂ y (ν x) - inner ℂ y (haar x)‖ ≤ δ := by
  rw [← inner_sub_right]
  apply (norm_inner_le_norm _ _).trans
  simpa [hx, hy] using h x

/-- H.2: replacing Haar by an entrywise approximate design in a finite
monomial expansion costs coefficient ℓ¹ mass times design tolerance. -/
theorem design_replacement {α : Type*} (s : Finset α) (c ν haar : α → ℂ)
    {δ : ℝ} (h : ∀ i ∈ s, ‖ν i - haar i‖ ≤ δ) :
    ‖(∑ i ∈ s, c i * ν i) - ∑ i ∈ s, c i * haar i‖ ≤
      (∑ i ∈ s, ‖c i‖) * δ := by
  rw [← sum_sub_distrib, sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (h i hi) (norm_nonneg _)

end Design

section Initial

variable {β α ι E : Type*} [Fintype β] [DecidableEq β] [DecidableEq ι]

/-- The expansion on the left of (H.2), allowing operator-valued coefficients. -/
def permutationExpansion [AddCommMonoid E] (c : Equiv.Perm β → E) (i k : β → ι) : E :=
  ∑ σ, if ∀ j, i j = k (σ j) then c σ else 0

/-- Disjoint test blocks isolate exactly one operator coefficient. -/
theorem isolate [AddCommMonoid E] (c : Equiv.Perm β → E) (π : Equiv.Perm β)
    (i : β → ι) (hi : Function.Injective i) :
    permutationExpansion c i (i ∘ π.symm) = c π := by
  unfold permutationExpansion
  rw [sum_eq_single π]
  · simp
  · intro σ _ hne
    apply if_neg
    intro hall
    apply hne
    ext j
    have h := hi (hall j)
    exact (π.symm_apply_eq.mp h.symm)
  · simp

/-- The second formula of (H.2), cleared of the denominator a^b. An injection
e labels the b pairwise disjoint test sets, each of cardinality a. -/
theorem isolate_average [Fintype α] [AddCommMonoid E] (c : Equiv.Perm β → E)
    (π : Equiv.Perm β) (e : β × α ↪ ι) :
    (∑ z : β → α, permutationExpansion c (fun j => e (j,z j))
      ((fun j => e (j,z j)) ∘ π.symm)) =
      (Fintype.card α ^ Fintype.card β) • c π := by
  calc
    _ = ∑ _ : β → α, c π := by
      apply sum_congr rfl
      intro z _
      apply isolate
      intro j k h
      exact congrArg Prod.fst (e.injective h)
    _ = _ := by simp

end Initial

section Coefficients

/-- Normalization step of (H.2), with k = |π|. C collects the reordering
and cycle factors. Multiplying by r^k keeps the dependence explicit. -/
theorem normalize_cycle {a r s C v : ℝ} {b k : ℕ}
    (hbk : k ≤ b) (ha : 0 < a) (hr : 0 < r) (hs : 0 ≤ s)
    (hC : 0 ≤ C) (hsize : s ≤ 2 * b * a)
    (hcycle : (a * r)^b * v ≤ C * s^b * r^(b-k)) :
    v * r^k ≤ C * (2 * b : ℝ)^b := by
  apply le_of_mul_le_mul_left _ (show 0 < (a*r)^b by positivity)
  calc
    _ = (a*r)^b * v * r^k := by ring
    _ ≤ C * s^b * r^(b-k) * r^k :=
      mul_le_mul_of_nonneg_right hcycle (by positivity)
    _ = C * s^b * r^b := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hbk]
    _ ≤ C * (2 * b * a)^b * r^b := by gcongr
    _ = _ := by rw [mul_pow, mul_pow]; ring

/-- Loop accounting after endpoint reconnection and the group-index tour. -/
theorem loop_weight {r g : ℝ} {p v loops components u : ℕ}
    (hr : 1 ≤ r) (hg : 1 ≤ g)
    (hpos : loops ≤ p + v + 1) (hgroups : components ≤ 2*u + 1) :
    r^loops * g^components / (r^p * r^v) ≤ (r*g) * g^(2*u) := by
  have hr' : 0 < r := by linarith
  have hg' : 0 < g := by linarith
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ r^(p+v+1) * g^(2*u+1) := by gcongr
    _ = _ := by rw [pow_succ, pow_succ, pow_add]; ring

/-- Independent diagonal signs identify repeated visits to one group index.
Use the unnormalized sum so that the equality also works for a singleton alphabet. -/
def signAt {ι : Type*} (z : ι → Bool) (i : ι) : ℝ := if z i then -1 else 1

theorem diagonal_sign_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (∑ z : ι → Bool, signAt z i * signAt z j) =
      if i = j then (Fintype.card (ι → Bool) : ℝ) else 0 := by
  by_cases h : i = j
  · subst j
    have hs : ∀ z : ι → Bool, signAt z i * signAt z i = 1 := by
      intro z
      unfold signAt
      split <;> simp
    simp [hs]
  rw [if_neg h]
  let flip (z : ι → Bool) := fun k => if k = i then !(z k) else z k
  have inv : Function.Involutive flip := by
    intro z
    ext k
    by_cases hk : k = i <;> simp [flip, hk]
  have hh := Equiv.sum_comp (inv.toPerm flip) (fun z => signAt z i * signAt z j)
  have hs : ∀ z, signAt ((inv.toPerm flip) z) i *
      signAt ((inv.toPerm flip) z) j = -(signAt z i * signAt z j) := by
    intro z
    change signAt (flip z) i * signAt (flip z) j = _
    cases hc : z i <;> cases hj : z j <;> simp [signAt, flip, Ne.symm h, hc, hj]
  simp_rw [hs, sum_neg_distrib] at hh
  linarith

/-- The Hilbert-space sum norm in (H.1) controls the trace (squared form). -/
theorem trace_energy {E ι : Type*} [NormedAddCommGroup E] [Fintype ι] (P : ι → ι → E) :
    ‖∑ i, P i i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ∑ j, ‖P i j‖ ^ 2 := by
  calc
    _ ≤ (∑ i, ‖P i i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (Fintype.card ι : ℝ) * (∑ i, ‖P i i‖ ^ 2) := by
      simpa using (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => ‖P i i‖))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro i _
      exact single_le_sum (f := fun j => ‖P i j‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

end Coefficients

section Propagation

/-- Quantitative bootstrap of the weighted coefficient recurrence in H.3.
A total absolute duration at most 1/(2+16R) suffices. -/
theorem coefficient_propagation {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    {h : ℕ} (v : ℕ → ℝ) (hinit : v 0 ≤ R) (hnn : ∀ i, 0 ≤ v i)
    (hstep : ∀ i < h, v (i+1) ≤ (1+T) * v i * Real.exp (4*T*v i))
    (hsmall : h * (T * (1+8*R)) ≤ 1/2) : ∀ i ≤ h, v i ≤ 2*R := by
  let a := T * (1+8*R)
  have ha : 0 ≤ a := by unfold a; positivity
  have hcap : ∀ i ≤ h, R * Real.exp (i * a) ≤ 2 * R := by
    intro i hi
    have hs : (i : ℝ) * a ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) ha).trans hsmall
    have hexp : Real.exp (1/2) ≤ 2 := by
      exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
        (by norm_num)
    have hle := (Real.exp_le_exp.mpr hs).trans hexp
    rw [mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hle hR.le
  suffices ∀ i ≤ h, v i ≤ R * Real.exp (i * a) from
    fun i hi => (this i hi).trans (hcap i hi)
  intro i
  induction i with
  | zero => simpa using fun _ : 0 ≤ h => hinit
  | succ i ih =>
    intro hi
    have hprev := ih (Nat.le_of_lt hi)
    have hv := hprev.trans (hcap i (Nat.le_of_lt hi))
    have hfac : 1+T ≤ Real.exp T := by simpa [add_comm] using Real.add_one_le_exp T
    have hvi := hnn i
    calc
      _ ≤ (1+T) * v i * Real.exp (4*T*v i) := hstep i hi
      _ ≤ Real.exp T * (R * Real.exp (i*a)) * Real.exp (4*T*(2*R)) := by gcongr
      _ = _ := by
        rw [show (↑(i+1) : ℝ) * a = T + i*a + 4*T*(2*R) by unfold a; push_cast; ring,
          Real.exp_add, Real.exp_add]
        ring

/-- The first defect rule (H.4). E maps a truncated polynomial to its
entry vector on the initial state, and W is the polynomial weight. -/
theorem defect_product {P E : Type*} [NormedAddCommGroup E]
    (eval : P → E) (W : P → ℝ) (A B : E → E) (a b : P → P)
    {δA δB normA weightB : ℝ} (hA : 0 ≤ normA) (hδ : 0 ≤ δA)
    (hlip : ∀ x y, ‖A x - A y‖ ≤ normA * ‖x-y‖)
    (ha : ∀ p, ‖A (eval p) - eval (a p)‖ ≤ δA * W p)
    (hb : ∀ p, ‖B (eval p) - eval (b p)‖ ≤ δB * W p)
    (hw : ∀ p, W (b p) ≤ weightB * W p) (p : P) :
    ‖A (B (eval p)) - eval (a (b p))‖ ≤ (normA*δB + weightB*δA) * W p := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (A (eval (b p))) _).trans
  calc
    _ ≤ normA * (δB * W p) + δA * (weightB * W p) :=
      add_le_add ((hlip _ _).trans (mul_le_mul_of_nonneg_left (hb p) hA))
        ((ha (b p)).trans (mul_le_mul_of_nonneg_left (hw p) hδ))
    _ = _ := by ring

/-- The summation loss in the pinching defect rule (H.4). -/
theorem defect_pinching {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (A B : ι → E) {δ : ℝ} (h : ∀ i, ‖A i - B i‖ ≤ δ) :
    ‖(∑ i, A i) - ∑ i, B i‖ ≤ Fintype.card ι * δ := by
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  simpa using (sum_le_sum (s := univ) (fun i _ => h i))

/-- Passage from the weak truncation estimate to the norm of the exact
trace vector. The argument only needs a one-sided bound on the real part. -/
theorem weak_to_strong {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w : E) {e : ℝ} (he : 0 ≤ e) (hdefect : inner ℝ v (v-w) ≤ e^2) :
    ‖v‖ ≤ ‖w‖ + e := by
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hdefect
  by_contra! hn
  have hlarge : e < ‖v‖ := lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg _)) hn
  nlinarith [real_inner_le_norm v w, mul_lt_mul_of_pos_left hn (he.trans_lt hlarge),
    mul_le_mul_of_nonneg_left hlarge.le he]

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
    ‖f t - f 0‖ ≤ t * Real.exp (t*z) * δ := by
  have hbd : ∀ v ∈ Set.Ico 0 t, ‖U v (D (p v))‖ ≤ δ * Real.exp (t*z) := by
    intro v hv
    apply (hu v _).trans
    apply (hD _).trans
    apply mul_le_mul_of_nonneg_left _ hδ
    exact (hp v ⟨hv.1, hv.2.le⟩).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hv.2.le hz))
  apply (norm_image_sub_le_of_norm_deriv_le_segment'
    (fun v hv => (hd v hv).hasDerivWithinAt) hbd t (Set.right_mem_Icc.mpr ht)).trans
  exact le_of_eq (by ring)

/-- A per-step factor c for the accumulated (H.4) defects gives c^h times
the initial truncation estimate. -/
theorem defect_iteration {h m : ℕ} {c R : ℝ} (hc : 0 ≤ c)
    (δ : ℕ → ℝ) (hinit : δ 0 ≤ c / R^m)
    (hstep : ∀ i < h, δ (i+1) ≤ c * δ i) :
    δ h ≤ c^(h+1) / R^m := by
  suffices ∀ i ≤ h, δ i ≤ c^(i+1) / R^m from this h le_rfl
  intro i
  induction i with
  | zero => simpa using fun _ : 0 ≤ h => hinit
  | succ i ih =>
    intro hi
    apply (hstep i hi).trans
    apply (mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hi)) hc).trans
    rw [← mul_div_assoc, pow_succ c (i+1), mul_comm c]

/-- Replace successive factors in the weak error term. Each d i is a
generator defect applied to the corresponding truncated suffix. -/
theorem trace_replacement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (v w : E) (B d : Fin n → E) {C δ e : ℝ}
    (hC : 0 ≤ C) (he : 0 ≤ e)
    (hid : inner ℝ v (v-w) = ∑ i, inner ℝ (B i) (d i))
    (hB : ∀ i, ‖B i‖ ≤ C) (hd : ∀ i, ‖d i‖ ≤ δ)
    (hbudget : n * (C*δ) ≤ e^2) :
    ‖v‖ ≤ ‖w‖ + e := by
  apply weak_to_strong v w he
  rw [hid]
  calc
    _ ≤ ∑ _ : Fin n, C * δ := by
      apply sum_le_sum
      intro i _
      exact (real_inner_le_norm _ _).trans (mul_le_mul (hB i) (hd i) (norm_nonneg _) hC)
    _ = n * (C*δ) := by simp
    _ ≤ _ := hbudget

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
    ‖u M - v M‖ ≤ M * (δ + 2 * (B / T^(2*L))) := by
  have htail : ∀ i < M, ‖bad i‖ ≤ B / T^(2*L) := by
    intro i hi
    rw [le_div_iff₀ (by positivity)]
    have h := (moment_tail L (A i) (S i) (hs i hi) (x i) (y i) hT.le
      (ha i hi)).trans (hmoment i hi)
    rw [← horth i hi] at h
    apply le_of_sq_le_sq _ hB
    rw [mul_pow, ← pow_mul, show 2*L*2 = 4*L by ring, mul_comm]
    exact h
  have hlocal : ∀ i < M, ‖compiled i (v i) - v (i+1)‖ ≤ δ + 2 * (B / T^(2*L)) := by
    intro i hi
    rw [hv i hi, hsplit i hi]
    exact (total_pulse_error (compiled i) (ideal i) (good i) (bad i) (hg i hi)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (htail i hi) (by norm_num)))
  have hiso : ∀ i < M, ∀ a b, ‖compiled i a - compiled i b‖ ≤ ‖a-b‖ := by
    intro i _ a b
    rw [← map_sub, LinearIsometry.norm_map]
  simpa [mul_add] using compiled_error (M := M) v u (fun i => compiled i)
    (fun _ => δ + 2 * (B / T^(2*L))) hinit hu hiso hlocal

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
    design ≤ 2 * (r*g) * C * g^(2*u) := by
  have hr' : 0 < r := by linarith
  have hg' : 0 < g := by linarith
  have hsum : (∑ i ∈ S, d i) ≤ C * ((r*g) * g^(2*u)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hc (by positivity))
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    exact (le_abs_self _).trans ((hd i hi).trans
      (mul_le_mul_of_nonneg_left (loop_weight hr hg (hl i hi) (hk i hi)) (hw i hi)))
  have h := (le_abs_self _).trans he
  linarith

end Assembly

section Paired

variable {ι : Type*} [Fintype ι]

/-- One selected site from each word. Other tensor factors can be held
fixed when taking amplitudes. -/
def paired (U V x : ι → ι → ℂ) (i j : ι) : ℂ :=
  ∑ a, ∑ b, U i a * V j b * x a b

def swapped (x : ι → ι → ℂ) (i j : ι) : ℂ := x j i

theorem swap_invariant (U x : ι → ι → ℂ) :
    swapped (paired U U x) = paired U U (swapped x) := by
  funext i j
  unfold swapped paired
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [mul_comm (U j b)]

variable [DecidableEq ι]

def contracted (x : ι → ι → ℂ) (i j : ι) : ℂ :=
  if i = j then ∑ a, x a a else 0

theorem paired_trace (U V x : ι → ι → ℂ)
    (hcol : ∀ a b, (∑ i, U i a * V i b) = if a = b then 1 else 0) :
    (∑ i, paired U V x i i) = ∑ i, x i i := by
  unfold paired
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  simp [← sum_mul, hcol]

/-- Dual paired basis invariance of the contraction interaction. The two
orthogonality identities hold for V = conjugate(U), U unitary. -/
theorem contraction_invariant (U V x : ι → ι → ℂ)
    (hcol : ∀ a b, (∑ i, U i a * V i b) = if a = b then 1 else 0)
    (hrow : ∀ i j, (∑ a, U i a * V j a) = if i = j then 1 else 0) :
    contracted (paired U V x) = paired U V (contracted x) := by
  funext i j
  change (if i = j then ∑ a, paired U V x a a else 0) = _
  rw [paired_trace U V x hcol]
  unfold paired contracted
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  rw [← sum_mul, hrow]
  simp

/-- Coherent seed cleanup. B is the controlled preparation on the data,
and the seed amplitudes are retained throughout the ideal step. -/
theorem seed_cleanup {E ζ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : ζ → E ≃ₗᵢ[ℂ] E) (a : ζ → ℂ) (evolve : E →ₗ[ℂ] E)
    (h : ∀ z x, evolve (B z x) = B z (evolve x)) (x : E) :
    (fun z => (B z).symm (evolve (a z • B z x))) =
    (fun z => a z • evolve x) := by
  funext z
  simp [h]

end Paired

end
end FourierSchur.Moments

end

-- Transport
section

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
    node a b p j = (a+b)/2 + (a-b)/2 * Real.cos (θ p j) := by
  rw [node, Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  ring

theorem fourier_vanish {N k : ℕ} (hk : 0 < k) (hl : k < N) :
    (∑ j ∈ range N, Complex.exp (2 * Real.pi * Complex.I * k / N) ^ j) = 0 := by
  have hn : N ≠ 0 := by omega
  have hnc : (N : ℂ) ≠ 0 := by exact_mod_cast hn
  let z := 2 * Real.pi * Complex.I * k / N
  have hz : Complex.exp z ≠ 1 := by
    rw [Ne, show z = 2 * Real.pi * Complex.I * k / N from rfl,
      Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hn]
    exact Nat.not_dvd_of_pos_of_lt hk hl
  have hpow : Complex.exp z ^ N = 1 := by
    rw [← Complex.exp_nat_mul, show (N : ℂ) * z = k * (2 * Real.pi * Complex.I) by
      dsimp [z]; field_simp, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hz)
  rw [geom_sum_mul, hpow, sub_self]

theorem alternating_cos {p k : ℕ} (hk : k < p) :
    (∑ j ∈ range (2*p), (-1 : ℝ) ^ j * Real.cos (k * θ p j)) = 0 := by
  have h := congrArg Complex.re (fourier_vanish (N := 2*p) (k := p+k) (by omega) (by omega))
  rw [Complex.re_sum, Complex.zero_re] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro j _
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [← Complex.exp_nat_mul]
  rw [show (j : ℂ) * (2 * Real.pi * Complex.I * ((p+k : ℕ) : ℂ) / ((2*p : ℕ) : ℂ)) =
      j * (Real.pi * Complex.I) + ((k * θ p j : ℝ) : ℂ) * Complex.I by
    simp only [θ, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Nat.cast_mul,
      Nat.cast_add, Nat.cast_ofNat]
    field_simp]
  rw [Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
    ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem cos_product (k : ℕ) (x : ℝ) :
    Real.cos (k*x) * Real.cos x =
      (Real.cos ((k+1 : ℕ)*x) + Real.cos ((if k = 0 then 1 else k-1 : ℕ)*x))/2 := by
  cases k with
  | zero => simp
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero _), Nat.succ_sub_one]
    push_cast
    rw [show ((n : ℝ)+1+1)*x = (n+1)*x + x by ring,
        show (n : ℝ)*x = (n+1)*x - x by ring, Real.cos_add, Real.cos_sub]
    ring

theorem alternating_power (a b : ℝ) (p d k : ℕ) (h : d+k < p) :
    (∑ j ∈ range (2*p),
      (-1 : ℝ)^j * Real.cos (k * θ p j) * (node a b p j)^d) = 0 := by
  induction d generalizing k with
  | zero => simpa using alternating_cos (p := p) (k := k) (by omega)
  | succ d ih =>
    have h₁ := ih k (by omega)
    have h₂ := ih (k+1) (by omega)
    have h₃ := ih (if k = 0 then 1 else k-1) (by split <;> omega)
    refine Eq.trans ?_ (show (a+b)/2 * (∑ j ∈ range (2*p),
        (-1 : ℝ)^j * Real.cos (k * θ p j) * (node a b p j)^d) +
        (a-b)/4 * ((∑ j ∈ range (2*p),
          (-1 : ℝ)^j * Real.cos ((k+1 : ℕ) * θ p j) * (node a b p j)^d) +
        (∑ j ∈ range (2*p),
          (-1 : ℝ)^j * Real.cos ((if k = 0 then 1 else k-1 : ℕ) * θ p j) * (node a b p j)^d)) = 0 by
      rw [h₁, h₂, h₃]; ring)
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    linear_combination
      (-1 : ℝ)^j * Real.cos (k * θ p j) * (node a b p j)^d * node_affine a b p j +
      ((a-b)/2 * (-1 : ℝ)^j * (node a b p j)^d) * cos_product k (θ p j)

theorem alternating_polynomial (a b : ℝ) {p : ℕ} {P : ℝ[X]} (h : P.natDegree < p) :
    (∑ j ∈ range (2*p), (-1 : ℝ)^j * P.eval (node a b p j)) = 0 := by
  simp_rw [Polynomial.eval_eq_sum_range' h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d hd => ?_
  have e := alternating_power a b p d 0 (by simpa using Finset.mem_range.mp hd)
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at e
  simp_rw [mul_left_comm ((-1 : ℝ) ^ _) (P.coeff d), ← Finset.mul_sum, e, mul_zero]

theorem reflected_node (a b : ℝ) {p j : ℕ} (hp : 0 < p) (hj : j ≤ 2*p) :
    node a b p (2*p-j) = node a b p j := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have hθ : θ p (2*p-j) = 2 * Real.pi - θ p j := by
    unfold θ
    rw [Nat.cast_sub hj]
    push_cast
    field_simp
  rw [node_affine, node_affine, hθ, Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
  ring

theorem reflected_sign {p j : ℕ} (hj : j ≤ 2*p) :
    (-1 : ℝ)^(2*p-j) = (-1 : ℝ)^j := by
  apply mul_right_cancel₀ (show (-1 : ℝ)^j ≠ 0 by simp)
  rw [← pow_add, Nat.sub_add_cancel hj, pow_mul, ← pow_add, ← two_mul, pow_mul]
  norm_num

theorem paired_sum (f : ℕ → ℝ) {p : ℕ} (hp : 0 < p)
    (hf : ∀ j ≤ 2*p, f (2*p-j) = f j) :
    (∑ j ∈ range (2*p), f j) =
       f 0 + f p + 2 * ∑ j ∈ range (p-1), f (j+1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [two_mul, Finset.sum_range_add, Finset.sum_range_succ' f,
      Finset.sum_range_succ' (fun j => f (n.succ+j)), Nat.succ_sub_one, Nat.add_zero]
  have h : (∑ j ∈ range n, f (n.succ + (j+1))) =
      ∑ j ∈ range n, f (j+1) := by
    rw [← Finset.sum_range_reflect (fun j => f (n.succ + (j+1)))]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hlt := Finset.mem_range.mp hj
    exact (show f (n.succ + (n - 1 - j + 1)) = f (2 * n.succ - (j+1)) by congr 1; omega).trans
      (hf (j+1) (by omega))
  rw [h]
  ring

/-- Alternating sum over the p-1 internal nodes in equation (6.5). -/
def increment (f : ℝ → ℝ) (a b : ℝ) (p : ℕ) : ℝ :=
  2 * ∑ j ∈ range (p-1), (-1 : ℝ)^j * f (node a b p (j+1))

/-- The full polynomial identity (6.4), including both endpoints. -/
theorem eq_6_4 (a b : ℝ) {p : ℕ} (hp : Odd p) (P : ℝ[X]) (hP : P.natDegree < p) :
    P.eval b - P.eval a + increment P.eval a b p = 0 := by
  have hp' : 0 < p := by omega
  have hp'' : (p : ℝ) ≠ 0 := by positivity
  have h0 : node a b p 0 = a := by simp [node, θ]
  have h1 : node a b p p = b := by
    rw [node_affine, θ, mul_div_cancel_right₀ _ hp'', Real.cos_pi]
    ring
  have h := alternating_polynomial a b hP
  rw [paired_sum (fun j => (-1 : ℝ)^j * P.eval (node a b p j)) hp'
        (fun j hj => by rw [reflected_sign hj, reflected_node a b hp' hj]), h0, h1,
        hp.neg_one_pow, pow_zero, one_mul] at h
  simp only [pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib] at h
  unfold increment
  linarith

/-- The remainder is required only along the parameter segment. -/
def LocalApprox (f : ℝ → ℝ) (p : ℕ) (E a b : ℝ) : Prop :=
  ∃ P : ℝ[X], P.natDegree < p ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
    |f (a + (b-a) * t) - P.eval (a + (b-a) * t)| ≤ E

theorem piece_error (f : ℝ → ℝ) {p : ℕ} (hp : Odd p) {a b E : ℝ}
    (h : LocalApprox f p E a b) :
    |f b - f a + increment f a b p| ≤ 2 * p * E := by
  obtain ⟨P,hP,err⟩ := h
  have ha : |f a - P.eval a| ≤ E := by simpa using err 0 ⟨le_rfl, zero_le_one⟩
  have hb : |f b - P.eval b| ≤ E := by
    simpa using err 1 ⟨zero_le_one,le_rfl⟩
  have hj (j : ℕ) :
      |f (node a b p (j+1)) - P.eval (node a b p (j+1))| ≤ E := by
    apply err
    exact ⟨sq_nonneg _, by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)⟩
  have hi : |increment f a b p - increment P.eval a b p| ≤ 2 * ((p:ℝ)-1) * E := by
    unfold increment
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j ∈ range (p-1), E := by
        apply Finset.sum_le_sum
        intro j _
        rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hj j
      _ = ((p:ℝ)-1)*E := by
        have h1 : 1 ≤ p := by omega
        simp [nsmul_eq_mul, Nat.cast_sub h1]
  have he := eq_6_4 a b hp P hP
  rw [show f b - f a + increment f a b p =
       (f b - P.eval b) - (f a - P.eval a) + (increment f a b p - increment P.eval a b p) by
       linarith]
  refine (abs_add_le _ _).trans ?_
  have hs := abs_sub (f b - P.eval b) (f a - P.eval a)
  linarith

theorem total_error (f : ℝ → ℝ) (t : ℕ → ℝ) {m p : ℕ} (hp : Odd p)
    (h0 : f (t 0) = 0) {E : ℝ}
    (he : ∀ i < m, LocalApprox f p E (t i) (t (i+1))) :
    |f (t m) + ∑ i ∈ range m, increment f (t i) (t (i+1)) p| ≤ m * (2 * p * E) := by
  have hs : f (t m) + ∑ i ∈ range m, increment f (t i) (t (i+1)) p =
      ∑ i ∈ range m, (f (t (i+1)) - f (t i) + increment f (t i) (t (i+1)) p) := by
    rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun i => f (t i)), h0, sub_zero]
  rw [hs]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact (Finset.sum_le_sum (fun i hi => piece_error f hp (he i (Finset.mem_range.mp hi)))).trans_eq
    (by simp [nsmul_eq_mul])

def cis (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp [cis, add_mul, Complex.exp_add]

theorem cis_star (x : ℝ) : star (cis x) = cis (-x) := by
  simp [cis, ← Complex.exp_conj]

theorem cis_neg_mul (x : ℝ) : cis (-x) * cis x = 1 := by
  rw [← cis_add]
  simp [cis]

section Product
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Q (S : Matrix ι ι ℂ) : Matrix ι ι ℂ := Sᵀ * S

/-- Real source and target vectors make Q diagonal on input lines, with double phase. -/
theorem Q_on_line {S : Matrix ι ι ℂ} (hS : Sᴴ * S = 1)
    {v w : ι → ℂ} (hv : star v = v) (hw : star w = w)
    {x : ℝ} (h : S *ᵥ v = cis x • w) :
    Q S *ᵥ v = cis (2*x) • v := by
  have h1 : Sᴴ *ᵥ (S *ᵥ v) = v := by rw [mulVec_mulVec, hS, one_mulVec]
  rw [h, mulVec_smul] at h1
  have h2 := congrArg star h1
  rw [star_smul, star_mulVec, hw, hv, conjTranspose_conjTranspose, ← mulVec_transpose, cis_star] at h2
  have h3 : Sᵀ *ᵥ w = cis x • v := by
    rw [← h2, smul_smul, mul_comm, cis_neg_mul, one_smul]
  rw [Q, ← mulVec_mulVec, h, mulVec_smul, h3, smul_smul, two_mul, cis_add]

def signedQ (j : ℕ) (S : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  if Even j then Q S else (Q S)ᴴ

theorem signedQ_on_line (j : ℕ) {S : Matrix ι ι ℂ} (hS : Sᴴ * S = 1)
    {v w : ι → ℂ} (hv : star v = v) (hw : star w = w)
    {x : ℝ} (h : S *ᵥ v = cis x • w) :
    signedQ j S *ᵥ v = cis (2*((-1 : ℝ)^j * x)) • v := by
  have e := Q_on_line hS hv hw h
  unfold signedQ
  split
  next hj => rw [hj.neg_one_pow, one_mul, e]
  next hj =>
    have hsym : (Q S)ᵀ = Q S := by simp [Q, Matrix.transpose_mul]
    have hstar := congrArg star e
    rw [star_mulVec, hv, ← mulVec_transpose, ← conjTranspose_transpose_eq_transpose_conjTranspose,
      hsym, star_smul, hv, cis_star] at hstar
    rw [(Nat.not_even_iff_odd.mp hj).neg_one_pow, neg_one_mul, mul_neg]
    exact hstar

/-- Compose matrices in the order of application. -/
def sequence (A : ℕ → Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | i+1 => A i * sequence A i

theorem sequence_on_line (A : ℕ → Matrix ι ι ℂ) (v : ι → ℂ) (f : ℕ → ℝ)
    (h : ∀ i, A i *ᵥ v = cis (f i) • v) (m : ℕ) :
    sequence A m *ᵥ v = cis (∑ i ∈ range m, f i) • v := by
  induction m with
  | zero => simp [sequence, cis]
  | succ m ih =>
    rw [sequence, ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul, Finset.sum_range_succ, cis_add]

def piece (S : ℝ → Matrix ι ι ℂ) (a b : ℝ) (p : ℕ) : Matrix ι ι ℂ :=
  sequence (fun j => signedQ j (S (node a b p (j+1)))) (p-1)

def corrected (S : ℝ → Matrix ι ι ℂ) (t : ℕ → ℝ) (m p : ℕ) : Matrix ι ι ℂ :=
  S (t m) * sequence (fun i => piece S (t i) (t (i+1)) p) m

/-- Exact action of (6.5), for arbitrary subdivisions and phase functions. -/
theorem eq_6_5 {S : ℝ → Matrix ι ι ℂ} {v : ι → ℂ} {w : ℝ → ι → ℂ} {f : ℝ → ℝ}
    (hS : ∀ a, (S a)ᴴ * S a = 1) (hv : star v = v) (hw : ∀ a, star (w a) = w a)
    (h : ∀ a, S a *ᵥ v = cis (f a) • w a) (t : ℕ → ℝ) (m p : ℕ) :
    corrected S t m p *ᵥ v =
      cis (f (t m) + ∑ i ∈ range m, increment f (t i) (t (i+1)) p) • w (t m) := by
  have hp (a b : ℝ) : piece S a b p *ᵥ v = cis (increment f a b p) • v := by
    rw [piece, increment, Finset.mul_sum]
    apply sequence_on_line
    exact fun j => signedQ_on_line j (hS _) hv (hw _) (h _)
  rw [corrected, ← mulVec_mulVec, sequence_on_line _ _ _ (fun i => hp (t i) (t (i+1))),
      mulVec_smul, h, smul_smul, mul_comm, cis_add]

/-- Quantitative pointwise phase correction, conditional on local polynomial approximation. -/
theorem lemma_6_4_remainder {S : ℝ → Matrix ι ι ℂ} {v : ι → ℂ} {w : ℝ → ι → ℂ}
    {f : ℝ → ℝ} (hS : ∀ a, (S a)ᴴ * S a = 1) (hv : star v = v)
    (hw : ∀ a, star (w a) = w a) (h : ∀ a, S a *ᵥ v = cis (f a) • w a)
    (t : ℕ → ℝ) (m p : ℕ) (hp : Odd p) (h0 : f (t 0) = 0) {E : ℝ}
    (he : ∀ i < m, LocalApprox f p E (t i) (t (i+1))) :
    ∃ z : ℂ, corrected S t m p *ᵥ v = z • w (t m) ∧ ‖z - 1‖ ≤ 2 * m * p * E := by
  refine ⟨_, eq_6_5 hS hv hw h t m p, ?_⟩
  have ht := total_error f t hp h0 he
  rw [cis, mul_comm _ Complex.I]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs]
  linarith

end Product

/-- The parameter region of Appendix F. -/
def Ω (K : ℝ) : Set ℂ :=
  {z | (‖z‖ < 2 ∧ |z.im| < |z.re|) ∨ ‖z‖ < 1 / (8*K)}

/-- On each dyadic piece [a,2a] the interpolation disk is contained in Ω. -/
theorem dyadic_disk {a K : ℝ} (ha : |a| ≤ 1/2) {z : ℂ}
    (hz : ‖z - ((3*a/2:ℝ):ℂ)‖ < 3*|a|/4) : z ∈ Ω K := by
  have h : |(3*a/2 : ℝ)| = 3 * |a| / 2 := by
    rw [abs_div, abs_mul]; norm_num
  have hi := Complex.abs_im_le_norm (z - ((3*a/2:ℝ):ℂ))
  have hr := Complex.abs_re_le_norm (z - ((3*a/2:ℝ):ℂ))
  have hn := norm_add_le (z - ((3*a/2:ℝ):ℂ)) ((3*a/2:ℝ):ℂ)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, h] at hn
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at hi
  rw [Complex.sub_re, Complex.ofReal_re] at hr
  have ht := abs_sub_le (3*a/2) z.re 0
  rw [sub_zero, sub_zero, abs_sub_comm] at ht
  exact Or.inl ⟨by linarith, by linarith⟩

theorem final_disk {a K : ℝ} (hK : 0 < K) (ha : |a| ≤ 1/(32*K)) {z : ℂ}
    (hz : ‖z - ((a/2:ℝ):ℂ)‖ < 3*|a|/4) : z ∈ Ω K := by
  have hn := norm_add_le (z - ((a/2:ℝ):ℂ)) ((a/2:ℝ):ℂ)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at hn
  have h : 1/(8*K) = 4*(1/(32*K)) := by field_simp; norm_num
  right
  linarith [abs_nonneg a]

/-- Resolvent estimate used in both endpoint recursions in the proof of F.4. -/
theorem resolvent_lower {K μ j : ℝ} (hK : 0 < K) (hμ : |μ| ≤ 2*K) (hj : 1 ≤ j)
    {z : ℂ} (hz : z ∈ Ω K) : j/2 ≤ ‖(j : ℂ) + Complex.I * z * μ‖ := by
  have hr := Complex.abs_re_le_norm ((j : ℂ) + Complex.I * z * μ)
  have hi := Complex.abs_im_le_norm ((j : ℂ) + Complex.I * z * μ)
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, Complex.I_im, Complex.I_re, zero_mul, one_mul, zero_sub, mul_zero,
    sub_zero, zero_add, neg_mul, ← sub_eq_add_neg] at hr hi
  have hb := le_abs_self (j - z.im * μ)
  rcases hz with ⟨_,hs⟩|hs
  · have h : |z.im * μ| ≤ |z.re * μ| := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right hs.le (abs_nonneg _)
    linarith [le_abs_self (z.im * μ)]
  · have h : |z.im * μ| ≤ 1/4 := by
      rw [abs_mul]
      calc
        _ ≤ 1/(8*K) * (2*K) :=
          mul_le_mul ((Complex.abs_im_le_norm _).trans hs.le) hμ (abs_nonneg _) (by positivity)
        _ = _ := by field_simp; norm_num
    linarith [le_abs_self (z.im * μ)]

theorem resolvent_upper {K μ j : ℝ} (hK : 0 < K) (hμ : |μ| ≤ 2*K) (hj : 1 ≤ j)
    {z : ℂ} (hz : z ∈ Ω K) : ‖((j : ℂ) + Complex.I * z * μ)⁻¹‖ ≤ 2/j := by
  rw [norm_inv, ← inv_div]
  exact inv_anti₀ (by linarith) (resolvent_lower hK hμ hj hz)

open Filter Topology

section Endpoint
variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- A Cauchy estimate measured in endpoint distance yields a limiting value in
    any closed target (in particular the unitary group), retaining the same error. -/
theorem endpoint_limit {S : Set E} (hS : IsClosed S) {a C : ℝ} (ha : 0 < a)
    (f : ℝ → E) (hs : ∀ x ∈ Set.Ioc 0 a, f x ∈ S)
    (hf : ∀ x ∈ Set.Ioc 0 a, ∀ y ∈ Set.Ioc 0 a, ‖f x - f y‖ ≤ C*x + C*y) :
    ∃ u ∈ S, Tendsto f (𝓝[>] 0) (𝓝 u) ∧ ∀ x ∈ Set.Ioc 0 a, ‖f x - u‖ ≤ C*x := by
  have ht : Tendsto (fun x : ℝ => C*x) (𝓝[>] 0) (𝓝 0) := by
    have ht0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := C)).mul ht0
  have hall : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Set.Ioc 0 a := Ioc_mem_nhdsGT ha
  have hc : Cauchy (Filter.map f (𝓝[>] 0)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    let T := {x : ℝ | x ∈ Set.Ioc 0 a ∧ C*x < ε/2}
    have hT : T ∈ 𝓝[>] (0:ℝ) := hall.and (ht.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨f '' T, Filter.mem_map_iff_exists_image.mpr ⟨T,hT,Set.Subset.rfl⟩, ?_⟩
    rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩ _ ⟨y,⟨hy,hy'⟩,rfl⟩
    rw [dist_eq_norm]
    exact (hf x hx y hy).trans_lt (by linarith)
  obtain ⟨u,hu⟩ := cauchy_map_iff_exists_tendsto.mp hc
  refine ⟨u,hS.mem_of_tendsto hu (hall.mono hs),hu,fun x hx => ?_⟩
  have hp := (tendsto_const_nhds (x := C*x)).add ht
  rw [add_zero] at hp
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := f x)).sub hu).norm hp
    (hall.mono (hf x hx))

/-- At a finite pole a uniform derivative bound after removing the endpoint frame
    gives F.1's linear truncation error. -/
theorem finite_endpoint [NormedSpace ℝ E] {S : Set E} (hS : IsClosed S) {a C : ℝ} (ha : 0 < a)
    (hC : 0 ≤ C) (f : ℝ → E) (hs : ∀ x ∈ Set.Ioc 0 a, f x ∈ S)
    (hf : ∀ x ∈ Set.Ioc 0 a, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ Set.Ioc 0 a, ‖deriv f x‖ ≤ C) :
    ∃ u ∈ S, Tendsto f (𝓝[>] 0) (𝓝 u) ∧ ∀ x ∈ Set.Ioc 0 a, ‖f x - u‖ ≤ C*x := by
  refine endpoint_limit hS ha f hs fun x hx y hy => ?_
  refine ((convex_Ioc (0:ℝ) a).norm_image_sub_le_of_norm_deriv_le hf hb hy hx).trans ?_
  rw [Real.norm_eq_abs, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hx.1],by linarith [hy.1]⟩) hC

end Endpoint

section Flatness
variable {A : Type*} [Ring A]

def bracket (X Y : A) : A := X*Y - Y*X

theorem br_add_left (X Y Z : A) : bracket (X + Y) Z = bracket X Z + bracket Y Z := by
  simp only [bracket, add_mul, mul_add]; abel

theorem br_add_right (X Y Z : A) : bracket X (Y + Z) = bracket X Y + bracket X Z := by
  simp only [bracket, add_mul, mul_add]; abel

variable [Algebra ℝ A]

theorem br_smul_left (u : ℝ) (X Y : A) : bracket (u • X) Y = u • bracket X Y := by
  rw [bracket, smul_mul_assoc, mul_smul_comm, ← smul_sub, bracket]

theorem br_smul_right (u : ℝ) (X Y : A) : bracket X (u • Y) = u • bracket X Y := by
  rw [bracket, mul_smul_comm, smul_mul_assoc, ← smul_sub, bracket]

/-- Commuting coefficients of the logarithmic two-variable connection of F.2.
    Here P, Q, R are the three residues including the common factor h. -/
theorem binary_twist_flatness (N M P Q R : A) (hnm : bracket N M = 0)
    (hnq : bracket N Q = 0) (hpm : bracket P M = 0)
    (hnr : bracket (N + M) R = 0) (hp : bracket P (Q + R) = 0)
    (hq : bracket Q (P + R) = 0) {x y : ℝ} (hy : 0 < y) (hx : y < x) :
    bracket (N + y⁻¹ • P + (-(x-y)⁻¹) • R)
      (M + x⁻¹ • Q + (x-y)⁻¹ • R) = 0 := by
  have h₁ : bracket R M = bracket N R := by
    rw [br_add_left] at hnr
    rw [show bracket R M = -bracket M R by simp [bracket], eq_neg_of_add_eq_zero_left hnr]
  have h₂ : bracket P R = -bracket P Q := by
    rw [br_add_right] at hp
    exact eq_neg_of_add_eq_zero_right hp
  have h₃ : bracket R Q = -bracket P Q := by
    rw [br_add_right] at hq
    rw [show bracket R Q = -bracket Q R by simp [bracket], eq_neg_of_add_eq_zero_right hq]
    simp [bracket]
  have ht : y⁻¹ * x⁻¹ + -(y⁻¹ * (x-y)⁻¹) + (x-y)⁻¹ * x⁻¹ = 0 := by
    have hx' : 0 < x := hy.trans hx
    have hs : 0 < x-y := sub_pos.mpr hx
    field_simp
    ring
  simp only [br_add_left, br_add_right, br_smul_left, br_smul_right,
    hnm, hnq, hpm, h₁, h₂, h₃, show bracket R R = 0 by simp [bracket]]
  simp only [smul_zero, add_zero, zero_add, neg_smul, smul_neg, neg_neg]
  have hts := congrArg (fun a : ℝ => a • bracket P Q) ht
  simp only [add_smul, neg_smul, zero_smul] at hts
  calc
    _ = (y⁻¹ * x⁻¹) • bracket P Q + -((y⁻¹ * (x-y)⁻¹) • bracket P Q) +
      ((x-y)⁻¹ * x⁻¹) • bracket P Q := by module
    _ = 0 := hts

end Flatness

/-- For two consecutive eigenvalues the signed multiplicity at j is simply
    the sum of eigenvalue differences. -/
theorem two_groups {ι : Type*} [Fintype ι] (d : ι → ℤ) (b : ℤ)
    (hd : ∀ i, d i = b ∨ d i = b+1) (j : ι) :
    (∑ i, Int.sign (d j - d i)) = Fintype.card ι * d j - ∑ i, d i := by
  have hs (i : ι) : Int.sign (d j - d i) = d j - d i := by
    have hh : d j - d i = 1 ∨ d j - d i = -1 ∨ d j - d i = 0 := by
      have hj := hd j
      have hi := hd i
      omega
    rcases hh with eq|eq|eq <;> rw [eq] <;> rfl
  simp_rw [hs, Finset.sum_sub_distrib]
  simp

/-- Local factor in (F.2). G k stands for Γ(1+i k u). -/
def ratio (G : ℕ → ℂ) (u : ℝ) (p m : ℕ) (d : ℝ) : ℂ :=
  G p / G m * (Real.exp (Real.pi*u/2 * d) : ℝ)

theorem ratio_chain (G : ℕ → ℂ) (u : ℝ) (p m k : ℕ) (a b : ℝ)
    (hm : G m ≠ 0) :
    ratio G u p m a * ratio G u m k b = ratio G u p k (a+b) := by
  simp only [ratio, mul_add, Real.exp_add, Complex.ofReal_mul]
  have hx : G p / G m * (G m / G k) = G p / G k := by
    rw [← mul_div_assoc, div_mul_cancel₀ _ hm]
  rw [mul_mul_mul_comm, hx]

/-- Along an alphabet bisection the factor left after telescoping has
    exponent 2j-s-1 in one-based coordinates. -/
theorem bisection_factors (G : ℕ → ℂ) (u : ℝ) (p m : ℕ) (j offset : ℝ)
    (hm : G m ≠ 0) :
    ratio G u p m (2*offset + m - p) * ratio G u m 1 (2*j - m - 1) =
      ratio G u p 1 (2*(offset+j) - p - 1) := by
  rw [ratio_chain G u p m 1 _ _ hm]
  ring_nf

/-- The resulting diagonal amplitudes are geometric, with consecutive
    ratio exp(πh). -/
theorem ratio_successor (G : ℕ → ℂ) (h : ℝ) (s : ℕ) (j : ℝ) :
    ratio G h s 1 (2*(j+1) - s - 1) =
      ratio G h s 1 (2*j - s - 1) * (Real.exp (Real.pi*h) : ℝ) := by
  rw [ratio, ratio, show Real.pi * h / 2 * (2 * (j + 1) - s - 1) =
      Real.pi * h / 2 * (2*j - s - 1) + Real.pi*h by ring, Real.exp_add, Complex.ofReal_mul, mul_assoc]

theorem two_site_ratio (G : ℕ → ℂ) (h : ℝ) :
    ratio G (-h) 2 1 1 = ratio G (-h) 2 1 (-1) * (Real.exp (-Real.pi*h) : ℝ) := by
  rw [ratio, ratio, show Real.pi * -h / 2 * 1 = Real.pi * -h / 2 * (-1) + -Real.pi*h by ring,
    Real.exp_add, Complex.ofReal_mul, mul_assoc]

def angle : ℝ := 2 * Real.pi / 3
def weight (x θ : ℝ) : ℝ := (1 + 2 * Real.cos (x-θ)) / 3

theorem weight_identities (x : ℝ) :
    (weight x 0 + weight x angle + weight x (2*angle) = 1) ∧
    (weight x 0 * Real.cos 0 + weight x angle * Real.cos angle +
      weight x (2*angle) * Real.cos (2*angle) = Real.cos x) ∧
    (weight x 0 * Real.sin 0 + weight x angle * Real.sin angle +
      weight x (2*angle) * Real.sin (2*angle) = Real.sin x) := by
  have hc : Real.cos angle = -1/2 := by
    rw [show angle = Real.pi - Real.pi / 3 by unfold angle; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hs : Real.sin angle ^ 2 = 3/4 := by
    rw [show angle = Real.pi - Real.pi / 3 by unfold angle; ring, Real.sin_pi_sub, Real.sq_sin_pi_div_three]
  have hc' : Real.cos (2*angle) = -1/2 := by
    rw [show 2*angle = 2*Real.pi - angle by unfold angle; ring, Real.cos_two_pi_sub, hc]
  have hs' : Real.sin (2*angle) = -Real.sin angle := by
    rw [show 2*angle = 2*Real.pi - angle by unfold angle; ring, Real.sin_two_pi_sub]
  simp only [weight, Real.cos_sub, Real.cos_zero, Real.sin_zero, hc, hc', hs']
  refine ⟨by ring, by ring, ?_⟩
  linear_combination (4/3 * Real.sin x) * hs

/-- Three-angle interpolation (F.4) for any operator-valued first harmonic. -/
theorem eq_F_4 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : ℝ → E) (A B C : E)
    (hX : ∀ θ, X θ = A + Real.cos θ • B + Real.sin θ • C) (x : ℝ) :
    X x = weight x 0 • X 0 + weight x angle • X angle +
      weight x (2*angle) • X (2*angle) := by
  obtain ⟨hA,hB,hC⟩ := weight_identities x
  simp only [hX, smul_add, smul_smul]
  calc
    _ = (weight x 0 + weight x angle + weight x (2*angle)) • A +
        (weight x 0 * Real.cos 0 + weight x angle * Real.cos angle +
          weight x (2*angle) * Real.cos (2*angle)) • B +
        (weight x 0 * Real.sin 0 + weight x angle * Real.sin angle +
          weight x (2*angle) * Real.sin (2*angle)) • C := by rw [hA,hB,hC,one_smul]
    _ = _ := by simp only [add_smul]; abel

theorem capacity_charge {M K D r : ℕ} (hD : r ≤ D) (hK : K ≤ M) :
    K*r ≤ M*D := Nat.mul_le_mul hK hD

/-- The routing estimate in the proof of Lemma 6.1. Each pair charged to
    capacity K occupies more than half its capacity. -/
theorem route_slots {ι : Type*} [Fintype ι] (m : ι → ℕ) (K M : ℕ) (hK : 0 < K)
    (occ : ∀ i, K < 2 * m i) (budget : ∑ i, m i ≤ 2*M) :
    Fintype.card ι ≤ 4*M/K := by
  rw [Nat.le_div_iff_mul_le hK]
  calc
    _ = ∑ _i : ι, K := by simp
    _ ≤ ∑ i, 2*m i := Finset.sum_le_sum (fun i _ => (occ i).le)
    _ = 2 * ∑ i, m i := (Finset.mul_sum ..).symm
    _ ≤ 4*M := by omega

section Boundary
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integration-by-parts estimate near the infinite endpoint in reciprocal
    coordinates. A boundary term of size Cx and a differentiated remainder
    bounded by D together give an error of at most (C+D)x. -/
theorem compensated_endpoint [CompleteSpace E] {S : Set E} (hS : IsClosed S) {a C D : ℝ}
    (ha : 0 < a) (hD : 0 ≤ D) (f g : ℝ → E) (hs : ∀ x ∈ Set.Ioc 0 a, f x ∈ S)
    (hg : ∀ x ∈ Set.Ioc 0 a, ‖g x‖ ≤ C*x)
    (hd : ∀ x ∈ Set.Ioc 0 a, ∃ r : E, HasDerivAt (f-g) r x ∧ ‖r‖ ≤ D) :
    ∃ u ∈ S, Tendsto f (𝓝[>] 0) (𝓝 u) ∧ ∀ x ∈ Set.Ioc 0 a, ‖f x - u‖ ≤ (C+D)*x := by
  refine endpoint_limit hS ha f hs fun x hx y hy => ?_
  have hb : ∀ u ∈ Set.Ioc 0 a, ‖deriv (f-g) u‖ ≤ D := by
    intro u hu
    obtain ⟨r,hr,hr'⟩ := hd u hu
    rwa [hr.deriv]
  have hm := (convex_Ioc (0:ℝ) a).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hd u hu).choose_spec.1.differentiableAt) hb hy hx
  have hw : ‖x-y‖ ≤ x+y := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1,hy.1]
  have h1 := hm.trans (mul_le_mul_of_nonneg_left hw hD)
  have h2 := norm_sub_le (g x) (g y)
  have h3 := norm_add_le ((f-g) x - (f-g) y) (g x - g y)
  rw [show (f-g) x - (f-g) y + (g x - g y) = f x - f y by
    simp only [Pi.sub_apply]; abel] at h3
  linarith [hg x hx, hg y hy]

/-- Product rule behind the compensation. The fast phase derivative may
    be unbounded. The assumptions only control the slow terms. -/
theorem boundary_product [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {x C D : ℝ} (hx : 0 < x) {f B : ℝ → E} {g : ℝ → ℂ}
    {g' : ℂ} {B' R : E} (hg : HasDerivAt g g' x) (hB : HasDerivAt B B' x)
    (hf : HasDerivAt f (g' • B x + R) x) (hg' : ‖g x‖ ≤ x)
    (hb : ‖B x‖ ≤ C) (hb' : x * ‖B'‖ ≤ C) (hr : ‖R‖ ≤ D) :
    ‖(g • B) x‖ ≤ C*x ∧ ∃ r : E, HasDerivAt (f - g • B) r x ∧ ‖r‖ ≤ C+D := by
  refine ⟨?_, _, hf.sub (hg.smul hB), ?_⟩
  · change ‖g x • B x‖ ≤ C*x
    rw [norm_smul, mul_comm C]
    exact mul_le_mul hg' hb (norm_nonneg _) hx.le
  · rw [show g' • B x + R - (g x • B' + g' • B x) = R - g x • B' by abel]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    linarith [mul_le_mul_of_nonneg_right hg' (norm_nonneg B')]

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
    ∃ A B C : ℂ, ∀ x : ℝ, cis (x*u)*z = A + Real.cos x • B + Real.sin x • C := by
  rcases h with rfl|rfl|rfl
  · exact ⟨z,0,0,fun x => by simp [cis]⟩
  · refine ⟨0,z,Complex.I*z,fun x => ?_⟩
    rw [mul_one, cis, Complex.exp_ofReal_mul_I, Complex.real_smul, Complex.real_smul]
    ring
  · refine ⟨0,z,-Complex.I*z,fun x => ?_⟩
    rw [mul_neg_one, cis, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg, Complex.real_smul, Complex.real_smul]
    ring

theorem rotated_F_4 (H : Matrix ι ι ℂ) (n : ι → ℤ)
    (h : ∀ i j, H i j ≠ 0 → |n i - n j| ≤ 1) (x : ℝ) :
    rotated H n x = weight x 0 • rotated H n 0 + weight x angle • rotated H n angle +
      weight x (2*angle) • rotated H n (2*angle) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.add_apply, Matrix.smul_apply, rotated, Matrix.of_apply]
  by_cases hz : H i j = 0
  · simp [hz]
  have hg : (n i : ℝ) - n j = 0 ∨ (n i : ℝ) - n j = 1 ∨ (n i : ℝ) - n j = -1 := by
    have hs := abs_le.mp (h i j hz)
    exact_mod_cast (show n i - n j = 0 ∨ n i - n j = 1 ∨ n i - n j = -1 by omega)
  obtain ⟨a,b,c,hw⟩ := gap_modes _ hg (H i j)
  exact eq_F_4 (fun u => cis (u * ((n i : ℝ) - n j)) * H i j) a b c hw x

end Connections

/-- Equality of coordinates in each eigenvalue group of Lemma F.3.
    The common forcing cancels, and the incoming difference vanishes. -/
theorem forced_equal {f g B : ℝ → ℂ} (d : ℂ)
    (hf : ∀ x > 0, HasDerivAt f (d * f x + B x) x)
    (hg : ∀ x > 0, HasDerivAt g (d * g x + B x) x)
    (hi : Tendsto (f-g) (𝓝[>] 0) (𝓝 0)) (x : ℝ) (hx : 0 < x) :
    f x = g x := by
  let A : ℝ → ℂ := fun t => Complex.exp (-d * (t:ℂ))
  have hA (t : ℝ) : HasDerivAt A (A t * -d) t := by
    have hr : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 t := by
      simpa using (hasDerivAt_id' t).ofReal_comp
    simpa only [A, mul_one] using (hr.const_mul (-d)).cexp
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (A * (f - g)) 0 t := by
    have hm := (hA t).mul ((hf t ht).sub (hg t ht))
    rw [show A t * -d * (f-g) t + A t * (d*f t + B t - (d*g t + B t)) = 0 by
      rw [Pi.sub_apply]
      ring] at hm
    exact hm
  have hc : ∀ y > 0, (A * (f-g)) y = (A * (f-g)) x := by
    intro y hy
    apply isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi _ _ hy hx
    · exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    · exact fun t ht => (hd t ht).deriv
  have hz : Tendsto (A * (f-g)) (𝓝[>] 0) (𝓝 0) := by
    have ha : Tendsto A (𝓝[>] 0) (𝓝 (A 0)) := (hA 0).continuousAt.continuousWithinAt
    rw [show A * (f-g) = (fun u => A u * (f-g) u) from funext fun _ => rfl]
    simpa only [mul_zero] using ha.mul hi
  have hv : (A * (f-g)) x = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hz
    exact (eventually_mem_nhdsWithin.mono fun y hy => (hc y hy).symm)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left (Complex.exp_ne_zero _))

/-- The scalar ODE in F.3 reduces to one unknown per eigenvalue. -/
theorem equal_group_coordinates {ι : Type*} [Fintype ι]
    (d : ι → ℤ) (u : ℝ) (f : ι → ℝ → ℂ)
    (hf : ∀ j x, 0 < x → HasDerivAt (f j)
      (Complex.I * d j * f j x + Complex.I * u / x * ∑ k, f k x) x)
    (a : ℝ → ℂ) (h0 : ∀ j, Tendsto (f j - a) (𝓝[>] 0) (𝓝 0))
    {j k : ι} (he : d j = d k) (x : ℝ) (hx : 0 < x) :
    f j x = f k x := by
  refine forced_equal (B := fun t => Complex.I * u / t * ∑ i, f i t)
    (Complex.I * d j) (hf j) (by rw [he]; exact hf k) ?_ x hx
  have hi := (h0 j).sub (h0 k)
  rw [sub_zero] at hi
  exact hi.congr' (Eventually.of_forall fun t => by simp)

/-- A norm-continuous idempotent on a connected parameter set that starts
    at zero remains zero. This applies to each restricted prefix projector. -/
theorem prefix_zero {A : Type*} [NormedRing A] {s : Set ℝ} (hs : IsPreconnected s)
    (P : ℝ → A) (hc : ContinuousOn P s) (hp : ∀ t ∈ s, P t * P t = P t)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (h0 : P a = 0) : P b = 0 := by
  have hnorm (t : ℝ) (ht : t ∈ s) : ‖P t‖ ≤ ‖P t‖ * ‖P t‖ := by
    simpa only [hp t ht] using norm_mul_le (P t) (P t)
  by_contra h
  have h1 : 1 ≤ ‖P b‖ := by
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
    simpa using hnorm b hb
  have h2 : (1:ℝ)/2 ∈ Set.Icc ‖P a‖ ‖P b‖ := by
    rw [h0,norm_zero]
    exact ⟨by norm_num,by linarith⟩
  obtain ⟨t,ht,he⟩ := hs.intermediate_value ha hb hc.norm h2
  change ‖P t‖ = 1/2 at he
  have ht' := hnorm t ht
  rw [he] at ht'
  norm_num at ht'

theorem prefix_identity {A : Type*} [NormedRing A] {s : Set ℝ} (hs : IsPreconnected s)
    (P : ℝ → A) (hc : ContinuousOn P s) (hp : ∀ t ∈ s, P t * P t = P t)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (h1 : P a = 1) : P b = 1 := by
  have h (t : ℝ) (ht : t ∈ s) : (1-P t) * (1-P t) = 1-P t := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hp t ht, sub_self, sub_zero]
  exact (sub_eq_zero.mp (prefix_zero hs (fun t => 1 - P t) (continuousOn_const.sub hc)
    h ha hb (by simp [h1]))).symm

/-- The Hilbert-Schmidt estimate for the inverse commutator in an
    eigenbasis. The frequency on the (u,v) entry is λ u − λ v. -/
theorem resolvent_hs {ι : Type*} [Fintype ι] {K j : ℝ} (hK : 0 < K) (hj : 1 ≤ j)
    {z : ℂ} (hz : z ∈ Ω K) (eig : ι → ℝ) (hEig : ∀ u, |eig u| ≤ K)
    (B : Matrix ι ι ℂ) :
    (∑ u, ∑ v, ‖((j : ℂ) + Complex.I * z * ((eig u - eig v : ℝ) : ℂ))⁻¹ * B u v‖ ^ 2) ≤
      (2/j)^2 * ∑ u, ∑ v, ‖B u v‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  have hm : |eig u - eig v| ≤ 2*K := by
    linarith [abs_sub (eig u) (eig v), hEig u, hEig v]
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (resolvent_upper hK hm hj hz) 2) (sq_nonneg _)

/-- Truncating the normalized Taylor series on a piece. The disk radius is
    three quarters of the length, giving the ratio 2/3 on the real segment. -/
theorem local_series_approx (f : ℝ → ℝ) (Y : ℝ[X]) (hy : Y.natDegree ≤ 1)
    (c : ℕ → ℝ) {C a b : ℝ} (hc : ∀ i, |c i| ≤ C)
    (hr : ∀ t ∈ Set.Icc (0:ℝ) 1, |Y.eval (a+(b-a)*t)| ≤ 2/3)
    (hs : ∀ t ∈ Set.Icc (0:ℝ) 1,
      HasSum (fun n => c n * (Y.eval (a+(b-a)*t))^n) (f (a+(b-a)*t)))
    (p : ℕ) (hp : 0 < p) : LocalApprox f p (3*C*(2/3)^p) a b := by
  let P := ∑ i ∈ range p, Polynomial.C (c i) * Y^i
  refine ⟨P,?_,fun t ht => ?_⟩
  · refine lt_of_le_of_lt (b := p-1) ?_ (by omega)
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_pow_le_of_le i hy).trans ?_
    have hi' := Finset.mem_range.mp hi
    omega
  · have hh := (hasSum_nat_add_iff' p).mpr (hs t ht)
    have hg := (hasSum_geometric_of_lt_one (r := (2:ℝ)/3) (by norm_num)
      (by norm_num)).mul_left (C*(2/3)^p)
    have hb := hh.norm_le_of_bounded hg (fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      calc
        _ ≤ C * (2/3 : ℝ)^(n+p) := mul_le_mul (hc _) (pow_le_pow_left₀
          (abs_nonneg _) (hr t ht) _) (by positivity) ((abs_nonneg _).trans (hc 0))
        _ = _ := by rw [pow_add]; ring)
    rw [Real.norm_eq_abs] at hb
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow]
    exact hb.trans_eq (by norm_num; ring)

end FourierSchur.Transport

end
end
