import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Option
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Perm.Basic
import Mathlib.GroupTheory.Perm.Basic
import Reference.Interactions.CollectiveOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Reference.Foundations.Encodings
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Reference.Foundations.MatrixMultiplication
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Complex.Basic
import Mathlib.Data.List.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.InnerProductSpace.l2Space

-- Fock Unitary Flow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.4. From global vector solutions to unitary flows

The generator acts on the invariant normed domain and need not be
bounded in its norm. Conservation of the norm gives uniqueness there,
and time translation yields the group law. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped InnerProductSpace
namespace FourierSchur.FockUnitary

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]

structure Flow (A : Module.End ℂ E) where
  U : ℝ → E ≃ₗᵢ[ℂ] E
  zero : ∀ x, U 0 x = x
  add : ∀ s t x, U (s+t) x = U s (U t x)
  deriv : ∀ x t, HasDerivAt (fun s => U s x) (U t (A x)) t
  commute : ∀ t x, A (U t x) = U t (A x)

variable {A : Module.End ℂ E} {f g : ℝ → E}

theorem solution_norm (hs : ∀ x y, ⟪A x,y⟫_ℂ = -⟪x,A y⟫_ℂ)
    (hf : ∀ t, HasDerivAt f (A (f t)) t) (t : ℝ) :
    ‖f t‖ = ‖f 0‖ := by sorry

theorem solution_unique (hs : ∀ x y, ⟪A x,y⟫_ℂ = -⟪x,A y⟫_ℂ)
    (hf : ∀ t, HasDerivAt f (A (f t)) t) (hg : ∀ t, HasDerivAt g (A (g t)) t)
    (h₀ : f 0 = g 0) : f = g := by sorry

theorem solution_shift (hf : ∀ t, HasDerivAt f (A (f t)) t) (s t : ℝ) :
    HasDerivAt (fun u => f (u+t)) (A (f (s+t))) s := by sorry

variable [IsScalarTower ℝ ℂ E]

theorem commute_of_add (U : ℝ → E ≃ₗᵢ[ℂ] E) (hz : ∀ x, U 0 x = x)
    (ha : ∀ s t x, U (s+t) x = U s (U t x))
    (hd : ∀ x t, HasDerivAt (fun s => U s x) (A (U t x)) t)
    (t : ℝ) (x : E) : A (U t x) = U t (A x) := by sorry

/-- Assemble solutions on the invariant domain, where the operator is
    defined everywhere but is not assumed to be continuous. -/
def solve (A : Module.End ℂ E) (hs : ∀ x y, ⟪A x,y⟫_ℂ = -⟪x,A y⟫_ℂ)
    (h : ∀ x, ∃ f : ℝ → E, f 0 = x ∧ ∀ t, HasDerivAt f (A (f t)) t) : Flow A := by
  let v (x : E) := (h x).choose
  have hz (x : E) : v x 0 = x := (h x).choose_spec.1
  have hd (x : E) : ∀ t, HasDerivAt (v x) (A (v x t)) t := (h x).choose_spec.2
  have hadd (x y : E) : v (x+y) = fun t => v x t + v y t := by
    apply solution_unique hs (hd _)
    · intro t
      rw [map_add]
      exact (hd x t).add (hd y t)
    · simp only [hz]
  have hsmul (c : ℂ) (x : E) : v (c • x) = fun t => c • v x t := by
    apply solution_unique hs (hd _)
    · intro t
      rw [map_smul]
      exact (hd x t).const_smul c
    · simp only [hz]
  have ha (s t : ℝ) (x : E) : v x (s+t) = v (v x t) s := by
    exact congrFun (solution_unique hs (fun u => solution_shift (hd x) u t) (hd (v x t))
      (by simp only [zero_add,hz])) s
  let U : ℝ → E ≃ₗᵢ[ℂ] E := fun t => {
    toFun := fun x => v x t
    invFun := fun x => v x (-t)
    map_add' := fun x y => congrFun (hadd x y) t
    map_smul' := fun c x => congrFun (hsmul c x) t
    left_inv := fun x => by dsimp only; rw [← ha,neg_add_cancel,hz]
    right_inv := fun x => by dsimp only; rw [← ha,add_neg_cancel,hz]
    norm_map' := fun x => (solution_norm hs (hd x) t).trans (congrArg (fun y : E => ‖y‖) (hz x)) }
  have hc := commute_of_add (A := A) U hz ha hd
  exact ⟨U,hz,ha,fun x t => (hd x t).congr_deriv (hc t x),hc⟩

end FourierSchur.FockUnitary

end
end

-- Fock Unitary Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 7.2. Occupation filtrations for first-order Fock generators -/
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
namespace FourierSchur.FockUnitary

structure Family (D : Type) [NormedAddCommGroup D] [InnerProductSpace ℂ D] where
  level : ℕ → Submodule ℂ D
  mono : Monotone level
  covers : ∀ x : D, ∃ n, x ∈ level n

namespace Family
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] (F : Family D)

structure Ready (A : Module.End ℂ D) : Prop where
  adjoint : ∃ B : Module.End ℂ D, ∀ x y, ⟪A x,y⟫_ℂ = ⟪x,B y⟫_ℂ
  growth : ∃ C : ℝ, 1 ≤ C ∧ ∀ n (x : D), x ∈ F.level n →
    A x ∈ F.level (n+1) ∧ ‖A x‖ ≤ C * Real.sqrt ((n:ℝ)+1) * ‖x‖

def poly : Subalgebra ℂ (Module.End ℂ D) := Algebra.adjoin ℂ {A | F.Ready A}

variable {F}

theorem Ready.mem {A : Module.End ℂ D} (h : F.Ready A) : A ∈ F.poly := by sorry

def Ready.op {A : Module.End ℂ D} (h : F.Ready A) : F.poly := ⟨A,h.mem⟩

theorem Ready.smul {A : Module.End ℂ D} (h : F.Ready A) (z : ℂ) : F.Ready (z • A) := by sorry

end Family
end FourierSchur.FockUnitary

end
end

-- Fock Unitary Series
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.4. Analytic vectors with square-root factorial growth

The differentiated power series converges normally on every bounded real
time interval. All estimates are also valid after restriction of scalars
from an arbitrary complex Banach space. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.FockUnitary
open Set Filter

theorem factorial_bound (n k : ℕ) :
    (n+k).factorial ≤ 2^(n+k)*n.factorial*k.factorial := by sorry

theorem factorial_sqrt_bound (n k : ℕ) :
    Real.sqrt ((n+k).factorial) ≤ (2:ℝ)^(n+k) * Real.sqrt n.factorial * Real.sqrt k.factorial := by sorry

def major (b : ℝ) := ∑' k : ℕ, (2*b)^k / Real.sqrt k.factorial

theorem major_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ major b := by sorry

theorem major_summable {b : ℝ} (hb : 0 ≤ b) :
    Summable (fun k : ℕ => (2*b)^k / Real.sqrt k.factorial) := by sorry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : ℕ → E} {n : ℕ} {C R : ℝ}

def term (t : ℝ) (v : ℕ → E) (k : ℕ) : E := (t^k / k.factorial : ℝ) • v k

theorem term_bound (hC : 1 ≤ C) (hR : 1 ≤ R)
    (hv : ∀ k, ‖v k‖ ≤ C * R^k * Real.sqrt (n+k).factorial)
    {t T : ℝ} (ht : |t| ≤ T) (k : ℕ) :
    ‖term t v k‖ ≤ C * 2^n * Real.sqrt n.factorial *
      ((2*(T*R))^k / Real.sqrt k.factorial) := by sorry

theorem summable_norm_terms (hC : 1 ≤ C) (hR : 1 ≤ R)
    (hv : ∀ k, ‖v k‖ ≤ C * R^k * Real.sqrt (n+k).factorial) (t : ℝ) :
    Summable (fun k => ‖term t v k‖) := by sorry

variable [CompleteSpace E]

theorem summable_terms (hC : 1 ≤ C) (hR : 1 ≤ R)
    (hv : ∀ k, ‖v k‖ ≤ C * R^k * Real.sqrt (n+k).factorial) (t : ℝ) :
    Summable (term t v) := by sorry

omit [CompleteSpace E] in
theorem norm_series (hC : 1 ≤ C) (hR : 1 ≤ R)
    (hv : ∀ k, ‖v k‖ ≤ C * R^k * Real.sqrt (n+k).factorial) (t : ℝ) :
    ‖∑' k, term t v k‖ ≤ C * (2:ℝ)^n * Real.sqrt n.factorial * major (|t| * R) := by sorry

omit [CompleteSpace E] in
theorem term_succ_hasDerivAt (v : ℕ → E) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s => term s v (k+1)) (term t (fun j => v (j+1)) k) t := by sorry

theorem derivative_terms (hC : 1 ≤ C) (hR : 1 ≤ R)
    (hv : ∀ k, ‖v k‖ ≤ C * R^k * Real.sqrt (n+k).factorial) (t : ℝ) :
    HasDerivAt (fun s => ∑' k, term s v k) (∑' k, term t (fun j => v (j+1)) k) t := by sorry

end FourierSchur.FockUnitary

end
end

-- Haar Distance
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Permutation length and the cost of reconnecting two edges. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarOrder

open Equiv.Perm
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev OrbitOf (p : Equiv.Perm V) := Quotient (SameCycle.setoid p)

def orbit (p : Equiv.Perm V) (x : V) : OrbitOf p := Quotient.mk _ x

/-- Fixed points each contribute one cycle. -/
def distance (p : Equiv.Perm V) : ℕ := Fintype.card V - Nat.card (OrbitOf p)

omit [DecidableEq V] in
theorem distance_bound (p : Equiv.Perm V) : distance p ≤ Fintype.card V := by sorry

omit [DecidableEq V] in
theorem distance_one : distance (1 : Equiv.Perm V) = 0 := by sorry

omit [DecidableEq V] in
theorem distance_inv (p : Equiv.Perm V) : distance p⁻¹ = distance p := by sorry

omit [DecidableEq V] in
theorem invariant_of_step {β : Type*} (p : Equiv.Perm V) (f : V → β)
    (h : ∀ x, f (p x) = f x) {x y : V} (hxy : SameCycle p x y) : f x = f y := by sorry

/-- Reconnecting the outgoing edges of i and j adds at most one loop.
After identifying their two new cycles, every old cycle maps into one class. -/
theorem reconnect (p : Equiv.Perm V) (i j : V) :
    Nat.card (OrbitOf (p * Equiv.swap i j)) ≤ Nat.card (OrbitOf p) + 1 := by sorry

theorem distance_step (p : Equiv.Perm V) (i j : V) :
    distance p ≤ distance (p * Equiv.swap i j) + 1 := by sorry

end FourierSchur.HaarOrder

end
end

-- Haar Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The cost of putting noncommuting data entries in cycle order (H.2)

Swapping adjacent factors can only shorten a cycle, since different
test blocks have disjoint supports. Each shorter product is evaluated
over the original set of assignments, including the newly free index.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarOrder
open Finset

variable {V I E : Type*}

section Sorting

/-- Move a specified occurrence to the front by adjacent exchanges. -/
theorem promote (f : List V → ℝ) (C : ℝ) (W : List V)
    (hstep : ∀ (P : List V) i j Q, (P ++ i :: j :: Q).Perm W →
      f (P ++ i :: j :: Q) ≤ f (P ++ j :: i :: Q) + C)
    (P L : List V) (j : V) (Q : List V) (hw : (P ++ L ++ j :: Q).Perm W) :
    f (P ++ L ++ j :: Q) ≤ f (P ++ j :: (L ++ Q)) + L.length * C := by sorry

/-- A quadratic budget suffices to reach any desired order. The local
hypothesis need only hold on permutations of the original word. -/
theorem sort_cost (f : List V → ℝ) {C : ℝ} (hC : 0 ≤ C) (W : List V)
    (hstep : ∀ (P : List V) i j Q, (P ++ i :: j :: Q).Perm W →
      f (P ++ i :: j :: Q) ≤ f (P ++ j :: i :: Q) + C)
    (P u v : List V) (h : u.Perm v) (hw : (P ++ u).Perm W) :
    f (P ++ u) ≤ f (P ++ v) + (v.length : ℝ)^2 * C := by sorry

end Sorting

section Tours
variable [DecidableEq V] [Fintype V] [Fintype I] [Ring E]

abbrev Blocks (V I E : Type*) := V → V → I → I → E

def term (A : Blocks V I E) (p : Equiv.Perm V) (z : V → I) (i : V) : E :=
  A i (p i) (z i) (z (p i))

def product (A : Blocks V I E) (p : Equiv.Perm V) (z : V → I) (l : List V) : E :=
  (l.map (term A p z)).prod

def tour (A : Blocks V I E) (p : Equiv.Perm V) (l : List V) : E :=
  ∑ z, product A p z l

def Valid (p : Equiv.Perm V) (l : List V) : Prop :=
  l.Nodup ∧ ∀ x, x ∉ l → p x = x

omit [DecidableEq V] [Fintype V] in
theorem Valid.perm (p : Equiv.Perm V) {l l' : List V} (h : Valid p l)
    (hl : l'.Perm l) : Valid p l' := by sorry

def splice (p : Equiv.Perm V) (i j : V) : Equiv.Perm V := p * Equiv.swap i j

/-- Conditional exchange law. Entries of different words have no correction.
For one word, blocks with disjoint sets of endpoint letters only interact on
the two possible matches of adjacent cycle edges. -/
def Exchange (A : Blocks V I E) (same : V → V → Prop) [DecidableRel same] : Prop :=
  ∀ (p : Equiv.Perm V) z i j, i ≠ j →
    term A p z i * term A p z j =
      term A p z j * term A p z i +
      (if same i j ∧ p j = i then term A (splice p i j) z j else 0) -
      (if same j i ∧ p i = j then term A (splice p i j) z i else 0)

omit [Fintype V] [Fintype I] in
theorem splice_away (A : Blocks V I E) (p : Equiv.Perm V)
    (z : V → I) (i j : V) (L : List V) (hi : i ∉ L) (hj : j ∉ L) :
    product A (splice p i j) z L = product A p z L := by sorry

omit [DecidableEq V] [Fintype V] in
theorem distinct {P Q : List V} {i j : V} (h : (P ++ i :: j :: Q).Nodup) :
    i ≠ j ∧ i ∉ P ∧ i ∉ Q ∧ j ∉ P ∧ j ∉ Q := by sorry

theorem tour_exchange {A : Blocks V I E} {same : V → V → Prop} [DecidableRel same]
    (h : Exchange A same) (p : Equiv.Perm V) (P : List V) (i j : V) (Q : List V)
    (hn : (P ++ i :: j :: Q).Nodup) :
    tour A p (P ++ i :: j :: Q) = tour A p (P ++ j :: i :: Q) +
      (if same i j ∧ p j = i then tour A (splice p i j) (P ++ j :: Q) else 0) -
      (if same j i ∧ p i = j then tour A (splice p i j) (P ++ i :: Q) else 0) := by sorry

end Tours

section Reordering
variable [DecidableEq V]
theorem remove_first {p : Equiv.Perm V} {P Q : List V} {i j : V}
    (h : Valid p (P ++ i :: j :: Q)) (hp : p j = i) :
    Valid (splice p i j) (P ++ j :: Q) := by sorry

theorem remove_second {p : Equiv.Perm V} {P Q : List V} {i j : V}
    (h : Valid p (P ++ i :: j :: Q)) (hp : p i = j) :
    Valid (splice p i j) (P ++ i :: Q) := by sorry

variable [Fintype V] [Fintype I] [NormedRing E]

theorem adjacent_bound {A : Blocks V I E} {same : V → V → Prop} [DecidableRel same]
    (h : Exchange A same) (p : Equiv.Perm V) (P : List V) (i j : V) (Q : List V)
    (hw : Valid p (P ++ i :: j :: Q)) {B w : ℝ} (hB : 0 ≤ B) (hw' : 0 ≤ w)
    (hc : ∀ u : List V, Valid (splice p i j) u → u.length = P.length + Q.length + 1 →
      w * ‖tour A (splice p i j) u‖ ≤ B) :
    w * ‖tour A p (P ++ i :: j :: Q)‖ ≤ w * ‖tour A p (P ++ j :: i :: Q)‖ + 2 * B := by sorry

/-- If a good ordering exists for each smaller problem, every ordering
is bounded with the explicit overhead (1+2N²)^n. A scale r^d is admissible
whenever a splice lowers d by at most one and the one-edge budget K ≥ r. -/
theorem reorder {A : Blocks V I E} {same : V → V → Prop} [DecidableRel same]
    (h : Exchange A same) (N : ℕ) (w : Equiv.Perm V → ℝ) {C K : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hw : ∀ p, 0 ≤ w p)
    (hscale : ∀ p i j, w p ≤ K * w (splice p i j))
    (hgood : ∀ p l, Valid p l → l.length ≤ N →
      ∃ t : List V, l.Perm t ∧ w p * ‖tour A p t‖ ≤ C * K^l.length)
    (p : Equiv.Perm V) (l : List V) (hl : Valid p l) (hN : l.length ≤ N) :
    w p * ‖tour A p l‖ ≤ C * (K * (1 + 2 * (N:ℝ)^2))^l.length := by sorry

end Reordering
end FourierSchur.HaarOrder

end
end

-- Fock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algebraic Fock domain
The common domain is the finite span of data and occupation basis vectors.
We use endomorphisms whose conjugate transpose also preserves this domain.
No boundedness or occupation cutoff is required.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Fock

abbrev Vec (X : Type*) := X →₀ ℂ
abbrev Lin (X : Type*) := Module.End ℂ (Vec X)
variable {X : Type*}

def basis (x : X) : Vec X := Finsupp.single x 1
def columns (f : X → Vec X) : Lin X := Finsupp.lift (Vec X) ℂ X f

theorem columns_basis (f : X → Vec X) (x : X) : columns f (basis x) = f x := by sorry

theorem basis_ext {a b : Lin X} (h : ∀ x, a (basis x) = b (basis x)) : a = b := by sorry

theorem expand (a : Lin X) (v : Vec X) (s : Finset X) (h : v.support ⊆ s) (y : X) :
    a v y = ∑ x ∈ s, v x * a (basis x) y := by sorry

def Adj (a b : Lin X) : Prop := ∀ x y, b (basis y) x = star (a (basis x) y)

theorem Adj.symm {a b : Lin X} (h : Adj a b) : Adj b a := by sorry

theorem Adj.unique {a b c : Lin X} (h : Adj a b) (k : Adj a c) : b = c := by sorry

theorem Adj.mul {a b c d : Lin X} (hab : Adj a b) (hcd : Adj c d) :
    Adj (a*c) (d*b) := by sorry

theorem Adj.add {a b c d : Lin X} (hab : Adj a b) (hcd : Adj c d) :
    Adj (a+c) (b+d) := by sorry

theorem Adj.smul {a b : Lin X} (hab : Adj a b) (z : ℂ) : Adj (z • a) (star z • b) := by sorry

theorem adj_id (X : Type*) : Adj (1 : Lin X) 1 := by sorry

def operators (X : Type*) : Subalgebra ℂ (Lin X) where
  carrier := {a | ∃ b, Adj a b}
  zero_mem' := ⟨0, by intro x y; simp⟩
  one_mem' := ⟨1, adj_id X⟩
  add_mem' := by rintro a c ⟨b,h⟩ ⟨d,k⟩; exact ⟨b+d,h.add k⟩
  mul_mem' := by rintro a c ⟨b,h⟩ ⟨d,k⟩; exact ⟨d*b,h.mul k⟩
  algebraMap_mem' := by
    intro z
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨_,(adj_id X).smul z⟩

abbrev Op (X : Type*) := ↥(operators X)

instance opRing (X : Type*) : Ring (Op X) := Subalgebra.toRing (R := ℂ) (A := Lin X) (operators X)

def adjoint (a : Op X) : Op X :=
  let h : ∃ b, Adj a.val b := a.property
  ⟨h.choose, a.val, h.choose_spec.symm⟩

theorem adjoint_spec (a : Op X) : Adj a.val (adjoint a).val := by sorry

instance opStar : StarRing (Op X) where
  star := adjoint
  star_involutive a := Subtype.ext <| (adjoint_spec (adjoint a)).unique (adjoint_spec a).symm
  star_mul a b := Subtype.ext <| (adjoint_spec (a*b)).unique
    ((adjoint_spec a).mul (adjoint_spec b))
  star_add a b := Subtype.ext <| (adjoint_spec (a+b)).unique
    ((adjoint_spec a).add (adjoint_spec b))

instance opStarModule : StarModule ℂ (Op X) where
  star_smul z a := Subtype.ext <| (adjoint_spec (z • a)).unique ((adjoint_spec a).smul z)

def act (a : Op X) : Lin X := a.val

theorem op_ext {a b : Op X} (h : ∀ x, act a (basis x) = act b (basis x)) : a = b := by sorry

theorem star_eq {a b : Op X} (h : Adj (act a) (act b)) : star a = b := by sorry

theorem act_mul (a b : Op X) (v : Vec X) : act (a*b) v = act a (act b v) := by sorry

theorem act_zero (v : Vec X) : act 0 v = 0 := by sorry

theorem act_one (v : Vec X) : act 1 v = v := by sorry

theorem act_add (a b : Op X) (v : Vec X) : act (a+b) v = act a v + act b v := by sorry

theorem act_sub (a b : Op X) (v : Vec X) : act (a-b) v = act a v - act b v := by sorry

theorem act_neg (a : Op X) (v : Vec X) : act (-a) v = -act a v := by sorry

theorem act_smul (c : ℂ) (a : Op X) (v : Vec X) : act (c • a) v = c • act a v := by sorry

theorem act_sum {ι : Type*} (s : Finset ι) (f : ι → Op X) (v : Vec X) :
    act (∑ i ∈ s, f i) v = ∑ i ∈ s, act (f i) v := by sorry

theorem act_star (a : Op X) (x y : X) :
    act (star a) (basis y) x = star (act a (basis x) y) := by sorry

def pairing (v w : Vec X) : ℂ := v.sum fun x z => star z * w x

theorem adjoint_pairing (a : Op X) (v w : Vec X) :
    pairing (act a v) w = pairing v (act (star a) w) := by sorry

theorem adj_project (p : X → Prop) [DecidablePred p] :
    Adj (columns (fun x => if p x then basis x else 0))
      (columns (fun x => if p x then basis x else 0)) := by sorry

def project (p : X → Prop) [DecidablePred p] : Op X :=
  ⟨_,_,adj_project p⟩

theorem project_basis (p : X → Prop) [DecidablePred p] (x : X) :
    act (project p) (basis x) = if p x then basis x else 0 := by sorry

theorem project_star (p : X → Prop) [DecidablePred p] : star (project p) = project p := by sorry

end FourierSchur.Fock

end
end

-- Haar Segment
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The class of compressed data matrices used while contracting a cycle. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarTrace
open scoped Matrix

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I]

/-- A common scale c for an open path. Closing the path costs one additional
factor r, independent of the number of constituent letters. -/
structure Segment (r c : ℝ) (A : Matrix I I (Op H)) : Prop where
  nonneg : 0 ≤ c
  bound : BlockBound A c
  dual : BlockBound (Aᴴ) c
  cols : EndBound A (r*c^2)
  rows : EndBound (Aᴴ) (r*c^2)
  close : ‖Matrix.trace A‖ ≤ c*r

theorem close_pair {A B : Matrix I I (Op H)} {r c d : ℝ} (hr : 0 ≤ r)
    (ha : Segment r c A) (hb : Segment r d B) : ‖Matrix.trace (A*B)‖ ≤ c*d*r := by sorry

theorem Segment.mul {A B : Matrix I I (Op H)} {r c d : ℝ} (hr : 0 ≤ r)
    (ha : Segment r c A) (hb : Segment r d B) : Segment r (c*d) (A*B) := by sorry

/-- Both endpoints may be tested on independent disjoint sets. -/
theorem segment_compress {J : Type*} [Fintype J] {A : Matrix I I (Op H)}
    {r c : ℝ} (hc : 0 ≤ c)
    (hb : BlockBound A c) (hd : BlockBound (Aᴴ) c)
    (he : EndBound A (r*c^2)) (he' : EndBound (Aᴴ) (r*c^2))
    (e f : J ↪ I) (ht : ‖Matrix.trace (A.submatrix e f)‖ ≤ c*r) :
    Segment r c (A.submatrix e f) := by sorry

end FourierSchur.HaarTrace

end
end

-- Fock Unitary Assembly
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.4. Finite families of coupled differential equations

We pass between equations in the coordinates of a finite Hilbert sum and
a single differential equation on the sum. A linear isometric embedding
reflects strong derivatives, even if the source is incomplete. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped InnerProductSpace
namespace FourierSchur.FockUnitary

theorem reflected_deriv {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (e : E →ₗᵢ[ℝ] U) (f : ℝ → E) (v : E) (t : ℝ)
    (h : HasDerivAt (fun s => e (f s)) (e v) t) : HasDerivAt f v t := by sorry

abbrev Multi (I E : Type) [Fintype I] [NormedAddCommGroup E] :=
  PiLp 2 (fun _ : I => E)

variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def matrix (a : I → I → Module.End ℂ E) : Module.End ℂ (Multi I E) where
  toFun x := WithLp.toLp 2 (fun i => ∑ j, a i j (x j))
  map_add' x y := by
    ext i
    simp [Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp [Finset.smul_sum]

theorem matrix_apply (a : I → I → Module.End ℂ E) (x : Multi I E) (i : I) :
    matrix a x i = ∑ j, a i j (x j) := by sorry

theorem matrix_skew (a : I → I → Module.End ℂ E)
    (hs : ∀ i j x y, ⟪a i j x,y⟫_ℂ = -⟪x,a j i y⟫_ℂ)
    (x y : Multi I E) : ⟪matrix a x,y⟫_ℂ = -⟪x,matrix a y⟫_ℂ := by sorry

variable [NormedSpace ℝ E]

omit [InnerProductSpace ℂ E] in
theorem multi_deriv (f : I → ℝ → E) (v : I → E) (t : ℝ)
    (h : ∀ i, HasDerivAt (f i) (v i) t) :
    HasDerivAt (fun s => WithLp.toLp 2 (fun i => f i s)) (WithLp.toLp 2 v) t := by sorry

variable [IsScalarTower ℝ ℂ E]

def matrixSolve (a : I → I → Module.End ℂ E)
    (hs : ∀ i j x y, ⟪a i j x,y⟫_ℂ = -⟪x,a j i y⟫_ℂ)
    (h : ∀ x : I → E, ∃ f : I → ℝ → E, (∀ i, f i 0 = x i) ∧
      ∀ i t, HasDerivAt (f i) (∑ j, a i j (f j t)) t) : Flow (matrix a) := by
  apply solve _ (matrix_skew a hs)
  intro x
  obtain ⟨f,h₀,hd⟩ := h (fun i => x i)
  refine ⟨fun s => WithLp.toLp 2 (fun i => f i s),?_,fun t => ?_⟩
  · ext i
    exact h₀ i
  · exact multi_deriv f (fun i => ∑ j, a i j (f j t)) t (fun i => hd i t)

end FourierSchur.FockUnitary

end
end

-- Fock Unitary Complete
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Strongly continuous extension of a unitary group from an invariant domain -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockUnitary

variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : E →ₗᵢ[ℂ] H) (hd : DenseRange e) {A : Module.End ℂ E} (G : Flow A)

def full (t : ℝ) : H ≃ₗᵢ[ℂ] H :=
  (G.U t).toLinearEquiv.extendOfIsometry e.toLinearMap e.toLinearMap hd hd (fun x => by simp)

theorem full_apply (t : ℝ) (x : E) : full e hd G t (e x) = e (G.U t x) := by sorry

theorem full_zero (y : H) : full e hd G 0 y = y := by sorry

theorem full_add (s t : ℝ) (y : H) :
    full e hd G (s+t) y = full e hd G s (full e hd G t y) := by sorry

theorem full_continuous (y : H) : Continuous (fun t => full e hd G t y) := by sorry

end FourierSchur.FockUnitary

end
end

-- Haar Dynamics Basic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.4, equation (H.3). Differentiation on the common invariant domain

The derivative of a moving vector under a unitary group follows by
splitting the difference quotient. No estimate on the norm of the
generator is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped InnerProductSpace Topology
namespace FourierSchur.HaarDynamics
open Filter FockUnitary

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  {A B : Module.End ℂ E} (G : Flow A)

def op (t : ℝ) : Module.End ℂ E := (G.U t).toLinearEquiv.toLinearMap

def evolve (T : Module.End ℂ E) (t : ℝ) : Module.End ℂ E := op G (-t) * T * op G t

theorem evolve_apply (T : Module.End ℂ E) (t : ℝ) (x : E) :
    evolve G T t x = G.U (-t) (T (G.U t x)) := by sorry

theorem cancel (t : ℝ) (x : E) : G.U (-t) (G.U t x) = x := by sorry

include G in
theorem skew (x y : E) : ⟪A x,y⟫_ℂ = -⟪x,A y⟫_ℂ := by sorry

variable [IsScalarTower ℝ ℂ E]

theorem moving {f : ℝ → E} {t : ℝ} {v : E} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => G.U (-s) (f s)) (G.U (-t) (v - A (f t))) t := by sorry

def Post (T : Module.End ℂ E) : Prop := ∀ x t, HasDerivAt
  (fun s => T (G.U s x)) (T (A (G.U t x))) t

theorem derivative (T : Module.End ℂ E) (h : Post G T) (x : E) (t : ℝ) :
    HasDerivAt (fun s => evolve G T s x) (evolve G (T * A - A * T) t x) t := by sorry

theorem fixed (T : Module.End ℂ E) (h : Post G T) (hc : T * A = A * T) (t : ℝ) :
    evolve G T t = T := by sorry

end FourierSchur.HaarDynamics

end
end

-- Fock Unitary Domain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 7.2. Simultaneous graph closure of the polynomial algebra -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open scoped Classical InnerProductSpace
namespace FourierSchur.FockUnitary.Family
open UniformSpace
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] (F : Family D)

abbrev Env := F.poly → Completion D

def jet : D →ₗ[ℂ] F.Env where
  toFun x P := ↑(P.val x)
  map_add' x y := by funext P; simp [Completion.coe_add]
  map_smul' c x := by funext P; simp

@[simp] theorem jet_apply (x : D) (P : F.poly) : F.jet x P = ↑(P.val x) := by sorry

@[simp] theorem jet_one (x : D) : F.jet x 1 = ↑x := by sorry

def graph : Submodule ℂ F.Env := (LinearMap.range F.jet).topologicalClosure

theorem closed_graph : IsClosed (F.graph : Set F.Env) := by sorry

theorem jet_mem (x : D) : F.jet x ∈ F.graph := by sorry

variable {F} {u v : F.Env}

theorem on_graph (hu : u ∈ F.graph) {P : F.Env → Prop}
    (hc : IsClosed {x | P x}) (h : ∀ x : D, P (F.jet x)) : P u := by sorry

theorem argument_add (hu : u ∈ F.graph) (A B : F.poly) : u (A+B) = u A + u B := by sorry

theorem argument_smul (hu : u ∈ F.graph) (z : ℂ) (A : F.poly) : u (z • A) = z • u A := by sorry

theorem argument_adj (hu : u ∈ F.graph) (hv : v ∈ F.graph) (A B : F.poly)
    (h : ∀ x y, ⟪A.val x,y⟫_ℂ = ⟪x,B.val y⟫_ℂ) : ⟪u A,v 1⟫_ℂ = ⟪u 1,v B⟫_ℂ := by sorry

theorem adjoint (A : F.poly) : ∃ B : Module.End ℂ D, ∀ x y, ⟪A.val x,y⟫_ℂ = ⟪x,B y⟫_ℂ := by sorry

theorem graph_ext (hu : u ∈ F.graph) (hv : v ∈ F.graph) (h : u 1 = v 1) : u = v := by sorry

def shift (A : F.poly) (u : F.Env) : F.Env := fun P => u (P*A)

theorem shift_mem (hu : u ∈ F.graph) (A : F.poly) : shift A u ∈ F.graph := by sorry

end FourierSchur.FockUnitary.Family
end

/-! # Section 7.2. Normal ordering and uniform analytic-vector estimates -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
open scoped Classical
namespace FourierSchur.FockUnitary.Family
open UniformSpace
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] (F : Family D)

abbrev Atom := {A : Module.End ℂ D // F.Ready A}

variable {F}

def price (a : F.Atom) : ℝ := a.property.growth.choose

theorem price_ge (a : F.Atom) : 1 ≤ price a := by sorry

def weight (l : List F.Atom) : ℝ := (l.map price).prod

def word (l : List F.Atom) : F.poly := (l.map fun a => a.property.op).prod

@[simp] theorem price_nil : weight ([] : List F.Atom) = 1 := by sorry

@[simp] theorem price_cons (a : F.Atom) (l : List F.Atom) : weight (a::l) = price a * weight l := by sorry

@[simp] theorem word_nil : word ([] : List F.Atom) = 1 := by sorry

@[simp] theorem word_cons (a : F.Atom) (l : List F.Atom) :
    word (a::l) = a.property.op * word l := by sorry

theorem weight_append (u v : List F.Atom) : weight (u++v) = weight u * weight v := by sorry

theorem weight_ge (l : List F.Atom) : 1 ≤ weight l := by sorry

theorem word_append (u v : List F.Atom) : word (u++v) = word u * word v := by sorry

theorem words_induction (p : F.poly → Prop) (hw : ∀ l : List F.Atom, p (word l))
    (hs : ∀ z : ℂ, ∀ x, p x → p (z • x)) (ha : ∀ x y, p x → p y → p (x+y)) (A : F.poly) :
    p A := by sorry

theorem root_one (n : ℕ) : (1:ℝ) ≤ Real.sqrt (n.factorial:ℝ) := by sorry

theorem root_step (n : ℕ) :
    Real.sqrt ((n+1).factorial:ℝ) = Real.sqrt ((n:ℝ)+1) * Real.sqrt (n.factorial:ℝ) := by sorry

theorem word_grade (l : List F.Atom) {n : ℕ} {x : D} (hx : x ∈ F.level n) :
    (word l).val x ∈ F.level (n+l.length) ∧
    ‖(word l).val x‖ ≤ ‖x‖ * weight l * Real.sqrt ((n+l.length).factorial:ℝ) := by sorry

def size (C R : ℝ) (l : List F.Atom) : ℝ :=
  C * R^l.length * weight l * Real.sqrt l.length.factorial

def Growth (f : F.poly → Completion D) : Prop :=
  ∃ C R : ℝ, 1 ≤ C ∧ 1 ≤ R ∧ ∀ l, ‖f (word l)‖ ≤ size C R l

theorem size_mono {C R C' R' : ℝ} (hc : 1 ≤ C) (hr : 1 ≤ R) (l : List F.Atom)
    (h : C ≤ C') (h' : R ≤ R') : size C R l ≤ size C' R' l := by sorry

theorem finite_growth (F : Family D) (x : D) :
    Growth (fun P : F.poly => (P.val x : Completion D)) := by sorry

variable {u v : F.poly → Completion D}

theorem Growth.add (hu : Growth u) (hv : Growth v) : Growth (u+v) := by sorry

theorem Growth.smul (hu : Growth u) (z : ℂ) : Growth (z • u) := by sorry

theorem Growth.append (hu : Growth u) (a : List F.Atom) :
    Growth (fun P => u (P * word a)) := by sorry

end FourierSchur.FockUnitary.Family
end

/-! # Section 7.2. Invariant common domain inside the actual Hilbert completion -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Classical InnerProductSpace
namespace FourierSchur.FockUnitary.Family
open UniformSpace
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] (F : Family D)

def good : Submodule ℂ F.Env where
  carrier := {u | u ∈ F.graph ∧ Growth u}
  zero_mem' := ⟨F.graph.zero_mem,by
    have h : Growth (F.jet 0) := finite_growth F 0
    rwa [map_zero] at h⟩
  add_mem' hu hv := ⟨F.graph.add_mem hu.1 hv.1,hu.2.add hv.2⟩
  smul_mem' z _ hu := ⟨F.graph.smul_mem z hu.1,hu.2.smul z⟩

theorem good_jet (x : D) : F.jet x ∈ F.good := by sorry

theorem shift_good {u : F.Env} (hu : u ∈ F.good) (A : F.poly) : shift A u ∈ F.good := by sorry

def eval : F.good →ₗ[ℂ] Completion D where
  toFun f := f.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eval_injective : Function.Injective F.eval := by sorry

def space := LinearMap.range F.eval
abbrev V := ↥F.space
def extract : F.V ≃ₗ[ℂ] F.good := (LinearEquiv.ofInjective F.eval F.eval_injective).symm

def fromJet {u : F.Env} (hu : u ∈ F.good) : F.V := ⟨u 1,⟨⟨u,hu⟩,rfl⟩⟩

def coords (P : F.poly) : F.V →ₗ[ℂ] Completion D where
  toFun x := (F.extract x).val P
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

@[simp] theorem coords_fromJet {u : F.Env} (hu : u ∈ F.good) (P : F.poly) :
    F.coords P (F.fromJet hu) = u P := by sorry

@[simp] theorem coords_one (x : F.V) : F.coords 1 x = x.val := by sorry

theorem graph_coords (x : F.V) : (fun P => F.coords P x) ∈ F.graph := by sorry

theorem growth_coords (x : F.V) : Growth (fun P => F.coords P x) := by sorry

def incl : D →ₗᵢ[ℂ] F.V where
  toFun x := F.fromJet (F.good_jet x)
  map_add' _ _ := Subtype.ext (Completion.coe_add _ _)
  map_smul' _ _ := Subtype.ext (Completion.coe_smul _ _)
  norm_map' _ := Completion.norm_coe _

@[simp] theorem incl_coe (x : D) : (F.incl x).val = ↑x := by sorry

theorem dense : DenseRange F.incl := by sorry

def applyOp (A : F.poly) (x : F.V) := F.fromJet (F.shift_good (F.extract x).property A)

@[simp] theorem coords_apply (P A : F.poly) (x : F.V) :
    F.coords P (F.applyOp A x) = F.coords (P*A) x := by sorry

@[simp] theorem apply_coe (A : F.poly) (x : F.V) :
    (F.applyOp A x).val = F.coords A x := by sorry

def lift : F.poly →ₐ[ℂ] Module.End ℂ F.V where
  toFun A := {
    toFun := F.applyOp A
    map_add' := by
      intro x y
      apply Subtype.ext
      rw [Submodule.coe_add,apply_coe,apply_coe,apply_coe,map_add]
    map_smul' := by
      intro c x
      apply Subtype.ext
      rw [RingHom.id_apply,Submodule.coe_smul_of_tower,apply_coe,apply_coe,map_smul] }
  map_zero' := by
    apply LinearMap.ext
    intro x
    change F.applyOp 0 x = 0
    apply Subtype.ext
    rw [apply_coe]
    have h := argument_smul (F.graph_coords x) 0 1
    simpa only [zero_smul] using! h
  map_one' := by
    apply LinearMap.ext
    intro x
    change F.applyOp 1 x = x
    exact Subtype.ext ((F.apply_coe 1 x).trans (F.coords_one x))
  map_add' := by
    intro A B
    apply LinearMap.ext
    intro x
    change F.applyOp (A+B) x = F.applyOp A x + F.applyOp B x
    apply Subtype.ext
    rw [Submodule.coe_add,apply_coe,apply_coe,apply_coe]
    exact argument_add (F.graph_coords x) A B
  map_mul' := by
    intro A B
    apply LinearMap.ext
    intro x
    change F.applyOp (A*B) x = F.applyOp A (F.applyOp B x)
    apply Subtype.ext
    rw [apply_coe,apply_coe,coords_apply]
  commutes' := by
    intro c
    apply LinearMap.ext
    intro x
    change F.applyOp (c • 1) x = c • x
    apply Subtype.ext
    rw [Submodule.coe_smul_of_tower,apply_coe,← F.coords_one x]
    exact argument_smul (F.graph_coords x) c 1

@[simp] theorem coords_lift (P A : F.poly) (x : F.V) :
    F.coords P (F.lift A x) = F.coords (P*A) x := by sorry

theorem lift_coe (A : F.poly) (x : F.V) : (F.lift A x).val = F.coords A x := by sorry

theorem lift_incl (A : F.poly) (x : D) : F.lift A (F.incl x) = F.incl (A.val x) := by sorry

theorem lift_adj (A B : F.poly) (h : ∀ x y, ⟪A.val x,y⟫_ℂ = ⟪x,B.val y⟫_ℂ)
    (x y : F.V) : ⟪F.lift A x,y⟫_ℂ = ⟪x,F.lift B y⟫_ℂ := by sorry

theorem lift_skew (A B : F.poly) (h : ∀ x y, ⟪A.val x,y⟫_ℂ = -⟪x,B.val y⟫_ℂ)
    (x y : F.V) : ⟪F.lift A x,y⟫_ℂ = -⟪x,F.lift B y⟫_ℂ := by sorry

end FourierSchur.FockUnitary.Family
end

end

-- Haar Crude Propagation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Integrating the scalar quadrature estimates of Appendix H.3 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse
variable {I H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {N : ℕ}

/-- Uniform bound over all strings of a specified length. -/
def Crude (N : ℕ) (R : ℝ) (v : ∀ d, (Fin d → I) → H) : Prop :=
  ∀ d ≤ N, ∀ a, ‖v d a‖ ≤ R^d

/-- On each pulse a differentiated string loses one coordinate, in at
most d ways and with a bounded data operator on the remaining string. -/
def Derivative (N : ℕ) (B T : ℝ) (v : ∀ d, (Fin d → I) → ℝ → H) : Prop :=
  ∀ d, d+1 ≤ N → ∀ a t, t ∈ Set.Icc 0 T →
    ∃ w : Fin (d+1) → H, HasDerivAt (v (d+1) a) (∑ i, w i) t ∧
      ∀ i, ∃ a' : Fin d → I, ‖w i‖ ≤ B * ‖v d a' t‖

theorem crude_step {B T R : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (v : ∀ d, (Fin d → I) → ℝ → H)
    (h : Derivative N B T v)
    (h0 : Crude N R (fun d a => v d a 0))
    (h1 : ∀ a t, t ∈ Set.Icc 0 T → ‖v 0 a t‖ ≤ 1) :
    ∀ t ∈ Set.Icc 0 T, Crude N (R + N*B*T) (fun d a => v d a t) := by sorry

end FourierSchur.HaarPulse

end
end

-- Haar Final Param
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Parameters in (7.2) and Appendix H.3

The pulse exponent is a natural number, as in the degree-four
product formula. The same exponent `degree c` works for the inverse
duration and the loss per letter in the hypothesis of G.4.
-/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.HaarFinalParam

variable {L c h d j u g r D : ℕ} {a A : ℝ}

def cap (L c : ℕ) := L^c
def cut (L c : ℕ) := (cap L c + L + 2)*L^2
def bits (L c D : ℕ) := Nat.clog 2 (max D (4*cut L c))
def power (c : ℕ) := 24*(c+4)
def radius (L c : ℕ) := (L:ℝ)^(power c)
def degree (c : ℕ) := 5 + 4*power c
def duration (L c : ℕ) := ((L:ℝ)^(degree c))⁻¹

theorem cut_pos (hL : 240 ≤ L) (c : ℕ) : 1 ≤ cut L c := by sorry

theorem cut_size (hL : 240 ≤ L) (c : ℕ) :
    48*(cut L c + 1) ≤ L^(c+4) := by sorry

theorem radius_bound (hL : 240 ≤ L) (c : ℕ) :
    (48*((cut L c:ℝ)+1))^24 ≤ radius L c := by sorry

theorem radius_ge (hL : 240 ≤ L) (c : ℕ) : (L:ℝ) ≤ radius L c := by sorry

theorem one_le_radius (hL : 240 ≤ L) (c : ℕ) : 1 ≤ radius L c := by sorry

theorem duration_range (hL : 240 ≤ L) (c : ℕ) :
    0 < duration L c ∧ duration L c ≤ 1 := by sorry

theorem small_time (hL : 240 ≤ L) (hh : h ≤ cap L c) :
    h * (duration L c * (1 + 8*radius L c^2)) ≤ 1/2 := by sorry

theorem radius_exp (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) :
    radius L c ≤ Real.exp (a*L) := by sorry

theorem padded_size (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) :
    D ≤ 2 ^ bits L c D ∧ 4 * cut L c ≤ 2 ^ bits L c D ∧
    ((2 ^ bits L c D:ℕ):ℝ) ≤ Real.exp ((a+1)*L) := by sorry

/-- The cutoff absorbs an exponential loss linear in the pulse count
and the degree. The conclusion retains an exponentially vanishing margin. -/
theorem cutoff_decay {b n : ℕ} (hL : 240 ≤ L) (ha : 0 ≤ a)
    (hl : (b:ℝ)*a + 1 ≤ L) (hn : n ≤ b*(cap L c + L + 2)) :
    Real.exp (a*L)^n / (radius L c)^cut L c ≤ Real.exp (-(L:ℝ)) := by sorry

end FourierSchur.HaarFinalParam

end
end

-- Haar Invariant
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Operator-valued invariant tensors, Appendix H.2

In the stable range b ≤ s a single column indexed by an injective word
determines the full commutant. Analytic uniqueness extends the intertwining
identity to singular matrices. Deleting one letter forces permutation support
in that column. Collapsing the alphabet then gives all other columns.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Haar

open scoped Matrix.Norms.L2Operator
open Finset
abbrev Mat (s : ℕ) := Matrix (Fin s) (Fin s) ℂ
abbrev Word (b s : ℕ) := Fin b → Fin s
abbrev Perm (b : ℕ) := Equiv.Perm (Fin b)
abbrev Kernel (b s : ℕ) (E : Type*) := Word b s → Word b s → E

variable {b s : ℕ}

def power (A : Mat s) (i k : Word b s) : ℂ := ∏ j, A (i j) (k j)

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def Intertwines (M : Kernel b s E) (A : Mat s) : Prop :=
  ∀ i k, (∑ x, power A i x • M x k) = ∑ y, power A y k • M i y

/-- The operator entries can lie in an arbitrary complex vector space. -/
theorem intertwines_all {M : Kernel b s E}
    (hu : ∀ U : unitary (Mat s), Intertwines M U.val) (A : Mat s) :
    Intertwines M A := by sorry

def erase (v : Fin s) : Mat s :=
  Matrix.of fun i j => if i = j ∧ i ≠ v then 1 else 0

theorem power_erase (v : Fin s) (a x : Word b s) :
    power (erase v) a x = if a = x ∧ v ∉ Set.range a then 1 else 0 := by sorry

theorem missing_letter {M : Kernel b s E}
    (h : ∀ A, Intertwines M A) {a e : Word b s} {v : Fin s}
    (he : v ∈ Set.range e) (ha : v ∉ Set.range a) : M a e = 0 := by sorry

theorem permute_of_cover {a e : Word b s} (he : Function.Injective e)
    (ha : Set.range e ⊆ Set.range a) : ∃ σ : Perm b, e ∘ σ = a := by sorry

theorem column_support {M : Kernel b s E}
    (h : ∀ A, Intertwines M A) (a : Word b s) {e : Word b s}
    (he : Function.Injective e) (ha : a ∉ Set.range fun σ : Perm b => e ∘ σ) :
    M a e = 0 := by sorry

def relabel (f : Fin s → Fin s) : Mat s :=
  Matrix.of fun i j => if i = f j then 1 else 0

theorem power_relabel (f : Fin s → Fin s) (i x : Word b s) :
    power (relabel f) i x = if i = f ∘ x then 1 else 0 := by sorry

theorem collapse {M : Kernel b s E} (h : ∀ A, Intertwines M A)
    (i e : Word b s) (f : Fin s → Fin s) :
    M i (f ∘ e) = ∑ x, if i = f ∘ x then M x e else 0 := by sorry

/-- Explicit operator-valued Schur–Weyl commutant formula. No averaging
or scalar commutativity of the entries of M is required. -/
theorem stable_commutant {M : Kernel b s E}
    (hu : ∀ U : unitary (Mat s), Intertwines M U.val)
    {e : Word b s} (he : Function.Injective e) (i k : Word b s) :
    M i k = Moments.permutationExpansion (fun σ => M (e ∘ σ) e) i k := by sorry

/-- The two equalities (H.2) simultaneously, with denominator a^b cleared.
The injection lists b disjoint test sets of cardinality a. -/
theorem invariant_coefficients {M : Kernel b s E}
    (hu : ∀ U : unitary (Mat s), Intertwines M U.val) (hbs : b ≤ s)
    {a : ℕ} (e : Fin b × Fin a ↪ Fin s) :
    ∃ c : Perm b → E,
      (∀ i k, M i k = Moments.permutationExpansion c i k) ∧
      (∀ π, (∑ z : Fin b → Fin a, M (fun j => e (j,z j))
        ((fun j => e (j,z j)) ∘ (π : Perm b).symm)) = (a^b) • c π) := by sorry

end FourierSchur.Haar

end
end

-- Haar Triangle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Loop counting under endpoint reconnection in H.2 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarOrder
open Equiv.Perm
variable {V W : Type*} [Fintype V] [Fintype W]

theorem orbit_step (p : Equiv.Perm V) (x : V) : orbit p (p x) = orbit p x := by sorry

theorem orbit_covered (p : Equiv.Perm V) : Function.Surjective (orbit p) := by sorry

theorem cycles_le (p : Equiv.Perm V) : Nat.card (OrbitOf p) ≤ Fintype.card V := by sorry

theorem cycles_distance (p : Equiv.Perm V) :
    Nat.card (OrbitOf p) + distance p = Fintype.card V := by sorry

variable [DecidableEq V]

/-- Swapping the successors of vertices on distinct cycles joins their cycles. -/
theorem join_orbit (p : Equiv.Perm V) {i j : V} (h : ¬p.SameCycle i j) :
    orbit (p * Equiv.swap i j) i = orbit (p * Equiv.swap i j) j := by sorry

theorem join_strict (p : Equiv.Perm V) {i j : V} (h : ¬p.SameCycle i j) :
    distance p < distance (p * Equiv.swap i j) := by sorry

theorem split_step {p : Equiv.Perm V} {i : V} (h : p i ≠ i) :
    distance (p * Equiv.swap i (p i)) < distance p := by sorry

omit [DecidableEq V] in
theorem triangle (p q : Equiv.Perm V) : distance (p*q) ≤ distance p + distance q := by sorry

omit [DecidableEq V] in
theorem loop_budget (p q : Equiv.Perm V) (hp : Nat.card (OrbitOf p) ≤ 1) :
    Nat.card (OrbitOf (p*q)) ≤ distance q + 1 := by sorry

omit [DecidableEq V] in
theorem parallel_distance (p : Equiv.Perm V) (q : Equiv.Perm W) :
    distance (Equiv.sumCongr p q) ≤ distance p + distance q := by sorry

end FourierSchur.HaarOrder

end
end

-- Haar Wick
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The ordered Wick expansion in Appendix H.2
The matching list depends only on the list of occurrences, even if the
operators, their labels and the two vacuum factors vary.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarWick
open Finset
variable {V E : Type*}

abbrev Pairs (V : Type*) := List (V × V)

def vertices : Pairs V → List V
  | [] => []
  | (i,j)::P => i :: j :: vertices P

def weight (c : V → V → ℂ) : Pairs V → ℂ
  | [] => 1
  | (i,j)::P => c i j * weight c P

theorem erase_perm (L : List V) (i : Fin L.length) :
    (L.get i :: L.eraseIdx i.val).Perm L := by sorry

variable [Ring E] [Algebra ℂ E]

structure Rule (V E : Type*) [Ring E] [Algebra ℂ E] where
  bra : E
  ket : E
  field : V → E
  lower : V → E
  cov : V → V → ℂ
  init : ∀ x, bra * field x = bra * lower x
  last : ∀ x, lower x * ket = 0
  move : ∀ x y, lower x * field y = field y * lower x + cov x y • (1 : E)

namespace Rule

variable (R : Rule V E)

def suffix (L : List V) : E := (L.map R.field).prod * R.ket

def value (L : List V) : E := R.bra * R.suffix L

theorem suffix_cons (x : V) (L : List V) :
    R.suffix (x::L) = R.field x * R.suffix L := by sorry

theorem commute_lower (x : V) (L : List V) :
    R.lower x * R.suffix L =
      ∑ i : Fin L.length, R.cov x (L.get i) • R.suffix (L.eraseIdx i.val) := by sorry

theorem contract (x : V) (L : List V) :
    R.value (x::L) = ∑ i : Fin L.length,
      R.cov x (L.get i) • R.value (L.eraseIdx i.val) := by sorry

end Rule

/-- Every occurrence is paired and the number of terms is at most a
factorial. All patterns are chosen before the operators or their labels. -/
theorem expansion (L : List V) :
    ∃ n : ℕ, n ≤ L.length.factorial ∧ ∃ P : Fin n → Pairs V,
      (∀ a, (vertices (P a)).Perm L) ∧
      ∀ R : Rule V E,
        R.value L = (∑ a, weight R.cov (P a)) • (R.bra * R.ket) := by sorry

end FourierSchur.HaarWick

end
end

-- Haar Merge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Contracting adjacent cycle edges in the full assignment sum (H.2) -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarOrder

open Finset
variable {V I E : Type*} [DecidableEq V] [Fintype V] [Fintype I] [Ring E]

abbrev Family (V I E : Type*) := V → Matrix I I E

def blocks (X : Family V I E) : Blocks V I E := fun i _ a b => X i a b

omit [DecidableEq V] [Fintype V] [Fintype I] in
theorem blocks_eq (A : Blocks V I E) (p : Equiv.Perm V) (z : V → I) (l : List V) :
    product (blocks (fun i => Matrix.of (A i (p i)))) p z l = product A p z l := by sorry

/-- Exchanging an independent uniform coordinate with the i-th coordinate
preserves the sum. This lets us keep the set of all assignments unchanged. -/
theorem sum_update (i : V) (f : (V → I) → E) :
    Fintype.card I • (∑ z, f z) = ∑ z, ∑ a, f (Function.update z i a) := by sorry

theorem singleton_factor [DecidableEq I] (X : Family V I E)
    (p : Equiv.Perm V) (i : V) (l : List V) (hi : i ∉ l) (hp : p i = i) :
    Fintype.card I • tour (blocks X) p (i :: l) =
      Matrix.trace (X i) * tour (blocks X) p l := by sorry

/-- Replace the two successive edges j → i and i → p(i) by their matrix product. -/
def merged (X : Family V I E) (i j : V) : Family V I E :=
  Function.update X j (X j * X i)

omit [Fintype V] in
theorem product_away (X : Family V I E) (p : Equiv.Perm V)
    (z : V → I) (a : I) (i j : V) (hp : p j = i) (L : List V)
    (hi : i ∉ L) (hj : j ∉ L) :
    product (blocks X) p (Function.update z i a) L =
    product (blocks (merged X i j)) (splice p i j) z L := by sorry

theorem merge_adjacent (X : Family V I E) (p : Equiv.Perm V)
    (i j : V) (hp : p j = i) (P Q : List V)
    (hn : (P ++ j :: i :: Q).Nodup) :
    Fintype.card I • tour (blocks X) p (P ++ j :: i :: Q) =
      tour (blocks (merged X i j)) (splice p i j) (P ++ j :: Q) := by sorry

end FourierSchur.HaarOrder

end
end

-- Fock Domain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The algebraic domain inside the Hilbert space

All the data and oscillator operators restrict to this single dense
domain. Their algebraic stars are their adjoints in the inner product
identity on that domain. No boundedness assumption on an operator is needed.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockDomain

open FourierSchur.Fock
open scoped Classical

abbrev Hilbert (X : Type*) := lp (fun _ : X => ℂ) 2

variable {X : Type*}

theorem mem_square (v : Vec X) : Memℓp (fun i => v i) 2 := by sorry

def inclusion (X : Type*) : Vec X →ₗ[ℂ] Hilbert X where
  toFun v := ⟨fun i => v i, mem_square v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem inclusion_apply (v : Vec X) (i : X) : inclusion X v i = v i := by sorry

theorem inclusion_injective (X : Type*) : Function.Injective (inclusion X) := by sorry

theorem inclusion_single (i : X) (c : ℂ) :
    inclusion X (Finsupp.single i c) = lp.single 2 i c := by sorry

def domain (X : Type*) : Submodule ℂ (Hilbert X) := LinearMap.range (inclusion X)

theorem domain_dense (X : Type*) : Dense (domain X : Set (Hilbert X)) := by sorry

theorem hilbert_pairing (v w : Vec X) :
    inner ℂ (inclusion X v) (inclusion X w) = pairing v w := by sorry

def ontoDomain (X : Type*) : Vec X ≃ₗ[ℂ] domain X :=
  LinearEquiv.ofInjective _ (inclusion_injective X)

def restrict (a : Op X) : Module.End ℂ (domain X) :=
  (ontoDomain X).conj (act a)

theorem invariant (a : Op X) (v : Vec X) :
    ((restrict a (ontoDomain X v)) : Hilbert X) = inclusion X (act a v) := by sorry

theorem star_on_domain (a : Op X) (v w : domain X) :
    inner ℂ ((restrict a v) : Hilbert X) (w : Hilbert X) =
      inner ℂ (v : Hilbert X) ((restrict (star a) w) : Hilbert X) := by sorry

end FourierSchur.FockDomain

end
end
