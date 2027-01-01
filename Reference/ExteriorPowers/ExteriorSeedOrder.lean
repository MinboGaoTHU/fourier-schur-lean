import Reference.ExteriorPowers.ExteriorFlow
import Reference.HarmonicAnalysis.HaarActionPin
import Reference.HarmonicAnalysis.HaarGramBound
import Mathlib.Analysis.InnerProductSpace.Adjoint

-- Exterior Seed Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Expansion of a commutator through an ordered list. Each occurrence
is distinguishable even when several physical entries coincide. -/
set_option autoImplicit false
set_option maxHeartbeats 610000
noncomputable section
namespace FourierSchur.ExteriorSeed
open ExteriorPulse Fock Collective
open scoped Classical
variable {V R : Type*} [DecidableEq V] [Ring R] {L : List V} {i j : V}

omit [Ring R] in
theorem replace_at {f : V → R} (s : V) (z : R) (h : s ∉ L) :
    (L.map (Function.update f s z)) = L.map f := by sorry

theorem ordered_bracket (U : R) (f : V → R) (hL : L.Nodup) :
    bracket U (L.map f).prod =
      ∑ s ∈ L.toFinset, (L.map (Function.update f s (bracket U (f s)))).prod := by sorry

theorem map_replaced (f : V → R) (hL : L.Nodup) (hj : j ∈ L) :
    ∃ P Q : R, ∀ t, (L.map (Function.update f j t)).prod = P*t*Q := by sorry

omit [Ring R] in
theorem map_fused {f g : V → R} (_hi : i ∉ L) (i' : V)
    (h : ∀ u ∈ L, u ≠ i' → f u = g u) :
    L.map (Function.update f i' (g i')) = L.map g := by sorry

variable {Γ X : Type*} [DecidableEq Γ] {r : ℕ}

def word (X : Type*) (p q : V → Bool) (γ : V → Γ) (x y : V → Fin r) (i : V) :=
  entry X (γ i) (p i) (q i) (x i) (y i)

theorem fuse_right (X : Type*) (p q : V → Bool) (γ : V → Γ) (x y : V → Fin r)
    (hi : i ∉ L) (j : V) :
    L.map (Function.update (word X p q γ x y) j (entry X (γ j) (p j) (q i) (x j) (y i))) =
      L.map (word X p (q ∘ Equiv.swap i j) γ x (y ∘ Equiv.swap i j)) := by sorry

theorem fuse_left (X : Type*) (p q : V → Bool) (γ : V → Γ) (x y : V → Fin r)
    (hi : i ∉ L) (j : V) :
    L.map (Function.update (word X p q γ x y) j (entry X (γ j) (p i) (q j) (x i) (y j))) =
      L.map (word X (p ∘ Equiv.swap i j) q γ (x ∘ Equiv.swap i j) y) := by sorry

end FourierSchur.ExteriorSeed

end
end

-- Exterior Seed Recursion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Successive contractions reconnect one row to one column, in both
orientations. The right hand side retains the order of all other entries. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.ExteriorSeed
open ExteriorPulse Fock Collective
open scoped Classical
variable {V Γ X : Type*} [DecidableEq V] [Fintype Γ] [DecidableEq Γ] {r : ℕ}
  {L : List V} {i j : V}

abbrev Kernel (Γ V : Type*) (r : ℕ) := (V → Γ) → (V → Fin r) → (V → Fin r) → ℂ

def right (i j : V) (p q : V → Bool) (f : Kernel Γ V r) : Kernel Γ V r :=
  fun γ x y =>
    if γ i = γ j ∧ p i = q j ∧ x i = y j then
      (r:ℂ)⁻¹ * f γ x (y ∘ Equiv.swap i j) else 0

def left (i j : V) (p q : V → Bool) (f : Kernel Γ V r) : Kernel Γ V r :=
  fun γ x y =>
    if γ i = γ j ∧ p j = q i ∧ x j = y i then
      (r:ℂ)⁻¹ * f γ (x ∘ Equiv.swap i j) y else 0

theorem split_entry (x₀ : X) (p q : V → Bool) (γ : V → Γ) (x y : V → Fin r)
    (hL : L.Nodup) (hi : i ∉ L) (hj : j ∈ L) :
    let f := word X p q γ x y
    expect (vacuum Γ r x₀) (L.map (Function.update f j (bracket (f i) (f j)))).prod =
      right i j p q (moment x₀ L p (q ∘ Equiv.swap i j)) γ x y -
      left i j p q (moment x₀ L (p ∘ Equiv.swap i j) q) γ x y := by sorry

theorem empty_step (x₀ : X) (p q : V → Bool) (γ : V → Γ) (x y : V → Fin r)
    (hL : L.Nodup) (hi : i ∉ L) (hp : p i = false) :
    moment x₀ (i::L) p q γ x y =
      ∑ j ∈ L.toFinset,
        (right i j p q (moment x₀ L p (q ∘ Equiv.swap i j)) γ x y -
         left i j p q (moment x₀ L (p ∘ Equiv.swap i j) q) γ x y) := by sorry

end FourierSchur.ExteriorSeed

end
end

-- Exterior Seed Match
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Tested matchings for the ordered contractions of a filled exterior power. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.ExteriorSeed
open ExteriorPulse HaarOrder
open scoped Classical
variable {V Γ X : Type*} {r : ℕ} {L : List V} {i j : V} {π : Equiv.Perm V}

def Fixed (L : List V) (π : Equiv.Perm V) : Prop := ∀ u, u ∉ L → π u = u

def test (L : List V) (π : Equiv.Perm V) (γ : V → Γ) (x y : V → Fin r) : Prop :=
  ∀ u ∈ L, γ u = γ (π u) ∧ x u = y (π u)

theorem Fixed.cons (h : Fixed L π) (i : V) : Fixed (i::L) π := by sorry

theorem test_cons (h : Fixed L π) (hi : i ∉ L) (γ : V → Γ) (x y : V → Fin r) :
    test (i::L) π γ x y ↔ x i = y i ∧ test L π γ x y := by sorry

variable [DecidableEq V]

theorem Fixed.right (h : Fixed L π) (i : V) (hj : j ∈ L) :
    Fixed (i::L) (Equiv.swap i j * π) := by sorry

theorem Fixed.left (h : Fixed L π) (i : V) (hj : j ∈ L) :
    Fixed (i::L) (π * Equiv.swap i j) := by sorry

theorem swap_label {γ : V → Γ} (h : γ i = γ j) (u : V) :
    γ (Equiv.swap i j u) = γ u := by sorry

theorem test_right (h : Fixed L π) (hi : i ∉ L) (j : V) (γ : V → Γ) (x y : V → Fin r) :
    test (i::L) (Equiv.swap i j * π) γ x y ↔
      (γ i = γ j ∧ x i = y j) ∧ test L π γ x (y ∘ Equiv.swap i j) := by sorry

theorem test_left (h : Fixed L π) (hi : i ∉ L) (hj : j ∈ L) (γ : V → Γ) (x y : V → Fin r) :
    test (i::L) (π * Equiv.swap i j) γ x y ↔
      (γ i = γ j ∧ x j = y i) ∧ test L π γ (x ∘ Equiv.swap i j) y := by sorry

variable [Fintype V]

theorem dist_left (π : Equiv.Perm V) (i j : V) :
    distance (π * Equiv.swap i j) ≤ distance π + 1 := by sorry

theorem dist_right (π : Equiv.Perm V) (i j : V) :
    distance (Equiv.swap i j * π) ≤ distance π + 1 := by sorry

omit [DecidableEq V] in
theorem coeff_step {σ : Equiv.Perm V} {w : ℂ} [NeZero r]
    (h : ‖w‖ * (r:ℝ)^distance π ≤ 1) (hd : distance σ ≤ distance π + 1) :
    ‖(r:ℂ)⁻¹ * w‖ * (r:ℝ)^distance σ ≤ 1 := by sorry

end FourierSchur.ExteriorSeed

end
end

-- Exterior Seed Expansion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Finite matchings with quantitative support, cardinality and weight bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.ExteriorSeed
open ExteriorPulse HaarOrder
open scoped Classical
variable {V Γ X : Type*} {r : ℕ} {L : List V} {i j : V} {π : Equiv.Perm V}

variable [Fintype V] {n m : ℕ} {f g : Kernel Γ V r}

def Expansion (L : List V) (n : ℕ) (f : Kernel Γ V r) : Prop :=
  ∃ (J : Type) (_ : Fintype J), Fintype.card J ≤ n ∧
    ∃ (ν : J → Equiv.Perm V) (w : J → ℂ),
      (∀ z, Fixed L (ν z)) ∧ (∀ z, ‖w z‖ * (r:ℝ)^distance (ν z) ≤ 1) ∧
      ∀ γ x y, f γ x y = ∑ z, if test L (ν z) γ x y then w z else 0

theorem Expansion.finite (h : Expansion L n f) :
    ∃ j, j ≤ n ∧ ∃ (ν : Fin j → Equiv.Perm V) (w : Fin j → ℂ),
      (∀ z, Fixed L (ν z)) ∧ (∀ z, ‖w z‖ * (r:ℝ)^distance (ν z) ≤ 1) ∧
      ∀ γ x y, f γ x y = ∑ z, if test L (ν z) γ x y then w z else 0 := by sorry

theorem Expansion.zero : Expansion L n (0 : Kernel Γ V r) := by sorry

theorem Expansion.mono (h : Expansion L n f) (hm : n ≤ m) : Expansion L m f := by sorry

theorem Expansion.add (hf : Expansion L n f) (hg : Expansion L m g) :
    Expansion L (n+m) (f+g) := by sorry

theorem Expansion.neg (hf : Expansion L n f) : Expansion L n (-f) := by sorry

theorem Expansion.sub (hf : Expansion L n f) (hg : Expansion L m g) :
    Expansion L (n+m) (f-g) := by sorry

theorem Expansion.sum {ι : Type*} {s : Finset ι} {F : ι → Kernel Γ V r}
    (h : ∀ j ∈ s, Expansion L n (F j)) : Expansion L (s.card*n) (∑ j ∈ s, F j) := by sorry

theorem Expansion.diagonal (hf : Expansion L n f) (hi : i ∉ L) :
    Expansion (i::L) n (fun γ x y => if x i = y i then f γ x y else 0) := by sorry

end FourierSchur.ExteriorSeed

end
end

-- Exterior Seed Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Closure of admissible finite expansions under either contraction. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.ExteriorSeed
open ExteriorPulse HaarOrder
open scoped Classical
variable {V Γ X : Type*} {r : ℕ} {L : List V} {i j : V} {π : Equiv.Perm V}

variable [Fintype V] [DecidableEq V] [DecidableEq Γ] [NeZero r] {n : ℕ} {f : Kernel Γ V r}

theorem Expansion.right_step (hf : Expansion L n f) (hi : i ∉ L) (hj : j ∈ L)
    (p q : V → Bool) : Expansion (i::L) n (right i j p q f) := by sorry

theorem Expansion.left_step (hf : Expansion L n f) (hi : i ∉ L) (hj : j ∈ L)
    (p q : V → Bool) : Expansion (i::L) n (left i j p q f) := by sorry

end FourierSchur.ExteriorSeed

end
end

-- Exterior Seed Moment
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact vacuum expansion in the original order, with ≤ 2^c c! matchings. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.ExteriorSeed
open ExteriorPulse HaarOrder
open scoped Classical
variable {V Γ X : Type*} {r : ℕ} {L : List V} {i j : V} {π : Equiv.Perm V}

variable [Fintype V] [DecidableEq V] [Fintype Γ] [DecidableEq Γ] [NeZero r]

def count (n : ℕ) := 2^n * n.factorial

theorem count_mono : Monotone count := by sorry

theorem count_step (n : ℕ) : n * (count n + count n) ≤ count (n+1) := by sorry

theorem moment_expansion (x₀ : X) (p q : V → Bool) (hL : L.Nodup) :
    Expansion L (count L.length) (moment (Γ:=Γ) (r:=r) x₀ L p q) := by sorry

end FourierSchur.ExteriorSeed

end
end

-- Exterior Seed Padded
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Identity slots become fixed points. The independent bank label is
checked in the scalar coefficient, before the Haar label sum. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.ExteriorSeed
open ExteriorPulse HaarOrder
open scoped Classical
variable {V Γ X : Type*} {r : ℕ} {L : List V} {i j : V} {π : Equiv.Perm V}

open HaarLoops
variable {b c g : ℕ}

def active (idle : Fin c → Bool) := (List.finRange c).filter (fun u => !(idle u))

theorem active_mem (idle : Fin c → Bool) (u : Fin c) :
    u ∈ active idle ↔ idle u = false := by sorry

theorem active_length (idle : Fin c → Bool) : (active idle).length ≤ c := by sorry

theorem test_active (a idle : Fin c → Bool) (ν : Equiv.Perm (Fin c))
    (hν : Fixed (active idle) ν) (i o : Labels b c g r) :
    ((∀ u, idle u = true → i.2 (.inr u) = o.2 (.inr u)) ∧
      test (active idle) ν (fun u => (a u,o.1 (.inr u)))
        (fun u => i.2 (.inr u)) (fun u => o.2 (.inr u))) ↔
      auxMatch ν i o ∧ ∀ u, a u = a (ν u) := by sorry

theorem skip_idle (a p q idle : Fin c → Bool) (i o : Labels b c g r) :
    auxKernel a p q idle i o =
      if ∀ u, idle u = true → i.2 (.inr u) = o.2 (.inr u) then
        moment () (active idle) p q (fun u => (a u,o.1 (.inr u)))
          (fun u => i.2 (.inr u)) (fun u => o.2 (.inr u))
      else 0 := by sorry

def selected (a : Fin c → Bool) (ν : Equiv.Perm (Fin c)) (w : ℂ) : ℂ :=
  if ∀ u, a u = a (ν u) then w else 0

theorem active_term (a idle : Fin c → Bool) (ν : Equiv.Perm (Fin c))
    (hν : Fixed (active idle) ν) (w : ℂ) (i o : Labels b c g r) :
    (if ∀ u, idle u = true → i.2 (.inr u) = o.2 (.inr u) then
      if test (active idle) ν (fun u => (a u,o.1 (.inr u)))
        (fun u => i.2 (.inr u)) (fun u => o.2 (.inr u)) then w else 0 else 0) =
      auxTerm ν (selected a ν w) i o := by sorry

end FourierSchur.ExteriorSeed

end
end

-- Exterior Seed Kernel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Ordered exterior-vacuum kernel supplied to the open Haar diagrams. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace FourierSchur.ExteriorSeed
open HaarOrder HaarLoops
open scoped Classical
variable {b c g r : ℕ} [NeZero r]

theorem aux_kernel (a p q idle : Fin c → Bool) :
    ∃ j, j ≤ 2^c*c.factorial ∧ ∃ ν : Fin j → Equiv.Perm (Fin c), ∃ w : Fin j → ℂ,
      (∀ z, ‖w z‖ * (r:ℝ)^(distance (ν z)) ≤ 1) ∧
      ∀ i o : Labels b c g r, auxKernel a p q idle i o = ∑ z, auxTerm (ν z) (w z) i o := by sorry

theorem aux_kernel_norm (a p q idle : Fin c → Bool) (i o : Labels b c g r) :
    ‖auxKernel a p q idle i o‖ ≤ ↑(2^c*c.factorial : ℕ) := by sorry

end FourierSchur.ExteriorSeed

end
end

-- Exterior Flow Poly
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exterior analogue of the finite sums in HaarPolyWeight and HaarFlowPoly.
Here auxiliary entries are complete group matrices. A product has a count
of exposed data factors in addition to its total degree. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Finset
open scoped Classical
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {g r m u v d e : ℕ}
  {I : Type*} [Fintype I]

structure Seed (𝔸 : Type) [Ring 𝔸] [Algebra ℂ 𝔸] (g r : ℕ) where
  data : Bool → 𝔸
  aux : Bool → 𝔸
  num : Numerical g r → 𝔸

variable {Ω : Seed 𝔸 g r}

def Seed.pin (Ω : Seed 𝔸 g r) (X : 𝔸) :=
  ∑ i : Fin g, Ω.num (HaarFlow.projection r i) * X * Ω.num (HaarFlow.projection r i)

/-- The two active auxiliary alphabets count once in degree and never
increase the unpinched data count. -/
inductive Product (Ω : Seed 𝔸 g r) : ℕ → ℕ → 𝔸 → Prop
| empty : Product Ω 0 0 1
| numerical (N : Numerical g r) : Product Ω 0 0 (Ω.num N)
| data (w : Bool) : Product Ω 1 1 (Ω.data w)
| aux (w : Bool) : Product Ω 1 0 (Ω.aux w)
| mul {d u e v : ℕ} {X Y : 𝔸} :
    Product Ω d u X → Product Ω e v Y → Product Ω (d+e) (u+v) (X*Y)
| pinch {d u : ℕ} {X : 𝔸} :
    Product Ω d u X → u ≤ 1 → Product Ω d 0 (Ω.pin X)

structure Formula {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {g r : ℕ} (Ω : Seed 𝔸 g r) where
  degree : ℕ
  exposed : ℕ
  M : 𝔸
  valid : Product Ω degree exposed M

namespace Formula

def weight (P : Formula Ω) (R : ℝ) : ℝ :=
  R ^ P.degree * (g:ℝ)^P.exposed

def times (P Q : Formula Ω) : Formula Ω :=
  ⟨P.degree+Q.degree,P.exposed+Q.exposed,P.M*Q.M,P.valid.mul Q.valid⟩

theorem times_weight (P Q : Formula Ω) (R : ℝ) :
    (P.times Q).weight R = P.weight R * Q.weight R := by sorry

def pin (P : Formula Ω) (h : P.exposed ≤ 1) : Formula Ω :=
  ⟨P.degree,0,Ω.pin P.M,P.valid.pinch h⟩

theorem pin_weight (P : Formula Ω) (h : P.exposed = 1) (R : ℝ) :
    P.weight R = g * (P.pin h.le).weight R := by sorry

def mass (P : I → Formula Ω) (z : I → ℂ) (R : ℝ) :=
  ∑ i, ‖z i‖ * (P i).weight R

end Formula

structure Poly {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {g r : ℕ} (Ω : Seed 𝔸 g r) where
  I : Type
  finite : Fintype I
  c : I → ℂ
  term : I → Formula Ω

attribute [instance] Poly.finite

namespace Poly
variable (P Q S : Poly Ω) (R : ℝ)

abbrev atom (p : Formula Ω) : Poly Ω :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => p⟩

abbrev empty (Ω : Seed 𝔸 g r) : Poly Ω :=
  atom ⟨0,0,1,Product.empty⟩

abbrev numerical (Ω : Seed 𝔸 g r) (A : Numerical g r) : Poly Ω :=
  atom ⟨0,0,Ω.num A,.numerical A⟩

abbrev times : Poly Ω where
  I := P.I × Q.I
  finite := inferInstance
  c i := P.c i.1 * Q.c i.2
  term i := (P.term i.1).times (Q.term i.2)

abbrev add (P Q : Poly Ω) : Poly Ω where
  I := P.I ⊕ Q.I
  finite := inferInstance
  c := Sum.elim P.c Q.c
  term := Sum.elim P.term Q.term

abbrev scale (z : ℂ) (P : Poly Ω) : Poly Ω :=
  {P with c := fun i => z * P.c i}

abbrev collect {J : Type} [Fintype J] (F : J → Poly Ω) : Poly Ω where
  I := Σ j, (F j).I
  finite := inferInstance
  c i := (F i.1).c i.2
  term i := (F i.1).term i.2

def mass : ℝ := Formula.mass P.term P.c R

def value (m : ℕ) : 𝔸 :=
  ∑ i, if (P.term i).degree ≤ m then P.c i • (P.term i).M else 0

def Order (d u : ℕ) : Prop := ∀ i, d ≤ (P.term i).degree ∧ (P.term i).exposed = u

abbrev pin (h : P.Order d 1) : Poly Ω :=
  {P with term := fun i => (P.term i).pin (h i).2.le}

theorem atom_order (p : Formula Ω) :
    (atom p).Order p.degree p.exposed := by sorry

theorem empty_order : (empty Ω).Order 0 0 := by sorry

theorem numerical_order (A : Numerical g r) :
    (numerical Ω A).Order 0 0 := by sorry

theorem Order.times {P Q : Poly Ω} (h : P.Order d u) (h' : Q.Order e v) :
    (P.times Q).Order (d+e) (u+v) := by sorry

theorem Order.scale {P : Poly Ω} (h : P.Order d u) (z : ℂ) :
    (scale z P).Order d u := by sorry

theorem Order.add {P Q : Poly Ω} (h : P.Order d u) (h' : Q.Order d u) :
    (P.add Q).Order d u := by sorry

theorem Order.collect {J : Type} [Fintype J] {F : J → Poly Ω}
    (h : ∀ j, (F j).Order d u) : (Poly.collect F).Order d u := by sorry

theorem Order.weaken {P : Poly Ω} (h : P.Order d u) (he : e ≤ d) :
    P.Order e u := by sorry

theorem Order.pin {P : Poly Ω} (h : P.Order d 1) :
    (P.pin h).Order d 0 := by sorry

theorem mass_nonneg (hR : 0 ≤ R) : 0 ≤ P.mass R := by sorry

theorem atom_mass (p : Formula Ω) : (atom p).mass R = p.weight R := by sorry

theorem empty_mass : (empty Ω).mass R = 1 := by sorry

theorem numerical_mass (A : Numerical g r) : (numerical Ω A).mass R = 1 := by sorry

theorem mass_times : (P.times Q).mass R = P.mass R * Q.mass R := by sorry

theorem mass_add : (P.add Q).mass R = P.mass R + Q.mass R := by sorry

theorem mass_scale (z : ℂ) : (scale z P).mass R = ‖z‖ * P.mass R := by sorry

theorem mass_collect {J : Type} [Fintype J] (F : J → Poly Ω) :
    (collect F).mass R = ∑ j, (F j).mass R := by sorry

theorem mass_pin (h : P.Order d 1) : P.mass R = g * (P.pin h).mass R := by sorry

theorem value_zero (h : P.Order d u) (hd : m < d) : P.value m = 0 := by sorry

theorem value_atom (p : Formula Ω) :
    (atom p).value m = if p.degree ≤ m then p.M else 0 := by sorry

theorem value_empty : (empty Ω).value m = 1 := by sorry

theorem value_add : (P.add Q).value m = P.value m + Q.value m := by sorry

theorem value_scale (z : ℂ) : (scale z P).value m = z • P.value m := by sorry

theorem value_times_add :
    ((P.add Q).times S).value m = (P.times S).value m + (Q.times S).value m := by sorry

theorem value_times_scale (z : ℂ) :
    ((scale z P).times Q).value m = z • (P.times Q).value m := by sorry

theorem value_times_collect {J : Type} [Fintype J] (F : J → Poly Ω) :
    ((collect F).times P).value m = ∑ j, ((F j).times P).value m := by sorry

theorem value_assoc :
    ((P.times Q).times S).value m = (P.times (Q.times S)).value m := by sorry

theorem value_left_empty :
    ((empty Ω).times P).value m = P.value m := by sorry

theorem value_left_numerical (A : Numerical g r) :
    ((numerical Ω A).times P).value m = Ω.num A * P.value m := by sorry

end Poly
end FourierSchur.ExteriorFlow

end
end

-- Exterior Flow Defect
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Appendix I. (H.4) for exterior products, following HaarFlowDefect and HaarFlowPin. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Finset FockUnitary
open scoped Classical
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {g r m u v d e : ℕ} {Ω : Seed 𝔸 g r}

open HaarFlow (Bounded projection)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {L : 𝔸 →ₗ[ℂ] E} {R δ ε M : ℝ}
  {P Q : Poly Ω} {A B : Module.End ℂ E}

def Defect (L : 𝔸 →ₗ[ℂ] E) (m : ℕ) (R : ℝ)
    (P : Poly Ω) (A : Module.End ℂ E) (δ : ℝ) : Prop :=
  ∀ S, ‖A (L (S.value m)) - L ((P.times S).value m)‖ ≤ δ * S.mass R

theorem Defect.mono (h : Defect L m R P A δ) (hR : 0 ≤ R) (he : δ ≤ ε) :
    Defect L m R P A ε := by sorry

theorem Defect.add (h : Defect L m R P A δ) (h' : Defect L m R Q B ε) :
    Defect L m R (P.add Q) (A+B) (δ+ε) := by sorry

theorem Defect.scale (h : Defect L m R P A δ) (z : ℂ) :
    Defect L m R (P.scale z) (z • A) (‖z‖ * δ) := by sorry

/-- First line of (H.4), using ordinary matrix multiplication on the
exact side and the explicit weighted expansion on the other. -/
theorem Defect.mul (h : Defect L m R P A δ) (h' : Defect L m R Q B ε)
    (hA : Bounded M A) (hm : 0 ≤ M) :
    Defect L m R (P.times Q) (A*B) (M*ε + Q.mass R*δ) := by sorry

/-- The numerical action used in the polynomial calculus is exact and
contractive on the target space. -/
structure NumericalAction (Ω : Seed 𝔸 g r) (L : 𝔸 →ₗ[ℂ] E) where
  act : Numerical g r → Module.End ℂ E
  bound : ∀ N, Bounded 1 (act N)
  exact_action : ∀ N X, act N (L X) = L (Ω.num N * X)

namespace NumericalAction
variable (N : NumericalAction Ω L)

theorem numerical (C : Numerical g r) :
    Defect L m R (Poly.numerical Ω C) (N.act C) 0 := by sorry

theorem left (h : Defect L m R P A δ) (C : Numerical g r) :
    Defect L m R ((Poly.numerical Ω C).times P) (N.act C*A) δ := by sorry

theorem right (h : Defect L m R P A δ) (C : Numerical g r) :
    Defect L m R (P.times (Poly.numerical Ω C)) (A*N.act C) δ := by sorry

end NumericalAction
theorem Poly.value_pin (P S : Poly Ω) (h : P.Order d 1) :
    ((P.pin h).times S).value m =
    ∑ a : Fin g, Ω.num (projection r a) *
      (P.times ((numerical Ω (projection r a)).times S)).value m := by sorry

namespace NumericalAction
variable (N : NumericalAction Ω L)

def pinch (A : Module.End ℂ E) : Module.End ℂ E :=
  ∑ a : Fin g, N.act (projection r a) * (A * N.act (projection r a))

theorem pin (h : Defect L m R P A δ) (hp : P.Order d 1) :
    Defect L m R (P.pin hp) (N.pinch A) (g * δ) := by sorry

end NumericalAction

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Kernel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Haar trace bound for the alternating tensor. The exterior matching family may have an extra factor 2^c. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}

abbrev Kernel (b c g r : ℕ) := Labels b c g r → Labels b c g r → ℂ

def Resolution (A : Kernel b c g r) : Prop :=
  ∃ j, j ≤ 2^c*c.factorial ∧ ∃ ν : Fin j → Perm c, ∃ w : Fin j → ℂ,
    (∀ z, ‖w z‖ * (r:ℝ)^(distance (ν z)) ≤ 1) ∧
    ∀ i o, A i o = ∑ z, auxTerm (ν z) (w z) i o

variable [NeZero g] [NeZero r]

def haarValue (B : Branch b c g r n) (A : Kernel b c g r) (k l : ℕ) : HaarTrace.Op (States k l g r) :=
  raw B.τ B.K B.left B.right (dataKernel k l B.dual B.which B.lo B.hi)
    A

theorem haar_bound (B : Branch b c g r n)
    {A : Kernel b c g r} (hA : Resolution A) (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (hb : b ≤ g*r) :
    ‖haarValue B A k l‖ ≤ (g:ℝ)^(n+1) * r * cost b c * 2^c := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Exp
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exponential inequality of (H.4) for exterior products. We use the original vector-valued HaarFlow.hybrid on the finite cutoff. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Finset FockUnitary
open scoped Classical
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {g r m u v d e : ℕ} {Ω : Seed 𝔸 g r}

open HaarFlow (Bounded coeff coeff_initial coeff_deriv coeff_nonneg coeff_zero hybrid flow_bound)
namespace Poly
variable (P S : Poly Ω)

noncomputable def powers : ℕ → Poly Ω
  | 0 => empty Ω
  | n+1 => P.times (powers n)

abbrev series (m : ℕ) (t : ℝ) : Poly Ω :=
  collect fun n : Fin (m+1) => scale (coeff t n) (P.powers n)

theorem Order.powers {P : Poly Ω} (h : P.Order 1 0) (n : ℕ) :
    (P.powers n).Order n 0 := by sorry

theorem Order.series {P : Poly Ω} (h : P.Order 1 0) (m : ℕ) (t : ℝ) :
    (P.series m t).Order 0 0 := by sorry

theorem mass_powers (R : ℝ) (n : ℕ) : (P.powers n).mass R = P.mass R ^ n := by sorry

theorem mass_series (m : ℕ) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    (P.series m t).mass R ≤ Real.exp (t * P.mass R) := by sorry

theorem value_series (t : ℝ) :
    ((P.series m t).times S).value m =
      ∑ n ∈ range (m+1), (coeff t n:ℂ) • ((P.powers n).times S).value m := by sorry

theorem value_initial :
    ((P.series m 0).times S).value m = S.value m := by sorry

theorem value_end (h : P.Order 1 0) :
    ((P.powers (m+1)).times S).value m = 0 := by sorry

theorem value_internal_sum {J : Type} [Fintype J] (F : J → Poly Ω) :
    (P.times ((collect F).times S)).value m =
      ∑ j, (P.times ((F j).times S)).value m := by sorry

theorem value_internal_scale (Q : Poly Ω) (z : ℂ) :
    (P.times ((scale z Q).times S)).value m = z • (P.times (Q.times S)).value m := by sorry

/-- In a derivative the new copy of the generator can be moved through
the finite sum before applying the cutoff. -/
theorem value_insert (t : ℝ) :
    (P.times ((P.series m t).times S)).value m =
      ∑ n ∈ range (m+1), (coeff t n:ℂ) • ((P.powers (n+1)).times S).value m := by sorry

end Poly

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {A : Module.End ℂ E}

variable {L : 𝔸 →ₗ[ℂ] E} {R δ t : ℝ} {P : Poly Ω}

theorem series_derivative (U : Flow A) (h : P.Order 1 0) (S : Poly Ω) (t s : ℝ) :
    HasDerivAt (fun v => U.U (t-v) (L (((P.series m v).times S).value m)))
      (U.U (t-s) (L ((P.times ((P.series m s).times S)).value m) -
        A (L (((P.series m s).times S).value m)))) s := by sorry

/-- The exponential estimate of (H.4). The derivative uses only the
given unitary flow on each fixed vector and the truncated power series. -/
theorem Defect.series (h : Defect L m R P A δ) (U : Flow A) (hp : P.Order 1 0)
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (ht : 0 ≤ t) :
    Defect L m R (P.series m t) (U.U t).toLinearEquiv.toLinearMap
      (t * Real.exp (t * P.mass R) * δ) := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Mass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Count Hermitian matrix moments before comparing the finite design with Haar integration. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}
variable [NeZero g] [NeZero r]
omit [NeZero g] in
theorem aux_bound {A : Kernel b c g r} (hA : Resolution A) (i o : Labels b c g r) :
    ‖A i o‖ ≤ (2:ℝ)^c * c.factorial := by sorry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NeZero g] [NeZero r] in
theorem expanded_error (τ : Equiv.Perm (Ports b c)) (K : Pins b c)
    (A : Ports b c → Mat g) (B : Ports b c → Mat r)
    (ha : ∀ i, IsContraction (A i)) (hb : ∀ i, IsContraction (B i))
    (D D' : Labels b c g r → Labels b c g r → E)
    (F : Labels b c g r → Labels b c g r → ℂ)
    {δ : ℝ} (hd : ∀ i o, ‖D i o - D' i o‖ ≤ δ)
    (hf : ∀ i o, ‖F i o‖ ≤ (2:ℝ)^c * c.factorial) (hδ : 0 ≤ δ) :
    ‖raw τ K A B D F - raw τ K A B D' F‖ ≤
      ((g*r:ℕ):ℝ)^(2*(b+c)) * ((2:ℝ)^c * c.factorial * δ) := by sorry

def finite (B : Branch b c g r n) (A : Kernel b c g r) (D : Design (g*r)) (k l : ℕ) :
    Op (States k l g r) :=
  raw B.τ B.K B.left B.right
    (fun i o => D.moment (HaarPair.scaled k l (g*r) r B.dual B.which B.lo B.hi)
      (lettersOf i) (lettersOf o)) A

theorem finite_error (B : Branch b c g r n) {A : Kernel b c g r} (hA : Resolution A) {D : Design (g*r)}
    (hD : D.Good (4*m) δ) (hδ : 0 ≤ δ) (hb : b ≤ 4*m)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) :
    ‖finite B A D k l - haarValue B A k l‖ ≤ mass (g*r) b c * δ * 2^c := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Initial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The last truncated degree and pinching of one exposed data factor. The initial estimates concern exterior entries, with the normalization of HaarFlow.Initial. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Finset FockUnitary
open scoped Classical
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {g r m u v d e : ℕ} {Ω : Seed 𝔸 g r}

open HaarFlow (Bounded err err_nonneg)
variable {ρ : ℝ} {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {L : 𝔸 →ₗ[ℂ] E} {tr : E →ₗ[ℂ] V}

structure Initial (Ω : Seed 𝔸 g r) (m : ℕ) (ρ : ℝ) (L : 𝔸 →ₗ[ℂ] E)
    (tr : E →ₗ[ℂ] V) : Prop where
  ge : 1 ≤ ρ
  input : ∀ p : Formula Ω, p.degree ≤ m + 1 →
    ‖L p.M‖ ≤ Real.sqrt (2 * ((g*r:ℕ):ℝ)) * p.weight ρ
  trace : ∀ p : Formula Ω, p.degree ≤ m →
    ‖tr (L p.M)‖ ≤ 2 * ((g*r:ℕ):ℝ) * p.weight (ρ^2)

namespace Initial

theorem last [NeZero g] (h : Initial Ω m ρ L tr)
    (p q : Formula Ω) (hp : p.degree = 1) (hu : p.exposed ≤ 1)
    (hq : q.degree = m) :
    ‖L (p.M * q.M)‖ ≤ err m g r ρ * q.weight (ρ^2) := by sorry

theorem bound (h : Initial Ω m ρ L tr) (P : Poly Ω) :
    ‖tr (L (P.value m))‖ ≤ 2*((g*r:ℕ):ℝ) * P.mass (ρ^2) := by sorry

theorem cutoff [NeZero g] (h : Initial Ω m ρ L tr) (p : Formula Ω)
    (hp : p.degree = 1) (hu : p.exposed ≤ 1) (A : Module.End ℂ E)
    (ha : ∀ X, A (L X) = L (p.M * X)) :
    Defect L m (ρ^2) (Poly.atom p) A (err m g r ρ) := by sorry

end Initial

variable {R v₀ t δ M : ℝ} {A B C : Module.End ℂ E}
def Approx (Ω : Seed 𝔸 g r) (L : 𝔸 →ₗ[ℂ] E) (m u : ℕ) (R w δ : ℝ)
    (A : Module.End ℂ E) : Prop :=
  ∃ P : Poly Ω, P.Order 1 u ∧ P.mass R ≤ w ∧ Defect L m R P A δ

namespace Approx

theorem mono {w w' δ' : ℝ} (h : Approx Ω L m u R w δ A) (hR : 0 ≤ R)
    (hw : w ≤ w') (hd : δ ≤ δ') :
    Approx Ω L m u R w' δ' A := by sorry

theorem add {w : ℝ} (ha : Approx Ω L m u R w δ A)
    (hb : Approx Ω L m u R w δ B) :
    Approx Ω L m u R (2*w) (2*δ) (A+B) := by sorry

theorem scale {w : ℝ} (h : Approx Ω L m u R w δ A) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hR : 0 ≤ R) (hd : 0 ≤ δ) :
    Approx Ω L m u R w δ (z • A) := by sorry

theorem sandwich {w : ℝ} (h : Approx Ω L m u R w δ A)
    (N : NumericalAction Ω L) (a b : Numerical g r) :
    Approx Ω L m u R w δ (N.act a * A * N.act b) := by sorry

theorem pin [NeZero g] (N : NumericalAction Ω L)
    (h : Approx Ω L m 1 R (g*v₀) δ A) :
    Approx Ω L m 0 R v₀ (g*δ) (N.pinch A) := by sorry

end Approx

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Initial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exterior amplitude bound multiplies each of the two design estimates by the same explicit factor. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}
variable [NeZero g] [NeZero r] {ι : Type*} [Fintype ι]
theorem mass_bound (B : ι → Branch b c g r n) (A : ι → Kernel b c g r) (hA : ∀ i, Resolution (A i)) (w : ι → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hi : Fintype.card ι ≤ 2^(4*d))
    (hd : 0 < d) (hs : 4*m ≤ g*r) (hb : b ≤ 4*m)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {D : Design (g*r)} (hD : D.Good (4*m) δ) (hδ : 0 ≤ δ)
    (hsmall : (2:ℝ)^(4*d) * mass (g*r) b c * δ ≤ 1) :
    ‖∑ i, w i • finite (B i) (A i) D k l‖ ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) * 2^c := by sorry

theorem mass_trace (B : ι → Branch b c g r n) (A : ι → Kernel b c g r) (hA : ∀ i, Resolution (A i)) (w : ι → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hi : Fintype.card ι ≤ 2^(4*d))
    (hd : 0 < d) (hs : 4*m ≤ g*r) (hb : b ≤ 4*m)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {D : Design (g*r)} (hD : D.Good (4*m) δ) (hδ : 0 ≤ δ)
    (hsmall : (2:ℝ)^(4*d) * mass (g*r) b c * δ ≤ 1)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (inner ℂ ψ ((∑ i, w i • finite (B i) (A i) D k l) ψ)).re ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) * 2^c := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Conjugate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two conjugations in Appendix I can be performed with the same
single-step defect factor as H.3. The first exponential sees weight v,
the second sees 2v. Only one data factor stays exposed. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.ExteriorFlow
open FockUnitary
open HaarFlow (Bounded factor flow_bound conjugateAct)
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {g r m u : ℕ} {Ω : Seed 𝔸 g r}
   {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {L : 𝔸 →ₗ[ℂ] E}
   {R M v t δ ε w z : ℝ} {A B C : Module.End ℂ E}

def charge (g : ℕ) (M δ ε : ℝ) := M*(g*δ/2) + 2*ε + 2*g^2*δ

theorem charge_nonneg (g : ℕ) (hM : 0 ≤ M) (hd : 0 ≤ δ) (he : 0 ≤ ε) :
    0 ≤ charge g M δ ε := by sorry

theorem twice_charge [NeZero g] (hM : 0 ≤ M) (hd : 0 ≤ δ) :
    charge g M δ (charge g M δ δ) ≤ factor g M * δ := by sorry

theorem one_charge [NeZero g] (hM : 0 ≤ M) (hd : 0 ≤ δ) :
    charge g M δ δ ≤ factor g M * δ := by sorry

theorem exp_two (hs : t*v ≤ 1/8) :
    Real.exp (t*(2*v)) ≤ 2 := by sorry

theorem charge_bound {p q : ℝ} (hM : 0 ≤ M) (hv : 0 ≤ v)
    (ht : 0 ≤ t) (hs : t*v ≤ 1/8) (ht' : t ≤ 1/8)
    (hd : 0 ≤ δ) (he : 0 ≤ ε) (hw' : w ≤ 2*g*v)
    (hp : p ≤ 2*v) (hq : q ≤ 2*v) :
    1 * (M*(t*Real.exp (t*q)*(2*(g*δ))) + Real.exp (t*q)*ε) +
      w*Real.exp (t*q)*(t*Real.exp (t*p)*(2*(g*δ))) ≤ charge g M δ ε := by sorry

omit [IsScalarTower ℝ ℂ E] in
theorem conjugate_bound (U : Flow A) (V : Flow B) (hb : Bounded M C)
    (hM : 0 ≤ M) (t : ℝ) : Bounded M (conjugateAct U V C t) := by sorry

theorem Approx.conjugate (U : Flow A) (V : Flow B)
    (hA : Approx Ω L m 0 R z (2*(g*δ)) A)
    (hB : Approx Ω L m 0 R z (2*(g*δ)) B)
    (hC : Approx Ω L m u R w ε C) (hb : Bounded M C)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hv : 0 ≤ v) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (ht : 0 ≤ t) (hs : t*v ≤ 1/8) (ht' : t ≤ 1/8)
    (hw : w ≤ 2*g*v) (hz : z ≤ 2*v) :
    Approx Ω L m u R (w*Real.exp (t*(z+z))) (charge g M δ ε) (conjugateAct U V C t) := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Seed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Retained coherent design seeds with exterior contraction. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}
def seedValue (B : Branch b c g r n) (A : Kernel b c g r) (U : Group (g*r)) (k l : ℕ) :
    Op (States k l g r) :=
  raw B.τ B.K B.left B.right (fun i o => ordered (fun j =>
    conjugateBlock U (HaarPair.scaled k l (g*r) r B.dual B.which B.lo B.hi j)
      (lettersOf i j) (lettersOf o j))) A

theorem seed_sum (B : Branch b c g r n) (A : Kernel b c g r) (D : Design (g*r)) (k l : ℕ) :
    finite B A D k l =
      ∑ z, (D.p z:ℂ) • seedValue B A (D.U z) k l := by sorry

theorem seed_expectation (B : Branch b c g r n) (A : Kernel b c g r) (D : Design (g*r)) (ψ : States k l g r) :
    inner ℂ ψ (finite B A D k l ψ) = ∑ z,
      inner ℂ (retained D ψ z) (seedValue B A (D.U z) k l (retained D ψ z)) := by sorry

/-- Expanded initial trace for any collection of permitted set assignments.
Each branch uses the same coherent seed. -/
theorem retained_trace_of_mass [NeZero g] [NeZero r] (S : Finset (Sets b c)) (B : ↥S → Branch b c g r n)
    (A : ↥S → Kernel b c g r) (hA : ∀ i, Resolution (A i))
    (hd : 0 < d) (hs : 4*m ≤ g*r) (hb : b ≤ 4*m)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {δ : ℝ} {D : Design (g*r)} (hD : D.Good (4*m) δ) (hδ : 0 ≤ δ)
    (hsmall : (2:ℝ)^(4*d) * mass (g*r) b c * δ ≤ 1)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (∑ z, inner ℂ (retained D ψ z)
      ((∑ i, seedValue (B i) (A i) (D.U z) k l) (retained D ψ z))).re ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) * 2^c := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Applying (H.4) to ΠT' and K' in the order supplied by the exact
solution. We keep separate time signs for positive and negative pulses. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.ExteriorFlow
open FockUnitary HaarLoops
open HaarFlow (Bounded factor conjugateAct)
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {g r m : ℕ} {Ω : Seed 𝔸 g r}
   {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {L : 𝔸 →ₗ[ℂ] E}
   {R M v t δ : ℝ} {X C : Module.End ℂ E}

def growth (v t : ℝ) := v * Real.exp (6*t*v)

theorem growth_ge (hv : 0 ≤ v) (ht : 0 ≤ t) : v ≤ growth v t := by sorry

variable [NeZero g]

theorem group_ge (g : ℕ) [NeZero g] : (1:ℝ) ≤ g := by sorry

theorem step (N : NumericalAction Ω L)
    (hX : Approx Ω L m 1 R (g*v) δ X)
    (hC : Approx Ω L m 0 R v δ C)
    (bx : Bounded M X) (bc : Bounded M C)
    {z : ℂ} (hz : ‖z‖ ≤ 1)
    (Up : Flow (z • N.pinch X)) (Vp : Flow ((-z) • N.pinch X))
    (Uk : Flow ((-z) • (N.pinch X + C))) (Vk : Flow (z • (N.pinch X + C)))
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hv : 0 ≤ v) (hd : 0 ≤ δ)
    (ht : 0 ≤ t) (hs : t*v ≤ 1/8) (ht' : t ≤ 1/8) :
    Approx Ω L m 1 R (g*growth v t) (factor g M*δ)
      (conjugateAct Uk Vk (conjugateAct Up Vp X t) t) ∧
    Approx Ω L m 0 R (growth v t) (factor g M*δ) (conjugateAct Uk Vk C t) := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Closed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Closing the exterior trace with unrestricted set pairs. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}
variable (P : Closed b c g r n)

/-- Every set block of a genuine exterior entry can be nonzero. -/
def allows (z : Sets b c) : Prop :=
  ∀ j, P.idle j = true → (z (.inr j)).1 = (z (.inr j)).2

def choices : Finset (Sets b c) := univ.filter (fun z => allows P z ∧ P.linked z)

def flag (x : Fin 2) := decide (x = 1)

def kernel (z : Sets b c) : Kernel b c g r :=
  ExteriorSeed.auxKernel P.array (fun j => flag (z (.inr j)).1)
    (fun j => flag (z (.inr j)).2) P.idle

def expanded (U : Group (g*r)) (k l : ℕ) : Op (States k l g r) :=
  ∑ z : Sets b c, if allows P z then
    ∑ o, ∑ i, if valid P.K i o then
      (P.numericalWeight z i o * kernel P z i o) •
        P.dataProduct U z k l i o else 0
    else 0

theorem expanded_eq (U : Group (g*r)) (k l : ℕ) :
    expanded P U k l = ∑ z : ↥(choices P), seedValue (P.branch z.val) (kernel P z.val) U k l := by sorry

/-- (H.1) in the cyclic index expansion of the initial trace. The
Lemmas 7.3 and H.1 hypotheses are numerical except for the balanced design
test. The products and their pinch structure are recorded in P. -/
theorem estimate_of_mass [NeZero g] [NeZero r]
    (hA : ∀ z, Resolution (kernel P z))
    (hd : 0 < d) (hs : 4*m ≤ g*r) (hb : b ≤ 4*m)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {δ : ℝ} {D : Design (g*r)} (hD : D.Good (4*m) δ) (hδ : 0 ≤ δ)
    (hsmall : (2:ℝ)^(4*d) * mass (g*r) b c * δ ≤ 1)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (∑ z, inner ℂ (retained D ψ z) (expanded P (D.U z) k l (retained D ψ z))).re ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) * 2^c := by sorry

variable (Q : Closed b c g r n) (U : Group (g*r)) (ψ : States k l g r)

theorem expanded_move :
    expanded Q 1 k l (HaarPair.basisChange k l Q.dual U ψ) =
      HaarPair.basisChange k l Q.dual U (expanded Q U k l ψ) := by sorry

open Assignment
section
variable (k l : ℕ) (U : Group (g*r))

def permits (w : Assignment b c g r) := allows Q (sets w) ∧ valid Q.K (lab w.1) (lab w.2)

def summand (w : Assignment b c g r) : Op (States k l g r) :=
  if permits Q w then
    (Q.numericalWeight (sets w) (lab w.1) (lab w.2) *
      kernel Q (sets w) (lab w.1) (lab w.2)) •
    Q.dataProduct U (sets w) k l (lab w.1) (lab w.2)
  else 0

theorem sum_assignments : expanded Q U k l = ∑ w, summand Q k l U w := by sorry

end

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Unitary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Use a concrete unitary exponential as the flow in the truncation
estimates. No power series acts on an unbounded generator here. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.ExteriorFlow
open FockUnitary NormedSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

abbrev Op (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] E

variable (H : Op E)

theorem phase_add (s t : ℝ) : phase H (s+t) = phase H s * phase H t := by sorry

theorem phase_unitary (hH : IsSelfAdjoint H) (t : ℝ) : phase H t ∈ unitary (Op E) := by sorry

def rotation (hH : IsSelfAdjoint H) (t : ℝ) : E ≃ₗᵢ[ℂ] E where
  toFun := fun x => phase H t x
  invFun := fun x => phase H (-t) x
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := DFunLike.congr_fun (phase_cancel H t) x
  right_inv x := by
    have h := phase_cancel H (-t)
    rw [neg_neg] at h
    exact DFunLike.congr_fun h x
  norm_map' := ContinuousLinearMap.norm_map_of_mem_unitary (phase_unitary H hH t)

def flow (hH : IsSelfAdjoint H) (a : ℝ) :
    Flow ((a * Complex.I : ℂ) • H.toLinearMap) where
  U t := rotation H hH (t*a)
  zero x := by change phase H (0*a) x = x; simp [phase]
  add s t x := by
    change phase H ((s+t)*a) x = phase H (s*a) (phase H (t*a) x)
    rw [add_mul,phase_add]
    rfl
  deriv x t := by
    let B := (a * Complex.I : ℂ) • H
    have he : (fun s : ℝ => phase H (s*a)) = fun s : ℝ => exp (s • B) := by
      funext s
      rw [phase,Complex.ofReal_mul,mul_assoc,mul_smul,Complex.coe_smul]
    let ev := ((ContinuousLinearMap.apply ℂ E x : (Op E) →L[ℂ] E).restrictScalars ℝ)
    have h := ev.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const B t)
    change HasDerivAt (fun s : ℝ => exp (s • B) x) (exp (t • B) (B x)) t at h
    change HasDerivAt (fun s : ℝ => phase H (s*a) x) (phase H (t*a) (B x)) t
    simp only [← congrFun he] at h
    exact h
  commute t x := by
    let +nondep : NormedAlgebra ℚ (Op E) := .restrictScalars ℚ ℂ _
    have he : Commute ((a*Complex.I : ℂ) • H) (phase H (t*a)) :=
      (((Commute.refl H).smul_left _).smul_right _).exp_right
    exact DFunLike.congr_fun he.eq x

theorem conjugate_flow (hH : IsSelfAdjoint H) (a t : ℝ) (X : Op E) :
    HaarFlow.conjugateAct (flow H hH a) (flow H hH (-a)) X.toLinearMap t =
      (evolve H (t*a) X).toLinearMap := by sorry

end FourierSchur.ExteriorFlow

end
end
