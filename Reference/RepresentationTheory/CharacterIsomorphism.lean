import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RepresentationTheory.Character
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.WithBot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Reference.Hecke.Algebra
import Mathlib.Data.Finset.Sort

-- Character Iso
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A trace criterion for finite dimensional semisimple representations over ℂ.
The group is arbitrary. Jacobson density separates disjoint simple constituents
on the product module. A repeated cancellation argument gives the equivalence. -/
set_option autoImplicit false
noncomputable section
open scoped Classical MonoidAlgebra
open Module
namespace FourierSchur.CharacterIso

section Modules
variable {R : Type} [Ring R] [Algebra ℂ R]
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]
  [AddCommGroup W] [Module ℂ W] [Module R W] [IsScalarTower ℂ R W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

def tr (V : Type) [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]
    (r : R) : ℂ :=
  LinearMap.trace ℂ V (Algebra.lsmul ℂ ℂ V r)

theorem tr_one (V : Type) [AddCommGroup V] [Module ℂ V] [Module R V]
    [IsScalarTower ℂ R V] [FiniteDimensional ℂ V] :
    tr V (1 : R) = (finrank ℂ V : ℂ) := by sorry

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem tr_iso (e : V ≃ₗ[R] W) (r : R) : tr W r = tr V r := by sorry

theorem tr_prod (V W : Type) [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]
    [AddCommGroup W] [Module ℂ W] [Module R W] [IsScalarTower ℂ R W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (r : R) :
    tr (V × W) r = tr V r + tr W r := by sorry

variable [IsSemisimpleModule R V] [IsSemisimpleModule R W]

theorem prod_semisimple (R V W : Type) [Ring R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [IsSemisimpleModule R V] [IsSemisimpleModule R W] :
    IsSemisimpleModule R (V × W) := by sorry

/-- Projection onto the first factor is in the bicommutant if there are
no nonzero homomorphisms between the factors in either direction. -/
def separateProj (h₁ : ∀ f : V →ₗ[R] W, f = 0) (h₂ : ∀ f : W →ₗ[R] V, f = 0) :
    End (End R (V × W)) (V × W) where
  toFun x := (x.1,0)
  map_add' x y := by simp
  map_smul' f x := by
    obtain ⟨x,y⟩ := x
    have h₂' := DFunLike.congr_fun (h₂ ((LinearMap.fst R V W).comp
      (f.comp (LinearMap.inr R V W)))) y
    have h₁' := DFunLike.congr_fun (h₁ ((LinearMap.snd R V W).comp
      (f.comp (LinearMap.inl R V W)))) x
    change (f (0,y)).1 = 0 at h₂'
    change (f (x,0)).2 = 0 at h₁'
    change ((f (x,y)).1, 0) = f (x,0)
    have he : f (x,y) = f (x,0) + f (0,y) := by rw [← map_add]; simp
    exact Prod.ext (by simp [he, h₂']) h₁'.symm

theorem disjoint_trace (h₁ : ∀ f : V →ₗ[R] W, f = 0) (h₂ : ∀ f : W →ₗ[R] V, f = 0) :
    ∃ r : R, tr V r = (finrank ℂ V : ℂ) ∧ tr W r = 0 := by sorry

omit [Algebra ℂ R] [Module ℂ V] [IsScalarTower ℂ R V] [Module ℂ W] [IsScalarTower ℂ R W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [IsSemisimpleModule R W] in
theorem summand_of_map (f : V →ₗ[R] W) (hf : f ≠ 0) :
    ∃ (A : Submodule R V) (B : Submodule R W), Nontrivial A ∧ Nontrivial B ∧
      Nonempty (A ≃ₗ[R] B) := by sorry

theorem common_summand (hpos : 0 < finrank ℂ V) (htr : ∀ r : R, tr V r = tr W r) :
    ∃ (A : Submodule R V) (B : Submodule R W), Nontrivial A ∧ Nontrivial B ∧
      Nonempty (A ≃ₗ[R] B) := by sorry

theorem module_equiv (n : ℕ) (hsize : finrank ℂ V ≤ n) (htr : ∀ r : R, tr V r = tr W r) :
    Nonempty (V ≃ₗ[R] W) := by sorry

end Modules

section Character
variable {G V W : Type} [Group G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ V] in
theorem trace_asModule (ρ : Representation ℂ G V) (r : ℂ[G]) :
    tr ρ.asModule r = LinearMap.trace ℂ V (ρ.asAlgebraHom r) := by sorry

theorem equiv_of_character (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (hρ : ρ.IsSemisimpleRepresentation) (hσ : σ.IsSemisimpleRepresentation)
    (h : ρ.character = σ.character) : Nonempty (ρ.Equiv σ) := by sorry

end Character

section Unitary

open Matrix
open scoped InnerProductSpace

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]

theorem inner_unitary {U : Matrix I I ℂ} (hu : U ∈ unitary (Matrix I I ℂ)) (x y : I → ℂ) :
    (U *ᵥ y) ⬝ᵥ star (U *ᵥ x) = y ⬝ᵥ star x := by sorry

theorem semisimple_of_unitary (ρ : Representation ℂ G (I → ℂ))
    (h : ∀ g, Matrix.toLin'.symm (ρ g) ∈ unitary (Matrix I I ℂ)) :
    ρ.IsSemisimpleRepresentation := by sorry

end Unitary

end FourierSchur.CharacterIso

end
end

-- Primitives
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Appendix A. The network syntax has fixed wiring. Threshold testing is done in the
correctness proof only, never by the compiler. All results on wires are pointwise. -/

set_option autoImplicit false

namespace FourierSchur.Primitives

section Bennett

abbrev Bits := ℕ → Bool
abbrev Gate := ℕ × ℕ

def nandAt (g : Gate) (x : Bits) : Bool := !(x g.1 && x g.2)

def push (b : Bool) (x : Bits) : Bits
  | 0 => b
  | i+1 => x i

def tail (x : Bits) : Bits := fun i => x (i+1)

theorem push_tail (x : Bits) : push (x 0) (tail x) = x := by sorry

/-- A NAND list. Both addresses refer to the currently available wires, most recent
first. An input of finite width can be embedded in the stream by zero extension. -/
def eval : List Gate → Bits → Bits
  | [], x => x
  | g :: gs, x => eval gs (push (nandAt g x) x)

/-- Push/pop are static renamings of wires. The only change of bit values is an
X and a doubly controlled X (a CNOT when the two controls coincide). -/
def step (g : Gate) (s : Bits × Bits) : Bits × Bits :=
  (push (s.2 0 ^^ nandAt g s.1) s.1, tail s.2)

def unstep (g : Gate) (s : Bits × Bits) : Bits × Bits :=
  (tail s.1, push (s.1 0 ^^ nandAt g (tail s.1)) s.2)

theorem unstep_step (g : Gate) (s : Bits × Bits) : unstep g (step g s) = s := by sorry

theorem step_unstep (g : Gate) (s : Bits × Bits) : step g (unstep g s) = s := by sorry

def compute : List Gate → Bits × Bits → Bits × Bits
  | [], s => s
  | g :: gs, s => compute gs (step g s)

def uncompute : List Gate → Bits × Bits → Bits × Bits
  | [], s => s
  | g :: gs, s => unstep g (uncompute gs s)

theorem uncompute_compute (p : List Gate) (s : Bits × Bits) :
    uncompute p (compute p s) = s := by sorry

theorem compute_uncompute (p : List Gate) (s : Bits × Bits) :
    compute p (uncompute p s) = s := by sorry

def blank : Bits := fun _ => false

theorem compute_blank (p : List Gate) (x : Bits) :
    compute p (x, blank) = (eval p x, blank) := by sorry

/-- The middle copy consists of one CNOT per output. -/
def bennett {n : ℕ} (p : List Gate) (out : Fin n → ℕ) (x : Bits) (y : Fin n → Bool) (w : Bits) :
    (Bits × Bits) × (Fin n → Bool) :=
  let t := compute p (x, w)
  (uncompute p t, fun i => y i ^^ t.1 (out i))

theorem bennett_correct {n : ℕ} (p : List Gate) (out : Fin n → ℕ)
    (x : Bits) (y : Fin n → Bool) :
    bennett p out x y blank = ((x, blank), fun i => y i ^^ eval p x (out i)) := by sorry

/-- Counts X, Toffoli, CNOT as elementary Boolean gates. -/
def bennettSize (p : List Gate) (n : ℕ) : ℕ := 2 * p.length + n + 2 * p.length

theorem bennett_linear (p : List Gate) (n : ℕ) :
    bennettSize p n ≤ 4 * (p.length + n) := by sorry

def xorInto {ι : Type*} (f : (ι → Bool) → ι → Bool) (x y : ι → Bool) : ι → Bool :=
  fun i => y i ^^ f x i

/-- Copy f, swap registers, erase the old input with the inverse. -/
theorem bijection_in_place {ι : Type*} (f g : (ι → Bool) → ι → Bool)
    (hg : Function.LeftInverse g f) (x : ι → Bool) :
    let z := xorInto f x (fun _ => false)
    (z, xorInto g z x) = (f x, fun _ => false) := by sorry

end Bennett

section Sorting

/-- Batcher odd-even merge network. Array arguments outside the indicated width
are ignored. The two parallel constructors split contiguous halves or parity lanes.
The final layer compares the pairs (1,2), (3,4), ..., (2n-3,2n-2). -/
inductive Net : ℕ → Type where
  | one : Net 1
  | cmp : Net 2
  | halves {n : ℕ} : Net n → Net n → Net (2*n)
  | lanes {n : ℕ} : Net n → Net n → Net (2*n)
  | last (n : ℕ) : Net (2*n)
  | seq {n : ℕ} : Net n → Net n → Net n

def Net.cost : {n : ℕ} → Net n → ℕ
  | _, .one => 0
  | _, .cmp => 1
  | _, .halves a b => a.cost + b.cost
  | _, .lanes a b => a.cost + b.cost
  | _, .last n => n-1
  | _, .seq a b => a.cost + b.cost

def width : ℕ → ℕ
  | 0 => 1
  | k+1 => 2 * width k

theorem width_pow (k : ℕ) : width k = 2^k := by sorry

def merger : (k : ℕ) → Net (2 * width k)
  | 0 => .cmp
  | k+1 => .seq (.lanes (merger k) (merger k)) (.last (2 * width k))

def sorter : (k : ℕ) → Net (width k)
  | 0 => .one
  | k+1 => .seq (.halves (sorter k) (sorter k)) (merger k)

theorem merger_cost (k : ℕ) : (merger k).cost ≤ (k+1) * width k := by sorry

theorem sorter_cost (k : ℕ) : (sorter k).cost ≤ k^2 * width k := by sorry

variable {α : Type*} [LinearOrder α]

def lastLayer (n : ℕ) (x : ℕ → α) (i : ℕ) : α :=
  if i = 0 ∨ i+1 = 2*n then x i else
  if i % 2 = 1 then min (x i) (x (i+1)) else max (x (i-1)) (x i)

def Net.run : {n : ℕ} → Net n → (ℕ → α) → ℕ → α
  | _, .one, x, i => x i
  | _, .cmp, x, i => if i = 0 then min (x 0) (x 1) else max (x 0) (x 1)
  | _, .halves (n := n) a b, x, i =>
    if i < n then a.run x i else b.run (fun j => x (n+j)) (i-n)
  | _, .lanes a b, x, i =>
    if i % 2 = 0 then a.run (fun j => x (2*j)) (i/2)
    else b.run (fun j => x (2*j+1)) (i/2)
  | _, .last n, x, i => lastLayer n x i
  | _, .seq a b, x, i => b.run (a.run x) i

def Prefix (n t : ℕ) (x : ℕ → α) (c : α) : Prop :=
  ∀ i, i < n → (x i ≤ c ↔ i < t)

/-- The even-indexed lane has zero, one or two more small entries than the odd lane.
A single fixed layer restores order. -/
theorem last_prefix (n a b : ℕ) (hab : b ≤ a) (hgap : a ≤ b+2) (ha : a ≤ n)
    (x : ℕ → α) (c : α)
    (he : Prefix n a (fun i => x (2*i)) c)
    (ho : Prefix n b (fun i => x (2*i+1)) c) :
    Prefix (2*n) (a+b) (lastLayer n x) c := by sorry

theorem merger_prefix (k a b : ℕ) (ha : a ≤ width k) (hb : b ≤ width k)
    (x : ℕ → α) (c : α)
    (hl : Prefix (width k) a x c)
    (hr : Prefix (width k) b (fun i => x (width k + i)) c) :
    Prefix (2*width k) (a+b) ((merger k).run x) c := by sorry

def lowCount (n : ℕ) (x : ℕ → α) (c : α) : ℕ :=
  ∑ i ∈ Finset.range n, if x i ≤ c then 1 else 0

theorem lowCount_add (n m : ℕ) (x : ℕ → α) (c : α) :
    lowCount (n+m) x c = lowCount n x c + lowCount m (fun i => x (n+i)) c := by sorry

theorem lowCount_le (n : ℕ) (x : ℕ → α) (c : α) : lowCount n x c ≤ n := by sorry

/-- At every threshold, output positions below it form a prefix of exactly the
input count. This simultaneously certifies order and multiplicities. -/
theorem sorter_prefix (k : ℕ) (x : ℕ → α) (c : α) :
    Prefix (width k) (lowCount (width k) x c) ((sorter k).run x) c := by sorry

theorem sorter_ordered (k : ℕ) (x : ℕ → α) (i j : ℕ) (h : i ≤ j) (hj : j < width k) :
    (sorter k).run x i ≤ (sorter k).run x j := by sorry

def pad (m : ℕ) (x : ℕ → α) (i : ℕ) : WithTop α := if i < m then ↑(x i) else ⊤

theorem width_clog (m : ℕ) : m ≤ width (Nat.clog 2 m) := by sorry

theorem width_clog_lt (m : ℕ) (hm : 1 < m) : width (Nat.clog 2 m) < 2*m := by sorry

theorem pad_count (m : ℕ) (x : ℕ → α) (c : α) :
    lowCount (width (Nat.clog 2 m)) (pad m x) (↑c : WithTop α) = lowCount m x c := by sorry

theorem sorting_network (m : ℕ) (hm : 1 < m) :
    let t := sorter (Nat.clog 2 m)
    t.cost ≤ 2*m*(Nat.clog 2 m)^2 ∧
    ∀ (x : ℕ → α) (c : α) (i : ℕ), i < m →
      (t.run (pad m x) i ≤ (↑c : WithTop α) ↔ i < lowCount m x c) := by sorry

end Sorting

section Routing

abbrev LogBits (n : ℕ) := Fin n → Bool

def joinBits {n m : ℕ} (u : LogBits n) (v : LogBits m) : LogBits (n+m) :=
  fun i => if h : i.val < n then u ⟨i, h⟩ else v ⟨i-n, by omega⟩

def leftBits {n m : ℕ} (w : LogBits (n+m)) : LogBits n :=
  fun i => w ⟨i, by omega⟩

def rightBits {n m : ℕ} (w : LogBits (n+m)) : LogBits m :=
  fun i => w ⟨n+i.val, by omega⟩

@[simp] theorem left_join {n m : ℕ} (u : LogBits n) (v : LogBits m) :
    leftBits (joinBits u v) = u := by sorry

@[simp] theorem right_join {n m : ℕ} (u : LogBits n) (v : LogBits m) :
    rightBits (joinBits u v) = v := by sorry

variable {α : Type*} [LinearOrder α]

/-- One retained bit per comparator, including parallel stages. -/
def Net.trace : {n : ℕ} → (t : Net n) → (ℕ → α) → LogBits t.cost
  | _, .one, _ => fun _ => false
  | _, .cmp, x => fun _ => decide (x 1 < x 0)
  | _, .halves (n := n) a b, x =>
    joinBits (a.trace x) (b.trace fun j => x (n+j))
  | _, .lanes a b, x =>
    joinBits (a.trace fun j => x (2*j)) (b.trace fun j => x (2*j+1))
  | _, .last _, x => fun j => decide (x (2*j.val+2) < x (2*j.val+1))
  | _, .seq a b, x => joinBits (a.trace x) (b.trace (a.run x))

/-- The backward network also works on a payload type independent of the keys. -/
def undoLast {β : Type*} (n : ℕ) (w : LogBits (n-1)) (y : ℕ → β) (i : ℕ) : β :=
  if h : 0 < i ∧ i+1 < 2*n then
    if w ⟨(i-1)/2, by omega⟩ then
      if i%2 = 1 then y (i+1) else y (i-1)
    else y i
  else y i

def Net.undo {β : Type*} : {n : ℕ} → (t : Net n) → LogBits t.cost → (ℕ → β) → ℕ → β
  | _, .one, _, y, i => y i
  | _, .cmp, w, y, i => if w ⟨0, by exact Nat.zero_lt_one⟩ then y (1-i) else y i
  | _, .halves (n := n) a b, w, y, i =>
    if i < n then a.undo (leftBits w) y i
    else b.undo (rightBits w) (fun j => y (n+j)) (i-n)
  | _, .lanes a b, w, y, i =>
    if i%2 = 0 then a.undo (leftBits w) (fun j => y (2*j)) (i/2)
    else b.undo (rightBits w) (fun j => y (2*j+1)) (i/2)
  | _, .last n, w, y, i => undoLast n w y i
  | _, .seq a b, w, y, i => a.undo (leftBits w) (b.undo (rightBits w) y) i

theorem undoLast_correct (n : ℕ) (x y : ℕ → α)
    (h : ∀ j, j < 2*n → y j = lastLayer n x j) (i : ℕ) (hi : i < 2*n) :
    undoLast n (fun j => decide (x (2*j.val+2) < x (2*j.val+1))) y i = x i := by sorry

theorem undo_on_range {n : ℕ} (t : Net n) (x y : ℕ → α)
    (h : ∀ j, j < n → y j = t.run x j) (i : ℕ) (hi : i < n) :
    t.undo (t.trace x) y i = x i := by sorry

theorem reverse_routing {n : ℕ} (t : Net n) (x : ℕ → α) (i : ℕ) (hi : i < n) :
    t.undo (t.trace x) (t.run x) i = x i := by sorry

end Routing

section Schedules

def mark {α : Type*} (x : ℕ → α) (i : ℕ) : α ×ₗ ℕ := toLex (x i, i)

/-- A stable tie break. In the sorted list of tagged keys, the original index
of an earlier record with equal key cannot be larger. -/
theorem stable_ties {α : Type*} [LinearOrder α] (m : ℕ) (x : ℕ → α) (i j a b : ℕ)
    (hij : i ≤ j) (hj : j < m)
    (hi : (sorter (Nat.clog 2 m)).run (pad m (mark x)) i = ↑(mark x a))
    (hj' : (sorter (Nat.clog 2 m)).run (pad m (mark x)) j = ↑(mark x b))
    (he : x a = x b) : a ≤ b := by sorry

/-- One forward and one reverse operation per comparator, each given a linear
cost budget in payload bits plus the bits of the position tag. -/
theorem reversible_cost (m a C : ℕ) (hm : 1 < m) :
    2 * (sorter (Nat.clog 2 m)).cost * (C * (a + Nat.clog 2 m)) ≤
      4*C*m*(a + Nat.clog 2 m)*(Nat.clog 2 m)^2 := by sorry

def inBin (u n : ℕ) : Bool := decide (u < 2*n ∧ n ≤ u)

theorem assigned_bin (n m : ℕ) (hn : 0 < n) (hm : n ≤ m) :
    inBin (2^Nat.clog 2 n) n = true ∧ Nat.clog 2 n ≤ Nat.clog 2 m := by sorry

theorem bin_mass (u : ℕ) (ns : List ℕ) :
    (ns.filter (inBin u)).length * u ≤ 2 * ns.sum := by sorry

theorem bin_slots (u m : ℕ) (hu : 0 < u) (ns : List ℕ) (hm : ns.sum ≤ m) :
    (ns.filter (inBin u)).length ≤ 2*m/u := by sorry

def reserved (m k : ℕ) : ℕ := 2*m/2^k * 2^k

theorem reserved_per_bin (m k : ℕ) : reserved m k ≤ 2*m := by sorry

theorem reserved_sum (m s : ℕ) :
    (∑ k ∈ Finset.range s, reserved m k) ≤ 2*m*s := by sorry

theorem dyadic_schedule (m : ℕ) (ns : List ℕ) (hm : ns.sum ≤ m) :
    (∀ k : ℕ, (ns.filter (inBin (2^k))).length ≤ 2*m/2^k) ∧
    (∑ k ∈ Finset.range (Nat.clog 2 m + 1), reserved m k) ≤ 2*m*(Nat.clog 2 m + 1) := by sorry

end Schedules

section Dyadic

/-- For nonnegative dyadics a/2^p and b/2^p, the p-fractional-bit quotient is
q/2^p. The error guarantee below is written after clearing denominators. -/
def divDigits (a b p : ℕ) : ℕ := a*2^p/b

theorem div_digits_bound (a b p : ℕ) (hb : 1 ≤ b) :
    divDigits a b p * b ≤ a*2^p ∧ a*2^p < (divDigits a b p + 1) * b := by sorry

theorem div_output_bits (a b p : ℕ) (ha : a < 2^p) : divDigits a b p < 2^(p+p) := by sorry

/-- The true square root of a/2^p lies in [q/2^p, (q+1)/2^p). -/
def sqrtDigits (a p : ℕ) : ℕ := Nat.sqrt (a*2^p)

theorem sqrt_digits_bound (a p : ℕ) :
    sqrtDigits a p ^ 2 ≤ a*2^p ∧ a*2^p < (sqrtDigits a p + 1)^2 := by sorry

theorem sqrt_output_bits (a p : ℕ) (ha : a < 2^p) : sqrtDigits a p < 2^p := by sorry

/-- Binary-search invariant. All quantities are integers after scaling.
An odd candidate is selected precisely when it still satisfies the test. -/
def refineDigit (valid : ℕ → Bool) (q : ℕ) : ℕ :=
  if valid (2*q+1) then 2*q+1 else 2*q

def digits (valid : ℕ → Bool) (s : ℕ) : ℕ :=
  match s with
  | 0 => 0
  | n+1 => refineDigit valid (digits (fun i => valid (2*i)) n)

theorem digits_exact (valid : ℕ → Bool) (s q : ℕ) (hq : q < 2^s)
    (hv : ∀ i, valid i = true ↔ i ≤ q) : digits valid s = q := by sorry

theorem div_by_digits (a b p : ℕ) (ha : a < 2^p) (hb : 1 ≤ b) :
    digits (fun q => decide (q*b ≤ a*2^p)) (p+p) = divDigits a b p := by sorry

theorem sqrt_by_digits (a p : ℕ) (ha : a < 2^p) :
    digits (fun q => decide (q^2 ≤ a*2^p)) p = sqrtDigits a p := by sorry

end Dyadic

section Controls

/-- On each of the four control sectors, three singly controlled target operations
and two CNOTs realize a doubly controlled operation exactly. The equalities are
equalities of maps, so they also constrain the phase. -/
def controlled {β : Type*} (v : β → β) (bit : Bool) (x : β) : β := if bit then v x else x

def doubleControl {β : Type*} (v w : β → β) (a b : Bool) (x : β) : Bool × Bool × β :=
  let y := controlled v b x
  let c := b ^^ a
  let z := controlled w c y
  (a, c ^^ a, controlled v a z)

theorem double_control_exact {β : Type*} (u v w : β → β) (hwv : Function.LeftInverse w v)
    (hvw : Function.RightInverse w v) (hsq : ∀ x, v (v x) = u x)
    (a b : Bool) (x : β) :
    doubleControl v w a b x = (a, b, controlled u (a && b) x) := by sorry

/-- Each pair is a retained bit and its fixed angle. Signed weights are allowed. -/
def angle {R : Type*} [AddMonoid R] : List (Bool × R) → R
  | [] => 0
  | (b, t) :: rest => (if b then t else 0) + angle rest

def controlledRotations {R β : Type*} (rot : R → β → β) : List (Bool × R) → β → β
  | [], x => x
  | (b, t) :: rest, x => controlled (rot t) b (controlledRotations rot rest x)

theorem rotations_exact {R β : Type*} [AddMonoid R] (rot : R → β → β)
    (hzero : ∀ x, rot 0 x = x) (hadd : ∀ a b x, rot (a+b) x = rot a (rot b x))
    (ts : List (Bool × R)) (x : β) : controlledRotations rot ts x = rot (angle ts) x := by sorry

/-- Square root of X and its inverse, evaluated on the two amplitudes of the target. -/
noncomputable def rootX (z : ℂ × ℂ) : ℂ × ℂ :=
  (((1 + Complex.I) * z.1 + (1 - Complex.I) * z.2)/2,
   ((1 - Complex.I) * z.1 + (1 + Complex.I) * z.2)/2)

noncomputable def invRootX (z : ℂ × ℂ) : ℂ × ℂ :=
  (((1 - Complex.I) * z.1 + (1 + Complex.I) * z.2)/2,
   ((1 + Complex.I) * z.1 + (1 - Complex.I) * z.2)/2)

theorem rootX_sq (z : ℂ × ℂ) : rootX (rootX z) = z.swap := by sorry

theorem invRootX_left : Function.LeftInverse invRootX rootX := by sorry

theorem invRootX_right : Function.RightInverse invRootX rootX := by sorry

theorem rootX_inner (z w : ℂ × ℂ) :
    star (rootX z).1 * (rootX w).1 + star (rootX z).2 * (rootX w).2 =
      star z.1 * w.1 + star z.2 * w.2 := by sorry

theorem toffoli_exact (a b : Bool) (z : ℂ × ℂ) :
    doubleControl rootX invRootX a b z = (a, b, if a && b then z.swap else z) := by sorry

/-- Upper bound obtained by charging six elementary gates for every NAND update. -/
theorem bennett_qubit_budget (p : List Gate) (n : ℕ) :
    6 * p.length + n + 6 * p.length ≤ 12 * (p.length + n) := by sorry

end Controls

section BitComparison

/-- Read little-endian wires and compare by propagating a one-bit result from
less significant to more significant positions. -/
def bitVal (b : Bool) : ℕ := if b then 1 else 0

def wordVal (x : Bits) : ℕ → ℕ
  | 0 => 0
  | n+1 => wordVal x n + 2^n * bitVal (x n)

def ltStep (a b carry : Bool) : Bool :=
  (!a && b) || ((!(a ^^ b)) && carry)

def ltBits (x y : Bits) : ℕ → Bool
  | 0 => false
  | n+1 => ltStep (x n) (y n) (ltBits x y n)

theorem word_lt (x : Bits) (n : ℕ) : wordVal x n < 2^n := by sorry

theorem comparison_exact (x y : Bits) (n : ℕ) :
    ltBits x y n = true ↔ wordVal x n < wordVal y n := by sorry

/-- Controlled exchange on one bit with two CNOTs and one Toffoli. -/
def fredkin (c a b : Bool) : Bool × Bool :=
  let t := a ^^ b
  let s := a ^^ (c && t)
  (s, s ^^ t)

theorem fredkin_exact (c a b : Bool) : fredkin c a b = if c then (b,a) else (a,b) := by sorry

def compSwap (x y : Bits) (n : ℕ) : Bool × (ℕ → Bool × Bool) :=
  let c := ltBits y x n
  (c, fun i => fredkin c (x i) (y i))

theorem compSwap_exact (x y : Bits) (n : ℕ) :
    compSwap x y n = if wordVal y n < wordVal x n
      then (true, fun i => (y i, x i)) else (false, fun i => (x i, y i)) := by sorry

/-- Segmented scan. An aggregate records whether its block contains a reset
and the sum since the last reset. -/
def segCombine {R : Type*} [AddMonoid R] (a b : Bool × R) : Bool × R :=
  (a.1 || b.1, if b.1 then b.2 else a.2 + b.2)

theorem segCombine_assoc {R : Type*} [AddMonoid R] (a b c : Bool × R) :
    segCombine (segCombine a b) c = segCombine a (segCombine b c) := by sorry

def segTotal {R : Type*} [AddMonoid R] (xs : List (Bool × R)) : Bool × R :=
  xs.foldr segCombine (false,0)

theorem segTotal_append {R : Type*} [AddMonoid R] (xs ys : List (Bool × R)) :
    segTotal (xs ++ ys) = segCombine (segTotal xs) (segTotal ys) := by sorry

theorem segTotal_suffix {R : Type*} [AddMonoid R] (xs : List (Bool × R)) (y : R) (zs : List R) :
    segTotal (xs ++ (true,y) :: zs.map (fun z => (false,z))) = (true, y + zs.sum) := by sorry

end BitComparison

section Elementary
noncomputable section

/-- A finite Taylor polynomial valid also for inputs whose size grows with
precision. The choice m = p + 1 + 2*s^2 suffices when the norm is at most s. -/
def expPoly (z : ℂ) (m : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (m+m), z ^ j / j.factorial

theorem exp_digits (z : ℂ) (p m : ℕ) (hp : p+1 ≤ m) (hm : 2*‖z‖^2 ≤ m) :
    ‖Complex.exp z - expPoly z m‖ ≤ 1/(2:ℝ)^p := by sorry

theorem exp_sin_cos_digits (x : ℝ) (p s : ℕ) (hx : |x| ≤ s) :
    let m := p+1+2*s^2
    |Real.exp x - (expPoly x m).re| ≤ 1/(2:ℝ)^p ∧
    |Real.sin x - (expPoly (x*Complex.I) m).im| ≤ 1/(2:ℝ)^p ∧
    |Real.cos x - (expPoly (x*Complex.I) m).re| ≤ 1/(2:ℝ)^p := by sorry

def logPoly (y : ℝ) (p : ℕ) : ℝ :=
  -(∑ i ∈ Finset.range p, (1-y) ^ (i+1) / (i+1 : ℝ))

theorem log_digits (y : ℝ) (p : ℕ) (hy : 1/2 ≤ y) (hy' : y ≤ 1) :
    |Real.log y - logPoly y p| ≤ 1/(2:ℝ)^p := by sorry

def scaledLogPoly (y : ℝ) (p k : ℕ) : ℝ :=
  logPoly y (p+k) + k * logPoly (1/2) (p+k)

/-- Binary scaling into [1/2,1] with at most one guard bit per shift. -/
theorem scaled_log_digits (y : ℝ) (p k : ℕ) (hy : 1/2 ≤ y) (hy' : y ≤ 1) :
    |Real.log (y/(2:ℝ)^k) - scaledLogPoly y p k| ≤ 1/(2:ℝ)^p := by sorry

end
end Elementary

section Arctan
noncomputable section

def atanTerm (x : ℝ) (n : ℕ) : ℝ := x^(2*n+1) / ↑(2*n+1 : ℕ)
def atanPoly (x : ℝ) (p : ℕ) : ℝ := ∑ i ∈ Finset.range p, (-1)^i * atanTerm x i

theorem atan_digits (x : ℝ) (p : ℕ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    |Real.arctan x - atanPoly x p| ≤ 1/(2:ℝ)^p := by sorry

def remAngle (x : ℝ) : ℝ := (x-1/2)/(1+x/2)

theorem remAngle_bounds (x : ℝ) (hx : 1/2 ≤ x) (hx' : x ≤ 1) :
    0 ≤ remAngle x ∧ remAngle x ≤ 1/2 ∧
    Real.arctan x = Real.arctan (1/2) + Real.arctan (remAngle x) := by sorry

def atanUnit (x : ℝ) (p : ℕ) : ℝ :=
  if x ≤ 1/2 then atanPoly x p
  else atanPoly (1/2) (p+1) + atanPoly (remAngle x) (p+1)

theorem atan_unit_digits (x : ℝ) (p : ℕ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |Real.arctan x - atanUnit x p| ≤ 1/(2:ℝ)^p := by sorry

def atanPos (x : ℝ) (p : ℕ) : ℝ :=
  if x ≤ 1 then atanUnit x p
  else 2 * atanUnit 1 (p+2) - atanUnit x⁻¹ (p+1)

theorem atan_pos_digits (x : ℝ) (p : ℕ) (hx : 0 ≤ x) :
    |Real.arctan x - atanPos x p| ≤ 1/(2:ℝ)^p := by sorry

def atanAll (x : ℝ) (p : ℕ) : ℝ := if 0 ≤ x then atanPos x p else -atanPos (-x) p

theorem atan_all_digits (x : ℝ) (p : ℕ) :
    |Real.arctan x - atanAll x p| ≤ 1/(2:ℝ)^p := by sorry

end
end Arctan

section SpectralControl

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A change of basis for an arbitrary unitary, obtained by simultaneously
diagonalizing its Hermitian real and imaginary parts. -/
theorem unitary_coordinates {n : ℕ} (U : E ≃ₗᵢ[ℂ] E) (hd : Module.finrank ℂ E = n) :
    ∃ (b : OrthonormalBasis (Fin n) ℂ E) (z : Fin n → ℂ),
      (∀ i, ‖z i‖ = 1) ∧ ∀ x i, b.repr (U x) i = z i * b.repr x i := by sorry

/-- A two-qubit gate is diagonalized by a two-qubit change of basis. On
each control sector the middle circuit consists of four selective phases. -/
theorem controlled_four_levels (U : E ≃ₗᵢ[ℂ] E) (hd : Module.finrank ℂ E = 4) :
    ∃ (b : OrthonormalBasis (Fin 4) ℂ E) (r : Fin 4 → ℂ),
      (∀ i, ‖r i‖ = 1) ∧
      ∀ (c : Bool) (x : E) (i : Fin 4),
        b.repr (controlled U c x) i = if c then r i * (r i * b.repr x i) else b.repr x i := by sorry

end SpectralControl

section ConditionalPhases

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Binary address of a computational basis vector of two qubits. -/
def tagHi (j : Fin 4) : Bool := decide (2 ≤ j.val)
def tagLo (j : Fin 4) : Bool := decide (j.val % 2 = 1)

theorem tags_exact (i j : Fin 4) :
    (tagHi i = tagHi j ∧ tagLo i = tagLo j) ↔ i = j := by sorry

/-- Target-qubit diagonal phase on a chosen one of the two coordinates. -/
noncomputable def phaseEntry (r : ℂ) (s t : Bool) (x : ℂ) : ℂ :=
  if t = s then r*x else x

theorem phase_modulus (r : ℂ) (hr : ‖r‖ = 1) (s t : Bool) (x : ℂ) :
    ‖phaseEntry r s t x‖ = ‖x‖ := by sorry

/-- c controls a phase at one address j. Negative high-bit controls use a
fixed basis flip. The two target amplitudes share the same control circuit. -/
noncomputable def selectPhase (r : ℂ) (j : Fin 4) (c : Bool) (i : Fin 4) (x : ℂ) : ℂ :=
  (doubleControl (phaseEntry r (tagLo j) (tagLo i)) (phaseEntry r⁻¹ (tagLo j) (tagLo i))
    c (decide (tagHi i = tagHi j)) x).2.2

theorem select_phase_exact (r : ℂ) (hr : ‖r‖ = 1) (j : Fin 4) (c : Bool) (i : Fin 4) (x : ℂ) :
    selectPhase r j c i x = if c = true ∧ i = j then r*(r*x) else x := by sorry

noncomputable def phaseCircuit (r : Fin 4 → ℂ) (c : Bool) (i : Fin 4) (x : ℂ) : ℂ :=
  selectPhase (r 3) 3 c i (selectPhase (r 2) 2 c i
    (selectPhase (r 1) 1 c i (selectPhase (r 0) 0 c i x)))

theorem phase_circuit_exact (r : Fin 4 → ℂ) (hr : ∀ i, ‖r i‖ = 1) (c : Bool) (i : Fin 4) (x : ℂ) :
    phaseCircuit r c i x = if c then r i * (r i * x) else x := by sorry

/-- Two changes of basis and four selective phases. Each selective phase
uses the five operations of doubleControl and at most two basis flips. -/
theorem controlled_two_qubit (U : E ≃ₗᵢ[ℂ] E) (hd : Module.finrank ℂ E = 4) :
    ∃ (b : OrthonormalBasis (Fin 4) ℂ E) (r : Fin 4 → ℂ),
      (∀ i, ‖r i‖ = 1) ∧ ∀ (c : Bool) (x : E),
      b.repr.symm (WithLp.toLp 2 (fun i => phaseCircuit r c i (b.repr x i))) =
        controlled U c x := by sorry

end ConditionalPhases

end FourierSchur.Primitives

end

-- Unitary Operations
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coordinate tensor products, direct sums and contragredients
of unitary representations. -/
set_option autoImplicit false
open scoped Classical Kronecker
open Matrix
noncomputable section
namespace FourierSchur.UnitaryOperations

variable {G I J : Type} [Group G] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
abbrev Rep (G I : Type) [Group G] := Representation ℂ G (I → ℂ)

def coeff (ρ : Rep G I) (g : G) := LinearMap.toMatrix' (ρ g)

def IsUnitary (ρ : Rep G I) : Prop :=
  ∀ g, coeff ρ g ∈ unitary (Matrix I I ℂ)

theorem coeff_one (ρ : Rep G I) : coeff ρ 1 = 1 := by sorry

theorem coeff_mul (ρ : Rep G I) (g h : G) :
    coeff ρ (g * h) = coeff ρ g * coeff ρ h := by sorry

theorem coeff_inv {ρ : Rep G I} (h : IsUnitary ρ) (g : G) :
    coeff ρ g⁻¹ = (coeff ρ g)ᴴ := by sorry

theorem coeff_trace (ρ : Rep G I) (g : G) : (coeff ρ g).trace = ρ.character g := by sorry

def productRep (ρ : Rep G I) (σ : Rep G J) : Rep G (I × J) where
  toFun g := (coeff ρ g ⊗ₖ coeff σ g).toLin'
  map_one' := by rw [coeff_one,coeff_one,one_kronecker_one,Matrix.toLin'_one]; rfl
  map_mul' g h := by rw [coeff_mul,coeff_mul,mul_kronecker_mul,Matrix.toLin'_mul]; rfl

theorem product_coeff (ρ : Rep G I) (σ : Rep G J) (g : G) :
    coeff (productRep ρ σ) g = coeff ρ g ⊗ₖ coeff σ g := by sorry

theorem product_character (ρ : Rep G I) (σ : Rep G J) (g : G) :
    (productRep ρ σ).character g = ρ.character g * σ.character g := by sorry

theorem unitary_of_inv (ρ : Rep G I) (h : ∀ g, (coeff ρ g)ᴴ = coeff ρ g⁻¹) :
    IsUnitary ρ := by sorry

theorem product_unitary {ρ : Rep G I} {σ : Rep G J} (hρ : IsUnitary ρ)
    (hσ : IsUnitary σ) : IsUnitary (productRep ρ σ) := by sorry

def contra (ρ : Rep G I) : Rep G I where
  toFun g := (coeff ρ g⁻¹)ᵀ.toLin'
  map_one' := by rw [inv_one,coeff_one,transpose_one,Matrix.toLin'_one]; rfl
  map_mul' g h := by rw [_root_.mul_inv_rev,coeff_mul,transpose_mul,Matrix.toLin'_mul]; rfl

theorem contra_coeff (ρ : Rep G I) (g : G) :
    coeff (contra ρ) g = (coeff ρ g⁻¹)ᵀ := by sorry

theorem contra_character (ρ : Rep G I) (g : G) :
    (contra ρ).character g = ρ.character g⁻¹ := by sorry

theorem contra_unitary {ρ : Rep G I} (hρ : IsUnitary ρ) :
    IsUnitary (contra ρ) := by sorry

section Family
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : ι → Type} [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]

def sumRep (ρ : ∀ i, Rep G (E i)) : Rep G (Σ i, E i) where
  toFun g := (blockDiagonal' fun i => coeff (ρ i) g).toLin'
  map_one' := by
    simp only [coeff_one]
    rw [show (fun i => (1 : Matrix (E i) (E i) ℂ)) = 1 from rfl,
      blockDiagonal'_one, Matrix.toLin'_one]
    rfl
  map_mul' g h := by
    simp only [coeff_mul,blockDiagonal'_mul,Matrix.toLin'_mul]
    rfl

theorem sum_coeff (ρ : ∀ i, Rep G (E i)) (g : G) :
    coeff (sumRep ρ) g = blockDiagonal' fun i => coeff (ρ i) g := by sorry

theorem sum_unitary {ρ : ∀ i, Rep G (E i)} (h : ∀ i, IsUnitary (ρ i)) :
    IsUnitary (sumRep ρ) := by sorry

theorem sum_character (ρ : ∀ i, Rep G (E i)) (g : G) :
    (sumRep ρ).character g = ∑ i, (ρ i).character g := by sorry

end Family
end FourierSchur.UnitaryOperations

end
end

-- Alphabet Mask
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A reversible alphabet split with variable residual length. Retained positions
carry their letters, and residual positions carry their ordered slot numbers. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.AlphabetMask
open Hecke

abbrev Word (k d : ℕ) := Fin k → Fin d
abbrev Mask (k a m : ℕ) := {u : Fin k → Fin a ⊕ Fin m // MaskOK u}
abbrev Packed (k a b : ℕ) := Σ m : Fin (k+1), Mask k a m.val × Word m.val b
abbrev Tag (k a : ℕ) := Σ m : Fin (k+1), Mask k a m.val × Mask k a m.val
abbrev Pair (k d : ℕ) := Word k d × Word k d
abbrev Paired (k a b : ℕ) := Σ z : Tag k a, Pair z.1.val b

structure Cut (a b d : ℕ) where
  l : Fin a → Fin d
  r : Fin b → Fin d
  hl : Function.Injective l
  hr : StrictMono r
  sep : Separated l r
  covers : ∀ i, (∃ x, l x = i) ∨ (∃ y, r y = i)

variable {a b d k : ℕ}

def merge (C : Cut a b d) (z : Packed k a b) : Word k d :=
  fill C.l C.r z.2.1.val z.2.2

theorem merge_length (C : Cut a b d) (z : Packed k a b) :
    weight (fun i => if i ∈ Set.range C.r then 2 else 1) (merge C z) = 2^z.1.val := by sorry

theorem merge_injective (C : Cut a b d) : Function.Injective (merge (k := k) C) := by sorry

theorem merge_surjective (C : Cut a b d) : Function.Surjective (merge (k := k) C) := by sorry

def unpack (C : Cut a b d) (k : ℕ) : Packed k a b ≃ Word k d :=
  Equiv.ofBijective _ ⟨merge_injective C,merge_surjective C⟩

def mergePair (C : Cut a b d) (z : Paired k a b) : Pair k d :=
  (fill C.l C.r z.1.2.1.val z.2.1, fill C.l C.r z.1.2.2.val z.2.2)

theorem pair_injective (C : Cut a b d) : Function.Injective (mergePair (k := k) C) := by sorry

def low (a b : ℕ) : Cut a b (a+b) where
  l := Fin.castAdd b
  r := Fin.natAdd a
  hl := by intro i j h; exact Fin.ext (congrArg (@Fin.val (a+b)) h)
  hr := by intro i j h; exact Nat.add_lt_add_left h a
  sep := Or.inl (by intro i j; change i.val < a+j.val; omega)
  covers := by
    intro i
    obtain ⟨x|y,e⟩ := finSumFinEquiv.surjective i
    · exact Or.inl ⟨x,e⟩
    · exact Or.inr ⟨y,e⟩

def high (a b : ℕ) : Cut a b (b+a) where
  l := Fin.natAdd b
  r := Fin.castAdd a
  hl := by intro i j h; exact Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (b+a)) h))
  hr := by intro i j h; exact h
  sep := Or.inr (by intro i j; change j.val < b+i.val; omega)
  covers := by
    intro i
    obtain ⟨x|y,e⟩ := finSumFinEquiv.surjective i
    · exact Or.inr ⟨x,e⟩
    · exact Or.inl ⟨y,e⟩

end FourierSchur.AlphabetMask

end
end
