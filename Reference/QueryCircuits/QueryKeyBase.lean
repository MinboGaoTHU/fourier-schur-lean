import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Finset.Filter
import Mathlib.Data.List.Forall2
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Reference.Foundations.CircuitModel
import Mathlib.LinearAlgebra.Determinant
import Reference.Foundations.ErrorBounds
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace

-- Query Key Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Deterministic half-open alphabet cells -/
set_option autoImplicit false
namespace FourierSchur.QueryKey
open Finset
variable {d : ℕ}

/-- Repeated bisection with the extra letter assigned to the upper child. -/
def locate (x : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, hi => (lo,hi)
  | k+1, lo, hi =>
    let mid := (lo+hi)/2
    if x < mid then locate x k lo mid else locate x k mid hi

def window (k : ℕ) (j : Fin d) := locate j.val k 0 d

def interval (k : ℕ) (j : Fin d) :=
  univ.filter (fun i : Fin d => (window k j).1 ≤ i.val ∧ i.val < (window k j).2)

theorem locate_bound (k : ℕ) {x lo hi : ℕ} (hl : lo ≤ x) (hr : x < hi) :
    lo ≤ (locate x k lo hi).1 ∧ (locate x k lo hi).1 ≤ x ∧
      x < (locate x k lo hi).2 ∧ (locate x k lo hi).2 ≤ hi := by sorry

theorem window_bound (k : ℕ) (j : Fin d) :
    (window k j).1 ≤ j.val ∧ j.val < (window k j).2 ∧ (window k j).2 ≤ d := by sorry

theorem mem_iff (k : ℕ) (j i : Fin d) :
    i ∈ interval k j ↔ (window k j).1 ≤ i.val ∧ i.val < (window k j).2 := by sorry

theorem mem_self (k : ℕ) (j : Fin d) : j ∈ interval k j := by sorry

end FourierSchur.QueryKey

end

-- Query Segments Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Synchronizing the rows of an operator product across retained branches -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegmentsControl

theorem bundle {J S V : Type*} [Monoid V] (xs : List S) (R : S → V → Prop)
    (T : J → V) (hh : ∀ j, ∃ ys, List.Forall₂ R xs ys ∧ ys.reverse.prod = T j) :
    ∃ zs : List (J → V), List.Forall₂ (fun x y => ∀ j, R x (y j)) xs zs ∧
      ∀ j, (zs.map fun z => z j).reverse.prod = T j := by sorry

theorem assemble {S V K : Type*} {R : S → V → Prop} (s : K → S) (v : K → V)
    (ok : K → Prop)
    (h : ∀ x y, R x y → ∃ z, s z = x ∧ v z = y ∧ ok z)
    {xs : List S} {ys : List V} (hr : List.Forall₂ R xs ys) :
    ∃ zs : List K, zs.map s = xs ∧ zs.map v = ys ∧ ∀ z ∈ zs, ok z := by sorry

end FourierSchur.QuerySegmentsControl

end
end

-- Exterior Power Moment Flow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Appendix I.1, exact propagation. Since K' is conserved, one can factor
the two exponentials by commuting elements directly in the Banach algebra.
The parameter z specializes to i t in the Heisenberg picture. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.ExteriorPowerMoment.Flow
open Finset NormedSpace
open scoped Matrix.Norms.Operator
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

def turn (z : ℂ) (X Y : A) : A := exp (z • X) * Y * exp (-z • X)

theorem turn_sum (z : ℂ) {X Y : A} (h : Commute X Y) (T : A) :
    turn z (X+Y) T = turn z X (turn z Y T) := by sorry

theorem fixed (z : ℂ) {X T : A} (h : Commute X T) : turn z X T = T := by sorry

omit [CompleteSpace A] [NormedAlgebra ℂ A] in
theorem sum_commutes {X T C : A} (h : X*T - T*X = T*C - C*T) : Commute (X+C) T := by sorry

theorem propagation {X T C P : A}
    (hT : X*T - T*X = T*C - C*T)
    (hC : X*C - C*X = C*P - P*C)
    (hP : X*P - P*X = P*C - C*P) (z : ℂ) :
    let K := P+C
    turn z X K = K ∧ turn z X C = turn (-z) K C ∧
    turn z X T = turn (-z) K (turn z P T) := by sorry

variable {I G : Type} [Fintype I] [DecidableEq I] [DecidableEq G]
def pinch (f : I → G) (T : Matrix I I A) : Matrix I I A :=
  Matrix.of fun i j => if f i = f j then T i j else 0

omit [CompleteSpace A] [NormedAlgebra ℂ A] [DecidableEq I] [Fintype I] in
theorem pinch_sub (f : I → G) (U V : Matrix I I A) :
    pinch f (U-V) = pinch f U - pinch f V := by sorry

omit [CompleteSpace A] [NormedAlgebra ℂ A] [DecidableEq I] in
theorem pinch_left (f : I → G) (U V : Matrix I I A) (h : pinch f U = U) :
    pinch f (U * V) = U * pinch f V := by sorry

omit [CompleteSpace A] [NormedAlgebra ℂ A] [DecidableEq I] in
theorem pinch_right (f : I → G) (U V : Matrix I I A) (h : pinch f V = V) :
    pinch f (U * V) = pinch f U * V := by sorry

theorem pinched_propagation {X T C : Matrix I I A} (f : I → G)
    (hX : pinch f X = X) (h : pinch f C = C)
    (hT : X*T - T*X = T*C - C*T)
    (hC : X*C - C*X = C*pinch f T - pinch f T*C) (z : ℂ) :
    let P := pinch f T
    let K := P+C
    turn z X K = K ∧ turn z X C = turn (-z) K C ∧
    turn z X T = turn (-z) K (turn z P T) := by sorry

end FourierSchur.ExteriorPowerMoment.Flow

end
end

-- Exterior Power Moment Det
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single determinant for all exterior copies. The ordered columns
contain the initial set-1 letters and the rows are read at physical sites. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.ExteriorPowerMoment.Minor
open Matrix Finset
open scoped Classical
variable {k r d : ℕ}
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def slab (m : Fin k → Fin r) (a x : Fin k → Fin d) (U : Mat d) : Mat k :=
  Matrix.of fun i j => if m i = m j then U (x i) (a j) else 0

theorem expand (A : Mat k) :
    A.det = ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A i (σ i) := by sorry

theorem minor_one (m : Fin k → Fin r) (a x : Fin k → Fin d) :
    (slab m a x 1).det = ∑ σ : {p : Equiv.Perm (Fin k) // m ∘ p = m},
      if x = a ∘ σ.val then ((Equiv.Perm.sign σ.val : ℤ) : ℂ) else 0 := by sorry

theorem permute (m : Fin k → Fin r) (a x : Fin k → Fin d) (U : Mat d)
    (p : Equiv.Perm (Fin k)) (hp : m ∘ p = m) :
    (slab m a (x ∘ p) U).det = ((Equiv.Perm.sign p : ℤ) : ℂ) * (slab m a x U).det := by sorry

def first (r : ℕ) (p : Fin (r*r)) : Fin r := p.divNat
def second (r : ℕ) (p : Fin (r*r)) : Fin r := p.modNat

theorem copies (f : Fin r → Fin d) (U : Mat d) :
    (slab (first r) (f ∘ second r) (f ∘ second r) U).det = (U.submatrix f f).det ^ r := by sorry

end FourierSchur.ExteriorPowerMoment.Minor

end
end

-- Small Dimension Interpolation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.7. Recovering branching probabilities from their Cauchy moments -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallDimension
open Finset Polynomial
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable (x : A → ℝ) (y : B → ℝ) (p : A → ℝ)

def diff : ℝ[X] :=
  ∑ i : A, p i • ((∏ j ∈ univ.erase i, (X - C (x j))) -
    ∏ j : B, (X - C (y j)))

omit [Fintype A] [DecidableEq A] in
theorem order_prod (s : Finset A) : (∏ j ∈ s, (X - C (x j))).degree = (s.card : WithBot ℕ) := by sorry

omit [DecidableEq B] in
theorem diff_degree (hc : Fintype.card A = Fintype.card B + 1) :
    (diff x y p).degree < (univ : Finset B).card := by sorry

omit [DecidableEq B] in
theorem diff_eval (hp : ∑ i, p i = 1) (r : ℝ) :
    eval r (diff x y p) =
      (∑ i, p i * ∏ j ∈ univ.erase i, (r - x j)) - ∏ j, (r - y j) := by sorry

omit [DecidableEq B] in
theorem diff_root (hxy : ∀ i j, x i ≠ y j) (hp : ∑ i, p i = 1)
    (j : B) (hm : ∑ i, p i / (x i - y j) = 0) :
    eval (y j) (diff x y p) = 0 := by sorry

theorem diff_zero (hc : Fintype.card A = Fintype.card B + 1)
    (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j)
    (hp : ∑ i, p i = 1) (hm : ∀ j, ∑ i, p i / (x i - y j) = 0) :
    diff x y p = 0 := by sorry

theorem recover (hc : Fintype.card A = Fintype.card B + 1)
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j)
    (hp : ∑ i, p i = 1) (hm : ∀ j, ∑ i, p i / (x i - y j) = 0) (i : A) :
    p i = (∏ j, (x i - y j)) / ∏ t ∈ univ.erase i, (x i - x t) := by sorry

end FourierSchur.SmallDimension

end
end

-- Small Dimension Natural
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.7. Natural-number products and exact precision for a branching amplitude -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallDimension
open Finset
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
variable (X : A → ℤ) (Y : B → ℤ) (i : A)

def numerator := ∏ j, (X i - Y j).natAbs

def denominator := ∏ t ∈ univ.erase i, (X i - X t).natAbs

def precision (k : ℕ) := Nat.clog 2 (2*k+1) * Nat.sqrt (2*k) + 1

theorem as_nat {p : ℝ} (hp : 0 ≤ p)
    (he : p = (∏ j, ((X i:ℝ) - Y j)) / ∏ t ∈ univ.erase i, ((X i:ℝ) - X t)) :
    p = (numerator X Y i : ℝ) / (denominator X i : ℝ) := by sorry

omit [Fintype A] [DecidableEq A] in
theorem numerator_pos (h : ∀ j, X i ≠ Y j) : 0 < numerator X Y i := by sorry

theorem denominator_pos (h : Function.Injective X) : 0 < denominator X i := by sorry

omit [Fintype B] in
theorem product_size {k : ℕ} (s : Finset B) (hs : s.card ≤ Nat.sqrt (2*k))
    (u : ℤ) (hu : u.natAbs ≤ k) (hy : ∀ j, (Y j).natAbs ≤ k) :
    (∏ j ∈ s, (u - Y j).natAbs) < 2^precision k := by sorry

theorem exact_size {k : ℕ} (hc : Fintype.card A = Fintype.card B + 1)
    (hb : Fintype.card B ≤ Nat.sqrt (2*k))
    (hx : ∀ t, (X t).natAbs ≤ k) (hy : ∀ j, (Y j).natAbs ≤ k) :
    numerator X Y i < 2^precision k ∧ denominator X i < 2^precision k := by sorry

end FourierSchur.SmallDimension

end
end

-- Twist Tree Rounds
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.3. Parallel products with a certified number of layers

One layer is a list of pairwise commuting allowed operators. Products
are in matrix order, so the rightmost factor acts first.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
variable {M : Type*} [Monoid M]

def Rounds (P : M → Prop) : ℕ → M → Prop
  | 0, X => X = 1
  | n+1, X => ∃ (xs : List M) (Y : M), (∀ x ∈ xs, P x) ∧ xs.Pairwise Commute ∧
      Rounds P n Y ∧ X = xs.prod * Y

variable {P Q R : M → Prop} {X Y : M} {n m : ℕ}

theorem Rounds.empty (P : M → Prop) : Rounds P 0 1 := by sorry

theorem Rounds.single (hx : P X) : Rounds P 1 X := by sorry

theorem Rounds.weaken (h : Rounds P n X) (hp : ∀ x, P x → Q x) : Rounds Q n X := by sorry

theorem Rounds.mono (h : Rounds P n X) (hn : n ≤ m) : Rounds P m X := by sorry

theorem Rounds.commutes (h : Rounds P n X) (hc : ∀ x, P x → Commute x Y) : Commute X Y := by sorry

theorem Rounds.seq (hx : Rounds P n X) (hy : Rounds P m Y) : Rounds P (n+m) (X*Y) := by sorry

theorem Rounds.par (hx : Rounds P n X) (hy : Rounds Q n Y)
    (hp : ∀ x, P x → R x) (hq : ∀ y, Q y → R y)
    (hc : ∀ x, P x → ∀ y, Q y → Commute x y) : Rounds R n (X*Y) := by sorry

theorem Rounds.layers (h : Rounds P n X) :
    ∃ ls : List (List M), ls.length = n ∧ (∀ l ∈ ls, (∀ x ∈ l, P x) ∧ l.Pairwise Commute) ∧
      ls.flatten.prod = X := by sorry

end FourierSchur.TwistTree

end
end

-- Nand Compiler
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.1. A straight-line Boolean program allocates one new wire per operation.
Inputs and old results may be used any number of times. Registers are static
assignments of logical positions to physical wires. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.Model
namespace FourierSchur.NandCompiler

variable {n m t u w : ℕ}

inductive Op (n : ℕ) where
  | const (b : Bool)
  | nand (i j : Fin n)

def Op.eval : Op n → Bits n → Bool
  | .const b, _ => b
  | .nand i j, x => !(x i && x j)

inductive Program : ℕ → ℕ → ℕ → Type where
  | outputs {n m : ℕ} (addr : Fin m → Fin n) : Program n m 0
  | step {n m t : ℕ} (op : Op n) (p : Program (n+1) m t) : Program n m (t+1)

def Program.eval : {n m t : ℕ} → Program n m t → Bits n → Bits m
  | _, _, _, .outputs addr, x => x ∘ addr
  | _, _, _, .step op p, x => p.eval (Fin.cons (op.eval x) x)

abbrev Wires (n w : ℕ) := Fin n → Fin w

def ket (s : Bits w) : Space w := EuclideanSpace.single s 1

def Apart (a : Wires n w) (b : Wires m w) : Prop := ∀ i j, a i ≠ b j

theorem Apart.symm {a : Wires n w} {b : Wires m w} (h : Apart a b) : Apart b a := by sorry

def ZeroOn (a : Wires n w) (s : Bits w) : Prop := ∀ i, s (a i) = false

def Frame (b : Wires m w) (s y : Bits w) : Prop :=
  ∀ k, (∀ j, b j ≠ k) → y k = s k

theorem Frame.read {a : Wires n w} {b : Wires m w} {s y : Bits w}
    (h : Frame b s y) (hab : Apart a b) : y ∘ a = s ∘ a := by sorry

theorem Frame.zero {a : Wires n w} {b : Wires m w} {s y : Bits w}
    (h : Frame b s y) (hab : Apart a b) (h₀ : ZeroOn a s) : ZeroOn a y := by sorry

/-- A basis specification with no discarded bits and no phase freedom. -/
def XorSpec (f : Bits n → Bits m) (a : Wires n w) (b : Wires m w) (h : Wires t w)
    (c : Circuit w) : Prop :=
  ∀ s, ZeroOn h s → ∃ y, run c (ket s) = ket y ∧
    (∀ i, y (b i) = (s (b i) ^^ f (s ∘ a) i)) ∧ Frame b s y

/-- Component interfaces. They will be discharged by actual physical circuits. -/
structure Library (w : ℕ) : Prop where
  x : ∀ k : Fin w, ∃ c : Circuit w, c.length ≤ 1 ∧
    ∀ s, run c (ket s) = ket (Function.update s k (!s k))
  cx : ∀ i k : Fin w, i ≠ k → ∃ c : Circuit w, c.length ≤ 1 ∧
    ∀ s, run c (ket s) = ket (Function.update s k (s k ^^ s i))
  ccx : ∀ i j k : Fin w, i ≠ j → i ≠ k → j ≠ k → ∃ c : Circuit w, c.length ≤ 5 ∧
    ∀ s, run c (ket s) = ket (Function.update s k (s k ^^ (s i && s j)))

theorem Library.andXor (lib : Library w) (i j k : Fin w) (hi : i ≠ k) (hj : j ≠ k) :
    ∃ c : Circuit w, c.length ≤ 5 ∧
      ∀ s, run c (ket s) = ket (Function.update s k (s k ^^ (s i && s j))) := by sorry

theorem Library.prepare (lib : Library w) (a : Wires n w) (k : Fin w)
    (ha : ∀ i, a i ≠ k) (op : Op n) :
    ∃ c : Circuit w, c.length ≤ 6 ∧ ∀ s : Bits w, s k = false →
      run c (ket s) = ket (Function.update s k (op.eval (s ∘ a))) := by sorry

/-- Simultaneous XOR into distinct target bits. Sources need not be distinct. -/
theorem Library.copy (lib : Library w) (a b : Wires m w)
    (hb : Function.Injective b) (hab : Apart a b) :
    ∃ c : Circuit w, c.length ≤ m ∧ ∀ s, ∃ y, run c (ket s) = ket y ∧
      (∀ i, y (b i) = (s (b i) ^^ s (a i))) ∧ Frame b s y := by sorry

/-- Compile an arbitrary finite NAND straight-line program at any disjoint
assignment of input, output and work registers. Only work wires require zeros. -/
theorem Library.compile (lib : Library w) (p : Program n m t)
    (a : Wires n w) (b : Wires m w) (h : Wires t w)
    (hb : Function.Injective b) (hh : Function.Injective h)
    (hab : Apart a b) (hah : Apart a h) (hbh : Apart b h) :
    ∃ c : Circuit w, c.length ≤ 12*t + m ∧ XorSpec p.eval a b h c := by sorry

/-- The forward and backward computations may reuse all their work bits.
The intermediate register b starts and ends at zero. Two final CNOT passes
move the value to a and reset b. -/
theorem Library.move (lib : Library w) (p : Program n n t) (q : Program n n u)
    (hqp : Function.LeftInverse q.eval p.eval)
    (a b : Wires n w) (h : Wires t w) (l : Wires u w)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hh : Function.Injective h) (hl : Function.Injective l) (hab : Apart a b)
    (hah : Apart a h) (hbh : Apart b h) (hal : Apart a l) (hbl : Apart b l) :
    ∃ c : Circuit w, c.length ≤ 12*(t+u) + 4*n ∧
      ∀ s, ZeroOn b s → ZeroOn h s → ZeroOn l s →
        ∃ y, run c (ket s) = ket y ∧ y ∘ a = p.eval (s ∘ a) ∧ Frame a s y := by sorry

/-- Canonical concatenation of two finite physical registers. -/
def left (n m : ℕ) : Wires n (n+m) := fun i => finSumFinEquiv (.inl i)
def right (n m : ℕ) : Wires m (n+m) := fun i => finSumFinEquiv (.inr i)

theorem left_inj (n m : ℕ) : Function.Injective (left n m) := by sorry

theorem right_inj (n m : ℕ) : Function.Injective (right n m) := by sorry

theorem separate (n m : ℕ) : Apart (left n m) (right n m) := by sorry

theorem bits_ext {x y : Bits (n+m)} (h : ∀ i, x (left n m i) = y (left n m i))
    (k : ∀ i, x (right n m i) = y (right n m i)) : x = y := by sorry

def join (x : Bits n) (y : Bits m) : Bits (n+m) :=
  (splitBits (finSumFinEquiv : Layout (n+m) n m)).symm ⟨y,x⟩

theorem join_left (x : Bits n) (y : Bits m) (i : Fin n) : join x y (left n m i) = x i := by sorry

theorem join_right (x : Bits n) (y : Bits m) (i : Fin m) : join x y (right n m i) = y i := by sorry

def zeros (t : ℕ) : Bits t := fun _ => false

def xorEval (f : Bits n → Bits m) (s : Bits (n+m)) : Bits (n+m) :=
  join (s ∘ left n m) (fun i => s (right n m i) ^^ f (s ∘ left n m) i)

theorem xorEval_left (f : Bits n → Bits m) (s : Bits (n+m)) :
    xorEval f s ∘ left n m = s ∘ left n m := by sorry

theorem xor_involution (f : Bits n → Bits m) : Function.Involutive (xorEval f) := by sorry

def xorPerm (f : Bits n → Bits m) : Equiv.Perm (Bits (n+m)) :=
  ⟨xorEval f, xorEval f, xor_involution f, xor_involution f⟩

theorem xorPerm_join (f : Bits n → Bits m) (x : Bits n) (y : Bits m) :
    xorPerm f (join x y) = join x (fun i => y i ^^ f x i) := by sorry

/-- Exact action with ancillas, in the same wire order as Model.clean. -/
def Exact (c : Circuit (n+t)) (p : Equiv.Perm (Bits n)) : Prop :=
  ∀ x, run c (ket (join x (zeros t))) = ket (join (p x) (zeros t))

theorem Library.xor_circuit (lib : Library (n+m+t)) (p : Program n m t) :
    ∃ c : Circuit (n+m+t), c.length ≤ 12*t + m ∧ Exact c (xorPerm p.eval) := by sorry

theorem Library.in_place (lib : Library (n+(n+(t+u)))) (f : Equiv.Perm (Bits n))
    (p : Program n n t) (q : Program n n u)
    (hp : ∀ x, p.eval x = f x) (hq : ∀ y, q.eval y = f.symm y) :
    ∃ c : Circuit (n+(n+(t+u))), c.length ≤ 12*(t+u) + 4*n ∧ Exact c f := by sorry

/-- Lift a classical permutation without choosing a separate output phase. -/
def quantum (p : Equiv.Perm (Bits n)) : UnitaryOn n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ p

theorem quantum_ket (p : Equiv.Perm (Bits n)) (x : Bits n) : quantum p (ket x) = ket (p x) := by sorry

theorem clean_ket (x : Bits n) (t : ℕ) : clean n t (ket x) = ket (join x (zeros t)) := by sorry

theorem expand (ψ : Space n) : (∑ x, ψ x • ket x) = ψ := by sorry

theorem Exact.action {c : Circuit (n+t)} {p : Equiv.Perm (Bits n)}
    (h : Exact c p) (ψ : Space n) :
    run c (clean n t ψ) = clean n t (quantum p ψ) := by sorry

theorem Exact.reverse {c : Circuit (n+t)} {p : Equiv.Perm (Bits n)}
    (h : Exact c p) : Exact (dagger c) p.symm := by sorry

theorem Exact.cleanImplements {c : Circuit (n+t)} {p : Equiv.Perm (Bits n)}
    (h : Exact c p) (C : Submodule ℂ (Space n)) :
    CleanImplements c C ((quantum p).toLinearIsometry.comp C.subtypeₗᵢ) 0 := by sorry

end FourierSchur.NandCompiler

end
end

-- SK Decompose Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Balanced commutators in execution order, for the recursive step of A.6. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKDecompose
open Model

variable {n : ℕ}

/-- The unitary ABA⁻¹B⁻¹. -/
def comm (p : UnitaryOn n × UnitaryOn n) : UnitaryOn n :=
  p.2.symm.trans (p.1.symm.trans (p.2.trans p.1))

/-- The first pair in the list acts first, as for the circuit model. -/
def run : List (UnitaryOn n × UnitaryOn n) → UnitaryOn n
  | [] => .refl ℂ (Space n)
  | p :: l => (comm p).trans (run l)

theorem comm_apply (p : UnitaryOn n × UnitaryOn n) (x : Space n) :
    comm p x = p.1 (p.2 (p.1.symm (p.2.symm x))) := by sorry

theorem run_cons (p : UnitaryOn n × UnitaryOn n) (l : List (UnitaryOn n × UnitaryOn n))
    (x : Space n) : run (p :: l) x = run l (comm p x) := by sorry

end FourierSchur.SKDecompose

end
end

-- Diamond
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma A.11, with the trace norm defined by singular values

No positivity, Hermiticity or rank condition is imposed on the input operator.
An arbitrary finite reference is represented by the orthogonal sum of copies
of the system indexed by a basis of that reference.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Diamond
open ContinuousLinearMap Module InnerProductSpace Errors
open scoped Classical InnerProductSpace

variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] E

def traceNorm (T : Op E) : ℝ :=
  ∑ i : Fin (finrank ℂ E), T.toLinearMap.singularValues i.val

def pair (X T : Op E) : ℂ := LinearMap.trace ℂ E (X.toLinearMap.comp T.toLinearMap)

theorem traceNorm_nonneg (T : Op E) : 0 ≤ traceNorm T := by sorry

theorem traceNorm_zero : traceNorm (0 : Op E) = 0 := by sorry

def right (T : Op E) : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E :=
  T.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl

theorem gram (T : Op E) (i j : Fin (finrank ℂ E)) :
    ⟪T (right T i), T (right T j)⟫_ℂ =
      ((T.toLinearMap.singularValues j.val : ℂ) ^ 2) * (if i = j then 1 else 0) := by sorry

theorem norm_right (T : Op E) (i : Fin (finrank ℂ E)) :
    ‖T (right T i)‖ = T.toLinearMap.singularValues i.val := by sorry

theorem pair_le (X T : Op E) : ‖pair X T‖ ≤ ‖X‖ * traceNorm T := by sorry

def left (T : Op E) (i : Fin (finrank ℂ E)) : E :=
  (‖T (right T i)‖ : ℂ)⁻¹ • T (right T i)

theorem left_norm (T : Op E) (i : Fin (finrank ℂ E)) : ‖left T i‖ ≤ 1 := by sorry

theorem left_orth (T : Op E) (i j : Fin (finrank ℂ E)) (h : i ≠ j) :
    ⟪left T i, left T j⟫_ℂ = 0 := by sorry

theorem left_inner (T : Op E) (i : Fin (finrank ℂ E)) :
    ⟪left T i, T (right T i)⟫_ℂ = (T.toLinearMap.singularValues i.val : ℂ) := by sorry

def polar (T : Op E) : Op E :=
  ((right T).toBasis.constr ℂ (left T)).toContinuousLinearMap

theorem polar_apply (T : Op E) (i : Fin (finrank ℂ E)) :
    polar T (right T i) = left T i := by sorry

omit [FiniteDimensional ℂ E] in
theorem pythagoras {I : Type*} [Fintype I] (x : I → E)
    (h : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℂ = 0) : ‖∑ i, x i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by sorry

theorem polar_contracts (T : Op E) : ‖polar T‖ ≤ 1 := by sorry

theorem polar_pair (T : Op E) : pair (adjoint (polar T)) T = (traceNorm T : ℂ) := by sorry

theorem dual_witness (T : Op E) : ∃ X : Op E, ‖X‖ ≤ 1 ∧ ‖pair X T‖ = traceNorm T := by sorry

theorem traceNorm_dual (T : Op E) :
    traceNorm T = sSup {d : ℝ | ∃ X : Op E, ‖X‖ ≤ 1 ∧ d = ‖pair X T‖} := by sorry

section Channel

def push (U : E →L[ℂ] F) (T : Op E) : Op F := U.comp (T.comp (adjoint U))

theorem pair_push (U : E →L[ℂ] F) (T : Op E) (X : Op F) :
    pair X (push U T) = pair (pull U X) T := by sorry

omit [FiniteDimensional ℂ E] in
theorem pair_sub (X S T : Op E) : pair X (S - T) = pair X S - pair X T := by sorry

omit [FiniteDimensional ℂ E] in
theorem sub_pair (X Y T : Op E) : pair (X - Y) T = pair X T - pair Y T := by sorry

theorem pair_push_sub (U V : E →L[ℂ] F) (T : Op E) (X : Op F) :
    pair X (push U T - push V T) = pair (pull U X - pull V X) T := by sorry

theorem push_sub_le (U V : E →L[ℂ] F) (T : Op E) (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) :
    traceNorm (push U T - push V T) ≤ 2 * ‖U - V‖ * traceNorm T := by sorry

variable {ι : Type*} [Fintype ι]

def amplified (ι : Type*) [Fintype ι] (u : E →L[ℂ] F) :
    Register ι E →L[ℂ] Register ι F := block (fun _ : ι => u)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem amplified_le (u : E →L[ℂ] F) : ‖amplified ι u‖ ≤ ‖u‖ := by sorry

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem amplified_sub (u v : E →L[ℂ] F) :
    amplified ι u - amplified ι v = amplified ι (u - v) := by sorry

set_option maxHeartbeats 1000000 in
/-- Lemma A.11, before taking the supremum. The input is an arbitrary
complex matrix on the joint reference and system space. -/
theorem reference_error (u v : E →ₗᵢ[ℂ] F) {δ : ℝ}
    (h : ‖u.toContinuousLinearMap - v.toContinuousLinearMap‖ ≤ δ)
    (T : Op (Register ι E)) :
    traceNorm (push (amplified ι u.toContinuousLinearMap) T -
      push (amplified ι v.toContinuousLinearMap) T) ≤ 2 * δ * traceNorm T := by sorry

/-- Standard diamond distance between the two channels induced by U and V,
with a supremum over all finite reference dimensions and the trace unit ball. -/
def diamond (u v : E →L[ℂ] F) : ℝ :=
  sSup {d : ℝ | ∃ (r : ℕ) (T : Op (Register (Fin r) E)), traceNorm T ≤ 1 ∧
    d = traceNorm (push (amplified (Fin r) u) T - push (amplified (Fin r) v) T)}

/-- Lemma A.11, diamond norm in the Schrödinger picture. -/
theorem induced_channel_error (u v : E →ₗᵢ[ℂ] F) {δ : ℝ}
    (h : ‖u.toContinuousLinearMap - v.toContinuousLinearMap‖ ≤ δ) :
    diamond u.toContinuousLinearMap v.toContinuousLinearMap ≤ 2 * δ := by sorry

end Channel
theorem pair_rankOne (X : Op E) (x y : E) :
    pair X (rankOne ℂ x y) = ⟪y, X x⟫_ℂ := by sorry

theorem traceNorm_rankOne_le (x y : E) : traceNorm (rankOne ℂ x y) ≤ ‖x‖ * ‖y‖ := by sorry

theorem opNorm_le_dual (X : Op E) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ T : Op E, traceNorm T ≤ 1 → ‖pair X T‖ ≤ d) : ‖X‖ ≤ d := by sorry

end FourierSchur.Diamond

end
end
