import Reference.CircuitPrimitives.CountPhase
import Reference.SchurTransform.TrimmingCost
import Reference.CircuitPrimitives.ShearGatesDigits
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Sort
import Reference.ExteriorPowers.MomentEstimates
import Reference.CircuitPrimitives.UniformDigitPhase
import Reference.RepresentationTheory.TableauTransposition
import Reference.RepresentationTheory.CharacterIsomorphism
import Mathlib.Algebra.BigOperators.Fin
import Reference.CircuitPrimitives.DyadicFlag
import Reference.Interactions.CollectiveOperators
import Reference.RepresentationTheory.SchurEncoding
import Reference.Arithmetic.ModularOperations
import Reference.Interactions.PhaseLogCalls
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Reference.RepresentationTheory.ExteriorRepresentation
import Reference.RepresentationTheory.UnitaryBranching
import Reference.HarmonicAnalysis.HaarDesign
import Mathlib.Analysis.Real.Pi.Bounds
import Reference.Arithmetic.FisherSampling

-- Schur Trim Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.1. Forward and backward Boolean label circuits -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.SchurTrim
open BitCircuit RoutingCircuit
open LabelConversion (Record Packed pack_cost_zero unpack_cost_zero)
open GateBounds (bits)

variable {n d s : ℕ} {X A B : Type} [Encoding A] [Encoding B]

theorem expressed {a : X → A} {f g : X → B} (h : From a f s) (e : ∀ x, f x = g x) :
    From a g s := by sorry

variable [NeZero n] [NeZero d]

omit [NeZero n] [NeZero d] in
theorem padded_raw : From (@padded n d) high 0 := by sorry

omit [NeZero n] [NeZero d] in
theorem padded_tab : From (@padded n d) tab 0 := by sorry

omit [NeZero d] in
theorem unpack (hn : 2 ≤ n) :
    From (@padded n d) flat (3100*factor n d) := by sorry

theorem trim_record (x : Label n d) (i : Fin n) :
    (if i.val < x.1.val then ((flat x i).1,clip d n (flat x i).2) else ((0,0),0)) =
      records x i := by sorry

omit [NeZero d] in
theorem trim_position (x : Label n d) (i : Fin n) :
    (if i.val < x.1.val then tab x i else (0,0)) = positions x i := by sorry

theorem shrink :
    From (fun x : Label n d => (x.1,flat x)) records (n*(100*size n d)) := by sorry

omit [NeZero d] in
theorem shrink_tab :
    From (@padded n d) positions (n*(100*size n d)) := by sorry

theorem forward (hn : 2 ≤ n) :
    From (@padded n d) out (3300*factor n d) := by sorry

theorem out_records : From (@out n d _ _) records 0 := by sorry

theorem out_positions : From (@out n d _ _) positions 0 := by sorry

theorem out_rows : From (@out n d _ _) rows 0 := by sorry

theorem get_addr (hn : 2 ≤ n) :
    From (@out n d _ _) (fun x i => addr x i) (6100*factor n d) := by sorry

def bundle (x : Label n d) := (out x, fun i => addr x i)

theorem bundle_records : From (@bundle n d _ _) records 0 := by sorry

theorem bundle_positions : From (@bundle n d _ _) positions 0 := by sorry

theorem grow :
    From (@bundle n d _ _) flat (n*(100*size n d)) := by sorry

theorem grow_tab :
    From (@bundle n d _ _) tab (n*(100*size n d)) := by sorry

theorem recover (hn : 2 ≤ n) : From (@bundle n d _ _) high (3100*factor n d) := by sorry

theorem backward (hn : 2 ≤ n) : From (@out n d _ _) padded (9300*factor n d) := by sorry

end FourierSchur.SchurTrim

end
end

-- Fisher Lists
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 4.3. Independent distances and uniform image lists

This file identifies the product of independent distance alphabets
with the product of the list permutation groups. List images are stored
at absolute addresses. In each list, increasing address order agrees
with the list's own numbering.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord
namespace FourierSchur.Fisher
open scoped Classical

variable {w : ℕ} (s : Word w → Word w)

abbrev Distances := ∀ i : Word w, {y : Word w // y ≤ gap i (s i)}

def distanceEquiv (hs : Boundaries s) : Distances s ≃ Choices s where
  toFun y := ⟨fun i => gap i (y i).val, by
    intro i
    have hy := (y i).property
    have hi := hs.1 i
    simp only [Fin.le_def,gap_val] at hy hi ⊢
    omega⟩
  invFun t i := ⟨gap i (t.val i),by
    have h := (t.property i).1
    simp only [Fin.le_def,gap_val] at h ⊢
    omega⟩
  left_inv := by
    intro y
    funext i
    exact Subtype.ext (gap_inverse ((y i).property.trans (gap_le i (s i))))
  right_inv := by
    intro t
    exact Subtype.ext (funext (fun i => gap_inverse (t.property i).2))

def permute (hs : Boundaries s) : Distances s ≃ Orders s :=
  (distanceEquiv s hs).trans (orderEquiv s hs)

theorem permute_apply (hs : Boundaries s) (y : Distances s) :
    (permute s hs y).val = block (reflect (fun i => (y i).val)) 0 (2^w) := by sorry

abbrev Fiber (r : Word w) := {i : Word w // s i = r}

def listSize (r : Word w) := Fintype.card (Fiber s r)

def numbering (r : Word w) : Fin (listSize s r) ≃o Fiber s r :=
  Fintype.orderIsoFinOfCardEq _ rfl

def restrictLists (p : Orders s) (r : Word w) : Equiv.Perm (Fiber s r) :=
  Equiv.subtypeEquiv p.val (fun i => by rw [p.property i])

def combineLists (p : ∀ r, Equiv.Perm (Fiber s r)) : Orders s :=
  ⟨(Equiv.sigmaFiberEquiv s).symm.trans
    ((Equiv.sigmaCongrRight p).trans (Equiv.sigmaFiberEquiv s)),
    fun i => (p (s i) ⟨i,rfl⟩).property⟩

def splitLists : Orders s ≃ (∀ r, Equiv.Perm (Fiber s r)) where
  toFun := restrictLists s
  invFun := combineLists s
  left_inv _ := Subtype.ext (Equiv.ext (fun _ => rfl))
  right_inv := by
    intro p
    funext r
    apply Equiv.ext
    rintro ⟨i,rfl⟩
    rfl

abbrev ListOrders := ∀ r, Equiv.Perm (Fin (listSize s r))

def listEquiv : Orders s ≃ ListOrders s :=
  (splitLists s).trans (Equiv.piCongrRight (fun r => (numbering s r).toEquiv.symm.permCongr))

theorem image_address (p : Orders s) (r : Word w) (i : Fin (listSize s r)) :
    (numbering s r (listEquiv s p r i)).val = p.val (numbering s r i).val := by sorry

theorem boundary_mono (hs : Boundaries s) : Monotone s := by sorry

theorem list_interval (hs : Boundaries s) (r : Word w)
    (i : Fiber s r) {j : Word w} (h₁ : r ≤ j) (h₂ : j ≤ i.val) : s j = r := by sorry

theorem singleton_fixed (p : Orders s) (r : Word w) (hr : listSize s r ≤ 1)
    (i : Word w) (hi : s i = r) : p.val i = i := by sorry

theorem order_count : Fintype.card (Orders s) = ∏ r, (listSize s r).factorial := by sorry

theorem distance_count (hs : Boundaries s) :
    Fintype.card (Distances s) = ∏ r, (listSize s r).factorial := by sorry

theorem amplitude (hs : Boundaries s) :
    ((Real.sqrt (Fintype.card (Distances s)) : ℂ))⁻¹ =
      ∏ r, ((Real.sqrt (listSize s r).factorial : ℂ))⁻¹ := by sorry

theorem uniform_lists (hs : Boundaries s) {V : Type} [AddCommMonoid V] [Module ℂ V]
    (v : Orders s → V) :
    ((Real.sqrt (Fintype.card (Distances s)) : ℂ))⁻¹ •
      (∑ y : Distances s, v (permute s hs y)) =
        (∏ r, ((Real.sqrt (listSize s r).factorial : ℂ))⁻¹) •
          (∑ p : ListOrders s, v ((listEquiv s).symm p)) := by sorry

end FourierSchur.Fisher

end
end

-- Fisher Registers
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 4.3. Wire formats for a simultaneous array of digit preparations
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
open FourierSchur.FisherParallel FourierSchur.NandCompiler FourierSchur.Model
open FourierSchur.UniformDigitPhase
namespace FourierSchur.Fisher

variable {w m n : ℕ}

abbrev Vec (w : ℕ) := Word w → Word w
abbrev Bundle (w m : ℕ) := Word w → Raw (w+w+w+m)

def row (m : ℕ) (x y : Word w) : Raw (w+w+w+m) := ⟨key x (widthFlag x) y (zeros m)⟩

def pack (m : ℕ) (xs ys : Vec w) : Bundle w m := fun i => row m (xs i) (ys i)

theorem raw_bits (w : ℕ) : HasCost (fun x : Word w => Raw.mk (bits x)) 0 := by sorry

theorem raw_flags (w : ℕ) : HasCost (fun x : Bits w => Raw.mk x) 0 := by sorry

theorem raw_join (n m : ℕ) :
    HasCost (fun x : Raw n × Raw m => Raw.mk (join x.1.val x.2.val)) 0 := by sorry

theorem row_cost (w m : ℕ) :
    HasCost (fun z : Word w × Word w => row m z.1 z.2) (w*(4*w+8)+2) := by sorry

theorem pack_cost (w m : ℕ) :
    HasCost (fun z : Vec w × Vec w => pack m z.1 z.2) (2^w*(w*(4*w+8)+2)) := by sorry

def unroll (z : Raw (w+w+w+m)) : Word w × Word w :=
  let word := (Equiv.ofBijective bits (bits_bijective w)).symm
  (word (fun i => z.val (left _ m (left _ w (left w w i)))),
    word (fun i => z.val (left _ m (right (w+w) w i))))

theorem unroll_row (m : ℕ) (x y : Word w) : unroll (row m x y) = (x,y) := by sorry

theorem unroll_cost (w m : ℕ) :
    HasCost (fun z : Raw (w+w+w+m) => unroll (w := w) (m := m) z) 0 := by sorry

theorem unpacked (m : ℕ) {X : Type} (x y : X → Vec w) :
    From (fun z => pack m (x z) (y z)) (fun z => (x z,y z)) 0 := by sorry

end FourierSchur.Fisher

end
end

-- Label Conversion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 4.5. Binary fields and stable predecessor lookups

An update and a query are stored in disjoint index ranges. Equal updates
are resolved by greatest original index. This handles both repetitions
in one row and the empty intervals of padded rows and levels.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.LabelConversion

open BitCircuit RoutingCircuit RoutingRecord SortedJoin

variable {a b m n s : ℕ} {X A : Type} [Encoding A] {x : X → A}

/-- An address width that can also hold the final endpoint n. -/
abbrev digits (n : ℕ) := Nat.clog 2 (n+1)
abbrev Index (n : ℕ) := Word (digits n)

theorem fits (n : ℕ) : n < 2^digits n := by sorry

def idx (n i : ℕ) : Index n := ⟨i % 2^digits n, Nat.mod_lt _ (by positivity)⟩

theorem idx_val {i : ℕ} (hi : i ≤ n) : (idx n i).val = i := by sorry

theorem idx_le {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) : idx n i ≤ idx n j ↔ i ≤ j := by sorry

theorem fixed {B : Type} [Encoding B] (x : X → A) (v : B) :
    From x (fun _ => v) 2 := by sorry

def plus (z : Word a × Word a) : Word a :=
  (BitVec.ofFin z.1 + BitVec.ofFin z.2).toFin

theorem plus_cost (a : ℕ) : HasCost (plus (a := a)) (6*a+2) := by sorry

theorem plus_idx {i j : ℕ} (h : i+j ≤ n) : plus (idx n i, idx n j) = idx n (i+j) := by sorry

def combine (z : Word a × Word b) : Word (a+b) :=
  ⟨2^b*z.1.val + z.2.val, by
    rw [Nat.add_comm a b, pow_add]
    have h := Nat.mul_le_mul_left (2^b) z.1.isLt
    rw [Nat.mul_succ] at h
    omega⟩

theorem combine_cost (a b : ℕ) : HasCost (combine (a := a) (b := b)) 0 := by sorry

theorem place_lt {u v p q base : ℕ} (hp : p < base) (hu : u < v) :
    base*u+p < base*v+q := by sorry

theorem place_le {u v p q base : ℕ} (hp : p < base) (hq : q < base) :
    base*u+p ≤ base*v+q ↔ u < v ∨ u = v ∧ p ≤ q := by sorry

theorem combine_le (u v : Word a) (p q : Word b) :
    combine (u,p) ≤ combine (v,q) ↔ u < v ∨ u = v ∧ p ≤ q := by sorry

theorem pack_cost (a : ℕ) (flag : Bool) :
    HasCost (fun k : Word a => SortedJoin.pack k flag) 2 := by sorry

abbrev Updates (a b m : ℕ) := Fin m → Word a × Word b
abbrev Queries (a n : ℕ) := Fin n → Word a

def tagged (u : Updates a b m) (q : Queries a n) : Input a b (m+n) :=
  Fin.append (fun i => (SortedJoin.pack (u i).1 false, (u i).2))
    (fun j => (SortedJoin.pack (q j) true, (0 : Word b)))

def lookup (u : Updates a b m) (q : Queries a n) (i : Fin n) : Word b :=
  (predecessor (tagged u q) (Fin.natAdd m i)).2.2

theorem eligible_update (u : Updates a b m) (q : Queries a n) (i : Fin n) (j : Fin m) :
    Eligible (tagged u q) (Fin.natAdd m i) (Fin.castAdd n j) ↔ (u j).1 ≤ q i := by sorry

theorem eligible_cases (u : Updates a b m) (q : Queries a n) (i : Fin n) (k : Fin (m+n))
    (h : Eligible (tagged u q) (Fin.natAdd m i) k) :
    ∃ j : Fin m, k = Fin.castAdd n j ∧ (u j).1 ≤ q i := by sorry

/-- A lookup with at least one eligible record returns the greatest key,
with ties settled by the last input position. -/
theorem lookup_spec (u : Updates a b m) (q : Queries a n) (i : Fin n)
    (hex : ∃ j, (u j).1 ≤ q i) :
    ∃ j : Fin m, (u j).1 ≤ q i ∧ lookup u q i = (u j).2 ∧
      ∀ k, (u k).1 ≤ q i → (u k).1 < (u j).1 ∨ (u k).1 = (u j).1 ∧ k ≤ j := by sorry

def joinNodes (a b m n : ℕ) := (m+n)*4 + nodes a b (m+n)

theorem tagged_cost (u : X → Updates a b m) (q : X → Queries a n) :
    From (fun x => (u x,q x)) (fun x => tagged (u x) (q x)) ((m+n)*4) := by sorry

theorem lookup_cost (u : X → Updates a b m) (q : X → Queries a n) :
    From (fun x => (u x,q x)) (fun x => lookup (u x) (q x)) (joinNodes a b m n) := by sorry

end FourierSchur.LabelConversion

end
end

-- Rect Wire Rev
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # D.3. Computing the length of the complementary diagram -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RectWire
open RoutingCircuit BitCircuit PrefixCircuit

theorem rev_cost (N : ℕ) :
    HasCost (fun i : Fin (N+1) => i.rev) (13*Nat.clog 2 (N+1)+8) := by sorry

end FourierSchur.RectWire

end
end

-- Sign Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Sign of the exact comparator trace
A network acts on any injectively addressed subset of an ambient array.
The induced permutation fixes all other addresses. Its sign is the product
of the signs of the individual exchanges, including the odd-even layer. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SignSortTrace
open Primitives Transpose
variable {n m k : ℕ} {A : Type} [LinearOrder A]

def negbit (b : Bool) : ℝ := if b then -1 else 1

def value (l : LogBits n) : ℝ := ∏ i, negbit (l i)

theorem value_join (l : LogBits n) (r : LogBits m) :
    value (joinBits l r) = value l * value r := by sorry

/-- The sign of a comparator multiplies the sign accumulated so far. -/
theorem comparator (x : Fin k → A) (i j : Fin k) (hij : i ≠ j) :
    ∃ p : Equiv.Perm (Fin k),
      sign p = negbit (decide (x j < x i)) ∧
      x (p i) = min (x i) (x j) ∧ x (p j) = max (x i) (x j) ∧
      ∀ z, i ≠ z → j ≠ z → p z = z := by sorry

theorem parallel (x : Fin k → A) (a b : Fin n → Fin k)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j)
    (s : Finset (Fin n)) :
    ∃ p : Equiv.Perm (Fin k),
      sign p = ∏ i ∈ s, negbit (decide (x (b i) < x (a i))) ∧
      (∀ i ∈ s, x (p (a i)) = min (x (a i)) (x (b i)) ∧
                 x (p (b i)) = max (x (a i)) (x (b i))) ∧
      ∀ z, (∀ i ∈ s, a i ≠ z ∧ b i ≠ z) → p z = z := by sorry

def Addresses (n : ℕ) (p : ℕ → Fin k) : Prop :=
  ∀ ⦃i j⦄, i < n → j < n → p i = p j → i = j

theorem Addresses.ne {p : ℕ → Fin k} (hp : Addresses n p) {i j : ℕ}
    (hi : i < n) (hj : j < n) (h : i ≠ j) : p i ≠ p j := by sorry

def Tracks (net : Net n) (p : ℕ → Fin k) (z : Fin k → A) (x : ℕ → A) : Prop :=
  ∃ σ : Equiv.Perm (Fin k), sign σ = value (net.trace x) ∧
    (∀ i, i < n → z (σ (p i)) = net.run x i) ∧
    (∀ t, (∀ i, i < n → p i ≠ t) → σ t = t)

theorem last_tracks (n : ℕ) (p : ℕ → Fin k) (hp : Addresses (2*n) p)
    (z : Fin k → A) (x : ℕ → A) (hx : ∀ i, i < 2*n → z (p i) = x i) :
    Tracks (.last n) p z x := by sorry

theorem tracks (net : Net n) (p : ℕ → Fin k) (hp : Addresses n p)
    (z : Fin k → A) (x : ℕ → A) (hx : ∀ i, i < n → z (p i) = x i) :
    Tracks net p z x := by sorry

end FourierSchur.SignSortTrace

namespace FourierSchur.SignSort
open Transpose RoutingRecord RoutingCircuit Primitives
open BitCircuit (HasCost)
variable {n k w m : ℕ}

def firstPositions (h : k ≤ n) : Fin k ≃ {i : Fin n // i.val < k} where
  toFun i := ⟨Fin.castLE h i,i.isLt⟩
  invFun i := ⟨i.val.val,i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def extend (h : k ≤ n) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin n) :=
  σ.extendDomain (firstPositions h)

theorem extend_live (h : k ≤ n) (σ : Equiv.Perm (Fin k)) (i : Fin n) (hi : i.val < k) :
    (extend h σ i).val = (σ ⟨i.val,hi⟩).val := by sorry

theorem extend_other (h : k ≤ n) (σ : Equiv.Perm (Fin k)) (i : Fin n) (hi : ¬ i.val < k) :
    extend h σ i = i := by sorry

theorem extend_sign (h : k ≤ n) (σ : Equiv.Perm (Fin k)) :
    sign (extend h σ) = sign σ := by sorry

abbrev d (n : ℕ) := Nat.clog 2 n
abbrev Row (n w : ℕ) := Bool ×ₗ (Word w ×ₗ Word (d n))

def row (keys : Fin n → BitVec w) (j : ℕ) : Row n w :=
  if h : j < n then toLex (false,toLex ((keys ⟨j,h⟩).toFin,Fin.ofNat _ j))
  else toLex (true,toLex (0,Fin.ofNat _ j))

def reduce : {m : ℕ} → LogBits m → Bool
  | 0, _ => false
  | _+1, f => f 0 ^^ reduce (fun i => f i.succ)

def parity (keys : Fin n → BitVec w) : Bool :=
  reduce ((sorter (d n)).trace (row keys))

def cost (n w : ℕ) := 1000*n*(w+Nat.clog 2 n+1)^3 + 2

theorem reduce_cost (m : ℕ) : HasCost (fun f : LogBits m => reduce f) (m+2) := by sorry

theorem row_cost (n w : ℕ) (j : ℕ) :
    HasCost (fun keys : Fin n → BitVec w => row keys j) 4 := by sorry

theorem row_compare (n w : ℕ) :
    Compare (Row n w) (2*1+(2*(4*w+5)+(4*d n+5)+2)+2) := by sorry

theorem row_width (n w : ℕ) :
    BitCircuit.width (Row n w) = 1+(w+d n) := by sorry

theorem bill (n w : ℕ) (hn : 0 < n) :
    width (d n)*4 + (sorter (d n)).cost *
      (5*((2*1+(2*(4*w+5)+(4*d n+5)+2)+2)+BitCircuit.width (Row n w)*3))
      + ((sorter (d n)).cost+2) ≤ cost n w := by sorry

theorem parity_cost (n w : ℕ) :
    HasCost (parity (n:=n) (w:=w)) (cost n w) := by sorry

end FourierSchur.SignSort

namespace FourierSchur.SignSort
open Transpose SignSortTrace Primitives RoutingRecord
variable {n k w m : ℕ}

theorem reduce_value (l : LogBits m) : negbit (reduce l) = value l := by sorry

theorem bound (n : ℕ) : n ≤ width (d n) := by sorry

theorem ordered_row (keys : Fin n → BitVec w) (π : Equiv.Perm (Fin n))
    (hs : StrictMono (fun i => (keys (π i)).toNat)) :
    StrictMono (fun i : Fin (width (d n)) => row keys (extend (bound n) π i).val) := by sorry

theorem parity_eq (keys : Fin n → BitVec w) (π : Equiv.Perm (Fin n))
    (hs : StrictMono (fun i => (keys (π i)).toNat)) :
    (if parity keys then (-1:ℝ) else 1) = sign π := by sorry

end FourierSchur.SignSort

end
end

-- Small Valid Key
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma A.7. Boolean primitives for the coordinate checks -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallValid
open BitCircuit RoutingCircuit RoutingRecord
open BitArithmetic (gate)

inductive Rule where
  | unique
  | prev (b : Bool)
  | cover

abbrev Pos (w : ℕ) := Point (2^w)
abbrev depth (w : ℕ) := width (Pos w)
abbrev Tag (w : ℕ) := Word (depth w)
variable {w : ℕ}

theorem depth_eq (w : ℕ) : depth w = w+w := by sorry

def key (p : Pos w) : Tag w := (RefineSort.payload p).toFin

theorem key_eq {p q : Pos w} : key p = key q ↔ p = q := by sorry

theorem key_cost (w : ℕ) : HasCost (key (w:=w)) 0 := by sorry

def incr (x : Word w) : Word w :=
  ⟨(x.val+1) % 2^w,Nat.mod_lt _ (by positivity)⟩

theorem incr_eq {x y : Word w} (hy : y.val ≠ 0) : incr x = y ↔ x.val+1 = y.val := by sorry

theorem incr_cost (w : ℕ) : HasCost (incr (w:=w)) (6*w+4) := by sorry

def shifted (b : Bool) (p : Pos w) : Pos w :=
  if b then (p.1,incr p.2) else (incr p.1,p.2)

theorem shifted_eq {p q : Pos w} {b : Bool} (h : edge b q ≠ 0) :
    shifted b p = q ↔ Prev b p q := by sorry

def updateKey (r : Rule) (p : Pos w) : Tag w :=
  match r with
  | .prev b => key (shifted b p)
  | _ => key p

theorem update_cost (w : ℕ) (r : Rule) : HasCost (updateKey (w:=w) r) (6*w+4) := by sorry

def accept (r : Rule) (i : Tag w) (p : Pos w) (z : Bool × Tag w) : Bool :=
  match r with
  | .unique => (!z.1) || decide (z.2 = i)
  | .prev b => decide (edge b p = 0) || (z.1 && decide (z.2 < i))
  | .cover => z.1

theorem eq_cost (i : Word w) : HasCost (fun x : Word w => decide (x=i)) (8*w+15) := by sorry

theorem edge_cost (w : ℕ) (b : Bool) :
    HasCost (fun p : Pos w => decide (edge b p = 0)) (8*w+15) := by sorry

theorem accept_cost (r : Rule) (i : Tag w) :
    HasCost (fun z : Pos w × Bool × Tag w => accept r i z.1 z.2) (24*(w+1)) := by sorry

end FourierSchur.SmallValid

end
end

-- Small Valid Raw
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma A.7. All binary strings, including out-of-range coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SmallValid
open Tableaux BitCircuit RoutingCircuit LabelConversion

abbrev bits (k : ℕ) := Nat.clog 2 k
abbrev size (k : ℕ) := 2^(bits k)
abbrev RawPath (k : ℕ) := Packed k (BitVec (bits k) × BitVec (bits k))
abbrev Raw (k : ℕ) := RawPath k × RawPath k
variable {k : ℕ}

def decode (a : RawPath k) : Array k (size k) :=
  fun i => ((a.data i).1.toFin,(a.data i).2.toFin)

def embed (u : Path k) : RawPath k :=
  ⟨fun i => (toBits (u.data i).1,toBits (u.data i).2)⟩

theorem embedded_code (x : Label k) : code (embed x.1,embed x.2) = code x := by sorry

theorem raw_surjective (k : ℕ) :
    Function.Surjective (code (A:=Raw k) : Raw k → Model.Bits (width (Label k))) := by sorry

theorem decode_injective : Function.Injective (@decode k) := by sorry

theorem decode_cost (i : Fin k) :
    HasCost (fun u : RawPath k => decode u i) 0 := by sorry

def widen (p : Point k) : Point (size k) :=
  let h : k ≤ size k := Nat.le_pow_clog (by decide : 1 < 2) k
  (Fin.castLE h p.1,Fin.castLE h p.2)

theorem widen_injective : Function.Injective (@widen k) := by sorry

theorem decode_embed (u : Path k) : decode (embed u) = widen ∘ u.data := by sorry

theorem valid_widen (u : Array k k) : Valid (widen ∘ u) ↔ Valid u := by sorry

theorem pair_widen (u v : Array k k) :
    PairValid (widen ∘ u) (widen ∘ v) ↔ PairValid u v := by sorry

theorem shrink {x : Array k (size k)} (h : Valid x) : ∃ u : Array k k, widen ∘ u = x := by sorry

theorem raw_valid (x : Raw k) :
    PairValid (decode x.1) (decode x.2) ↔ ∃ z : FourierLabel k, code x = code (label z) := by sorry

end FourierSchur.SmallValid

end
end

-- Label Rank Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact sorted joins with padding of unmatched queries -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.LabelRankJoin
open BitCircuit RoutingCircuit RoutingRecord SortedJoin LabelRankBits
variable {m n a b : ℕ}

abbrev Source (a b m n : ℕ) := (Fin m → Word a × Word b) × (Fin n → Word a)

def input (z : Source a b m n) : Input a b (m+n) :=
  Fin.append (fun i => (pack (z.1 i).1 false, (z.1 i).2))
    (fun j => (pack (z.2 j) true,0))

def lookup (z : Source a b m n) (i : Fin n) : Bool × Word b :=
  let p := answer (input z) (Fin.natAdd m i)
  (p.1, if p.1 then p.2.2.2 else 0)

theorem input_left (z : Source a b m n) (i : Fin m) :
    input z (Fin.castAdd n i) = (pack (z.1 i).1 false, (z.1 i).2) := by sorry

theorem input_right (z : Source a b m n) (i : Fin n) :
    input z (Fin.natAdd m i) = (pack (z.2 i) true, 0) := by sorry

theorem left_match (z : Source a b m n) (i : Fin n) (j : Fin m) :
    Match (input z) (Fin.natAdd m i) (Fin.castAdd n j) ↔ (z.1 j).1 = z.2 i := by sorry

theorem right_miss (z : Source a b m n) (i j : Fin n) :
    ¬ Match (input z) (Fin.natAdd m i) (Fin.natAdd m j) := by sorry

theorem spec (z : Source a b m n) (i : Fin n) :
    (lookup z i = (false,0) ∧ ∀ j, (z.1 j).1 ≠ z.2 i) ∨
    ∃ j, (z.1 j).1 = z.2 i ∧ lookup z i = (true,(z.1 j).2) := by sorry

theorem input_cost (a b m n : ℕ) :
    From (fun z : Source a b m n => z) input ((m+n)*((a+1)*2+2)) := by sorry

def cost (a b m n : ℕ) :=
  (m+n)*((a+1)*2+2) + nodes a b (m+n) + n*(2+b*3)

theorem lookup_cost (a b m n : ℕ) :
    From (fun z : Source a b m n => z) lookup (cost a b m n) := by sorry

end FourierSchur.LabelRankJoin

end
end

-- Label Rank Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Linear dependence on the alphabet bit length in all label routing -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.LabelRankCost
open LabelRank
variable {n d u v m k x : ℕ}

def mass (n d : ℕ) :=
  n*(Nat.clog 2 (n+1)+Nat.clog 2 d)*(Nat.clog 2 (n+1))^3

theorem budget_eq (n d : ℕ) : budget n d = 100000000 * mass n d := by sorry

theorem logpos (hn : 2 ≤ n) : 1 ≤ Nat.clog 2 (n+1) := by sorry

theorem mass_ge (d : ℕ) (hn : 2 ≤ n) : n ≤ mass n d := by sorry

theorem small (hn : 2 ≤ n) (hm : m ≤ 2*n)
    (hx : x ≤ k*(Nat.clog 2 (n+1)+Nat.clog 2 d)) : m*x ≤ 2*k * mass n d := by sorry

theorem node_bound (hn : 2 ≤ n) (hm : 0 < m) (hm' : m ≤ 2*n)
    (he : u+v = Nat.clog 2 (n+1)+Nat.clog 2 d) :
    SortedJoin.nodes u v m ≤ 10000000 * mass n d := by sorry

theorem scan_bound (hn : 2 ≤ n) (d : ℕ) :
    LabelRankScan.cost (Nat.clog 2 d) (Nat.clog 2 (n+1)) n ≤ 11000000 * mass n d := by sorry

theorem join_bound (hn : 2 ≤ n) (d : ℕ) (hu : u ≤ n) (hv : v ≤ n) (hm : 0 < u+v) :
    (u+v)*((Nat.clog 2 (n+1)+1)*2+2) +
      SortedJoin.nodes (Nat.clog 2 (n+1)) (Nat.clog 2 d) (u+v) +
      v*(2+Nat.clog 2 d*3) ≤ 11000000 * mass n d := by sorry

theorem cast_bound (hn : 2 ≤ n) (d : ℕ) :
    n*(7*Nat.clog 2 d+9) ≤ 32 * mass n d := by sorry

end FourierSchur.LabelRankCost

end
end

-- Label Rank Sorted
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The scan along a sorted word returns the exact zero-based ranks -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.LabelRank
open BitCircuit RoutingCircuit RoutingRecord StableRouting RestoreRouting LabelRankBits
open LabelRankScan (tally read unsort)
variable {n d : ℕ}

def data (x : Fin n → Fin d) : Data (Nat.clog 2 d) 0 n :=
  fun i => (letter (x i),0)

theorem data_cost (n d : ℕ) :
    From (fun x : Fin n → Fin d => x) data (n*2) := by sorry

theorem rank_first (x : Fin n → Fin d) (σ : Equiv.Perm (Fin n))
    (ho : ∀ i j, i ≤ j → x (σ i) ≤ x (σ j)) (i : Fin n) (hi : i.val = 0) :
    (rank x (σ i)).val = 0 := by sorry

theorem rank_next (x : Fin n → Fin d) (σ : Equiv.Perm (Fin n))
    (ho : ∀ i j, i ≤ j → x (σ i) ≤ x (σ j)) (i j : Fin n) (hi : i.val+1 = j.val) :
    (rank x (σ j)).val = (rank x (σ i)).val + if x (σ i) < x (σ j) then 1 else 0 := by sorry

theorem tally_rank (x : Fin n → Fin d) (σ : Equiv.Perm (Fin n))
    (hr : ∀ i : Fin n, read (data x) i.val = letter (x (σ i)))
    (ho : ∀ i j, i ≤ j → x (σ i) ≤ x (σ j)) (i : ℕ) (hi : i < n) :
    (tally (Nat.clog 2 (n+1)) (data x) i).toNat = (rank x (σ ⟨i,hi⟩)).val := by sorry

theorem rank_value (x : Fin n → Fin d) (i : Fin n) :
    toWord (unsort (Nat.clog 2 (n+1)) (data x) i) = rank x i := by sorry

def rankCost (n d : ℕ) := n*2 + LabelRankScan.cost (Nat.clog 2 d) (Nat.clog 2 (n+1)) n

theorem rank_cost (n d : ℕ) :
    From (fun x : Fin n → Fin d => x) rank (rankCost n d) := by sorry

end FourierSchur.LabelRank

end
end

-- Pulse Sparse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Appendix H.1. Canonical sparse mode registers

A mode word may encode a whole tuple of auxiliary labels. Its all-zero value
denotes vacuum. Addresses have exactly p bits. The extra high bit in a stored
key distinguishes a vacant row from the genuine address zero.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord
namespace FourierSchur.PulseSparse

abbrev Modes (p b : ℕ) := Word p → Word b
abbrev Requests (p K : ℕ) := Fin K → Option (Word p)
abbrev Row (p b : ℕ) := Word (p+1) × Word b
abbrev Table (p b m : ℕ) := Data (p+1) b m

variable {p b m K h : ℕ}

def key (a : Word p) : Word (p+1) := ⟨a.val,by
  rw [pow_succ]
  have := a.isLt
  omega⟩

def stop (p : ℕ) : Word (p+1) := ⟨2^p,by
  rw [pow_succ]
  have := Nat.two_pow_pos p
  omega⟩

def blank (p b : ℕ) : Row p b := (stop p,0)

theorem key_lt (a : Word p) : key a < stop p := by sorry

theorem key_inj : Function.Injective (key (p := p)) := by sorry

theorem key_mono : StrictMono (key (p := p)) := by sorry

def support (x : Modes p b) : Finset (Word p) := Finset.univ.filter fun a => x a ≠ 0

theorem mem_support (x : Modes p b) (a : Word p) : a ∈ support x ↔ x a ≠ 0 := by sorry

def occupied (q : Requests p K) : Finset (Word p) :=
  Finset.univ.filter fun a => ∃ i, q i = some a

theorem mem_occupied (q : Requests p K) (a : Word p) :
    a ∈ occupied q ↔ ∃ i, q i = some a := by sorry

theorem occupied_le (q : Requests p K) : (occupied q).card ≤ K := by sorry

def domain (x : Modes p b) (q : Requests p K) := support x ∪ occupied q

theorem domain_le (x : Modes p b) (q : Requests p K) :
    (domain x q).card ≤ (support x).card + K := by sorry

theorem domain_same (x y : Modes p b) (q : Requests p K)
    (ha : ∀ a, a ∉ occupied q → x a = y a) : domain x q = domain y q := by sorry

theorem acquired (x y : Modes p b) (q : Requests p K)
    (ha : ∀ a, a ∉ occupied q → x a = y a) : support y ⊆ domain x q := by sorry

/-- The canonical array is defined on the entire input type, including
truncation when the domain is too large. Only full arrays are used in Rep. -/
def rows (m : ℕ) (x : Modes p b) (S : Finset (Word p)) (i : Fin m) : Row p b :=
  if hi : i.val < S.card then
    let a := S.orderEmbOfFin rfl ⟨i.val,hi⟩
    (key a, x a)
  else blank p b

structure Rep (x : Modes p b) (S : Finset (Word p)) (t : Table p b m) : Prop where
  sorted : Monotone (fun i => (t i).1)
  sound : ∀ i, t i = blank p b ∨ ∃ a ∈ S, t i = (key a, x a)
  hit : ∀ a ∈ S, ∃ i, t i = (key a, x a)
  unique : ∀ i j a, (t i).1 = key a → (t j).1 = key a → i = j

theorem rows_rep (m : ℕ) (x : Modes p b) (S : Finset (Word p)) (hs : S.card ≤ m) :
    Rep x S (rows m x S) := by sorry

variable {x : Modes p b} {S : Finset (Word p)} {t u : Table p b m}

theorem Rep.key_le (ht : Rep x S t) (i : Fin m) : (t i).1 ≤ stop p := by sorry

theorem Rep.value (ht : Rep x S t) (i : Fin m) (a : Word p) (h : (t i).1 = key a) :
    a ∈ S ∧ (t i).2 = x a := by sorry

theorem Rep.key_order (ht : Rep x S t) (hu : Rep x S u) (i : Fin m)
    (he : ∀ j, j < i → t j = u j) : (u i).1 ≤ (t i).1 := by sorry

theorem Rep.ext (ht : Rep x S t) (hu : Rep x S u) : t = u := by sorry

end FourierSchur.PulseSparse

end
end

-- Rect Mark
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix D.3. Batched marking of a rectangular array

A key consists of a validity flag, a column and a row. Every request
has a true validity flag. The match bit of the sorted join therefore
ignores all addresses beyond the occupied prefix. Multiple occurrences
and repeated requests are allowed. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.RectMark
open BitCircuit RoutingCircuit RoutingRecord SparseLookup
variable {X A B : Type} [Encoding A] [Encoding B] {w N : ℕ}

/-- The same wires read as an integer key. -/
def digits (w : ℕ) : Word w ≃ Model.Bits w :=
  Equiv.ofBijective (fun v i => code v (Fin.cast (SortedJoin.width_word w).symm i))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro v u h
      apply Encoding.inj
      funext i
      exact congrFun h (Fin.cast (SortedJoin.width_word w) i),
      by simp [Model.Bits,Word]⟩)

def addr (b : B) : Word (width B) := (digits (width B)).symm (code b)

theorem addr_inj : Function.Injective (addr (B:=B)) := by sorry

theorem addr_cost (B : Type) [Encoding B] : HasCost (addr (B:=B)) 0 := by sorry

def found (d q : Arr w N) (i : Fin N) : Bool :=
  (SortedJoin.answer (merged (fun j => (d j,d j)) q) (Fin.natAdd N i)).1

theorem found_iff (d q : Arr w N) (i : Fin N) :
    found d q i = true ↔ ∃ j, d j = q i := by sorry

theorem found_cost {u : X → A} {d q : X → Arr w N} (hn : 0 < N)
    (hs : N+N ≤ 8*2^w) (hd : From u d 0) (hq : From u q 0) :
    From u (fun x => found (d x) (q x)) ((N+N)*rate w) := by sorry

abbrev Key (N : ℕ) := Bool × Fin (N+1) × Fin (N+1)

def budget (N : ℕ) : ℕ :=
  N*(2+(4*Nat.clog 2 (N+1)+5)) + 2 + (N+N)*rate (width (Key N))

theorem mark_cost (hN : 2 ≤ N) {a : X → A} {k : X → Fin (N+1)}
    {c r : X → Fin N → Fin (N+1)} (hk : From a k 0) (hc : From a c 0) (hr : From a r 0)
    (q : Fin N → Fin (N+1) × Fin (N+1)) :
    From a (fun x i => decide (∃ j : Fin N, j.val < (k x).val ∧
      (c x j,r x j) = q i)) (budget N) := by sorry

theorem budget_bound : ∃ C : ℕ, ∀ N, 2 ≤ N →
    budget N ≤ C*N*(Nat.clog 2 (N+1)+1)^3 := by sorry

end FourierSchur.RectMark

end
end

-- Small Valid Lookup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma A.7. Deterministic lookup with missing and repeated keys -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallValid
open BitCircuit RoutingCircuit RoutingRecord SparseLookup

variable {m n w : ℕ}

def fetch (d : Table w m) (q : Arr w n) (i : Fin n) : Bool × Word w :=
  let r := SortedJoin.answer (merged d q) (Fin.natAdd m i)
  (r.1,r.2.2.2)

theorem fetch_spec (d : Table w m) (q : Arr w n) (i : Fin n) :
    ((fetch d q i).1 = false ∧ ∀ j, (d j).1 ≠ q i) ∨
    ∃ j : Fin m, (d j).1 = q i ∧ (∀ r, (d r).1 = q i → r ≤ j) ∧
      fetch d q i = (true,(d j).2) := by sorry

theorem fetch_hit (d : Table w m) (q : Arr w n) (i : Fin n) :
    (fetch d q i).1 = true ↔ ∃ j, (d j).1 = q i := by sorry

theorem fetch_eq {d : Table w m} {q r : Arr w n} {i j : Fin n}
    (he : q i = r j) (hh : (fetch d q i).1 = true) :
    fetch d q i = fetch d r j := by sorry

theorem fetch_cost (w m n : ℕ) (hn : 0 < n) (hs : m+n ≤ 8*2^w) :
    HasCost (fun z : Table w m × Arr w n => fetch z.1 z.2) ((m+n)*rate w) := by sorry

end FourierSchur.SmallValid

end
end

-- Sparse Forward
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 4.3. Circuits for products of Fisher–Yates swaps

A complete sparse table uses two entries per source address, including
repeated destinations. Concatenated address lists and swap destinations
come from fixed wires. The two child products act by two batched lookups.
-/
set_option autoImplicit false
noncomputable section
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingRecord
open FourierSchur.Fisher FourierSchur.SparseLookup
namespace FourierSchur.SparseForward

variable {X A : Type} [Encoding A] {u : X → A} {w d l k : ℕ}

theorem zip {a b : X → Arr w k} (ha : From u a 0) (hb : From u b 0) :
    From u (fun x i => (a x i,b x i)) 0 := by sorry

theorem first {a : X → Table w k} (ha : From u a 0) :
    From u (fun x i => (a x i).1) 0 := by sorry

theorem second {a : X → Table w k} (ha : From u a 0) :
    From u (fun x i => (a x i).2) 0 := by sorry

theorem const (u : X → A) (l d w : ℕ) :
    From u (fun _ (i : Fin (2^d)) => addr w (l+i.val)) 2 := by sorry

theorem keys_cost (t : X → Word w → Word w) (l d : ℕ) :
    From t (fun x => keys (t x) l d) 2 := by sorry

theorem swap_table (t : X → Word w → Word w) (l : ℕ) :
    From t (fun x => table (t x) l 0) 2 := by sorry

theorem act (t : X → Word w → Word w) (l d : ℕ) (q : X → Arr w k)
    (hs : (2^d+2^d)+k ≤ 8*2^w) (hd : From u (fun x => table (t x) l d) 0)
    (hq : From u q 0) :
    From u (fun x i => block (t x) l (2^d) (q x i)) (((2^d+2^d)+k)*rate w) := by sorry

def charge (w d : ℕ) := 8*2^d*(d+1)*rate w

theorem merge_bound (w d : ℕ) :
    (charge w d + charge w d + 2) +
      (((2^d+2^d)+(2^(d+1)+2^(d+1)))*rate w) +
      (((2^d+2^d)+(2^(d+1)+2^(d+1)))*rate w) ≤ charge w (d+1) := by sorry

theorem uncharged {B C : Type} [Encoding B] [Encoding C] {v : X → B} {z : X → C}
    {s : ℕ} (h : From u v 0) (g : From u z s) :
    From u (fun x => (v x,z x)) s := by sorry

theorem tail {B C : Type} [Encoding B] [Encoding C] {v : X → B} {z : X → C}
    {s : ℕ} (h : From u v s) (g : From v z 0) :
    From u z s := by sorry

theorem head {B C : Type} [Encoding B] [Encoding C] {v : X → B} {z : X → C}
    {s : ℕ} (h : From u v 0) (g : From v z s) :
    From u z s := by sorry

theorem table_cost (t : X → Word w → Word w) (l d : ℕ) (hd : d ≤ w) :
    From t (fun x => table (t x) l d) (charge w d) := by sorry

theorem forward {w : ℕ} (t : X → Word w → Word w) :
    From t (fun x i => block (t x) 0 (2^w) i) (charge w w) := by sorry

end FourierSchur.SparseForward

end
end

-- Tensor Pair Wire Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. Width and costs for a paired row and letter stream -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.TensorPairWire
open BitCircuit RoutingCircuit
open GateBounds (bits)
variable {l a : ℕ}

abbrev Letters (l a : ℕ) := (Fin l → Fin (a+1)) × (Fin l → Fin a)
abbrev Joined (l a : ℕ) := Fin l → Fin ((a+1)*a)
def span (a : ℕ) := bits (a+1)+bits a

theorem fits (a : ℕ) : (a+1)*a ≤ 2^span a := by sorry

theorem joined_width (a : ℕ) : width (Fin ((a+1)*a)) ≤ span a := by sorry

theorem table_size (hl : l ≤ a^2) : (a+1)*a+l ≤ 8*2^span a := by sorry

theorem span_le (a : ℕ) : span a+1 ≤ 2*(bits a+1) := by sorry

theorem bill (ha : 2 ≤ a) (hl : l ≤ a^2) :
    192*((2 + l*(span a*2) + ((a+1)*a+l)*SparseLookup.rate (span a)) +
      (2 + l*(span a*2) + ((a+1)*a+l)*SparseLookup.rate (span a))) +
      3*(width (Letters l a)+width (Joined l a)) ≤
      1000000000000 * a^2 * (bits a+1)^3 := by sorry

end FourierSchur.TensorPairWire

end
end

-- Refine Match Columns
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2. The two physical columns preserve changes in the key amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped InnerProductSpace Classical
namespace FourierSchur.RefineMatch
open RefineCode Tableaux Finset RefineKeys Model BitCircuit NandCompiler
variable {n d h : ℕ}

theorem ket_sep {A : Type} [Encoding A] {x y : A} (hxy : x ≠ y) :
    ⟪ket (code x),ket (code y)⟫_ℂ = 0 := by sorry

theorem sum_diff {ι A : Type} [Fintype ι] [Encoding A] (x : ι → A)
    (hx : Function.Injective x) (f g : ι → ℂ) :
    ‖(∑ i, f i • ket (code (x i))) - (∑ i, g i • ket (code (x i)))‖ ^ 2 =
      ∑ i, ‖f i - g i‖^2 := by sorry

def byKeys (l : Label n d) (f : Keys n h → ℂ) :=
  ∑ K, f K • ket (code (sorted l K))

def byRef (l : Label n d) (g : Keys n h → ℂ) :=
  ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2).coeff T:ℂ) •
    ∑ K, g K • ket (code (data l,K,tab T))

theorem byKeys_diff (l : Label n d) (f g : Keys n h → ℂ) :
    ‖byKeys l f - byKeys l g‖^2 = ∑ K, ‖f K - g K‖^2 := by sorry

theorem byRef_expand (l : Label n d) (g : Keys n h → ℂ) :
    byRef l g = ∑ p : SYT l.1 × Keys n h,
      (((Canonical.vectors l.1 l.2).coeff p.1:ℂ) * g p.2) • ket (code (data l,p.2,tab p.1)) := by sorry

theorem byRef_diff (l : Label n d) (f g : Keys n h → ℂ) :
    ‖byRef l f - byRef l g‖^2 = ∑ K, ‖f K - g K‖^2 := by sorry

theorem label_sep {l r : Label n d} (he : l ≠ r) (p q : Keys n h × Tab n) :
    ⟪ket (code (data l,p)),ket (code (data r,q))⟫_ℂ = 0 := by sorry

theorem columns_sep {l r : Label n d} (he : l ≠ r) (f g u v : Keys n h → ℂ) :
    ⟪byKeys l f - byRef l g,byKeys r u - byRef r v⟫_ℂ = 0 := by sorry

end FourierSchur.RefineMatch

end
end

-- Uniform Digit Clean
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform digits directly from the bound
This circuit starts with only the retained upper bound. A reversible suffix OR
computes its width flags. The inverse suffix OR clears the flags on every
ideal output, so the error bound includes all work registers. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.UniformDigitClean
open Model NandCompiler UniformDigitCore UniformDigitPhase UniformDigit
open RoutingRecord (Word)
open Fisher (widthFlag)
variable {n w m : ℕ}

theorem xor_or (i j k : Fin n) (hi : i ≠ k) (hj : j ≠ k) :
    ∃ c : Circuit n, c.length ≤ 7 ∧ ∀ s : Bits n,
      run c (ket s) = ket (Function.update s k (s k ^^ (s i || s j))) := by sorry

theorem set_left (x : Bits n) (y : Bits m) (i : Fin n) (v : Bool) :
    Function.update (join x y) (left n m i) v = join (Function.update x i v) y := by sorry

theorem set_right (x : Bits n) (y : Bits m) (i : Fin m) (v : Bool) :
    Function.update (join x y) (right n m i) v = join x (Function.update y i v) := by sorry

def F (w m : ℕ) := left (w+w+w) m ∘ left (w+w) w ∘ right w w

theorem apart (i j : Fin w) : X w m i ≠ F w m j := by sorry

theorem finj : Function.Injective (F w m) := by sorry

def suffix (k : ℕ) (x : Word w) : Bits w :=
  fun j => if k ≤ j.val then widthFlag x j else false

theorem extend (x : Word w) (i : Fin w) :
    Function.update (suffix (i.val+1) x) i (widthFlag x i) = suffix i.val x := by sorry

theorem bit_width (x : Word w) (i : Fin w) (h : x.val < 2^(i.val+1)) :
    bits x i = widthFlag x i := by sorry

def prior (m : ℕ) (i : Fin w) : Fin (size w m) :=
  if h : i.val+1 < w then F w m ⟨i.val+1,h⟩ else X w m i

theorem prior_ne (i : Fin w) : prior m i ≠ F w m i := by sorry

theorem prior_read (x y : Word w) (t : Bits m) (i : Fin w) :
    (bits x i || key x (suffix (i.val+1) x) y t (prior m i)) = widthFlag x i := by sorry

theorem write_one (m : ℕ) (i : Fin w) :
    ∃ c : Circuit (size w m), c.length ≤ 7 ∧ ∀ (x y : Word w) (t : Bits m),
      run c (ket (key x (suffix (i.val+1) x) y t)) = ket (key x (suffix i.val x) y t) := by sorry

theorem build (w m l k : ℕ) (h : k+l = w) :
    ∃ c : Circuit (size w m), c.length ≤ 7*l ∧ ∀ (x y : Word w) (t : Bits m),
      run c (ket (key x (zeros w) y t)) = ket (key x (suffix k x) y t) := by sorry

theorem width (w m : ℕ) :
    ∃ c : Circuit (size w m), c.length ≤ 7*w ∧ ∀ (x y : Word w) (t : Bits m),
      run c (ket (key x (zeros w) y t)) = ket (key x (widthFlag x) y t) := by sorry

def init (x : Word w) (m : ℕ) : Space (size w m) := ket (key x (zeros w) 0 (zeros m))

def target (x : Word w) (m : ℕ) : Space (size w m) :=
  (Real.sqrt ((x.val:ℝ)+1) : ℂ)⁻¹ • ∑ y ∈ Finset.Iic x, ket (key x (zeros w) y (zeros m))

theorem clean (w b : ℕ) (hw : 0 < w) :
    ∃ c : Circuit (size w (steps b)), c.length ≤ cost w b + 14*w ∧
      ∀ α : Word w → ℂ,
        ‖run c (∑ x, α x • init x (steps b)) - (∑ x, α x • target x (steps b))‖ ≤
          ((2:ℝ)^b)⁻¹ ^ 8 * ‖WithLp.toLp 2 α‖ := by sorry

end FourierSchur.UniformDigitClean

end
end

-- Uniform Digit Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.UniformDigitError
open scoped InnerProductSpace

/-- Diagonal overlaps give dimension-independent error on coherent inputs. -/
theorem coherent {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    (A B : I → Model.Space n) (ρ : I → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hA : ∀ i j, ⟪A i,A j⟫_ℂ = if i=j then 1 else 0)
    (hB : ∀ i j, ⟪B i,B j⟫_ℂ = if i=j then 1 else 0)
    (hAB : ∀ i j, ⟪B i,A j⟫_ℂ = if i=j then (ρ i : ℂ) else 0)
    (hρ : ∀ i, 1 - δ^2/2 ≤ ρ i) (β : I → ℂ) :
    ‖(∑ i, β i • A i) - (∑ i, β i • B i)‖ ≤ δ * ‖WithLp.toLp 2 β‖ := by sorry

end FourierSchur.UniformDigitError

end
end

-- Design SK Dense
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Generated subgroup density in the matrix operator norm -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.DesignSK
open Model DenseLibrary
open scoped Matrix.Norms.L2Operator

abbrev Four := GroupU (Bits 2)

variable {I : Type*} (S : I → UnitaryOn 2)

def generated : Subgroup Four := Subgroup.closure (Set.range ((gateEquiv 2).symm ∘ S))

theorem realize (hc : closed S) {U : Four} (hu : U ∈ generated S) :
    ∃ w, value S w = gateEquiv 2 U := by sorry

theorem member (w : List I) : (gateEquiv 2).symm (value S w) ∈ generated S := by sorry

theorem distance (U V : Four) :
    dist U V = ‖difference (gateEquiv 2 U) (gateEquiv 2 V)‖ := by sorry

theorem dense_iff (hc : closed S) :
    dense S ↔ ∀ U : Four, special (gateEquiv 2 U) → U ∈ (generated S).topologicalClosure := by sorry

end FourierSchur.DesignSK

end
end

-- Design SK Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Solovay–Kitaev refinement with a fixed wire order

The alphabet acts on one specific ordered pair. Each correction below
uses products and inverses of these words. No wire permutation is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.DesignSK
open Model SpecialLibrary

variable {I : Type*} (S : I → UnitaryOn 2) {δ : ℝ} {k : ℕ}

theorem compile_pair (hc : closed S) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : Budget S (δ^2) k) (p : UnitaryOn 2 × UnitaryOn 2) (hp : SKDecompose.Good δ p) :
    ∃ w : List I, w.length ≤ 4*k ∧ Near (value S w) (SKDecompose.comm p) (20*δ^3) := by sorry

theorem compile_list (hc : closed S) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : Budget S (δ^2) k) (ps : List (UnitaryOn 2 × UnitaryOn 2))
    (hps : ∀ p ∈ ps, SKDecompose.Good δ p) :
    ∃ w : List I, w.length ≤ ps.length*(4*k) ∧
      Near (value S w) (SKDecompose.run ps) (ps.length*(20*δ^3)) := by sorry

theorem residual_special {V U : UnitaryOn 2} (hv : special V) (hu : special U) :
    special (V.symm.trans U) := by sorry

theorem upgrade (hs : ∀ i, special (S i)) (hc : closed S)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (h : Budget S (δ^2) k) :
    Budget S (360*δ^3) (13*k) := by sorry

def scale (n : ℕ) : ℝ := 1/4000 * (1/2)^n

theorem scale_pos (n : ℕ) : 0 < scale n := by sorry

theorem scale_small (n : ℕ) : scale n ≤ 1/4000 := by sorry

theorem refine_scale (n : ℕ) : 360 * scale n ^ 3 ≤ scale (n+1) ^ 2 := by sorry

theorem iterate (hs : ∀ i, special (S i)) (hc : closed S) (h : Budget S (scale 0 ^ 2) k)
    (n : ℕ) : Budget S (scale n ^ 2) (13^n*k) := by sorry

end FourierSchur.DesignSK

end
end

-- SK Scales
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Local dictionaries for finite synthesis

A level k table need only cover a ball of radius 2^(-k) about the identity.
Three lookups near half the scale furnish the commutator factors.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKScales
open Model Library SpecialLibrary

def r (k : ℕ) : ℝ := (2^k : ℝ)⁻¹
theorem pos (k : ℕ) : 0 < r k := by sorry

theorem anti {a b : ℕ} (h : a ≤ b) : r b ≤ r a := by sorry

theorem small (k : ℕ) : r k ≤ 1 := by sorry

theorem shift (a b : ℕ) : r (a+b) = r a / 2^b := by sorry

theorem coarser (k : ℕ) (hk : 2 ≤ k) : r (k-2) = 4 * r k := by sorry

theorem halved (k : ℕ) : r k ≤ r (k/2)^2 ∧ r (k/2)^2 ≤ 2 * r k := by sorry

theorem accumulated {k : ℕ} (hk : 100 ≤ k) :
    (8 * (2 * (r (k/2) / 2^46) * (2 * (4*r (k/2)) + r (k/2)/2^46))) +
    8 * (100 * r (k/2)^3) ≤ r k / 2^32 := by sorry

end FourierSchur.SKScales

end
end

-- Synthesis Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Phase-sensitive synthesis at arbitrary real error, with natural logarithms.
The three extra units in the inverse-accuracy request also handle the upper
end of the error interval. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SynthesisCost
open Library Model SolovayKitaev

theorem precision {T : ℕ} {ε : ℝ} (hT : 0 < T) (he : 0 < ε) (hf : ε < 1/2) :
    ∃ r : ℕ, 1 / ((r:ℝ)+3) ≤ ε ∧
      (1 + (Nat.log 2 (T * (r+3)):ℝ)) ≤ (4 / Real.log 2) * Real.log (T / ε) := by sorry

theorem arbitrary_error {G : Alphabet} (hc : Closed G) (hu : Universal G) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (C : Circuit n) (ε : ℝ), 0 < ε → ε < 1/2 →
      ∃ D : Circuit (n+1), Allowed G D ∧ C.length ≤ D.length ∧
        (D.length:ℝ) ≤ K * C.length * Real.log ((C.length:ℝ) / ε)^11 ∧
        Implements D (clean n 1) ((clean n 1).comp (run C).toLinearIsometry) ε := by sorry

end FourierSchur.SynthesisCost

end
end

-- TM Letter Check
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A fixed symbol string can be recognized in one left-to-right scan.
The successful branch emits exactly one true bit. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMLetter
open Computability Model.Generation EffectiveLibraryScan EffectiveLibraryTime

def emptyReader : Reader Bool where
  initial := true
  next _ _ := false
  emit _ _ := []
  finish b := [.bit b]

theorem emptyReader_false (x : Tape) :
    scan emptyReader false x = [.bit false] := by sorry

variable {S : Type}

def matchHead (c : Γ') (R : Reader S) : Reader (Option (Option S)) where
  initial := none
  next s a := match s with
    | none => if a = c then some (some R.initial) else some none
    | some none => some none
    | some (some u) => some (some (R.next u a))
  emit s a := match s with
    | some (some u) => R.emit u a
    | _ => []
  finish s := match s with
    | some (some u) => R.finish u
    | _ => [.bit false]

theorem matchHead_dead (c : Γ') (R : Reader S) (x : Tape) :
    scan (matchHead c R) (some none) x = [.bit false] := by sorry

theorem matchHead_live (c : Γ') (R : Reader S) (u : S) (x : Tape) :
    scan (matchHead c R) (some (some u)) x = scan R u x := by sorry

theorem matchHead_read (c : Γ') (R : Reader S) (a : Γ') (xs : Tape) :
    read (matchHead c R) (a :: xs) = if a = c then read R xs else [.bit false] := by sorry

theorem reader_exists (t : Tape) :
    ∃ (S : Type) (_ : Finite S) (R : Reader S), ∀ x, read R x = [.bit (decide (x = t))] := by sorry

theorem poly_test (t : Tape) : Poly (fun x => [.bit (decide (x = t))]) := by sorry

end FourierSchur.TMLetter

end
end

-- Phase Log Coherent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 6.4 with variable word lengths and coherent control

The control label can include a length, a precision-preserving copy of
the parameter, and an arbitrary finite reference label. The sum-of-squares
estimate is on their orthogonal direct sum.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.PhaseLogCoherent
open HeckeEncoding PhaseLogHecke PhaseLogComplete PhaseLogCalls PhaseLogResult
open PhaseLogRetained Transport Matrix Set

def Wref (k d : ℕ) (a : ℝ) := atParameter (HeckeCharacter.realization k d) a

/-- The squared estimate in 6.4 is an operator norm guarantee, with no
    input-size loss even on the full labelled subspace. -/
theorem op_error {k d : ℕ} {T : HeckeTensor.Realization k d}
    {H : Matrix (Register k d) (Register k d) ℂ} {h ε : ℝ}
    (hε : 0 ≤ ε) (he : Accurate T H h ε) :
    ‖(Matrix.toEuclideanLin (H * atParameter T 0 - atParameter T h)).toContinuousLinearMap‖ ≤ ε := by sorry

theorem coherent {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C) (r : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ p : ℕ, Odd p ∧ (p:ℝ) ≤ B*L ∧ ∀ K : ℝ, 2 ≤ K → K ≤ Real.exp (C*L) →
        ∃ n : ℕ, ∀ (Γ : Type) [Fintype Γ] (k d : Γ → ℕ) (h : Γ → ℝ)
          (S : ∀ j : Γ, ℂ → Matrix (Register (k j) (d j)) (Register (k j) (d j)) ℂ),
          (∀ j, h j ∈ Icc (-1:ℝ) 0) →
          (∀ j, DifferentiableOn ℂ (S j) (Ω K)) →
          (∀ j, ∀ z ∈ Ω K, ‖S j z‖ ≤ Real.exp (C*K^r)) →
          (∀ j, ∀ a ∈ Icc (-1:ℝ) 0, (S j a)ᴴ * S j a = 1) →
          (∀ j, S j 0 = 1) →
          (∀ j, CarriesLines (HeckeCharacter.realization (k j) (d j)) (S j)) →
          (∀ j, program n p (h j) = (program n p (-1)).map (scale (-(h j))) ∧
            Inside (h j) (program n p (h j)) ∧
            ((program n p (h j)).length : ℝ) ≤ B*L^2) ∧
          ∀ x : ∀ j, Labels (k j) (d j) → ℂ,
            (∑ j, ∑ i, ‖(applied (S j) n p (h j) *ᵥ (Wref (k j) (d j) 0 *ᵥ x j) -
              Wref (k j) (d j) (h j) *ᵥ x j) i‖ ^ 2) ≤
              Real.exp (-A*L)^2 * ∑ j, ∑ a, ‖x j a‖^2 := by sorry

end FourierSchur.PhaseLogCoherent

end
end

-- Phase Log Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Explicit linear degree and depth for Lemma 6.4

Both integers can be chosen from A, C, r and L alone. The first
parameter interval is strictly shorter than 1/(32K), including when
32K itself is a power of two. All further intervals double.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.PhaseLogOrder
open PhaseLogCalls PhaseLogComplete PhaseLogHecke PhaseLogLine PhaseLogOperator
open PhaseLogResult PhaseLogRetained Transport Matrix Set

def depth (C L : ℝ) := ⌈(6 + 2*C)*L⌉₊

def budget (C : ℝ) (r : ℕ) := 10 + 3*C + r*C

def factor (A C : ℝ) (r : ℕ) := 5*(A + 2*budget C r + 100)

def degree (A C : ℝ) (r : ℕ) (L : ℝ) := 2*⌈factor A C r * L⌉₊ + 1

variable {A C K L h : ℝ} {r : ℕ}

theorem depth_bound (hc : 0 ≤ C) (hl : 1 ≤ L) (r : ℕ) :
    ((depth C L + 1 : ℕ) : ℝ) ≤ budget C r * L := by sorry

theorem depth_strict (hl : 1 ≤ L) (hk : 2 ≤ K) (hk' : K ≤ Real.exp (C*L)) :
    32*K < (2:ℝ)^(depth C L) := by sorry

theorem degree_bound (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 1 ≤ L) (r : ℕ) :
    Odd (degree A C r L) ∧ L ≤ degree A C r L ∧
      (degree A C r L:ℝ) ≤ (2 * factor A C r + 3)*L := by sorry

theorem queries_bound (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 1 ≤ L) (r : ℕ) (h : ℝ) :
    ((program (depth C L) (degree A C r L) h).length : ℝ) ≤
      (2 * budget C r * (2 * factor A C r + 3) + 1)*L^2 := by sorry

theorem accurate {k d : ℕ} {T : HeckeTensor.Realization k d}
    {S : ℂ → Matrix (Register k d) (Register k d) ℂ}
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 1 ≤ L) (hk : 2 ≤ K) (hk' : K ≤ Real.exp (C*L))
    (hh : h ∈ Icc (-1:ℝ) 0)
    (hs : DifferentiableOn ℂ S (Ω K)) (hb : ∀ z ∈ Ω K, ‖S z‖ ≤ Real.exp (C*K^r))
    (hu : ∀ a ∈ Icc (-1:ℝ) 0, (S a)ᴴ * S a = 1) (hz : S 0 = 1) (hg : CarriesLines T S) :
    Accurate T (applied S (depth C L) (degree A C r L) h) h (Real.exp (-A*L)) := by sorry

theorem first_piece (hl : 1 ≤ L) (hk : 2 ≤ K) (hk' : K ≤ Real.exp (C*L))
    (hh : h ∈ Icc (-1:ℝ) 0) : |PhaseTaylorSchedule.cuts h (depth C L) 1| < 1/(32*K) := by sorry

end FourierSchur.PhaseLogOrder

end
end

-- Phase Log Jucys
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The paired Jucys–Murphy observables in Lemma 6.3

Prefix generators on either physical word generate every Jucys–Murphy
observable inside that prefix. The right action uses the transpose in
the tensor matrix because paired vectorization uses row, column order.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Kronecker
namespace FourierSchur.PhaseLogJucys
open HeckeEncoding HeckeTensor PhaseLogHecke PhaseLogImage PhaseLogRigidity Matrix
open YoungIrrep (colVal)

variable {k d : ℕ} {s : Tableaux.Shape k} {t : ℝ}

def side (b : Bool) (X : Mat k d) := if b then right X else left X

theorem side_step (b : Bool) (A B : Mat k d) :
    side b (A * B * A + A) = side b A * side b B * side b A + side b A := by sorry

theorem side_star (b : Bool) (A : Mat k d) (ha : Aᴴ = A) : (side b A)ᴴ = side b A := by sorry

theorem side_zero (b : Bool) : side b (0 : Mat k d) = 0 := by sorry

def J (T : Realization k d) (b : Bool) (i : Fin k) (t : ℝ) :=
  side b (T.L t (HeckeUnits.D i t))

theorem J_star (T : Realization k d) (b : Bool) (i : Fin k) (ht : 0 < t) :
    (J T b i t)ᴴ = J T b i t := by sorry

theorem J_commute (T : Realization k d) (ht : 0 < t) (b : Bool) (n : ℕ)
    (R : Matrix (Register k d) (Register k d) ℂ)
    (hc : ∀ u : ℕ, u+1 < n → Commute R (side b (family t k d u))) :
    ∀ i : Fin k, i.val < n → Commute R (J T b i t) := by sorry

theorem mul_unit (P Q : Tableaux.SYT s) (i : Fin k) :
    HeckeUnits.D i t * unit P Q =
      (HeckeUnits.eigen t (colVal P i):ℂ) • unit P Q := by sorry

theorem unit_mul (P Q : Tableaux.SYT s) (i : Fin k) :
    unit P Q * HeckeUnits.D i t =
      (HeckeUnits.eigen t (colVal Q i):ℂ) • unit P Q := by sorry

def scalar (t : ℝ) (b : Bool) (i : Fin k) (x : Labels k d) : ℂ :=
  HeckeUnits.eigen t (colVal (tableau b x) i)

theorem column (T : Realization k d) (ht : 0 < t) (b : Bool) (i : Fin k) (x : Labels k d) :
    J T b i t *ᵥ (fun j => W T t (principal t d) j x) =
      scalar t b i x • (fun j => W T t (principal t d) j x) := by sorry

theorem intertwine (T : Realization k d) (ht : 0 < t) (b : Bool) (i : Fin k) :
    J T b i t * W T t (principal t d) = W T t (principal t d) * diagonal (scalar t b i) := by sorry

end FourierSchur.PhaseLogJucys

end
end

-- Rect Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section D.3. The positive diagonal on row words

In increasing order of the number of row inversions the highest-weight
matrix is triangular. An adjacent descent removes a single inversion.
The diagonal therefore multiplies by the positive off-diagonal Young
coefficient, starting with the sorted-word phase convention.
-/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.RectPhase
open Tableaux CanonicalGT HighestWeight SlotBlocks
open scoped Classical ComplexConjugate
variable {k d : ℕ} {r : Shape k}

def rowWord (hr : height r ≤ d) (T : SYT r) : Word k d :=
  (highest r hr).val ∘ T.val.symm

def inversions (T : SYT r) : Finset (Cell r × Cell r) :=
  Finset.univ.filter fun p => T.val p.1 < T.val p.2 ∧ row p.2 < row p.1

def inv (T : SYT r) : ℕ := (inversions T).card

theorem mem_inv (P : SYT r) (p : Cell r × Cell r) :
    p ∈ inversions P ↔ P.val p.1 < P.val p.2 ∧ row p.2 < row p.1 := by sorry

theorem swap_le (P Q : SYT r) {i j : Fin k} (h : i.val + 1 = j.val)
    (he : Q.val = P.val.trans (Equiv.swap i j)) : inv P ≤ inv Q + 1 := by sorry

theorem generator_le (P Q : SYT r) {i j : Fin k} (h : i.val + 1 = j.val)
    (he : generator r i j Q P ≠ 0) : inv P ≤ inv Q + 1 := by sorry

theorem swap_lt (T U : SYT r) {i j : Fin k} (h : i.val + 1 = j.val)
    (hd : row (T.val.symm j) < row (T.val.symm i))
    (he : U.val = T.val.trans (Equiv.swap i j)) : inv U < inv T := by sorry

theorem descent {x : Word k d} (hx : ¬ Monotone x) :
    ∃ i j : Fin k, i.val + 1 = j.val ∧ x j < x i := by sorry

theorem step (hr : height r ≤ d) (T : SYT r) (hx : ¬ Monotone (rowWord hr T)) :
    ∃ (U : SYT r) (i j : Fin k), i.val+1 = j.val ∧ U.val = T.val.trans (Equiv.swap i j) ∧
      inv U < inv T := by sorry

theorem amp_adjacent (hr : height r ≤ d) (T U P : SYT r) {i j : Fin k}
    (h : i.val + 1 = j.val) (he : U.val = T.val.trans (Equiv.swap i j)) :
    amplitude (highest r hr) P (rowWord hr T) =
      ∑ Q, amplitude (highest r hr) Q (rowWord hr U) * generator r i j Q P := by sorry

theorem sorted_row (hr : height r ≤ d) (T : SYT r) (hx : Monotone (rowWord hr T)) :
    rowWord hr T = letters (highest r hr) := by sorry

theorem no_inversions (hr : height r ≤ d) (P : SYT r) (h : Monotone (rowWord hr P)) :
    inv P = 0 := by sorry

theorem sorting_induction (hr : height r ≤ d) (T : SYT r) :
    (∀ P : SYT r, amplitude (highest r hr) P (rowWord hr T) ≠ 0 → inv P ≤ inv T) ∧
      0 < amplitude (highest r hr) T (rowWord hr T) := by sorry

theorem basis_amplitude (G : SSYT r d) (T : SYT r) (x : Word k d) :
    Canonical.basis ⟨r,G,T⟩ x = (amplitude G T x : ℂ) := by sorry

theorem phase_pos (hr : height r ≤ d) (T : SYT r) :
    ∃ a : ℝ, 0 < a ∧ Canonical.basis ⟨r,highest r hr,T⟩ (rowWord hr T) = (a:ℂ) := by sorry

theorem off (hr : height r ≤ d) (T : SYT r) (G : SSYT r d) (hG : G ≠ highest r hr) :
    Canonical.basis ⟨r,G,T⟩ (rowWord hr T) = 0 := by sorry

end FourierSchur.RectPhase

end
end

-- Half Params
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.3. Parameters of one halving call -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HalfParams

def shift (B j : ℕ) (L : ℝ) : ℝ := -4*(B:ℝ)*L^2/(2*j)

theorem power {L : ℝ} (hl : 4 ≤ L) : 12*L^7 ≤ L^10 := by sorry

theorem parameter {r v M L j : ℕ} (hL : 4 ≤ L) (hr : (L^5)^2 ≤ 4*r)
    (hv : v ≤ 3*r) (hm : M ≤ r*v) (hj : r ≤ j) :
    shift (L^5) j L ∈ Set.Icc (-1:ℝ) 0 ∧
    Real.exp (-Real.pi*shift (L^5) j L) = InitDecay.parameter (L^5) j L ∧
    r ≤ 3*(2*j) ∧ v ≤ 3*(2*j) ∧ (3*(2*j):ℝ)*|shift (L^5) j L| ≤ (L:ℝ)^10 ∧
    M ≤ (3*(2*j))^2 := by sorry

theorem loss {A C L : ℝ} {M : ℕ} (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L)
    (hm : (M:ℝ) ≤ Real.exp (C*L)) :
    Real.sqrt (2 * (M * Real.exp (-2*Real.pi*L^2))) ≤ Real.exp (-A*L) := by sorry

theorem total {A C L : ℝ} {J : ℕ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hl : 16*(InitCapacity.factor A C+1) ≤ L) (hj : (J:ℝ) ≤ InitCapacity.factor A C * L) :
    Real.exp (-A*L)/2 + (J:ℝ)*(Real.exp (-(A+1)*L) + Real.exp (-(A+1)*L) +
      Real.exp (-(A+1)*L)) + Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.HalfParams

end
end

-- Small Corner Grow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.7. Matching the added content with the Young-graph branch -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.SmallCorner
open Tableaux SmallFourier
variable {k : ℕ} {μ : Shape k}

theorem extra_content (i : Up μ) : (content (extra i.property) : ℝ) = x i := by sorry

theorem grow_last (i : Up μ) (P : SYT μ) :
    (YoungIrrep.colVal (grow i.property P) (Fin.last k) : ℝ) = x i := by sorry

end FourierSchur.SmallCorner

end
end

-- Hecke Permutation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The permutation encoder in (5.1) with the canonical Young Fourier
transform, and the exact change of coordinates in (5.3) on its promised
domain. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckePermutation
open Tableaux HeckeEncoding HeckeFactor Matrix Orthogonality
open AlphabetMask (Pair)

variable {k d : ℕ} {t : ℝ}

def F (k : ℕ) : Matrix (FourierLabel k) (Perm k) ℂ :=
  qft (complexify (YoungForm.young k).rho)

theorem F_iso (k : ℕ) : (F k)ᴴ * F k = 1 ∧ F k * (F k)ᴴ = 1 := by sorry

def includeLabel (p : Labels k d) : FourierLabel k := ⟨p.1.val,p.2⟩

theorem include_injective : Function.Injective (includeLabel (k := k) (d := d)) := by sorry

def Q (k d : ℕ) : Matrix (Labels k d) (Perm k) ℂ :=
  (F k).submatrix includeLabel id

theorem Q_rows (k d : ℕ) : Q k d * (Q k d)ᴴ = 1 := by sorry

def V (k d : ℕ) : Matrix (Pair k d) (Perm k) ℂ := encode k d 1 * Q k d

theorem V_Fourier (k d : ℕ) : V k d * (Q k d)ᴴ = encode k d 1 := by sorry

theorem V_gram (k d : ℕ) : (V k d)ᴴ * V k d = (Q k d)ᴴ * Q k d := by sorry

def Supported (d : ℕ) (x : Perm k → ℂ) : Prop :=
  ∀ p : FourierLabel k, d < height p.1 → (F k *ᵥ x) p = 0

theorem V_isometry {x : Perm k → ℂ} (hx : Supported d x) :
    (V k d)ᴴ *ᵥ (V k d *ᵥ x) = x := by sorry

/-- Partial isometry implementing the prescribed basis change on the
entire image of the unit-deformation encoder. -/
def changeOfBasis (k d : ℕ) (t : ℝ) : Matrix (Pair k d) (Pair k d) ℂ :=
  encode k d t * (encode k d 1)ᴴ

theorem forward (k d : ℕ) (t : ℝ) :
    changeOfBasis k d t * encode k d 1 = encode k d t := by sorry

theorem backward (k d : ℕ) (ht : 0 < t) :
    (changeOfBasis k d t)ᴴ * encode k d t = encode k d 1 := by sorry

def coherent (M d : ℕ) (t : ℝ) :
    Matrix (Σ i : Fin (M+1), Pair i.val d) (Σ i : Fin (M+1), Labels i.val d) ℂ :=
  blockDiagonal' fun i : Fin (M+1) => encode i.val d t

theorem coherent_iso (M d : ℕ) (ht : 0 < t) :
    (coherent M d t)ᴴ * coherent M d t = 1 := by sorry

end FourierSchur.HeckePermutation

end
end
