import Reference.CircuitPrimitives.ShearGatesDigits
import Reference.MainResults.TransformDefinitions
import Reference.Arithmetic.FisherSampling
import Reference.CircuitPrimitives.TwistFlatChart
import Reference.ExteriorPowers.MomentEstimates
import Reference.RepresentationTheory.TableauTransposition
import Reference.Interactions.CommutatorIdentity
import Reference.Synthesis.PhaseObstruction
import Reference.RepresentationTheory.YoungClassification
import Reference.RepresentationTheory.ExteriorRepresentation
import Reference.CircuitPrimitives.CFourBlocks
import Reference.Foundations.MatrixMultiplication
import Reference.Foundations.CircuitModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

-- Dyadic Flag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! E.1. A signed complex dyadic as an exact initialized-block amplitude.
The retained data determines the phase predicate coherently. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.DyadicFlag
open Model NandCompiler ElementaryFixed
open BitCircuit (code Encoding)
open DyadicSign (R predicate)
open FlagFourier (state)
open scoped Classical DyadicSign

variable {n p u : ℕ}

abbrev ndata (p : ℕ) := (2*p+4)+(2*p+4)
abbrev ndigit (p : ℕ) := (p+1)+1

def encode (z : C p) : Bits (ndata p) := code z

def digit (r : R p) : Bits (ndigit p) := code r

theorem code_pair {A B : Type} [Encoding A] [Encoding B] (x : A) (y : B) :
    code (x,y) = join (code x) (code y) := by sorry

theorem digit_bijective (p : ℕ) : Function.Bijective (digit (p := p)) := by sorry

def digitEquiv (p : ℕ) := Equiv.ofBijective _ (digit_bijective p)

def signGate (i : Fin n) (b : Bool) (z : ℂ) (hz : ‖z‖ = 1) : Gate n :=
  BinaryQFT.localGate (BinaryQFT.oneWire i) (.inl rfl)
    (LinearIsometryEquiv.piLpCongrRight 2 (fun j : Bits 1 =>
      if j 0 = b then Control.scalar z hz else LinearIsometryEquiv.refl ℂ ℂ))

theorem sign_at (i : Fin n) (b : Bool) (z : ℂ) (hz : ‖z‖ = 1) (ψ : Space n) (x : Bits n) :
    (signGate i b z hz).act ψ x = (if x i = b then z else 1) * ψ x := by sorry

theorem sign_on (i : Fin n) (b : Bool) (z : ℂ) (hz : ‖z‖ = 1) (x : Bits n) :
    (signGate i b z hz).act (ket x) = (if x i = b then z else 1) • ket x := by sorry

abbrev total (p u : ℕ) := FlagFourier.width (ndata p) (ndigit p) u

def flagWire (p u : ℕ) : Fin (total p u) :=
  left (ndata p+ndigit p+1) u (right (ndata p+ndigit p) 1 0)

def selector (p u : ℕ) : Fin (total p u) :=
  left (ndata p+ndigit p+1) u
    (left (ndata p+ndigit p) 1 (right (ndata p) (ndigit p) (right (p+1) 1 0)))

def marks (p u : ℕ) : Circuit (total p u) :=
  [signGate (flagWire p u) false (-1) (by simp),
   signGate (selector p u) true Complex.I Complex.norm_I]

def marked (z : C p) (r : R p) (u : ℕ) :=
  state (encode z) (digit r) (fun _ => predicate (z,r)) (zeros u)

theorem mark_action (z : C p) (r : R p) (u : ℕ) :
    run (marks p u) (ket (marked z r u)) = DyadicSign.phase z r • ket (marked z r u) := by sorry

theorem compute (p : ℕ) :
    ∃ u, u ≤ 1600*(p+1) ∧ ∃ c : Circuit (total p u), c.length ≤ 19200*(p+1)+1 ∧
    ∀ (z : C p) (r : R p),
      run c (ket (state (encode z) (digit r) (zeros 1) (zeros u))) = ket (marked z r u) := by sorry

theorem oracle (p : ℕ) :
    ∃ u, u ≤ 1600*(p+1) ∧ ∃ c : Circuit (total p u), c.length ≤ 38400*(p+1)+4 ∧
    ∀ (z : C p) (r : R p),
      let s := state (encode z) (digit r) (zeros 1) (zeros u)
      run c (ket s) = DyadicSign.phase z r • ket s := by sorry

def scalePhase (z : C p) (j : Bits (ndigit p)) :=
  DyadicSign.phase z ((digitEquiv p).symm j)

theorem digit_sum (z : C p) (hz : ‖cv z‖ ≤ 1) :
    (∑ i, scalePhase z i) / (2:ℂ)^ndigit p = cv z / 2 := by sorry

theorem prepare (p : ℕ) :
    ∃ a : ℕ, a ≤ 1000000*(p+1)^3 ∧ ∃ c : Circuit ((2*p+4)+(2*p+4)+a),
      c.length ≤ 1000000*(p+1)^3 ∧
      ∀ (z : C p), ‖cv z‖ ≤ 1 → ∀ (y : Bits ((2*p+4)+(2*p+4))) (t : Bits a),
        (y ≠ encode z → run c (ket (join (encode z) (zeros a))) (join y t) = 0) ∧
        (y = encode z → t = zeros a →
          run c (ket (join (encode z) (zeros a))) (join y t) = cv z/2) := by sorry

end FourierSchur.DyadicFlag

end
end

-- Capacity Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Fixed Boolean circuitry for assigning the carriers to dyadic scales.
The input address map is only used in the specification of a packed input,
never as a wire selection operation. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.Capacity FourierSchur.StableRouting FourierSchur.RoutingRecord
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingNetwork
namespace FourierSchur.CapacityCircuit

variable {m b : ℕ}

def bits (m : ℕ) := Nat.clog 2 (2*m+1)

theorem word_width (b : ℕ) : width (Word b) = b := by sorry

theorem header_width (m : ℕ) : width (Header m) = 4*bits m := by sorry

theorem token_width (m b : ℕ) : width (Token m b) = 1+2*bits m+b := by sorry

theorem token_compare (m b : ℕ) :
    Compare (Token m b) (16*bits m + 4*b + 33) := by sorry

theorem lt_fixed (m t : ℕ) :
    HasCost (fun i : Index m => decide (i.val < t)) (4*bits m+7) := by sorry

theorem bin_cost (m u : ℕ) :
    HasCost (fun i : Index m => Primitives.inBin u i.val) (8*bits m+15) := by sorry

def position (d : Bool) (r : Carrier m b) := if d then r.1.2.2.2 else r.1.2.2.1

theorem position_cost (m b : ℕ) (d : Bool) :
    HasCost (fun r : Carrier m b => position d r) 0 := by sorry

theorem active_cost (m b u : ℕ) (d : Bool) :
    HasCost (fun r : Carrier m b => active u d r) (12*bits m+23) := by sorry

def price (m b : ℕ) := 24*bits m+3*b+55

theorem token_cost (m b u : ℕ) (d : Bool) :
    HasCost (fun r : Carrier m b => token u d r) (price m b) := by sorry

abbrev N (m : ℕ) := count (2*m)
abbrev Q (m : ℕ) := (network (2*m)).cost
def scales (m : ℕ) := Nat.clog 2 m + 1

def original (u : ℕ) (x : Layout m b) := take (N m) (stream u x)

def sorted (u : ℕ) (x : Layout m b) :=
  (take (N m) ((network (2*m)).run (stream u x)),(network (2*m)).trace (stream u x))

def routing (x : Layout m b) :=
  (fun i => (packed x i).1,fun k : Fin (scales m) => sorted (2^k.val) x)

def prior (x : Layout m b) :=
  (fun i => (packed x i).1,fun k : Fin (scales m) => original (2^k.val) x)

theorem initial (m b u : ℕ) :
    From (packed (m := m) (b := b)) (original u) (N m*price m b) := by sorry

def forwardCost (m b : ℕ) :=
  N m*price m b + Q m*(5*((16*bits m+4*b+33)+(1+2*bits m+b)*3))

def reverseCost (m b : ℕ) := Q m*(4*((1+2*bits m+b)*3))

theorem first_sort (m b u : ℕ) :
    From (packed (m := m) (b := b)) (sorted u) (forwardCost m b) := by sorry

theorem final_unsort (m b u : ℕ) :
    From (sorted (m := m) (b := b) u) (original u) (reverseCost m b) := by sorry

theorem route_cost (m b : ℕ) :
    From (packed (m := m) (b := b)) routing (scales m * forwardCost m b) := by sorry

theorem unsort_cost (m b : ℕ) :
    From (routing (m := m) (b := b)) prior (scales m * reverseCost m b) := by sorry

end FourierSchur.CapacityCircuit

end
end

-- Capacity Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The active prefix consists of entire length-u slots. Its first
coordinate is the list rank in the scale and its second is the position
within that list. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.Capacity FourierSchur.StableRouting FourierSchur.Primitives
namespace FourierSchur.CapacityOrder

variable {m b u p q : ℕ}

def score (t : Bool) (c y : Token m b) : ℕ :=
  if (if t then y ≤ c else y < c) then 1 else 0

def rank (x : Layout m b) (u : ℕ) (i : Fin m) :=
  ∑ j : Fin m, if eligible x u j = true ∧ j < i then 1 else 0

def slots (x : Layout m b) (u : ℕ) := ∑ j : Fin m, if eligible x u j then 1 else 0

theorem slots_le (x : Layout m b) (u : ℕ) : slots x u * u ≤ 2*m := by sorry

theorem rank_lt_slots (x : Layout m b) (i : Fin m) (he : eligible x u i = true) :
    rank x u i < slots x u := by sorry

theorem score_slot (x : Layout m b) (i j : Fin m) (t : Bool)
    (hp : p < u) (hq : q < u) (hu : u ≤ 2*m) :
    score t (slot x i q) (slot x j p) =
      if j < i then 1 else if j = i ∧ p < q+t.toNat then 1 else 0 := by sorry

theorem score_dead (x : Layout m b) (i : Fin m) (q : ℕ) (t : Bool)
    (y : Token m b) (hy : (ofLex y).1 = true) : score t (slot x i q) y = 0 := by sorry

theorem prefix_size (d u : ℕ) (h : d ≤ u) :
    (∑ p ∈ Finset.range u, if p < d then 1 else 0) = d := by sorry

theorem score_prefix (x : Layout m b) (i : Fin m) (t : Bool)
    (hi : eligible x u i = true) (hq : q < u) (hu : u ≤ 2*m) :
    ∑ r ∈ Finset.range (count (2*m)), score t (slot x i q) (stream u x r) =
      rank x u i * u + (q+t.toNat) := by sorry

def output (u : ℕ) (x : Layout m b) := (network (2*m)).run (stream u x)

/-- Every list occupies its own fixed-size block. Original values
occupy the prefix, followed by blanks up to the next slot boundary. -/
theorem routed (x : Layout m b) (i : Fin m)
    (hi : eligible x u i = true) (hq : q < u) (hu : u ≤ 2*m) :
    rank x u i < 2*m/u ∧ output u x (rank x u i * u + q) = slot x i q := by sorry

end FourierSchur.CapacityOrder

end
end

-- Append Route Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Cost of the two stable routing passes in Algorithm 5.2 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.AppendRoute
open StableRouting
open LinearOccupationSort (sortBill front back)
variable {M : ℕ}

def size (M : ℕ) := Nat.clog 2 (2*M+1)
def branch (M : ℕ) := 20*(size M+1)
def charge (M : ℕ) := 10000*M*(Nat.clog 2 (M+1)+1)^3
def fee (M : ℕ) := 15000000*M*(Nat.clog 2 (M+1)+1)^3

theorem size_le (M : ℕ) : size M ≤ Nat.clog 2 (M+1)+1 := by sorry

theorem sort_le (hM : 0 < M) {q : ℕ} (hq : q ≤ Nat.clog 2 (M+1)+1) :
    front M q (size M) ≤ 1000*M*(Nat.clog 2 (M+1)+1)^3 := by sorry

theorem budget (hM : 0 < M) :
    front M (size M) (size M) + back M (size M) + 3*(M*branch M) ≤ charge M := by sorry

theorem bill_le (M : ℕ) :
    192*((charge M + charge M) + ((charge M + charge M)+(charge M + charge M))) +
      3*((M*size M + M*size M + (M*size M + M*size M)) +
        (M*size M + M*size M)) ≤ fee M := by sorry

end FourierSchur.AppendRoute

end
end

-- Refine Sort Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Cost of sorting strip records with arbitrary encoded payloads -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.RefineSort
open GateBounds (bits)
open BitCircuit RoutingCircuit StableRouting
open LinearOccupationSort (sortBill)

variable {n d h b : ℕ}

def cost (n d h b : ℕ) := n*(bits d+b+1)*100000000*(bits n+h+1)^5

def fee (n d h : ℕ) := 2*(4*bits d+5)+(2*(4*h+5)+(4*bits n+5)+2)+2

theorem pass_bill (hn : 2 ≤ n) {p a : ℕ}
    (hp : p ≤ 40*(bits d+bits n+h+1)) (ha : a ≤ 4*(bits d+bits n+h+1)) :
    sortBill n p (4*b+5) a b ≤ n*(bits d+b+1)*1000000*(bits n+h+1)^5 := by sorry

theorem double_bill (hn : 2 ≤ n) (d h b : ℕ) :
    sortBill n (fee n d h) (4*b+5) (bits d+(h+bits n)) b +
      sortBill n (4*Nat.clog 2 (n+1)+5) (4*b+5) (Nat.clog 2 (n+1)) b ≤ cost n d h b := by sorry

theorem addr_bill (hn : 2 ≤ n) (d h b : ℕ) :
    sortBill n (2*(4*bits n+5)+(4*bits n+5)+2) (4*b+5) (bits n+bits n) b ≤
      cost n d h b := by sorry

end FourierSchur.RefineSort

end
end

-- Refine Sort Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Stable payload routing for preparation and unpreparation

Every encoding has an induced order by its physical bits. It is used
solely after the original record address in the comparison network.
Consequently no property of that order enters the routing semantics.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.RefineSort
open BitCircuit RoutingCircuit
open LinearOccupationSort (sortBill arrange route recover)

variable {X A P : Type} [Encoding A] [Encoding P] {n p : ℕ}

def finEquiv (n : ℕ) : BitVec n ≃ Fin (2^n) where
  toFun x := x.toFin
  invFun x := BitVec.ofFin x
  left_inv _ := rfl
  right_inv _ := rfl

def packed (n : ℕ) : BitVec n ≃ Model.Bits n := by
  letI := Fintype.ofEquiv (Fin (2^n)) (finEquiv n).symm
  refine Equiv.ofBijective (code (A := BitVec n))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨Encoding.inj,?_⟩)
  rw [Fintype.card_congr (finEquiv n)]
  simp [Model.Bits]

def payload (x : P) : BitVec (width P) := (packed _).symm (code x)

abbrev payloadOrder (P : Type) [Encoding P] : LinearOrder P :=
  LinearOrder.lift' (fun x : P => (payload x).toNat) (by
    intro x y h
    exact Encoding.inj ((packed _).symm.injective (BitVec.toNat_inj.mp h)))

theorem payloadCompare (P : Type) [Encoding P] : let _ := payloadOrder P
    Compare P (4*width P+5) := by sorry

variable [LinearOrder A] [Inhabited A] [Inhabited P]

theorem pass (hn : 0 < n) (ha : Compare A p) (a : X → Fin n → A) (v : X → Fin n → P) :
    From (fun x => (v x,a x)) (fun x => v x ∘ Tuple.sort (a x))
      (sortBill n p (4*width P+5) (width A) (width P)) := by sorry

theorem undo (hn : 0 < n) (ha : Compare A p) (a : X → Fin n → A) (v : X → Fin n → P) :
    From (fun x => (v x,a x)) (fun x => v x ∘ (Tuple.sort (a x)).symm)
      (sortBill n p (4*width P+5) (width A) (width P) +
        sortBill n (4*Nat.clog 2 (n+1)+5) (4*width P+5) (Nat.clog 2 (n+1)) (width P)) := by sorry

end FourierSchur.RefineSort

end
end

-- Sorted Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma A.5. Sorted joins

An update at key k is tagged 2k, a query at k is tagged 2k+1. Both may
appear anywhere in the input. The output includes the predecessor and an
exact-match bit. Among repeated updates at a key, the last input wins.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingNetwork
open FourierSchur.PhysicalRouting FourierSchur.RoutingRecord FourierSchur.StableRouting
open FourierSchur.PrefixCircuit FourierSchur.RestoreRouting
namespace FourierSchur.SortedJoin

variable {a b m : ℕ}

abbrev Input (a b m : ℕ) := Data (a+1) b m
abbrev Row (a b : ℕ) := Word (a+1) × Word b
abbrev Found (a b : ℕ) := Bool × Word a × Word b

def updateBit (k : Word (a+1)) : Bool := !k.val.testBit 0

def key (k : Word (a+1)) : Word a :=
  ⟨k.val / 2, by have h := k.isLt.trans_eq (pow_succ 2 a); omega⟩

def pack (k : Word a) (query : Bool) : Word (a+1) :=
  ⟨2*k.val + query.toNat,by rw [pow_succ]; cases query <;> simp <;> omega⟩

theorem key_pack (k : Word a) (q : Bool) : key (pack k q) = k := by sorry

theorem update_pack (k : Word a) (q : Bool) : updateBit (pack k q) = !q := by sorry

theorem code_word (k : Word a) (i : Fin (width (Word a))) :
    code k i = k.val.testBit i.val := by sorry

theorem width_word (a : ℕ) : width (Word a) = a := by sorry

theorem key_cost (a : ℕ) : HasCost (fun x : Word (a+1) => key x) 0 := by sorry

theorem update_cost (a : ℕ) : HasCost (fun x : Word (a+1) => updateBit x) 1 := by sorry

def row (r : Row a b) : Found a b := (updateBit r.1,key r.1,r.2)

def empty (a b : ℕ) : Found a b := (false,0,0)

def strip (y : WithTop (Cell (a+1) b m)) : Row a b :=
  ((ofLex (ofLex (unpack y)).2).1,(ofLex (ofLex (ofLex (unpack y)).2).2).2)

def stream (x : Input a b m) (i : ℕ) : Bool × Found a b :=
  let r := row (strip ((network m).run (padded x) i))
  (r.1, r)

def scanAt (x : Input a b m) (i : ℕ) : Found a b :=
  recent (empty a b) (stream x) (i+1)

theorem row_cost (a b : ℕ) : HasCost (fun r : Row a b => ((row r).1,row r)) 2 := by sorry

theorem stream_cost (a b m : ℕ) :
    From (fun x : Input a b m => result x) (fun x => take (count m) (stream x))
      (count m * 2) := by sorry

theorem width_found (a b : ℕ) : width (Found a b) = 1+(a+b) := by sorry

theorem scan_cost (a b m : ℕ) :
    From (fun x : Input a b m => result x) (fun x => take (count m) (scanAt x))
      (count m * 2 + (2 + count m * ((1+(a+b))*3))) := by sorry

theorem stream_tag (x : Input a b m) (i j : Fin m)
    (h : (result x).1 ⟨i.val,i.isLt.trans_le (Primitives.width_clog m)⟩ =
      ↑(tag x j.val)) :
    stream x i.val = (updateBit (x j).1,row (x j)) := by sorry

/-- Prefix evaluation either found no update, or the maximal update position. -/
theorem recent_spec {B : Type} (init : B) (u : ℕ → Bool × B) (k : ℕ) :
    (recent init u k = init ∧ ∀ i, i < k → (u i).1 = false) ∨
    ∃ j, j < k ∧ (u j).1 = true ∧ recent init u k = (u j).2 ∧
      ∀ i, i < k → (u i).1 = true → i ≤ j := by sorry

def same (k : Word a) (y : Found a b) := y.1 && decide (y.2.1 = k)

theorem same_cost (a b : ℕ) :
    HasCost (fun v : Row a b × Found a b => same (key v.1.1) v.2) (2*(4*a+5)+2) := by sorry

def predecessor (x : Input a b m) := restore x (scanAt x)

def answer (x : Input a b m) (i : Fin m) : Bool × Found a b :=
  (same (key (x i).1) (predecessor x i),predecessor x i)

def Eligible (x : Input a b m) (i j : Fin m) : Prop :=
  updateBit (x j).1 = true ∧ key (x j).1 ≤ key (x i).1

def Match (x : Input a b m) (i j : Fin m) : Prop :=
  updateBit (x j).1 = true ∧ key (x j).1 = key (x i).1

theorem update_iff (v : Word (a+1)) : updateBit v = true ↔ v.val % 2 = 0 := by sorry

theorem query_iff (v : Word (a+1)) : updateBit v = false ↔ v.val % 2 = 1 := by sorry

theorem updates_order {u v : Word (a+1)} (hu : updateBit u = true) (hv : updateBit v = true) :
    (u < v ↔ key u < key v) ∧ (u = v ↔ key u = key v) := by sorry

theorem query_order {u v : Word (a+1)} (hu : updateBit u = true) (hv : updateBit v = false) :
    (u < v ↔ key u ≤ key v) := by sorry

theorem stable_all (x : Data a b m) :
    ∃ σ : Equiv.Perm (Fin m),
      (∀ i : Fin m, (result x).1 ⟨i.val, i.isLt.trans_le (Primitives.width_clog m)⟩ =
        ↑(tag x (σ i).val)) ∧
      (∀ i j, i ≤ j → (x (σ i)).1 ≤ (x (σ j)).1) ∧
      (∀ i j, i ≤ j → (x (σ i)).1 = (x (σ j)).1 → σ i ≤ σ j) := by sorry

/-- A query returns the last update at the greatest key below or equal to
its own. The first alternative covers the empty eligible set. -/
theorem predecessor_spec (x : Input a b m) (i : Fin m)
    (hi : updateBit (x i).1 = false) :
    (predecessor x i = empty a b ∧ ∀ k, ¬ Eligible x i k) ∨
    ∃ j, Eligible x i j ∧ predecessor x i = row (x j) ∧
      ∀ k, Eligible x i k →
        key (x k).1 < key (x j).1 ∨ key (x k).1 = key (x j).1 ∧ k ≤ j := by sorry

/-- In particular the exact-match bit detects missing keys. Duplicates
are resolved by greatest original position, even if the query came first. -/
theorem exact_spec (x : Input a b m) (i : Fin m)
    (hi : updateBit (x i).1 = false) :
    ((answer x i).1 = false ∧ ∀ k, ¬ Match x i k) ∨
    ∃ j, Match x i j ∧ (∀ k, Match x i k → k ≤ j) ∧
      answer x i = (true,true,key (x i).1,(x j).2) := by sorry

def comparator (a b m : ℕ) :=
  2*1+(2*(4*(a+1)+5)+(2*(4*Nat.clog 2 (m+1)+5)+(4*b+5)+2)+2)+2

def taggedWidth (a b m : ℕ) := 1+(a+1+(Nat.clog 2 (m+1)+b))

def sortNodes (a b m : ℕ) :=
  count m * 4 + (network m).cost * (5*(comparator a b m + taggedWidth a b m*3))

def scanNodes (a b m : ℕ) :=
  count m * 2 + (2 + count m * ((1+(a+b))*3))

def restoreNodes (a b m : ℕ) :=
  (network m).cost * (4*((1+(a+b))*3))

def nodes (a b m : ℕ) :=
  sortNodes a b m + (scanNodes a b m + restoreNodes a b m) + m*(2*(4*a+5)+2)

theorem sort_cost (a b m : ℕ) :
    From (fun x : Input a b m => x) result (sortNodes a b m) := by sorry

theorem predecessor_cost (a b m : ℕ) :
    From (fun x : Input a b m => result x) predecessor
      (scanNodes a b m + restoreNodes a b m) := by sorry

theorem answer_cost (a b m : ℕ) :
    From (fun x : Input a b m => x) answer (nodes a b m) := by sorry

def budget (a b m : ℕ) := 130000*m*(a+b+Nat.clog 2 (2*m))*(Nat.clog 2 (2*m))^2

theorem bound (n q m c r a b K R : ℕ)
    (hn : n ≤ 2*K) (hq : q ≤ 2*K) (hm : m ≤ K) (hK : 1 ≤ K)
    (hc : c ≤ 50*R) (hr : r ≤ 3*R) (ha : a+b+1 ≤ R) :
    192 * (n * 4 + q * (5*(c + r*3)) +
      (n * 2 + (2 + n * ((1+(a+b))*3)) + q * (4*((1+(a+b))*3))) +
      m*(2*(4*a+5)+2)) + m*(a+1+b) + (m*(a+1+b)+m*(1+(1+(a+b)))) ≤
      130000*K*R := by sorry

theorem budget_bound (a b m : ℕ) (hm : 0 < m) :
    192 * nodes a b m + m*(a+1+b) + (m*(a+1+b)+m*(1+(1+(a+b)))) ≤ budget a b m := by sorry

/-- Clean reversible evaluation of all predecessor and exact matches
in the original record order. The same gate bound holds for the adjoint. -/
theorem physical (a b m : ℕ) :
    Reversible (fun x : Input a b m => x) (fun x => (x,answer x)) (budget a b m) := by sorry

end FourierSchur.SortedJoin

end
end

-- Sign Post Keys
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.4. Generating row-major sort keys

Live entries have key (row, column). Inactive entries have key (n, position),
so every valid live entry precedes every inactive entry even for empty shapes.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SignPostKeys
open Model GateBounds FourierCode RoutingCircuit Tableaux Transpose
open BitCircuit (HasCost)

variable {n w : ℕ}

abbrev keySize (n : ℕ) := Nat.clog 2 (n+1) + Nat.clog 2 (n+1)
def keyCost (n : ℕ) := n * (10*bits (n+1)+9)

def fid (i : Fin n) (z : Fin 4) : Fin (n*4+1) := (finProdFinEquiv (i,z)).succ

def live (b : Bool) (p : Pairs n) (i : Fin n) : BitVec (keySize n) :=
  toBits (fields (pairs p) (fid i (if b then 2 else 0))) ++
  toBits (fields (pairs p) (fid i (if b then 3 else 1)))

def dead (i : Fin n) : BitVec (keySize n) :=
  toBits (Fin.last n) ++ toBits i.castSucc

def keys (b : Bool) (p : Pairs n) (i : Fin n) : BitVec (keySize n) :=
  if i.val < p.1.val then live b p i else dead i

theorem append_cost (w : ℕ) :
    HasCost (fun z : BitVec w × BitVec w => z.1 ++ z.2) 0 := by sorry

theorem live_cost (b : Bool) (i : Fin n) :
    From (code n).output (fun p => live b p i) 0 := by sorry

theorem flag_cost (i : Fin n) :
    From (code n).output (fun p => decide (i.val < p.1.val)) (4*bits (n+1)+7) := by sorry

theorem keys_cost (n : ℕ) (b : Bool) :
    From (code n).output (keys b) (keyCost n) := by sorry

def chosen (p : Pairs n) (b : Bool) : SYT p.2.1 :=
  if b then p.2.2.2 else p.2.2.1

def order (p : Pairs n) (b : Bool) : Perm p.1.val :=
  (rowOrder _).trans (chosen p b).val

theorem append_val (x y : BitVec w) : (x ++ y).toNat = x.toNat * 2^w + y.toNat := by sorry

theorem live_val (b : Bool) (p : Pairs n) (i : Fin n) (h : i.val < p.1.val) :
    (keys b p i).toNat =
      (row ((chosen p b).val.symm ⟨i.val,h⟩)).val * 2^bits (n+1) +
      (col ((chosen p b).val.symm ⟨i.val,h⟩)).val := by sorry

theorem dead_val (b : Bool) (p : Pairs n) (i : Fin n) (h : ¬ i.val < p.1.val) :
    (keys b p i).toNat = n * 2^bits (n+1) + i.val := by sorry

theorem sorted_val (b : Bool) (p : Pairs n) (i j : Fin n) (hi : i.val < p.1.val)
    (e : j.val = (order p b ⟨i.val,hi⟩).val) :
    (keys b p j).toNat =
      (row (rowOrder p.2.1 ⟨i.val,hi⟩)).val * 2^bits (n+1) +
      (col (rowOrder p.2.1 ⟨i.val,hi⟩)).val := by sorry

theorem more {a b i j D : ℕ} (h : a < b) (hi : i < D) :
    a*D + i < b*D + j := by sorry

theorem order_strict {k : ℕ} (s : Shape k) :
    StrictMono (fun i => toLex (rowOrder s i).val) := by sorry

theorem strict (b : Bool) (p : Pairs n) (π : Perm n)
    (ha : ∀ (i : Fin n) (hi : i.val < p.1.val), (π i).val = (order p b ⟨i.val,hi⟩).val)
    (hd : ∀ (i : Fin n), ¬ i.val < p.1.val → π i = i) :
    StrictMono (fun i => (keys b p (π i)).toNat) := by sorry

end FourierSchur.SignPostKeys

end
end

-- Uniform Digit Compare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Conditional phases for two little-endian registers. The equality
pattern and all possible highest differing positions are disjoint. No
ancilla bits are needed even when the spectator is not initialized. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.UniformDigitPhase
open Model NandCompiler RoutingRecord UniformPattern
open scoped Classical

variable {w m : ℕ}

abbrev N (w m : ℕ) := w+w+w+m

def X (w m : ℕ) := left (w+w+w) m ∘ left (w+w) w ∘ left w w
def Y (w m : ℕ) := left (w+w+w) m ∘ right (w+w) w
def T (w m : ℕ) := right (w+w+w) m

def pack (x flag y : Bits w) (t : Bits m) : Bits (N w m) :=
  join (join (join x flag) y) t

theorem readX (x f y : Bits w) (t : Bits m) (i : Fin w) :
    pack x f y t (X w m i) = x i := by sorry

theorem readY (x f y : Bits w) (t : Bits m) (i : Fin w) :
    pack x f y t (Y w m i) = y i := by sorry

theorem readT (x f y : Bits w) (t : Bits m) (i : Fin m) :
    pack x f y t (T w m i) = t i := by sorry

def test (s : Bits (N w m)) (i : Option (Fin w)) : Prop :=
  s ∘ T w m = zeros m ∧ match i with
  | none => s ∘ Y w m = zeros w
  | some k => s (X w m k) = true ∧ s (Y w m k) = true ∧
      ∀ j, k < j → s (Y w m j) = false

theorem pattern_none (w m : ℕ) (hw : 0 < w) (z : ℂ) (hz : ‖z‖ = 1) :
    Realizes (fun s : Bits (N w m) => test (w := w) (m := m) s none) z (4*(N w m)^4) := by sorry

theorem pattern_some (w m : ℕ) (i : Fin w) (z : ℂ) (hz : ‖z‖ = 1) :
    Realizes (fun s : Bits (N w m) => test (w := w) (m := m) s (some i)) z (4*(N w m)^4) := by sorry

theorem unique (i j : Option (Fin w)) (s : Bits (N w m))
    (hi : test (m := m) s i) (hj : test (m := m) s j) : i = j := by sorry

def accepts (s : Bits (N w m)) : Prop :=
  ∃ i : Option (Fin w), test (m := m) s i

theorem compare_pattern (w m : ℕ) (hw : 0 < w) (z : ℂ) (hz : ‖z‖ = 1) :
    Realizes (accepts (w := w) (m := m)) z ((w+1)*(4*(N w m)^4)) := by sorry

def compared (s : Bits (N w m)) : Prop :=
  s ∘ T w m = zeros m ∧
    (s ∘ X w m = s ∘ Y w m ∨ ∃ i, higher (s ∘ X w m) (s ∘ Y w m) i)

theorem xor_eq (x y : Bool) : (y ^^ x) = false ↔ x = y := by sorry

theorem xor_high (x y : Bool) : (x = true ∧ (y ^^ x) = true) ↔ (x = true ∧ y = false) := by sorry

theorem compare_correct (s r : Bits (N w m))
    (hx : r ∘ X w m = s ∘ X w m)
    (ht : r ∘ T w m = s ∘ T w m)
    (hy : ∀ i, r (Y w m i) = (s (Y w m i) ^^ s (X w m i))) :
    accepts (w := w) (m := m) r ↔ compared (w := w) (m := m) s := by sorry

theorem comparator (w m : ℕ) (hw : 0 < w) (z : ℂ) (hz : ‖z‖ = 1) :
    Realizes (compared (w := w) (m := m)) z ((w+1)*(4*(N w m)^4)+2*w) := by sorry

theorem estimate (w m : ℕ) :
    (w+1)*(4*(N w m)^4)+2*w ≤ 1000*(w+m+1)^6 := by sorry

theorem phase (w m : ℕ) (hw : 0 < w) (z : ℂ) (hz : ‖z‖ = 1) (good : Bool) :
    ∃ c : Circuit (w+w+w+m), c.length ≤ 1000*(w+m+1)^6 ∧
      ∀ (ψ : Space (w+w+w+m)) (x : Word w) (flag : Bits w) (y : Word w) (t : Bits m),
        run c ψ (key x flag y t) =
          if (t = zeros m ∧ (if good then y ≤ x else y.val = 0))
          then z * ψ (key x flag y t) else ψ (key x flag y t) := by sorry

end FourierSchur.UniformDigitPhase

end
end

-- SK Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.6. One Solovay–Kitaev refinement of allowed gate words

For any fixed number of wires, the circuit adds one correction for each
non-pivot spectral coordinate. Up to three wires this gives a single
recurrence independent of the dimension.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKStep
open Model Library LibrarySynthesis SpecialLibrary SKStepCore

variable {G : Alphabet} {n b : ℕ} {δ : ℝ}

/-- The exact dimension factor in the refinement, before rounding the
constants for the register sizes used in synthesis. -/
theorem dimension_bound (hG : Closed G) (hs : Special G)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (h : Budget G n (δ ^ 2) b) :
    Budget G n ((↑(2 ^ n - 1 : ℕ) : ℝ) * (120 * δ ^ 3)) ((1 + 4 * (2 ^ n - 1)) * b) := by sorry

theorem upgrade (hG : Closed G) (hs : Special G) (hn : 1 ≤ n) (hn' : n ≤ 3)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (h : Budget G n (δ ^ 2) b) :
    Budget G n (2000 * δ ^ 3) (33 * b) := by sorry

end FourierSchur.SKStep

end
end

-- Effective Library Output
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Fixed outputs and polynomial running times for the library printer -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FourierSchur.EffectiveLibraryOutput
open Computability Turing Model.Generation EffectiveLibraryFrame
open Polynomial

abbrev Letters (_ : Unit) := Γ'
abbrev Cmd := TM2.Stmt Letters Unit Bool
abbrev Cfg := TM2.Cfg Letters Unit Bool

def literal : Tape → Cmd → Cmd
  | [], q => q
  | b::bs, q => literal bs (.push () (fun _ => b) q)

def program (s : Tape) (_ : Unit) : Cmd :=
  .pop () (fun _ x => x.isSome) (.branch id (.load (fun _ => false) (.goto (fun _ => ())))
    (literal s .halt))

def machine (s : Tape) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := Letters
  Γk₀Fin := inferInstanceAs (Fintype Γ')
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m := program s

def printer (s : Tape) : Machine where
  tm := machine s
  inputAlphabet := Equiv.refl Γ'
  outputAlphabet := Equiv.refl Γ'

def contents (s : Tape) : Stack Letters := fun _ => s

theorem update (s t : Tape) : Function.update (contents s) () t = contents t := by sorry

theorem literal_run (s : Tape) (q : Cmd) :
    TM2.stepAux (literal s q) false (contents []) = TM2.stepAux q false (contents s) := by sorry

def start (x : Tape) : Cfg := ⟨some (),false,contents x⟩
def stop (s : Tape) : Cfg := ⟨none,false,contents s⟩

theorem constant_run (x s : Tape) : Runs (TM2.step (program s)) (x.length+1) (start x) (stop s) := by sorry

theorem output (x s : Tape) : Prints (printer s) x s (x.length+1) := by sorry

theorem extend_time {x y : Tape} {M : Machine} {m n : ℕ}
    (h : Prints M x y m) (hm : m ≤ n) : Prints M x y n := by sorry

def request (p : ℕ) : Tape := [Γ'.comma] ++ unsigned p

theorem request_length (p : ℕ) : (request p).length ≤ p + 2 := by sorry

theorem poly_mono (P : Polynomial ℕ) {p q : ℕ} (h : p ≤ q) : P.eval p ≤ P.eval q := by sorry

open Model Library EffectiveLibrary

variable {n k : ℕ} {G : Alphabet}

/-- A fixed word, with its own machine working at all precisions. -/
def Fixed (D : Circuit n) : Prop :=
  Generation.Uniform FlipTM.unitParams (fun _ => n) (fun _ => D)

/-- Unpack the Unit-domain interface, including its ordinary gate-count clock. -/
theorem fixed_iff (D : Circuit n) :
    Fixed D ↔ ∃ (M : Machine) (P : Polynomial ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ p, ∃ ts : List Tape, List.Forall₂ (Describes p) D ts ∧
        Prints M (request p) (unsigned n ++ ts.flatten) (P.eval (D.length+p)) := by sorry

theorem fixed_empty (n : ℕ) : Fixed ([] : Circuit n) := by sorry

def heading (g : Gate n) : Tape :=
  [Γ'.bra] ++ unsigned g.active ++
    (List.finRange g.active).flatMap (fun i => unsigned (g.wires (.inl i)).val)

def entries (A : Numerators k) : Tape :=
  (bitOrder k).flatMap (fun i => (bitOrder k).flatMap (fun j =>
    signed (A i j).1 ++ signed (A i j).2)) ++ [Γ'.ket]

theorem record_eq (g : Gate n) (A : Numerators g.active) :
    Generation.record g A = heading g ++ entries A := by sorry

/-- A canonical singleton printer separates into a constant header and a matrix body. -/
theorem gate_writer (hG : Efficient G) (g : Gate n) (hg : g.U ∈ G g.active) :
    ∃ (M : Machine) (P : Polynomial ℕ) (a : Tape), (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ p, ∃ A : Numerators g.active, Accurate g.U A p ∧
        Prints M (request p) (a ++ entries A) (P.eval (1+p)) := by sorry

def clock (M N : Machine) (P Q : Polynomial ℕ) : Polynomial ℕ :=
  C (2 * pace M.tm + 1) * P + C (2 * pace N.tm + 1) * Q + 6 * X + 18

theorem time_bound {M N : Machine} {P Q : Polynomial ℕ} {a b y z : Tape} {p r : ℕ}
    (ha : Prints M (request p) (a ++ y) (P.eval r))
    (hb : Prints N (request p) (b ++ z) (Q.eval r)) (hr : p ≤ r) :
    2*(request p).length + P.eval r + Q.eval r + 2*y.length + 2*z.length + 6 ≤
      (clock M N P Q).eval r := by sorry

/-- Print a new gate on arbitrary wires and a previously generated tail.
The caller copies the real precision request. Each of the two finite
machines is invoked once, with no advice depending on p. -/
theorem fixed_cons (hG : Efficient G) (g : Gate n) (hg : g.U ∈ G g.active)
    {D : Circuit n} (hD : Fixed D) : Fixed (g::D) := by sorry

/-- Every fixed finite word over an efficient library has one
polynomial-time machine producing its entire physical list at all precisions. -/
theorem every_word (hG : Efficient G) (D : Circuit n) (hD : Allowed G D) : Fixed D := by sorry

theorem coded (hG : Efficient G) (D : Circuit n) (hD : Allowed G D) :
    run D ∈ Coded.coded n := by sorry

/-- A genuine positive synthesis result with a machine per word. -/
theorem per_target (hG : Good G) (T : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℕ, ∀ (m : ℕ) (C : Circuit m), C.length ≤ T →
      ∃ D : Circuit (m+1), Allowed G D ∧ Fixed D ∧ D.length ≤ C.length * b ∧
        Model.Implements D (clean m 1) ((clean m 1).comp (run C).toLinearIsometry) ε := by sorry

theorem per_request (hG : Efficient G) (hl : GateBound G) :
    ∃ c d : ℕ, ∀ (n r : ℕ) (C : Circuit n),
      ∃ D : Circuit (n+1), Fixed D ∧ Witness G c d r C D := by sorry

theorem can_synthesize_flip (h : Universal G) (hG : Efficient G) :
    SynthesisFailure.CanSynthesizeFlip G := by sorry

theorem excludes_separation (hG : Efficient G) : ¬ StrictSU.Separation G := by sorry

theorem excludes_twist (hu : Universal G) {z : Circle}
    (hz : (z : ℂ) ∉ Obstruction.exceptional G) :
    ¬ Efficient (TwistedLibrary.changeBasis z G) := by sorry

end FourierSchur.EffectiveLibraryOutput

end
end

-- Phase Log Hecke
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Section 6.4 on arbitrary superpositions of tableau pairs

The line hypothesis is exactly the pointwise conclusion of 6.3. Every
column has a canonical real orientation via the positive normalization
of the weighted Hecke matrix units.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.PhaseLogHecke
open Tableaux HeckeTensor HeckeEncoding PhaseTaylorHecke Transport PhaseLogLine Set Matrix

abbrev Register (k d : ℕ) := Word k d × Word k d

variable {k d : ℕ} {T : Realization k d} {S : ℂ → Matrix (Register k d) (Register k d) ℂ}

def atParameter (T : Realization k d) (h : ℝ) : Matrix (Register k d) (Labels k d) ℂ :=
  W T (Real.exp (-Real.pi*h)) (principal (Real.exp (-Real.pi*h)) d)

theorem at_zero (T : Realization k d) : atParameter T 0 = W T 1 (principal 1 d) := by sorry

def CarriesLines (T : Realization k d) (S : ℂ → Matrix (Register k d) (Register k d) ℂ) : Prop :=
  ∀ a ∈ Icc (-1:ℝ) 0, ∀ x : Labels k d, ∃ r : ℝ,
    S a *ᵥ (fun i => atParameter T 0 i x) = cis r • (fun i => atParameter T a i x)

theorem label_line (h : CarriesLines T S) (x : Labels k d) :
    Line S (fun i => atParameter T 0 i x) (fun a i => atParameter T a i x) := by sorry

theorem isometry (T : Realization k d) (h : ℝ) :
    (atParameter T h)ᴴ * atParameter T h = 1 := by sorry

/-- Error on an arbitrary coherent input, with no factor depending on the
    number of tableaux. -/
theorem all_columns {H : Matrix (Register k d) (Register k d) ℂ} {ε h : ℝ}
    (hc : CarriesLines T S) (he : ∀ v w, Line S v w →
      ∃ z : ℂ, H *ᵥ v = z • w h ∧ ‖z - 1‖ ≤ ε)
    (x : Labels k d → ℂ) :
    (∑ i, ‖(H *ᵥ (atParameter T 0 *ᵥ x) - atParameter T h *ᵥ x) i‖ ^ 2) ≤
      ε^2 * ∑ j, ‖x j‖^2 := by sorry

/-- The polynomial bound of F.4 can be written C K^r, with fixed C and r.
    The logarithm of the squared norm stays below a single exponential. -/
theorem growth {C L K : ℝ} (r : ℕ) (hc : 0 ≤ C) (hl : 1 ≤ L) (hk : 2 ≤ K)
    (hk' : K ≤ Real.exp (C*L)) :
    K ≤ Real.exp ((3*C + r*C)*L) ∧
      2*(C*K^r) ≤ Real.exp ((3*C + r*C)*L) := by sorry

end FourierSchur.PhaseLogHecke

end
end

-- Hecke Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Agreement of the two paired encodings in Definition 5.1. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckeBase
open Tableaux HeckeTensor HeckeEncoding Matrix SlotBlocks

variable {k d : ℕ} {s : Shape k}

theorem single_entry (l : SchurLabel k d) (y : Word k d) :
    Canonical.transform (Pi.single y 1) l = star (Canonical.basis l y) := by sorry

theorem lift_at_one (T : Realization k d) (P Q : SYT s) (x y : Word k d) :
    T.L 1 (unit P Q) x y =
      ∑ G : SSYT s d, Canonical.basis ⟨s,G,P⟩ x * star (Canonical.basis ⟨s,G,Q⟩ y) := by sorry

theorem W_at_one (T : Realization k d) (p : Labels k d) (x y : Word k d) :
    W T 1 (principal 1 d) (x,y) p =
      (∑ G : SSYT p.1.val d, Canonical.basis ⟨p.1.val,G,p.2.1⟩ x *
          star (Canonical.basis ⟨p.1.val,G,p.2.2⟩ y)) /
        (Real.sqrt (Fintype.card (SSYT p.1.val d)) : ℂ) := by sorry

end FourierSchur.HeckeBase

end
end

-- Exterior Pieri
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exterior-power rule with multiplicities and both weight conventions. -/
set_option autoImplicit false
open scoped Classical
open FourierSchur.Tableaux FourierSchur.HighestWeight FourierSchur.LaurentCharacter
open FourierSchur.IntegralWeight FourierSchur.UnitaryOperations FourierSchur.IntegralHighest
open FourierSchur.ExteriorRepresentation (wedgeRep)
open FourierSchur.Branching (dualWeight dualWeight_dominant)
open FourierSchur.Pieri
noncomputable section
namespace FourierSchur.ExteriorPieri

variable {d : ℕ}

theorem multiplicity_one (l : Fin d → ℤ) (z : ℤ)
    (hz : z = 1 ∨ z = -1) (r : ℕ) (a b : Move l z r)
    (f : (rep (moved a) (admissible a)).Equiv (rep (moved b) (admissible b))) :
    a = b := by sorry

theorem integral_highest (l : Fin d → ℤ) (hl : Antitone l) :
    (rep l hl).IsIrreducible ∧
    (∃ v : Label l hl → ℂ, v ≠ 0 ∧ WeightSpace l v) ∧
    (∀ (a : Fin d → ℤ) (w : Label l hl → ℂ), WeightSpace a w → w ≠ 0 →
      ∀ j : Fin d, ∑ i ∈ Finset.Iic j, a i ≤ ∑ i ∈ Finset.Iic j, l i) := by sorry

/-- Lemma B.7, including the empty sum if r exceeds d. -/
theorem lemma_B_7 (l : Fin d → ℤ) (hl : Antitone l) (r : ℕ) (z : ℤ)
    (hz : z = 1 ∨ z = -1) :
    Nonempty ((productRep (rep l hl) (wedgeRep d r z)).Equiv (constituents l z r)) ∧
    (∀ a : Move l z r, (rep (moved a) (admissible a)).IsIrreducible) ∧
    (∀ a b : Move l z r,
      (rep (moved a) (admissible a)).Equiv (rep (moved b) (admissible b)) → a = b) ∧
    (∀ c : ℤ, Nonempty ((rep (fun i => c + l i) (shifted_dominant l hl c)).Equiv
      (twist c (rep l hl)))) ∧
    Nonempty ((rep (dualWeight l) (dualWeight_dominant l hl)).Equiv (rep l hl).dual) := by sorry

end FourierSchur.ExteriorPieri

end
end

-- Small Fourier Restriction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma A.7. Restriction along permutations fixing the largest letter.
This is an entrywise intertwining identity in the specified positive Young basis. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallFourier
open Tableaux Finset
open scoped Classical
variable {k : ℕ} {μ : Shape k} {s : Shape (k+1)}

theorem axial_grow (h : Covers μ s) (T : SYT μ) (i j : Fin k) :
    axial (grow h T) i.castSucc j.castSucc = axial T i j := by sorry

theorem grow_swap (h : Covers μ s) (U T : SYT μ) (i j : Fin k) :
    (grow h U).val = (grow h T).val.trans (Equiv.swap i.castSucc j.castSucc) ↔
    U.val = T.val.trans (Equiv.swap i j) := by sorry

theorem generator_on (h : Covers μ s) (U T : SYT μ) (i j : Fin k) :
    generator s i.castSucc j.castSucc (grow h U) (grow h T) = generator μ i j U T := by sorry

theorem generator_off (h : Covers μ s) (U : SYT s) (T : SYT μ) (i j : Fin k)
    (hu : ∀ P, U ≠ grow h P) :
    generator s i.castSucc j.castSucc U (grow h T) = 0 := by sorry

theorem sum_along {A B M : Type} [Fintype A] [Fintype B] [AddCommMonoid M]
    {f : A → B} (hf : Function.Injective f) (v : B → M) (hv : ∀ b, (∀ a, b ≠ f a) → v b = 0) :
    ∑ b, v b = ∑ a, v (f a) := by sorry

theorem adjacent_column (h : Covers μ s) (R : YoungSystem (k+1))
    (r : Perm (k+1)) (i j : Fin k) (hij : i.val + 1 = j.val) (P : SYT s) (Q : SYT μ) :
    R.rho s (r * lift (Equiv.swap i j)) P (grow h Q) =
      ∑ T : SYT μ, R.rho s r P (grow h T) * generator μ i j T Q := by sorry

theorem column (h : Covers μ s) (R : YoungSystem k) (R' : YoungSystem (k+1))
    (r : Perm (k+1)) (g : Perm k) (P : SYT s) (Q : SYT μ) :
    R'.rho s (r * lift g) P (grow h Q) =
      ∑ T : SYT μ, R'.rho s r P (grow h T) * R.rho μ g T Q := by sorry

end FourierSchur.SmallFourier

end
end

-- Grid Grover Angle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Recovering a Grover angle from a success projection

Unit eigenvectors in the two sectors handle zero success and zero failure
without a division by zero. The resulting estimate includes the entire flag.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridGroverAngle
open Model Errors GridAmplification Real
open scoped InnerProductSpace

variable {k p : ℕ}

theorem normalize_eigen (S : UnitaryOn k) (lam : ℂ) (v : Space k) (hv : S v = lam • v)
    (h : ∃ b : Space k, ‖b‖ = 1 ∧ S b = lam • b) :
    ∃ x : Space k, ‖x‖ = 1 ∧ S x = lam • x ∧ (‖v‖:ℂ) • x = v := by sorry

theorem opposite_orthogonal (S : UnitaryOn k) {x y : Space k} (hx : S x = -x) (hy : S y = y) :
    ⟪x,y⟫_ℂ = 0 := by sorry

theorem extract_angle (u w : Space k) (huw : ⟪u,w⟫_ℂ = 0) (h : ‖u+w‖ = 1) :
    ∃ a ∈ Set.Icc (0:ℝ) (π/2), sin a = ‖u‖ ∧ cos a = ‖w‖ := by sorry

theorem from_projection (hp : 1 ≤ p) (S : UnitaryOn k)
    (hgood : ∃ b : Space k, ‖b‖ = 1 ∧ S b = -b)
    (hbad : ∃ b : Space k, ‖b‖ = 1 ∧ S b = b)
    (ψ v : Space k) (hψ : ‖ψ‖ = 1) (hv : S v = -v)
    (hw : S (ψ - (sin (angle p):ℂ) • v) = ψ - (sin (angle p):ℂ) • v) :
    ∃ (x y : Space k) (a : ℝ), a ∈ Set.Icc (0:ℝ) (π/2) ∧
      sin a = sin (angle p) * ‖v‖ ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x,y⟫_ℂ = 0 ∧
      S x = -x ∧ S y = y ∧ (‖v‖:ℂ) • x = v ∧ ψ = superposition x y a := by sorry

end FourierSchur.GridGroverAngle

end
end

-- Linear Occupation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # E.1. A bounded-base expression for the occupation wave -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Real ComplexConjugate
namespace FourierSchur.LinearOccupation
open FourierSchur.Shears FourierSchur.GridMoments FourierSchur.GridCenters
open FourierSchur.GridWindow FourierSchur.GridGaussian

def radius (u : ℕ) : ℝ := √((u:ℝ)+1)
def unit : ℂ := Real.exp (1/2)
def coeff (u : ℕ) : ℂ := unit * occupation u (radius u)
def radial (q : ℂ) : ℂ := Real.exp (-‖q‖^2/2)
def base (q : ℂ) : ℂ := q * unit * radial q

theorem radius_sq (u : ℕ) : radius u ^ 2 = (u:ℝ)+1 := by sorry

theorem radius_ge (u : ℕ) : 1 ≤ radius u := by sorry

theorem unit_bound : ‖unit‖ ≤ 2 := by sorry

theorem coeff_bound (u : ℕ) : ‖coeff u‖ ≤ 2 := by sorry

theorem radial_bound (q : ℂ) : ‖radial q‖ ≤ 1 := by sorry

theorem base_bound (q : ℂ) : ‖base q‖ ≤ 1 := by sorry

theorem wave_factor (u : ℕ) (q : ℂ) :
    occupation u ((radius u:ℂ) * q) = coeff u * radial q * base q ^ u := by sorry

def euler (N : ℕ) (x : ℝ) := 1 - x / N

theorem exponential_step (x : ℝ) (hx : 0 ≤ x) :
    |1 - x - Real.exp (-x)| ≤ x^2 := by sorry

theorem pow_perturbation (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (N : ℕ) :
    |x^N-y^N| ≤ N*|x-y| := by sorry

theorem euler_bound {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 ≤ x) (hxN : x ≤ N) :
    |euler N x| ≤ 1 := by sorry

theorem euler_exp {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 ≤ x) (hxN : x ≤ N) :
    |(euler N x)^N - Real.exp (-x)| ≤ x^2 / N := by sorry

end FourierSchur.LinearOccupation

end
end
