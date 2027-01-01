import Reference.ExteriorPowers.MomentEstimates
import Mathlib.Data.Fin.Tuple.Sort
import Reference.RepresentationTheory.CharacterIsomorphism
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Log
import Reference.Uniformity.GeneratedCircuits
import Reference.CircuitPrimitives.UniformDigitPhase
import Reference.RepresentationTheory.YoungClassification
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Bitwise
import Reference.Synthesis.EffectiveLibrary
import Reference.Uniformity.ReversibleEvaluation
import Reference.Synthesis.DenseLibrary
import Reference.HarmonicAnalysis.PulseGridBoxes
import Reference.Foundations.MatrixMultiplication
import Reference.RepresentationTheory.ExteriorRepresentation
import Reference.Foundations.RegisterBlocks
import Reference.Foundations.Encodings
import Mathlib.Tactic.Group
import Reference.Foundations.ErrorBounds
import Reference.Interactions.CommutatorIdentity
import Reference.Interactions.PhaseLogCalls
import Reference.MainResults.TransformDefinitions
import Reference.Arithmetic.ModularOperations

-- Fisher Shortcut
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 4.3. Undoing half of the insertion product by pointer doubling

A high-half permutation R has at most one low point in each cycle.
Indeed, give each new vertex the label of the vertex it swaps with.
For a low point y, the first low point met starting at R y must be y.
The high-half image table therefore suffices to undo R on R y.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord
namespace FourierSchur.Fisher

variable {w : ℕ} (t : Word w → Word w) (l : ℕ)

def owner (t : Word w → Word w) (l : ℕ) : ℕ → Word w → Word w
  | 0 => id
  | k+1 => fun x => if x = addr w (l+k) then owner t l k (t x) else owner t l k x

theorem owner_low (k : ℕ) (hl : l+k ≤ 2^w) (x : Word w) (hx : x.val < l) :
    owner t l k x = x := by sorry

theorem owner_swap (k : ℕ) (x : Word w) :
    owner t l (k+1) (Equiv.swap (addr w (l+k)) (t (addr w (l+k))) x) =
      owner t l (k+1) x := by sorry

theorem owner_block (ht : Valid t) (k : ℕ) (hl : l+k ≤ 2^w) (x : Word w) :
    owner t l k (block t l k x) = owner t l k x := by sorry

/-- A permutation cannot have k+1 successive visits to k high positions
when the starting point is low and the interval is invariant. -/
theorem hits_low (p : Equiv.Perm (Word w)) (k : ℕ)
    (hp : ∀ x : Word w, x.val < l+k → (p x).val < l+k)
    (y : Word w) (hy : y.val < l) :
    ∃ j ≤ k, (p^[j] (p y)).val < l := by sorry

variable (d : ℕ)

theorem step_returns (ht : Valid t) (hl : l+2^d ≤ 2^w) (y : Word w) (hy : y.val < l) :
    (step t l d)^[2^d] (block t l (2^d) y) = y := by sorry

theorem left_image (ht : Valid t) (hl : l+2^(d+1) ≤ 2^w) (i : Fin (2^d)) :
    images t l d i =
      (step t (l+2^d) d)^[2^d]
        (images t l (d+1) ⟨i.val,by rw [pow_succ,mul_two]; omega⟩) := by sorry

end FourierSchur.Fisher

end
end

-- Capacity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.5. Packed lists and fixed slots. Each occupied carrier stores its
list name, length n, position p, and n+p. The last field is also the
position of a potential blank. For n in (u/2,u], the two sets of positions
together cover [0,u), and a static comparison selects the first u. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.StableRouting
namespace FourierSchur.Capacity

variable {b m : ℕ}

abbrev Index (m : ℕ) := Fin (2*m+1)
abbrev Header (m : ℕ) := Index m × Index m × Index m × Index m
abbrev Carrier (m b : ℕ) := Header m × Word b
abbrev Token (m b : ℕ) := Bool ×ₗ (Index m ×ₗ (Index m ×ₗ Word b))

/-- Empty lists occupy no carriers. The placement need not be contiguous. -/
structure Layout (m b : ℕ) where
  len : Fin m → ℕ
  value : Fin m → ℕ → Word b
  total : ∑ i, len i ≤ m
  addr : (Σ i, Fin (len i)) ↪ Fin m

theorem layout_exists (n : Fin m → ℕ) (v : Fin m → ℕ → Word b)
    (h : ∑ i, n i ≤ m) : ∃ x : Layout m b, x.len = n ∧ x.value = v := by sorry

def idx (m i : ℕ) : Index m := ⟨min i (2*m),by omega⟩

theorem idx_val (i : ℕ) (h : i ≤ 2*m) : (idx m i).val = i := by sorry

theorem idx_lt {i j : ℕ} (hi : i ≤ 2*m) (hj : j ≤ 2*m) :
    idx m i < idx m j ↔ i < j := by sorry

theorem idx_eq {i j : ℕ} (hi : i ≤ 2*m) (hj : j ≤ 2*m) :
    idx m i = idx m j ↔ i = j := by sorry

theorem length_le (x : Layout m b) (i : Fin m) : x.len i ≤ m := by sorry

def blank (m b : ℕ) : Carrier m b := ((0,0,0,0),0)

def entry (x : Layout m b) (i : Fin m) (p : ℕ) : Carrier m b :=
  ((idx m i.val,idx m (x.len i),idx m p,idx m (x.len i+p)),x.value i p)

def packed (x : Layout m b) : Fin m → Carrier m b :=
  Function.extend x.addr (fun z => entry x z.1 z.2.val) (fun _ => blank m b)

theorem packed_entry (x : Layout m b) (i : Fin m) (p : Fin (x.len i)) :
    packed x (x.addr ⟨i,p⟩) = entry x i p.val := by sorry

theorem packed_blank (x : Layout m b) (i : Fin m) (h : i ∉ Set.range x.addr) :
    packed x i = blank m b := by sorry

theorem packed_sum (x : Layout m b) (f : Carrier m b → ℕ) (h : f (blank m b) = 0) :
    ∑ i, f (packed x i) = ∑ i, ∑ p ∈ Finset.range (x.len i), f (entry x i p) := by sorry

def active (u : ℕ) (d : Bool) (r : Carrier m b) : Bool :=
  Primitives.inBin u r.1.2.1.val && decide ((if d then r.1.2.2.2 else r.1.2.2.1).val < u)

def token (u : ℕ) (d : Bool) (r : Carrier m b) : Token m b :=
  toLex (!(active u d r),toLex (r.1.1,toLex ((if d then r.1.2.2.2 else r.1.2.2.1),
    if active u d r && !d then r.2 else 0)))

def stream (u : ℕ) (x : Layout m b) (i : ℕ) : Token m b :=
  if h : i < m then token u false (packed x ⟨i,h⟩)
  else if h' : i < 2*m then token u true (packed x ⟨i-m,by omega⟩)
  else token u false (blank m b)

def slot (x : Layout m b) (i : Fin m) (p : ℕ) : Token m b :=
  toLex (false,toLex (idx m i.val,toLex (idx m p,if p < x.len i then x.value i p else 0)))

def eligible (x : Layout m b) (u : ℕ) (i : Fin m) := Primitives.inBin u (x.len i)

theorem token_entry (x : Layout m b) (u : ℕ) (i : Fin m) (p : ℕ) (hp : p < x.len i)
    (d : Bool) :
    let q := if d then x.len i+p else p
    let t := token u d (entry x i p)
    if eligible x u i && decide (q < u) then t = slot x i q else (ofLex t).1 = true := by sorry

theorem active_blank (u : ℕ) (d : Bool) :
    active u d (blank m b) = false := by sorry

theorem token_sum (x : Layout m b) (u : ℕ) (i : Fin m) (f : Token m b → ℕ)
    (h : ∀ y, (ofLex y).1 = true → f y = 0) :
    (∑ p ∈ Finset.range (x.len i), f (token u false (entry x i p))) +
    (∑ p ∈ Finset.range (x.len i), f (token u true (entry x i p))) =
    if eligible x u i then ∑ p ∈ Finset.range u, f (slot x i p) else 0 := by sorry

theorem capacity_le (m : ℕ) : 2*m ≤ count (2*m) := by sorry

theorem stream_sum (x : Layout m b) (u : ℕ) (f : Token m b → ℕ)
    (h : ∀ y, (ofLex y).1 = true → f y = 0) :
    ∑ i ∈ Finset.range (count (2*m)), f (stream u x i) =
      ∑ i, if eligible x u i then ∑ p ∈ Finset.range u, f (slot x i p) else 0 := by sorry

end FourierSchur.Capacity

end
end

-- Linear Occupation Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # E.2. One sorted array suffices

The j-th largest count, incremented by one, is at most 2m/j.
Consequently its preparation needs only the low q-floor(log₂(j)) bits.
Every dyadic group costs at most 2 · 2^q in total. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.LinearOccupationSort
open Finset
variable {m : ℕ}

def bits (m : ℕ) := Nat.clog 2 (2*m)

def rank (i : Fin m) := m-i.val

def group (i : Fin m) := Nat.log 2 (rank i)

def localBits (i : Fin m) := bits m - group i

theorem bits_bound (m : ℕ) : 2*m ≤ 2^bits m := by sorry

theorem bits_upper_pos (hm : 0 < m) : 2^bits m ≤ 4*m := by sorry

theorem rank_pos (i : Fin m) : 0 < rank i := by sorry

theorem rank_lower (i : Fin m) : 2^group i ≤ rank i := by sorry

theorem group_bound (i : Fin m) : group i ≤ bits m := by sorry

theorem local_le (i : Fin m) : localBits i ≤ bits m := by sorry

theorem local_size (i : Fin m) : 2^bits m = 2^localBits i * 2^group i := by sorry

theorem fits (x : Fin m → ℕ) (h : Monotone x) (hx : ∑ i, x i ≤ m) (i : Fin m) :
    x i + 1 ≤ 2^localBits i := by sorry

def level (i : Fin m) : Fin (bits m+1) := ⟨group i,Nat.lt_succ_of_le (group_bound i)⟩

theorem size_level (l : Fin (bits m+1)) :
    #{i : Fin m | level i = l} ≤ 2^(l.val+1) := by sorry

theorem level_cost (hm : 0 < m) (l : Fin (bits m+1)) :
    (∑ i : Fin m with level i = l, 2^localBits i) ≤ 8*m := by sorry

theorem budget_pos (hm : 0 < m) : (∑ i : Fin m, 2^localBits i) ≤ (bits m + 1)*(8*m) := by sorry

end FourierSchur.LinearOccupationSort

end
/-! # E.2. Parallel preparation, stable sorting with payload-independent addresses

The inverse sorts by the saved positions. Thus the payload can change while
the array is in rank order. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.LinearOccupationSort
open BitCircuit RoutingCircuit RoutingNetwork RoutingRecord StableRouting
variable {A B : Type} [LinearOrder A] [Inhabited A] [Encoding A]
variable [LinearOrder B] [Inhabited B] [Encoding B] {m p q : ℕ}

abbrev PairArray (m : ℕ) (A B : Type) := (Fin m → B) × (Fin m → A)
abbrev Packet (m : ℕ) (A B : Type) := A ×ₗ (Fin (m+1) ×ₗ B)

def mark (x : PairArray m A B) (i : Fin m) : Packet m A B :=
  toLex (x.2 i,toLex (i.castSucc,x.1 i))

def label (x : PairArray m A B) (n : ℕ) : Packet m A B :=
  if h : n < m then mark x ⟨n,h⟩ else default

def item (x : PairArray m A B) := Primitives.pad m (label x)

def arrange (x : PairArray m A B) :=
  ((x.1 ∘ Tuple.sort x.2,x.2 ∘ Tuple.sort x.2),
    fun i => (Tuple.sort x.2 i).castSucc)

omit [Encoding A] [Encoding B] in
theorem sorted (hm : 0 < m) (x : PairArray m A B) (i : Fin m) :
    (network m).run (item x) i.val = ↑(mark x (Tuple.sort x.2 i)) := by sorry

omit [LinearOrder A] [LinearOrder B] in
theorem pad (m : ℕ) : From (fun x : PairArray m A B => x)
    (fun x => take (count m) (item x)) (count m*4) := by sorry

def sortBill (m p q a b : ℕ) :=
  count m*4 + (network m).cost *
    (5*((2*1+(2*p+(2*(4*Nat.clog 2 (m+1)+5)+q+2)+2)+2)+(1+(a+(Nat.clog 2 (m+1)+b)))*3))

abbrev Sorted (m : ℕ) (A B : Type) :=
  (Fin (count m) → WithTop (Packet m A B)) × Primitives.LogBits (network m).cost

def records (x : PairArray m A B) : Sorted m A B :=
  (take (count m) ((network m).run (item x)),(network m).trace (item x))

theorem readout (hm : 0<m) :
    From (records (m:=m) (A:=A) (B:=B)) arrange 0 := by sorry

theorem route (hm : 0 < m) (ha : Compare A p) (hb : Compare B q) :
    From (fun x : PairArray m A B => x) arrange (sortBill m p q (width A) (width B)) := by sorry

scoped instance wordOrder (q : ℕ) : LinearOrder (BitVec q) :=
  LinearOrder.lift' BitVec.toNat (fun _ _ h => BitVec.toNat_inj.mp h)

theorem wordCompare (q : ℕ) : Compare (BitVec q) (4*q+5) := by sorry

theorem recover (σ : Equiv.Perm (Fin m)) :
    Tuple.sort (fun i => (σ i).castSucc) = σ.symm := by sorry

abbrev Data (m b n : ℕ) := PairArray m (BitVec b) (BitVec n)
abbrev Target (m b n t : ℕ) := (((Fin m → BitVec n) × BitVec t) ×
  (Fin m → BitVec b)) × ((Fin m → BitVec b) × (Fin m → Fin (m+1)))

def sortedData (t : ℕ) (x : Data m p q) : Target m p q t :=
  ((((arrange x).1.1,0),(arrange x).1.2),(x.2,(arrange x).2))

def front (m b n : ℕ) := sortBill m (4*b+5) (4*n+5) b n
def back (m n : ℕ) := sortBill m (4*Nat.clog 2 (m+1)+5) (4*n+5) (Nat.clog 2 (m+1)) n

theorem forward (hm : 0 < m) (b n t : ℕ) :
    From (fun x : Data m b n => x) (sortedData t) (front m b n+2) := by sorry

theorem backward (hm : 0 < m) (b n t : ℕ) :
    From (sortedData (m:=m) (p:=b) (q:=n) t) (fun x => x) (back m n) := by sorry

def cost (m b n t : ℕ) :=
  192*(front m b n+2+back m n)+width (Data m b n)+width (Target m b n t)

theorem physical_pos (hm : 0 < m) (b n t : ℕ) :
    PhysicalRouting.Reversible (fun x : Data m b n => x) (sortedData t) (cost m b n t) := by sorry

theorem bits_upper (hm : 1 < m) : 2^bits m ≤ 4*m := by sorry

theorem budget (hm : 1 < m) : (∑ i : Fin m, 2^localBits i) ≤ (bits m + 1)*(8*m) := by sorry

theorem physical (hm : 1 < m) (b n t : ℕ) :
    PhysicalRouting.Reversible (fun x : Data m b n => x) (sortedData t) (cost m b n t) := by sorry

end FourierSchur.LinearOccupationSort

end
end

-- Restore Routing
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.5. The saved trace routes an arbitrary new payload from sorted
positions to the original input positions. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.StableRouting
open FourierSchur.RoutingCircuit FourierSchur.RoutingNetwork
open FourierSchur.BitCircuit (Encoding)
namespace FourierSchur.RestoreRouting

variable {A B : Type} {a b m n : ℕ}

theorem source (t : Primitives.Net n) (w : Primitives.LogBits t.cost) (i : ℕ) (hi : i < n) :
    ∃ j, j < n ∧ ∀ (B : Type) (z : ℕ → B), t.undo w z i = z j := by sorry

def restore (x : Data a b m) (z : ℕ → B) : Fin m → B :=
  take m ((network m).undo (result x).2 z)

theorem restore_perm (x : Data a b m) (z : ℕ → B) (σ : Equiv.Perm (Fin m))
    (hσ : ∀ i : Fin m, (result x).1 ⟨i.val, i.isLt.trans_le (Primitives.width_clog m)⟩ =
      ↑(tag x (σ i).val)) (j : Fin m) :
    restore x z (σ j) = z j.val := by sorry

theorem restore_cost [Encoding A] [Encoding B]
    (u : Data a b m → A) (z : Data a b m → ℕ → B)
    (hz : From u (fun x => take (count m) (z x)) 0)
    (ht : From u (fun x => (result x).2) 0) :
    From u (fun x => restore x (z x)) ((network m).cost * (4*(BitCircuit.width B*3))) := by sorry

end FourierSchur.RestoreRouting

end
end

-- Sign Post Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.4. Reading a little-endian field of a Fourier register -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.SignPostRead
open Model GateBounds FourierCode RoutingCircuit
open BitCircuit (HasCost)

variable {n : ℕ} {X : Type}

/-- Read by fixed wiring, including for bit strings outside the code space. -/
def readAt (i : Fin (n*4+1)) (x : Bits ((n*4+1)*bits (n+1))) : BitVec (bits (n+1)) :=
  BitVec.ofFin ((Equiv.ofBijective _ (UniformDigitPhase.bits_bijective (bits (n+1)))).symm
    fun j => x (finProdFinEquiv (i,j)))

theorem readAt_bit (i : Fin (n*4+1)) (x : Bits ((n*4+1)*bits (n+1)))
    (j : Fin (bits (n+1))) :
    (readAt i x).getLsbD j.val = x (finProdFinEquiv (i,j)) := by sorry

theorem readAt_cost (i : Fin (n*4+1)) : HasCost (readAt i) 0 := by sorry

theorem read (v : X → FourierCode.Frame n) (i : Fin (n*4+1)) :
    From (fun x => pack n _ (fields (v x))) (fun x => toBits (fields (v x) i)) 0 := by sorry

end FourierSchur.SignPostRead

end
end

-- Uniform Digit Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Fixed-point amplification with a real success amplitude
A phase of π/3 amplifies success, but leaves an input-dependent phase.
Coherently averaging with the conjugate phase removes that dependence.
The exact clean-block recurrence is a real cubic. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.UniformDigitCore
open Model NandCompiler RoutingRecord UniformDigitPhase UniformDigitCoin
open scoped InnerProductSpace ComplexConjugate
variable {w m : ℕ}

abbrev Tag (w : ℕ) := Word w × Bits w
abbrev size (w m : ℕ) := w+w+w+m

def tag (x : Word w) : Tag w := (x,Fisher.widthFlag x)
def spot (t : Tag w) (y : Word w) (m : ℕ) : Bits (size w m) := key t.1 t.2 y (zeros m)
def input (t : Tag w) (m : ℕ) := ket (spot t 0 m)
def column (c : Circuit (size w m)) (t : Tag w) := run c (input t m)

theorem keys_surj (s : Bits (size w m)) : ∃ (t : Tag w) (y : Word w) (b : Bits m), key t.1 t.2 y b = s := by sorry

theorem key_eq (s t : Tag w) (x y : Word w) (b : Bits m) :
    key s.1 s.2 x b = spot t y m ↔ s = t ∧ x = y ∧ b = zeros m := by sorry

theorem spot_succ (t : Tag w) (y : Word w) (m : ℕ) :
    spot t y (m+1) = join (spot t y m) (zeros 1) := by sorry

theorem ket_read {n : ℕ} (i : Bits n) (ψ : Space n) : ⟪ket i,ψ⟫_ℂ = ψ i := by sorry

theorem read_ket {n : ℕ} (i : Bits n) (ψ : Space n) : ⟪ψ,ket i⟫_ℂ = conj (ψ i) := by sorry

def CleanCols (c : Circuit (size w m)) : Prop :=
  ∀ (s t : Tag w), t ≠ s → ∀ y, y ≤ t.1 → column c s (spot t y m) = 0

def FlatCols (c : Circuit (size w m)) (a : Word w → ℝ) : Prop :=
  ∀ x y, y ≤ x → column c (tag x) (spot (tag x) y m) = (a x : ℂ)

def mark (w m : ℕ) (z : ℂ) (good : Bool) (c : Circuit (size w m)) : Prop :=
  ∀ (ψ : Space (size w m)) (s : Tag w) (y : Word w) (t : Bits m),
    run c ψ (key s.1 s.2 y t) = if (t = zeros m ∧ (if good then y ≤ s.1 else y.val = 0))
      then z * ψ (key s.1 s.2 y t) else ψ (key s.1 s.2 y t)

def marked (c : Circuit (size w m)) (s : Tag w) : Space (size w m) :=
  ∑ y ∈ Finset.Iic s.1, column c s (spot s y m) • ket (spot s y m)

theorem marked_at (c : Circuit (size w m)) (s t : Tag w) (x : Word w) (b : Bits m) :
    marked c s (key t.1 t.2 x b) =
      if t = s ∧ x ≤ s.1 ∧ b = zeros m then column c s (spot s x m) else 0 := by sorry

theorem apply_good {c f : Circuit (size w m)} {z : ℂ} (h : CleanCols c)
    (hf : mark w m z true f) (s : Tag w) :
    run f (column c s) = column c s + (z-1) • marked c s := by sorry

def mass (c : Circuit (size w m)) (s : Tag w) : ℂ :=
  ∑ y ∈ Finset.Iic s.1, column c s (spot s y m) * conj (column c s (spot s y m))

theorem inner_marked {c : Circuit (size w m)} (h : CleanCols c) (s t : Tag w) :
    ⟪column c t, marked c s⟫_ℂ = if s = t then mass c s else 0 := by sorry

theorem inner_columns (c : Circuit (size w m)) (s t : Tag w) :
    ⟪column c t, column c s⟫_ℂ = if s = t then 1 else 0 := by sorry

theorem phase_zero {f : Circuit (size w m)} {z : ℂ} (s : Tag w)
    (hf : mark w m z false f) (ψ : Space (size w m)) (a : ℂ)
    (he : ∀ t : Tag w, ψ (spot t 0 m) = if s = t then a else 0) :
    run f ψ = ψ + ((z-1)*a) • input s m := by sorry

theorem back_at {c f : Circuit (size w m)} {z : ℂ} (h : CleanCols c)
    (hf : mark w m z true f) (s t : Tag w) :
    run (dagger c) (run f (column c s)) (spot t 0 m) =
      if s = t then 1+(z-1)*mass c s else 0 := by sorry

def branch (c f h b : Circuit (size w m)) : Circuit (size w m) :=
  c ++ f ++ dagger c ++ h ++ c ++ b

def factor (z p : ℂ) : ℂ := -z * (z + (z-1)*(1+(z-1)*p))

theorem branch_at {c f g b : Circuit (size w m)} {z : ℂ} (h : CleanCols c)
    (hf : mark w m z true f) (hg : mark w m z false g) (hb : mark w m (-z) true b)
    (s t : Tag w) (y : Word w) (hy : y ≤ t.1) :
    column (branch c f g b) s (spot t y m) =
      factor z (mass c s) * column c s (spot t y m) := by sorry

def root : ℂ := (1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2

theorem root_sum : root + conj root = 1 := by sorry

theorem root_norm : ‖root‖ = 1 := by sorry

theorem root_times : root * conj root = 1 := by sorry

theorem factors (p : ℂ) : (factor root p + factor (conj root) p) / 2 = (3-p)/2 := by sorry

theorem mass_flat {c : Circuit (size w m)} {a : Word w → ℝ}
    (ha : FlatCols c a) (x : Word w) :
    mass c (tag x) = (((x.val:ℝ)+1) * a x ^ 2 : ℝ) := by sorry

def HasMarks (w m : ℕ) : Prop :=
  ∀ (z : ℂ), ‖z‖ = 1 → ∀ good : Bool, ∃ f : Circuit (size w m),
    f.length ≤ 1000 * (w+m+1)^6 ∧ mark w m z good f

theorem one_branch {c : Circuit (size w m)} (h : CleanCols c) (hp : HasMarks w m)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ d : Circuit (size w m), d.length ≤ 3*c.length + 3000*(w+m+1)^6 ∧
      ∀ (s t : Tag w) y, y ≤ t.1 → column d s (spot t y m) =
        factor z (mass c s) * column c s (spot t y m) := by sorry

def raise (a : Word w → ℝ) (x : Word w) : ℝ :=
  (3-((x.val:ℝ)+1) * a x ^ 2)/2 * a x

theorem amplify {c : Circuit (size w m)} {a : Word w → ℝ} (h : CleanCols c)
    (ha : FlatCols c a) (hp : HasMarks w m) :
    ∃ d : Circuit (size w (m+1)), d.length ≤ 44*(3*c.length+3000*(w+m+1)^6)+2 ∧
      CleanCols d ∧ FlatCols d (raise a) := by sorry

end FourierSchur.UniformDigitCore

end
end

-- Uniform Digit Start
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Width-controlled Hadamards for an inclusive binary bound
For the retained upper bound x, only the low ⌈log₂(x+1)⌉ qubits receive
a Hadamard. All branches use the same circuit. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.UniformDigitStart
open Model NandCompiler RoutingRecord UniformDigitPhase UniformDigitCoin Control
open BinaryQFT (hadamard hAct hAct_at oneBit)
variable {w n a : ℕ}

theorem set_at (e : Layout n 1 a) (u : Bits 1) (x : Bits n) :
    pack e (splitBits e x).1 u = Function.update x (e (.inl 0)) (u 0) := by sorry

theorem controlledH (i j : Fin n) (hij : i ≠ j) :
    ∃ c : Circuit n, c.length = 1 ∧
      ∀ ψ : Space n, (∀ x : Bits n, x i = true → ψ x = 0) →
        ∀ x : Bits n, run c ψ x =
          if x j then ψ (Function.update x i false) / (Real.sqrt 2 : ℂ) else ψ x := by sorry

def raw (x f y : Bits w) := join (join x f) y
def dst (j : Fin w) := right (w+w) w j
def ctl (j : Fin w) := left (w+w) w (right w w j)

theorem raw_surj (s : Bits (w+w+w)) : ∃ x f y : Bits w, raw x f y = s := by sorry

theorem raw_up (x f y : Bits w) (j : Fin w) :
    Function.update (raw x f y) (dst j) false = raw x f (Function.update y j false) := by sorry

def Allowed (L : Finset (Fin w)) (f y : Bits w) : Prop :=
  ∀ i, y i = true → i ∈ L ∧ f i = true

theorem on_bit (L : Finset (Fin w)) (j : Fin w) (f y : Bits w) (hj : f j = true) :
    Allowed L f (Function.update y j false) ↔ Allowed (insert j L) f y := by sorry

theorem off_bit (L : Finset (Fin w)) (j : Fin w) (f y : Bits w) (hj : f j = false) :
    Allowed (insert j L) f y ↔ Allowed L f y := by sorry

def count (L : Finset (Fin w)) (f : Bits w) := (L.filter fun i => f i = true).card

theorem controlled_layer (L : Finset (Fin w)) :
    ∃ c : Circuit (w+w+w), c.length = L.card ∧
      ∀ x f u v y : Bits w, run c (ket (raw x f (zeros w))) (raw u v y) =
        if u = x ∧ v = f ∧ Allowed L f y then (Real.sqrt 2 : ℂ)⁻¹ ^ count L f else 0 := by sorry

def depth (x : Word w) : ℕ := Nat.clog 2 (x.val+1)
def scale (x : Word w) : ℝ := (Real.sqrt 2)⁻¹ ^ depth x

theorem depth_le (x : Word w) : depth x ≤ w := by sorry

theorem count_flags (x : Word w) :
    count Finset.univ (Fisher.widthFlag x) = depth x := by sorry

theorem allowed_le {x y : Word w} (hy : y ≤ x) :
    Allowed Finset.univ (Fisher.widthFlag x) (bits y) := by sorry

theorem scale_sq (x : Word w) :
    scale x ^ 2 = ((2 : ℝ)^depth x)⁻¹ := by sorry

theorem depth_bound (x : Word w) : 2^depth x ≤ 2 * (x.val+1) := by sorry

theorem scale_bound (x : Word w) :
    0 ≤ scale x ∧ 0 ≤ 1 - ((x.val:ℝ)+1) * scale x ^ 2 ∧
    1 - ((x.val:ℝ)+1) * scale x ^ 2 ≤ 1/2 := by sorry

theorem start (w : ℕ) :
    ∃ c : Circuit (w+w+w+0), c.length = w ∧
      (∀ (x u : Word w) (f v : Bits w), (u,v) ≠ (x,f) → ∀ y : Word w,
        run c (ket (key x f 0 (zeros 0))) (key u v y (zeros 0)) = 0) ∧
      ∀ x y : Word w, y ≤ x →
        run c (ket (key x (Fisher.widthFlag x) 0 (zeros 0)))
          (key x (Fisher.widthFlag x) y (zeros 0)) = (scale x : ℂ) := by sorry

end FourierSchur.UniformDigitStart

end
end

-- Uniform Pattern
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Ancilla-free phases on a partial assignment. An arbitrary family
of disjoint partial assignments can be combined by concatenation. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.UniformPattern
open Model NandCompiler RoutingRecord UniformDigitPhase
open scoped Classical

variable {w m n : ℕ}

def Realizes (p : Bits n → Prop) (z : ℂ) (b : ℕ) : Prop :=
  ∃ c : Circuit n, c.length ≤ b ∧
    ∀ (ψ : Space n) (s : Bits n), run c ψ s = if p s then z * ψ s else ψ s

theorem pattern (A : Fin n → Prop) (ha : ∃ i, A i) (v : Bits n)
    (p : Bits n → Prop) (hp : ∀ s, p s ↔ ∀ i, A i → s i = v i)
    (z : ℂ) (hz : ‖z‖ = 1) : Realizes p z (4*n^4) := by sorry

theorem union {ι : Type} (p : ι → Bits n → Prop) (z : ℂ) (b : ℕ)
    (hd : ∀ i j s, p i s → p j s → i = j)
    (h : ∀ i, Realizes (p i) z b) (S : Finset ι) :
    Realizes (fun s => ∃ i ∈ S, p i s) z (S.card*b) := by sorry

theorem reindex {c : Circuit n} {s y : Bits n} (h : run c (ket s) = ket y)
    (ψ : Space n) : run c ψ y = ψ s := by sorry

theorem conjugate {P Q : Bits n → Prop} (c : Circuit n)
    (h : ∀ s, ∃ y, run c (ket s) = ket y ∧ (P y ↔ Q s)) {z : ℂ} {b : ℕ}
    (hp : Realizes P z b) : Realizes Q z (b+2*c.length) := by sorry

def higher (x y : Bits w) (i : Fin w) : Prop :=
  x i = true ∧ y i = false ∧ ∀ j : Fin w, i < j → x j = y j

theorem higher_lt {x y : Word w} {i : Fin w} (h : higher (bits x) (bits y) i) : y < x := by sorry

theorem higher_iff (x y : Word w) : (∃ i, higher (bits x) (bits y) i) ↔ y < x := by sorry

end FourierSchur.UniformPattern

end
end

-- SK Flagged
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reindexing the target matrix to add the initialized flag -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKFlagged
open Model Generation FlagPhase Toffoli

variable {k p : ℕ}

def table (A : Numerators k) : Numerators (k+1) := fun i j =>
  let u := splitBits (layout k) i
  let v := splitBits (layout k) j
  if u.1 = v.1 then
    if u.1 0 then adjoint A u.2 v.2 else A u.2 v.2
  else (0,0)

theorem flagged_entry (U : UnitaryOn k) (i j : Bits (k+1)) :
    entry (k+1) (flagged U) i j =
      let u := splitBits (layout k) i
      let v := splitBits (layout k) j
      if u.1 = v.1 then
        if u.1 0 then entry k U.symm u.2 v.2 else entry k U u.2 v.2
      else 0 := by sorry

theorem accurate {U : UnitaryOn k} {A : Numerators k} (h : Accurate U A p) :
    Accurate (flagged U) (table A) p := by sorry

end FourierSchur.SKFlagged

end
end

-- SK Padding
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A harmless pair of inverse words gives a lower bound on the output length.
This keeps the cost of reading the original T-gate description polynomial
in the length of the output. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKPadding
open Library LibrarySynthesis Model SpecialNormalize EffectiveLibrary

variable {G : Alphabet} {n : ℕ}

theorem letter (hu : Universal G) : ∃ g : Gate (n+1), g.U ∈ G g.active := by sorry

theorem padding (hu : Universal G) (hc : Closed G) (T : ℕ) :
    ∃ P : Circuit (n+1), Allowed G P ∧ P.length = T * 2 ∧ ∀ x, run P x = x := by sorry

theorem pad {c d r : ℕ} (hu : Universal G) (hc : Closed G)
    (C : Circuit n) (D : Circuit (n+1)) (ha : Allowed G D)
    (hl : D.length ≤ C.length * (c * (1 + Nat.log 2 (C.length * (r+3)))^d))
    (he : Implements D (clean n 1) ((clean n 1).comp (run C).toLinearIsometry)
      (1 / ((r:ℝ)+3))) :
    ∃ D' : Circuit (n+1), Witness G (c+2) d r C D' := by sorry

end FourierSchur.SKPadding

end
end

-- SK Precision
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Precision schedule for finite synthesis

Two successive commutator steps at radii R(2m) and R(3m) double m.
This integer schedule uses no real rounding and does not assume any
effective rate in the density hypothesis.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKPrecision
open Library LibrarySynthesis

def radius (m : ℕ) : ℝ := 1 / (2000 * 2^m)
def depth (N : ℕ) := Nat.log 2 (1 + Nat.log 2 N)
def tol (j : ℕ) := radius (2 * 2^j) ^ 2

theorem pos (m : ℕ) : 0 < radius m := by sorry

theorem small (m : ℕ) : radius m ≤ 1 := by sorry

theorem step_le {m k : ℕ} (h : 2*k ≤ 3*m) :
    2000 * radius m ^ 3 ≤ radius k ^ 2 := by sorry

theorem first (j : ℕ) :
    2000 * radius (2 * 2^j) ^ 3 ≤ radius (3 * 2^j) ^ 2 := by sorry

theorem second (j : ℕ) :
    2000 * radius (3 * 2^j) ^ 3 ≤ tol (j+1) := by sorry

theorem counts (N : ℕ) : 1089^depth N ≤ (1 + Nat.log 2 N)^11 := by sorry

theorem bits (N : ℕ) : N ≤ 2^(2 * 2^depth N) := by sorry

theorem enough {N : ℕ} (hN : 0 < N) : tol (depth N) ≤ (1 / (N:ℝ)) / 4 := by sorry

theorem relax {G : Alphabet} {n b : ℕ} {ε η : ℝ} (h : Budget G n ε b)
    (he : ε ≤ η) : Budget G n η b := by sorry

end FourierSchur.SKPrecision

end
end

-- SK Step Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.6. Refining a circuit by a list of balanced commutators

The circuit for one commutator reuses the very same words to implement
both inverses. Errors from distinct commutators are added on the unit
sphere. The residual acts after the original approximation.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKStepCore
open Model Library LibrarySynthesis SpecialLibrary

variable {G : Alphabet} {n b : ℕ} {δ : ℝ}

theorem residual_det (hs : Special G) {C : Circuit n} (hC : Allowed G C)
    (U : UnitaryOn n) (hU : LinearMap.det U.toLinearEquiv.toLinearMap = 1) :
    LinearMap.det ((run C).symm.trans U).toLinearEquiv.toLinearMap = 1 := by sorry

theorem residual_error {U V : UnitaryOn n} (h : Near V U δ) (x : Space n) (hx : ‖x‖ = 1) :
    ‖(V.symm.trans U) x - x‖ ≤ δ := by sorry

theorem compile_pair (hG : Closed G) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : Budget G n (δ ^ 2) b) (p : UnitaryOn n × UnitaryOn n)
    (ha : LinearMap.det p.1.toLinearEquiv.toLinearMap = 1)
    (hb : LinearMap.det p.2.toLinearEquiv.toLinearMap = 1)
    (ea : ∀ x, ‖x‖ = 1 → ‖p.1 x - x‖ ≤ 4 * δ)
    (eb : ∀ x, ‖x‖ = 1 → ‖p.2 x - x‖ ≤ 4 * δ) :
    ∃ C : Circuit n, Allowed G C ∧ C.length ≤ 4 * b ∧
      Near (run C) (SKDecompose.comm p) (20 * δ ^ 3) := by sorry

theorem compile_list (hG : Closed G) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : Budget G n (δ ^ 2) b) (l : List (UnitaryOn n × UnitaryOn n))
    (hl : ∀ p ∈ l, SKDecompose.Good δ p) :
    ∃ C : Circuit n, Allowed G C ∧ C.length ≤ l.length * (4 * b) ∧
      Near (run C) (SKDecompose.run l) (l.length * (20 * δ ^ 3)) := by sorry

/-- Append the compiled correction, including both the decomposition
error and the error from approximating all of its factors. -/
theorem postcorrect (hG : Closed G) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : Budget G n (δ ^ 2) b) {C : Circuit n} (hC : Allowed G C) (lc : C.length ≤ b)
    (U : UnitaryOn n) (l : List (UnitaryOn n × UnitaryOn n))
    (hl : ∀ p ∈ l, SKDecompose.Good δ p)
    (he : Near ((run C).symm.trans U) (SKDecompose.run l) (l.length * (100 * δ ^ 3))) :
    ∃ D : Circuit n, Allowed G (C ++ D) ∧ (C ++ D).length ≤ (1 + 4 * l.length) * b ∧
      Near (run (C ++ D)) U (l.length * (120 * δ ^ 3)) := by sorry

/-- Uniform constants for all three small register sizes. -/
theorem small_registers (hn : 1 ≤ n) (hn' : n ≤ 3) (hδ : 0 < δ)
    (h : Budget G n ((↑(2 ^ n - 1 : ℕ) : ℝ) * (120 * δ ^ 3)) ((1 + 4 * (2 ^ n - 1)) * b)) :
    Budget G n (2000 * δ ^ 3) (33 * b) := by sorry

end FourierSchur.SKStepCore

end
end

-- Fock Schrodinger
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The polynomial times Gaussian domain in the position representation
The coordinate map is an inner-product preserving linear equivalence
onto the full algebraic span of polynomial times Gaussian functions.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockSchrodinger

open FourierSchur.Fock FourierSchur.Oscillator FourierSchur.FockFields
open FourierSchur.FockPolynomial FourierSchur.FockCoordinate FourierSchur.FockFaithful
open FourierSchur.FockInner FourierSchur.FockWords FourierSchur.FockCoupling
open FourierSchur.FockInteraction FourierSchur.FockReadout FourierSchur.Collective
open MeasureTheory
open scoped Classical

variable {X M : Type*} [Fintype M]

def operator (a : Op (Joint X M)) : Module.End ℂ (domain X M) :=
  (coordinateEquiv X M).conj (act a)

theorem operator_apply (a : Op (Joint X M)) (v : Vec (Joint X M)) :
    operator a (coordinateEquiv X M v) = coordinateEquiv X M (act a v) := by sorry

theorem product (a b : Op (Joint X M)) :
    operator (a * b) = operator a * operator b := by sorry

theorem coordinate_star [Fintype X] (a : Op (Joint X M)) (f h : domain X M) :
    (∑ x, ∫ q, star ((operator a f).val x q) * h.val x q) =
      ∑ x, ∫ q, star (f.val x q) * (operator (star a) h).val x q := by sorry

theorem isometric [Fintype X] (v w : Vec (Joint X M)) :
    (∑ x, ∫ q, star ((coordinateEquiv X M v).val x q) * (coordinateEquiv X M w).val x q) =
      inner ℂ (FourierSchur.FockDomain.inclusion _ v) (FourierSchur.FockDomain.inclusion _ w) := by sorry

section Real
variable [DecidableEq M]

theorem multiplication (m : M) (f : domain X M) (x : X) (q : M → ℝ) :
    (operator (position m) f).val x q = (q m : ℂ) * f.val x q := by sorry

theorem differentiation (m : M) (f : domain X M) (x : X) (q : M → ℝ) :
    (operator (momentum m) f).val x q =
      -Complex.I * deriv (fun t => f.val x (Function.update q m t)) (q m) := by sorry

theorem differentiable (m : M) (f : domain X M) (x : X) (q : M → ℝ) :
    DifferentiableAt ℝ (fun t => f.val x (Function.update q m t)) (q m) := by sorry

end Real

variable {S : Type*} {g r : ℕ}

def dataVacuum (v : WordSpace S (Letters g r)) : domain (Data S g r) (Entry g r × Bool) :=
  coordinateEquiv _ _ (embed (0 : Occupation g r) v)

theorem initial_function (v : WordSpace S (Letters g r)) (x : S → Letters g r)
    (q : Entry g r × Bool → ℝ) :
    (dataVacuum v).val (Sum.inl ∘ x) q = v x * vacuumFunction q := by sorry

theorem support_initial (v : WordSpace S (Letters g r)) (x : Data S g r)
    (hx : ¬clean x) (q : Entry g r × Bool → ℝ) : (dataVacuum v).val x q = 0 := by sorry

/-- Equation (7.5) on the polynomial times Gaussian domain. -/
theorem lemma_7_2_coordinates [DecidableEq S] (hr : r ≠ 0)
    (s t : Finset S) (hst : Disjoint s t) (d : Bool) (v : WordSpace S (Letters g r)) :
    operator (coupling g r s t d) (dataVacuum v) = dataVacuum (target s t d v) := by sorry

end FourierSchur.FockSchrodinger

end
end

-- Phase Taylor Hecke
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The real reference columns in Lemma 6.4

Complex conjugation commutes with the Hecke realization because both generator
families are real. This fixes every tableau matrix unit. The positive square
root in the normalization fixes its sign continuously through t = 1.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
namespace FourierSchur.PhaseTaylorHecke

open Tableaux HeckeTensor HeckeEncoding Matrix

variable {k d : ℕ} {s : Shape k} {t : ℝ}

theorem generator_real (t : ℝ) (k d i : ℕ) :
    (starRingEnd ℂ).mapMatrix (family t k d i) = family t k d i := by sorry

theorem form_real (t : ℝ) (k i : ℕ) (s : Shape k) :
    (starRingEnd ℂ).mapMatrix (HeckeForm.family t k i s) = HeckeForm.family t k i s := by sorry

theorem realization_conj (T : Realization k d) (ht : 0 < t) (A : Blocks k) :
    (starRingEnd ℂ).mapMatrix (T.L t A) = T.L t (fun s => (starRingEnd ℂ).mapMatrix (A s)) := by sorry

theorem unit_real (T : Realization k d) (ht : 0 < t) (P Q : SYT s) (x y : Word k d) :
    conj (T.L t (unit P Q) x y) = T.L t (unit P Q) x y := by sorry

theorem W_entry (T : Realization k d) (t : ℝ) (v : Fin d → ℝ)
    (i : Word k d × Word k d) (x : Labels k d) :
    W T t v i x = (↑(Real.sqrt (Z x.1.val v)) : ℂ)⁻¹ *
      (T.L t (unit x.2.1 x.2.2) i.1 i.2 * ∏ j, (v (i.2 j) : ℂ)) := by sorry

theorem W_real (T : Realization k d) (ht : 0 < t) (x : Labels k d) :
    star (fun i => W T t (principal t d) i x) = (fun i => W T t (principal t d) i x) := by sorry

theorem principal_cont (d : ℕ) (u : Fin d) :
    ContinuousOn (fun t : ℝ => principal t d u) (Set.Ioi 0) := by sorry

theorem normalization_cont (s : Shape k) (d : ℕ) :
    ContinuousOn (fun t : ℝ => Z s (principal t d)) (Set.Ioi 0) := by sorry

theorem W_continuous_pos (T : Realization k d) (x : Labels k d) :
    ContinuousOn (fun t : ℝ => fun i => W T t (principal t d) i x) (Set.Ioi 0) := by sorry

theorem W_continuous (T : Realization k d) (x : Labels k d) :
    ContinuousOn (fun h : ℝ => fun i => W T (Real.exp (-Real.pi*h))
      (principal (Real.exp (-Real.pi*h)) d) i x) (Set.Icc (-1:ℝ) 0) := by sorry

theorem W_norm (T : Realization k d) (ht : 0 < t) (x : Labels k d) :
    (∑ i, ‖W T t (principal t d) i x‖ ^ 2) = 1 := by sorry

theorem columns_error {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {U V : Matrix ι κ ℂ} (hV : Vᴴ * V = 1) {ε : ℝ}
    (he : ∀ j : κ, ∃ z : ℂ, (fun i => U i j) = z • (fun i => V i j) ∧ ‖z - 1‖ ≤ ε)
    (x : κ → ℂ) :
    (∑ i, ‖(U *ᵥ x - V *ᵥ x) i‖ ^ 2) ≤ ε^2 * ∑ j, ‖x j‖^2 := by sorry

end FourierSchur.PhaseTaylorHecke

end
end

-- Integral Highest
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Integral torus weights, dominance, and distinctness of the determinant
twists used in the exterior-power rule. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
open FourierSchur.Tableaux FourierSchur.LaurentCharacter FourierSchur.HighestWeight
open FourierSchur.IntegralWeight
namespace FourierSchur.IntegralHighest

variable {d : ℕ}

def WeightSpace {l : Fin d → ℤ} {hl : Antitone l} (a : Fin d → ℤ) (w : Label l hl → ℂ) : Prop :=
  ∀ (v : Fin d → ℂ) (hv : ∀ i, ‖v i‖ = 1),
    rep l hl ⟨Matrix.diagonal v,diagonal_unitary v hv⟩ w = (∏ i, v i ^ a i) • w

theorem nonzero (x : Fin d → ℂ) (hx : ∀ i, ‖x i‖ = 1) (i : Fin d) : x i ≠ 0 := by sorry

theorem characters (a b : Fin d → ℤ)
    (h : ∀ (x : Fin d → ℂ), (∀ i, ‖x i‖ = 1) →
      ∏ i, x i ^ a i = ∏ i, x i ^ b i) : a = b := by sorry

def basisWeight {l : Fin d → ℤ} {hl : Antitone l} (G : Label l hl) (i : Fin d) :=
  (weight G i : ℤ) - shift l

theorem diagonal_action {l : Fin d → ℤ} {hl : Antitone l}
    (w : Label l hl → ℂ) (G : Label l hl) (x : Fin d → ℂ) (hx : ∀ i, ‖x i‖ = 1) :
    rep l hl ⟨Matrix.diagonal x,diagonal_unitary x hx⟩ w G =
      (∏ i, x i ^ basisWeight G i) * w G := by sorry

theorem basis_has_weight {l : Fin d → ℤ} {hl : Antitone l} (G : Label l hl) :
    WeightSpace (basisWeight G) (e G) := by sorry

theorem highest_weight_space (l : Fin d → ℤ) (hl : Antitone l) :
    WeightSpace l (e (highest _ (height_bound l hl))) := by sorry

theorem support {l a : Fin d → ℤ} {hl : Antitone l} {w : Label l hl → ℂ}
    (hw : WeightSpace a w) (G : Label l hl) (hG : w G ≠ 0) : basisWeight G = a := by sorry

theorem dominance {l a : Fin d → ℤ} {hl : Antitone l} {w : Label l hl → ℂ}
    (hw : WeightSpace a w) (hne : w ≠ 0) (j : Fin d) :
    ∑ i ∈ Finset.Iic j, a i ≤ ∑ i ∈ Finset.Iic j, l i := by sorry

theorem equiv_dominance {a b : Fin d → ℤ} {ha : Antitone a} {hb : Antitone b}
    (f : (rep a ha).Equiv (rep b hb)) (j : Fin d) :
    ∑ i ∈ Finset.Iic j, a i ≤ ∑ i ∈ Finset.Iic j, b i := by sorry

theorem weight_unique {a b : Fin d → ℤ} {ha : Antitone a} {hb : Antitone b}
    (f : (rep a ha).Equiv (rep b hb)) : a = b := by sorry

end FourierSchur.IntegralHighest

end
end

-- Design Walk Lipschitz
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Approximation modulo scalar gives a balanced-moment net -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.DesignWalk
open Model (UnitaryOn Bits difference)
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {t d b : ℕ}

theorem rotate_diff {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : G →* (E ≃ₗᵢ[ℂ] E)) {A B R D : G} (h : A*R=B*R*D) (x : E) :
    ‖ρ A (ρ R x) - ρ B (ρ R x)‖ = ‖ρ D x - x‖ := by sorry

theorem relative_diag (A B : Haar.Group d) :
    ∃ (R D : Haar.Group d) (z : Fin d → ℂ),
      (∀ j, ‖z j‖ = 1) ∧ D.val = Matrix.diagonal z ∧ A*R = B*R*D := by sorry

theorem matrix_distance (U V : UnitaryOn b) (x : EuclideanSpace ℂ (Fin (2^b))) :
    ‖matrixEquiv _ (asMatrix b U) x - matrixEquiv _ (asMatrix b V) x‖ ≤
      ‖difference U V‖ * ‖x‖ := by sorry

theorem diagonal_distance (D : Haar.Group d) (z : Fin d → ℂ)
    (hD : D.val = Matrix.diagonal z) (j : Fin d) :
    ‖matrixEquiv _ D (EuclideanSpace.single j 1) - EuclideanSpace.single j 1‖ =
      ‖z j - 1‖ := by sorry

theorem rep_lipschitz (t : ℕ) (U V : UnitaryOn b) (x : Space t (2^b)) :
    ‖rep t _ (asMatrix b U) x - rep t _ (asMatrix b V) x‖ ≤
      2*(t:ℝ)*‖difference U V‖*‖x‖ := by sorry

theorem rep_phase (t : ℕ) (U V : UnitaryOn b) (z : ℂ) (hz : ‖z‖ = 1)
    (he : ∀ x, V x = z • U x) : rep t _ (asMatrix b V) = rep t _ (asMatrix b U) := by sorry

end FourierSchur.DesignWalk

end
end

-- Small Fourier Grow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma A.7. Extend a standard tableau by an arbitrary addable box.
The old entries are unchanged, and deletion of the maximum inverts extension. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallFourier
open Tableaux Finset
open scoped Classical
variable {k : ℕ} {μ : Shape k} {s : Shape (k+1)}

def old (h : Covers μ s) (c : Cell μ) : Cell s :=
  ⟨YoungPrefix.liftPos (Nat.le_succ k) c.val, h _ c.property⟩

theorem old_injective (h : Covers μ s) : Function.Injective (old h) := by sorry

theorem old_lt (h : Covers μ s) {a b : Cell μ} : old h a < old h b ↔ a < b := by sorry

theorem exists_extra (h : Covers μ s) :
    ∃ x : Cell s, ∀ y : Cell s, y = x ↔ ¬ ∃ c, old h c = y := by sorry

def extra (h : Covers μ s) : Cell s := (exists_extra h).choose

theorem old_ne_extra (h : Covers μ s) (c : Cell μ) : old h c ≠ extra h := by sorry

theorem extra_new (h : Covers μ s) : ∀ p ∈ μ.val,
    YoungPrefix.liftPos (Nat.le_succ k) p ≠ (extra h).val := by sorry

theorem cell_cases (h : Covers μ s) (y : Cell s) : (∃ c, old h c = y) ∨ y = extra h := by sorry

theorem extra_not_le (h : Covers μ s) (b : Cell μ) : ¬ extra h ≤ old h b := by sorry

def number (h : Covers μ s) (P : SYT μ) : Fin (k+1) → Cell s :=
  Fin.lastCases (extra h) (fun i => old h (P.val.symm i))

theorem number_cast (h : Covers μ s) (P : SYT μ) (i : Fin k) :
    number h P i.castSucc = old h (P.val.symm i) := by sorry

theorem number_last (h : Covers μ s) (P : SYT μ) :
    number h P (Fin.last k) = extra h := by sorry

def order (h : Covers μ s) (P : SYT μ) : Fin (k+1) ≃ Cell s :=
  Equiv.ofBijective (number h P) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by rw [Fintype.card_fin, Fintype.card_coe, s.property.1]⟩
    intro i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · exact fun _ => rfl
    · rw [number_last, number_cast]
      exact fun e => False.elim (old_ne_extra h _ e.symm)
    · rw [number_last, number_cast]
      exact fun e => False.elim (old_ne_extra h _ e)
    · rw [number_cast, number_cast]
      exact fun e => congrArg Fin.castSucc (P.val.symm.injective (old_injective h e)))

theorem order_old (h : Covers μ s) (P : SYT μ) (b : Cell μ) :
    (order h P).symm (old h b) = (P.val b).castSucc := by sorry

theorem order_extra (h : Covers μ s) (P : SYT μ) :
    (order h P).symm (extra h) = Fin.last k := by sorry

def grow (h : Covers μ s) (P : SYT μ) : SYT s := by
  refine ⟨(order h P).symm, ?_⟩
  intro a b hab
  rcases cell_cases h a with ⟨a,rfl⟩|rfl <;> rcases cell_cases h b with ⟨b,rfl⟩|rfl
  · rw [order_old, order_old]
    exact P.property ((old_lt h).mp hab)
  · rw [order_old, order_extra]
    exact (P.val a).isLt
  · exact False.elim (extra_not_le h b hab.le)
  · exact False.elim (lt_irrefl _ hab)

theorem grow_old (h : Covers μ s) (P : SYT μ) (b : Cell μ) :
    (grow h P).val (old h b) = (P.val b).castSucc := by sorry

theorem grow_extra (h : Covers μ s) (P : SYT μ) :
    (grow h P).val (extra h) = Fin.last k := by sorry

theorem grow_inv (h : Covers μ s) (P : SYT μ) (i : Fin k) :
    (grow h P).val.symm i.castSucc = old h (P.val.symm i) := by sorry

theorem grow_inv_last (h : Covers μ s) (P : SYT μ) :
    (grow h P).val.symm (Fin.last k) = extra h := by sorry

theorem grow_last_new (h : Covers μ s) (P : SYT μ) : ∀ p ∈ μ.val,
    YoungPrefix.liftPos (Nat.le_succ k) p ≠ ((grow h P).val.symm (Fin.last k)).val := by sorry

theorem grow_injective (h : Covers μ s) : Function.Injective (grow h) := by sorry

theorem prefix_grow (h : Covers μ s) (P : SYT μ) :
    YoungPrefix.shape (Nat.le_succ k) (grow h P) = μ := by sorry

theorem pred_cover (T : SYT s) : Covers (YoungPrefix.shape (Nat.le_succ k) T) s := by sorry

theorem grow_preceding (T : SYT s) :
    grow (pred_cover T) (YoungPrefix.path (Nat.le_succ k) T) = T := by sorry

end FourierSchur.SmallFourier

end
end

-- Grid Amplification
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix E.1. Success-angle bounds and accuracy of amplitude amplification -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Real
open scoped InnerProductSpace
namespace FourierSchur.GridAmplification
open FourierSchur.GridSampling FourierSchur.Errors

def angle (p : ℕ) : ℝ := π / (4*p + 2)

theorem angle_bounds {p : ℕ} (hp : 1 ≤ p) :
    0 ≤ angle p ∧ angle p ≤ π/6 ∧ (2*p+1)*angle p = π/2 := by sorry

theorem sin_bounds {p : ℕ} (hp : 1 ≤ p) :
    0 ≤ sin (angle p) ∧ sin (angle p) ≤ (p:ℝ)⁻¹ := by sorry

theorem success_modulus {p : ℕ} (hp : 1 ≤ p) {V : ℝ} (hV : V ≤ (p:ℝ)^2)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖((√V * sin (angle p):ℝ):ℂ) * z‖ ≤ 1 := by sorry

theorem window_volume {κ J : ℕ} (hκ : 2 ≤ κ) (hJ : 1 ≤ J)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    let L := 2 * (width κ J h:ℝ) * h
    let p := 4*κ*J
    L ≤ (p:ℝ)^2 ∧ L^2 ≤ (p:ℝ)^2 := by sorry

theorem inverse_sin_error {a θ : ℝ} (ha : a ∈ Set.Icc (0:ℝ) (π/2))
    (hθ : θ ∈ Set.Icc (0:ℝ) (π/6)) :
    |a - θ| ≤ 4 * |sin a - sin θ| := by sorry

theorem angle_error {p : ℕ} (hp : 1 ≤ p) {a r : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) (π/2)) (hs : sin a = sin (angle p) * r) :
    |a - angle p| ≤ 4 * sin (angle p) * |1-r| := by sorry

theorem final_angle_error {p : ℕ} (hp : 1 ≤ p) {a r : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) (π/2)) (hs : sin a = sin (angle p) * r) :
    |(2*(p:ℝ)+1)*a - π/2| ≤ 2*π * |1-r| := by sorry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem signal_error {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (b : ℝ) :
    ‖superposition x y b - x‖ ≤ 2 * |b - π/2| := by sorry

theorem amplification_error {p : ℕ} (hp : 1 ≤ p) {a r : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) (π/2)) (hs : sin a = sin (angle p) * r)
    {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫_ℂ = 0)
    (s : H →ₗ[ℂ] H) (h₁ : s x = -x) (h₂ : s y = y) :
    ‖(amplificationRound x y a s)^[p] (superposition x y a) - x‖ ≤
      4*π * |1-r| := by sorry

theorem amplification_to_target {p : ℕ} (hp : 1 ≤ p) {a r : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) (π/2)) (hs : sin a = sin (angle p) * r)
    {x y z : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫_ℂ = 0)
    (s : H →ₗ[ℂ] H) (h₁ : s x = -x) (h₂ : s y = y)
    {δ : ℝ} (hr : 0 ≤ r) (hδ : ‖(r:ℂ) • x - z‖ ≤ δ) :
    ‖(amplificationRound x y a s)^[p] (superposition x y a) - z‖ ≤
      (4*π+1) * (δ + |1 - ‖z‖|) + δ := by sorry

end FourierSchur.GridAmplification

end
end

-- Grid Quantized
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix E.1. Explicit dyadic rounding of polar inputs -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Real
namespace FourierSchur.GridQuantized
open FourierSchur.Shears FourierSchur.GridGaussian FourierSchur.GridPolar
open FourierSchur.GridPrecision FourierSchur.GridCenters

def word (n : ℕ) (x : ℝ) : ℤ := ⌊x*2^n⌋

def quantize (n : ℕ) (x : ℝ) : ℝ := (word n x:ℝ) / 2^n

theorem quantize_error (n : ℕ) (x : ℝ) : |quantize n x - x| ≤ tolerance n := by sorry

theorem word_bits {n k : ℕ} {x : ℝ} (hx : |x| ≤ 2^k) :
    |word n x| ≤ (2:ℤ)^(n+k+1) := by sorry

def approx (b a u : ℕ) (z : ℂ) : ℂ :=
  let q := quantize (2*b+a+2)
  rounded b a u (q (log ‖z‖)) (q (‖z‖^2/2 + log π/2)) (q z.arg)
    (fun i => q (log ((i:ℝ)+1)))

theorem approx_flag (b : ℕ) {a u : ℕ} (hu : u+1 ≤ 2^a) {z : ℂ} (hz : z ≠ 0)
    {d : ℝ} (hd : |d| ≤ 1) :
    let v := (d:ℂ)*occupation u z
    let w := (d:ℂ)*approx b a u z
    ‖v-w‖^2 + (complement v - complement w)^2 ≤ 3*(tolerance b)^2 := by sorry

theorem midpoint_min {h : ℝ} (hh : 0 < h) (i : ℤ) : h/2 ≤ |mid h i| := by sorry

theorem grid_flag (b : ℕ) {a u : ℕ} (hu : u+1 ≤ 2^a)
    {h : ℝ} (hh : 0 < h) (i j : ℤ) {d : ℝ} (hd : |d| ≤ 1) :
    let z := Complex.mk (mid h i) (mid h j)
    let v := (d:ℂ)*occupation u z
    let w := (d:ℂ)*approx b a u z
    ‖v-w‖^2 + (complement v - complement w)^2 ≤ 3*(tolerance b)^2 := by sorry

theorem log_norm_bits {κ n : ℕ} {z : ℂ} (hl : (tolerance κ)/2 ≤ ‖z‖)
    (hr : ‖z‖ ≤ 8*2^κ) :
    |word n (log ‖z‖)| ≤ (2:ℤ)^(n+(κ+3)+1) := by sorry

theorem radial_bits {κ n : ℕ} {z : ℂ} (hr : ‖z‖ ≤ 8*2^κ) :
    |word n (‖z‖^2/2 + log π/2)| ≤ (2:ℤ)^(n+(2*κ+6)+1) := by sorry

theorem argument_bits (n : ℕ) (z : ℂ) :
    |word n z.arg| ≤ (2:ℤ)^(n+2+1) := by sorry

theorem factorial_bits (n : ℕ) {a u : ℕ} (hu : u+1 ≤ 2^a) {i : ℕ} (hi : i < u) :
    |word n (log ((i:ℝ)+1))| ≤ (2:ℤ)^(n+a+1) := by sorry

theorem center_range {κ m : ℕ} {h : ℝ} (hh : 0 < h) (hstep : tolerance κ ≤ h)
    (hπ : (m:ℝ)*h = π/h) (i j : Fin (2*m)) :
    let z := Complex.mk (mid h (GridWindow.index m i)) (mid h (GridWindow.index m j))
    tolerance κ / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 8*2^κ := by sorry

end FourierSchur.GridQuantized

end
end

-- C One Rotation Bits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Rotations controlled by a Boolean circuit with clean workspace

The same auxiliary register is used for all bits of a fixed-point angle.
Every compute-rotate-uncompute step is exact, including the phase.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.COneRotation
open Model NandCompiler BitCircuit

variable {n s u : ℕ}

def plain (u : ℕ) (x : BitVec n) (b : Bool) : Bits (n+1+u) :=
  join (join (code x) (fun _ : Fin 1 => b)) (zeros u)

theorem plain_at (x : BitVec n) (b : Bool) :
    plain u x b (left (n+1) u (right n 1 0)) = b := by sorry

theorem plain_off (x : BitVec n) (b : Bool) (t : Fin (n+1+u))
    (ht : t ≠ left (n+1) u (right n 1 0)) : plain u x b t = plain u x false t := by sorry

theorem boolean (f : BitVec n → Bool) (hf : HasCost f s) (φ : ℝ) (hu : 16*s+1 ≤ u) :
    ∃ c : Circuit (n+1+u), c.length ≤ 384*s+3 ∧ ∀ (x : BitVec n) (θ : ℝ),
      run c (line (plain u x) θ) = line (plain u x) (θ + if f x then φ else 0) := by sorry

theorem boolean_sum {I : Type} (S : Finset I) (f : I → BitVec n → Bool)
    (hf : ∀ i, HasCost (f i) s) (φ : I → ℝ) (hu : 16*s+1 ≤ u) :
    ∃ c : Circuit (n+1+u), c.length ≤ S.card*(384*s+3) ∧ ∀ (x : BitVec n) (θ : ℝ),
      run c (line (plain u x) θ) =
        line (plain u x) (θ + ∑ i ∈ S, if f i x then φ i else 0) := by sorry

end FourierSchur.COneRotation
/-! # Two's-complement fixed-point angle control -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace FourierSchur.COneRotation
open Model NandCompiler BitCircuit ElementaryFixed
open GridFlagAux (bitvec_toNat bitvec_code)
variable {n k s u p : ℕ}

theorem signed_real (y : BitVec k) :
    (y.toInt : ℝ) = (y.toNat:ℝ) - if y.msb then 2^k else 0 := by sorry

theorem nat_angle (y : BitVec k) (p : ℕ) :
    (∑ i : Fin k, if y.getLsbD i.val then 2*(2:ℝ)^i.val/2^p else 0) =
      2*(y.toNat:ℝ)/2^p := by sorry

theorem fixed (f : BitVec n → W p) (hf : HasCost f s) (hu : 16*s+1 ≤ u) :
    ∃ c : Circuit (n+1+u), c.length ≤ (2*p+4+1)*(384*s+3) ∧ ∀ x : BitVec n,
      run c (ket (plain u x false)) = line (plain u x) (2*val (f x)) := by sorry

end FourierSchur.COneRotation

end
end
