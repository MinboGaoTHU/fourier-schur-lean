import Reference.CircuitPrimitives.ShearGatesDigits
import Reference.CircuitPrimitives.DyadicFlag
import Reference.ExteriorPowers.MomentEstimates
import Mathlib.Data.Finset.Sort
import Reference.Arithmetic.FisherSampling
import Reference.CircuitPrimitives.UniformDigitPhase
import Reference.Synthesis.EffectiveLibrary
import Reference.Interactions.PhaseLogBounds
import Mathlib.LinearAlgebra.Matrix.Vec
import Reference.Hecke.Reduction
import Mathlib.Analysis.CStarAlgebra.Matrix
import Reference.RepresentationTheory.ExteriorRepresentation
import Reference.Foundations.Encodings
import Reference.Foundations.RegisterBlocks
import Reference.Hecke.Prefix
import Reference.Interactions.PhaseLogCalls

-- Schur Trim Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.1. Common budget for length-controlled label conversions -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.SchurTrim
open BitCircuit RoutingCircuit StableRouting
open GateBounds (bits)
open LinearOccupationSort (sortBill)
variable {n d p a b : ℕ}

def size (n d : ℕ) := bits (n+1) + bits n + bits d + bits (d+n) + 1
def factor (n d : ℕ) := n*size n d*(bits n+1)^2
def budget (n d : ℕ) := 10000000 * factor n d

theorem size_le (n d : ℕ) (hd : 2 ≤ d) :
    size n d ≤ 8*bits d*(bits n+1) := by sorry

theorem budget_le (_hn : 2 ≤ n) (hd : 2 ≤ d) :
    budget n d ≤ 1000000000*n*Nat.clog 2 d*(Nat.clog 2 n + 1)^3 := by sorry

theorem linear_le (n d : ℕ) : n*size n d ≤ factor n d := by sorry

theorem local_le (n d : ℕ) : n*(100*size n d) ≤ 100*factor n d := by sorry

theorem sort_le (hn : 2 ≤ n) (hp : p ≤ 10*size n d) (ha : a ≤ size n d)
    (hb : b ≤ 3*size n d) :
    sortBill n p (4*b+5) a b ≤ 3000*factor n d := by sorry

theorem widths (hn : 2 ≤ n) :
    width (Layout n (d+n)) + width (Layout n d) ≤ 20*factor n d := by sorry

end FourierSchur.SchurTrim

end
end

-- Schur Trim Gates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.1. Binary gates for changing the alphabet width -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SchurTrim
open BitCircuit RoutingCircuit
open LabelConversion (code_fin)
open GateBounds (bits)

variable {n d s t u : ℕ} {X A B : Type} [Encoding A] [Encoding B] {a : X → A}

theorem choose {b : X → Bool} {v w : X → B}
    (h : From a b s) (hv : From a v t) (hw : From a w u) :
    From a (fun x => if b x then v x else w x) (s+(t+u)+width B*3) := by sorry

theorem constant (a : X → A) (b : B) : From a (fun _ => b) 2 := by sorry

theorem before (i : Fin n) {k : X → Fin (n+1)} (h : From a k 0) :
    From a (fun x => decide (i.val < (k x).val)) (4*bits (n+1)+7) := by sorry

theorem widen (h : d ≤ n) :
    HasCost (Fin.castLE h) (bits n * 2) := by sorry

variable [NeZero n] [NeZero d]

def bound (d n : ℕ) [NeZero n] : Fin (d+n) := ⟨d,by have := NeZero.pos n; omega⟩

def clip (d n : ℕ) [NeZero d] (i : Fin (d+n)) : Fin d :=
  if hi : i.val < d then ⟨i.val,hi⟩ else 0

omit [NeZero d] in
theorem test (d n : ℕ) [NeZero n] :
    HasCost (fun x : Fin (d+n) => decide (x.val < d)) (4*bits (d+n)+7) := by sorry

omit [NeZero d] in
theorem fresh (d n : ℕ) [NeZero n] :
    HasCost (fun x : Fin (d+n) => decide (d ≤ x.val)) (4*bits (d+n)+10) := by sorry

theorem clip_cost : HasCost (clip d n) (7*bits (d+n)+9) := by sorry

end FourierSchur.SchurTrim

end
end

-- Compaction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# A.5. Stable compaction with recorded original positions

Zero is the live marker. The selected slots occupy the prefix in their
original order. The output retains the input and the positions, with no
comparison log or padding records left over.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingNetwork
open FourierSchur.PhysicalRouting FourierSchur.RoutingRecord FourierSchur.StableRouting
namespace FourierSchur.Compaction

variable {b m : ℕ}

def packed (x : Data 1 b m) (i : Fin m) : Cell 1 b m :=
  (ofLex (unpack ((result x).1 ⟨i.val,i.isLt.trans_le (Primitives.width_clog m)⟩))).2

theorem marker_count (x : Data 1 b m) (σ : Equiv.Perm (Fin m))
    (ho : ∀ i j, i ≤ j → (x (σ i)).1 ≤ (x (σ j)).1) (i : Fin m) :
    i.val < kept x ↔ (x (σ i)).1 = 0 := by sorry

theorem stable_prefix (x : Data 1 b m) :
    ∃ σ : Equiv.Perm (Fin m),
      (∀ i, packed x i = toLex ((x (σ i)).1,
        toLex (⟨(σ i).val,by omega⟩,(x (σ i)).2))) ∧
      (∀ i, i.val < kept x ↔ (x (σ i)).1 = 0) ∧
      (∀ i j, i < j → j.val < kept x → σ i < σ j) := by sorry

theorem read_cells (b m : ℕ) :
    From (fun x : Data 1 b m => result x) packed 0 := by sorry

theorem packed_width (b m : ℕ) :
    width (Fin m → Cell 1 b m) = m*(1+(Nat.clog 2 (m+1)+b)) := by sorry

theorem sort_le (b m a : ℕ) : SortedJoin.sortNodes 0 b m ≤ SortedJoin.nodes a b m := by sorry

def budget (b m : ℕ) := 260000*m*(b+Nat.clog 2 (2*m))*(Nat.clog 2 (2*m))^2

theorem physical (b m : ℕ) :
    Reversible (fun x : Data 1 b m => x) (fun x => (x,packed x)) (budget b m) := by sorry

end FourierSchur.Compaction

end
end

-- Fisher Gap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 4.3. Converting distances to absolute positions

The same operation recovers the retained boundaries from the upper
limits on the insertion distances, and the insertion distances from
their destinations. Subtraction uses a complemented input and two
linear-size ripple-carry adders.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
open FourierSchur.PrefixCircuit
namespace FourierSchur.Fisher

variable {w : ℕ}

theorem gap_val (i x : Word w) : (gap i x).val = i.val - x.val := by sorry

theorem gap_inverse {i x : Word w} (hx : x ≤ i) : gap i (gap i x) = x := by sorry

theorem gap_le (i x : Word w) : gap i x ≤ i := by sorry

theorem bits_cost (w : ℕ) :
    HasCost (fun x : Word w => BitVec.ofFin x) 0 := by sorry

theorem word_cost (w : ℕ) : HasCost (fun x : BitVec w => x.toFin) 0 := by sorry

theorem complement_cost (w : ℕ) : HasCost (fun x : BitVec w => ~~~x) w := by sorry

theorem modular_cost (i : Word w) :
    HasCost (fun x : Word w => (BitVec.ofFin i - BitVec.ofFin x).toFin) (13*w+8) := by sorry

theorem word_lt (w : ℕ) : Compare (Word w) (4*w+5) := by sorry

theorem gap_cost (i : Word w) : HasCost (gap i) (20*w+17) := by sorry

theorem widthFlag_cost (w : ℕ) :
    HasCost (fun x : Word w => widthFlag x) (w*(4*w+8)) := by sorry

def reflect (x : Word w → Word w) (i : Word w) : Word w := gap i (x i)

theorem reflect_inverse (x : Word w → Word w) (h : Valid x) : reflect (reflect x) = x := by sorry

theorem reflect_cost (w : ℕ) :
    HasCost (fun x : Word w → Word w => reflect x) (2^w*(20*w+17)) := by sorry

end FourierSchur.Fisher

end
end

-- Label Rank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Occupied letters and their compact ranks in Lemma 4.5

Letters and ranks are zero-based. The alphabet is the strictly increasing
list of occupied letters followed by invalid zero records. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.LabelRank
open RoutingRecord (Word)

variable {n d : ℕ}

def letters (x : Fin n → Fin d) : Finset (Fin d) := Finset.univ.image x

theorem mem_letters (x : Fin n → Fin d) (i : Fin n) : x i ∈ letters x := by sorry

theorem card_le (x : Fin n → Fin d) : (letters x).card ≤ min n d := by sorry

def letter (j : Fin d) : Word (Nat.clog 2 d) :=
  ⟨j.val, j.isLt.trans_le (Nat.le_pow_clog (by decide) d)⟩

def position (x : Fin n → Fin d) (i : Fin n) : Fin (letters x).card :=
  ((letters x).orderIsoOfFin rfl).symm ⟨x i, mem_letters x i⟩

def rank (x : Fin n → Fin d) (i : Fin n) : Word (Nat.clog 2 (n+1)) :=
  ⟨(position x i).val, ((position x i).isLt.trans_le ((card_le x).trans (min_le_left _ _))).trans_le
    ((Nat.le_succ n).trans (Nat.le_pow_clog (by decide) (n+1)))⟩

theorem rank_lt (x : Fin n → Fin d) (i : Fin n) : (rank x i).val < min n d := by sorry

theorem rank_sort (x : Fin n → Fin d) (i : Fin n) :
    (rank x i).val = (letters x).sort.idxOf (x i) := by sorry

theorem rank_mono (x : Fin n → Fin d) (i j : Fin n) (h : x i ≤ x j) : rank x i ≤ rank x j := by sorry

theorem rank_lt_iff (x : Fin n → Fin d) (i j : Fin n) : rank x i < rank x j ↔ x i < x j := by sorry

theorem rank_eq_iff (x : Fin n → Fin d) (i j : Fin n) : rank x i = rank x j ↔ x i = x j := by sorry

theorem rank_surj (x : Fin n → Fin d) (j : ℕ) (hj : j < (letters x).card) :
    ∃ i : Fin n, (rank x i).val = j := by sorry

def alphabet (x : Fin n → Fin d) (j : Fin (min n d)) :
    Bool × Word (Nat.clog 2 d) :=
  if h : j.val < (letters x).card then
    (true,letter ((letters x).orderEmbOfFin rfl ⟨j.val,h⟩))
  else (false,0)

theorem alphabet_used (x : Fin n → Fin d) (j : Fin (min n d))
    (hj : j.val < (letters x).card) :
    alphabet x j = (true,letter ((letters x).orderEmbOfFin rfl ⟨j.val,hj⟩)) := by sorry

theorem alphabet_spec (x : Fin n → Fin d) (i : Fin n) :
    (alphabet x ⟨(rank x i).val,rank_lt x i⟩).1 = true ∧
      (alphabet x ⟨(rank x i).val,rank_lt x i⟩).2.val = (x i).val := by sorry

theorem alphabet_unused (x : Fin n → Fin d) (j : Fin (min n d))
    (hj : (letters x).card ≤ j.val) : alphabet x j = (false,0) := by sorry

def budget (n d : ℕ) : ℕ :=
  100000000*n*(Nat.clog 2 (n+1)+Nat.clog 2 d)*(Nat.clog 2 (n+1))^3

end FourierSchur.LabelRank

end
end

-- Label Rank Bits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Wire conversions for the occupied-alphabet construction -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.LabelRankBits
open BitCircuit RoutingCircuit RoutingRecord SortedJoin
variable {n d a b : ℕ}

theorem const {A X B : Type} [Encoding A] [Encoding B] (f : X → A) (b : B) :
    From f (fun _ => b) 2 := by sorry

theorem code_fin (x : Fin d) (i : Fin (width (Fin d))) :
    code x i = x.val.testBit i.val := by sorry

def widen (x : Fin d) : Word (Nat.clog 2 d) :=
  ⟨x.val,x.isLt.trans_le (Nat.le_pow_clog (by decide) d)⟩

theorem widen_cost (d : ℕ) :
    HasCost (fun x : Fin d => widen x) 0 := by sorry

def toWord (x : BitVec a) : Word a := ⟨x.toNat,x.isLt⟩

theorem toWord_cost (a : ℕ) : HasCost (fun x : BitVec a => toWord x) 0 := by sorry

theorem pack_cost (a : ℕ) (q : Bool) :
    HasCost (fun w : Word a => pack w q) ((a+1)*2) := by sorry

def narrow (hd : 0 < d) (x : Word (Nat.clog 2 d)) : Fin d :=
  if h : x.val < d then ⟨x.val,h⟩ else ⟨0,hd⟩

theorem narrow_widen (hd : 0 < d) (x : Fin d) : narrow hd (widen x) = x := by sorry

theorem narrow_cost (hd : 0 < d) :
    HasCost (fun x : Word (Nat.clog 2 d) => narrow hd x) (7*Nat.clog 2 d+9) := by sorry

end FourierSchur.LabelRankBits

end
end

-- Label Rank Scan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Counting changes in a stable sorting network

Scan adjacent keys, retaining the count at every position. Undo the
network's permutation on the count words using its comparison trace. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.LabelRankScan
open BitCircuit RoutingCircuit RoutingNetwork RoutingRecord StableRouting RestoreRouting
variable {n b w : ℕ}

def read (x : Data b 0 n) (i : ℕ) : Word b :=
  if h : i < count n then (ofLex (ofLex (unpack ((result x).1 ⟨i,h⟩))).2).1 else 0

def tally (w : ℕ) (x : Data b 0 n) : ℕ → BitVec w
  | 0 => 0
  | i+1 => tally w x i + (if decide (read x i < read x (i+1)) then 1 else 0)

def unsort (w : ℕ) (x : Data b 0 n) := restore x (tally w x)

theorem read_pos (x : Data b 0 n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin n, (result x).1 ⟨i.val, i.isLt.trans_le (Primitives.width_clog n)⟩ =
      ↑(tag x (σ i).val)) (i : Fin n) : read x i.val = (x (σ i)).1 := by sorry

theorem read_cost (b n i : ℕ) : From (fun x : Data b 0 n => result x) (fun x => read x i) 2 := by sorry

def step (b w : ℕ) := 4 + (4*b+5) + 4 + w*3 + (6*w+2)

theorem scan_cost (b w n : ℕ) :
    From (fun x : Data b 0 n => result x) (fun x => take (count n) (tally w x))
      (2 + count n * step b w) := by sorry

theorem sort_cost (b w n : ℕ) :
    From (fun x : Data b 0 n => x) result (SortedJoin.sortNodes b w n) := by sorry

def cost (b w n : ℕ) := SortedJoin.nodes b w n + (2 + count n * step b w)

theorem unsort_cost (b w n : ℕ) :
    From (fun x : Data b 0 n => x) (unsort w) (cost b w n) := by sorry

end FourierSchur.LabelRankScan

end
end

-- Sparse Lookup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Batched lookup for Lemma 4.3
Stable sorting with identity on misses and consistent repeated entries. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingRecord
namespace FourierSchur.SparseLookup
open SortedJoin (pack key updateBit)

abbrev Arr (w k : ℕ) := Fin k → Word w
abbrev Table (w m : ℕ) := Fin m → Word w × Word w

variable {X A B : Type} [Encoding A] [Encoding B] {u : X → A} {w m k s t : ℕ}

theorem wires {f : X → Fin m → B} {g : X → Fin k → B}
    (hf : From u f 0) (hg : From u g 0) :
    From u (fun x => Fin.append (f x) (g x)) 0 := by sorry

theorem append {f : X → Fin m → B} {g : X → Fin k → B}
    (hf : From u f s) (hg : From u g t) :
    From u (fun x => Fin.append (f x) (g x)) (s+t) := by sorry

theorem from_eq {f g : X → B} (h : From u f s) (e : ∀ x, f x = g x) :
    From u g s := by sorry

theorem pack_cost (w : ℕ) (q : Bool) :
    HasCost (fun v : Word w => pack v q) ((w+1)*2) := by sorry

def merged (d : Table w m) (q : Arr w k) : SortedJoin.Input w w (m+k) :=
  Fin.append (fun i => (pack (d i).1 false,(d i).2)) (fun i => (pack (q i) true,q i))

def read (d : Table w m) (q : Arr w k) (i : Fin k) : Word w :=
  let y := SortedJoin.answer (merged d q) (Fin.natAdd m i)
  if y.1 then y.2.2.2 else q i

theorem left (d : Table w m) (q : Arr w k) (i : Fin m) :
    merged d q (Fin.castAdd k i) = (pack (d i).1 false,(d i).2) := by sorry

theorem right (d : Table w m) (q : Arr w k) (i : Fin k) :
    merged d q (Fin.natAdd m i) = (pack (q i) true,q i) := by sorry

theorem read_correct (f : Word w → Word w) (d : Table w m) (q : Arr w k)
    (hd : ∀ j, f (d j).1 = (d j).2)
    (h₀ : ∀ v, (∀ j, (d j).1 ≠ v) → f v = v) (i : Fin k) :
    read d q i = f (q i) := by sorry

theorem merged_cost {d : X → Table w m} {q : X → Arr w k} (hd : From u d 0)
    (hq : From u q 0) : From u (fun x => merged (d x) (q x)) ((m+k)*((w+1)*2)) := by sorry

theorem read_cost {d : X → Table w m} {q : X → Arr w k} (hd : From u d 0)
    (hq : From u q 0) : From u (fun x => read (d x) (q x))
      ((m+k)*((w+1)*2) + SortedJoin.nodes w w (m+k) + k*(w*3)) := by sorry

/-- Cost per participating record, including the query tag and default selection. -/
def rate (w : ℕ) : ℕ := 10000000 * (w+1)^3

theorem rate_pos (w : ℕ) : 1 ≤ rate w := by sorry

theorem join_bound (w n : ℕ) (hn : 0 < n) (hs : n ≤ 8*2^w) :
    SortedJoin.nodes w w n ≤ n * (8320000 * (w+1)^3) := by sorry

theorem lookup_bound (w m k : ℕ) (hk : 0 < k) (hs : m+k ≤ 8*2^w) :
    (m+k)*((w+1)*2) + SortedJoin.nodes w w (m+k) + k*(w*3) ≤ (m+k)*rate w := by sorry

theorem lookup {d : X → Table w m} {q : X → Arr w k} (f : X → Word w → Word w)
    (hs : m+k ≤ 8*2^w) (hd : From u d 0) (hq : From u q 0)
    (hit : ∀ x j, f x (d x j).1 = (d x j).2)
    (miss : ∀ x v, (∀ j, (d x j).1 ≠ v) → f x v = v) :
    From u (fun x i => f x (q x i)) ((m+k)*rate w) := by sorry

end FourierSchur.SparseLookup

end
end

-- Uniform Digit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A coherent uniform digit with a variable binary upper bound
For the register x = k−1, the target is the equal positive superposition
over y ≤ x.  Both the bound and its width flags are retained. The
additional control wires have target value zero. The norm estimate
charges the entire residual, including every nonzero control outcome.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.UniformDigit
open Model NandCompiler UniformDigitCore UniformDigitStart
open RoutingRecord (Word)
open scoped InnerProductSpace ComplexConjugate
variable {w m : ℕ}

def steps (b : ℕ) : ℕ := Nat.clog 2 (16*b+1)
def cost (w b : ℕ) : ℕ := 200000*(w+16*b+2)^6*(2*(16*b+1))^8
def budget (w m : ℕ) : ℕ := 200000 * (w+m+1)^6 * 256^m

def Good (a : Word w → ℝ) (m : ℕ) : Prop :=
  ∀ x, 0 ≤ a x ∧ 0 ≤ 1 - ((x.val:ℝ)+1) * a x ^ 2 ∧
    1 - ((x.val:ℝ)+1) * a x ^ 2 ≤ (1/2:ℝ)^(2^m)

theorem raise_good {a : Word w → ℝ} (h : Good a m) : Good (raise a) (m+1) := by sorry

theorem budget_next (w m : ℕ) :
    44*(3*budget w m+3000*(w+m+1)^6)+2 ≤ budget w (m+1) := by sorry

theorem budget_steps (w b : ℕ) : budget w (steps b) ≤ cost w b := by sorry

theorem recursive (w : ℕ) (hw : 0 < w) (m : ℕ) :
    ∃ c : Circuit (size w m), c.length ≤ budget w m ∧ CleanCols c ∧
      ∃ a : Word w → ℝ, FlatCols c a ∧ Good a m := by sorry

theorem deficit (b : ℕ) :
    (1/2 : ℝ)^(2^steps b) ≤ ((2:ℝ)^b)⁻¹ ^ 16 / 2 := by sorry

theorem columns (w b : ℕ) (hw : 0 < w) :
    ∃ c : Circuit (size w (steps b)), c.length ≤ cost w b ∧ CleanCols c ∧
      ∃ a : Word w → ℝ, FlatCols c a ∧ ∀ x, 0 ≤ a x ∧
        1 - ((2:ℝ)^b)⁻¹ ^ 16 / 2 ≤ Real.sqrt ((x.val:ℝ)+1) * a x := by sorry

def ideal (x : Word w) (m : ℕ) : Space (size w m) :=
  (Real.sqrt ((x.val:ℝ)+1) : ℂ)⁻¹ • ∑ y ∈ Finset.Iic x, ket (spot (tag x) y m)

theorem ideal_at (x y z : Word w) :
    ideal x m (spot (tag y) z m) =
      if y = x ∧ z ≤ x then (Real.sqrt ((x.val:ℝ)+1) : ℂ)⁻¹ else 0 := by sorry

theorem ideal_inner (x y : Word w) :
    ⟪ideal x m,ideal y m⟫_ℂ = if x = y then 1 else 0 := by sorry

theorem mixed_inner {c : Circuit (size w m)} {a : Word w → ℝ}
    (h : CleanCols c) (ha : FlatCols c a) (x y : Word w) :
    ⟪ideal x m,column c (tag y)⟫_ℂ =
      if x = y then ((Real.sqrt ((x.val:ℝ)+1) * a x : ℝ) : ℂ) else 0 := by sorry

theorem ideal_norm (x : Word w) :
    ‖ideal x m‖ ^ 2 = 1 := by sorry

theorem column_norm (c : Circuit (size w m)) (x : Word w) :
    ‖column c (tag x)‖ ^ 2 = 1 := by sorry

theorem err_orthogonal {c : Circuit (size w m)} {a : Word w → ℝ}
    (h : CleanCols c) (ha : FlatCols c a) (x y : Word w) (he : x ≠ y) :
    ⟪column c (tag x) - ideal x m,column c (tag y) - ideal y m⟫_ℂ = 0 := by sorry

theorem pythagoras {ι : Type} [Fintype ι] {n : ℕ} (f : ι → Space n)
    (hf : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i, f i‖^2 = ∑ i, ‖f i‖^2 := by sorry

/-- Uniform relative norm bound on arbitrary coherent inputs.
The work register is included in the error relative to its zero state. -/
theorem digit (w b : ℕ) (hw : 0 < w) :
    ∃ c : Circuit (size w (steps b)), c.length ≤ cost w b ∧
      ∀ α : Word w → ℂ,
        ‖run c (∑ x, α x • input (tag x) (steps b)) - (∑ x, α x • ideal x (steps b))‖ ≤
          ((2:ℝ)^b)⁻¹ ^ 8 * ‖WithLp.toLp 2 α‖ := by sorry

end FourierSchur.UniformDigit

end
end

-- Design SK Seed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. An even-word seed on exactly one ordered pair of qubits -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.DesignSK
open Model SpecialLibrary DenseLibrary
open scoped Matrix.Norms.L2Operator

variable {I : Type*} (S : I → UnitaryOn 2)

def value (w : List I) := (w.map S).prod

def special (V : UnitaryOn 2) : Prop := LinearMap.det V.toLinearEquiv.toLinearMap = 1

def dense : Prop := ∀ V : UnitaryOn 2, special V → ∀ δ : ℝ, 0 < δ →
    ∃ w : List I, ‖difference V (value S w)‖ ≤ δ

def closed : Prop := ∀ i, ∃ j, S j = (S i)⁻¹

def Budget (δ : ℝ) (k : ℕ) : Prop := ∀ V : UnitaryOn 2, special V →
    ∃ w : List I, w.length ≤ k ∧ Near (value S w) V δ

def pair (q : I × I) := S q.1 * S q.2

theorem append (u v : List I) : value S (u ++ v) = value S u * value S v := by sorry

theorem inverse (hc : closed S) (w : List I) :
    ∃ u : List I, u.length = w.length ∧ value S u = (value S w)⁻¹ := by sorry

theorem commutator (hc : closed S) (u v : List I) :
    ∃ w : List I, w.length = 2*(u.length+v.length) ∧
      value S w = comm (value S u) (value S v) := by sorry

theorem regroup (n : ℕ) (w : List I) (hn : w.length = 2*n) :
    ∃ u : List (I × I), u.length = n ∧ value (pair S) u = value S w := by sorry

theorem near {δ : ℝ} {A B : UnitaryOn 2} (h : ‖difference A B‖ ≤ δ) : Near B A δ := by sorry

theorem norm {δ : ℝ} {A B : UnitaryOn 2} (hδ : 0 ≤ δ) (h : Near B A δ) :
    ‖difference A B‖ ≤ δ := by sorry

theorem pair_closed (hc : closed S) : closed (pair S) := by sorry

theorem special_mul {U V : UnitaryOn 2} (hu : special U) (hv : special V) :
    special (U*V) := by sorry

theorem pair_special (hs : ∀ i, special (S i)) : ∀ i, special (pair S i) := by sorry

theorem word_special (hs : ∀ i, special (S i)) (w : List I) : special (value S w) := by sorry

theorem pair_dense (hc : closed S) (hd : dense S) : dense (pair S) := by sorry

theorem seed (hd : dense S) {δ : ℝ} (hδ : 0 < δ) : ∃ k, Budget S δ k := by sorry

end FourierSchur.DesignSK

end
end

-- Solovay Kitaev
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Finite synthesis with an explicit polylogarithmic gate bound

Only the constant-accuracy net uses compactness. An inverse-closed library
dense on SU in small dimension need not itself consist of special unitaries.
At the final commutator all scalar factors cancel, even for controlled targets.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SolovayKitaev
open Library LibrarySynthesis Model SpecialLibrary SKPrecision EffectiveLibrary

variable {G : Alphabet} {n b : ℕ}

theorem iterate (hc : Closed G) (hs : Special G) (hn : 1 ≤ n) (hn' : n ≤ 3)
    (h : Budget G n (tol 0) b) (j : ℕ) :
    Budget G n (tol j) (b * 1089^j) := by sorry

/-- One library-dependent constant works simultaneously in dimensions four
and eight and for all reciprocal error bounds. -/
theorem budget (hc : Closed G) (hu : Universal G) :
    ∃ c : ℕ, ∀ N : ℕ, 0 < N → ∀ k : ℕ, k = 1 ∨ k = 2 →
      Budget G (k+1) (1 / (N:ℝ)) (c * (1 + Nat.log 2 N)^11) := by sorry

theorem finite_synthesis (hc : Closed G) (hu : Universal G) :
    ∃ c : ℕ, ∀ (n r : ℕ) (C : Circuit n),
      ∃ D : Circuit (n+1), Witness G c 11 r C D := by sorry

/-- A.6, size and approximation, for every target word. -/
theorem gate_bound (hc : Closed G) (hu : Universal G) : GateBound G := by sorry

end FourierSchur.SolovayKitaev

end
end

-- Effective Library Time
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Polynomial-time operations on encoded requests

A time measure may charge the length of the output circuit and the
fractional precision as in Definition 2.1. Composition also specializes
to the usual input-length cost. The machine receives only the indicated
tape, even when the measure or index has extra information.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.EffectiveLibraryTime
open Computability Turing Model Model.Generation EffectiveLibraryFrame
open EffectiveLibraryOutput (extend_time poly_mono request request_length)
open Polynomial

variable {ι κ : Type} {x y z : ι → Tape} {w : ι → ℕ} {v : κ → ℕ}

def Writes {α : Type} (w : α → ℕ) (x y : α → Tape) : Prop :=
  ∃ (M : Machine) (P : Polynomial ℕ), (∀ j, Finite (M.tm.Γ j)) ∧
    ∀ i, (x i).length ≤ P.eval (w i) ∧ Prints M (x i) (y i) (P.eval (w i))

def Poly (f : Tape → Tape) : Prop := Writes List.length id f

def growth (M : Machine) (P : Polynomial ℕ) := C (pace M.tm + 1) * P

theorem growth_bound {M : Machine} {P : Polynomial ℕ} {a b : Tape} {n : ℕ}
    (ha : a.length ≤ P.eval n) (h : Prints M a b (P.eval n)) :
    b.length ≤ (growth M P).eval n := by sorry

theorem Writes.output_bound (h : Writes w x y) :
    ∃ Q : Polynomial ℕ, ∀ i, (y i).length ≤ Q.eval (w i) := by sorry

theorem Writes.reindex (h : Writes w x y) (f : κ → ι) (Q : Polynomial ℕ)
    (hq : ∀ j, w (f j) ≤ Q.eval (v j)) :
    Writes v (fun j => x (f j)) (fun j => y (f j)) := by sorry

theorem Writes.trans (h : Writes w x y) (h' : Writes w y z) : Writes w x z := by sorry

theorem Writes.append (h : Writes w x y) (h' : Writes w x z) :
    Writes w x (fun i => y i ++ z i) := by sorry

theorem Poly.const (s : Tape) : Poly (fun _ => s) := by sorry

theorem Poly.apply {f : Tape → Tape} (h : Poly f) {Q : Polynomial ℕ}
    (hx : ∀ i, (x i).length ≤ Q.eval (w i)) :
    Writes w x (fun i => f (x i)) := by sorry

theorem Writes.then_apply (h : Writes w x y) {f : Tape → Tape} (hf : Poly f) :
    Writes w x (fun i => f (y i)) := by sorry

theorem Poly.comp {f g : Tape → Tape} (hf : Poly f) (hg : Poly g) : Poly (f ∘ g) := by sorry

theorem Poly.append {f g : Tape → Tape} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x ++ g x) := by sorry

def query (params : Encoding ι Bool) (t : ι × ℕ) : Tape :=
  (params.encode t.1).map Γ'.bit ++ request t.2

def charge (params : Encoding ι Bool) {width : ι → ℕ}
    (D : ∀ i, Circuit (width i)) (t : ι × ℕ) : ℕ :=
  (D t.1).length + t.2 + (params.encode t.1).length

theorem query_bound (params : Encoding ι Bool) {width : ι → ℕ}
    (D : ∀ i, Circuit (width i)) (t : ι × ℕ) :
    (query params t).length ≤ (X+2 : Polynomial ℕ).eval (charge params D t) := by sorry

def describes {width : ι → ℕ} (D : ∀ i, Circuit (width i)) (t : ι × ℕ) (s : Tape) : Prop :=
  ∃ ts : List Tape, List.Forall₂ (Describes t.2) (D t.1) ts ∧ s = unsigned (width t.1) ++ ts.flatten

theorem uniform_iff (params : Encoding ι Bool) {width : ι → ℕ}
    (D : ∀ i, Circuit (width i)) :
    Generation.Uniform params width D ↔
      ∃ y, Writes (charge params D) (query params) y ∧ ∀ t, describes D t (y t) := by sorry

/-- A polynomial-time change of input parameters preserves generation
when the original precision field is passed through intact. -/
theorem uniform_pullback {params : Encoding ι Bool} {width : ι → ℕ}
    {D : ∀ i, Circuit (width i)} (h : Generation.Uniform params width D)
    (f : κ → ι) (q : Encoding κ Bool) (r : Tape → Tape) (hr : Poly r)
    (he : ∀ i p, r (query q (i,p)) = query params (f i,p)) :
    Generation.Uniform q (fun i => width (f i)) (fun i => D (f i)) := by sorry

end FourierSchur.EffectiveLibraryTime

end

/-! # Single-pass tape transformations on the precise TM2 model

A finite-state transducer may output any fixed finite word on a
transition and an additional fixed word when the input is exhausted.
Its program uses one temporary stack and restores both states.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FourierSchur.EffectiveLibraryScan
open Computability Turing Model.Generation EffectiveLibraryFrame EffectiveLibraryTime
open Polynomial

structure Reader (S : Type) where
  initial : S
  next : S → Γ' → S
  emit : S → Γ' → Tape
  finish : S → Tape

variable {S : Type} (R : Reader S)

/-- Mathematical action, including the word emitted at end of input. -/
def scan : S → Tape → Tape
  | s, [] => R.finish s
  | s, a::xs => R.emit s a ++ scan (R.next s a) xs

def read (x : Tape) : Tape := scan R R.initial x

abbrev Letters (_ : Bool) := Γ'
abbrev Var (S : Type) := S × Option Γ'
abbrev Command (S : Type) := TM2.Stmt Letters Bool (Var S)
abbrev Config (S : Type) := TM2.Cfg Letters Bool (Var S)

def words (x y : Tape) : Stack Letters
  | false => x
  | true => y

theorem update_left (x y z : Tape) :
    Function.update (words x y) false z = words z y := by sorry

theorem update_right (x y z : Tape) :
    Function.update (words x y) true z = words x z := by sorry

open scoped Classical

def chooseCmd (f : Var S → Command S) : List (Var S) → Command S
  | [] => .halt
  | v::vs => .branch (fun w => decide (w = v)) (f v) (chooseCmd f vs)

theorem choose_eval (f : Var S → Command S) (v : Var S) (st : Stack Letters)
    (vs : List (Var S)) (hv : v ∈ vs) :
    TM2.stepAux (chooseCmd f vs) v st = TM2.stepAux (f v) v st := by sorry

def write : Tape → Command S → Command S
  | [], q => q
  | a::xs, q => .push true (fun _ => a) (write xs q)

theorem write_eval (b : Tape) (q : Command S) (v : Var S) (x y : Tape) :
    TM2.stepAux (write b q) v (words x y) =
      TM2.stepAux q v (words x (b.reverse ++ y)) := by sorry

def jump (s : S) (b : Bool) : Command S :=
  .load (fun _ => (s,none)) (.goto (fun _ => b))

def process : Var S → Command S
  | (s,none) => write (R.finish s) (jump R.initial true)
  | (s,some a) => write (R.emit s a) (jump (R.next s a) false)

variable [Fintype S]

def program : Bool → Command S
  | false => .pop false (fun v a => (v.1,a))
      (chooseCmd (process R) (Finset.univ.toList))
  | true => .pop true (fun v a => (v.1,a)) (.branch (fun v => v.2.isSome)
      (.push false (fun v => v.2.getD .comma) (jump R.initial true))
      (.load (fun _ => (R.initial,none)) .halt))

def machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ := Letters
  Γk₀Fin := inferInstanceAs (Fintype Γ')
  Λ := Bool
  main := false
  σ := Var S
  initialState := (R.initial,none)
  m := program R

def aux : Machine where
  tm := machine R
  inputAlphabet := Equiv.refl Γ'
  outputAlphabet := Equiv.refl Γ'

def start (s : S) (x y : Tape) : Config S := ⟨some false,(s,none),words x y⟩
def reverseState (x y : Tape) : Config S := ⟨some true,(R.initial,none),words x y⟩
def stop (x : Tape) : Config S := ⟨none,(R.initial,none),words x []⟩

abbrev steps := Runs (TM2.step (program R))

theorem scanning (s : S) (x y : Tape) :
    steps R (x.length+1) (start s x y) (reverseState R [] ((scan R s x).reverse ++ y)) := by sorry

theorem reversing (x y : Tape) :
    steps R (y.length+1) (reverseState R x y) (stop R (y.reverse ++ x)) := by sorry

theorem writes_length (x : Tape) :
    (read R x).length ≤ pace (machine R) * (x.length+1) := by sorry

theorem prints (x : Tape) :
    Prints (aux R) x (read R x) (x.length + 1 + ((read R x).length + 1)) := by sorry

theorem poly_read : Poly (read R) := by sorry

/-- Expanding individual input characters into fixed words. -/
theorem poly_flatMap (f : Γ' → Tape) : Poly (fun x => x.flatMap f) := by sorry

theorem poly_map (f : Γ' → Γ') : Poly (fun x => x.map f) := by sorry

theorem poly_id : Poly id := by sorry

end FourierSchur.EffectiveLibraryScan

end

/-! # Generation under a change of request format -/
noncomputable section
namespace FourierSchur.EffectiveLibraryInput
open Computability Model Model.Generation EffectiveLibrary EffectiveLibraryOutput
open EffectiveLibraryTime EffectiveLibraryScan

inductive Phase where
  | tag | bit | skip | rest
  deriving DecidableEq

instance : Fintype Phase :=
  ⟨{.tag,.bit,.skip,.rest}, by intro p; cases p <;> simp⟩

def untag (s : Phase) : Reader Phase where
  initial := s
  next := fun
    | .tag,.bit false => .bit
    | .tag,_ => .skip
    | .bit,_ => .tag
    | .skip,.comma => .rest
    | .skip,_ => .skip
    | .rest,_ => .rest
  emit := fun
    | .tag,_ => []
    | .bit,a => [a]
    | .skip,.comma => [.comma]
    | .skip,_ => []
    | .rest,a => [a]
  finish := fun _ => []

theorem rest (s : Phase) (xs : Tape) : scan (untag s) .rest xs = xs := by sorry

theorem skip (s : Phase) (xs : List Bool) (p : ℕ) :
    scan (untag s) .skip (xs.map Γ'.bit ++ request p) = request p := by sorry

theorem remove_extra (xs ys : List Bool) (p : ℕ) :
    scan (untag .tag) .tag ((pairBits xs ys).map Γ'.bit ++ request p) =
      xs.map Γ'.bit ++ request p := by sorry

/-- A target generator remains uniform when its instance is paired with a
separate binary accuracy request. The matrix precision p is passed through. -/
theorem requests_uniform {ι : Type} {params : Encoding ι Bool} {width : ι → ℕ}
    {D : ∀ i, Circuit (width i)} (h : Generation.Uniform params width D) :
    Generation.Uniform (requests params) (fun t => width t.1) (fun t => D t.1) := by sorry

theorem uniform_constant {ι : Type} (params : Encoding ι Bool) {n : ℕ} {D : Circuit n}
    (h : Fixed D) : Generation.Uniform params (fun _ => n) (fun _ => D) := by sorry

theorem uniform_word {ι : Type} (params : Encoding ι Bool) {G : Library.Alphabet}
    (hG : Efficient G) {n : ℕ} (D : Circuit n) (hD : Library.Allowed G D) :
    Generation.Uniform params (fun _ => n) (fun _ => D) := by sorry

end FourierSchur.EffectiveLibraryInput

end
end

-- Phase Log Complete
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 6.4

The inputs from Lemmas 6.3 and F.4 are explicit. No regularity of the
individual phases, local approximation, Taylor coefficient bound or
dyadic partition is assumed. The ordinary operator norm is used on the
paired word space. The output error is the squared Hilbert-space error
on arbitrary superpositions of the labelled columns.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.PhaseLogComplete
open HeckeEncoding HeckeTensor PhaseLogHecke PhaseLogLine PhaseLogOperator
open PhaseLogCalls PhaseLogResult PhaseLogRetained Transport Set Matrix

def applied {k d : ℕ} (S : ℂ → Matrix (Register k d) (Register k d) ℂ)
    (n p : ℕ) (h : ℝ) : Matrix (Register k d) (Register k d) ℂ :=
  run (fun a : ℝ => S a) (program n p h)

def Accurate {k d : ℕ} (T : Realization k d) (H : Matrix (Register k d) (Register k d) ℂ)
    (h ε : ℝ) : Prop :=
  ∀ x : Labels k d → ℂ,
    (∑ i, ‖(H *ᵥ (atParameter T 0 *ᵥ x) - atParameter T h *ᵥ x) i‖ ^ 2) ≤
      ε^2 * ∑ j, ‖x j‖^2

/-- The schedule is chosen before the tableau dimensions and the matrix
    family. All calls use a retained parameter between h and 0. -/
theorem lemma_6_4 {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C) (r : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ p : ℕ, Odd p ∧ (p:ℝ) ≤ B*L ∧ ∀ K : ℝ, 2 ≤ K → K ≤ Real.exp (C*L) →
        ∃ n : ℕ, ∀ h ∈ Icc (-1:ℝ) 0,
          program n p h = (program n p (-1)).map (scale (-h)) ∧
          Inside h (program n p h) ∧ ((program n p h).length : ℝ) ≤ B*L^2 ∧
          ∀ (k d : ℕ) (T : Realization k d) (S : ℂ → Matrix (Register k d) (Register k d) ℂ),
            DifferentiableOn ℂ S (Ω K) →
            (∀ z ∈ Ω K, ‖S z‖ ≤ Real.exp (C*K^r)) →
            (∀ a ∈ Icc (-1:ℝ) 0, (S a)ᴴ * S a = 1) → S 0 = 1 →
            CarriesLines T S →
            (applied S n p h)ᴴ * applied S n p h = 1 ∧
            Accurate T (applied S n p h) h (Real.exp (-A*L)) := by sorry

/-- The same bound holds for any finite coherent control and reference
    register. The parameter is read from the control and left in place. -/
theorem controlled {k d : ℕ} {Γ : Type*} [Fintype Γ] (T : Realization k d)
    (H : Γ → Matrix (Register k d) (Register k d) ℂ) (h : Γ → ℝ) (ε : ℝ)
    (he : ∀ j, Accurate T (H j) (h j) ε) (x : Γ → Labels k d → ℂ) :
    (∑ j, ∑ i, ‖(H j *ᵥ (atParameter T 0 *ᵥ x j) -
      atParameter T (h j) *ᵥ x j) i‖ ^ 2) ≤ ε^2 * ∑ j, ∑ a, ‖x j a‖^2 := by sorry

end FourierSchur.PhaseLogComplete

end
end

-- Phase Log Image
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 6.3, equality of the two paired-word images

The assumptions are the output of the wrapping tree and stability under
the adjacent Hecke generators. Membership is expressed using the range
projection of the transported isometry. The dimension argument is the
finite square-matrix identity that a coisometry is unitary.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Kronecker
namespace FourierSchur.PhaseLogImage
open HeckeEncoding HeckeTensor PhaseLogHecke Matrix

variable {ι α : Type*} [Fintype ι] [Fintype α]

def Belongs (A : Matrix ι α ℂ) (v : ι → ℂ) : Prop := A *ᵥ (Aᴴ *ᵥ v) = v

theorem Belongs.add {A : Matrix ι α ℂ} {v w : ι → ℂ} (h : Belongs A v) (g : Belongs A w) :
    Belongs A (v + w) := by sorry

theorem Belongs.scale {A : Matrix ι α ℂ} {v : ι → ℂ} (h : Belongs A v) (z : ℂ) :
    Belongs A (z • v) := by sorry

theorem images [DecidableEq α] {A W : Matrix ι α ℂ} (hw : Wᴴ * W = 1)
    (hm : ∀ x, Belongs A (fun i => W i x)) :
    (Wᴴ * A)ᴴ * (Wᴴ * A) = 1 ∧ W * (Wᴴ * A) = A := by sorry

variable {k d : ℕ} {T : Realization k d} {t : ℝ}
  {A : Matrix (Register k d) (Labels k d) ℂ}

def left (X : Mat k d) : Matrix (Register k d) (Register k d) ℂ :=
  X ⊗ₖ (1 : Mat k d)

def right (X : Mat k d) : Matrix (Register k d) (Register k d) ℂ :=
  (1 : Mat k d) ⊗ₖ Xᵀ

theorem left_action (X Y : Mat k d) :
    left X *ᵥ Hecke.vec Y = Hecke.vec (X * Y) := by sorry

theorem right_action (X Y : Mat k d) :
    right X *ᵥ Hecke.vec Y = Hecke.vec (Y * X) := by sorry

def Seed (t : ℝ) (A : Matrix (Register k d) (Labels k d) ℂ) : Prop :=
  Belongs A (Hecke.vec (half k (principal t d)))

def Stable (t : ℝ) (A : Matrix (Register k d) (Labels k d) ℂ) : Prop :=
  ∀ (u : ℕ) (x : Register k d → ℂ), Belongs A x → Belongs A (left (family t k d u) *ᵥ x)

theorem stable_lift (T : Realization k d) (ht : 0 < t) (ha : Stable t A)
    (B : Blocks k) (X : Mat k d) (hx : Belongs A (Hecke.vec X)) :
    Belongs A (Hecke.vec (T.L t B * X)) := by sorry

theorem belongs_column (T : Realization k d) (ht : 0 < t) (ha : Stable t A)
    (hs : Seed t A) (x : Labels k d) :
    Belongs A (fun i => W T t (principal t d) i x) := by sorry

theorem image_identification (T : Realization k d) (ht : 0 < t) (ha : Stable t A)
    (hs : Seed t A) :
    ((W T t (principal t d))ᴴ * A)ᴴ * ((W T t (principal t d))ᴴ * A) = 1 ∧
      W T t (principal t d) * ((W T t (principal t d))ᴴ * A) = A := by sorry

end FourierSchur.PhaseLogImage

end
end

-- Phase Log Rigidity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Rigidity of paired prefix types in Lemma 6.3

The sum of the contents in a prefix is a statistic of the prefix shape.
Its successive increments separate the tableau paths. A continuous family
of conjugates of each corresponding projection that commutes with that
projection cannot transfer amplitude between its two eigenspaces.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.PhaseLogRigidity
open Transport HeckeEncoding YoungIrrep Matrix Set

theorem rigid {A : Type*} [NormedRing A] (V U : ℝ → A) (P : A)
    (hp : P * P = P) (hv : ContinuousOn V (Icc (-1:ℝ) 0))
    (hu : ContinuousOn U (Icc (-1:ℝ) 0)) (hv0 : V 0 = 1) (hu0 : U 0 = 1)
    (hi : ∀ a ∈ Icc (-1:ℝ) 0, U a * V a = 1)
    (hc : ∀ a ∈ Icc (-1:ℝ) 0, Commute P (V a * P * U a))
    (a : ℝ) (ha : a ∈ Icc (-1:ℝ) 0) : P * (V a * P) = V a * P := by sorry

variable {k d : ℕ}

def tableau (b : Bool) (x : Labels k d) : Tableaux.SYT x.1.val :=
  if b then x.2.2 else x.2.1

def statistic (b : Bool) (n : ℕ) (x : Labels k d) : ℤ :=
  ∑ i : Fin k, if i.val < n then colVal (tableau b x) i else 0

theorem increment (b : Bool) (i : Fin k) (x : Labels k d) :
    statistic b (i.val+1) x = statistic b i.val x + colVal (tableau b x) i := by sorry

theorem separate {x y : Labels k d}
    (hs : ∀ b n, statistic b n x = statistic b n y) : x = y := by sorry

def indicator (b : Bool) (n : ℕ) (c : ℤ) (x : Labels k d) : ℂ :=
  if statistic b n x = c then 1 else 0

def proj (k d : ℕ) (b : Bool) (n : ℕ) (c : ℤ) : Matrix (Labels k d) (Labels k d) ℂ :=
  diagonal (indicator b n c)

theorem idem (b : Bool) (n : ℕ) (c : ℤ) : proj k d b n c * proj k d b n c = proj k d b n c := by sorry

theorem matrix_rigid {α : Type*} [Fintype α] [DecidableEq α]
    {V : ℝ → Matrix α α ℂ} (P : Matrix α α ℂ) (hp : P * P = P)
    (hv : ContinuousOn V (Icc (-1:ℝ) 0)) (hv0 : V 0 = 1)
    (hi : ∀ a ∈ Icc (-1:ℝ) 0, (V a)ᴴ * V a = 1)
    (hc : ∀ a ∈ Icc (-1:ℝ) 0, Commute P (V a * P * (V a)ᴴ))
    (a : ℝ) (ha : a ∈ Icc (-1:ℝ) 0) : P * (V a * P) = V a * P := by sorry

set_option maxHeartbeats 500000 in
theorem diagonality {V : ℝ → Matrix (Labels k d) (Labels k d) ℂ}
    (hv : ContinuousOn V (Icc (-1:ℝ) 0)) (hv0 : V 0 = 1)
    (hi : ∀ a ∈ Icc (-1:ℝ) 0, (V a)ᴴ * V a = 1)
    (hc : ∀ (b : Bool) (n : ℕ) (c : ℤ), ∀ a ∈ Icc (-1:ℝ) 0,
      Commute (proj k d b n c) (V a * proj k d b n c * (V a)ᴴ))
    (a : ℝ) (ha : a ∈ Icc (-1:ℝ) 0) {x y : Labels k d} (hne : x ≠ y) : V a x y = 0 := by sorry

end FourierSchur.PhaseLogRigidity

end
end

-- Init Decay
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.3. The geometric loss at the actual halving parameter -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.InitDecay
open Tableaux HeckeEncoding AlphabetRestriction

variable {k r j b : ℕ} {L : ℝ}

def parameter (b j : ℕ) (L : ℝ) : ℝ :=
  Real.exp (4*Real.pi*b*L^2 / (2*(j:ℝ)))

theorem greater (hb : 1 ≤ b) (hj : 0 < j) (hl : 0 < L) :
    1 < parameter b j L := by sorry

theorem power (hb : 1 ≤ b) (hj : 0 < j) (hr : r + Encoding.up r b ≤ j)
    (L : ℝ) (e : ℕ) (he : j - r ≤ e) :
    ((parameter b j L)⁻¹^2)^e ≤ Real.exp (-2*Real.pi*L^2) := by sorry

theorem squared (hb : 1 ≤ b) (hj : 0 < j) (hr : r + Encoding.up r b ≤ j)
    (hl : 0 < L) (p : Labels k r) :
    1 - (coefficient p.1.val (principal (parameter b j L) (2*j))
      (Fin.castLE (show j ≤ 2*j by omega)))^2 ≤
      k * Real.exp (-2*Real.pi*L^2) := by sorry

theorem lower (hb : 1 ≤ b) (hj : 0 < j) (hr : r + Encoding.up r b ≤ j)
    (hl : 0 < L) (p : Labels k r) :
    1 - k * Real.exp (-2*Real.pi*L^2) ≤
      coefficient p.1.val (principal (parameter b j L) (2*j))
        (Fin.castLE (show j ≤ 2*j by omega)) := by sorry

end FourierSchur.InitDecay

end
end

-- Small Corner
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.7. Addable and removable rows

Rows and columns have zero-based indices. The contents of all corners
are read in these same coordinates. A removable row has a unique
rightmost cell and it can be the last step of a standard tableau.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open scoped Classical
namespace FourierSchur.SmallCorner
open Tableaux Finset YoungPrefix
open AlphabetRestriction (lengths lengths_mono)
variable {k : ℕ} {μ : Shape k}

abbrev Down (μ : Shape k) :=
  {i : Fin k // lengths μ (i.val+1) < lengths μ i.val}

abbrev AddRow (μ : Shape k) :=
  {i : Fin (k+1) // ∀ j : ℕ, j < i.val → lengths μ i.val < lengths μ j}

def y (i : Down μ) : ℝ := (lengths μ i.val.val : ℝ) - i.val.val - 1

def fresh (i : AddRow μ) : ℝ := (lengths μ i.val.val : ℝ) - i.val.val

theorem fresh_injective (μ : Shape k) : Function.Injective (fresh (μ:=μ)) := by sorry

theorem y_injective (μ : Shape k) : Function.Injective (y (μ:=μ)) := by sorry

theorem fresh_ne (i : AddRow μ) (j : Down μ) : fresh i ≠ y j := by sorry

def nextRow : Option (Down μ) → AddRow μ
  | none => ⟨0,by simp⟩
  | some j => ⟨j.val.succ,fun l hl =>
      j.property.trans_le (lengths_mono μ (Nat.le_of_lt_succ hl))⟩

theorem nextRow_bijective (μ : Shape k) : Function.Bijective (nextRow (μ:=μ)) := by sorry

theorem rows_card (μ : Shape k) : Fintype.card (AddRow μ) = Fintype.card (Down μ) + 1 := by sorry

theorem at_position (μ : Shape k) (i j : ℕ) :
    j < lengths μ i ↔ ∃ c : Cell μ, (row c).val = i ∧ (col c).val = j := by sorry

theorem at_cell (a : Cell μ) : (col a).val < lengths μ (row a).val := by sorry

theorem removable (i : Down μ) :
    ∃ a : Cell μ, (row a).val = i.val.val ∧ (col a).val+1 = lengths μ i.val.val ∧
      ∀ b : Cell μ, a ≤ b → b = a := by sorry

variable {s : Shape (k+1)}

theorem last_exists (a : Cell s) (ha : ∀ b : Cell s, a ≤ b → b = a) :
    ∃ P : SYT s, P.val.symm (Fin.last k) = a := by sorry

theorem realize (i : Down s) :
    ∃ P : SYT s, (YoungIrrep.colVal P (Fin.last k):ℝ) = y i := by sorry

theorem last_removable (P : SYT s) :
    ∃ i : Down s, (row (P.val.symm (Fin.last k))).val = i.val.val ∧
      (col (P.val.symm (Fin.last k))).val + 1 = lengths s i.val.val ∧
      (YoungIrrep.colVal P (Fin.last k):ℝ) = y i := by sorry

end FourierSchur.SmallCorner
namespace FourierSchur.SmallCorner
open Tableaux Finset YoungPrefix SmallFourier
open AlphabetRestriction (lengths lengths_mono)
variable {k : ℕ} {μ : Shape k}

abbrev Pos (k : ℕ) := Fin (k+1) × Fin (k+1)

def base (μ : Shape k) : Finset (Pos k) := μ.val.image (liftPos (Nat.le_succ k))

theorem mem_base (μ : Shape k) (p : Pos k) :
    p ∈ base μ ↔ p.2.val < lengths μ p.1.val := by sorry

theorem base_card (μ : Shape k) : (base μ).card = k := by sorry

theorem base_lower (μ : Shape k) : IsLowerSet (base μ : Set (Pos k)) := by sorry

theorem length_le (μ : Shape k) (j : ℕ) : lengths μ j ≤ k := by sorry

def corner (i : AddRow μ) : Pos k :=
  (i.val,⟨lengths μ i.val.val,Nat.lt_succ_of_le (length_le μ i.val.val)⟩)

theorem corner_new (i : AddRow μ) : corner i ∉ base μ := by sorry

theorem corner_lower (i : AddRow μ) : IsLowerSet (↑(insert (corner i) (base μ)) : Set (Pos k)) := by sorry

def add (i : AddRow μ) : Up μ :=
  ⟨⟨insert (corner i) (base μ),
    by rw [card_insert_of_notMem (corner_new i),base_card],corner_lower i⟩,
    fun p hp => mem_insert_of_mem (mem_image_of_mem _ hp)⟩

theorem add_inj (μ : Shape k) : Function.Injective (add (μ:=μ)) := by sorry

theorem covers_position (s : Up μ) :
    ∃ p : Pos k, p ∉ base μ ∧ s.val.val = insert p (base μ) := by sorry

theorem add_surj (μ : Shape k) : Function.Surjective (add (μ:=μ)) := by sorry

def rows (μ : Shape k) : AddRow μ ≃ Up μ :=
  Equiv.ofBijective add ⟨add_inj μ,add_surj μ⟩

def x (s : Up μ) : ℝ := fresh ((rows μ).symm s)

theorem card (μ : Shape k) :
    Fintype.card (Up μ) = Fintype.card (Down μ) + 1 := by sorry

theorem x_injective (μ : Shape k) : Function.Injective (x (μ:=μ)) := by sorry

theorem separate (i : Up μ) (j : Down μ) : x i ≠ y j := by sorry

def xZ (s : Up μ) : ℤ :=
  let i := (rows μ).symm s
  (lengths μ i.val.val : ℤ) - i.val.val

def yZ (i : Down μ) : ℤ := (lengths μ i.val.val : ℤ) - i.val.val - 1

theorem x_int (i : Up μ) : (xZ i : ℝ) = x i := by sorry

theorem y_int (i : Down μ) : (yZ i : ℝ) = y i := by sorry

theorem x_bound (s : Up μ) : (xZ s).natAbs ≤ k := by sorry

theorem y_bound (i : Down μ) : (yZ i).natAbs ≤ k := by sorry

theorem added_content (s : Up μ) (a : Cell s.val) (ha : a.val ∉ base μ) :
    (content a : ℝ) = x s := by sorry

end FourierSchur.SmallCorner

end
end

-- Small Dimension Card
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.7. Number of removable corners of an arbitrary Young diagram -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallDimension
open Finset Tableaux AlphabetRestriction
variable {k : ℕ}

theorem triangular (S : Finset ℕ) (h : ∀ j ∈ S, 0 < j) :
    S.card * (S.card + 1) ≤ 2 * ∑ j ∈ S, j := by sorry

theorem total_rows (μ : Shape k) : ∑ i : Fin k, lengths μ i.val = k := by sorry

def corners (μ : Shape k) :=
  univ.filter fun i : Fin k => lengths μ (i.val+1) < lengths μ i.val

theorem row_inj (μ : Shape k) :
    Set.InjOn (fun i : Fin k => lengths μ i.val) (corners μ) := by sorry

theorem corners_bound (μ : Shape k) :
    (corners μ).card * ((corners μ).card + 1) ≤ 2*k := by sorry

theorem corners_sqrt (μ : Shape k) : (corners μ).card ≤ Nat.sqrt (2*k) := by sorry

end FourierSchur.SmallDimension

end
end

-- Hecke Position
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! D.4. Positioning the final tensor factor gives a two-term span
description of the represented algebra. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckePosition
open Tableaux HeckeTensor Matrix Orthogonality.TypeA HeckePrefix
variable {k d : ℕ} {t : ℝ}

/-- Membership of an operator in the algebra acting on the prefix alone. -/
def OnPrefix (t : ℝ) (A : Mat (k+1) d) : Prop :=
  ∃ P : Blocks k, Extend A (HeckeCharacter.lift k d t P)

/-- The prefix algebra together with its products around the last generator. -/
def pieces (t : ℝ) (k d : ℕ) : Set (Mat (k+1) d) :=
  {X | OnPrefix t X ∨ ∃ A B : Mat (k+1) d, OnPrefix t A ∧ OnPrefix t B ∧
      X = A * family t (k+1) d (k-1) * B}

theorem extend_lift (ht : 0 < t) (d : ℕ) (P : Blocks k) :
    ∃ A : Blocks (k+1), Extend (HeckeCharacter.lift (k+1) d t A)
      (HeckeCharacter.lift k d t P) := by sorry

theorem onPrefix_mem (ht : 0 < t) {X : Mat (k+1) d} (hX : OnPrefix t X) :
    X ∈ Set.range (HeckeCharacter.lift (k+1) d t) := by sorry

theorem piece_mem (ht : 0 < t) {X : Mat (k+1) d} (hX : X ∈ pieces t k d) :
    X ∈ Set.range (HeckeCharacter.lift (k+1) d t) := by sorry

theorem word_mem (ht : 0 < t) (d : ℕ) {w : List ℕ}
    (hw : HeckeReduction.Reduced (k+1) 0 w) :
    eval (reverseGen t k d) w ∈ pieces t k d := by sorry

/-- The represented (k+1)-site algebra is spanned by the prefix algebra and
products with exactly one insertion of the final generator. -/
theorem two_term_span (ht : 0 < t) (k d : ℕ) :
    (HeckeCharacter.lift (k+1) d t).toLinearMap.range =
      Submodule.span ℂ (pieces t k d) := by sorry

end FourierSchur.HeckePosition

end
end

-- Hecke Factor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma D.3. Alphabet factorization

We specialize to the actual tensor representation and the principal
weight. This includes both orders and the equality for repeated cuts.
The output on the residual tableau register is given by the adjoint
of the smaller alphabet encoder, conditioned on the masks. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckeFactor
open AlphabetMask AlphabetJoin HeckeEncoding HeckeSplit Matrix
open HeckeCharacter (realization)

variable {a b c d f k : ℕ} {t : ℝ}

def encode (k d : ℕ) (t : ℝ) : Matrix (Pair k d) (Labels k d) ℂ :=
  W (realization k d) t (principal t d)

theorem encode_iso (k d : ℕ) (ht : 0 < t) :
    (encode k d t)ᴴ * encode k d t = 1 := by sorry

def residual (k a b : ℕ) (t : ℝ) : Matrix (Paired k a b) (Residual k a b) ℂ :=
  blockDiagonal' (fun z : Tag k a => encode z.1.val b t)

theorem residual_iso (k a b : ℕ) (ht : 0 < t) :
    (residual k a b t)ᴴ * residual k a b t = 1 := by sorry

def split (C : Cut a b d) (k : ℕ) (t : ℝ) : Matrix (Paired k a b) (Labels k d) ℂ :=
  (encode k d t).submatrix (mergePair C) id

/-- Existence and uniqueness in (5.6), for arbitrary ordered interval cuts. -/
theorem lemma_D_3 (C : Cut a b d) (k : ℕ) (ht : 0 < t) :
    ∃! U : Matrix (Residual k a b) (Labels k d) ℂ,
      residual k a b t * U = split C k t ∧ Uᴴ * U = 1 := by sorry

theorem retain_smaller (k a b : ℕ) (ht : 1 ≤ t) :
    ∃! U : Matrix (Residual k a b) (Labels k (a+b)) ℂ,
      residual k a b t * U = split (low a b) k t ∧ Uᴴ * U = 1 := by sorry

theorem retain_larger (k a b : ℕ) (ht : 1 ≤ t) :
    ∃! U : Matrix (Residual k a b) (Labels k (b+a)) ℂ,
      residual k a b t * U = split (high a b) k t ∧ Uᴴ * U = 1 := by sorry

def U (C : Cut a b d) (k : ℕ) (t : ℝ) : Matrix (Residual k a b) (Labels k d) ℂ :=
  (residual k a b t)ᴴ * split C k t

theorem U_spec (C : Cut a b d) (k : ℕ) (ht : 0 < t) :
    residual k a b t * U C k t = split C k t ∧ (U C k t)ᴴ * U C k t = 1 := by sorry

/-- The rows of U with a specified pair of retained words and masks. -/
def slice (C : Cut a b d) (z : Tag k a) (t : ℝ) :
    Matrix (Labels z.1.val b) (Labels k d) ℂ :=
  (U C k t).submatrix (fun p => ⟨z,p⟩) id

theorem slice_eq (C : Cut a b d) (z : Tag k a) (ht : 0 < t)
    (x : Pair z.1.val b) (j : Labels k d) :
    (encode z.1.val b t * slice C z t) x j =
      encode k d t (mergePair C ⟨z,x⟩) j := by sorry

/-- Successive splits for each pair of retained masks agree with their
combined split, including the induced identification of residual labels. -/
theorem successive (C : Cut a b d) (E : Cut c f b) (h : Aligned C E)
    (z : Tag k a) (y : Tag z.1.val c) (ht : 0 < t) :
    slice E y t * slice C z t = slice (combine C E h) (combineTag z y) t := by sorry

theorem low_aligned (a c f : ℕ) : Aligned (low a (c+f)) (low c f) := by sorry

theorem high_aligned (a c f : ℕ) : Aligned (high a (f+c)) (high c f) := by sorry

end FourierSchur.HeckeFactor

end
end
