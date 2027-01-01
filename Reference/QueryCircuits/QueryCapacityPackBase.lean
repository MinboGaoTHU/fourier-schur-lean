import Reference.SchurTransform.TrimmingCircuit
import Reference.CircuitPrimitives.CapacityInput
import Reference.SchurTransform.TrimmingCost
import Reference.Uniformity.GeneratedCircuits
import Reference.CircuitPrimitives.ShearGatesDigits
import Reference.CircuitPrimitives.UniformDigitPhase
import Reference.CircuitPrimitives.TwistFlatChart
import Reference.CircuitPrimitives.CountPhase
import Reference.Hecke.SuccessiveMeasurements
import Reference.MainResults.TransformDefinitions
import Reference.Arithmetic.FisherSampling
import Reference.Fourier.CosetCircuits

-- Query Capacity Pack Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 6.1. Pair the two lists before capacity routing

Each site is tagged with row, side, rank within its side, maximum of
the side lengths, and a bit selecting the longer side (ties go left).
The site of rank p on the longer side hosts the pair at rank p.
Keeping the marks allows recovery even when a pulse changed all letters. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacityPack
open BitCircuit Capacity RoutingRecord RectMark LabelRankJoin

variable {n b : ℕ}

abbrev Marks (n : ℕ) := Fin n → Index n × Bool × Index n × Index n × Bool
abbrev Letters (n b : ℕ) := Fin n → Word b
abbrev CellPair (b : ℕ) := (Bool × Word b) × (Bool × Word b)
abbrev Key (n : ℕ) := Index n × Index n × Bool
abbrev bits (b : ℕ) := width (CellPair b)
abbrev Raw (n b : ℕ) := Fin n → CapacityInput.Record n (bits b)

def row (m : Marks n) (i : Fin n) := (m i).1
def face (m : Marks n) (i : Fin n) := (m i).2.1
def pos (m : Marks n) (i : Fin n) := (m i).2.2.1
def len (m : Marks n) (i : Fin n) := (m i).2.2.2.1
def host (m : Marks n) (i : Fin n) := (m i).2.2.2.2

structure Valid (m : Marks n) : Prop where
  small : ∀ i, (row m i).val < n
  rep : ∀ i j : Fin n, (row m i).val = j.val → row m j = row m i
  same : ∀ i j, row m i = row m j → len m i = len m j
  bound : ∀ i, (pos m i).val < (len m i).val
  inj : ∀ i j, row m i = row m j → pos m i = pos m j → face m i = face m j → i = j
  uniq : ∀ i j, row m i = row m j → pos m i = pos m j →
    host m i = true → host m j = true → i = j
  full : ∀ i, ∀ p < (len m i).val,
    ∃ j, row m j = row m i ∧ (pos m j).val = p ∧ host m j = true

theorem bits_eq (b : ℕ) : bits b = (1+b)+(1+b) := by sorry

def pairCode (b : ℕ) : CellPair b ≃ Word (bits b) :=
  Equiv.ofBijective addr ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨addr_inj,by rw [bits_eq]; simp [CellPair, Word, pow_add]⟩)

def tag (m : Marks n) (i : Fin n) (c : Bool) : Word (width (Key n)) :=
  addr (row m i, pos m i, c)

theorem tag_iff (m : Marks n) (i j : Fin n) (c d : Bool) :
    tag m i c = tag m j d ↔ row m i = row m j ∧ pos m i = pos m j ∧ c = d := by sorry

def source (m : Marks n) (x : Letters n b) (c : Bool) : Source (width (Key n)) b n n :=
  (fun i => (tag m i (face m i),x i), fun i => tag m i c)

def read (m : Marks n) (x : Letters n b) (c : Bool) := lookup (source m x c)

def column (m : Marks n) (x : Letters n b) (i : Fin n) : CellPair b :=
  (read m x false i, read m x true i)

def output (m : Marks n) (x : Letters n b) (i : Fin n) : CapacityInput.Record n (bits b) :=
  if host m i then (row m i,len m i,pos m i,pairCode b (column m x i)) else (0,0,0,0)

def returnTable (m : Marks n) (r : Raw n b) : Source (width (Key n)) (bits b) n n :=
  (fun i => (tag m i (host m i),(r i).2.2.2), fun i => tag m i true)

def pull (m : Marks n) (r : Raw n b) (i : Fin n) :=
  (pairCode b).symm (lookup (returnTable m r) i).2

def unpack (m : Marks n) (r : Raw n b) (i : Fin n) : Word b :=
  if face m i then (pull m r i).2.2 else (pull m r i).1.2

variable {m : Marks n}

theorem read_hit (hm : Valid m) (x : Letters n b) {i j : Fin n} {c : Bool}
    (hr : row m j = row m i) (hp : pos m j = pos m i) (hc : face m j = c) :
    read m x c i = (true,x j) := by sorry

theorem read_miss (x : Letters n b) (i : Fin n) (c : Bool)
    (hn : ∀ j, row m j = row m i → pos m j = pos m i → face m j ≠ c) :
    read m x c i = (false,0) := by sorry

theorem unpack_output (hm : Valid m) (x : Letters n b) :
    unpack m (output m x) = x := by sorry

end FourierSchur.QueryCapacityPack

end
end

-- Coset Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma 4.1. Stable sorting and routing with attached addresses. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CosetSort
open Coset CosetCode BitCircuit RoutingCircuit RoutingRecord StableRouting
open Primitives (width_clog width_clog_lt sorting_network pad sorter_ordered)

variable {k d a b : ℕ} {X A : Type} [Encoding A] {u : X → A}

theorem bill (k d a b : ℕ) (hk : 2 ≤ k) (he : w a+w b ≤ w d+2*w k) :
    count k*2+(network k).cost*(5*(2*1+(2*(4*w a+5)+(4*w b+5)+2)+2+
      (1+(w a+w b))*3)) ≤ sortCost k d := by sorry

abbrev Row (a b : ℕ) := Fin a ×ₗ Fin b

def data [NeZero a] [NeZero b] (x : Fin k → Row a b) (j : ℕ) :=
  if h : j < k then x ⟨j,h⟩ else default

theorem sorted_entry [NeZero a] [NeZero b] (hk : 2 ≤ k) (x : Fin k → Row a b)
    (σ : Coset.Perm k) (hσ : StrictMono (x ∘ σ)) (i : Fin k) :
    (network k).run (pad k (data x)) i.val = ↑(x (σ i)) := by sorry

theorem order [NeZero a] [NeZero b] (hk : 2 ≤ k) (he : w a+w b ≤ w d+2*w k)
    (x : X → Fin k → Row a b) (hx : From u x 0)
    (σ : X → Coset.Perm k) (hσ : ∀ z, StrictMono (x z ∘ σ z)) :
    From u (fun z i => x z (σ z i)) (sortCost k d) := by sorry

theorem sort_pair (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) :
    From (fun x : Letters k d => x)
      (fun x => ((Coset.sort x).val,fun i => address (Tuple.sort x i))) (2+sortCost k d) := by sorry

theorem sort_from (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) :
    From (fun x : Letters k d => x) (fun x => (Coset.sort x).val) (2+sortCost k d) := by sorry

end FourierSchur.CosetSort

/-! The retained list boundary is the first equal letter in the sorted
word. All dummy slots are singleton intervals. -/

namespace FourierSchur.CosetBoundary
open Coset CosetCode BitCircuit RoutingCircuit
open scoped Classical

variable {k d : ℕ} (μ : Sorted k (Fin d))

def first (i : Fin k) : Fin k :=
  (Finset.univ.filter (fun j => μ.val j = μ.val i)).min' ⟨i,by simp⟩

theorem first_mem (i : Fin k) : μ.val (first μ i) = μ.val i := by sorry

theorem first_le (i : Fin k) : first μ i ≤ i := by sorry

theorem first_eq (i j : Fin k) : first μ i = first μ j ↔ μ.val i = μ.val j := by sorry

def starts (i : Addr k) : Addr k :=
  if h : i.val < k then address (first μ ⟨i.val,h⟩) else i

theorem on_address (i : Fin k) : starts μ (address i) = address (first μ i) := by sorry

theorem live (i : Addr k) : (starts μ i).val < k ↔ i.val < k := by sorry

theorem equal (i j : Fin k) :
    starts μ (address i) = starts μ (address j) ↔ μ.val i = μ.val j := by sorry

theorem valid : Fisher.Boundaries (starts μ) := by sorry

def label : {s : Fisher.Vec (w k) // Fisher.Boundaries s} := ⟨starts μ,valid μ⟩

def extend (g : Stabilizer μ) : Fisher.Orders (starts μ) :=
  ⟨imagePerm g.val,by
    intro i
    change starts μ (images g.val i) = _
    by_cases h : i.val < k
    · let j : Fin k := ⟨i.val,h⟩
      change starts μ (images g.val (address j)) = starts μ (address j)
      rw [images_address,equal]
      have e := congrFun g.property (g.val j)
      simpa [move] using e.symm
    · simp [images,h]⟩

theorem extend_bijective : Function.Bijective (extend μ) := by sorry

def equiv : Stabilizer μ ≃ Fisher.Orders (starts μ) :=
  Equiv.ofBijective _ (extend_bijective μ)

theorem start_step (i : ℕ) (hi : i+1 < k) :
    let a : Fin k := ⟨i,by omega⟩
    let b : Fin k := ⟨i+1,hi⟩
    starts μ (address b) =
      if decide (μ.val a < μ.val b) then address b else starts μ (address a) := by sorry

def value (j : ℕ) : Addr k :=
  if h : 0 < j ∧ j ≤ 2^w k then starts μ ⟨j-1,by omega⟩ else 0

theorem value_at (i : ℕ) (hi : i < 2^w k) :
    value μ (i+1) = starts μ ⟨i,hi⟩ := by sorry

def cost (k d : ℕ) := 2+2^w k*(4*w d+7+w k*3)

theorem compute (k d : ℕ) :
    From (fun μ : Sorted k (Fin d) => μ.val) starts (cost k d) := by sorry

end FourierSchur.CosetBoundary

/-! The classical bijection (x,h) ↔ (sort x,h sorter(x)) on the
promised domain, including computation and removal of all list starts. -/

namespace FourierSchur.CosetRoute
open Coset CosetCode BitCircuit RoutingCircuit CosetSort
open CosetBoundary (starts)
open scoped Classical

variable {k d a : ℕ} {X A : Type} [Encoding A] {u : X → A}

abbrev V (k : ℕ) := Fisher.Vec (w k)

def small (g : Perm k) := fun i => address (g i)

theorem read {g : X → Perm k} (h : From u (fun z => images (g z)) 0) :
    From u (fun z => small (g z)) 0 := by sorry

theorem full {g : X → Perm k} (h : From u (fun z => small (g z)) 0) :
    From u (fun z => images (g z)) (2^w k*2) := by sorry

theorem route_on [NeZero a] (hk : 2 ≤ k) (ha : w a ≤ w d+w k)
    (g : X → Perm k) (y : X → Fin k → Fin a)
    (hg : From u (fun z => small (g z)) 0) (hy : From u y 0) :
    From u (fun z => move (g z) (y z)) (sortCost k d) := by sorry

theorem inverse (d : ℕ) (hk : 2 ≤ k) (g : X → Perm k)
    (hg : From u (fun z => small (g z)) 0) :
    From u (fun z => small (g z)⁻¹) (2+sortCost k d) := by sorry

theorem product (d : ℕ) (hk : 2 ≤ k) (g h : X → Perm k)
    (hg : From u (fun z => small (g z)) 0) (hh : From u (fun z => images (h z)) 0) :
    From u (fun z => images (h z * (g z)⁻¹)) (sortCost k d+2^w k*2) := by sorry

abbrev In (k d : ℕ) := Letters k d × V k
abbrev Mid (k d : ℕ) := Letters k d × V k × V k

def input (x : Letters k d) : In k d := (x,fun _ => 0)
def mid (x : Letters k d) (v : V k) : Mid k d := (x,starts (Coset.sort x),v)
def start (x : Letters k d) : Mid k d := mid x (fun _ => 0)

abbrev Index (k d : ℕ) := Σ x : Letters k d, Stabilizer (Coset.sort x)

def finish (z : Index k d) : Mid k d := mid z.1 (images z.2.val)
def output (z : Index k d) : In k d :=
  ((Coset.sort z.1).val,images (z.2.val * (Tuple.sort z.1)⁻¹))

def fee (k d : ℕ) :=
  5*(2+sortCost k d)+CosetBoundary.cost k d+2^w k*2

theorem init_cost (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) :
    From (input (k:=k) (d:=d)) start (fee k d) ∧ From (start (k:=k) (d:=d)) input 0 := by sorry

theorem out_cost (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) :
    From (finish (k:=k) (d:=d)) output (fee k d) := by sorry

theorem recover_cost (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) :
    From (output (k:=k) (d:=d)) finish (fee k d) := by sorry

end FourierSchur.CosetRoute

end
end

-- Schur Wiring Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 3.1. Registers with a coherent length and zero-padded word -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SchurFront
open Model NandCompiler BitCircuit
open Tableaux (Word)
open scoped Classical

variable {n d : ℕ}

abbrev VariableInput (n d : ℕ) :=
  {a : ∀ k : Fin (n+1), Word k.val d → ℂ // ∑ k, ∑ x, ‖a k x‖^2 = 1}

abbrev VarWord (n d : ℕ) := Σ k : Fin (n+1), Word k.val d

def zeroWord (hd : 2 ≤ d) (k : Fin (n+1)) (x : Word k.val d) : Word n d :=
  fun i => if h : i.val < k.val then x ⟨i,h⟩ else ⟨0,by omega⟩

def variableWord (hd : 2 ≤ d) (k : Fin (n+1)) (x : Word k.val d) :
    Bits (width (Fin (n+1)) + CosetCode.n n d) :=
  join (code k) (code (zeroWord hd k x))

def variableSource (hd : 2 ≤ d) (a : VariableInput n d) :=
  ∑ k, ∑ x, a.val k x • ket (variableWord hd k x)

def variableFrame (k : Fin (n+1)) (μ : Word n (d+n)) (g : Coset.Perm k.val) :=
  join (code k) (join (code μ) ((FourierCode.code n).input ⟨k,g⟩))

end FourierSchur.SchurFront

end
end

-- Shuffle Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single active list and fixed padding for Lemma 4.4 -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Coset FourierSchur.CosetCode
open FourierSchur.Fisher (Boundaries Orders Vec)
namespace FourierSchur.ShuffleOrder
variable {k : ℕ}

def start (k : ℕ) (i : Addr k) : Addr k := if i.val < k then 0 else i

theorem boundaries (k : ℕ) : Boundaries (start k) := by sorry

def order (p : Perm k) : Orders (start k) :=
  ⟨imagePerm p,fun i => by
    change start k (images p i) = start k i
    by_cases hi : i.val < k
    · rw [images,dif_pos hi,start,if_pos (show (address (p ⟨i.val,hi⟩)).val < k from (p ⟨i.val,hi⟩).isLt),start,if_pos hi]
    · rw [images,dif_neg hi]⟩

theorem fixed (hk : 0 < k) (p : Orders (start k)) (i : Addr k) (hi : k ≤ i.val) :
    p.val i = i := by sorry

theorem inside (hk : 0 < k) (p : Orders (start k)) (i : Fin k) :
    (p.val (address i)).val < k := by sorry

theorem order_inj (k : ℕ) : Function.Injective (order (k := k)) := by sorry

theorem order_surj (hk : 0 < k) : Function.Surjective (order (k := k)) := by sorry

def equiv (hk : 0 < k) : Perm k ≃ Orders (start k) :=
  Equiv.ofBijective order ⟨order_inj k,order_surj hk⟩

theorem split_sum (hk : 0 < k) {V : Type} [AddCommMonoid V] [Module ℂ V]
    (v : Vec (w k) → V) :
    amp (Orders (start k)) • (∑ p : Orders (start k), v (fun i => p.val i)) =
      amp (Perm k) • ∑ g : Perm k, v (images g) := by sorry

end FourierSchur.ShuffleOrder

end
end

-- Shuffle Row
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 4.4. Physical row states and uncomputation by the inverse coset embedding -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Model FourierSchur.Coset FourierSchur.CosetCode
open FourierSchur.BitCircuit FourierSchur.NandCompiler FourierSchur.ShuffleCopy
namespace FourierSchur.ShuffleRow

abbrev Contents (k d : ℕ) := Sorted k (Fin d)
abbrev Row (k d : ℕ) := State (Contents k d)
abbrev base (k d u : ℕ) := n k d + m k + u

variable {k d u : ℕ}

def initial (u : ℕ) (ψ : Row k d) : Space (base k d u) :=
  ∑ μ, ψ μ • ket (inCode u μ.val)

def result (u : ℕ) (ψ : Row k d) : Space (base k d u) :=
  ∑ x, symmetric k (Fin d) ψ x • ket (inCode u x)

def mixed (u : ℕ) (ψ : Row k d) : Space (base k d u) :=
  ∑ μ, ψ μ • amp (Perm k) • ∑ g, ket (outCode u μ g)

theorem in_inj (k d u : ℕ) : Function.Injective (inCode (k := k) (d := d) u) := by sorry

theorem initial_norm (u : ℕ) (ψ : Row k d) : ‖initial u ψ‖ = ‖ψ‖ := by sorry

theorem result_norm (u : ℕ) (ψ : Row k d) : ‖result u ψ‖ = ‖ψ‖ := by sorry

def embedded (u : ℕ) (a : Letters k d → ℂ) : Space (base k d u) :=
  ∑ μ : Contents k d, ∑ g : Perm k,
    (amp (Stabilizer μ) * a (recover μ g).val) • ket (outCode u μ g)

theorem mixed_eq (u : ℕ) (ψ : Row k d) :
    embedded u (fun x => symmetric k (Fin d) ψ x) = mixed u ψ := by sorry

def Emits (c : Circuit (base k d u)) (ε : ℝ) : Prop :=
  ∀ a : Letters k d → ℂ, Error c (∑ x, a x • ket (inCode u x))
    (embedded u a) (ε * ‖∑ x, a x • ket (inCode u x)‖)

theorem erase {c : Circuit (base k d u)} {ε : ℝ} (h : Emits c ε) (ψ : Row k d) :
    Error (dagger c) (mixed u ψ) (result u ψ) (ε * ‖ψ‖) := by sorry

theorem sort_small (hk : k ≤ 1) (x : Letters k d) : (sort x).val = x := by sorry

def small_equiv (d : ℕ) (hk : k ≤ 1) : Contents k d ≃ Letters k d where
  toFun := Subtype.val
  invFun := sort
  left_inv := sort_id
  right_inv := sort_small hk

theorem small_amp (hk : k ≤ 1) (μ : Contents k d) : amp (Orbit μ) = 1 := by sorry

theorem small (u : ℕ) (hk : k ≤ 1) (ψ : Row k d) : initial u ψ = result u ψ := by sorry

end FourierSchur.ShuffleRow

end
end

-- Fisher Overlap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 4.3. Tensor-product success amplitude and error

Only the matrix elements from the prescribed input columns to the
target basis are needed. Unitarity accounts for all leakage, including
amplitudes on nonzero work registers.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord (Word)
open FourierSchur.BitCircuit FourierSchur.NandCompiler FourierSchur.Model
namespace FourierSchur.Fisher
open scoped InnerProductSpace Classical ComplexConjugate

variable {w m u : ℕ}

def distanceRange (x : Word w) : {y : Word w // y ≤ x} ≃ Fin (x.val+1) where
  toFun y := ⟨y.val.val,Nat.lt_succ_of_le y.property⟩
  invFun i := ⟨⟨i.val,i.isLt.trans_le x.isLt⟩,Nat.le_of_lt_succ i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem choices_count (s : Labels w) :
    Fintype.card (Orders s.val) = ∏ i, ((reflect s.val i).val + 1) := by sorry

def weight (a : Word w → ℝ) (s : Labels w) : ℝ :=
  ∏ i, Real.sqrt (((reflect s.val i).val : ℝ)+1) * a (reflect s.val i)

theorem overlap (f : Labels w → Space (wires w m u)) (a : Word w → ℝ)
    (h : ∀ (s r : Labels w) (p : Orders r.val),
      f s (dest m u r p) = if r = s then ∏ i, (a (reflect r.val i) : ℂ) else 0)
    (r s : Labels w) :
    ⟪target m u r,f s⟫_ℂ = if r = s then (weight a r : ℂ) else 0 := by sorry

theorem product_bound {I : Type} [Fintype I] (v : I → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hv : ∀ i, 0 ≤ v i ∧ 1-ε ≤ v i) :
    1 - Fintype.card I * ε ≤ ∏ i, v i := by sorry

theorem padded_power {n : ℕ} (hn : 2 ≤ n) : 2^Nat.clog 2 n ≤ 2*n := by sorry

theorem weight_bound (n b : ℕ) (hn : 2 ≤ n) (a : Word (Nat.clog 2 n) → ℝ)
    (ha : ∀ x, 0 ≤ a x ∧ 1 - ((2:ℝ)^b)⁻¹ ^ 16 / 2 ≤ Real.sqrt ((x.val:ℝ)+1) * a x)
    (s : Labels (Nat.clog 2 n)) :
    1 - (2*(n:ℝ)/((2:ℝ)^b)^2)^2/2 ≤ weight a s := by sorry

end FourierSchur.Fisher

end
end

-- Fisher Padding
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 4.3. Padding arbitrary contiguous list labels

A monotone label on n positions describes any collection of contiguous
lists. Labels skipped by the monotone function represent empty lists.
Every padded position receives a separate singleton list.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord (Word)
namespace FourierSchur.Fisher

variable {n q w : ℕ} (c : Fin n → Fin q) (h : n ≤ 2^w)

def least (i : Fin n) : Fin n :=
  (Finset.univ.filter (fun j => c j = c i)).min' ⟨i,by simp⟩

theorem least_label (i : Fin n) : c (least c i) = c i := by sorry

theorem least_le (i j : Fin n) (he : c j = c i) : least c i ≤ j := by sorry

theorem least_iff (i j : Fin n) : least c i = least c j ↔ c i = c j := by sorry

def startAt (i : Word w) : Word w :=
  if hi : i.val < n then Fin.castLE h (least c ⟨i.val,hi⟩) else i

theorem start_valid (hc : Monotone c) : Boundaries (startAt c h) := by sorry

theorem start_class (i j : Fin n) :
    startAt c h (Fin.castLE h i) = startAt c h (Fin.castLE h j) ↔ c i = c j := by sorry

theorem padding_fixed (p : Orders (startAt c h)) (i : Word w) (hi : n ≤ i.val) :
    p.val i = i := by sorry

theorem padding_active (p : Orders (startAt c h)) (i : Fin n) :
    (p.val (Fin.castLE h i)).val < n := by sorry

end FourierSchur.Fisher

end
end

-- Shuffle Stage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Initialization and erasure of the fixed list boundary in Lemma 4.4 -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Model FourierSchur.NandCompiler FourierSchur.Control
open FourierSchur.ShuffleWire FourierSchur.ShuffleCopy
namespace FourierSchur.ShuffleStage

variable {I J : Type} {n k m : ℕ}

def zeroed (z : Bits m → Bits k) (x : Bits m) : Bits k :=
  fun j => z x j ^^ z (zeros m) j

theorem zeroed_zero (z : Bits m → Bits k) : zeroed z (zeros m) = zeros k := by sorry

theorem window_zero {p : Fin m ↪ Fin k} {z : Bits m → Bits k} (h : Reads p z) :
    Reads p (zeroed z) := by sorry

theorem unlabel (z : Bits m → Bits k) :
    ∃ c : Circuit k, c.length ≤ k ∧
      ∀ x, run c (ket (z x)) = ket (zeroed z x) := by sorry

variable [Fintype I] [Fintype J]

theorem compile (f : I → Bits m → Bits n) (z : Bits m → Bits k)
    (hf : Window f) (hi : Function.Injective (fun i => f i (zeros m)))
    (hz : Window (fun _ : Unit => z)) (g : J → Bits m)
    (v : ℂ) (δ : ℝ) (c : Circuit k)
    (hc : Error c (ket (z (zeros m))) (v • ∑ j, ket (z (g j))) δ) :
    ∃ d : Circuit (n+k), d.length ≤ c.length + 2*k ∧
      ∀ β : I → ℂ,
        Error d (∑ i, β i • ket (join (f i (zeros m)) (zeros k)))
          (∑ i, β i • v • ∑ j, ket (join (f i (g j)) (zeros k)))
          (δ * ‖(WithLp.toLp 2 β : EuclideanSpace ℂ I)‖) := by sorry

end FourierSchur.ShuffleStage

end
end

-- Label Conversion Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 4.5. Cost bounds for the joins

Only the two alphabet routines see a wide letter payload. The joins
using R² records have key and payload width O(log n).
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.LabelConversion

variable {n d R m u v : ℕ}

def work (n d : ℕ) : ℕ := (min n d * min n d + n * Nat.clog 2 d) * digits n ^ 4

def budget (n d : ℕ) : ℕ := 10^12 * work n d

theorem dig_pos (hn : 2 ≤ n) : 1 ≤ digits n := by sorry

theorem bit_pos (hd : 2 ≤ d) : 1 ≤ Nat.clog 2 d := by sorry

theorem work_small (hn : 2 ≤ n) (hd : 2 ≤ d) {p : ℕ} (hp : p ≤ 4) :
    (min n d * min n d + n) * digits n ^ p ≤ work n d := by sorry

theorem work_base (hn : 2 ≤ n) (hd : 2 ≤ d) :
    min n d * min n d + n ≤ work n d := by sorry

theorem log_join (hn : 2 ≤ n) (hm : m ≤ 2 * (min n d * min n d+n)) :
    Nat.clog 2 (2*m) ≤ 4*digits n := by sorry

theorem join_bound (hn : 2 ≤ n) (hd : 2 ≤ d) (hm : 0 < m)
    (hm' : m ≤ 2 * (min n d * min n d+n)) (hw : u+v ≤ 3*digits n) :
    m*4 + SortedJoin.nodes u v m ≤ 30000000 * work n d := by sorry

theorem work_letters (hn : 2 ≤ n) (hd : 2 ≤ d) :
    n*Nat.clog 2 d ≤ work n d := by sorry

theorem rank_bound (hn : 2 ≤ n) (hd : 2 ≤ d) :
    LabelRank.budget n d ≤ 200000000 * work n d := by sorry

theorem split_bound (hn : 2 ≤ n) (hd : 2 ≤ d) :
    splitNodes n + fuseNodes n ≤ 28 * work n d := by sorry

theorem work_linear (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hm : m ≤ 2 * (min n d * min n d+n)) {p c : ℕ} (hp : p ≤ c*digits n) :
    m*p ≤ 2*c*work n d := by sorry

end FourierSchur.LabelConversion

end
end

-- Small Corners Bits Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.7. Paired lists of addable and removable contents

Every record includes a validity bit, a positive term, and a negative
term. The two terms have values through k. Lists run in row order.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 2048
noncomputable section
open scoped Classical
namespace FourierSchur.SmallCornersBits
open Tableaux SmallCorner SmallFourier
open AlphabetRestriction (lengths lengths_mono)
open BitCircuit RoutingCircuit
open LabelConversion (digits idx Index idx_val idx_le fixed)
open Finset
variable {k : ℕ} {s : Shape k}

abbrev Input (k : ℕ) := Σ s : Shape k, SYT s

def source (x : Input k) : SmallValid.Path k := SmallValid.path x.2

def cap (k : ℕ) := Nat.sqrt (2*k) + 1
instance cap_neZero (k : ℕ) : NeZero (cap k) := ⟨Nat.succ_ne_zero _⟩

abbrev Item (k : ℕ) := Bool × Fin (k+1) × Fin (k+1)
abbrev Line (k : ℕ) := Fin (cap k) → Item k
abbrev Data (k : ℕ) := Line k × Line k

def value (z : Item k) : ℤ := (z.2.1.val:ℤ) - z.2.2.val

def rows (s : Shape k) (i : Fin (k+1)) : Fin (k+1) :=
  ⟨lengths s i.val,Nat.lt_succ_of_le (length_le s _)⟩

def count (s : Shape k) := (SmallDimension.corners s).card

def ordered (s : Shape k) : Fin (count s) ≃ Down s :=
  ((SmallDimension.corners s).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight (fun i => by simp [SmallDimension.corners]))

theorem count_lt (s : Shape k) : count s < cap k := by sorry

theorem ordered_strict (s : Shape k) : StrictMono (fun i => (ordered s i).val) := by sorry

def down (s : Shape k) : Down s ↪ Fin (cap k) where
  toFun j := ⟨((ordered s).symm j).val,((ordered s).symm j).isLt.trans (count_lt s)⟩
  inj' := fun _ _ h => (ordered s).symm.injective (Fin.ext (congrArg (@Fin.val (cap k)) h))

def chain (s : Shape k) : Option (Down s) ≃ Up s :=
  (Equiv.ofBijective nextRow (nextRow_bijective s)).trans (SmallCorner.rows s)

def offset (s : Shape k) : Option (Down s) → Fin (cap k)
  | none => ⟨0,Nat.succ_pos _⟩
  | some j => ⟨((ordered s).symm j).val+1,
      (Nat.succ_le_of_lt ((ordered s).symm j).isLt).trans_lt (count_lt s)⟩

theorem offset_injective (s : Shape k) : Function.Injective (offset s) := by sorry

def up (s : Shape k) : Up s ↪ Fin (cap k) :=
  (chain s).symm.toEmbedding.trans ⟨offset s,offset_injective s⟩

def blank (k : ℕ) : Item k := (false,0,0)

def entry (s : Shape k) (b : Bool) (i : ℕ) : Item k :=
  if h : i < count s then
    let j := (ordered s ⟨i,h⟩).val
    (true, rows s (if b then j.succ else j.castSucc), j.succ)
  else blank k

def book (s : Shape k) : Data k :=
  (fun i => if i.val = 0 then (true,rows s 0,0) else entry s true (i.val-1),
   fun i => entry s false i.val)

theorem count_eq (s : Shape k) : count s = Fintype.card (Down s) := by sorry

theorem entry_valid (s : Shape k) (b : Bool) (i : ℕ) :
    (entry s b i).1 = true ↔ i < count s := by sorry

theorem down_range (s : Shape k) (i : Fin (cap k)) :
    i ∈ Set.range (down s) ↔ i.val < count s := by sorry

theorem up_chain (s : Shape k) (j : Option (Down s)) :
    up s (chain s j) = offset s j := by sorry

theorem up_range (s : Shape k) (i : Fin (cap k)) :
    i ∈ Set.range (up s) ↔ i.val < count s + 1 := by sorry

theorem down_valid (s : Shape k) (i : Fin (cap k)) :
    ((book s).2 i).1 = true ↔ i ∈ Set.range (down s) := by sorry

theorem up_valid (s : Shape k) (i : Fin (cap k)) :
    ((book s).1 i).1 = true ↔ i ∈ Set.range (up s) := by sorry

theorem row_chain (s : Shape k) (j : Option (Down s)) :
    (SmallCorner.rows s).symm (chain s j) = nextRow j := by sorry

theorem down_value (i : Down s) : value ((book s).2 (down s i)) = yZ i := by sorry

theorem up_value (i : Up s) : value ((book s).1 (up s i)) = xZ i := by sorry

theorem order_down (i j : Down s) : down s i < down s j ↔ i.val < j.val := by sorry

theorem row_cross (i : Up s) (j : Down s) :
    up s i ≤ down s j ↔ ((SmallCorner.rows s).symm i).val.val ≤ j.val.val := by sorry

theorem row_order (i j : Up s) :
    up s i < up s j ↔
      ((SmallCorner.rows s).symm i).val.val < ((SmallCorner.rows s).symm j).val.val := by sorry

theorem up_order (i j : Up s) (h : up s i < up s j) : x j < x i := by sorry

theorem left_order (i : Up s) (j : Down s) (h : up s i ≤ down s j) : y j < x i := by sorry

theorem right_order (i : Up s) (j : Down s) (h : down s j < up s i) : x i < y j := by sorry

theorem cap_le (k : ℕ) : cap k ≤ 2*Nat.sqrt k + 1 := by sorry

end FourierSchur.SmallCornersBits

end
end

-- Label Conversion Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 4.5. Cumulative row lengths by one sorted join

A row has an initial zero-length update followed by one update for
each of its cells. The key is the concatenation of its row and letter
rank. Every level queries that key. Sorted predecessor tie-breaking
chooses the final column among repeated letters.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.LabelConversion

open BitCircuit RoutingCircuit RoutingRecord Finset

variable {n R : ℕ}

abbrev Cols (n : ℕ) := Fin n → Index n
abbrev Ranked (n : ℕ) := (Cols n × Cols n) × Cols n
abbrev Grid (n R : ℕ) := Fin (R*R) → Index n

def rowKey (n : ℕ) (r k : Fin R) : Word (digits n + digits n) :=
  combine (idx n r.val,idx n k.val)

theorem rowKey_le (hR : R ≤ n) (r k s l : Fin R) :
    rowKey n r k ≤ rowKey n s l ↔ slot r k ≤ slot s l := by sorry

def first (r : Fin R) : Fin R := ⟨0,by have := r.isLt; omega⟩

theorem first_le (r k : Fin R) : slot r (first r) ≤ slot r k := by sorry

theorem row_interval (hR : R ≤ n) {p j r k : Fin R}
    (h₀ : rowKey n r (first r) ≤ rowKey n p j)
    (h₁ : rowKey n p j ≤ rowKey n r k) : p = r := by sorry

def queries (n R : ℕ) : Queries (digits n + digits n) (R*R) :=
  fun j => rowKey n (coord j).1 (coord j).2

namespace Layout

def rows (t : Layout n R) : Cols n := fun i => idx n (t.row i).val
def columns (t : Layout n R) : Cols n := fun i => idx n (t.column i)
def ranks (t : Layout n R) : Cols n := fun i => idx n (t.level i).val
def ranked (t : Layout n R) : Ranked n := ((t.rows,t.columns),t.ranks)
def grid (t : Layout n R) : Grid n R :=
  fun j => idx n (t.length (coord j).1 (coord j).2)

theorem grid_slot (t : Layout n R) (r k : Fin R) :
    t.grid (slot r k) = idx n (t.length r k) := by sorry

def updates (t : Layout n R) : Updates (digits n + digits n) (digits n) (R+n) :=
  Fin.append (fun r => (rowKey n r (first r),idx n 0))
    (fun i => (rowKey n (t.row i) (t.level i),idx n (t.column i+1)))

theorem read_slot (t : Layout n R) (hR : R ≤ n) (r k : Fin R) :
    lookup t.updates (queries n R) (slot r k) = t.grid (slot r k) := by sorry

theorem read_grid (t : Layout n R) (hR : R ≤ n) :
    lookup t.updates (queries n R) = t.grid := by sorry

theorem updates_cost (n R : ℕ) :
    From (@ranked n R) (@updates n R) ((R+n)*(6*digits n+4)) := by sorry

def forwardNodes (n R : ℕ) :=
  (R+n)*(6*digits n+4) + 2 + joinNodes (digits n+digits n) (digits n) (R+n) (R*R)

theorem forward (n R : ℕ) (hR : R ≤ n) :
    From (@ranked n R) (@grid n R) (forwardNodes n R) := by sorry

end Layout
end FourierSchur.LabelConversion

/-!
# Lemma 4.5. Recovering the cells by interval assignment

One prefix loop on the terminal row lengths determines the global
offsets. Within each row the previous level supplies the relative
offset of an interval. The last eligible update at index i determines
its row and level even for a run of repeated endpoints.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.LabelConversion.Layout

open BitCircuit RoutingCircuit RoutingRecord RoutingNetwork PrefixCircuit

variable {n R : ℕ}

/-- Payload selected by each cell index in the sorted interval join. -/
def scatter (t : Layout n R) (p : Grid n R) : Cols n :=
  lookup (fun j => (idx n (t.start j), p j)) (fun i => idx n i.val)

theorem scatter_eq (t : Layout n R) (p : Grid n R) (i : Fin n) :
    t.scatter p i = p (t.address i) := by sorry

def traceRows (t : Layout n R) : Fin (R+1) → Index n := fun r => idx n (t.offset r.val)

def traced (t : Layout n R) := (t.grid,t.traceRows)

def traceNodes (n R : ℕ) := 2 + R*(6*digits n+2)

theorem trace_cost (n R : ℕ) : From (@grid n R) (@traceRows n R) (traceNodes n R) := by sorry

def starts (t : Layout n R) : Grid n R := fun j => idx n (t.start j)

theorem starts_cost (n R : ℕ) :
    From (@traced n R) (@starts n R) (R*R*(6*digits n+4)) := by sorry

def scatterNodes (n R : ℕ) :=
  (R*R*(6*digits n+4) + 2) + 2 + joinNodes (digits n) (digits n) (R*R) n

theorem scatter_cost (p : Layout n R → Grid n R) (hp : From (@traced n R) p 2) :
    From (@traced n R) (fun t => t.scatter (p t)) (scatterNodes n R) := by sorry

theorem rows_cost (n R : ℕ) :
    From (@traced n R) (@rows n R) (scatterNodes n R) := by sorry

theorem ranks_cost (n R : ℕ) :
    From (@traced n R) (@ranks n R) (scatterNodes n R) := by sorry

theorem columns_cost (n R : ℕ) :
    From (@traced n R) (@columns n R) (scatterNodes n R + n*(20*digits n+17)) := by sorry

def backwardNodes (n R : ℕ) :=
  traceNodes n R + (3*scatterNodes n R + n*(20*digits n+17))

theorem backward (n R : ℕ) :
    From (@grid n R) (@ranked n R) (backwardNodes n R) := by sorry

end FourierSchur.LabelConversion.Layout

end
end
end

-- Label Conversion Tableau
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 4.5. Ranked layouts of semistandard tableaux

Identify the row-major list with the sorted interval layout, using
strictness down columns for the row bound and monotonicity across each
row for the order of occupied levels.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.LabelConversion

open Tableaux Finset

variable {n d : ℕ}

def actualRow (t : Tableau n d) (i : Fin n) : Fin (min n d) :=
  ⟨(raw t i).1.1.val,lt_min (raw t i).1.1.isLt
    ((row_le_letter t.2 (SchurCode.rowMajor t.1 i)).trans_lt (symbols t i).isLt)⟩

def actualLevel (t : Tableau n d) (i : Fin n) : Fin (min n d) :=
  ⟨(LabelRank.rank (symbols t) i).val, LabelRank.rank_lt _ _⟩

def actual (t : Tableau n d) : Layout n (min n d) where
  row := actualRow t
  level := actualLevel t
  sorted := by
    intro i j hij
    apply slot_le.mpr
    have h := (SchurCode.rowMajor_order t.1).monotone hij
    rcases Prod.Lex.le_iff.mp h with h|⟨hr,hc⟩
    · exact Or.inl h
    · refine Or.inr ⟨Fin.ext (congrArg (fun z : Fin n => z.val) hr),?_⟩
      exact LabelRank.rank_mono (symbols t) i j (t.2.property.1
        (show SchurCode.rowMajor t.1 i ≤ SchurCode.rowMajor t.1 j from ⟨hr.le,hc⟩))

theorem actual_row_eq (t : Tableau n d) (i j : Fin n) :
    (actual t).row i = (actual t).row j ↔
      row (SchurCode.rowMajor t.1 i) = row (SchurCode.rowMajor t.1 j) := by sorry

theorem actual_column (t : Tableau n d) (i : Fin n) :
    (actual t).column i = (raw t i).1.2.val := by sorry

theorem actual_ranks (t : Tableau n d) (i : Fin n) :
    idx n ((actual t).level i).val = LabelRank.rank (symbols t) i := by sorry

/-- Reindex each counted row by the actual cells of the diagram. -/
theorem actual_length (t : Tableau n d) (r k : Fin (min n d))
    (p : Cell t.1 → Prop) [DecidablePred p]
    (hp : ∀ i, (actual t).level i ≤ k ↔ p (SchurCode.rowMajor t.1 i)) :
    (actual t).length r k = #{c | (row c).val = r.val ∧ p c} := by sorry

/-- On an occupied level, this is the length in the corresponding GT shape. -/
theorem occupied_length (t : Tableau n d) (r k : Fin (min n d))
    (hk : k.val < (LabelRank.letters (symbols t)).card) :
    (actual t).length r k =
      ((gt t.2 ((LabelRank.alphabet (symbols t) k).2.val+1)).filter
        fun c => (row c).val = r.val).card := by sorry

theorem unused_level (t : Tableau n d) (r k : Fin (min n d))
    (hk : (LabelRank.letters (symbols t)).card ≤ k.val) :
    (actual t).length r k = #{c : Cell t.1 | (row c).val = r.val} := by sorry

theorem unused_row (t : Tableau n d) (r k : Fin (min n d))
    (hr : height t.1 ≤ r.val) : (actual t).length r k = 0 := by sorry

end FourierSchur.LabelConversion

end
end

-- Tensor Rows Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Section 8. Physical row data and letter-by-row occupation numbers. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorRows
open LabelConversion Finset

abbrev Source (l a : ℕ) := Fin (l+1) × (Fin l → Fin a) × (Fin l → Fin a)
abbrev bits (m : ℕ) := Nat.clog 2 (2*m)
abbrev Counts (a : ℕ) := Fin a → Fin a → BitVec (bits (a*a))

def budget (a : ℕ) := 1000000000000*(a*a)*(Nat.clog 2 (a*a+1)+1)^6

variable {l a : ℕ}

def Valid (y : Source l a) : Prop :=
  (∀ i : Fin l, y.1.val ≤ i.val → (y.2.1 i).val = 0 ∧ (y.2.2 i).val = 0) ∧
  ∀ i j : Fin l, i ≤ j → j.val < y.1.val →
    slot (y.2.1 i) (y.2.2 i) ≤ slot (y.2.1 j) (y.2.2 j)

def count (y : Source l a) (j r : Fin a) :=
  #{i : Fin l | i.val < y.1.val ∧ y.2.1 i = r ∧ y.2.2 i = j}

def counts (y : Source l a) : Counts a := fun j r => BitVec.ofNat _ (count y j r)

theorem fits (m : ℕ) (hm : 0 < m) : m < 2^bits m := by sorry

theorem count_le (y : Source l a) (j r : Fin a) : count y j r ≤ l := by sorry

theorem counts_nat (ha : 2 ≤ a) (hl : l ≤ a^2) (y : Source l a) (j r : Fin a) :
    (counts y j r).toNat = count y j r := by sorry

theorem count_total (y : Source l a) : ∑ j, ∑ r, count y j r = y.1.val := by sorry

end FourierSchur.TensorRows

end
end

-- Tensor Rows Lookup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Section 8. Prefix endpoints of an ordered stream with an inert last
symbol. Two stable predecessor joins convert between the stream and
the array of multiplicities. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorRows
open LabelConversion RoutingRecord Finset
variable {l m w : ℕ}

abbrev Stream (l m : ℕ) := Fin l → Fin (m+1)
abbrev Tape (n w : ℕ) := Fin n → Word w

def cut (x : Stream l m) (r : ℕ) := #{i | (x i).val < r}
def freq (x : Stream l m) (r : Fin m) := #{i | x i = r.castSucc}

theorem cut_le (x : Stream l m) (r : ℕ) : cut x r ≤ l := by sorry

theorem cut_zero (x : Stream l m) : cut x 0 = 0 := by sorry

theorem cut_add (x : Stream l m) (r : Fin m) : cut x r.val + freq x r = cut x (r.val+1) := by sorry

theorem cut_mono (x : Stream l m) : Monotone (cut x) := by sorry

theorem cut_iff {x : Stream l m} (hx : Monotone x) (i : Fin l) (j : Fin (m+1)) :
    cut x j.val ≤ i.val ↔ j ≤ x i := by sorry

def num (w i : ℕ) : Word w := (BitVec.ofNat w i).toFin

theorem num_val {i : ℕ} (hi : i < 2^w) : (num w i).val = i := by sorry

theorem num_le {i j : ℕ} (hi : i < 2^w) (hj : j < 2^w) :
    num w i ≤ num w j ↔ i ≤ j := by sorry

def updates (w : ℕ) (x : Stream l m) : Updates w w (l+1) :=
  Fin.cons (num w 0,num w 0) (fun i => (num w (x i).val,num w (i.val+1)))

def ask (w n : ℕ) : Queries w n := fun i => num w i.val

def ends (w : ℕ) (x : Stream l m) : Tape m w :=
  fun j => num w (cut x (j.val+1))

theorem collect {x : Stream l m} (hx : Monotone x) (hm : m < 2^w) :
    lookup (updates w x) (ask w m) = ends w x := by sorry

def starts (w : ℕ) (x : Stream l m) : Tape (m+1) w := fun j => num w (cut x j.val)

def boundaries (w : ℕ) (p : Tape (m+1) w) (x : Stream l m) : Updates w w (m+1) :=
  fun j => (starts w x j,p j)

theorem expand {x : Stream l m} (hx : Monotone x) (hl : l < 2^w) (p : Tape (m+1) w) :
    lookup (boundaries w p x) (ask w l) = p ∘ x := by sorry

end FourierSchur.TensorRows

end
end

-- Sign Complete
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The physical height-to-width conversion at every capacity -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SignComplete
open SignRoom Model GateBounds

def cost (n : ℕ) := 200000000 * (n+1) * (Nat.clog 2 (n+1)+1)^3

theorem circuits (n : ℕ) : Pair (FourierCode.code n) (cost n) := by sorry

theorem height {n w : ℕ} {g ε : ℝ} (h : (narrow Main.data n w).has g ε) :
    (short Main.data n w).both (g + cost n) ε := by sorry

end FourierSchur.SignComplete

end
end

-- Label Rank Forward
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical equivalence between the cell letters and the alphabet with ranks

The circuit count includes both deterministic sweeps for uncomputation
and the register transfer. All ancillary registers finish in zero. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.LabelRank
open BitCircuit RoutingCircuit RoutingRecord PhysicalRouting
variable {n d : ℕ}
open LabelRankCost (mass mass_ge scan_bound budget_eq small logpos)

theorem forward (n d : ℕ) (hn : 2 ≤ n) (_hd : 2 ≤ d) :
    From (fun x : Fin n → Fin d => x) (fun x => (alphabet x,rank x)) (budget n d) := by sorry

theorem physical (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    Reversible (fun x : Fin n → Fin d => x) (fun x => (alphabet x,rank x))
      (400*budget n d) := by sorry

theorem occupied (x : Fin n → Fin d) (j : Fin (min n d)) :
    (alphabet x j).1 = true ↔ j.val < (letters x).card := by sorry

theorem strict_alphabet (x : Fin n → Fin d) (i j : Fin (min n d))
    (h : i < j) (hj : (alphabet x j).1 = true) : (alphabet x i).2 < (alphabet x j).2 := by sorry

theorem budget_linear (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    budget n d ≤ 200000000 * (n*Nat.clog 2 d) * (Nat.clog 2 (n+1))^4 := by sorry

theorem physical_linear (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    Reversible (fun x : Fin n → Fin d => x) (fun x => (alphabet x,rank x))
      (80000000000 * (n*Nat.clog 2 d) * (Nat.clog 2 (n+1))^4) := by sorry

end FourierSchur.LabelRank

end
end

-- Pulse Sparse Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Boolean circuits for the sparse table operations in Appendix H.1

The bounds count fan-in-two gates. Neither the universe of addresses nor
the set of possible mode words is enumerated in these circuits.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.StableRouting
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit
namespace FourierSchur.PulseSparse

variable {p b m K r s t : ℕ}
variable {X A B : Type} [Encoding A] [Encoding B] {u : X → A}

theorem constant (u : X → A) (v : B) : From u (fun _ => v) 2 := by sorry

theorem mux {flag : X → Bool} {a d : X → B} (h : From u flag r)
    (hx : From u a s) (hy : From u d t) :
    From u (fun x => if flag x then a x else d x) (r+(s+t)+width B*3) := by sorry

theorem cmp {a d : X → Word p} (ha : From u a s) (hd : From u d t) :
    From u (fun x => decide (d x < a x)) (s+t+(4*p+5)) := by sorry

theorem row_width (p b : ℕ) : width (Row p b) = p+1+b := by sorry

theorem sort_cost (p b m : ℕ) :
    From (fun x : Table p b m => x) sort (SortedJoin.sortNodes p b m) := by sorry

def rowCost (p b : ℕ) := 10*(p+1+b)+12

theorem clean_cost (p b m : ℕ) :
    From (fun x : Table p b m => x) clean (m*rowCost p b) := by sorry

theorem drop_cost (p b m : ℕ) :
    From (fun x : Table p b m => x) dropZero (m*rowCost p b) := by sorry

def codeQ (q : Requests p K) (i : Fin K) := addr (q i)

theorem join_cost (p b m K : ℕ) :
    From (fun x : Table p b m × Requests p K => (x.1,codeQ x.2))
      (fun x => join x.1 x.2) (K*2) := by sorry

def expandCost (p b m K : ℕ) :=
  K*2 + SortedJoin.sortNodes p b (m+K) + (m+K)*rowCost p b + SortedJoin.sortNodes p b (m+K)

theorem expand_cost (p b m K : ℕ) :
    From (fun x : Table p b m × Requests p K => (x.1,codeQ x.2))
      (fun x => expand x.1 x.2) (expandCost p b m K) := by sorry

def compressCost (p b m : ℕ) := m*rowCost p b + SortedJoin.sortNodes p b m

theorem compress_cost (p b m : ℕ) :
    From (fun x : Table p b m => x) compress (compressCost p b m) := by sorry

theorem clip_cost (p b m K : ℕ) :
    From (fun x : Table p b (m+K) => x) (clip (m := m) (K := K)) 0 := by sorry

theorem overflow_cost (p b m K : ℕ) :
    From (fun x : Table p b (m+K) => x) (overflow m K) (4*(p+1)+7) := by sorry

end FourierSchur.PulseSparse

end
end

-- Small Valid Chunk
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. One table lookup checks a whole pair of chunks. Only the result
bits need be retained between calls, not the routing history. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FourierSchur.SmallValid
open BitCircuit RoutingCircuit RoutingRecord SparseLookup
open scoped Classical
variable {k r m : ℕ} (c : Chunks k r m)

abbrev Reports (k m : ℕ) := Fin m → Bool × Tag (bits k)

def lookupPrice (k m : ℕ) :=
  m * (6 * bits k + 6) + (m+m)*rate (depth (bits k))

def flagPrice (k m : ℕ) :=
  lookupPrice k m + m * (24*(bits k+1))

variable {p q : Raw k → RawPath k}

theorem lookup_cost (hp : HasCost p 0) (hq : HasCost q 0)
    (hm : 0 < m) (hm' : m ≤ k) (u : Rule) (b a : Fin r) :
    HasCost (fun z => report c u (decode (p z)) (decode (q z)) b a)
      (lookupPrice k m) := by sorry

theorem flag_cost (hp : HasCost p 0) (hq : HasCost q 0)
    (hm : 0 < m) (hm' : m ≤ k) (u : Rule) (b a : Fin r) :
    HasCost (fun z => result c u (decode (p z)) (decode (q z)) b a)
      (flagPrice k m) := by sorry

end FourierSchur.SmallValid

end
end

-- Small Valid Fold
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. A linear number of Boolean gates combines a batch of answers
even when all entries of the rectangular padded batch are used. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
noncomputable section
namespace FourierSchur.SmallValid
open BitCircuit
open scoped Classical
variable {A I : Type} [Encoding A] {s r m : ℕ}

def reduce (b : Bool) (S : Finset I) (f : I → Bool) : Bool :=
  if b then decide (∀ i ∈ S, f i = true) else decide (∃ i ∈ S, f i = true)

theorem reduce_insert (b : Bool) (i : I) (S : Finset I) (f : I → Bool) :
    reduce b (insert i S) f =
    (if b then (· && ·) else (· || ·)) (f i) (reduce b S f) := by sorry

theorem reduce_cost {f : I → A → Bool} (hf : ∀ i, HasCost (f i) s) (b : Bool)
    (S : Finset I) :
    HasCost (fun a => reduce b S (fun i => f i a)) (S.card*(s+1)+2) := by sorry

def combine (u : Rule) (f : Fin r → Fin m → Bool) : Bool :=
  decide (∀ i, Comb u (fun j => f j i))

theorem combine_cost (u : Rule) (r m : ℕ) :
    HasCost (combine (r:=r) (m:=m) u) (m*(r+3)+2) := by sorry

def checkAll (f : Fin r → Bool) := decide (∀ i, f i = true)

theorem checkAll_cost (r : ℕ) : HasCost (checkAll (r:=r)) (r+2) := by sorry

end FourierSchur.SmallValid

end
end

-- Small Valid Pattern
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Two injectivity tests, four predecessor tests and one comparison
of the two sets of cells characterize the full Fourier label code. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.SmallValid
open Tableaux BitCircuit
open scoped Classical

abbrev Test := Option (Bool × Option Bool)
variable {k r m : ℕ} (c : Chunks k r m)

def mode : Test → Rule
  | none => .cover
  | some (_,none) => .unique
  | some (_,some b) => .prev b

def read (a : Bool) (z : Raw k) := if a then z.2 else z.1
def side (b : Bool) : Test → Bool
  | none => b
  | some (a,_) => a

def tests (z : Raw k) (t : Test) : Prop :=
  Pass c (mode t) (decode (read (side false t) z)) (decode (read (side true t) z))

theorem tests_one (hc : Covers c) (z : Raw k) (a : Bool) :
    (∀ o : Option Bool, tests c z (some (a,o))) ↔ Valid (decode (read a z)) := by sorry

def accepted (z : Raw k) := decide (PairValid (decode z.1) (decode z.2))

theorem tests_iff (hc : Covers c) (z : Raw k) :
    (∀ t, tests c z t) ↔ accepted z = true := by sorry

theorem accepted_iff (z : Raw k) :
    accepted z = true ↔ ∃ L : FourierLabel k, code (label L) = code z := by sorry

def groups (r : ℕ) : Fin (7*r) ≃ Test × Fin r :=
  Fintype.equivOfCardEq (by simp [Test])

end FourierSchur.SmallValid

end
end

-- Small Valid Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. The number of chunks absorbs the logarithmic workspace cost
of one sorting network. A short final chunk repeats the last cell. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.SmallValid
variable {k : ℕ}

def blocks (k : ℕ) := (bits k + 1)^3
def spanSize (k : ℕ) := (k-1) / blocks k + 1

theorem blocks_pos (k : ℕ) : 0 < blocks k := by sorry

theorem span_pos (k : ℕ) : 0 < spanSize k := by sorry

theorem span_le (h : 0 < k) : spanSize k ≤ k := by sorry

theorem fits (k : ℕ) : k ≤ blocks k * spanSize k := by sorry

theorem total (k : ℕ) : blocks k * spanSize k ≤ k + blocks k := by sorry

def chunks (h : 0 < k) : Chunks k (blocks k) (spanSize k) :=
  fun a j => ⟨min (j.val + spanSize k * a.val) (k-1),
    (min_le_right ..).trans_lt (by omega)⟩

theorem covering (h : 0 < k) : Covers (chunks h) := by sorry

end FourierSchur.SmallValid

end
end

-- Sparse Fisher
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 4.3. Reversible product of Fisher–Yates transpositions

Both Boolean circuits work simultaneously on all allowed parameter values.
The physical circuit clears the digit register, all table entries, and
all comparison bits. Only the permutation image list remains.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingRecord
open FourierSchur.Fisher FourierSchur.PhysicalRouting
namespace FourierSchur.SparseFisher

variable {X : Type} {w : ℕ}

def budget (w : ℕ) := 100000000 * 2^w * (w+1)^5

theorem forward_bound (w : ℕ) : SparseForward.charge w w ≤ budget w := by sorry

theorem inverse_bound (w : ℕ) : SparseInverse.charge w w ≤ budget w := by sorry

theorem forward (t : X → Word w → Word w) :
    From t (fun x i => block (t x) 0 (2^w) i) (budget w) := by sorry

theorem inverse (t : X → Word w → Word w) (ht : ∀ x, Valid (t x)) :
    From (fun x i => block (t x) 0 (2^w) i) t (budget w) := by sorry

theorem register_width (w : ℕ) : width (Word w → Word w) = 2^w*w := by sorry

theorem physical (t : X → Word w → Word w) (ht : ∀ x, Valid (t x)) :
    Reversible t (fun x i => block (t x) 0 (2^w) i) (384*budget w + 2*(2^w*w)) := by sorry

theorem padded_bound (n : ℕ) (hn : 0 < n) :
    let w := Nat.clog 2 n
    384*budget w + 2*(2^w*w) ≤ 77000000000*n*(w+1)^5 := by sorry

theorem padded (n : ℕ) (hn : 0 < n) (t : X → Word (Nat.clog 2 n) → Word (Nat.clog 2 n))
    (ht : ∀ x, Valid (t x)) :
    Reversible t (fun x i => block (t x) 0 (2^(Nat.clog 2 n)) i)
      (77000000000*n*(Nat.clog 2 n+1)^5) := by sorry

end FourierSchur.SparseFisher

end
end

-- Design Local Net
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. An even net at moment order t on a short interval -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.DesignLocal
open Model (UnitaryOn difference)
open DesignWalk (rep asMatrix EvenNet)
variable {I : Type*} {b t K : ℕ}

theorem inverse (S : I → UnitaryOn 2) (hinv : ∀ i, ∃ j, S j = (S i)⁻¹) (b : ℕ) :
    DesignWalk.InverseClosed (letter S b) := by sorry

theorem local_net (S : I → UnitaryOn 2) (hb : 2 ≤ b) (ht : 1 ≤ t)
    (h : EvenCover S K (tolerance b t)) :
    EvenNet ((rep t (2^b)).comp (asMatrix b).toMonoidHom)
      (letter S b) (256^b*K+1) := by sorry

theorem net (S : I → UnitaryOn 2)
    (hdet : ∀ i, LinearMap.det (S i).toLinearEquiv.toLinearMap = 1)
    (hinv : ∀ i, ∃ j, S j = (S i)⁻¹)
    (hdense : ∀ V : UnitaryOn 2, LinearMap.det V.toLinearEquiv.toLinearMap = 1 →
      ∀ δ : ℝ, 0 < δ → ∃ w : List I, ‖difference V (w.map S).prod‖ ≤ δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b t : ℕ, 2 ≤ b → 1 ≤ t →
      ∃ K : ℕ, 0 < K ∧ (K:ℝ) ≤ C*(256:ℝ)^(7*b)*(t:ℝ)^6 ∧
        EvenNet ((rep t (2^b)).comp (asMatrix b).toMonoidHom) (letter S b) K := by sorry

/-- For fixed r, the word length on any interval of at most r times the
binary length of t is bounded by a polynomial in t. Each step is a pair
of adjacent-gate choices and both factors retain their edge labels. -/
theorem short_net (S : I → UnitaryOn 2)
    (hdet : ∀ i, LinearMap.det (S i).toLinearEquiv.toLinearMap = 1)
    (hinv : ∀ i, ∃ j, S j = (S i)⁻¹)
    (hdense : ∀ V : UnitaryOn 2, LinearMap.det V.toLinearEquiv.toLinearMap = 1 →
      ∀ δ : ℝ, 0 < δ → ∃ w : List I, ‖difference V (w.map S).prod‖ ≤ δ) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b t : ℕ, 2 ≤ b → 1 ≤ t → b ≤ r*Nat.clog 2 (t+1) →
      ∃ K : ℕ, 0 < K ∧ (K:ℝ) ≤ C*(t:ℝ)^(56*r+6) ∧
        EvenNet ((rep t (2^b)).comp (asMatrix b).toMonoidHom) (letter S b) K := by sorry

theorem fixed_qubit (b t : ℕ) :
    DesignWalk.fixed ((rep t (2^b)).comp (asMatrix b).toMonoidHom) =
      DesignWalk.fixed (rep t (2^b)) := by sorry

theorem projection_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {M N : Submodule ℂ E} [M.HasOrthogonalProjection] [N.HasOrthogonalProjection]
    (h : M = N) : M.starProjection = N.starProjection := by sorry

/-- Uniform comparison constant on all short intervals, including a free
second endpoint y for the lower spectral edge of the walk. -/
theorem comparison [Fintype I] (S : I → UnitaryOn 2)
    (hdet : ∀ i, LinearMap.det (S i).toLinearEquiv.toLinearMap = 1)
    (hinv : ∀ i, ∃ j, S j = (S i)⁻¹)
    (hdense : ∀ V : UnitaryOn 2, LinearMap.det V.toLinearEquiv.toLinearMap = 1 →
      ∀ δ : ℝ, 0 < δ → ∃ w : List I, ‖difference V (w.map S).prod‖ ≤ δ) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b t : ℕ, 2 ≤ b → 1 ≤ t → b ≤ r*Nat.clog 2 (t+1) →
      ∀ x y : DesignWalk.Space t (2^b),
        ‖x - (DesignWalk.fixed (rep t (2^b))).starProjection x‖^2 ≤
          C*(t:ℝ)^(112*r+12) * ∑ i, ‖rep t _ (asMatrix b (letter S b i)) x - y‖^2 := by sorry

end FourierSchur.DesignLocal

end
end

-- Effective Library Bits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Typed binary data on the polynomial-time TM2 interface

A product escapes each symbol of its first field by a zero bit. A comma
then separates it from the second field. Both projections therefore
work also for nested tuples and embedded tape delimiters.
-/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
namespace FourierSchur.EffectiveLibraryBits
open Computability Model.Generation EffectiveLibraryTime EffectiveLibraryScan
open EffectiveLibraryFrame EffectiveLibraryLoop
open EffectiveLibraryOutput (extend_time poly_mono)
open Polynomial

class Data (α : Type) where
  code : α → Tape

export Data (code)

def size {α : Type} [Data α] (a : α) := (code a).length

def tag (a : Γ') : Tape := [.bit false,a]
def pack (x y : Tape) : Tape := x.flatMap tag ++ Γ'.comma :: y

instance : Data Bool := ⟨fun b => [.bit b]⟩
instance : Data (List Bool) := ⟨fun xs => xs.map Γ'.bit⟩
instance : Data Tape := ⟨id⟩
instance : Data ℕ := ⟨fun n => code (encodeNat n)⟩
instance : Data ℤ := ⟨fun z => Γ'.bit (decide (z < 0)) :: code z.natAbs⟩
instance {α β : Type} [Data α] [Data β] : Data (α × β) :=
  ⟨fun a => pack (code a.1) (code a.2)⟩

variable {α β γ : Type} [Data α] [Data β] [Data γ]

theorem size_pair (a : α) (b : β) : size (a,b) = 2*size a + 1 + size b := by sorry

theorem size_bool (b : Bool) : size b = 1 := by sorry

theorem size_list (l : List Bool) : size l = l.length := by sorry

def Fast (f : α → β) : Prop :=
  Writes size code (fun a => code (f a))

theorem fast_id : Fast (fun a : α => a) := by sorry

theorem fast_const (v : β) : Fast (fun _ : α => v) := by sorry

theorem Fast.apply {ι : Type} {w : ι → ℕ} {x : ι → Tape} {u : ι → α}
    {f : α → β} (hf : Fast f) (h : Writes w x (fun i => code (u i))) :
    Writes w x (fun i => code (f (u i))) := by sorry

theorem Fast.comp {f : α → β} {g : β → γ} (hg : Fast g) (hf : Fast f) :
    Fast (fun a => g (f a)) := by sorry

def field (second : Bool) : Reader (Option Bool) where
  initial := some false
  next s c := match s with
    | none => none
    | some true => some false
    | some false => if c = .comma then none else some true
  emit s c := match s with
    | none => if second then [c] else []
    | some false => []
    | some true => if second then [] else [c]
  finish _ := []

theorem field_pack (b : Bool) (x y : Tape) :
    read (field b) (pack x y) = if b then y else x := by sorry

theorem Fast.pair {f : α → β} {g : α → γ} (hf : Fast f) (hg : Fast g) :
    Fast (fun a => (f a,g a)) := by sorry

theorem Fast.fst {f : α → β × γ} (hf : Fast f) : Fast (fun a => (f a).1) := by sorry

theorem Fast.snd {f : α → β × γ} (hf : Fast f) : Fast (fun a => (f a).2) := by sorry

def keep (b : Bool) : Reader (Option Bool) where
  initial := none
  next s a := some (s.getD (decide (a = .bit b)))
  emit s a := if s = some true then [a] else []
  finish _ := []

theorem keep_if (b t : Bool) (x : Tape) :
    read (keep b) (.bit t :: x) = if t = b then x else [] := by sorry

theorem Fast.branch {p : α → Bool} {f g : α → β}
    (hp : Fast p) (hf : Fast f) (hg : Fast g) :
    Fast (fun a => if p a then f a else g a) := by sorry

theorem Fast.not {f : α → Bool} (hf : Fast f) : Fast (fun a => !(f a)) := by sorry

theorem Fast.or {f g : α → Bool} (hf : Fast f) (hg : Fast g) :
    Fast (fun a => f a || g a) := by sorry

theorem Fast.and {f g : α → Bool} (hf : Fast f) (hg : Fast g) :
    Fast (fun a => f a && g a) := by sorry

theorem Fast.xor {f g : α → Bool} (hf : Fast f) (hg : Fast g) :
    Fast (fun a => f a ^^ g a) := by sorry

theorem Fast.append {f g : α → List Bool} (hf : Fast f) (hg : Fast g) :
    Fast (fun a => f a ++ g a) := by sorry

theorem Fast.singleton {f : α → Bool} (hf : Fast f) :
    Fast (fun a => [f a]) := by sorry

theorem Fast.cons {f : α → Bool} {g : α → List Bool} (hf : Fast f) (hg : Fast g) :
    Fast (fun a => f a :: g a) := by sorry

def head (s : List Bool) : Bool := s.head?.getD false

def first : Reader Bool where
  initial := true
  next _ _ := false
  emit b a := if b then [a] else []
  finish b := if b then [.bit false] else []

theorem first_head (s : List Bool) : read first (code s) = code (head s) := by sorry

theorem Fast.head {f : α → List Bool} (hf : Fast f) :
    Fast (fun a => EffectiveLibraryBits.head (f a)) := by sorry

theorem Fast.tail {f : α → List Bool} (hf : Fast f) : Fast (fun a => (f a).tail) := by sorry

theorem Fast.nonempty {f : α → List Bool} (hf : Fast f) :
    Fast (fun a => !(f a).isEmpty) := by sorry

/-- The loop counter is the length of an already produced bit string. -/
theorem count {f : α → List Bool} (hf : Fast f) :
    Writes (size : α → ℕ) code (fun a => unary (f a).length) := by sorry

/-- Iteration over typed data. The intermediate tape bound ensures that
every invocation runs in polynomial time in the original input size. -/
theorem iterate {f : α → List Bool} {g : α → β} {u : β → β}
    (hf : Fast f) (hg : Fast g) (hu : Fast u) (P : Polynomial ℕ)
    (hb : ∀ a j, j ≤ (f a).length → size (u^[j] (g a)) ≤ P.eval (size a)) :
    Fast (fun a => u^[(f a).length] (g a)) := by sorry

abbrev Digits := List Bool
abbrev Fold := Digits × Bool → Digits
def shift (p : Fold) (x : Digits × Digits) : Digits × Digits :=
  (x.1.tail,p (x.2,head x.1))

theorem shift_eval (p : Fold) (xs ys : Digits) :
    (shift p)^[xs.length] (xs,ys) = ([],xs.foldl (Function.curry p) ys) := by sorry

theorem shift_bound {p : Fold} (hp : ∀ (xs : Digits) (b : Bool), (p (xs,b)).length ≤ xs.length+1)
    (s : Digits × Digits) (j : ℕ) : size ((shift p)^[j] s) ≤ size s + j := by sorry

theorem fast_fold {p : Fold} (hp : Fast p)
    (h : ∀ (xs : Digits) (b : Bool), (p (xs,b)).length ≤ xs.length+1) :
    Fast (fun xs : Digits => xs.foldl (Function.curry p) []) := by sorry

theorem fast_reverse : Fast (fun xs : Digits => xs.reverse) := by sorry

/-- Prepend a low digit, dropping a redundant zero if the high part is empty. -/
def prepend (x : Digits × Bool) : Digits :=
  if x.2 || !x.1.isEmpty then x.2 :: x.1 else []

theorem fast_prepend : Fast prepend := by sorry

theorem prepend_length (xs : Digits) (b : Bool) : (prepend (xs,b)).length ≤ xs.length+1 := by sorry

open FlipTM (value)

theorem value_cons (b : Bool) (xs : Digits) :
    value (b::xs) = 2 * value xs + b.toNat := by sorry

theorem prepend_encode (n : ℕ) (b : Bool) :
    prepend (encodeNat n,b) = encodeNat (2*n + b.toNat) := by sorry

theorem normalize_eq (xs : Digits) :
    xs.reverse.foldl (Function.curry prepend) [] = encodeNat (value xs) := by sorry

theorem fast_normalize : Fast (fun xs : Digits => encodeNat (value xs)) := by sorry

end FourierSchur.EffectiveLibraryBits

end

/-! # Binary addition, borrow and comparison -/
noncomputable section
namespace FourierSchur.EffectiveLibraryCarry
open EffectiveLibraryBits
open FlipTM (value)
open Computability
open Polynomial

def digit (a b c : Bool) : Bool := a ^^ b ^^ c

def carry (sub a b c : Bool) : Bool :=
  ((if sub then !a else a) && (b || c)) || (b && c)

theorem add_step (a b c : Bool) : a.toNat + b.toNat + c.toNat =
    (digit a b c).toNat + 2 * (carry false a b c).toNat := by sorry

theorem sub_step (a b c : Bool) : a.toNat + 2 * (carry true a b c).toNat =
    b.toNat + c.toNat + (digit a b c).toNat := by sorry

theorem split_digit (a : Digits) : value a = 2 * value a.tail + (head a).toNat := by sorry

theorem max_value (a : Digits) : value a < 2^a.length := by sorry

theorem append_digit (a : Digits) (b : Bool) :
    value (a ++ [b]) = value a + 2^a.length * b.toNat := by sorry

/-- The carry or borrow and the low n digits. -/
def process (sub : Bool) : ℕ → Digits → Digits → Bool → Bool × Digits
  | 0, _, _, c => (c,[])
  | n+1, a, b, c =>
    let d := process sub n a.tail b.tail (carry sub (head a) (head b) c)
    (d.1,digit (head a) (head b) c :: d.2)

theorem process_length (sub : Bool) (n : ℕ) (a b : Digits) (c : Bool) :
    (process sub n a b c).2.length = n := by sorry

theorem add_spec (n : ℕ) (a b : Digits) (c : Bool) (ha : a.length ≤ n) (hb : b.length ≤ n) :
    value a + value b + c.toNat =
      value (process false n a b c).2 + 2^n * (process false n a b c).1.toNat := by sorry

theorem sub_spec (n : ℕ) (a b : Digits) (c : Bool) (ha : a.length ≤ n) (hb : b.length ≤ n) :
    value a + 2^n * (process true n a b c).1.toNat =
      value b + c.toNat + value (process true n a b c).2 := by sorry

abbrev Work := Digits × Digits × Bool × Digits

def advance (s : Bool) (w : Work) : Work :=
  (w.1.tail,w.2.1.tail,carry s (head w.1) (head w.2.1) w.2.2.1,
    w.2.2.2 ++ [digit (head w.1) (head w.2.1) w.2.2.1])

theorem advance_fast (s : Bool) : Fast (advance s) := by sorry

theorem advance_bound (s : Bool) (w : Work) (n : ℕ) :
    size ((advance s)^[n] w) ≤ size w + n := by sorry

theorem advance_spec (s : Bool) (n : ℕ) (a b : Digits) (c : Bool) (z : Digits) :
    ((advance s)^[n] (a,b,c,z)).2.2 =
    ((process s n a b c).1,z ++ (process s n a b c).2) := by sorry

def result (s : Bool) (v : Digits × Digits) : Bool × Digits :=
  process s (v.1.length+v.2.length) v.1 v.2 false

theorem result_fast (s : Bool) : Fast (result s) := by sorry

def plus (v : Digits × Digits) : Digits :=
  (result false v).2 ++ [(result false v).1]

def less (v : Digits × Digits) := (result true v).1

def minus (v : Digits × Digits) : Digits :=
  if less v then [] else (result true v).2

theorem plus_fast : Fast plus := by sorry

theorem less_fast : Fast less := by sorry

theorem minus_fast : Fast minus := by sorry

theorem plus_size (a b : Digits) : (plus (a,b)).length = a.length + b.length + 1 := by sorry

theorem plus_value (a b : Digits) : value (plus (a,b)) = value a + value b := by sorry

theorem less_eq (a b : Digits) : less (a,b) = decide (value a < value b) := by sorry

theorem minus_value (a b : Digits) : value (minus (a,b)) = value a - value b := by sorry

end FourierSchur.EffectiveLibraryCarry

end

end

-- TM Loop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Polynomial-time iteration of a partial procedure on a specified family -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FourierSchur.TMLoop
open Computability Turing Model.Generation EffectiveLibraryFrame EffectiveLibraryJoin
open EffectiveLibraryTime EffectiveLibraryLoop
open EffectiveLibraryOutput (extend_time poly_mono)
open Polynomial

variable (A B : Machine) (r : ℕ)

theorem run_steps (f : ℕ → Tape) (b p : ℕ)
    (hp : ∀ i < r, Prints A (f i) (f (i+1)) p)
    (hb : ∀ i ≤ r, (f i).length ≤ b) :
    steps A B (r * (p + 4*b + 5) + 1)
      (stage A B r .finish (f 0) []) (stop A B (f r)) := by sorry

theorem execute (f : ℕ → Tape) (b p : ℕ)
    (hp : ∀ i < r, Prints A (f i) (f (i+1)) p)
    (hb : ∀ i ≤ r, (f i).length ≤ b) :
    Prints (repeater A B) (unary r ++ .comma :: f 0) (f r)
      (r+1+(r * (p+4*b+5)+1)) := by sorry

variable {ι : Type} {w : ι → ℕ} {x : ι → Tape} {k : ι → ℕ}

theorem iterate (hk : Writes w x (fun i => unary (k i))) (f : ι → ℕ → Tape)
    (hy : Writes w x (fun i => f i 0))
    (hf : Writes (fun t : {t : ι × ℕ // t.2 < k t.1} => w t.val.1)
      (fun t => f t.val.1 t.val.2) (fun t => f t.val.1 (t.val.2+1))) :
    Writes w x (fun i => f i (k i)) := by sorry

end FourierSchur.TMLoop

end
end

-- Phase Log Clean
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Clean inverse schedule for Lemma 6.1

Every connection product query may be compiled separately on its
promised inputs. An explicit exponent for the required local accuracy
absorbs the quadratic number of queries, in both directions. The
inverse starts on the ideal output and uses the same clean workspace.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.PhaseLogClean
open Matrix Set Transport PhaseLogCalls PhaseLogRetained PhaseLogResult PhaseLogHecke
open PhaseLogComplete PhaseLogOrder PhaseLogInverse

variable {κ α ι : Type*} [Fintype κ] [Fintype α] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

def reverseGate (V : Query → Matrix κ κ ℂ) (q : Query) := (V (PhaseLogInverse.flip q))ᴴ

theorem circuit_append (V : Query → Matrix κ κ ℂ) (l r : List Query) :
    circuit V (l ++ r) = circuit V r * circuit V l := by sorry

theorem circuit_reverse (V : Query → Matrix κ κ ℂ) (l : List Query) :
    circuit (reverseGate V) (backwards l) = (circuit V l)ᴴ := by sorry

theorem absorb {L B A : ℝ} (hl : 1 ≤ L) (hb : 0 ≤ B) (m : ℕ) (hm : (m:ℝ) ≤ B*L^2) :
    m * Real.exp (-(A+B+3)*L) + Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by sorry

theorem clean {S : ℝ → Matrix ι ι ℂ} {J : Matrix κ ι ℂ} {V : Query → Matrix κ κ ℂ}
    {l : List Query} {X Y : Matrix ι α ℂ} {L B A : ℝ}
    (hl : 1 ≤ L) (hb : 0 ≤ B) (hm : (l.length:ℝ) ≤ B*L^2)
    (hj : Jᴴ * J = 1) (hc : Local S J V (Real.exp (-(A+B+3)*L)) l X)
    (he : ‖(Matrix.toEuclideanLin (run S l * X - Y)).toContinuousLinearMap‖ ≤
      Real.exp (-(A+1)*L)) :
    ‖(Matrix.toEuclideanLin (circuit V l * (J * X) - J * Y)).toContinuousLinearMap‖ ≤
      Real.exp (-A*L) ∧
    ‖(Matrix.toEuclideanLin (circuit (reverseGate V) (backwards l) * (J * Y) - J * X)
      ).toContinuousLinearMap‖ ≤ Real.exp (-A*L) := by sorry

def countFactor (A C : ℝ) (r : ℕ) := 2 * budget C r * (2 * factor (A+1) C r + 3) + 1

def schedule (A C : ℝ) (r : ℕ) (L h : ℝ) :=
  program (depth C L) (degree (A+1) C r L) h

theorem schedule_bounds {A C L h : ℝ} (r : ℕ) (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 1 ≤ L)
    (hh : h ∈ Icc (-1:ℝ) 0) :
    let l := schedule A C r L h
    (backwards l).length = l.length ∧ Inside h l ∧ Inside h (backwards l) ∧
    backwards l = (backwards (schedule A C r L (-1))).map (scale (-h)) ∧
    (l.length:ℝ) ≤ countFactor A C r * L^2 := by sorry

theorem basis_change {A C K L h : ℝ} {r k d : ℕ} {T : HeckeTensor.Realization k d}
    {S : ℂ → Matrix (Register k d) (Register k d) ℂ}
    {J : Matrix κ (Register k d) ℂ} {V : Query → Matrix κ κ ℂ}
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 1 ≤ L) (hk : 2 ≤ K) (hk' : K ≤ Real.exp (C*L))
    (hh : h ∈ Icc (-1:ℝ) 0)
    (hs : DifferentiableOn ℂ S (Ω K)) (hb : ∀ z ∈ Ω K, ‖S z‖ ≤ Real.exp (C*K^r))
    (hu : ∀ a ∈ Icc (-1:ℝ) 0, (S a)ᴴ * S a = 1) (hz : S 0 = 1) (hg : CarriesLines T S)
    (hj : Jᴴ * J = 1)
    (hp : Local (fun a : ℝ => S a) J V (Real.exp (-(A+countFactor A C r+3)*L))
      (schedule A C r L h) (atParameter T 0)) :
    let l := schedule A C r L h
    let X := J * atParameter T 0
    let Y := J * atParameter T h
    ‖(Matrix.toEuclideanLin (circuit V l * X - Y)).toContinuousLinearMap‖ ≤ Real.exp (-A*L) ∧
    ‖(Matrix.toEuclideanLin (circuit (reverseGate V) (backwards l) * Y - X)
      ).toContinuousLinearMap‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.PhaseLogClean

end
end
