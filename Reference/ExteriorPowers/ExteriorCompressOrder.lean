import Reference.Uniformity.GridOffset
import Reference.Recursion.RecursiveTransformFrontOrder
import Reference.Uniformity.AlphabetSupport
import Reference.Encodings.RectCreateRoute
import Reference.PulseCircuits.WireRows
import Reference.Foundations.PulseOperations
import Reference.AlphabetCircuits.ScheduleTM
import Reference.AlphabetCircuits.GridSurround
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Reference.AlphabetCircuits.ClockFan
import Reference.SparsePulses.SampleFull
import Reference.CircuitPrimitives.CountPhase
import Reference.CircuitPrimitives.PulseCompactPhysical
import Reference.RowOperations.RowHalvingPaidAssembly

-- Exterior Compress Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Stable sorting of one injective exterior row interleaved with one delimiter per mode. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.ExteriorCompress
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (ket join)
open SmallValid (bits)
open scoped Classical
variable {n d m z a b : ℕ} {v : ℕ → Bool} {X Y : DataBank}

abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)

def Stable (f : Fin m → ℕ) (σ : Perm m) : Prop :=
  (∀ i j, i ≤ j → f (σ i) ≤ f (σ j)) ∧
    (∀ i j, i ≤ j → f (σ i) = f (σ j) → σ i ≤ σ j)

theorem describe {x : RoutingRecord.Data a b m} (hx : RecordInputs v x X Y)
    (h : Runs z (stableCost m a b) (stableRows z m a b X Y) v) :
    ∃ σ, StableValues v x σ (stableBank z m a b X Y) ∧ Stable (fun i => (x i).1.val) σ := by sorry

theorem strict_id {f : Fin m → Fin m} (hf : StrictMono f) (i : Fin m) : f i = i := by sorry

abbrev Row (n d : ℕ) := Fin n → Fin d
def addr (w : Row n d) (i : Fin (n+d)) : ℕ :=
  if h : i.val < n then (w ⟨i.val,h⟩).val else i.val-n
def flag (n : ℕ) (i : ℕ) := if i < n then 1 else 0
def rank (d : ℕ) (π : Perm n) (i : Fin (n+d)) : Fin (n+d) :=
  if h : i.val < n then ⟨d + (π.symm ⟨i.val,h⟩).val,by omega⟩ else ⟨i.val-n,by omega⟩

theorem rank_inj (d : ℕ) (π : Perm n) : Function.Injective (rank d π) := by sorry

theorem composite (x : Row n d) (hx : StrictMono x) (π : Perm n)
    (σ τ : Perm (n+d)) (hs : Stable (addr (x ∘ π.symm)) σ)
    (ht : Stable (fun i => flag n (σ i).val) τ) (i : Fin (n+d)) :
    rank d π (σ (τ i)) = i := by sorry

theorem split_sorted (x : Row n d) (hx : StrictMono x) (π : Perm n)
    (σ τ : Perm (n+d)) (hs : Stable (addr (x ∘ π.symm)) σ)
    (ht : Stable (fun i => flag n (σ i).val) τ) :
    (∀ i : Fin d, (σ (τ ⟨i.val,by omega⟩)).val = n+i.val) ∧
    (∀ j : Fin n, (σ (τ ⟨d+j.val,by omega⟩)).val = (π j).val) := by sorry

end FourierSchur.ExteriorCompress

end
end

-- Exterior Compress Marker
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A delimiter has an occupied predecessor exactly on the support of the word. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.ExteriorCompress
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (ket join)
open SmallValid (bits)
open scoped Classical
variable {n d m z a b : ℕ} {v : ℕ → Bool} {X Y : DataBank}

variable {σ : Perm (n+d)} {w : Row n d}

def prev (n : ℕ) {m : ℕ} (σ : Perm m) (i : Fin m) :=
  if i.val = 0 then 0 else flag n (σ ⟨i.val-1,by omega⟩).val

def present (x : Row n d) (i : Fin d) := decide (∃ j, x j = i)

theorem precedes (hs : Stable (addr w) σ) {i j : Fin (n+d)}
    (h : addr w i < addr w j ∨ (addr w i = addr w j ∧ i<j)) :
    σ.symm i < σ.symm j := by sorry

theorem next (hw : Function.Injective w) (hs : Stable (addr w) σ) (j : Fin n) :
    (σ.symm ⟨n+(w j).val,by omega⟩).val = (σ.symm ⟨j.val,by omega⟩).val+1 := by sorry

theorem previous_eq (x : Row n d) (hx : StrictMono x) (π : Perm n)
    (hs : Stable (addr (x ∘ π.symm)) σ)
    (i : Fin d) (t : Fin (n+d)) (ht : (σ t).val = n+i.val) :
    prev n σ t = (present x i).toNat := by sorry

end FourierSchur.ExteriorCompress

end
end

-- Exterior Compress Recover
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sorting the bitmap puts the occupied indices at the end, in increasing order. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.ExteriorCompress
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (ket join)
open SmallValid (bits)
open scoped Classical
variable {n d m z a b : ℕ} {v : ℕ → Bool} {X Y : DataBank}

theorem suffix (x : Row n d) (hx : StrictMono x) (σ : Perm d)
    (hs : Stable (fun i => (present x i).toNat) σ) (i : Fin n) :
    (σ.symm (x i)).val = (d-n)+i.val := by sorry

theorem written (x : Row n d) (hx : StrictMono x) (σ : Perm d)
    (hs : Stable (fun i => (present x i).toNat) σ) (i : Fin n) :
    σ ⟨d-n+i.val,by have := Fintype.card_le_of_injective _ hx.injective; simp at this;omega⟩ = x i := by sorry

theorem perm_back (π τ : Perm n) (hs : Stable (fun i => (π i).val) τ) (i : Fin n) :
    τ i = π.symm i := by sorry

def number {n : ℕ} (f : Fin n → ℕ) (j : ℕ) := if h : j<n then f ⟨j,h⟩ else 0

def letters (w : Row n d) := listWords n (bits d) (number (fun j => (w j).val))
def wideBits (n d : ℕ) := bits (n+d+1)
def indexBits (_n d : ℕ) := bits d
def serial (d : ℕ) (π : Perm n) :=
  listWords n (indexBits n d) (number (fun i => (π i).val))
def packet (x : Row n d) (π : Perm n) := join (serial d π) (present x)
abbrev src (n d : ℕ) := n*bits d
abbrev dst (n d : ℕ) := n*indexBits n d+d

end FourierSchur.ExteriorCompress

end
end

-- Exterior Compress Forward
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reversible row compression. The payload that accompanies the occupation bitmap is the permutation back to the original positions. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.ExteriorCompress
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (ket join)
open SmallValid (bits)
open scoped Classical
variable {n d m z a b : ℕ} {v : ℕ → Bool} {X Y : DataBank}

def addressBank (n d : ℕ) : DataBank := fun i =>
  if i < n then wordAt 0 (bits d) i else fixedWord (src n d) (i-n)
def flagBank (n d : ℕ) : DataBank := fun i => fixedWord (src n d) (flag n i)
def firstBill (n d : ℕ) := stableCost (n+d) (bits d) 1
def secondBill (n d : ℕ) := stableCost (n+d) 1 (1+wideBits n d)
def scan (n d : ℕ) :=
  stableBank (src n d+2) (n+d) (bits d) 1 (addressBank n d) (flagBank n d)
def beforeFlag (n d : ℕ) : DataBank := fun i =>
  if i=0 then fixedWord (src n d) 0 else scan n d (i-1)
def shifted (n d : ℕ) : DataBank := fun i =>
  joinAt 1 (beforeFlag n d i) (placeBank 1 (scan n d) i)
def grouped (n d : ℕ) :=
  stableBank (src n d+2+firstBill n d) (n+d) 1 (1+wideBits n d) (scan n d) (shifted n d)
def orderedIndex (n d : ℕ) : DataBank := fun i => beyond 1 (grouped n d (d+i))
def tags (n d : ℕ) (i : ℕ) := grouped n d i 0

theorem readyA (n d : ℕ) :
    ReadyRows (src n d+2) (bits d) 1 (n+d) (addressBank n d) (flagBank n d) := by sorry

theorem readyB (n d : ℕ) :
    ReadyRows (src n d+2+firstBill n d) 1 (1+wideBits n d) (n+d) (scan n d) (shifted n d) := by sorry

def compress (n d : ℕ) (hd : 2 ≤ d) : BinaryMap (src n d) (dst n d) where
  count := 2+(firstBill n d+secondBill n d)
  rows := concatAt 2 firstPair (concatAt (firstBill n d)
    (stableRows (src n d+2) (n+d) (bits d) 1 (addressBank n d) (flagBank n d))
    (stableRows (src n d+2+firstBill n d) (n+d) 1 (1+wideBits n d) (scan n d) (shifted n d)))
  out := joinAt (n*indexBits n d) (interleave (indexBits n d) (orderedIndex n d)) (tags n d)
  pos := (by unfold dst;omega)
  safe := concat_safe (firstPair_safe _)
    (concat_safe (stable_safe (readyA n d)) (stable_safe (readyB n d)))
  ready := by
    rw [← Nat.add_assoc,← Nat.add_assoc]
    have h := (stable_ranges (stable_before (readyB n d))).1
    apply join_safe
    · apply interleave_safe
      exact fun i hi j hj => (split_safe (h (d+i) (by omega))).2 _
        (hj.trans_le (Nat.clog_mono_right 2 (show d ≤ n+d+1 by omega)))
    exact fun i hi => h i (by omega) 0 (by omega)

theorem flag_small (n i : ℕ) : flag n i < 2^1 := by sorry

theorem prev_small (n : ℕ) (σ : Perm m) (i : Fin m) : prev n σ i < 2^1 := by sorry

def rowsA (w : Row n d) : RoutingRecord.Data (bits d) 1 (n+d) :=
  fun i => (⟨addr w i,by
      apply lt_of_lt_of_le _ (Nat.le_pow_clog (by decide : 1 < 2) d)
      unfold addr
      split
      · exact Fin.isLt _
      omega⟩,⟨flag n i.val,flag_small _ _⟩)

def rowsB (n d : ℕ) (σ : Perm (n+d)) : RoutingRecord.Data 1 (1+wideBits n d) (n+d) :=
  fun i => (⟨flag n (σ i).val,flag_small _ _⟩,⟨field 1 (σ i).val (prev n σ i),
    field_bound ((σ i).isLt.trans_le ((Nat.le_succ _).trans
      (Nat.le_pow_clog (by decide : 1 < 2) _))) (prev_small _ _ _)⟩)

theorem startA {w : Row n d} (hx : AtBits v 0 (letters w)) (hz : FixedPair v (src n d)) :
    RecordInputs v (rowsA w) (addressBank n d) (flagBank n d) := by sorry

theorem startB {w : Row n d} {σ : Perm (n+d)} (hz : FixedPair v (src n d))
    (ha : StableValues v (rowsA w) σ (scan n d)) :
    RecordInputs v (rowsB n d σ) (scan n d) (shifted n d) := by sorry

theorem compress_run (hd : 2 ≤ d) (x : Row n d) (hx : StrictMono x) (π : Perm n) :
    ComputesBits (compress n d hd) (letters (x ∘ π.symm)) (packet x π) := by sorry

end FourierSchur.ExteriorCompress

end
end

-- Exterior Compress Reverse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Expansion on the same row. Stable compaction retains the increasing order inside each bitmap class. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.ExteriorCompress
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (ket join)
open SmallValid (bits)
open scoped Classical
variable {n d m z a b : ℕ} {v : ℕ → Bool} {X Y : DataBank}

def bitmapBank (n d : ℕ) : DataBank := fun i _ => 0+n*indexBits n d+i
def readBill (d : ℕ) := stableCost d 1 0
def putBill (n d : ℕ) := stableCost n (indexBits n d) (bits d)
def readBank (n d : ℕ) :=
  stableBank (dst n d) d 1 0 (bitmapBank n d) (bitmapBank n d)
def tailBank (n d : ℕ) : DataBank := fun i => placeBank 0 (readBank n d) (d-n+i)
def putBank (n d : ℕ) :=
  stableBank (dst n d+readBill d) n (indexBits n d) (bits d)
    (wordAt 0 (indexBits n d)) (tailBank n d)

theorem readyC (n d : ℕ) : ReadyRows (dst n d) 1 0 d (bitmapBank n d) (bitmapBank n d) := by sorry

theorem readyD (h : n ≤ d) :
    ReadyRows (dst n d+readBill d) (indexBits n d) (bits d) n
      (wordAt 0 (indexBits n d)) (tailBank n d) := by sorry

def expand (n d : ℕ) (hn : 0<n) (hd : 2 ≤ d) (h : n ≤ d) :
    BinaryMap (dst n d) (src n d) where
  count := readBill d+putBill n d
  rows := concatAt (readBill d)
    (stableRows (dst n d) d 1 0 (bitmapBank n d) (bitmapBank n d))
    (stableRows (dst n d+readBill d) n (indexBits n d) (bits d)
      (wordAt 0 (indexBits n d)) (tailBank n d))
  out := interleave (bits d) (putBank n d)
  pos := Nat.mul_pos hn (Nat.clog_pos (by decide) hd)
  safe := concat_safe (stable_safe (readyC n d)) (stable_safe (readyD h))
  ready := by
    rw [← Nat.add_assoc]
    exact interleave_safe (stable_ranges (stable_before (readyD h))).1

def rowsC (x : Row n d) : RoutingRecord.Data 1 0 d :=
  fun i => (⟨(present x i).toNat,by cases present x i <;> decide⟩,0)

def rowsD (h : n ≤ d) (x : Row n d) (π : Perm n) : RoutingRecord.Data (indexBits n d) (bits d) n :=
  fun i => (⟨(π i).val,(π i).isLt.trans_le (h.trans
      (Nat.le_pow_clog (by decide) _))⟩,⟨(x i).val,(x i).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩)

theorem startC {x : Row n d} (ht : AtBits v (0+n*indexBits n d) (present x)) :
    RecordInputs v (rowsC x) (bitmapBank n d) (bitmapBank n d) := by sorry

theorem startD {x : Row n d} (hx : StrictMono x) {π : Perm n} {σ : Perm d}
    (hp : AtBits v 0 (serial d π))
    (hs : StableValues v (rowsC x) σ (readBank n d))
    (ho : Stable (fun i => (present x i).toNat) σ) :
    RecordInputs v (rowsD (by simpa using Fintype.card_le_of_injective _ hx.injective) x π) (wordAt 0 (indexBits n d)) (tailBank n d) := by sorry

theorem expand_run (hn : 0<n) (hd : 2 ≤ d) (h : n ≤ d)
    (x : Row n d) (hx : StrictMono x) (π : Perm n) :
    ComputesBits (expand n d hn hd h) (packet x π) (letters (x ∘ π.symm)) := by sorry

def room (n d : ℕ) := src n d + dst n d + (2+(firstBill n d+secondBill n d)) +
    (readBill d+putBill n d) + 3

def circuit (hn : 0<n) (hd : 2 ≤ d) (h : n ≤ d) : Circuit (room n d) :=
  codec (compress n d hd) (expand n d hn hd h)

theorem source_le (n d : ℕ) : src n d ≤ room n d := by sorry

theorem target_le (n d : ℕ) : dst n d ≤ room n d := by sorry

theorem compress_word (hn : 0<n) (hd : 2 ≤ d) (h : n ≤ d)
    (x : Row n d) (hx : StrictMono x) (π : Perm n) :
    run (circuit hn hd h) (ReachPad (source_le n d) (ket (letters (x ∘ π.symm)))) =
      ReachPad (target_le n d) (ket (packet x π)) := by sorry

theorem expand_word (hn : 0<n) (hd : 2 ≤ d) (h : n ≤ d)
    (x : Row n d) (hx : StrictMono x) (π : Perm n) :
    run (dagger (circuit hn hd h)) (ReachPad (target_le n d) (ket (packet x π))) =
      ReachPad (source_le n d) (ket (letters (x ∘ π.symm))) := by sorry

theorem fee (hn : 0<n) (hd : 2 ≤ d) (h : n ≤ d) :
    (circuit hn hd h).length ≤ 12 * room n d := by sorry

end FourierSchur.ExteriorCompress

end
end

-- Exterior Compress Printer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary generation of the actual circuit, including indexing, routing and cleanup. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.ExteriorCompress
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (ket join)
open SmallValid (bits)
open scoped Classical
variable {n d m z a b : ℕ} {v : ℕ → Bool} {X Y : DataBank}

variable {f g : ℕ → ℕ}

theorem src_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => src (f q) (g q)) := by sorry

theorem indexBits_fast (_hf : Fast f) (hg : Fast g) : Fast (fun q => indexBits (f q) (g q)) := by sorry

theorem wideBits_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => wideBits (f q) (g q)) := by sorry

theorem dst_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => dst (f q) (g q)) := by sorry

theorem addressBank_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => addressBank (f q) (g q)) := by sorry

theorem flagBank_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => flagBank (f q) (g q)) := by sorry

theorem firstBill_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => firstBill (f q) (g q)) := by sorry

theorem secondBill_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => secondBill (f q) (g q)) := by sorry

theorem scan_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => scan (f q) (g q)) := by sorry

theorem beforeFlag_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => beforeFlag (f q) (g q)) := by sorry

theorem shifted_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => shifted (f q) (g q)) := by sorry

theorem grouped_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => grouped (f q) (g q)) := by sorry

theorem orderedIndex_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => orderedIndex (f q) (g q)) := by sorry

theorem tags_fast (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => tags (f q) (g q)) := by sorry

theorem printed_compress (hf : Fast f) (hg : Fast g) (hd : ∀ q, 2 ≤ g q) :
    BinaryPrinted (fun q => compress (f q) (g q) (hd q)) := by sorry

theorem bitmapBank_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => bitmapBank (f q) (g q)) := by sorry

theorem readBill_fast (hg : Fast g) : Fast (fun q => readBill (g q)) := by sorry

theorem putBill_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => putBill (f q) (g q)) := by sorry

theorem tailBank_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => tailBank (f q) (g q)) := by sorry

theorem printed_expand (hf : Fast f) (hg : Fast g) (hn : ∀ q, 0 < f q)
    (hd : ∀ q, 2 ≤ g q) (h : ∀ q, f q ≤ g q) :
    BinaryPrinted (fun q => expand (f q) (g q) (hn q) (hd q) (h q)) := by sorry

theorem room_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => room (f q) (g q)) := by sorry

theorem printed (hf : Fast f) (hg : Fast g) (hn : ∀ q, 0 < f q)
    (hd : ∀ q, 2 ≤ g q) (h : ∀ q, f q ≤ g q) :
    Uniform parameters (fun q => room (f q) (g q)) (fun q => circuit (hn q) (hd q) (h q)) ∧
    Uniform parameters (fun q => room (f q) (g q))
      (fun q => dagger (circuit (hn q) (hd q) (h q))) := by sorry

end FourierSchur.ExteriorCompress

end
end

-- Exterior Dual Wire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An occupied mode j contributes (-1)^j. The inverse bit flip is used
for the adjacent pair of identity gates in a row of even index. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open SmallReflectionTM (marker_numerators localSign)
open SmallEraseTM
open Toffoli (flip_twice)

def mark (i : Fin n) := DyadicFlag.signGate i true (-1) (by simp)

theorem mark_description (i : Fin n) (A : Numerators 1) (h : Accurate (localSign true) A p) :
    Describes p (mark i) (recordOne i.val A) := by sorry

variable {W : ℕ → ℕ} {j : ∀ t, Fin (W t)}
theorem mark_uniform (hw : Fast W) (hj : Fast (fun t => (j t).val)) :
    Uniform parameters W (fun t => [mark (j t)]) := by sorry

def signRow (i : Fin n) : Circuit n :=
  if decide (i.val % 2 = 1) then [mark i] else [bitNot i] ++ [bitNot i]

theorem signRow_uniform (hw : Fast W) (hj : Fast (fun t => (j t).val)) :
    Uniform parameters W (fun t => signRow (j t)) := by sorry

def coeff (b : Bits n) (i : Fin n) : ℂ := if b i then (-1:ℂ)^i.val else 1

theorem signRow_run (i : Fin n) (b : Bits n) :
    run (signRow i) (ket b) = coeff b i • ket b := by sorry

theorem signRow_length (i : Fin n) : 1 ≤ (signRow i).length ∧ (signRow i).length ≤ 2 := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The complement runs in the occupancy register itself. The sign is applied
before the bit flips, using the input occupation pattern. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

def signs (n : ℕ) : Circuit n := (List.finRange n).flatMap signRow
def flips (n : ℕ) : Circuit n := (List.finRange n).map bitNot
def complement (n : ℕ) := signs n ++ flips n

theorem signList (b : Bits n) (l : List (Fin n)) :
    run (l.flatMap signRow) (ket b) = (l.map (coeff b)).prod • ket b := by sorry

theorem signs_run (b : Bits n) :
    run (signs n) (ket b) = (∏ i, coeff b i) • ket b := by sorry

theorem flips_run (b : Bits n) : run (flips n) (ket b) = ket (fun i => !b i) := by sorry

theorem complement_run (b : Bits n) :
    run (complement n) (ket b) = (∏ i, coeff b i) • ket (fun i => !b i) := by sorry

theorem signList_length (l : List (Fin n)) :
    l.length ≤ (l.flatMap signRow).length ∧ (l.flatMap signRow).length ≤ 2*l.length := by sorry

theorem signs_length (n : ℕ) : n ≤ (signs n).length ∧ (signs n).length ≤ 2*n := by sorry

theorem complement_length (n : ℕ) : (complement n).length ≤ 3*n := by sorry

variable {W : ℕ → ℕ}
def atWire (hw : 0 < n) (i : ℕ) : Fin n := ⟨i % n,Nat.mod_lt _ hw⟩

theorem atWire_list (hw : 0 < n) :
    (List.range n).map (atWire hw) = List.finRange n := by sorry

theorem atWire_fast (hw : Fast W) (hp : ∀ k, 0 < W k) :
    Fast (fun z : ℕ => (atWire (hp z.unpair.1) z.unpair.2).val) := by sorry

theorem signs_uniform (hw : Fast W) (hp : ∀ k, 0 < W k) :
    Uniform parameters W (fun k => signs (W k)) := by sorry

theorem flips_uniform (hw : Fast W) (hp : ∀ k, 0 < W k) :
    Uniform parameters W (fun k => flips (W k)) := by sorry

theorem complement_uniform (hw : Fast W) (hp : ∀ k, 0 < W k) :
    Uniform parameters W (fun k => complement (W k)) ∧
    Uniform parameters W (fun k => dagger (complement (W k))) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Flag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A signed pulse clock and a coherent occupancy flag implement the scalar
correction directly on the retained registers. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

def factor (t : ℝ) (b : Bool) : ℂ :=
  if b then Complex.exp (Complex.I * t) else 1

theorem wave_flag (y : Bits 1) (t : ℝ) :
    Control.wave Phase.freq t (ket y) = factor t (y 0) • ket y := by sorry

theorem single_flag (t : Bits (2*p+4)) (y : Bits 1) :
    run (program p) (ket (join t y)) = factor (decode p t) (y 0) • ket (join t y) := by sorry

def flagLayout (m : ℕ) (i : Fin n) :=
  promote (flat m n) (localLayout (oneWire i))

def flag (p : ℕ) (i : Fin n) := place (flagLayout (2*p+4) i) (program p)

theorem flag_run (i : Fin n) (t : Bits (2*p+4)) (x : Bits n) :
    run (flag p i) (ket (join t x)) = factor (decode p t) (x i) • ket (join t x) := by sorry

def flags (p n : ℕ) : Circuit (2*p+4+n) := (List.finRange n).flatMap (flag p)

theorem flags_length (p n : ℕ) : (flags p n).length = n * (p+3) := by sorry

def occupiedCount (x : Bits n) := (Finset.univ.filter fun j => x j = true).card

theorem flags_run (t : Bits (2*p+4)) (x : Bits n) :
    run (flags p n) (ket (join t x)) =
      Complex.exp (Complex.I * (decode p t:ℂ) * occupiedCount x) • ket (join t x) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Occupancy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An entire auxiliary group uses r copies of the middle exterior degree
in dimension r+r. Row-major order keeps the parity of each mode index. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open Transfer (Config signAll)

abbrev Modes (r : ℕ) := Fin (r+r)
abbrev Group (r : ℕ) := Config (r+r) r
abbrev cells (r : ℕ) := r*(r+r)
def occupancy (x : Group r) : Bits (cells r) :=
  fun i => let t := finProdFinEquiv.symm i; decide (t.2 ∈ x t.1)
def opposite (x : Group r) : Group r := fun i => (x i)ᶜ
def scale (x : Group r) : ℂ := ∏ i, signAll (x i)
def middle (x : Group r) : Prop := ∀ i, (x i).card = r

theorem occupancy_read (x : Group r) (i : Fin r) (j : Modes r) :
    occupancy x (finProdFinEquiv (i,j)) = decide (j ∈ x i) := by sorry

theorem occupancy_injective (r : ℕ) : Function.Injective (occupancy (r:=r)) := by sorry

theorem occupancy_opposite (x : Group r) :
    occupancy (opposite x) = fun i => !occupancy x i := by sorry

theorem opposite_twice (x : Group r) : opposite (opposite x) = x := by sorry

theorem middle_opposite {x : Group r} (h : middle x) : middle (opposite x) := by sorry

theorem coeff_read (x : Group r) (i : Fin r) (j : Modes r) :
    coeff (occupancy x) (finProdFinEquiv (i,j)) =
      if j ∈ x i then (-1:ℂ)^j.val else 1 := by sorry

theorem scale_correct (x : Group r) : (∏ i, coeff (occupancy x) i) = scale x := by sorry

theorem group_run (x : Group r) :
    run (complement (cells r)) (ket (occupancy x)) = scale x • ket (occupancy (opposite x)) := by sorry

theorem group_reverse (x : Group r) :
    run (dagger (complement (cells r))) (scale x • ket (occupancy (opposite x))) =
      ket (occupancy x) := by sorry

theorem group_length (r : ℕ) : (complement (cells r)).length ≤ 6*r^2 := by sorry

theorem group_uniform {R : ℕ → ℕ} (hr : Fast R) (hp : ∀ z, 0 < R z) :
    Fast (fun z => cells (R z)) ∧
    Uniform parameters (fun z => cells (R z)) (fun z => complement (cells (R z))) ∧
    Uniform parameters (fun z => cells (R z)) (fun z => dagger (complement (cells (R z)))) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Polynomial-time printing on binary requests. The time and the group
length are coherent inputs. Only the precision and capacity go to the printer. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

variable {P W : ℕ → ℕ} {I : ∀ z, Fin (W z)}
def flagAddress (m i j : ℕ) := if j < m then j else m+i

theorem flagAddress_exact (m : ℕ) (i : Fin n) (j : Fin (m+1)) :
    flagAddress m i.val j.val = (flagLayout m i (.inl j)).val := by sorry

theorem flag_uniform (hp : Fast P) (hw : Fast W) (hi : Fast (fun z => (I z).val)) :
    Uniform parameters (fun z => 2*P z+4+W z) (fun z => flag (P z) (I z)) := by sorry

theorem flags_uniform (hp : Fast P) (hw : Fast W) (hn : ∀ z, 0 < W z) :
    Uniform parameters (fun z => 2*P z+4+W z) (fun z => flags (P z) (W z)) := by sorry

theorem flags_inverse_uniform (hp : Fast P) (hw : Fast W) (hn : ∀ z, 0 < W z) :
    Uniform parameters (fun z => 2*P z+4+W z) (fun z => dagger (flags (P z) (W z))) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Copies
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Pullbacks are taken on test functions as in Transfer. Other copies
can remain entangled with the selected copy. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open Transfer (signAll unitOp copyUnit dual)

def pull (f : Group r → ℂ) (x : Group r) := scale x * f (opposite x)

def restSign (x : Group r) (t : Fin r) : ℂ :=
  ∏ j ∈ Finset.univ.erase t, signAll (x j)

theorem scale_split (x : Group r) (t : Fin r) :
    scale x = signAll (x t) * restSign x t := by sorry

theorem opposite_update (x : Group r) (t : Fin r) (J : Finset (Modes r)) :
    opposite (Function.update x t J) = Function.update (opposite x) t Jᶜ := by sorry

theorem restSign_update (x : Group r) (t : Fin r) (J : Finset (Modes r)) :
    restSign (Function.update x t J) t = restSign x t := by sorry

theorem factor_pull (f : Group r → ℂ) (x : Group r) (t : Fin r) :
    (fun J => pull f (Function.update x t J)) =
    (fun J => restSign x t * dual (fun K => f (Function.update (opposite x) t K)) J) := by sorry

theorem unit_factor (u v : Modes r) (b : ℂ) (f : Transfer.Test (r+r)) (J : Finset (Modes r)) :
    unitOp u v (fun K => b * f K) J = b * unitOp u v f J := by sorry

theorem copy_intertwining (f : Group r → ℂ) (x : Group r) (t : Fin r) (u v : Modes r) :
    copyUnit t u v (pull f) x =
      (if u = v then pull f x else 0) - pull (copyUnit t v u f) x := by sorry

def collective (u v : Modes r) (f : Group r → ℂ) (x : Group r) :=
  ∑ t, copyUnit t u v f x

theorem collective_intertwining (f : Group r → ℂ) (x : Group r) (u v : Modes r) :
    collective u v (pull f) x = (if u = v then (r:ℂ) * pull f x else 0) -
      pull (collective v u f) x := by sorry

theorem scale_norm (x : Group r) : ‖scale x‖ = 1 := by sorry

theorem group_superposition {ι : Type} [Fintype ι] (X : ι → Group r) (a : ι → ℂ) :
    run (complement (cells r)) (∑ i, a i • ket (occupancy (X i))) =
      ∑ i, (a i * scale (X i)) • ket (occupancy (opposite (X i))) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Orientation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The order sign of (I,Iᶜ) differs from the cheap diagonal by a fixed
constant on a fixed exterior degree.  Count the inversions between the
two increasing lists by the number of smaller elements of Iᶜ per row. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open Transfer (signAt signAll)

def crossings (I : Finset (Fin n)) : ℕ :=
  ∑ i ∈ I, (Iᶜ.filter (· < i)).card

theorem internal_sign (I : Finset (Fin n)) :
    (∏ i ∈ I, signAt i I) = (-1:ℂ)^(I.card.choose 2) := by sorry

theorem order_sign (I : Finset (Fin n)) :
    signAll I = (-1:ℂ)^(I.card.choose 2) * (-1:ℂ)^crossings I := by sorry

def shuffleSign (x : Group r) := ∏ i, (-1:ℂ)^crossings (x i)
def orientation (r : ℕ) : ℂ := ((-1:ℂ)^(r.choose 2))^r

theorem canonical_scale {x : Group r} (hm : middle x) :
    scale x = orientation r * shuffleSign x := by sorry

theorem canonical_run {x : Group r} (hm : middle x) :
    run (complement (cells r)) (ket (occupancy x)) =
      orientation r • (shuffleSign x • ket (occupancy (opposite x))) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Tensor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Ordered rows, physical row permutations and normalized alternating weights. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

abbrev Rows (r : ℕ) := Fin r → Fin r → Modes r
abbrev Orders (r : ℕ) := Fin r → Equiv.Perm (Fin r)
def sortedRows (x : Group r) (h : middle x) : Rows r :=
  fun i j => (x i).orderEmbOfFin (h i) j
def permRows (x : Group r) (h : middle x) (σ : Orders r) : Rows r :=
  fun i => sortedRows x h i ∘ (σ i).symm

def rowSign (σ : Equiv.Perm (Fin r)) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
def rowScale (r : ℕ) : ℂ := (Real.sqrt (Nat.factorial r : ℝ) : ℂ)⁻¹
def orderAmplitude (σ : Orders r) : ℂ := ∏ i, rowScale r * rowSign (σ i)

theorem sorted_strict (x : Group r) (h : middle x) (i : Fin r) :
    StrictMono (sortedRows x h i) := by sorry

theorem sorted_onto (x : Group r) (h : middle x) (i : Fin r) (a : Modes r) :
    (∃ j, sortedRows x h i j = a) ↔ a ∈ x i := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Precision
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The model prints a digital signed angle once. Quantizing the pulse time
on [-1,1] costs at most n·2⁻ᵖ for all lengths up to the group capacity n. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (code)
open ElementaryFixed (quant)
variable {t u : ℝ}
def correction (k : ℕ) (t : ℝ) := Complex.exp (Complex.I * (t:ℂ) * k)

theorem correction_norm (k : ℕ) (t : ℝ) : ‖correction k t‖ = 1 := by sorry

theorem correction_scalar (k : ℕ) (t : ℝ) (x : ℂ) :
    Complex.exp (-Complex.I * (t:ℂ) * (x - k)) =
      correction k t * Complex.exp (-Complex.I * (t:ℂ) * x) := by sorry

theorem correction_lipschitz (k : ℕ) (u t : ℝ) :
    ‖correction k u - correction k t‖ ≤ |u-t| * k := by sorry

theorem correction_quantized (p n : ℕ) (x : Bits n) (ht : |t| ≤ 1) :
    ‖correction (occupiedCount x) (decode p (code (quant p t))) -
      correction (occupiedCount x) t‖ ≤ ((2:ℝ)^p)⁻¹ * n := by sorry

theorem clock_rate (A a : ℝ) (L : ℕ) (hn : (n:ℝ) ≤ Real.exp (a*L)) :
    ((2:ℝ)^(QueryPrecision.bits (A+a) L))⁻¹ * n ≤ Real.exp (-A*L) := by sorry

theorem flags_precision (A a : ℝ) (L : ℕ) (hn : (n:ℝ) ≤ Real.exp (a*L))
    (x : Bits n) (ht : |t| ≤ 1) :
    let p := QueryPrecision.bits (A+a) L
    let b := join (code (quant p t)) x
    ‖run (flags p n) (ket b) - correction (occupiedCount x) t • ket b‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Group Hamiltonians on joint word and exterior amplitudes. Summing the
diagonal contribution over the occupied data positions gives exactly the
active length. No separability of the data and auxiliary systems is used. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

abbrev Letters (k r : ℕ) := Fin k → Modes r
abbrev Joint (k r : ℕ) := Letters k r → Group r → ℂ

def complemented (f : Joint k r) : Joint k r := fun w => pull (f w)

def lanes (dual : Bool) (f : Joint k r) (w : Letters k r) (x : Group r) : ℂ :=
  ∑ i : Fin k, ∑ u : Modes r,
    collective (if dual then u else w i) (if dual then w i else u)
      (f (Function.update w i u)) x

theorem one_lane (f : Joint k r) (w : Letters k r) (x : Group r) (i : Fin k) :
    (∑ u : Modes r, collective u (w i) (complemented f (Function.update w i u)) x) =
      (r:ℂ) * complemented f w x -
      scale x * ∑ u : Modes r, collective (w i) u (f (Function.update w i u)) (opposite x) := by sorry

theorem all_lanes (f : Joint k r) (w : Letters k r) (x : Group r) :
    lanes true (complemented f) w x = (k:ℂ) * (r * complemented f w x) -
      complemented (lanes false f) w x := by sorry

def generator (dual : Bool) (f : Joint k r) (w : Letters k r) (x : Group r) : ℂ :=
  (if dual then -lanes dual f w x else lanes dual f w x) / r

theorem generator_correct (hr : 0 < r) (f : Joint k r) (w : Letters k r) (x : Group r) :
    generator true (complemented f) w x =
      complemented (generator false f) w x - (k:ℂ) * complemented f w x := by sorry

theorem collective_add (u v : Modes r) (f g : Group r → ℂ) (x : Group r) :
    collective u v (fun y => f y + g y) x = collective u v f x + collective u v g x := by sorry

theorem collective_scale (u v : Modes r) (c : ℂ) (f : Group r → ℂ) (x : Group r) :
    collective u v (fun y => c * f y) x = c * collective u v f x := by sorry

theorem generator_add (dual : Bool) (f g : Joint k r) (w : Letters k r) (x : Group r) :
    generator dual (fun w y => f w y + g w y) w x =
      generator dual f w x + generator dual g w x := by sorry

theorem generator_scale (dual : Bool) (c : ℂ) (f : Joint k r) (w : Letters k r) (x : Group r) :
    generator dual (fun w y => c * f w y) w x = c * generator dual f w x := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Compress Group
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact simultaneous compression of all rows of one exterior group.
Only the order state, independent of the occupied subset, remains live
beside the contiguous bitmap. All arithmetic and sorting work is clean. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.ExteriorCompress
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (ket join)
open SmallValid (bits)
open scoped Classical
variable {n d m z a b : ℕ} {v : ℕ → Bool} {X Y : DataBank}

open ExteriorDual (Rows Orders sortedRows permRows middle occupancy cells orderAmplitude)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.ClockLift
open OriginalAlphabet.RowMove (tagged_ket)
open SmallCycleControl (tagged)
open PulseRoutePlace (transport transport_ket relabel run_relabel relabel_length liftWires transport_clean)
open OriginalAlphabet.PulseAddress
open GridTensorCore (read read_at state state_at)
open NandCompiler (zeros clean_ket)
variable {r p : ℕ}

theorem row_ket (x : Bits (r*m)) :
    state (rows r m) (fun i => ket (read (rows r m) x i)) = ket x := by sorry

theorem flatten (z : ℕ) (hu : p = m+z) (h : m ≤ p) (x : Bits (r*m)) :
    transport (Stripe.split r m z hu)
      (state (rows r p) (fun i => ReachPad h (ket (read (rows r m) x i)))) =
    clean (r*m) (r*z) (ket x) := by sorry

theorem unstripe (x : Bits (r*m)) (y : Bits (r*n)) :
    transport (Stripe.merge r m n)
      (ket ((read (rows r (m+n))).symm (fun i =>
          join (read (rows r m) x i) (read (rows r n) y i)))) =
    ket (join x y) := by sorry

abbrev col (r : ℕ) := r * indexBits r (r+r)
abbrev perRow (r : ℕ) := room r (r+r)
abbrev work (r : ℕ) := perRow r - dst r (r+r)
abbrev total (r : ℕ) := r*col r + cells r + r*work r

theorem partition (r : ℕ) : perRow r = dst r (r+r) + work r := by sorry

def record (σ : Orders r) : Bits (r*col r) :=
  (read (rows r (col r))).symm (fun i => serial (r+r) (σ i))

theorem occupation (x : ExteriorDual.Group r) (h : middle x) (i : Fin r) :
    read (rows r (r+r)) (occupancy x) i = present (sortedRows x h i) := by sorry

def joinedRows (σ : Orders r) (x : ExteriorDual.Group r) : Bits (r*dst r (r+r)) :=
  (read (rows r (dst r (r+r)))).symm
    (fun i => join (read (rows r (col r)) (record σ) i)
      (read (rows r (r+r)) (occupancy x) i))

theorem packet_row (σ : Orders r) (x : ExteriorDual.Group r) (h : middle x) (i : Fin r) :
    read (rows r (dst r (r+r))) (joinedRows σ x) i = packet (sortedRows x h i) (σ i) := by sorry

def raw (hr : 0<r) : Circuit (r*perRow r) :=
  Bank.bank (fun _ : Fin r => circuit hr (by omega : 2 ≤ r+r) (by omega))

def rawIn (w : Rows r) :=
  state (rows r (perRow r)) (fun i => ReachPad (source_le r (r+r)) (ket (letters (w i))))

theorem raw_run (hr : 0<r) (x : ExteriorDual.Group r) (h : middle x) (σ : Orders r) :
    run (raw hr) (rawIn (permRows x h σ)) =
      state (rows r (perRow r)) (fun i => ReachPad (target_le r (r+r))
        (ket (read (rows r (dst r (r+r))) (joinedRows σ x) i))) := by sorry

def bundle (hr : 0<r) : Circuit (total r) :=
  relabel (liftWires (Stripe.merge r (col r) (r+r)) (r*work r))
    (relabel (Stripe.split r (dst r (r+r)) (work r) (partition r)) (raw hr))

def wordState (w : Rows r) : Space (total r) :=
  transport (liftWires (Stripe.merge r (col r) (r+r)) (r*work r))
    (transport (Stripe.split r (dst r (r+r)) (work r) (partition r)) (rawIn w))

def packedState (σ : Orders r) (x : ExteriorDual.Group r) : Space (total r) :=
  clean _ (r*work r) (ket (join (record σ) (occupancy x)))

theorem bundle_run (hr : 0<r) (x : ExteriorDual.Group r) (h : middle x) (σ : Orders r) :
    run (bundle hr) (wordState (permRows x h σ)) = packedState σ x := by sorry

def alternating (x : ExteriorDual.Group r) (h : middle x) :=
  ∑ σ : Orders r, orderAmplitude σ • wordState (permRows x h σ)
def compressed (x : ExteriorDual.Group r) :=
  ∑ σ : Orders r, orderAmplitude σ • packedState σ x

theorem compress_group (hr : 0<r) (x : ExteriorDual.Group r) (h : middle x) :
    run (bundle hr) (alternating x h) = compressed x := by sorry

theorem expand_group (hr : 0<r) (x : ExteriorDual.Group r) (h : middle x) :
    run (dagger (bundle hr)) (compressed x) = alternating x h := by sorry

end FourierSchur.ExteriorCompress

end
end

-- Exterior Dual Create
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Moving a matrix unit through one exterior creator. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open Transfer (Test create remove unitOp signAt)
variable {m d : ℕ}

theorem skew_create (a b : Fin d) (f : Test d) : create a (create b f) = -(create b (create a f)) := by sorry

theorem create_add (a : Fin d) (f g : Test d) : create a (f + g) = create a f + create a g := by sorry

theorem remove_neg (a : Fin d) (f : Test d) : remove a (-f) = -(remove a f) := by sorry

theorem commute_create (a u v : Fin d) (f : Test d) :
    create a (unitOp u v f) =
      unitOp u v (create a f) + if a = v then create u f else 0 := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Operators
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Operator form of the correction. The proof works on the entire
two-word system, with no choice of eigenbasis and no product-state premise. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

abbrev Basis (k r : ℕ) := Letters k r × Group r
abbrev Vector (k r : ℕ) := EuclideanSpace ℂ (Basis k r)
abbrev Operator (k r : ℕ) := Vector k r →L[ℂ] Vector k r

def read (f : Vector k r) : Joint k r := fun w x => f (w,x)

def transform (k r : ℕ) : Operator k r :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun f => WithLp.toLp 2 (fun i => complemented (read f) i.1 i.2)
       map_add' := by
         intro f g
         apply PiLp.ext
         intro i
         change scale i.2 * (f (i.1,opposite i.2) + g (i.1,opposite i.2)) = _
         exact mul_add _ _ _
       map_smul' := by
         intro c f
         apply PiLp.ext
         intro i
         change scale i.2 * (c * f (i.1,opposite i.2)) = c * (scale i.2 * f (i.1,opposite i.2))
         ring } : Vector k r →ₗ[ℂ] Vector k r)

def H (k r : ℕ) (dual : Bool) : Operator k r :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun f => WithLp.toLp 2 (fun i => generator dual (read f) i.1 i.2)
       map_add' := by
         intro f g
         apply PiLp.ext
         intro i
         exact generator_add dual (read f) (read g) i.1 i.2
       map_smul' := by
         intro c f
         apply PiLp.ext
         intro i
         exact generator_scale dual c (read f) i.1 i.2 } : Vector k r →ₗ[ℂ] Vector k r)

theorem H_correct (hr : 0 < r) (f : Vector k r) :
    H k r true (transform k r f) = transform k r (H k r false f) - (k:ℂ) • transform k r f := by sorry

open NormedSpace

theorem identity_exp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (z : ℂ) : exp (z • (1 : E →L[ℂ] E)) = Complex.exp z • (1 : E →L[ℂ] E) := by sorry

def pulse (k r : ℕ) (dual : Bool) (t : ℝ) : Operator k r :=
  exp ((-Complex.I * (t:ℂ)) • H k r dual)

theorem pulse_correct (hr : 0 < r) (t : ℝ) (f : Vector k r) :
    pulse k r true t (transform k r f) =
      Complex.exp (Complex.I * (t:ℂ) * k) • transform k r (pulse k r false t f) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Compress Batch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single binary printer for the full bank and its inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.ExteriorCompress
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (ket join)
open SmallValid (bits)
open scoped Classical
variable {n d m z a b : ℕ} {v : ℕ → Bool} {X Y : DataBank}

open ExteriorDual (Rows Orders sortedRows permRows middle occupancy cells orderAmplitude)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.ClockLift
open OriginalAlphabet.RowMove (tagged_ket)
open SmallCycleControl (tagged)
open PulseRoutePlace (transport transport_ket relabel run_relabel relabel_length liftWires transport_clean)
open OriginalAlphabet.PulseAddress
open GridTensorCore (read read_at state state_at)
open NandCompiler (zeros clean_ket)
variable {r p : ℕ}

def layoutAddr (r i : ℕ) :=
  if i < r*(col r+(r+r)) then Stripe.addr r (col r) (r+r) i else i

theorem lifted (u m n t : ℕ) (i : Fin (u*(m+n)+t)) :
    (if i.val < u*(m+n) then Stripe.addr u m n i.val else i.val) =
      (liftWires (Stripe.merge u m n) t i).val := by sorry

theorem codec_pos {m n : ℕ} (F : BinaryMap n m) (G : BinaryMap m n) : 0 < (codec F G).length := by sorry

variable {f : ℕ → ℕ}

theorem col_fast (hf : Fast f) : Fast (fun q => col (f q)) := by sorry

theorem cells_fast (hf : Fast f) : Fast (fun q => cells (f q)) := by sorry

theorem width_fast (hf : Fast f) : Fast (fun q => perRow (f q)) := by sorry

theorem work_fast (hf : Fast f) : Fast (fun q => work (f q)) := by sorry

theorem total_fast (hf : Fast f) : Fast (fun q => total (f q)) := by sorry

theorem lifted_fast {g m n : ℕ → ℕ} (hg : Fast g) (hm : Fast m) (hn : Fast n) :
    Fast (fun q : ℕ × ℕ => if q.2 < g q.1*(m q.1+n q.1)
      then Stripe.addr (g q.1) (m q.1) (n q.1) q.2 else q.2) := by sorry

theorem layout_fast (hf : Fast f) :
    Fast (fun q : ℕ × ℕ => layoutAddr (f q.1) q.2) := by sorry

theorem raw_print (hf : Fast f) (hr : ∀ q, 0<f q) :
    Uniform parameters (fun q => f q * perRow (f q)) (fun q => raw (hr q)) := by sorry

theorem bundle_print (hf : Fast f) (hr : ∀ q, 0<f q) :
    Uniform parameters (fun q => total (f q)) (fun q => bundle (hr q)) ∧
    Uniform parameters (fun q => total (f q)) (fun q => dagger (bundle (hr q))) := by sorry

theorem bundle_fee (hr : 0<r) :
    (bundle hr).length ≤ r*(12*perRow r) ∧ (dagger (bundle hr)).length = (bundle hr).length := by sorry

end FourierSchur.ExteriorCompress

end
end
