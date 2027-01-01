import Reference.Recursion.MaskPairs
import Reference.AlphabetCircuits.GridRequestTM
import Reference.Uniformity.AlphabetSupport

-- Recursive Compiler Mask Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Random access to every gate of the parallel membership table
on a binary tape, including the quotient and remainder queries. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Grid
open RectRegisters (W Item)
open RectWire (coord wide frontCell marked order reverseOrder)
open SmallUniform
open RoutingRecord (Word)
open OriginalAlphabet
open RowRecursionPrint (bits)
variable {n d v m p a b c k w : ℕ} {y : ℕ → Bool}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}

theorem span_fast (hf : Fast f) : Fast (fun q => span (f q)) := by sorry

theorem key_fast (hf : Fast f) : Fast (fun q => keySize (f q)) := by sorry

theorem stride_fast (hf : Fast f) : Fast (fun q => stride (f q)) := by sorry

theorem begin_fast (hf : Fast f) (hu : Fast u) : Fast (fun q => beginAt (f q) (u q)) := by sorry

theorem tags_fast (hf : Fast f) : TableRows (fun q => tags (f q)) := by sorry

theorem bit_fast (hf : Fast f) (hu : Fast u) : Fast (fun q => liveAt (f q) (u q)) := by sorry

theorem link_fast (hf : Fast f) (hu : Fast u) :
    TableBits (fun q => joinAt (bits (f q)) (portField (f q) (u q) 1)
      (portField (f q) (u q) 0)) := by sorry

theorem const_fast (hu : Fast u) : TableBits (fun q _ => u q) := by sorry

theorem input_fast (hf : Fast f) : BinaryBank (fun q => input (f q)) := by sorry

theorem probe_fast (hf : Fast f) (hg : Fast g) : BinaryBank (fun q => probe (f q) (g q)) := by sorry

theorem fee_fast (hf : Fast f) : Fast (fun q => fee (f q)) := by sorry

theorem cursor_fast (hf : Fast f) : Fast (fun q => cursor (f q)) := by sorry

theorem list_fast (hf : Fast f) (hg : Fast g) : TableRows (fun q => list (f q) (g q)) := by sorry

theorem hit_fast (hf : Fast f) : TableBits (fun q => hit (f q)) := by sorry

end FourierSchur.RecursiveCompiler.Grid

end
end

-- Recursive Compiler Cell Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Identification of the stable-sort permutation by strict order.
Within each equal-bit class, the original grid index is the tie breaker. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Grid
open RectRegisters (W Item)
open RectWire (coord wide frontCell marked order reverseOrder)
open SmallUniform
open RoutingRecord (Word)
open OriginalAlphabet
open RowRecursionPrint (bits)
variable {n d v m p a b c k w : ℕ} {y : ℕ → Bool}
open RectWire (ranked)

def direction (rev : Bool) (i : Item n d v) (x : Fin v × Fin d) :=
  if rev then marked i x else !marked i x
def sequence (rev : Bool) (i : Item n d v) := if rev then reverseOrder i else order i

theorem rank_unique {α β : Type} [LinearOrder β] (r : α → β) (x z : Fin n → α)
    (hx : Function.Bijective x) (h : StrictMono (r ∘ x)) (g : StrictMono (r ∘ z)) :
    z = x := by sorry

theorem sorted (rev : Bool) (i : Item n d v) :
    Function.Bijective (sequence rev i) ∧ StrictMono (ranked (direction rev i) ∘ sequence rev i) := by sorry

def digit (z : Bool) : Word 1 := ⟨z.toNat,by cases z <;> decide⟩
theorem digit_lt {u z : Bool} : digit u < digit z → u < z := by sorry

theorem digit_inj : Function.Injective digit := by sorry

def dataset (h : n=v*d) (hd : d≤n) (hv : v≤n) (rev : Bool) (i : Item n d v) :
    RoutingRecord.Data 1 (span n) n := fun j =>
  (digit (direction rev i (cell h j)),
    ⟨location (wide hd hv (cell h j)), location_bound _⟩)

theorem recover (h : n=v*d) (hd : d≤n) (hv : v≤n) (rev : Bool) (i : Item n d v)
    (σ : Equiv.Perm (Fin n))
    (ho : ∀ j l, j ≤ l →
      (dataset h hd hv rev i (σ j)).1 ≤ (dataset h hd hv rev i (σ l)).1)
    (ht : ∀ j l, j ≤ l →
      (dataset h hd hv rev i (σ j)).1 = (dataset h hd hv rev i (σ l)).1 → σ j ≤ σ l) :
    cell h ∘ σ = sequence rev i := by sorry

end FourierSchur.RecursiveCompiler.Grid

end
end

-- Recursive Compiler Sequence Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single batch of lookups supplies both stable sorts. Their payloads
are explicit pairs of coordinates, never addresses into a hidden table. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Grid
open RectRegisters (W Item)
open RectWire (coord wide frontCell marked order reverseOrder)
open SmallUniform
open RoutingRecord (Word)
open OriginalAlphabet
open RowRecursionPrint (bits)
variable {n d v m p a b c k w : ℕ} {y : ℕ → Bool}
variable {rev : Bool}

def flips (n j : ℕ) := nand (hit n j) (hit n j)
def flags (n : ℕ) (rev : Bool) : DataBank :=
  fun j _ => if rev then hit n j else cursor n+j
def payload (n d j : ℕ) :=
  joinAt (bits n) (fixedWord (W n) (j/d)) (fixedWord (W n) (j%d))
def sort (p n d : ℕ) (rev : Bool) :=
  stableRows p n 1 (span n) (flags n rev) (payload n d)
def cells (p n d : ℕ) (rev : Bool) :=
  stableBank p n 1 (span n) (flags n rev) (payload n d)
def price (n : ℕ) := stableCost n 1 (span n)

theorem flip_safe (n : ℕ) : Live (cursor n) n (flips n) := by sorry

theorem flag_ready (hp : cursor n+n≤p) (rev : Bool) :
    Available p n 1 (flags n rev) := by sorry

theorem sources (hp : cursor n+n≤p) (d : ℕ) (rev : Bool) :
    ReadyRows p 1 (span n) n (flags n rev) (payload n d) := by sorry

theorem sort_safe (hp : cursor n+n≤p) (d : ℕ) (rev : Bool) :
    Live p (price n) (sort p n d rev) := by sorry

theorem ready_cells (hp : cursor n+n≤p) (d : ℕ) (rev : Bool) :
    Available (p+price n) n (span n) (cells p n d rev) := by sorry

theorem flags_run (h : n=v*d) (hd : d≤n) (hv : v≤n) (i : Item n d v)
    (hx : AtBits y 0 i.copyQ) (e : Runs (W n) (fee n) (list n d) y)
    (g : Runs (cursor n) n (flips n) y) (rev : Bool) (j : Fin n) :
    y (flags n rev j.val 0) = direction rev i (cell h j) := by sorry

theorem read_cells (h : n=v*d) (hd : d≤n) (hv : v≤n) (i : Item n d v)
    (hx : AtBits y 0 i.copyQ) (e : Runs (W n) (fee n) (list n d) y)
    (g : Runs (cursor n) n (flips n) y)
    (s : Runs p (price n) (sort p n d rev) y) (j : Fin n) :
    Encodes y (span n) (cells p n d rev j.val) (location (wide hd hv (sequence rev i j))) := by sorry

end FourierSchur.RecursiveCompiler.Grid

end
end
