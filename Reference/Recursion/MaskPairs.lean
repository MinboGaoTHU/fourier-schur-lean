import Reference.Encodings.RectCreateRoute
import Reference.AlphabetCircuits.RankScan
import Reference.Uniformity.Program
import Reference.ExteriorPowers.WireOperations

-- Recursive Compiler Mask Pairs
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A query key has two coordinate fields and an activity bit. The bit
distinguishes the genuine upper-left cell from any number of blank
records, including the empty tableau case. -/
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

abbrev point (n : ℕ) := Fin (n+1) × Fin (n+1)
def span (n : ℕ) := bits n + bits n
def keySize (n : ℕ) := span n + 1

theorem fits (x : Fin (n+1)) : x.val < 2^bits n := by sorry

def location (x : point n) := field (bits n) x.2.val x.1.val
theorem location_bound (x : point n) : location x < 2^span n := by sorry

def key (x : point n) (active : Bool) : Word (keySize n) :=
  ⟨field (span n) active.toNat (location x),
    field_bound (a:=1) (by cases active <;> decide) (location_bound x)⟩

theorem faithful {x y u z : ℕ} (hy : y<2^w) (hz : z<2^w)
    (he : field w x y = field w u z) : x = u ∧ y = z := by sorry

theorem key_eq {x z : point n} {t : Bool} :
    key x t = key z true ↔ t = true ∧ x = z := by sorry

def book (i : Item n d v) : RoutingRecord.Data (keySize n) 0 n :=
  fun j => (key (coord 1 i j,coord 0 i j) (decide (j.val < i.l.val)),0)

theorem has (hd : d≤n) (hv : v≤n) (i : Item n d v) (x : Fin v × Fin d) :
    (∃ j, (book i j).1 = key (wide hd hv x) true) ↔ ∃ t, frontCell i t = x := by sorry

end FourierSchur.RecursiveCompiler.Grid

end
end

-- Recursive Compiler Mask Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Columns precede rows in the ordering of the grid, independently of
the width of the occupied shape. -/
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

def cell (h : n=v*d) := (finCongr h).trans finProdFinEquiv.symm

theorem coord_col (h : n=v*d) (j : Fin n) : (cell h j).1.val = j.val/d := by sorry

theorem coord_row (h : n=v*d) (j : Fin n) : (cell h j).2.val = j.val%d := by sorry

def queries (h : n=v*d) (hd : d≤n) (hv : v≤n) (j : Fin n) :=
  key (wide hd hv (cell h j)) true

theorem answer (h : n=v*d) (hd : d≤n) (hv : v≤n) (i : Item n d v) (j : Fin n) :
    (PulseRoute.lookup (book i) (queries h hd hv) j).1 = marked i (cell h j) := by sorry

theorem ordered (h : n=v*d) : StrictMono (toLex ∘ cell h) := by sorry

end FourierSchur.RecursiveCompiler.Grid

end
end

-- Recursive Compiler Mask Tags
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compare each slot number against the length once. All inactive
records have the high key bit clear. -/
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

def header (n : ℕ) := wordAt 0 (bits n) 0
def stride (n : ℕ) := 1+7*bits n
def beginAt (n j : ℕ) := W n+2 + stride n*j
def liveAt (n j : ℕ) := beginAt n j + 7*bits n
def boundary (n : ℕ) := beginAt n n
def tags (n : ℕ) := tile (stride n) (fun j =>
  compareRows (beginAt n j) (fixedWord (W n) j) (header n))

theorem header_ready (n : ℕ) : Accepts (W n) (bits n) (header n) := by sorry

theorem record (i : Item n d v) (hx : AtBits y 0 i.copyQ) (u : Fin (n*4+1)) :
    Encodes y (bits n) (wordAt 0 (bits n) u.val) ((RectWire.copy i).data u).val := by sorry

theorem header_run (i : Item n d v) (hx : AtBits y 0 i.copyQ) :
    Encodes y (bits n) (header n) i.l.val := by sorry

theorem field_run (i : Item n d v) (hx : AtBits y 0 i.copyQ) (j : Fin n) (z : Fin 4) :
    Encodes y (bits n) (portField n j.val z.val) (coord z i j).val := by sorry

theorem tags_safe (n : ℕ) : Live (W n+2) (stride n*n) (tags n) := by sorry

theorem live_ready (hj : k<n) : liveAt n k < boundary n := by sorry

theorem live_run (i : Item n d v) (hx : AtBits y 0 i.copyQ)
    (hz : FixedPair y (W n)) (h : Runs (W n+2) (stride n*n) (tags n) y) (j : Fin n) :
    y (liveAt n j.val) = decide (j.val < i.l.val) := by sorry

end FourierSchur.RecursiveCompiler.Grid

end
end

-- Recursive Compiler Mask Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The key sources use only integer offsets and projections. No
operation depends on the enumeration of a finite function type. -/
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

def input (n j : ℕ) := joinAt (span n)
  (joinAt (bits n) (portField n j 1) (portField n j 0)) (fun _ => liveAt n j)
def probe (n d j : ℕ) := joinAt (span n)
  (joinAt (bits n) (fixedWord (W n) (j/d)) (fixedWord (W n) (j%d))) (fixedWord (W n) 1)
def blank : DataBank := fun _ _ => 0

theorem banks (n d : ℕ) :
    GroupQuery.Valid (boundary n) (keySize n) 0 n n (input n) blank (probe n d) := by sorry

theorem singleton_bit (u : ℕ) :
    Encodes y 1 (fun _ => u) (y u).toNat := by sorry

theorem read_input (i : Item n d v) (hx : AtBits y 0 i.copyQ)
    (hz : FixedPair y (W n)) (e : Runs (W n+2) (stride n*n) (tags n) y) :
    RecordInputs y (book i) (input n) blank := by sorry

theorem read_probe (h : n=v*d) (hd : d≤n) (hv : v≤n) (hz : FixedPair y (W n)) :
    RankScan.values y (probe n d) (queries h hd hv) := by sorry

end FourierSchur.RecursiveCompiler.Grid

end
end

-- Recursive Compiler Mask Code
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One lookup table computes the entire grid mask. The data width
is zero because only the hit flag is ever read. -/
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

def fee (n : ℕ) := 2+(stride n*n+GroupQuery.fee n n (keySize n) 0)
def list (n d : ℕ) := concatAt 2 firstPair (concatAt (stride n*n) (tags n)
  (GroupQuery.records (boundary n) n n (keySize n) 0 (input n) blank (probe n d)))
def hit (n : ℕ) := GroupQuery.hit (boundary n) n n (keySize n) 0
def cursor (n : ℕ) := W n + fee n

theorem safe (n d : ℕ) : Live (W n) (fee n) (list n d) := by sorry

theorem accessible (n : ℕ) : Accepts (cursor n) n (hit n) := by sorry

theorem exact_mask (h : n=v*d) (hd : d≤n) (hv : v≤n) (i : Item n d v)
    (hx : AtBits y 0 i.copyQ) (e : Runs (W n) (fee n) (list n d) y) (j : Fin n) :
    y (hit n j.val) = marked i (cell h j) := by sorry

end FourierSchur.RecursiveCompiler.Grid

end
end
