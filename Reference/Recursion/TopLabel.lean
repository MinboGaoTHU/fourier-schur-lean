import Reference.Recursion.ReadRows
import Reference.Recursion.PackedSupply

-- Recursive Compiler Top Label
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Constant parts of the packed upper label are produced from
the first fixed bit pair of the grid circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Top
open RectRegisters (W Item pad)
open Tableaux
open HighestWeight (highest)
open RectLayout (loc loc_bijective)
open RectCreate (initial complete field)
open SmallUniform
open RowRecursionPrint (bits)
variable {n d v m k p : ℕ} {s : Shape k} {y : ℕ → Bool}
open RecursiveTransform.Front (span target stack_join packed)
open BitCircuit (code)
open NandCompiler (join)
open LabelConversion (Packed)
variable {a b : DataBank}

def stride (n d : ℕ) := Nat.clog 2 (d+n)
def cols (n v j : ℕ) := fixedWord (W n) (j%v)
def rows (n v j : ℕ) := fixedWord (W n) (j/v)
def theta (n d v : ℕ) := interleave (stride n d) (rows n v)
def frame (n v : ℕ) (a b : DataBank) :=
  taps n (fixedWord (W n) n) (rows n v) (cols n v) a b
def label (n d v : ℕ) (a b : DataBank) :=
  joinAt (bits n) (fixedWord (W n) n) (joinAt (n*stride n d) (theta n d v) (frame n v a b))

theorem label_safe (hp : W n+2≤p) (d v : ℕ)
    (ha : Available p n (bits n) a) (hb : Available p n (bits n) b) :
    Accepts p (span n d) (label n d v a b) := by sorry

theorem frame_read (h : n=d*v) (i : Item n d v) (hz : FixedPair y (W n))
    (ha : ∀ j : Fin n, Encodes y (bits n) (a j.val) (field (complete i) j 2).val)
    (hb : ∀ j : Fin n, Encodes y (bits n) (b j.val) (field (complete i) j 3).val) :
    Reads y (frame n v a b)
      ((FourierCode.code n).output ⟨i.last,i.L.R,standardize i.top,i.L.S⟩) := by sorry

theorem word_read (h : n=d*v) (i : Item n d v) (hz : FixedPair y (W n)) :
    Reads y (theta n d v) (code (Packed.mk (pad i.last (SchurBasis.μ i.top).val))) := by sorry

theorem label_read (h : n=d*v) (i : Item n d v) (hz : FixedPair y (W n))
    (ha : ∀ j : Fin n, Encodes y (bits n) (a j.val) (field (complete i) j 2).val)
    (hb : ∀ j : Fin n, Encodes y (bits n) (b j.val) (field (complete i) j 3).val) :
    Reads y (label n d v a b) (i.first ∘ target n d) := by sorry

end FourierSchur.RecursiveCompiler.Top

end
end

-- Recursive Compiler Top Bits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A binary description of the two filled coordinate tracks, of
the sorted contents and of all taps of the upper branch. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Top
open RectRegisters (W Item pad)
open Tableaux
open HighestWeight (highest)
open RectLayout (loc loc_bijective)
open RectCreate (initial complete field)
open SmallUniform
open RowRecursionPrint (bits)
variable {n d v m k p : ℕ} {s : Shape k} {y : ℕ → Bool}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}
variable {A B : ℕ → DataBank}

theorem stride_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => stride (f q) (g q)) := by sorry

theorem rows_fast (hf : Fast f) (hu : Fast u) :
    BinaryBank (fun q => rows (f q) (u q)) := by sorry

theorem cols_fast (hf : Fast f) (hu : Fast u) :
    BinaryBank (fun q => cols (f q) (u q)) := by sorry

theorem theta_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    TableBits (fun q => theta (f q) (g q) (u q)) := by sorry

theorem frame_fast (hf : Fast f) (hu : Fast u) (ha : BinaryBank A) (hb : BinaryBank B) :
    TableBits (fun q => frame (f q) (u q) (A q) (B q)) := by sorry

theorem label_fast (hf : Fast f) (hg : Fast g) (hu : Fast u)
    (ha : BinaryBank A) (hb : BinaryBank B) :
    TableBits (fun q => label (f q) (g q) (u q) (A q) (B q)) := by sorry

end FourierSchur.RecursiveCompiler.Top

end
end
