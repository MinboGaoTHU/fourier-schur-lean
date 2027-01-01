import Reference.Recursion.BasicPath
import Reference.Uniformity.RankTM

-- Recursive Compiler Recover Q
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Address the second tableau of the full rectangular label.
It contains P in its active prefix and the complement thereafter. -/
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
open RecursiveTransform.Front (target stack_join packed)
open BitCircuit (code)
open LabelConversion (Packed)

def skip (n d : ℕ) := W n + bits n + n*stride n d
def fromLabel (n d z j b : ℕ) := skip n d + route n z j b
def roomAt (n d : ℕ) := dest n d+Grid.gateCost n

theorem skip_eq (n d : ℕ) : skip n d+W n = dest n d := by sorry

theorem label_tracks (i : Item n d v) (hx : AtBits y 0 (launch i)) :
    AtBits y 0 i.copyQ ∧ AtBits y (skip n d)
      ((FourierCode.code n).output ⟨i.last,i.L.R,standardize i.top,i.L.S⟩) := by sorry

theorem shifted (i : Item n d v) (hx : AtBits y 0 (launch i)) (z : Fin 4) (j : Fin n) :
    Encodes y (bits n) (fromLabel n d z.val j.val) (field (complete i) j z).val := by sorry

theorem shifted_safe (n d : ℕ) (hz : k<4) :
    Available (dest n d) n (bits n) (fromLabel n d k) := by sorry

theorem skip_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => skip (f q) (g q)) := by sorry

theorem fromLabel_fast (hf : Fast f) (hg : Fast g) (z : ℕ) :
    BinaryBank (fun q => fromLabel (f q) (g q) z) := by sorry

end FourierSchur.RecursiveCompiler.Top

end
end

-- Recursive Compiler Recover Path
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The inverse may read Q directly at the start. Its comparison
bits are relocated into scratch following the entire live packet. -/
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

def shift (n d : ℕ) := BinaryMap.wire (W n) (dest n d) id
def backwards (n d j : ℕ) := BinaryMap.wireStep (W n) (dest n d) id (Grid.circuit n d j)
def valid (n d j : ℕ) := shift n d (Grid.liveAt n j)
def zero (n d : ℕ) : DataBank := fun _ => fixedWord (dest n d) 0

theorem front_ready (n d : ℕ) : Accepts (dest n d) (W n) id := by sorry

theorem backwards_safe (n d : ℕ) :
    Live (dest n d) (Grid.gateCost n) (backwards n d) := by sorry

theorem valid_safe (n d : ℕ) : Accepts (roomAt n d) n (valid n d) := by sorry

theorem zero_safe (n d : ℕ) : Available (roomAt n d) n (bits n) (zero n d) := by sorry

theorem check (i : Item n d v) (hx : AtBits y 0 (launch i))
    (hr : Runs (dest n d) (Grid.gateCost n) (backwards n d) y) :
    FixedPair y (dest n d) ∧ ∀ j : Fin n, y (valid n d j.val) = decide (j.val < i.l.val) := by sorry

theorem roomAt_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => roomAt (f q) (g q)) := by sorry

theorem shift_fast (hf : Fast f) (hg : Fast g) : TableBits (fun q => shift (f q) (g q)) := by sorry

theorem backwards_fast (hf : Fast f) (hg : Fast g) : TableRows (fun q => backwards (f q) (g q)) := by sorry

theorem valid_fast (hf : Fast f) (hg : Fast g) : TableBits (fun q => valid (f q) (g q)) := by sorry

theorem zero_fast (hf : Fast f) (hg : Fast g) : BinaryBank (fun q => zero (f q) (g q)) := by sorry

end FourierSchur.RecursiveCompiler.Top

end
end

-- Recursive Compiler Recover Stage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Erase every complementary cell, including both coordinates for
all inactive slots. The Q tracks need no recomputation. -/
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

def mid (n d : ℕ) := roomAt n d+cost n
def undo (n d : ℕ) := concatAt (Grid.gateCost n) (backwards n d)
  (concatAt (cost n)
    (choose (roomAt n d) n (valid n d) (fromLabel n d 2) (zero n d))
    (choose (mid n d) n (valid n d) (fromLabel n d 3) (zero n d)))
def restore (n d : ℕ) := taps n (Grid.header n)
  (picked (roomAt n d) n) (picked (mid n d) n) (route n 2) (route n 3)

theorem undo_safe (n d : ℕ) : Live (dest n d) (fee n) (undo n d) := by sorry

theorem restore_safe (n d : ℕ) : Accepts (dest n d+fee n) (W n) (restore n d) := by sorry

theorem original (i : Item n d v) (j : Fin n) :
    (if j.val < i.l.val then (field (complete i) j 2).val else 0) = (field (initial i) j 0).val ∧
    (if j.val < i.l.val then (field (complete i) j 3).val else 0) = (field (initial i) j 1).val := by sorry

theorem recovered (i : Item n d v) (hx : AtBits y 0 (launch i))
    (hr : Runs (dest n d) (fee n) (undo n d) y) (j : Fin n) :
    Encodes y (bits n) (picked (roomAt n d) n j.val) (field (initial i) j 0).val ∧
    Encodes y (bits n) (picked (mid n d) n j.val) (field (initial i) j 1).val := by sorry

def inverse (n d : ℕ) : WireRule (dest n d) (W n) (fee n) :=
  ⟨undo n d,restore n d,undo_safe n d,restore_safe n d⟩

theorem inverse_run (i : Item n d v) : (inverse n d).Maps (launch i) i.input := by sorry

end FourierSchur.RecursiveCompiler.Top

end
end

-- Recursive Compiler Inverse Emit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary random access to the reverse map on the full live layout. -/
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

theorem mid_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => mid (f q) (g q)) := by sorry

theorem undo_fast (hf : Fast f) (hg : Fast g) : TableRows (fun q => undo (f q) (g q)) := by sorry

theorem restore_fast (hf : Fast f) (hg : Fast g) : TableBits (fun q => restore (f q) (g q)) := by sorry

theorem inverse_print (hf : Fast f) (hg : Fast g) :
    WireRule.Printed (fun q => inverse (f q) (g q)) := by sorry

end FourierSchur.RecursiveCompiler.Top

end
end
