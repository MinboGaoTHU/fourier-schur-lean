import Reference.Recursion.MaskPrint
import Reference.Interactions.NextTracePlan
import Reference.Uniformity.AlphabetSupport

-- Recursive Compiler Grid Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Derive both ordered lists from the same copy of Q. All temporary
storage is part of the explicit cost of this Boolean straight-line program. -/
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

def base (n : ℕ) := cursor n+n
def gateCost (n : ℕ) := fee n+(n+(price n+price n))
def startAt (n : ℕ) (rev : Bool) := if rev then base n+price n else base n
def output (n d : ℕ) (rev : Bool) := cells (startAt n rev) n d rev

def circuit (n d : ℕ) := concatAt (fee n) (list n d) (concatAt n (flips n)
  (concatAt (price n) (sort (base n) n d false) (sort (base n+price n) n d true)))

theorem circuit_safe (n d : ℕ) : Live (W n) (gateCost n) (circuit n d) := by sorry

theorem available (n d : ℕ) (rev : Bool) :
    Available (W n+gateCost n) n (span n) (output n d rev) := by sorry

theorem computes (h : n=v*d) (hd : d≤n) (hv : v≤n) (i : Item n d v)
    (hx : AtBits y 0 i.copyQ) (e : Runs (W n) (gateCost n) (circuit n d) y)
    (rev : Bool) (j : Fin n) :
    Encodes y (span n) (output n d rev j.val) (location (wide hd hv (sequence rev i j))) := by sorry

def col (n d : ℕ) (rev : Bool) := output n d rev
def row (n d : ℕ) (rev : Bool) (j : ℕ) := beyond (bits n) (col n d rev j)

theorem ranges (n d : ℕ) (rev : Bool) :
    Available (W n+gateCost n) n (bits n) (col n d rev) ∧
    Available (W n+gateCost n) n (bits n) (row n d rev) := by sorry

theorem coordinates (h : n=v*d) (hd : d≤n) (hv : v≤n) (i : Item n d v)
    (hx : AtBits y 0 i.copyQ) (e : Runs (W n) (gateCost n) (circuit n d) y)
    (rev : Bool) (j : Fin n) :
    Encodes y (bits n) (col n d rev j.val) (sequence rev i j).1.val ∧
    Encodes y (bits n) (row n d rev j.val) (sequence rev i j).2.val := by sorry

end FourierSchur.RecursiveCompiler.Grid

end
end

-- Recursive Compiler Grid Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Widths, length, gates and the two result addresses have binary
random access for arbitrary binary functions of the problem address. -/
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

theorem base_fast (hf : Fast f) : Fast (fun q => base (f q)) := by sorry

theorem price_fast (hf : Fast f) : Fast (fun q => price (f q)) := by sorry

theorem gateCost_fast (hf : Fast f) : Fast (fun q => gateCost (f q)) := by sorry

theorem start_fast (hf : Fast f) (rev : Bool) : Fast (fun q => startAt (f q) rev) := by sorry

theorem flips_fast (hf : Fast f) : TableRows (fun q => flips (f q)) := by sorry

theorem flags_fast (hf : Fast f) (rev : Bool) : BinaryBank (fun q => flags (f q) rev) := by sorry

theorem payload_fast (hf : Fast f) (hg : Fast g) : BinaryBank (fun q => payload (f q) (g q)) := by sorry

theorem sort_fast (hu : Fast u) (hf : Fast f) (hg : Fast g) (rev : Bool) :
    TableRows (fun q => sort (u q) (f q) (g q) rev) := by sorry

theorem circuit_fast (hf : Fast f) (hg : Fast g) :
    TableRows (fun q => circuit (f q) (g q)) := by sorry

theorem col_fast (hf : Fast f) (hg : Fast g) (rev : Bool) :
    BinaryBank (fun q => col (f q) (g q) rev) := by sorry

theorem row_fast (hf : Fast f) (hg : Fast g) (rev : Bool) :
    BinaryBank (fun q => row (f q) (g q) rev) := by sorry

end FourierSchur.RecursiveCompiler.Grid

end
end

-- Recursive Compiler Grid Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Charge the full-capacity parallel lookup and the two stable
sorts. The bound does not depend on the input length or the shape. -/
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
def scale (n : ℕ) := n*(bits n+1)^3

theorem basics (n : ℕ) : n ≤ scale n ∧ stride n*n ≤ 7*scale n := by sorry

theorem twice (n : ℕ) : bits (n+n) ≤ bits n + 1 := by sorry

theorem query_mass (n : ℕ) : joinMass (n+n) (keySize n) 0 ≤ 8*scale n := by sorry

theorem sort_mass (n : ℕ) : joinMass n 1 (span n) ≤ 3*scale n := by sorry

theorem cost (hn : 2≤n) : gateCost n ≤ 1160*scale n := by sorry

end FourierSchur.RecursiveCompiler.Grid

end
end
