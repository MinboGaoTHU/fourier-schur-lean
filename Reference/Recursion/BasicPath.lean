import Reference.Recursion.ReadRows
import Reference.Uniformity.GridOffset
import Reference.Recursion.TopLabel

-- Recursive Compiler Basic Path
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Feed the original Q fields to the membership and order program
without first materializing a second packet. The virtual relabeling
fixes every computed gate and leaves P readable. -/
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

def qTaps (n : ℕ) := taps n (Grid.header n) (route n 2) (route n 3) (route n 2) (route n 3)
def wire (n : ℕ) := BinaryMap.wire (W n) (W n) (qTaps n)
def prepare (n d j : ℕ) := BinaryMap.wireStep (W n) (W n) (qTaps n) (Grid.circuit n d j)

theorem q_ready (n : ℕ) : Accepts (W n) (W n) (qTaps n) := by sorry

theorem q_run (i : Item n d v) (hx : AtBits y 0 i.input) : Reads y (qTaps n) i.copyQ := by sorry

theorem wire_ready (n k : ℕ) : Accepts (W n+k) (W n+k) (wire n) := by sorry

theorem fixed (h : W n≤k) : wire n k = k := by sorry

theorem prepare_safe (n d : ℕ) : Live (W n) (Grid.gateCost n) (prepare n d) := by sorry

theorem prepare_run (i : Item n d v) (hx : AtBits y 0 i.input)
    (hr : Runs (W n) (Grid.gateCost n) (prepare n d) y) :
    AtBits (y ∘ wire n) 0 i.copyQ ∧
    Runs (W n) (Grid.gateCost n) (Grid.circuit n d) (y ∘ wire n) := by sorry

theorem q_fast (hf : Fast f) : TableBits (fun q => qTaps (f q)) := by sorry

theorem wire_fast (hf : Fast f) : TableBits (fun q => wire (f q)) := by sorry

theorem prepare_fast (hf : Fast f) (hg : Fast g) : TableRows (fun q => prepare (f q) (g q)) := by sorry

end FourierSchur.RecursiveCompiler.Top

end
end

-- Recursive Compiler Emit Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bank of independent selectors used in both directions. Each gate
is billed once, and the exact same addresses drive the machine. -/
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
variable {x z : DataBank} {c : ℕ → ℕ}
variable {A B : ℕ → DataBank} {R : ℕ → ℕ → ℕ}

def units (n : ℕ) := 4*bits n
def cost (n : ℕ) := units n*n
def atRow (p n j : ℕ) := p+units n*j
def choose (p n : ℕ) (c : ℕ → ℕ) (x z : DataBank) :=
  tile (units n) (fun j => moveRows (atRow p n j) (c j) (x j) (z j))
def picked (p n j : ℕ) := moved (atRow p n j)

theorem choose_safe (hc : Accepts p n c)
    (ha : Available p n (bits n) x) (hb : Available p n (bits n) z) :
    Live p (cost n) (choose p n c x z) := by sorry

theorem picked_ready (p n : ℕ) : Available (p+cost n) n (bits n) (picked p n) := by sorry

theorem picked_run (h : Runs p (cost n) (choose p n c x z) y) (j : Fin n)
    (ha : Encodes y (bits n) (x j.val) m) (hb : Encodes y (bits n) (z j.val) k) :
    Encodes y (bits n) (picked p n j.val) (if y (c j.val) then m else k) := by sorry

theorem units_fast (hf : Fast f) : Fast (fun q => units (f q)) := by sorry

theorem cost_fast (hf : Fast f) : Fast (fun q => cost (f q)) := by sorry

theorem choose_fast (hu : Fast u) (hf : Fast f) (hc : TableBits R)
    (ha : BinaryBank A) (hb : BinaryBank B) :
    TableRows (fun q => choose (u q) (f q) (R q) (A q) (B q)) := by sorry

theorem picked_fast (hu : Fast u) (hf : Fast f) :
    BinaryBank (fun q => picked (u q) (f q)) := by sorry

end FourierSchur.RecursiveCompiler.Top

end
end

-- Recursive Compiler Emit Bits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Merge the initial P cells with the complementary coordinates.
Select the two tracks independently with the same live bits. -/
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

def start (n : ℕ) := W n+Grid.gateCost n
def next (n : ℕ) := start n+cost n
def finish (n : ℕ) := next n+cost n
def flag (n j : ℕ) := wire n (Grid.liveAt n j)
def rowAt (n d j b : ℕ) := wire n (Grid.row n d false j b)
def colAt (n d j b : ℕ) := wire n (Grid.col n d false j b)

def fee (n : ℕ) := Grid.gateCost n+(cost n+cost n)
def emit (n d : ℕ) := concatAt (Grid.gateCost n) (prepare n d)
  (concatAt (cost n)
    (choose (start n) n (flag n) (route n 0) (rowAt n d))
    (choose (next n) n (flag n) (route n 1) (colAt n d)))

theorem room (n : ℕ) : W n+2 ≤ Grid.boundary n ∧ Grid.boundary n ≤ start n ∧ start n≤next n := by sorry

theorem flag_ready (n : ℕ) : Accepts (start n) n (flag n) := by sorry

theorem emit_safe (n d : ℕ) : Live (W n) (fee n) (emit n d) := by sorry

theorem active (i : Item n d v) (hx : AtBits y 0 i.input)
    (hr : Runs (W n) (Grid.gateCost n) (prepare n d) y) :
    FixedPair y (W n) ∧ ∀ j : Fin n, y (flag n j.val) = decide (j.val < i.l.val) := by sorry

theorem chosen (h : n=v*d) (hd : d≤n) (hv : v≤n) (i : Item n d v) (hx : AtBits y 0 i.input)
    (hr : Runs (W n) (fee n) (emit n d) y) (j : Fin n) :
    Encodes y (bits n) (picked (start n) n j.val) (field (complete i) j 2).val ∧
    Encodes y (bits n) (picked (next n) n j.val) (field (complete i) j 3).val := by sorry

end FourierSchur.RecursiveCompiler.Top

end
end

-- Recursive Compiler Emit Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The forward rule maps the input Fourier packet to Q and the
entire packed upper label, including the length and sorted contents. -/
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
open RecursiveTransform.Front (target span)

abbrev dest (n d : ℕ) := W n+span n d
def out (n d v : ℕ) :=
  joinAt (W n) (qTaps n) (label n d v (picked (start n) n) (picked (next n) n))

theorem out_safe (n d v : ℕ) : Accepts (W n+fee n) (dest n d) (out n d v) := by sorry

def forward (n d v : ℕ) : WireRule (W n) (dest n d) (fee n) :=
  ⟨emit n d,out n d v,emit_safe n d,out_safe n d v⟩

def launch (i : Item n d v) := NandCompiler.join i.copyQ (i.first ∘ target n d)

theorem forward_run (h : n=d*v) (hd : d≤n) (hv : v≤n) (i : Item n d v) :
    (forward n d v).Maps i.input (launch i) := by sorry

theorem start_fast (hf : Fast f) : Fast (fun q => start (f q)) := by sorry

theorem next_fast (hf : Fast f) : Fast (fun q => next (f q)) := by sorry

theorem fee_fast (hf : Fast f) : Fast (fun q => fee (f q)) := by sorry

theorem dest_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => dest (f q) (g q)) := by sorry

theorem flag_fast (hf : Fast f) : TableBits (fun q => flag (f q)) := by sorry

theorem rowAt_fast (hf : Fast f) (hg : Fast g) : BinaryBank (fun q => rowAt (f q) (g q)) := by sorry

theorem colAt_fast (hf : Fast f) (hg : Fast g) : BinaryBank (fun q => colAt (f q) (g q)) := by sorry

theorem emit_fast (hf : Fast f) (hg : Fast g) : TableRows (fun q => emit (f q) (g q)) := by sorry

theorem out_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    TableBits (fun q => out (f q) (g q) (u q)) := by sorry

theorem forward_print (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    WireRule.Printed (fun q => forward (f q) (g q) (u q)) := by sorry

end FourierSchur.RecursiveCompiler.Top

end
end
