import Reference.Recursion.Create
import Reference.SchurTransform.Padding

-- Recursive Compiler Swap Q
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The spectator may contain an arbitrary standard tableau T.
Recover Q,Q from T,Q by a fixed fanout. In the forward direction
the complementary tracks of T,C are discarded only after uncomputation. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7150
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Exchange
open Model SmallUniform
open RectRegisters (W Item)
open RectReplace (Key withC withQ agree)
open RectCreate (field)
open Top (taps route qTaps)
open RowRecursionPrint (bits)
variable {n d v m p a b c k : ℕ} {y : ℕ → Bool}
open Top (track source taps_read)

def page (x : Key n d v) (T : Tableaux.SYT x.1.r) : GateBounds.Pairs n :=
  ⟨x.1.l,x.1.r,x.2.2.2,T⟩
def canonical (x : Key n d v) := (FourierCode.code n).output (page x x.1.L.C)
def original (x : Key n d v) := (FourierCode.code n).output (page x x.1.Q)

theorem copy (x : Key n d v) (hx : AtBits y 0 (original x)) : Reads y (qTaps n) x.1.copyQ := by sorry

theorem active_cells (x : Key n d v) (j : Fin n) :
    (field (withC x) j 2).val =
      (if j.val < x.1.l.val then (RectWire.order x.1 j).2.val else 0) ∧
    (field (withC x) j 3).val =
      (if j.val < x.1.l.val then (RectWire.order x.1 j).1.val else 0) := by sorry

end FourierSchur.RecursiveCompiler.Exchange

end
end

-- Recursive Compiler Swap Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The input length alone controls erasure. The ungathered address
tracks of T are left unchanged while rebuilding the canonical packet. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7150
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Exchange
open Model SmallUniform
open RectRegisters (W Item)
open RectReplace (Key withC withQ agree)
open RectCreate (field)
open Top (taps route qTaps)
open RowRecursionPrint (bits)
variable {n d v m p a b c k : ℕ} {y : ℕ → Bool}
open Top (wire start next flag rowAt colAt)

theorem grid (x : Key n d v) (hx : AtBits y 0 (original x))
    (hr : Runs (W n) (Grid.gateCost n) (Top.prepare n d) y) :
    AtBits (y ∘ wire n) 0 x.1.copyQ ∧
    Runs (W n) (Grid.gateCost n) (Grid.circuit n d) (y ∘ wire n) := by sorry

theorem active (x : Key n d v) (hx : AtBits y 0 (original x))
    (hr : Runs (W n) (Grid.gateCost n) (Top.prepare n d) y) :
    FixedPair y (W n) ∧ ∀ j : Fin n, y (flag n j.val) = decide (j.val < x.1.l.val) := by sorry

def nils (n : ℕ) : DataBank := fun _ => fixedWord (W n) 0
def jobs (n d : ℕ) := concatAt (Grid.gateCost n) (Top.prepare n d)
  (concatAt (Top.cost n)
    (Top.choose (start n) n (flag n) (rowAt n d) (nils n))
    (Top.choose (next n) n (flag n) (colAt n d) (nils n)))
def result (n : ℕ) := taps n (Grid.header n)
  (route n 0) (route n 1) (Top.picked (start n) n) (Top.picked (next n) n)

theorem jobs_safe (n d : ℕ) : Live (W n) (Top.fee n) (jobs n d) := by sorry

theorem result_safe (n : ℕ) : Accepts (W n+Top.fee n) (W n) (result n) := by sorry

end FourierSchur.RecursiveCompiler.Exchange

end
end

-- Recursive Compiler Swap Select
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The canonical replacement map is a concrete Boolean circuit
from a single packet to a single packet. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7150
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Exchange
open Model SmallUniform
open RectRegisters (W Item)
open RectReplace (Key withC withQ agree)
open RectCreate (field)
open FourierSchur.RecursiveCompiler.Top (taps route qTaps)
open RowRecursionPrint (bits)
variable {n d v m p a b c k : ℕ} {y : ℕ → Bool}
open FourierSchur.RecursiveCompiler.Top (start next)

def rebuild (hn : 1≤n) (d : ℕ) : BinaryMap (W n) (W n) :=
  ⟨Top.fee n,jobs n d,result n,Frames.pos hn,jobs_safe n d,result_safe n⟩

theorem selected (h : n=d*v) (hd : d≤n) (hv : v≤n) (x : Key n d v)
    (hx : AtBits y 0 (original x)) (hr : Runs (W n) (Top.fee n) (jobs n d) y) (j : Fin n) :
    Encodes y (bits n) (Top.picked (start n) n j.val) (field (withC x) j 2).val ∧
    Encodes y (bits n) (Top.picked (next n) n j.val) (field (withC x) j 3).val := by sorry

theorem rebuild_run (hn : 1≤n) (h : n=d*v) (hd : d≤n) (hv : v≤n) (x : Key n d v) :
    ComputesBits (rebuild hn d) (original x) (canonical x) := by sorry

end FourierSchur.RecursiveCompiler.Exchange

end
end

-- Recursive Compiler Swap Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both rows and output bits of the canonical replacement map
have direct polynomial time binary access. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7150
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Exchange
open Model SmallUniform
open RectRegisters (W Item)
open RectReplace (Key withC withQ agree)
open RectCreate (field)
open FourierSchur.RecursiveCompiler.Top (taps route qTaps)
open RowRecursionPrint (bits)
variable {n d v m p a b c k : ℕ} {y : ℕ → Bool}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}

theorem nils_fast (hf : Fast f) : BinaryBank (fun q => nils (f q)) := by sorry

theorem jobs_fast (hf : Fast f) (hg : Fast g) : TableRows (fun q => jobs (f q) (g q)) := by sorry

theorem result_fast (hf : Fast f) : TableBits (fun q => result (f q)) := by sorry

theorem rebuild_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 1≤f q) :
    BinaryPrinted (fun q => rebuild (hn q) (g q)) := by sorry

end FourierSchur.RecursiveCompiler.Exchange

end
end
