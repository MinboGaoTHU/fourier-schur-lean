import Reference.Recursion.RecoverQ
import Reference.Recursion.GridProgram
import Reference.CollectiveSwaps.Paths

-- Recursive Compiler Create
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A printed reversible preparation, without a tableau oracle or
a supplied circuit. Both the physical width and the length of the
actual list have a uniform near-linear bound. -/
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
open Direct.Explicit (Box)
open InteractionLayerNext (Printed PortAction)
open NandCompiler (ket)
open Grid (scale)

def capacity (n d : ℕ) := W n + dest n d + fee n + 1

theorem positive (hn : 1≤n) (d : ℕ) : 0<dest n d := by sorry

def create (hn : 1≤n) (d v : ℕ) : Box :=
  ⟨capacity n d,wireBridge (forward n d v) (inverse n d) (Frames.pos hn)
    (positive hn d) (Nat.lt_succ_self _)⟩

theorem create_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ q, 1≤f q) :
    Printed (fun q => create (hn q) (g q) (u q)) := by sorry

theorem create_run (hn : 1≤n) (h : n=d*v) (hd : d≤n) (hv : v≤n) :
    PortAction (create hn d v).2 (fun i : Item n d v => ket i.input) Direct.Explicit.Lane.start 0 := by sorry

theorem dimensions (hn : 1≤n) (hd : d≤n) :
    W n ≤ 5*scale n ∧ dest n d ≤ 12*scale n ∧ cost n ≤ 4*scale n := by sorry

theorem create_cost (hn : 2≤n) (hd : d≤n) (v : ℕ) :
    let c := create (n:=n) (by omega) d v
    c.1 + c.2.length ≤ 30000*scale n := by sorry

end FourierSchur.RecursiveCompiler.Top

end
end
