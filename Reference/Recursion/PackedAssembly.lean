import Reference.Recursion.PackedSupply

-- Recursive Compiler Packed Assembly
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The address stores the precision in unary length, as a single
leading one followed by N zeros. All binary addresses are decoded. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Lane
open Model
open RectRegisters (W Item)
open RectShift (front front_ket)
open InteractionLayerNext (PortAction chain chain_action Printed chain_printed)
open InteractionLayerNext.Rows (directed)
open RowRecursionPrice (tolerance)
variable {n d v N L : ℕ} {S R : Box} {ε δ A : ℝ}
open EffectiveLibraryBits SmallUniform A2TM
open RowRecursionPrint (bits_fast digit_fast)
open InteractionLayerNext.Order (wordSize)
variable {x y f : ℕ → ℕ} {p : ℕ → Pieces} {s : ℕ → Box}

theorem bundle_print (hx : Fast x) (hy : Fast y)
    (ha : Printed (fun i => (p i).init)) (hb : Printed (fun i => (p i).middle))
    (hc : Printed (fun i => (p i).swap)) (hs : Printed s) :
    Printed (fun i => bundle (x i) (y i) (p i) (s i)) := by sorry

def sizeN (j : ℕ) := max 2 j.unpair.1
def sizeD (j : ℕ) := max 2 j.unpair.2.unpair.1
theorem sizeN_fast : Fast sizeN := by sorry

theorem sizeD_fast : Fast sizeD := by sorry

theorem sizeN_pos (j : ℕ) : 2≤sizeN j := by sorry

theorem sizeD_pos (j : ℕ) : 2≤sizeD j := by sorry

def measure (j : ℕ) := Nat.clog 2 j.unpair.2.unpair.2
def gate (j : ℕ) := ready (sizeN_pos j) (sizeD_pos j) (measure j)
def address (n d N : ℕ) := Nat.pair n (Nat.pair d (2^N))

theorem measure_small : Small measure := by sorry

theorem gate_print : Printed gate := by sorry

theorem address_fast (hx : Fast x) (hy : Fast y) (hf : Small f) :
    Fast (fun i => address (x i) (y i) (f i)) := by sorry

theorem same {n' d' N' : ℕ} (hn : 2≤n) (hd : 2≤d) (hn' : 2≤n') (hd' : 2≤d')
    (en : n=n') (ed : d=d') (ep : N=N') :
    ready hn hd N = ready hn' hd' N' := by sorry

theorem decode (hn : 2≤n) (hd : 2≤d) (N : ℕ) :
    gate (address n d N) = ready hn hd N := by sorry

def physical (j : ℕ) (p : Pieces) := bundle (sizeN j) (sizeD j) p (gate j)

theorem physical_print (ha : Printed (fun i => (p i).init)) (hb : Printed (fun i => (p i).middle))
    (hc : Printed (fun i => (p i).swap)) :
    Printed (fun i => physical i (p i)) := by sorry

theorem physical_eq (hn : 2≤n) (hd : 2≤d) (N : ℕ) (p : Pieces) :
    physical (address n d N) p = program hn hd N p := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end
