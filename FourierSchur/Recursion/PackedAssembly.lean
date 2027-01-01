import FourierSchur.Recursion.PackedSupply

-- Recursive Compiler Packed Assembly
section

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
    Printed (fun i => bundle (x i) (y i) (p i) (s i)) := by
  have w : Fast (fun i => wordSize (x i) (y i)) :=
    nplus (bits_fast hx) (nprod hx (digit_fast hy))
  have u := recordSize_fast.comp hx
  have v := leave_printed w hs
  exact chain_printed (chain_printed (chain_printed ha (leave_printed u (Binary.reverse hs))) hb)
    (chain_printed (chain_printed (leave_printed u v) hc) (Binary.reverse v))

def sizeN (j : ℕ) := max 2 j.unpair.1
def sizeD (j : ℕ) := max 2 j.unpair.2.unpair.1
theorem sizeN_fast : Fast sizeN := max_fast (fast_const 2) TMPair.unpair.fst
theorem sizeD_fast : Fast sizeD := max_fast (fast_const 2) (TMPair.unpair.fst.comp TMPair.unpair.snd)
theorem sizeN_pos (j : ℕ) : 2≤sizeN j := le_max_left _ _
theorem sizeD_pos (j : ℕ) : 2≤sizeD j := le_max_left _ _

def measure (j : ℕ) := Nat.clog 2 j.unpair.2.unpair.2
def gate (j : ℕ) := ready (sizeN_pos j) (sizeD_pos j) (measure j)
def address (n d N : ℕ) := Nat.pair n (Nat.pair d (2^N))

theorem measure_small : Small measure :=
  RowHalvingPrint.small_clog.comp (TMPair.unpair.snd.comp TMPair.unpair.snd)

theorem gate_print : Printed gate :=
  ready_print sizeN_fast sizeD_fast measure_small sizeN_pos sizeD_pos

theorem address_fast (hx : Fast x) (hy : Fast y) (hf : Small f) :
    Fast (fun i => address (x i) (y i) (f i)) :=
  TMPair.pair.comp (hx.pair (TMPair.pair.comp (hy.pair (A2TMSqrt.power hf))))

theorem same {n' d' N' : ℕ} (hn : 2≤n) (hd : 2≤d) (hn' : 2≤n') (hd' : 2≤d')
    (en : n=n') (ed : d=d') (ep : N=N') :
    ready hn hd N = ready hn' hd' N' := by subst n' d' N';rfl

theorem decode (hn : 2≤n) (hd : 2≤d) (N : ℕ) :
    gate (address n d N) = ready hn hd N := by
  exact same (N:=measure (address n d N)) (sizeN_pos (address n d N)) (sizeD_pos (address n d N)) hn hd (by simp [sizeN,address,hn]) (by simp [sizeD,address,hd])
    (by simp [measure,address,Nat.clog_pow _ _ (by decide : 1<2)])

def physical (j : ℕ) (p : Pieces) := bundle (sizeN j) (sizeD j) p (gate j)

theorem physical_print (ha : Printed (fun i => (p i).init)) (hb : Printed (fun i => (p i).middle))
    (hc : Printed (fun i => (p i).swap)) :
    Printed (fun i => physical i (p i)) :=
  bundle_print (p:=p) sizeN_fast sizeD_fast ha hb hc gate_print

theorem physical_eq (hn : 2≤n) (hd : 2≤d) (N : ℕ) (p : Pieces) :
    physical (address n d N) p = program hn hd N p := by
  rw [physical,decode hn hd]
  simp only [program,address,sizeN,sizeD,Nat.unpair_pair,max_eq_right hn,max_eq_right hd]

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end
