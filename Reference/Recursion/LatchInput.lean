import Reference.Recursion.LatchUpper
set_option Elab.async true

-- Recursive Compiler Latch Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both runs use the same device library. The spare calls the reverse list first. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open QueryPhysical
open RowExtension (Paid)
open Ledger (serial spectator line four)
open InteractionLayerNext.Rows (directed pack execute)
open RowRecursionPrice (Input delta width retained tolerance)
open Direct.Explicit
open PulseSlot.Variable.Physical.Digit.Unified
variable {lib : Library} {H : ℝ} {J j k b s L N : ℕ} {T E : ℕ → Cell}

theorem guarded_paid (p : Paid lib F J K H) :
    Paid lib (guardList F) (2*J+14*(n+1)+2) (2*K) H := by sorry

def guardCost (M n J : ℕ) :=
  12*RowRecursionPrint.count (RowRecursionPrint.bits M)+5+2*J+14*(n+1)

theorem latch_paid {c : Cell} (e : fits M d c.1) (v : ℕ) (p : Paid lib c.2 J K H) :
    Paid lib (latch c e v).2 (guardCost M c.1 J) (2*K) H := by sorry

def fullCost (M n b J : ℕ) :=
  b+AppendRoute.fee M+guardCost M n (2*AppendRoute.fee M+3*b+J)

theorem install_paid {c f m g : Cell} (hm : 1≤M) (hn : r+d≤2*M) (hv : d*v≤M)
    (hc : line lib b H c) (hf : line lib b H f) (hmid : Paid lib m.2 J K H)
    (hg : Paid lib g.2 (AppendRoute.fee M+2*b) (2*b) H) :
    Paid lib (install hm hn v c f m g).2
      (fullCost M (remaining hm d v f m g).1 b J) (7*b+2*K) H := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Output
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bound the extra wires of the stop test independently of the cost per physical query. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open QueryPhysical
open RowExtension (Paid)
open Ledger (serial spectator line four)
open InteractionLayerNext.Rows (directed pack execute)
open RowRecursionPrice (Input delta width retained tolerance)
open Direct.Explicit
open PulseSlot.Variable.Physical.Digit.Unified
variable {lib : Library} {H : ℝ} {J j k b s L N : ℕ} {T E : ℕ → Cell}
open InteractionLayerNext (chain_width)

theorem decode_width (hm : 1≤M) (hn : r+d≤2*M) (hv : d*v≤M) {a : Cell} (ha : a.1 ≤ b) :
    (decoding hm d v a).1 ≤ AppendRoute.fee M+b := by sorry

theorem finish_width (hm : 1≤M) (hs : r+h≤2*M) {a c : Cell} (ha : a.1 ≤ b) (hc : c.1 ≤ b) :
    (Tail.suffix hm hs a c).1 ≤ AppendRoute.fee M+b := by sorry

theorem rest_width (hm : 1≤M) (hn : r+d≤2*M) (hv : d*v≤M)
    {f m g : Cell} (hf : f.1≤b) (hg : g.1≤AppendRoute.fee M+b) :
    (remaining hm d v f m g).1 ≤ AppendRoute.fee M+b+amount m := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Suffix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Only the widths of the two supplied subroutines are charged for spectator wires. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open QueryPhysical
open RowExtension (Paid)
open Ledger (serial spectator line four)
open InteractionLayerNext.Rows (directed pack execute)
open RowRecursionPrice (Input delta width retained tolerance)
open Direct.Explicit
open PulseSlot.Variable.Physical.Digit.Unified
variable {lib : Library} {H : ℝ} {J j k b s L N : ℕ} {T E : ℕ → Cell}
open InteractionLayerNext (chain_width)
open Insertion (link openFrame openChild undo)

theorem link_width (hm : 1≤M) (hc : d+h≤2*M) (ha : 1≤RowRecursionChild.cap M (d+h) v)
    (hb : 1≤d*v) (hv : d*v≤M) (r : ℕ) (E F : Cell) :
    (link hm r d h v ha hb E F).1 ≤ AppendRoute.fee M+E.1+F.1 := by sorry

theorem packed_width (x : Input L M r s w) (h : (M:ℝ) ≤ Real.exp N) :
    let z := pack N L M r s w
    (Lane.dispatch z).1 ≤ Lane.coefficient*M*(N+2)^5 + (Binary.actual z).1 := by sorry

theorem merge_width (x : Input L M r s w) (h : (M:ℝ)≤Real.exp N) (E : ℕ → Cell) :
    let z := pack N L M r s w
    (Insertion.work E Lane.dispatch z).1 ≤
      AppendRoute.fee M+(E z).1+(Lane.coefficient*M*(N+2)^5+(Binary.actual z).1) := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Vacuum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Execute the same program on a requested address and discharge the vacuum and width conditions. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open QueryPhysical
open RowExtension (Paid)
open Ledger (serial spectator line four)
open InteractionLayerNext.Rows (directed pack execute)
open RowRecursionPrice (Input delta width retained tolerance)
open Direct.Explicit
open PulseSlot.Variable.Physical.Digit.Unified
variable {lib : Library} {H : ℝ} {J j k b s L N : ℕ} {T E : ℕ → Cell}
open Direct (Enc)
variable {A B : ℝ}

theorem pipeline_receipt (x : Input L M r s w) (hM : (M:ℝ) ≤ Real.exp (B*L))
    (h₇ : 7≤(L:ℝ)) (hA : 840+5*B+(A+1)≤(L:ℝ))
    (hf : Calls.Family x T N (tolerance A L)) (E : ℕ → Cell) :
    let d := 2*delta L r
    let v := width M r w
    let hd : 2≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega)
    let z := pack N L M r s w
    Enc (E z) (RowRecursionChild.cap M (d+(s-r)) v) (d+(s-r)) v (by omega) (tolerance A L) →
    Enc (Lane.dispatch z) (d*v) d v (by omega) (tolerance A L) →
    receipt x T N A (E z) (Lane.dispatch z)
      (pipeline T E (Insertion.timestamp (pack (2^N) L M r s w))) := by sorry

theorem bound_rest (hm : 1≤M) (hn : r+d≤2*M) (hv : d*v≤M)
    {f m g : Cell} (hf : f.1≤b) (hg : g.1≤AppendRoute.fee M+b)
    (ha : m.1 ≤ AppendRoute.fee M+J) :
    (remaining hm d v f m g).1 ≤ AppendRoute.fee M+b+J := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Separate the ordinary charges for the child and Fourier calls, in both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open QueryPhysical
open RowExtension (Paid)
open Ledger (serial spectator line four)
open InteractionLayerNext.Rows (directed pack execute)
open RowRecursionPrice (Input delta width retained tolerance)
open Direct.Explicit
open PulseSlot.Variable.Physical.Digit.Unified
variable {lib : Library} {H : ℝ} {J j k b s L N : ℕ} {T E : ℕ → Cell}
def fixed (M N b : ℕ) :=
  21*AppendRoute.fee M+21*b+12*RowRecursionPrint.count (RowRecursionPrint.bits M)+19+
    16*(Lane.coefficient*M*(N+2)^5)

def surcharge (a c J j : ℕ) := 2*J+6*j+14*(a+c)

theorem paid_run (x : Input L M r s w) (h : (M:ℝ)≤Real.exp N)
    (p : four T lib b H (pack N L M r s w))
    (e : Paid lib (E (pack N L M r s w)).2 J K H)
    (u : Paid lib (Binary.actual (pack N L M r s w)).2 j k H) :
    let z := pack N L M r s w
    let a := pipeline T E (Insertion.timestamp (pack (2^N) L M r s w))
    Paid lib a.2 (fixed M N b+surcharge (E z).1 (Binary.actual z).1 J j)
      (7*b+2*(3*k+K)) H := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An overlong raw pair reaches the final flag-one subspace exactly, even without a tableau promise. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

theorem last_wire {a : Circuit m} {x : Space n} {y : Space m} (e : n ≤ m)
    (t : run a (ReachPad e x) = y) : Maps ⟨m,a⟩ x y 0 := by sorry

theorem locked {a : Circuit n} {x : Space n} (h : run a x = x) : Maps ⟨n,a⟩ x x 0 := by sorry

theorem bypass (c : Cell) (eq : n = (c.1+1)+(c.1+1)) (z : Space n) :
    let y := slot (flat n 1) (fun _ => true) z
    Maps (echo c) y y 0 := by sorry

theorem stop_pair (c : Cell) (e : fits M d c.1) (v : ℕ) (l : Bits (Stage.header M))
    (i j : Fin (M+1)) (x y : Bits (Cut.letters M d)) (h : d*v < max i.val j.val) :
    let z := ket (Guard.raw l i j x y)
    let a := slot (flat (c.1+c.1+2) 1) (fun _ => true)
      (ReachPad ((Guard.strict (room e)).le.trans (Nat.le_add_right _ 2)) z)
    Maps (latch c e v) z a 0 ∧ Maps (Insertion.undo (latch c e v)) a z 0 := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end
