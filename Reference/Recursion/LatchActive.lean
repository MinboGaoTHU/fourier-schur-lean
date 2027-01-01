import Reference.Recursion.LatchInvert

-- Recursive Compiler Latch Active
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Whole guarded program including the unguarded basis change, the split and the exact length test. -/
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

open InteractionLayerNext.Order (column)
open CutLaw (act)
open AppendInsert (upperWords)
def install (hm : 1≤M) (hn : r+d≤2*M) (v : ℕ) (c f m g : Cell) :=
  chain (leave (Stage.pairSize M) c) (chain (separator hm hn)
    (latch (remaining hm d v f m g) (sized hm d v f m g) v))

theorem stages (hm : 1≤M) (hd : 2≤d) (hn : r+d≤2*M) (ht : 0<t)
    (he : 0≤ε) (v : ℕ) (c f m g : Cell)
    (hc : PortAction c.2 (InteractionLayerNext.Order.column (M:=M) (w:=w) (show 1≤r+d by omega) 1)
      (InteractionLayerNext.Order.column (show 1≤r+d by omega) t) ε)
    (hf : PortAction f.2 (InteractionLayerNext.Order.column (M:=M) (w:=v) (show 1≤d by omega) t)
      (InteractionLayerNext.Order.column (show 1≤d by omega) 1) ε)
    (hp : ∀ ψ : Words (Source M r d h w),
      ‖act (upperWords M w r d h t) ψ - projected t v ψ‖ ≤ ε*‖ψ‖)
    (Y : Words (Source M r d h w) → Space n)
    (hr : ∀ ψ, Maps (chain m g) (narrow hd 1 t v ψ) (Y ψ) (5*ε*‖ψ‖))
    (o : Words (Source M r d h w)) (ho : ‖o‖ = 1)
    (hi : Maps (separator hm hn) (entry hd t o)
      (ket (zeros (Resize.size (Stage.header M) M d))) 0)
    (hy : Y o = ket (zeros n)) :
    ∀ ψ, Maps (install hm hn v c f m g) (entry hd 1 ψ) (Y ψ) (15*ε*‖ψ‖) := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Pay
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Charge the two actual uses of the suffix, the stored flag and the common work bank. -/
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

theorem partial_cost (a b : Cell) :
    amount a ≤ amount (chain a b) ∧ amount b ≤ amount (chain a b) := by sorry

theorem install_cost (hm : 1≤M) (hn : r+d≤2*M) (hv : d*v≤M) (c f m g : Cell) :
    amount (install hm hn v c f m g) ≤
      9*(AppendRoute.fee M+amount c+amount f+amount m+amount g) +
        12*RowRecursionPrint.count (RowRecursionPrint.bits M)+55 := by sorry

open InteractionLayerNext.Order (column)
theorem less {A : ℝ} {L : ℕ} (hL : 7≤(L:ℝ)) :
    15*RowRecursionPrice.tolerance A L ≤ Real.exp (-A*L) := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Shell
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Synthesize the guarded circuit for varying row dimensions, including arbitrary reindexing. -/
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

open RowExtension.Integrated (fields fields_fast)
open InteractionLayerNext.Rows (pack execute)
open RowRecursionPrice (Input width delta retained)
open Direct.Explicit.Lane (dispatch dispatch_print)
variable {C D E F₀ T : ℕ → Cell} {L N s : ℕ}

theorem install_print (hm : Fast f) (hr : Fast g) (hd : Fast u) (hv : Fast l)
    (h : ∀ j, 1≤f j) (b : ∀ j, g j+u j≤2*f j)
    (hc : Printed C) (hf : Printed F₀) (he : Printed E) (ht : Printed T) :
    Printed (fun j => install (h j) (b j) (l j) (C j) (F₀ j) (E j) (T j)) := by sorry

def load (M r d v : ℕ) (c f m g : Cell) :=
  install (M:=RowExtension.Integrated.expand M r d) (le_max_left _ _)
    (RowExtension.Integrated.room M r d) v c f m g

theorem load_eq (hm : 1≤M) (hn : r+d≤M) (v : ℕ) (c f m g : Cell) :
    load M r d v c f m g = install hm (by omega : r+d≤2*M) v c f m g := by sorry

def pipeline (T E : ℕ → Cell) (z : ℕ) : Cell :=
  let a := fields z
  load a.1 a.2.1 a.2.2 (Direct.requested z)
    (execute T 0 z) (execute T 1 z) (Insertion.work E dispatch z) (Tail.printer T z)

theorem pipeline_print {z : ℕ → ℕ} (hz : Fast z) (hb : Small (fun q => (z q).unpair.1.unpair.1))
    (ht : Printed T) (he : Printed (fun q => E (z q))) :
    Printed (fun q => pipeline T E (z q)) := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Decode the printed address into the exact algorithm with its actual recursive input. -/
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

open RowExtension.Integrated (fields fields_fast)
open InteractionLayerNext.Rows (pack execute)
open RowRecursionPrice (Input width delta retained)
open Direct.Explicit.Lane (dispatch dispatch_print)
variable {C D E F₀ T : ℕ → Cell} {L N s : ℕ}

theorem generated (ht : Printed T) (he : Printed E) :
    Printed (fun q => pipeline T E (Insertion.timestamp q)) := by sorry

theorem on_request (x : Input L M r s w) (T E : ℕ → Cell) (N : ℕ) :
    let z := pack N L M r s w
    let hm := (RowRecursionPrice.scale x).2.2.2
    let hn := (RowRecursionPrice.dimensions x).1.trans_le x.site
    let d := 2*delta L r
    let v := width M r w
    pipeline T E (Insertion.timestamp (pack (2^N) L M r s w)) =
      install hm (by unfold d; omega : retained L r+d≤2*M) v
        (execute T 0 z) (execute T 1 z) (Insertion.work E dispatch z) (Tail.printer T z) := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end
