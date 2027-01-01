import Reference.Recursion.LatchActive

-- Recursive Compiler Latch Rest
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Empty labels have positive unit amplitude with the exact phase for all deformation parameters. -/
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

open HeckeEncoding (Z W half)
open Tableaux (Shape SSYT Word)
open CutWidthProjection (Inputs)
open AppendInsert (restrict)

def empty (M d w : ℕ) : Inputs M d w :=
  let s : Shape 0 := ⟨∅,rfl,fun _ _ _ hc => (Finset.notMem_empty _ hc).elim⟩
  let a := Classical.choice (YoungIrrep.nonempty_syt s)
  ⟨0,⟨⟨⟨s,by simp [s,Tableaux.height]⟩,a,a⟩,by simp [s,Tableaux.width]⟩⟩

theorem vacuum_weight (s : Shape 0) (u : Fin d → ℝ) : Z s u = 1 := by sorry

theorem empty_encode (a : HeckeEncoding.Labels 0 d) (x : AlphabetMask.Pair 0 d) (t : ℝ) :
    HeckeFactor.encode 0 d t x a = 1 := by sorry

def first (M r d h w : ℕ) : Source M r d h w :=
  AppendPort.weaken r d h (empty M (r+d) w)

theorem low_empty : (first M r d h w).1.val = 0 := by sorry

theorem high_empty : (restrict r d h (first M r d h w)).1.val = 0 := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Blank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Empty padded words and both length headers are all-zero bit strings. -/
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

open Tableaux (Word)
open CutWidthProjection (Inputs)
open BitCircuit (code)
open LabelConversion (Packed)
open RowRecursionLedger.Stage (Basis index weight Pairs)
open RowRecursionSplit (leftInput rightInput)
open RowRecursionPrint.Split (word)
open AppendInsert (key restrict)
open SchurFront (zeroWord)

theorem fin_blank (i : Fin n) (h : i.val=0) : code i = zeros _ := by sorry

theorem data_blank (x : Word M d) (h : ∀ j, (x j).val = 0) :
    code (Packed.mk x) = zeros _ := by sorry

theorem digits_blank (hd : 2≤d) (i : Fin (M+1)) (hi : i.val=0) (x : Word i.val d) :
    code (Packed.mk (zeroWord hd i x)) = zeros _ := by sorry

theorem marks_blank (i : RowRecursionSplit.Input M r d) (hi : i.1.val = 0) :
    word (RowRecursionSplit.retained i) = zeros _ := by sorry

theorem key_blank (a : AppendInsert.Key M) (ha : a.1.val=0) (b : Bool) :
    word (AppendInsert.record a b) = zeros _ := by sorry

theorem encoded_blank (hd : 2≤d) (i : Fin (M+1)) (hi : i.val=0)
    (x : AlphabetMask.Pair i.val d) :
    RowHalvingPrint.enc M hd ⟨i,x⟩ = zeros _ := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Shape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A valid empty path for the separator and the two zero row lengths. -/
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

open Tableaux (Word)
open CutWidthProjection (Inputs)
open BitCircuit (code)
open LabelConversion (Packed)
open RowRecursionLedger.Stage (Basis index weight Pairs)
open RowRecursionSplit (leftInput rightInput)
open RowRecursionPrint.Split (word)
open AppendInsert (key restrict)
open SchurFront (zeroWord)

def zeroPair (r d : ℕ) : AlphabetMask.Paired 0 r d :=
  let a : AlphabetMask.Mask 0 r 0 := ⟨Fin.elim0,
    ⟨fun {i} => Fin.elim0 i, fun j => Fin.elim0 j⟩⟩
  ⟨⟨0,a,a⟩,Fin.elim0,Fin.elim0⟩

def star (M r d h w : ℕ) : Basis M r d h w :=
  ⟨first M r d h w,by
    unfold Pairs
    rw [high_empty]
    exact zeroPair r d⟩

theorem len₀ : (index (star M r d h w)).2.1.val = 0 := by sorry

theorem key₀ : (index (star M r d h w)).1.1.val = 0 := by sorry

theorem field₀ : (RowRecursion.lengthField (index (star M r d h w))).val = 0 := by sorry

theorem letters_blank (hd : 2≤d) (z : RowRecursionSplit.Input M r d) (hz : z.1.val=0) :
    Stage.letters hd z = zeros _ := by sorry

theorem payload_blank (hd : 2≤d) (z : RowRecursionSplit.Input M r d)
    (hz : z.2.1.val=0) : Stage.payload hd z = zeros _ := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Cut
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both data buses and the complete length and position record on the vacuum. -/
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

open Tableaux (Word)
open CutWidthProjection (Inputs)
open BitCircuit (code)
open LabelConversion (Packed)
open RowRecursionLedger.Stage (Basis index weight Pairs)
open RowRecursionSplit (leftInput rightInput)
open RowRecursionPrint.Split (word)
open AppendInsert (key restrict)
open SchurFront (zeroWord)

theorem lower_blank (x : Source M r d h w) (hx : x.1.val=0) :
    Stage.lower x = zeros _ := by sorry

theorem tag_blank :
    Stage.labels (star M r d h w) = zeros _ := by sorry

theorem packed_blank (hd : 2≤d) :
    Stage.packed hd (star M r d h w) = zeros _ := by sorry

theorem raw_blank (hd : 2≤d) :
    Stage.raw hd (star M r d h w) = zeros _ := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Low
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact vacuum vector in both ordered registers. -/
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

open Tableaux (Word)
open CutWidthProjection (Inputs)
open BitCircuit (code)
open LabelConversion (Packed)
open RowRecursionLedger.Stage (Basis index weight Pairs)
open RowRecursionSplit (leftInput rightInput)
open RowRecursionPrint.Split (word)
open AppendInsert (key restrict)
open SchurFront (zeroWord)

theorem one_empty {k : ℕ} (hk : k=0) (a : HeckeEncoding.Labels k d)
    (x : AlphabetMask.Pair k d) (t : ℝ) :
    HeckeFactor.encode k d t x a = 1 := by sorry

theorem column_zero (hd : 2≤d) (t : ℝ) (q : Inputs M d w) (he : q.1.val = 0) :
    RecursiveCompiler.column hd t q = ket (zeros _) := by sorry

def point (M r d h w : ℕ) : Words (Source M r d h w) :=
  EuclideanSpace.single (first M r d h w) 1

theorem point_norm : ‖point M r d h w‖ = 1 := by sorry

theorem point_entry (hd : 2≤d) (t : ℝ) :
    entry hd t (point M r d h w) = ket (zeros _) := by sorry

theorem point_exit (hc : 2≤d+h) (t : ℝ) :
    Tail.enlarged hc t (point M r d h w) = ket (zeros _) := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Tags
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A concrete unit vector simultaneously realizes the reference registers of both ends. -/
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

open CutLaw (act)
open AppendInsert (upperWords)

theorem same_norm {x y : Space n} (a : x = y) : ‖x-y‖ ≤ 0 := by sorry

theorem point_split (hm : 1≤M) (hd : 2≤d) (hn : r+d≤2*M) (t : ℝ) :
    Maps (separator hm hn) (entry hd t (point M r d h w))
      (ket (zeros (Resize.size (Stage.header M) M d))) 0 := by sorry

theorem installed (hm : 1≤M) (hd : 2≤d) (hn : r+d≤2*M) (hc : 2≤d+h) (ht : 0<t)
    (he : 0≤ε) (v : ℕ) (c f m g : Cell)
    (ha : PortAction c.2 (InteractionLayerNext.Order.column (M:=M) (w:=w) (show 1≤r+d by omega) 1)
      (InteractionLayerNext.Order.column (show 1≤r+d by omega) t) ε)
    (hb : PortAction f.2 (InteractionLayerNext.Order.column (M:=M) (w:=v) (show 1≤d by omega) t)
      (InteractionLayerNext.Order.column (show 1≤d by omega) 1) ε)
    (hp : ∀ ψ : Words (Source M r d h w),
      ‖act (upperWords M w r d h t) ψ - projected t v ψ‖ ≤ ε*‖ψ‖)
    (hr : ∀ ψ : Words (Source M r d h w), Maps (chain m g) (narrow hd 1 t v ψ)
      (Tail.enlarged hc 1 ψ) (5*ε*‖ψ‖)) :
    ∀ ψ : Words (Source M r d h w), Maps (install hm hn v c f m g)
      (entry hd 1 ψ) (Tail.enlarged hc 1 ψ) (15*ε*‖ψ‖) := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Split
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Verify both directions on the actual printed circuit and charge its full size. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model
open Direct (Enc)
open RowRecursionPrice (Input width retained delta tolerance)
open InteractionLayerNext (chain)
open InteractionLayerNext.Rows (pack execute)
open RowCut (Words)
open AppendInsert (upperWords)
open CutLaw (act)
open TransformReduction (Machine)
open Insertion (link apply_link undo)
variable {L M u s w N : ℕ} {A B : ℝ} {T : Machine}

def receipt (x : Input L M u s w) (T : Machine) (N : ℕ) (A : ℝ) (E F p : Cell) : Prop :=
  let r := retained L u
  let d := 2*delta L u
  let v := width M u w
  let hd : 2≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega)
  let hc : 2≤d+(s-u) := by omega
  let z := pack N L M u s w
  amount p ≤ 9*(3*AppendRoute.fee M+amount E+amount F+Calls.price T 0 z+
        Calls.price T 1 z+Calls.price T 2 z+Calls.price T 3 z)+
      12*RowRecursionPrint.count (RowRecursionPrint.bits M)+55 ∧
    amount (undo p) = amount p ∧
    ∀ ψ : Words (RecursiveCompiler.Labels L M u s w),
      let err := Real.exp (-A*L)*‖ψ‖
      Maps p (entry hd 1 ψ) (Tail.enlarged hc 1 ψ) err ∧
      Maps (undo p) (Tail.enlarged hc 1 ψ) (entry hd 1 ψ) err

theorem prove (x : Input L M u s w) (hM : (M:ℝ) ≤ Real.exp (B*L))
    (h₇ : 7≤(L:ℝ)) (hA : 840+5*B+(A+1)≤(L:ℝ))
    (hf : Calls.Family x T N (tolerance A L)) (E F : Cell) :
    let d := 2*delta L u
    let v := width M u w
    let hd : 2≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega)
    Enc E (RowRecursionChild.cap M (d+(s-u)) v) (d+(s-u)) v (by omega) (tolerance A L) →
    Enc F (d*v) d v (by omega) (tolerance A L) →
    let hm := (RowRecursionPrice.scale x).2.2.2
    let hv := (RowRecursionPrice.width_ok x).1
    let hn := (RowRecursionPrice.dimensions x).1.trans_le x.site
    let z := pack N L M u s w
    let m := link hm (retained L u) d (s-u) v (le_min hm (Nat.mul_pos (by omega) hv))
      (Nat.mul_pos (by omega) hv) E F
    receipt x T N A E F (install hm (by unfold d;omega : retained L u+d≤2*M)
      v (execute T 0 z) (execute T 1 z) m (Tail.printer T z)) := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end
