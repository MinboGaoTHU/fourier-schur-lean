import FourierSchur.Recursion.LatchActive

-- Recursive Compiler Latch Rest
section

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

theorem vacuum_weight (s : Shape 0) (u : Fin d → ℝ) : Z s u = 1 := by
  letI : IsEmpty (Tableaux.Cell s) := ⟨fun i => Fin.elim0 i.val.1⟩
  let a : SSYT s d := ⟨isEmptyElim,fun {x} => isEmptyElim x,fun x => isEmptyElim x⟩
  have h (b : SSYT s d) : b = a := Subtype.ext (funext fun i => isEmptyElim i)
  unfold Z
  rw [Finset.sum_eq_single a]
  · simp
  · exact fun b _ hb => (hb (h b)).elim
  · simp

theorem empty_encode (a : HeckeEncoding.Labels 0 d) (x : AlphabetMask.Pair 0 d) (t : ℝ) :
    HeckeFactor.encode 0 d t x a = 1 := by
  have e : x.1 = x.2 := Subsingleton.elim _ _
  simp only [HeckeFactor.encode,W,Matrix.of_apply,InteractionLayerLength.empty_unit,map_one,
    Hecke.vec,Hecke.weighted,vacuum_weight,Real.sqrt_one,Complex.ofReal_one,inv_one,
    one_smul,Matrix.one_mul,half,HeckeTensor.D]
  rw [e,Matrix.diagonal_apply_eq]
  simp [Hecke.weight]

def first (M r d h w : ℕ) : Source M r d h w :=
  AppendPort.weaken r d h (empty M (r+d) w)

theorem low_empty : (first M r d h w).1.val = 0 := rfl
theorem high_empty : (restrict r d h (first M r d h w)).1.val = 0 := by
  rw [first,RowHalving.restrict_weaken]
  rfl

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Blank
section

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

theorem fin_blank (i : Fin n) (h : i.val=0) : code i = zeros _ := by
  funext j
  rw [LabelConversion.code_fin]
  simp [SchurCode.binary,h,zeros]

theorem data_blank (x : Word M d) (h : ∀ j, (x j).val = 0) :
    code (Packed.mk x) = zeros _ := by
  funext j
  obtain ⟨⟨i,b⟩,rfl⟩ := (finProdFinEquiv : Fin M × Fin (BitCircuit.width (Fin d)) ≃
    Fin (M*BitCircuit.width (Fin d))).surjective j
  exact (SchurCode.pack_bit (fun i => code (x i)) i b).trans (congrFun (fin_blank _ (h i)) b)

theorem digits_blank (hd : 2≤d) (i : Fin (M+1)) (hi : i.val=0) (x : Word i.val d) :
    code (Packed.mk (zeroWord hd i x)) = zeros _ := by
  apply data_blank
  intro j
  rw [zeroWord,dif_neg (by omega)]

theorem marks_blank (i : RowRecursionSplit.Input M r d) (hi : i.1.val = 0) :
    word (RowRecursionSplit.retained i) = zeros _ := by
  apply data_blank
  intro j
  rw [RowRecursionSplit.retained,RowRecursionSplit.marks,dif_neg (by omega)]
  rfl

theorem key_blank (a : AppendInsert.Key M) (ha : a.1.val=0) (b : Bool) :
    word (AppendInsert.record a b) = zeros _ := by
  apply data_blank
  intro j
  rw [AppendInsert.record,dif_neg (by omega)]
  rfl

theorem encoded_blank (hd : 2≤d) (i : Fin (M+1)) (hi : i.val=0)
    (x : AlphabetMask.Pair i.val d) :
    RowHalvingPrint.enc M hd ⟨i,x⟩ = zeros _ := by
  change code (RowHalvingPrint.packed (HalfRoute.data hd ⟨i,x⟩)) = _
  simp only [RowHalvingPrint.packed,RowHalvingPrint.packedSide,HalfRoute.data,
    HodgeLift.code_prod,fin_blank i hi,digits_blank hd i hi,join_zero]
  exact join_zero _ _

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Shape
section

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

theorem len₀ : (index (star M r d h w)).2.1.val = 0 := high_empty
theorem key₀ : (index (star M r d h w)).1.1.val = 0 := rfl

theorem field₀ : (RowRecursion.lengthField (index (star M r d h w))).val = 0 := by
  let i := index (star M r d h w)
  change i.2.2.1.1.val = 0
  have e : i.2.1.val = 0 := len₀
  have := i.2.2.1.1.isLt
  omega

theorem letters_blank (hd : 2≤d) (z : RowRecursionSplit.Input M r d) (hz : z.1.val=0) :
    Stage.letters hd z = zeros _ :=
  digits_blank (hd.trans (Nat.le_add_left _ _)) z.1 hz (RowRecursionSplit.first z)

theorem payload_blank (hd : 2≤d) (z : RowRecursionSplit.Input M r d)
    (hz : z.2.1.val=0) : Stage.payload hd z = zeros _ :=
  digits_blank hd (RowRecursionSplit.residualLength z) hz z.2.2.2

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Cut
section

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
    Stage.lower x = zeros _ := by
  have t := fun b => key_blank (key (r+d) x) hx b
  unfold Stage.lower
  erw [t,t,fin_blank _ hx,join_zero,join_zero]
  rfl

theorem tag_blank :
    Stage.labels (star M r d h w) = zeros _ := by
  let j := star M r d h w
  let i := index j
  have l := marks_blank (leftInput i) (show i.2.1.val=0 from len₀)
  have u := marks_blank (rightInput i) (show i.2.1.val=0 from len₀)
  change join (join (Stage.lower j.1) (code i.2.1)) _ = _
  have q : j.1.1.val = 0 := rfl
  rw [lower_blank j.1 q,fin_blank i.2.1 len₀,l,u,join_zero,join_zero,join_zero]
  rfl

theorem packed_blank (hd : 2≤d) :
    Stage.packed hd (star M r d h w) = zeros _ := by
  let j := star M r d h w
  let i := index j
  have l := letters_blank hd (leftInput i) (show i.2.1.val=0 from len₀)
  have u := letters_blank hd (rightInput i) (show i.2.1.val=0 from len₀)
  have b : Stage.pair j = zeros _ := by
    have t := fun s => key_blank (key (r+d) j.1) (show j.1.1.val=0 from rfl) s
    rw [Stage.pair,t,t,join_zero]
    rfl
  change Load.flat (Stage.pair j) (code i.2.1) (Stage.letters hd (leftInput i))
    (Stage.letters hd (rightInput i)) = _
  rw [b,fin_blank i.2.1 len₀,l,u,Load.flat,join_zero,join_zero,join_zero]
  rfl

theorem raw_blank (hd : 2≤d) :
    Stage.raw hd (star M r d h w) = zeros _ := by
  let i := index (star M r d h w)
  have a : i.2.2.1.1.val=0 := field₀ (M:=M) (r:=r) (d:=d) (h:=h) (w:=w)
  have l := payload_blank hd (leftInput i) a
  have u := payload_blank hd (rightInput i) a
  rw [Stage.raw,tag_blank,l,u,Guard.raw,RowRecursionPrint.Heads.pair,
    RowRecursionPrint.Heads.header,field₀]
  have b : (fun j : Fin (RowRecursionPrint.bits M) => Nat.testBit 0 j.val) = zeros _ := by
    funext j; simp [zeros]
  erw [b,join_zero,join_zero,join_zero]
  rfl

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Low
section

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
    HeckeFactor.encode k d t x a = 1 := by
  subst k
  exact empty_encode a x t

theorem column_zero (hd : 2≤d) (t : ℝ) (q : Inputs M d w) (he : q.1.val = 0) :
    RecursiveCompiler.column hd t q = ket (zeros _) := by
  have e : ∀ k : ℕ, k=0 → ∃ a : AlphabetMask.Pair k d, ∀ b, b = a := by
    rintro _ rfl
    exact ⟨(Fin.elim0,Fin.elim0),fun _ => Subsingleton.elim _ _⟩
  obtain ⟨a,ha⟩ := e q.1.val he
  unfold RecursiveCompiler.column
  rw [Finset.sum_eq_single a]
  · rw [one_empty he,one_smul,encoded_blank hd q.1 he]
  · exact fun b _ hb => (hb (ha b)).elim
  · simp

def point (M r d h w : ℕ) : Words (Source M r d h w) :=
  EuclideanSpace.single (first M r d h w) 1

theorem point_norm : ‖point M r d h w‖ = 1 := by
  simp [point]

theorem point_entry (hd : 2≤d) (t : ℝ) :
    entry hd t (point M r d h w) = ket (zeros _) := by
  let a := first M r d h w
  have e : ∀ x, point M r d h w x = if x = a then 1 else 0 := by
    intro x
    simp [point,a]
  unfold entry
  erw [Finset.sum_eq_single a]
  · erw [e,if_pos rfl,one_smul,column_zero _ _ _ high_empty,RectShift.front_ket]
    have t : recordBits (key (r+d) a) = zeros _ := lower_zero r d h _
    erw [t,join_zero]
    rfl
  · intro b _ hb
    rw [e,if_neg hb,zero_smul]
    rfl
  · simp

theorem point_exit (hc : 2≤d+h) (t : ℝ) :
    Tail.enlarged hc t (point M r d h w) = ket (zeros _) := by
  let a := first M r d h w
  have e : ∀ x, point M r d h w x = if x = a then 1 else 0 := by
    intro x
    simp [point,a]
  unfold Tail.enlarged
  rw [Finset.sum_eq_single a]
  · rw [e,if_pos rfl,one_smul]
    exact column_zero _ _ _ rfl
  · intro b _ hb
    rw [e,if_neg hb,zero_smul]
  · simp

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Tags
section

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

theorem same_norm {x y : Space n} (a : x = y) : ‖x-y‖ ≤ 0 := by
  rw [a,sub_self,norm_zero]

theorem point_split (hm : 1≤M) (hd : 2≤d) (hn : r+d≤2*M) (t : ℝ) :
    Maps (separator hm hn) (entry hd t (point M r d h w))
      (ket (zeros (Resize.size (Stage.header M) M d))) 0 := by
  rw [point_entry]
  have a := Stage.separate_run hm hd hn (star M r d h w)
  rw [packed_blank,raw_blank] at a
  refine ⟨Stage.sepIn M r d,Stage.sepOut M r d,?_⟩
  apply same_norm
  exact a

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
      (entry hd 1 ψ) (Tail.enlarged hc 1 ψ) (15*ε*‖ψ‖) :=
  stages hm hd hn ht he v c f m g ha hb hp (Tail.enlarged hc 1) hr
    (point M r d h w) point_norm (point_split hm hd hn t) (point_exit hc 1)

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Split
section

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
      v (execute T 0 z) (execute T 1 z) m (Tail.printer T z)) := by
  intro d v hd hE hF
  let r := retained L u
  let hm := (RowRecursionPrice.scale x).2.2.2
  have hv : 1≤v := (RowRecursionPrice.width_ok x).1
  have hs : r+(d+(s-u)) ≤ 2*M := (RowRecursionPrice.dimensions x).2.2.1.trans_le
    (x.upper.trans (Nat.mul_le_mul_left 2 x.site))
  have hn : r+d≤2*M := by omega
  have hc : 2≤d+(s-u) := by omega
  have hb : d*v ≤ M := (RowRecursionPrice.boundary_ok x).2.2
  have hΔ := (RowRecursionPrice.cut_ok x).2.1
  have h₁ : 1≤(L:ℝ) := by linarith
  have he : 0≤tolerance A L := (Real.exp_pos _).le
  let θ := AppendInsert.parameter L (delta L u)
  have hθ : 1<θ := AppendInsert.parameter_gt h₁ hΔ
  let z := pack N L M u s w
  let m := link hm r d (s-u) v (le_min hm (Nat.mul_pos (by omega) hv))
    (Nat.mul_pos (by omega) hv) E F
  obtain ⟨c,f,j,k⟩ := hf
  have last := Tail.two_calls x T N hM hA he ⟨j,k⟩
  have hp (ψ : Words (RecursiveCompiler.Labels L M u s w)) :
      ‖act (upperWords M w r d (s-u) θ) ψ - projected θ v ψ‖ ≤ tolerance A L*‖ψ‖ := by
    obtain ⟨_,_,hu,hcut,_⟩ := RowRecursionPrice.cut_ok x
    have q := error (r:=retained L u) h₁ hM hA hΔ (by omega) hs ψ
    dsimp only at q
    rw [show CutWidth.cutoff M (retained L u+2*delta L u) w = width M u w by rw [hcut]; rfl,
      neg_mul] at q
    exact q
  have hr (ψ : Words (RecursiveCompiler.Labels L M u s w)) :
      Maps (chain m (Tail.printer T z)) (narrow hd 1 θ v ψ)
        (Tail.enlarged hc 1 ψ) ((5*tolerance A L)*‖ψ‖) := by
    have a := apply_link hm hs hd hc (le_min hm (Nat.mul_pos (by omega) hv))
      (Nat.mul_pos (by omega) hv) he he hθ hE hF he (p:=execute T 2 z) j ψ
    exact (a.seq (last ψ).2).weaken (by unfold tolerance; rw [neg_mul]; exact le_of_eq (by ring))
  have hok := installed hm hd hn hc (zero_lt_one.trans hθ) he v
    (execute T 0 z) (execute T 1 z) m (Tail.printer T z) c f hp hr
  refine ⟨?_,Insertion.undo_amount _,?_⟩
  · refine (install_cost hm hn hb (execute T 0 z) (execute T 1 z) m (Tail.printer T z)).trans ?_
    have h₁ : amount m ≤ amount E+amount F+AppendRoute.fee M :=
      Insertion.link_bill hm (by omega) _ _ hb r E F
    have h₂ : amount (Tail.printer T z) ≤ AppendRoute.fee M+Calls.price T 2 z+Calls.price T 3 z :=
      (last 0).1
    change _ ≤ 9*(3*AppendRoute.fee M+amount E+amount F+amount (execute T 0 z)+
      amount (execute T 1 z)+Calls.price T 2 z+Calls.price T 3 z)+12*RowRecursionPrint.count (RowRecursionPrint.bits M)+55
    omega
  · intro ψ
    have a := (hok ψ).weaken (mul_le_mul_of_nonneg_right (less h₇) (norm_nonneg ψ))
    exact ⟨a,a.reverse⟩

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end
