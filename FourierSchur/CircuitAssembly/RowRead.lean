import FourierSchur.Uniformity.PositiveVariableMiddleTiny
import FourierSchur.RowOperations.RowRecursionSplitLength
import FourierSchur.PulseGeneration.MatrixOutside
import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.Interactions.LedgerChosen

-- Main Bundle Row Read
section

/-! # Tag actions on every saved tableau, including the unused suffix -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open SmallValid (bits)
open SchurCode (pack)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
variable {l a b w d z p i j r c : ℕ} {f g h e s : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x y : TensorBundle.Data l a} {u₀ : TensorBundle.RowWord l a}

open TensorCall (Key Header header)
open TensorPad (T tag)
open VariableBack (loc loc_fast)
open SchurFront (VariableInput)

variable [NeZero l]

theorem mbTag_val (ha : 2≤a) (t : T l a) (i : Fin l) :
    ((tag ha t).val i).val =
      if i.val < t.val.1.val then (TensorCall.major t.val i).1.val else a := by
  by_cases h : i.val < t.val.1.val
  · rw [TensorPad.tag_active ha t i h,if_pos h,Fin.val_castSucc,
      TensorCall.row_at ha t.val t.property i h,TensorCall.major,dif_pos h]
    rfl
  · rw [TensorPad.tag_unused ha t i (le_of_not_gt h),if_neg h,Fin.val_last]

theorem mbReadMajor (r : Key l) (i : Fin l) (h : AtBits v 0 (code (header r))) :
    Encodes v (bits l) (mbRowPort l i.val) (TensorCall.major r i).1.val := by
  have ht := (at_pair.mp (at_pair.mp h).2).1
  have hu := packed_at ht i
  exact (reads_word (fin_numbered (TensorCall.major r i).1)).mp hu.parts.1

theorem mbReadLen (r : Key l) (h : AtBits v 0 (code (header r))) :
    Encodes v (bits (l+1)) id r.1.val :=
  (reads_word (fin_numbered r.1)).mp (reads_seq (at_pair.mp h).1)

theorem mbTagCell_run (ha : 2≤a) (t : T l a) (i : Fin l) :
    ComputesBits (mbTagCell ha i) (code (header t.val)) (code ((tag ha t).val i)) := by
  intro v hx h
  dsimp only [mbTagCell,mbCellFee,mbCompare] at h
  obtain ⟨hp,h⟩ := concat_run h
  obtain ⟨hc,hm⟩ := concat_run h
  have hz := firstPair_run hp
  have hl : l+1 ≤ 2^bits (l+1) := Nat.le_pow_clog (by decide) _
  have he := compare_result hc (fixedWord_run hz i.val _) (mbReadLen t.val hx)
    ((Nat.lt_succ_of_lt i.isLt).trans_le hl) (t.val.1.isLt.trans_le hl)
  have ht := zeroHigh_nat ((TensorCall.major t.val i).1.isLt.trans_le
    (Nat.le_pow_clog (by decide : 1<2) l)) hz (mbReadMajor t.val i hx) (bits (a+1))
  have hu := move_result hm ht (fixedWord_run hz a _)
  apply (reads_word (fin_numbered _)).mpr
  rw [mbTag_val]
  change v (mbFlag l)=_ at he
  simp only [he,decide_eq_true_eq] at hu
  exact hu

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Encoder Cost
section

/-! # Total ancilla and gate accounting for the two-call encoder -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join ket zeros)
open SchurVariableSlice (Sorted W src dst)
open SchurFront (VariableInput)
open GateBounds hiding bits
open Tableaux (FourierLabel Perm Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open Control GridFlagAux ShuffleLift
open SmallValid (bits)
open SchurControl (carry)
open SchurVariable (R padKey)
open scoped Classical InnerProductSpace
variable {n m N w k t p q a b d i j z : ℕ} {v : ℕ → Bool} {δ : ℝ}
variable {X Y Z : ℕ → ℕ} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
open LabelConversion (digits)
open SchurPad (Digit raw full state)
open DecodeWiring (Slot)
variable {D E : ℕ → ℕ} {J U : ℕ → ℕ → ℕ} {rev : Bool} {P : Pairs n}
open SchurTrim (Label)
open SchurPadBack (amp padded reg plain)
open SchurPadLabel (extend)
variable {F : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {ε : ℝ}

open VariableBack (loc cell page span frontMap gridMap pathMap locPos pathPos spanPos
  frontMap_print gridMap_print pathMap_print loc_fast span_fast cell_fast
  frontMap_run gridMap_run pathMap_run)
open TensorCall (Key tableauState InputWidth Header fixedSrc fixedDst)
open SchurFront (variableSource)
open PulseRoutePlace (transport transport_ket)
open FourierSchur.Uniform (params)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}

theorem pvExchange_linear (hn : 2≤n) (d : ℕ) :
    pvTagWidth n + pvExchangeWidth n d + (pvExchange hn d).length ≤
      200*n*(digits n+bits d) := by
  let _ : NeZero n := ⟨by omega⟩
  have h := SchurRewrite.price n d
  change 192*(0+0)+3*(span n d+pvSavedWidth n d) ≤ 100*n*(digits n+bits d) at h
  have hg := codec_fee (pvSave hn d) (pvRestore hn d)
  change (pvExchange hn d).length ≤ 12*(0+0)+span n d+2*pvSavedWidth n d at hg
  rw [show 200*n*(digits n+bits d) = 2*(100*n*(digits n+bits d)) by ring]
  have hp := spanPos hn d
  unfold pvExchangeWidth pvSavedWidth at *
  omega

theorem pvExchange_absorb (hn : 2≤n) (d q : ℕ) :
    pvTagWidth n + pvExchangeWidth n d + (pvExchange hn d).length ≤ pvCost n d q := by
  have hd : bits d ≤ digits d := Nat.clog_mono_right _ (Nat.le_succ d)
  have hl : digits n + bits d ≤ (digits d+1)*(digits n+digits (6*q)+1)^5 := by
    have ht : digits n + bits d ≤ (digits d+1)*(digits n+digits (6*q)+1) := by
      nlinarith
    exact ht.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
  have hu := Nat.mul_le_mul (Nat.mul_le_mul_right n (by decide : 200≤327000000)) hl
  rw [← Nat.mul_assoc] at hu
  exact (pvExchange_linear hn d).trans (hu.trans (Nat.le_add_right ..))

theorem pvEncoderSpace_eq (hn : 2≤n) (hd : 2≤d) (B : pvParameter → ℕ) (q : ℕ) :
    pvEncoderSpace B (n,d,q) =
      pvProgramWidth B (n,d,q)+pvExchangeWidth n d+(pvTagWidth n+pvProgramWidth B (n,d,q)) := by
  simp only [pvEncoderSpace,pvEncoderWidth,max_eq_right hn,max_eq_right hd]

theorem pvEncoderProgram_cost (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) :
    pvEncoderSpace B (n,d,q)+pvEncoderExtra hn hd q ≤ 2*B (n,d,3*q)+3*pvCost n d q := by
  have h := pvWorkspace hn hd hq U
  have hu := pvExchange_absorb hn d q
  rw [pvEncoderSpace_eq hn hd,pvEncoderExtra]
  omega

theorem pvEncoderExtra_cost (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    pvEncoderExtra hn hd q ≤ 3*pvCost n d q := by
  have h := pvOutside_bound hn hd q
  have hu := pvExchange_absorb hn d q
  unfold pvEncoderExtra
  omega

end FourierSchur.SmallUniform

end
end

-- Main Bundle Tags
section

/-! # Uniformly printing the complete active and padding tag word -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open SmallValid (bits)
open SchurCode (pack)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
variable {l a b w d z p i j r c : ℕ} {f g h e s : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x y : TensorBundle.Data l a} {u₀ : TensorBundle.RowWord l a}

open TensorCall (Key Header header)
open TensorPad (T tag)
open VariableBack (loc loc_fast)
open SchurFront (VariableInput)

theorem mbCompare_fast (hf : Fast f) : Fast (fun i => mbCompare (f i)) :=
  nplus (fast_const 1) (nprod (fast_const 7) (bits_small.binary.comp hf))

theorem mbCellFee_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun i => mbCellFee (f i) (g i)) :=
  nplus (fast_const 2) (nplus (mbCompare_fast hf) (nprod (fast_const 4) (bits_small.binary.comp hg)))

theorem mbTagCell_print {i : ∀ q, Fin (f q)}
    (hf : Fast f) (hg : Fast g) (hi : Fast (fun q => (i q).val)) (ha : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => mbTagCell (ha q) (i q)) := by
  have hl := hf.comp TMPair.unpair.fst
  have hd := hg.comp TMPair.unpair.fst
  have hk := hi.comp TMPair.unpair.fst
  have hz := pvTagWidth_fast hl
  have hu := nplus hz (fast_const 2)
  have hb := nplus hu (mbCompare_fast hl)
  have hm := nplus hu (nprod (fast_const 7) (bits_small.binary.comp hl))
  refine ⟨mbCellFee_fast hf hg,?_,fun {_} hj => moved_fast hb hj⟩
  intro j hj
  exact concat_fast (fast_const 2) firstPair_fast (concat_fast (mbCompare_fast hl)
    (compare_fast hu (fixedWord_fast hz hk) (fun {_} ht => ht))
    (move_fast hb hm (zeroHigh_fast hz (index_fast.comp hl)
      (wordAt_fast (nplus (fast_const 0) (bits_small.binary.comp hl)) (loc_fast hl) hk))
      (fixedWord_fast hz hd))) hj

def mbTagStream (hl : 0<l) (ha : 2≤a) (j : ℕ) := mbTagCell ha (positiveClamp hl j)

def mbTags (hl : 0<l) (ha : 2≤a) : BinaryMap (pvTagWidth l) (digitLength l (a+1)) :=
  BinaryMap.tab (mbTagStream hl ha) (mbCellFee l a) (fun _ => le_rfl) hl

theorem mbTags_print (hf : Fast f) (hg : Fast g) (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbTags (hl i) (ha i)) := by
  have h₁ := hf.comp TMPair.unpair.fst
  have h₂ := hg.comp TMPair.unpair.fst
  exact BinaryPrinted.tab (D:=fun i => mbTagStream (hl i) (ha i)) (pvTagWidth_fast hf)
    (bits_small.binary.comp hg) (mbCellFee_fast hf hg) hf (fun _ _ => le_rfl) hl
    (mbTagCell_print (i:=fun q => positiveClamp (hl q.unpair.1) q.unpair.2)
      h₁ h₂ (min_binary TMPair.unpair.snd (nat_sub.comp (h₁.pair (fast_const 1))))
      (fun q => ha q.unpair.1))

theorem mbTags_run [NeZero l] (hl : 0<l) (ha : 2≤a) (t : T l a) :
    ComputesBits (mbTags hl ha) (code (header t.val)) (code (Packed.mk (tag ha t).val)) := by
  refine ComputesBits.tab (D:=mbTagStream hl ha) (Z:=fun i => code ((tag ha t).val i))
    (k:=mbCellFee l a) (fun _ => le_rfl) hl ?_
  intro i
  rw [mbTagStream,positiveClamp_eq]
  exact mbTagCell_run ha t i

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Figure
section

/-! # The Schur and inverse Schur stages of Figure 4 with a binary reciprocal tolerance -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join ket zeros)
open SchurVariableSlice (Sorted W src dst)
open SchurFront (VariableInput)
open GateBounds hiding bits
open Tableaux (FourierLabel Perm Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open Control GridFlagAux ShuffleLift
open SmallValid (bits)
open SchurControl (carry)
open SchurVariable (R padKey)
open scoped Classical InnerProductSpace
variable {n m N w k t p q a b d i j z : ℕ} {v : ℕ → Bool} {δ : ℝ}
variable {X Y Z : ℕ → ℕ} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
open LabelConversion (digits)
open SchurPad (Digit raw full state)
open DecodeWiring (Slot)
variable {D E : ℕ → ℕ} {J U : ℕ → ℕ → ℕ} {rev : Bool} {P : Pairs n}
open SchurTrim (Label)
open SchurPadBack (amp padded reg plain)
open SchurPadLabel (extend)
variable {F : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {ε : ℝ}

open FourierSchur.Uniform (params)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}

theorem pvFigure4_bypass :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧
      ∀ (B : pvParameter → ℕ) (U : ∀ x : pvParameter, Circuit (W x.1+B x)),
        Uniform params (fun x => W x.1+B x) U → pvOracle U →
        Uniform params (pvEncoderSpace B) (pvEncoderProgram U) ∧
        Uniform params (pvEncoderSpace B) (fun x => dagger (pvEncoderProgram U x)) ∧
        ∀ n d q : ℕ, ∀ (hn : 2≤n) (hd : 2≤d), 10≤q →
          pvSplit hn hd q (U (n,d,3*q)) (pvProgram U (n,d,q)) ∧
          pvEncodingAction hn hd (2*(1/(q:ℝ))) (pvEncoderProgram U (n,d,q)) ∧
          (pvEncoderProgram U (n,d,q)).length =
            2*(U (n,d,3*q)).length+pvEncoderExtra hn hd q ∧
          (dagger (pvEncoderProgram U (n,d,q))).length =
            2*(U (n,d,3*q)).length+pvEncoderExtra hn hd q ∧
          (pvEncoderExtra hn hd q:ℝ) ≤ K*(n:ℝ)*GateBounds.bits d*Real.log (2*(n:ℝ)*q)^s ∧
          (pvEncoderSpace B (n,d,q):ℝ) + pvEncoderExtra hn hd q ≤
            2*(B (n,d,3*q):ℝ)+K*n*GateBounds.bits d*Real.log (2*(n:ℝ)*q)^s := by
  obtain ⟨s,K,hK,h⟩ := pvCost_binary
  refine ⟨s,3*K,by positivity,fun B U hu ho => ?_⟩
  obtain ⟨hf,hg⟩ := pvEncoder_uniform hu
  refine ⟨hf,hg,fun n d q hn hd hq => ?_⟩
  have hc := pvEncoderProgram_length hn hd hq U
  have hb : ((3*pvCost n d q:ℕ):ℝ) ≤ 3*K*n*GateBounds.bits d*Real.log (2*(n:ℝ)*q)^s := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left (h n d q hn hd hq) (by norm_num : (0:ℝ) ≤ 3)).trans_eq
      (by ring)
  have hw := (Nat.cast_le (α:=ℝ)).mpr (pvEncoderProgram_cost hn hd hq U)
  rw [Nat.cast_add (pvEncoderSpace B (n,d,q)) _,Nat.cast_add (2*B (n,d,3*q)) _,
    Nat.cast_mul 2 (B (n,d,3*q)),Nat.cast_ofNat] at hw
  exact ⟨pvProgram_split hn hd hq U,pvEncoderProgram_action hn hd hq ho le_rfl,
    hc,(pvDagger_length _).trans hc,(Nat.cast_le.mpr (pvEncoderExtra_cost hn hd q)).trans hb,
    hw.trans (add_le_add_right hb _)⟩

end FourierSchur.SmallUniform

end
end

-- Main Bundle Attach
section

/-! # Reversible tag attachment with a retained length and header -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open SmallValid (bits)
open SchurCode (pack)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
variable {l a b w d z p i j r c : ℕ} {f g h e s : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x y : TensorBundle.Data l a} {u₀ : TensorBundle.RowWord l a}

open TensorCall (Key Header header)
open TensorPad (T tag)
open VariableBack (loc loc_fast)
open SchurFront (VariableInput)

theorem mbData_pos (hl : 0<l) (ha : 2≤a) : 0<digitLength l a :=
  Nat.mul_pos hl (mbLetter_pos ha)

theorem mbSource_pos (hl : 0<l) (a : ℕ) : 0<pvSourceSpan l a :=
  Nat.add_pos_left (mbTag_pos' hl) _

def mbAttach (hl : 0<l) (ha : 2≤a) : BinaryMap (pvEncodedWidth l a) (mbInWidth l a) :=
  let head := BinaryMap.fst (mbHead_pos hl) (pvSourceSpan l a)
  let state := BinaryMap.snd (pvTagWidth l) (mbSource_pos hl a)
  let data := (BinaryMap.snd (bits (l+1)) (mbData_pos hl ha)).comp state
  head.pair (data.pair ((mbTags hl ha).comp head))

def mbDetach (hl : 0<l) (ha : 2≤a) : BinaryMap (mbInWidth l a) (pvEncodedWidth l a) :=
  let head := BinaryMap.fst (mbHead_pos hl) (mbInput l a)
  let state := BinaryMap.snd (pvTagWidth l) (mbInput_pos hl ha)
  let data := (BinaryMap.fst (mbData_pos hl ha) (digitLength l (a+1))).comp state
  let len := (BinaryMap.fst (mbTag_pos' hl) (l*loc l + l*loc l)).comp head
  head.pair (len.pair data)

def mbStartWidth (l a : ℕ) :=
  pvEncodedWidth l a + mbInWidth l a + (0+(0+(0+mbCellFee l a*l))) + 0 + 3

def mbStart (hl : 0<l) (ha : 2≤a) : Circuit (mbStartWidth l a) :=
  codec (mbAttach hl ha) (mbDetach hl ha)

theorem mbStartIn (l a : ℕ) : pvEncodedWidth l a ≤ mbStartWidth l a := by
  unfold mbStartWidth
  omega

theorem mbStartOut (l a : ℕ) : mbInWidth l a ≤ mbStartWidth l a := by
  unfold mbStartWidth
  omega

variable [NeZero l]

def mbRaw (t : T l a) (y : TensorBundle.Data l a) : Bits (pvEncodedWidth l a) :=
  join (code (header t.val)) (join (code t.val.1) (code (Packed.mk y)))

def mbTagged (ha : 2≤a) (t : T l a) (y : TensorBundle.Data l a) : Bits (mbInWidth l a) :=
  join (code (header t.val)) (mbRow y (tag ha t).val)

theorem mbAttach_run (hl : 0<l) (ha : 2≤a) (t : T l a) (y : TensorBundle.Data l a) :
    ComputesBits (mbAttach hl ha) (mbRaw t y) (mbTagged ha t y) := by
  let z := join (code t.val.1) (code (Packed.mk y))
  have hx := ComputesBits.fst (mbHead_pos hl) (code (header t.val)) z
  have hy := ComputesBits.snd (mbSource_pos hl a) (code (header t.val)) z
  have hu := (ComputesBits.snd (mbData_pos hl ha) (code t.val.1) (code (Packed.mk y))).comp hy
  exact hx.pair (hu.pair ((mbTags_run hl ha t).comp hx))

theorem mbHead_length (hl : 0<l) (t : T l a) :
    ComputesBits (BinaryMap.fst (mbTag_pos' hl) (l*loc l+l*loc l)) (code (header t.val)) (code t.val.1) :=
  fun _ hx _ => (at_pair.mp hx).1

theorem mbDetach_run (hl : 0<l) (ha : 2≤a) (t : T l a) (y : TensorBundle.Data l a) :
    ComputesBits (mbDetach hl ha) (mbTagged ha t y) (mbRaw t y) := by
  let z := mbRow y (tag ha t).val
  have hx := ComputesBits.fst (mbHead_pos hl) (code (header t.val)) z
  have hy := ComputesBits.snd (mbInput_pos hl ha) (code (header t.val)) z
  have hu := (ComputesBits.fst (mbData_pos hl ha) (code (Packed.mk y))
    (code (Packed.mk (tag ha t).val))).comp hy
  exact hx.pair (((mbHead_length hl t).comp hx).pair hu)

def mbInitial [NeZero a] (ha : 2≤a) (x : VariableInput l a) : Space (mbInWidth l a) :=
  ∑ t : T l a, ∑ y, TensorPad.f x t y • ket (mbTagged ha t y)

end FourierSchur.SmallUniform

end
end

-- Main Tensor Frame
section

/-! Conjugation on clean physical registers, using the same two binary printers even when the widths depend on the supplied recursive calls. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open SchurFront (VariableInput)
open TensorCall (Input Sample controlled exactInput exactOutput)
open ShearGatesWords (Block)
open DigitalPulse.Edge.Binary (matrix result)
open scoped Classical ShearGatesPhysical
variable {m n N i j t l a p d k q : ℕ} {δ η ε : ℝ}
variable {f g h u b : ℕ → ℕ}

def frame (C : Circuit m) (T : Circuit n) : Circuit (m+n+m) :=
  pvTie (pvTie C T) (dagger C)

theorem frame_room (hi : i ≤ m) : i ≤ m+n+m :=
  hi.trans (Nat.le_add_left ..)

theorem frame_length (C : Circuit m) (T : Circuit n) :
    (frame C T).length = 2*C.length+T.length := by
  rw [frame,pvTie_length,pvTie_length,pvDagger_length]
  omega

theorem frame_uniform {C : ∀ q, Circuit (f q)} {T : ∀ q, Circuit (g q)}
    (hc : Uniform parameters f C) (ht : Uniform parameters g T) :
    Uniform parameters (fun q => f q+g q+f q) (fun q => frame (C q) (T q)) :=
  pvTie_print (pvTie_print hc ht) (TMAdjoint.uniform_dagger hc)

theorem reverse_error (C : Circuit m) {x y : Space m}
    (h : ‖run C x-y‖ ≤ δ) : ‖run (dagger C) y-x‖ ≤ δ := by
  rw [run_dagger,← (run C).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact h

theorem frame_run {C : Circuit m} {T : Circuit n} {x y : Space i} {r s : Space j}
    {hi : i ≤ m} {ho : j ≤ m} {ht : j ≤ n} (hfit : i ≤ m+n+m)
    (hx : ‖run C (ReachPad hi x) - ReachPad ho r‖ ≤ δ)
    (hy : ‖run C (ReachPad hi y) - ReachPad ho s‖ ≤ δ)
    (hm : ‖run T (ReachPad ht r) - ReachPad ht s‖ ≤ η) :
    ‖run (frame C T) (ReachPad hfit x) - ReachPad hfit y‖ ≤ 2*δ+η := by
  have h := pvTie_error (hi.trans (Nat.le_add_right ..)) (ht.trans (Nat.le_add_left ..)) hx hm
  exact (pvTie_error hfit hfit h (reverse_error C hy)).trans_eq (by ring)

theorem matrix_injective : Function.Injective (matrix (b:=a) (w:=p)) := by
  intro x y h
  rw [← DigitalPulse.Edge.Binary.Order.matrix_read,← DigitalPulse.Edge.Binary.Order.matrix_read] at h
  apply BitCircuit.Encoding.inj
  exact (DigitalPulse.Edge.Binary.Order.matrixOrder a p).surjective.injective_comp_right h

theorem result_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun z => result (f z) (g z)) :=
  EffectiveLibraryBinary.nat_mul.comp
    ((EffectiveLibraryBinary.nat_mul.comp ((fast_const 2).pair
      (EffectiveLibraryBinary.nat_mul.comp (hf.pair hf)))).pair hg)

theorem kept_error {C : Circuit m} {X : Type} {x : X → Space i} {y : X → Space j}
    {hi : i ≤ m} {ho : j ≤ m} (hδ : 0 ≤ δ)
    (hc : ∀ v, ‖run C (ReachPad hi (x v)) - ReachPad ho (y v)‖ ≤ δ)
    (z : Block a p → X) (μ : Block a p → ℂ) (hn : ∑ h, ‖μ h‖^2 = 1) :
    ‖run (SchurControl.carry (result a p) C)
      (ReachPad (Nat.add_le_add_left hi _) (controlled matrix (x ∘ z) μ)) -
      ReachPad (Nat.add_le_add_left ho _) (controlled matrix (y ∘ z) μ)‖ ≤ δ :=
  TensorCall.controlled_error _ matrix_injective C hi ho hδ _ _ μ hn fun h _ => hc (z h)

end FourierSchur.MainTensor

end
end

-- Small Uniform Chronology Positive Variable Middle Figure Tiny
section

/-! # In the bypass at capacity one the saved label is a copy of the length bit -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join ket zeros)
open SchurVariableSlice (Sorted W src dst)
open SchurFront (VariableInput)
open GateBounds hiding bits
open Tableaux (FourierLabel Perm Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open Control GridFlagAux ShuffleLift
open SmallValid (bits)
open SchurControl (carry)
open SchurVariable (R padKey)
open scoped Classical InnerProductSpace
variable {n m N w k t p q a b d i j z : ℕ} {v : ℕ → Bool} {δ : ℝ}
variable {X Y Z : ℕ → ℕ} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
open LabelConversion (digits)
open SchurPad (Digit raw full state)
open DecodeWiring (Slot)
variable {D E : ℕ → ℕ} {J U : ℕ → ℕ → ℕ} {rev : Bool} {P : Pairs n}
open SchurTrim (Label)
open SchurPadBack (amp padded reg plain)
open SchurPadLabel (extend)
variable {F : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {ε : ℝ}

open VariableBack (loc cell page span frontMap gridMap pathMap locPos pathPos spanPos
  frontMap_print gridMap_print pathMap_print loc_fast span_fast cell_fast
  frontMap_run gridMap_run pathMap_run)
open TensorCall (Key tableauState InputWidth Header fixedSrc fixedDst)
open SchurFront (variableSource)
open PulseRoutePlace (transport transport_ket)

theorem pvTiny_header (k : Fin 2) :
    code (TensorCall.tiny k) = code k := by
  change code ((TensorCall.tiny k).1,(TensorCall.tiny k).2) = _
  rw [pair_join]
  exact eq_of_heq (pvTiny_right _ _ (by decide)).2

theorem pvTiny_encoded (hd : 2≤d) (x : VariableInput 1 d) :
    pvEncoded hd x = ∑ k : Fin 2, ∑ y : Word k.val d, x.val k y •
      ket (join (code k) (pvWord (n:=1) hd k y)) := by
  rw [pvEncoded_eq,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : k.val ≤ 1 := Nat.le_of_lt_succ k.isLt
  rw [Fintype.sum_sigma,Finset.sum_eq_single (TensorCall.tinyShape k)]
  · rw [Finset.sum_eq_single (Bypass.rowTableau (TensorCall.tinyShape k))]
    · simp only [TensorCall.tiny_block]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← pvTiny_header k]
      rfl
    · intro P _ hP
      exact (hP (TensorCall.tiny_syt hk _ _)).elim
    · simp
  · intro s _ hs
    exact (hs (TensorCall.tiny_unique hk _ _)).elim
  · simp

theorem pvTiny_digit (hd : 2≤d) : 0<digitLength 1 d :=
  Nat.mul_pos (by decide) (Nat.clog_pos (by decide) hd)

def pvTinySave (hd : 2≤d) : BinaryMap (pvSourceSpan 1 d) (pvEncodedWidth 1 d) :=
  let F := BinaryMap.fst (by decide : 0<bits 2) (digitLength 1 d)
  F.pair (F.pair (BinaryMap.snd (bits 2) (pvTiny_digit hd)))

def pvTinyRestore (d : ℕ) : BinaryMap (pvEncodedWidth 1 d) (pvSourceSpan 1 d) :=
  BinaryMap.snd (bits 2) (Nat.add_pos_left (by decide : 0<bits 2) (digitLength 1 d))

theorem pvTinySave_run (hd : 2≤d) (k : Fin 2) (y : Word k.val d) :
    ComputesBits (pvTinySave hd) (pvWord (n:=1) hd k y)
      (join (code k) (pvWord (n:=1) hd k y)) := by
  let v := code (Packed.mk (SchurFront.zeroWord hd k y))
  have hh := ComputesBits.fst (by decide : 0<bits 2) (code k) v
  exact hh.pair (hh.pair (ComputesBits.snd (pvTiny_digit hd) _ _))

theorem pvTinyRestore_run (d : ℕ) (k : Fin 2) (y : Bits (pvSourceSpan 1 d)) :
    ComputesBits (pvTinyRestore d) (join (code k) y) y :=
  ComputesBits.snd _ _ _

theorem pvTinySave_print (hf : Fast f) (hd : ∀ i, 2≤f i) :
    WordPrinted (fun i => pvTinySave (hd i)) := by
  have hh := fast_const (α:=ℕ) (bits 2)
  have ht := digitLength_fast (fast_const 1) hf
  have hx := WordPrinted.fst hh ht (fun _ => by decide)
  exact hx.pair (hx.pair (WordPrinted.snd hh ht (fun i => pvTiny_digit (hd i))))

theorem pvTinyRestore_print (hf : Fast f) :
    WordPrinted (fun i => pvTinyRestore (f i)) := by
  have hh := fast_const (α:=ℕ) (bits 2)
  have ht := nplus hh (digitLength_fast (fast_const 1) hf)
  exact WordPrinted.snd hh ht (fun _ => Nat.add_pos_left (by decide : 0<bits 2) _)

end FourierSchur.SmallUniform

end
end

-- Main Bundle Start
section

/-! # Exact start of the two-shuffle encoder for every coherent capacity -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open SmallValid (bits)
open SchurCode (pack)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
variable {l a b w d z p i j r c : ℕ} {f g h e s : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x y : TensorBundle.Data l a} {u₀ : TensorBundle.RowWord l a}

open TensorCall (Key Header header)
open TensorPad (T tag)
open VariableBack (loc loc_fast)
open SchurFront (VariableInput)

variable [NeZero l]

theorem mbStart_cell (hl : 0<l) (ha : 2≤a) (t : T l a) (y : TensorBundle.Data l a) :
    run (mbStart hl ha) (basisPad _ (mbRaw t y)) = basisPad _ (mbTagged ha t y) := by
  rw [basisPad_eq (mbStartIn l a),basisPad_eq (mbStartOut l a)]
  exact codec_run (mbAttach_run hl ha t y) (mbDetach_run hl ha t y)

theorem mbStart_reach (hl : 0<l) (ha : 2≤a) (t : T l a) (y : TensorBundle.Data l a) :
    run (mbStart hl ha) (ReachPad (mbStartIn l a) (ket (mbRaw t y))) =
      ReachPad (mbStartOut l a) (ket (mbTagged ha t y)) :=
  codec_run (mbAttach_run hl ha t y) (mbDetach_run hl ha t y)

variable [NeZero a]

theorem mbExpansion (ha : 2≤a) (x : VariableInput l a) :
    pvEncoded ha x = ∑ t : T l a, ∑ y, TensorPad.f x t y • ket (mbRaw t y) := by
  rw [pvEncoded_eq]
  exact TensorPad.sum_pad x
    (fun r z u => u • ket (join (code (header r)) (pvWord ha r.1 z)))
    (fun t y u => u • ket (mbRaw t y))
    (fun _ _ => zero_smul _ _) (fun _ _ => zero_smul _ _) (fun _ _ _ => rfl)

theorem mbStart_run (hl : 0<l) (ha : 2≤a) (x : VariableInput l a) :
    run (mbStart hl ha) (ReachPad (mbStartIn l a) (pvEncoded ha x)) =
      ReachPad (mbStartOut l a) (mbInitial ha x) := by
  rw [mbExpansion,mbInitial]
  simp only [map_sum,map_smul,mbStart_reach]

theorem mbStart_reverse (hl : 0<l) (ha : 2≤a) (x : VariableInput l a) :
    run (dagger (mbStart hl ha)) (ReachPad (mbStartOut l a) (mbInitial ha x)) =
      ReachPad (mbStartIn l a) (pvEncoded ha x) := by
  rw [←mbStart_run hl ha x,run_dagger,LinearIsometryEquiv.symm_apply_apply]

end FourierSchur.SmallUniform

end
end

-- Main Tensor Assemble
section

/-! Three generated subcircuits in Figure 4. Both encoders are run in reverse to return every scratch register. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open SchurFront (VariableInput)
open TensorCall (Input Sample controlled exactInput exactOutput)
open ShearGatesWords (Block)
open DigitalPulse.Edge.Binary (matrix result)
open scoped Classical ShearGatesPhysical
variable {m n N i j t l a p d k q : ℕ} {δ η ε : ℝ}
variable {f g h u b : ℕ → ℕ}

abbrev span (a p m n N : ℕ) :=
  (result a p+m) + ((result a p+n)+N+(result a p+n)) + (result a p+m)

def assemble (a p : ℕ) (E : Circuit m) (D : Circuit n) (S : Circuit N) :
    Circuit (span a p m n N) :=
  frame (SchurControl.carry (result a p) E)
    (frame (SchurControl.carry (result a p) D) S)

theorem source_room (a p n N : ℕ) (hi : i ≤ m) :
    result a p + i ≤ span a p m n N :=
  frame_room (Nat.add_le_add_left hi _)

theorem bill (a p : ℕ) (E : Circuit m) (D : Circuit n) (S : Circuit N) :
    (assemble a p E D S).length = 2*E.length + 2*D.length + S.length := by
  rw [assemble,frame_length,frame_length,SchurControl.length,SchurControl.length]
  omega

theorem total (a p : ℕ) (E : Circuit m) (D : Circuit n) (S : Circuit N) :
    span a p m n N + (assemble a p E D S).length =
      4*result a p + 2*(m+E.length) + 2*(n+D.length) + (N+S.length) := by
  rw [bill]
  unfold span
  omega

theorem generated {E : ∀ z, Circuit (f z)} {D : ∀ z, Circuit (g z)} {S : ∀ z, Circuit (h z)}
    (ha : Fast u) (hp : Fast b) (hE : Uniform parameters f E)
    (hD : Uniform parameters g D) (hS : Uniform parameters h S) :
    let dims := fun z => span (u z) (b z) (f z) (g z) (h z)
    let gates := fun z => assemble (u z) (b z) (E z) (D z) (S z)
    Uniform parameters dims gates ∧ Uniform parameters dims (fun z => dagger (gates z)) := by
  have hw := result_fast ha hp
  have hy := frame_uniform (carry_uniform hE hw) (frame_uniform (carry_uniform hD hw) hS)
  exact ⟨hy,TMAdjoint.uniform_dagger hy⟩

theorem span_fast (ha : Fast u) (hp : Fast b) (he : Fast f) (hd : Fast g) (hs : Fast h) :
    Fast (fun z => span (u z) (b z) (f z) (g z) (h z)) := by
  have hw := result_fast ha hp
  have h₁ := nplus hw he
  have h₂ := nplus hw hd
  exact nplus (nplus h₁ (nplus (nplus h₂ hs) h₂)) h₁

variable {E : Circuit m} {D : Circuit n} {S : Circuit N}

theorem assemble_pair {X : Type} {x : X → Space i} {y : X → Space j} {z : X → Space k}
    {hi : i ≤ m} {ho : j ≤ m} {hd : j ≤ n} {hc : k ≤ n} {hs : result a p + k ≤ N}
    (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (he : ∀ v, ‖run E (ReachPad hi (x v)) - ReachPad ho (y v)‖ ≤ δ)
    (hp : ∀ v, ‖run D (ReachPad hd (y v)) - ReachPad hc (z v)‖ ≤ η)
    (src dst : Block a p → X) (μ : Block a p → ℂ) (hn : ∑ h, ‖μ h‖^2 = 1)
    (hm : ‖run S (ReachPad hs (controlled matrix (z ∘ src) μ)) -
        ReachPad hs (controlled matrix (z ∘ dst) μ)‖ ≤ ε) :
    ‖run (assemble a p E D S)
        (ReachPad (source_room a p n N hi) (controlled matrix (x ∘ src) μ)) -
        ReachPad (source_room a p n N hi) (controlled matrix (x ∘ dst) μ)‖ ≤ 2*δ+(2*η+ε) := by
  have h₁ := kept_error hδ he src μ hn
  have h₂ := kept_error hδ he dst μ hn
  have h₃ := kept_error hη hp src μ hn
  have h₄ := kept_error hη hp dst μ hn
  have hf := frame_room (n:=N) (Nat.add_le_add_left hd (result a p))
  exact frame_run (source_room _ _ _ _ hi) h₁ h₂ (frame_run hf h₃ h₄ hm)

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Rows
section

/-! Concatenate a positive number of rows. Recover the binary width from the first printed row, without a width oracle. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open SchurFront (VariableInput)
open TensorCall (Input Sample controlled exactInput exactOutput)
open ShearGatesWords (Block)
open DigitalPulse.Edge.Binary (matrix result)
open scoped Classical ShearGatesPhysical
variable {m n N i j t l a p d k q : ℕ} {δ η ε : ℝ}
variable {f g h u b : ℕ → ℕ}

namespace Segment
open Tableaux (Word)
open Matrix
open ShearGatesAccuracy (target)
open ShearGatesNumbers (decode)
open scoped Matrix.Norms.L2Operator
variable {o s r : ℕ}

open SmallEraseTM EffectiveLibraryTime Computability
open TMPlaceCore (cat fast_unsigned)
open Polynomial (X eval_X eval_add eval_mul eval_ofNat eval_one)
open SKInput (Slot description)
open EffectiveLibraryScan (poly_id)
open EffectiveLibraryLoop (unary unary_length)
variable {w : ℕ → ℕ}

theorem positive_rows (D : ∀ k, ℕ → Circuit (w k))
    {r : ℕ → ℕ} (hr : Fast r) (hl : ∀ k, r k ≤ (rows D r k).length)
    (hp : ∀ k, 0 < r k)
    (hh : Uniform parameters w (fun k => D k 0))
    (hD : Uniform parameters (fun z => w z.unpair.1) (indexed D)) :
    Uniform parameters w (rows D r) := by
  obtain ⟨S,hS,hu⟩ := SKInput.input (indexed D) hD
  let req := fun (q : ℕ × ℕ) j => description (S (Nat.pair q.1 j)) q.2
  let gen := fun q j => TMParse.rest (req q j)
  have ha := EffectiveLibraryInteger.tuple (f:=fun q : ℕ × ℕ => q.1) (g:=fun q => Ix.mk q.2)
    (binary_k (rows D r)) ((fast_id (α:=Ix × Ix)).snd.apply
      (u:=SmallEraseTM.input) (parse (rows D r)))
  have hk : Writes (charge parameters (rows D r)) (query parameters)
      (fun q => unary (r q.1)) := unary_budget (rows D r) hr hl
  have he : Writes (charge parameters (rows D r)) (query parameters)
      (fun q => (List.range (r q.1)).flatMap (gen q)) := by
    obtain ⟨P,hP⟩ := ha.output_bound
    obtain ⟨Q,hQ⟩ := hk.output_bound
    refine TMList.writes_flat_tabulate (k:=fun q => r q.1) (f:=gen) ha hk ?_
    let J := {t : (ℕ × ℕ) × ℕ // t.2 < r t.1.1}
    let a := fun t : J => ((t.val.1.1,Ix.mk t.val.1.2),Ix.mk t.val.2)
    let v := fun t : J => charge parameters (rows D r) t.val.1
    have hx : Writes v (fun t => code (a t)) (fun t => code (a t)) := by
      apply poly_id.apply (Q:=2*P+1+Q)
      intro t
      have hq := hQ t.val.1
      rw [unary_length] at hq
      change (EffectiveLibraryBits.pack (code (t.val.1.1,Ix.mk t.val.1.2))
        (unary t.val.2)).length ≤ _
      rw [TMList.pack_length,eval_add,eval_add,eval_mul,eval_ofNat,eval_one]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hP _)) _)
        ((unary_length t.val.2).le.trans (t.property.le.trans hq))
    have H := fast_id (α:=(ℕ × Ix) × Ix)
    have hi := (TMPair.pair.comp (H.fst.fst.pair (Small.of_fast H.snd).binary)).apply (u:=a) hx
    have hp := H.fst.snd.apply (u:=a) hx
    have hc : ∀ t : J, (indexed D (Nat.pair t.val.1.1 t.val.2)).length ≤ v t := by
      intro t
      have he := congrArg (fun u : ℕ × ℕ => (D u.1 u.2).length)
        (Nat.unpair_pair t.val.1.1 t.val.2)
      apply le_trans he.le
      unfold v EffectiveLibraryTime.charge
      exact (length_member (D t.val.1.1) (List.mem_range.mpr t.property)).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have hrow := TMRequestTable.row (params:=parameters) (C:=indexed D)
      (i:=fun t : J => Nat.pair t.val.1.1 t.val.2) (p:=fun t : J => t.val.1.2)
      S hu hi hp hc
    exact TMParse.rest_fast.apply (u:=fun t : J => req t.val.1 t.val.2) hrow
  have hs (q : ℕ × ℕ) (j : ℕ) : Stream q.2 (D q.1 j) (gen q j) := by
    have hstream (z : ℕ) : Stream q.2 (indexed D z) (TMParse.rest (description (S z) q.2)) := by
      rw [← hS z,description,TMParse.rest_unsigned]
      exact slot_stream (S z) q.2
    have hm (y : Tape) (u : ℕ × ℕ) (he : u = (q.1,j)) :
        Stream q.2 (D u.1 u.2) y → Stream q.2 (D q.1 j) y := by rw [he]; exact id
    exact hm _ _ (Nat.unpair_pair q.1 j) (hstream (Nat.pair q.1 j))
  obtain ⟨y,hy,hc⟩ := (uniform_iff parameters (fun k => D k 0)).mp hh
  have hu : Writes (charge parameters (rows D r)) (query parameters) y := by
    refine hy.reindex id Polynomial.X ?_
    intro t
    simp only [Polynomial.eval_X,id,charge]
    have hl : (D t.1 0).length ≤ (rows D r t.1).length :=
      length_member _ (List.mem_range.mpr (hp t.1))
    omega
  have ht := (fast_unsigned.comp TMParse.number_fast).apply (u:=y) hu
  apply (uniform_iff parameters (rows D r)).mpr
  refine ⟨_,ht.append he,?_⟩
  intro q
  obtain ⟨ts,h,he⟩ := stream_list (D q.1) (gen q) q.2 (hs q) (List.range (r q.1))
  obtain ⟨s,_,hs⟩ := hc q
  refine ⟨ts,h,?_⟩
  simp only [hs,TMParse.number_unsigned,he]
  rfl
end Segment

end FourierSchur.MainTensor

end
end

-- Small Uniform Chronology Positive Variable Middle Figure Base
section

/-! # A uniform exact bypass for the empty or singleton sector -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join ket zeros)
open SchurVariableSlice (Sorted W src dst)
open SchurFront (VariableInput)
open GateBounds hiding bits
open Tableaux (FourierLabel Perm Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open Control GridFlagAux ShuffleLift
open SmallValid (bits)
open SchurControl (carry)
open SchurVariable (R padKey)
open scoped Classical InnerProductSpace
variable {n m N w k t p q a b d i j z : ℕ} {v : ℕ → Bool} {δ : ℝ}
variable {X Y Z : ℕ → ℕ} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
open LabelConversion (digits)
open SchurPad (Digit raw full state)
open DecodeWiring (Slot)
variable {D E : ℕ → ℕ} {J U : ℕ → ℕ → ℕ} {rev : Bool} {P : Pairs n}
open SchurTrim (Label)
open SchurPadBack (amp padded reg plain)
open SchurPadLabel (extend)
variable {F : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {ε : ℝ}

open VariableBack (loc cell page span frontMap gridMap pathMap locPos pathPos spanPos
  frontMap_print gridMap_print pathMap_print loc_fast span_fast cell_fast
  frontMap_run gridMap_run pathMap_run)
open TensorCall (Key tableauState InputWidth Header fixedSrc fixedDst)
open SchurFront (variableSource)
open PulseRoutePlace (transport transport_ket)

abbrev pvTinyEncoderWidth (d : ℕ) := pvSourceSpan 1 d + pvEncodedWidth 1 d + 3

def pvTinyEncoder (hd : 2≤d) : Circuit (pvTinyEncoderWidth d) :=
  codec (pvTinySave hd) (pvTinyRestore d)

theorem pvTinyEncoderIn (d : ℕ) : pvSourceSpan 1 d ≤ pvTinyEncoderWidth d :=
  (Nat.le_add_right ..).trans (Nat.le_add_right ..)

theorem pvTinyEncoderOut (d : ℕ) : pvEncodedWidth 1 d ≤ pvTinyEncoderWidth d :=
  (Nat.le_add_left ..).trans (Nat.le_add_right ..)

theorem pvTinyEncoder_run (hd : 2≤d) (x : VariableInput 1 d) :
    run (pvTinyEncoder hd) (ReachPad (pvTinyEncoderIn d) (pvSource hd x)) =
      ReachPad (pvTinyEncoderOut d) (pvEncoded hd x) := by
  rw [pvTiny_encoded,pvSource]
  change _ = ReachPad (show width (Fin 2) + pvSourceSpan 1 d ≤ pvTinyEncoderWidth d
      from pvTinyEncoderOut d) (∑ k : Fin 2, ∑ y : Word k.val d, x.val k y •
      ket (join (code k) (pvWord (n:=1) hd k y)))
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => ?_
  exact congrArg ((x.val k y) • ·) (codec_run (pvTinySave_run hd k y) (pvTinyRestore_run d k _))

theorem pvTinyEncoder_reverse (hd : 2≤d) (x : VariableInput 1 d) :
    run (dagger (pvTinyEncoder hd)) (ReachPad (pvTinyEncoderOut d) (pvEncoded hd x)) =
      ReachPad (pvTinyEncoderIn d) (pvSource hd x) := by
  rw [run_dagger,← pvTinyEncoder_run,LinearIsometryEquiv.symm_apply_apply]

theorem pvTinyEncoder_cost (hd : 2≤d) :
    pvTinyEncoderWidth d + (pvTinyEncoder hd).length ≤ 16*GateBounds.bits d := by
  have hg := codec_fee (pvTinySave hd) (pvTinyRestore d)
  have hv : 0<bits d := Nat.clog_pos (by decide) hd
  let m := 1+1*bits d
  change (pvTinyEncoder hd).length ≤ 12*(0+0)+m+2*(1+m) at hg
  change m+(1+m)+3+(pvTinyEncoder hd).length ≤ 16*bits d
  unfold m at *
  omega

theorem pvTinyEncoder_print (hf : Fast f) (hd : ∀ i, 2≤f i) :
    Uniform parameters (fun i => pvTinyEncoderWidth (f i)) (fun i => pvTinyEncoder (hd i)) := by
  have hh := fast_const (α:=ℕ) (bits 2)
  have ht := nplus hh (digitLength_fast (fast_const 1) hf)
  exact codec_print ht (nplus hh ht) (pvTinySave_print hf hd).printed
    (pvTinyRestore_print hf).printed

open FourierSchur.Uniform (params)

theorem pvTinyEncoder_uniform :
    Uniform params (fun x => pvTinyEncoderWidth (max 2 x.2.1))
      (fun x => pvTinyEncoder (le_max_left 2 x.2.1)) ∧
    Uniform params (fun x => pvTinyEncoderWidth (max 2 x.2.1))
      (fun x => dagger (pvTinyEncoder (le_max_left 2 x.2.1))) := by
  suffices hu : Uniform params (fun x => pvTinyEncoderWidth (max 2 x.2.1))
      (fun x => pvTinyEncoder (le_max_left 2 x.2.1)) from ⟨hu,TMAdjoint.uniform_dagger hu⟩
  apply pvRepack
  exact pvTinyEncoder_print pvD_fast pvD_pos

end FourierSchur.SmallUniform

end
end

-- Main Bundle Start Print
section

/-! # Uniform tag attachment and its adjoint -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open SmallValid (bits)
open SchurCode (pack)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
variable {l a b w d z p i j r c : ℕ} {f g h e s : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x y : TensorBundle.Data l a} {u₀ : TensorBundle.RowWord l a}

open TensorCall (Key Header header)
open TensorPad (T tag)
open VariableBack (loc loc_fast)
open SchurFront (VariableInput)

theorem mbInWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun i => mbInWidth (f i) (g i)) :=
  nplus (pvTagWidth_fast hf) (mbInput_fast hf hg)

theorem mbEncodedWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun i => pvEncodedWidth (f i) (g i)) :=
  nplus (pvTagWidth_fast hf) (nplus (bits_small.binary.comp hf) (digitLength_fast hf hg))

theorem mbStartWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun i => mbStartWidth (f i) (g i)) :=
  nplus (nplus (nplus (nplus (mbEncodedWidth_fast hf hg) (mbInWidth_fast hf hg))
    (nplus (fast_const 0) (nplus (fast_const 0)
      (nplus (fast_const 0) (nprod (mbCellFee_fast hf hg) hf))))) (fast_const 0)) (fast_const 3)

theorem mbAttach_print (hf : Fast f) (hg : Fast g) (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbAttach (hl i) (ha i)) := by
  have ht := pvTagWidth_fast hf
  have hb := bits_small.binary.comp hf
  have hd := digitLength_fast hf hg
  have hw := mbEncodedWidth_fast hf hg
  have hu := BinaryPrinted.fst (fun i => mbHead_pos (hl i)) (fun i => pvSourceSpan (f i) (g i))
  have hv := BinaryPrinted.snd ht (fun i => mbSource_pos (hl i) (g i))
  have hy := (BinaryPrinted.snd hb (fun i => mbData_pos (hl i) (ha i))).comp hv hw (nplus hb hd)
  have hz := (mbTags_print hf hg hl ha).comp hu hw ht
  exact hu.pair (hy.pair hz hw hd) hw ht

theorem mbDetach_print (hf : Fast f) (hg : Fast g) (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbDetach (hl i) (ha i)) := by
  have ht := pvTagWidth_fast hf
  have hb := bits_small.binary.comp hf
  have hw := mbInWidth_fast hf hg
  have hu := BinaryPrinted.fst (fun i => mbHead_pos (hl i)) (fun i => mbInput (f i) (g i))
  have hv := BinaryPrinted.snd ht (fun i => mbInput_pos (hl i) (ha i))
  have hy := (BinaryPrinted.fst (fun i => mbData_pos (hl i) (ha i))
    (fun i => digitLength (f i) (g i+1))).comp hv hw (mbInput_fast hf hg)
  have hz := (BinaryPrinted.fst (fun i => mbTag_pos' (hl i))
    (fun i => f i*loc (f i)+f i*loc (f i))).comp hu hw ht
  exact hu.pair (hz.pair hy hw hb) hw ht

theorem mbStart_print (hf : Fast f) (hg : Fast g) (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    Uniform parameters (fun i => mbStartWidth (f i) (g i)) (fun i => mbStart (hl i) (ha i)) :=
  codec_print (mbEncodedWidth_fast hf hg) (mbInWidth_fast hf hg)
    (mbAttach_print hf hg hl ha) (mbDetach_print hf hg hl ha)

end FourierSchur.SmallUniform

end
end

-- Main Tensor Order
section

/-! Identification with the dyadic matrix and variable-length word. Only this interpretation uses the abstract indexing choices. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open SchurFront (VariableInput)
open TensorCall (Input Sample controlled exactInput exactOutput)
open ShearGatesWords (Block)
open DigitalPulse.Edge.Binary (matrix result)
open scoped Classical ShearGatesPhysical
variable {m n N i j t l a p d k q : ℕ} {δ η ε : ℝ}
variable {f g h u b : ℕ → ℕ}

open TensorCall (InputWidth states disintegrate)
open BitCircuit (width code)
open OriginalAlphabet.RowMove (combine)
open DigitalPulse.Edge.Binary.Order (matrixOrder matrix_read)
open SmallCycleControl (tagged)
open SchurFront (variableSource)
open PulseRoutePlace (transport)

abbrev port (l a p : ℕ) := result a p + pvSourceSpan l a

def layout (l a p : ℕ) :
    Fin (port l a p) ≃ Fin (width (Block a p) + InputWidth l a) :=
  combine (matrixOrder a p) (pvOrder l a)

def view (l a p : ℕ) := transport (layout l a p).symm

theorem view_tag (ha : 2 ≤ a) (H : Block a p) (x : VariableInput l a) :
    view l a p (tagged (code H) (variableSource ha x)) =
      tagged (matrix H) (pvSource ha x) := by
  rw [view,layout,OriginalAlphabet.RowMove.tagged_order,matrix_read,← pvSource_order]
  rfl

theorem view_ctrl (ha : 2 ≤ a) (x : Block a p → VariableInput l a) (μ : Block a p → ℂ) :
    view l a p (controlled code (variableSource ha ∘ x) μ) =
      controlled matrix (pvSource ha ∘ x) μ := by
  simp only [controlled,map_sum,map_smul,Function.comp_apply]
  exact Finset.sum_congr rfl fun H _ => congrArg (fun y => μ H • y) (view_tag ha H (x H))

variable [NeZero a]

theorem view_in (ha : 2 ≤ a) (x : Input l a p d) :
    view l a p (exactInput ha x) =
      let w := disintegrate (states x)
      controlled matrix (pvSource ha ∘ w.src) w.weight := by
  rw [← view_ctrl]
  exact congrArg (view l a p) (TensorCall.joint_input ha code (states x)).symm

theorem view_out (ha : 2 ≤ a) (x : Input l a p d) :
    view l a p (exactOutput ha x) =
      let w := disintegrate (states x)
      controlled matrix (pvSource ha ∘ w.dst) w.weight := by
  rw [← view_ctrl]
  exact congrArg (view l a p) (TensorCall.joint_output ha code (states x)).symm

end FourierSchur.MainTensor

end
end
