import Reference.Uniformity.PositiveVariableMiddleTiny
import Reference.RowOperations.RowRecursionSplitLength
import Reference.PulseGeneration.MatrixOutside
import Reference.QueryCircuits.QueryKeyCost
import Reference.Interactions.LedgerChosen

-- Main Bundle Row Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      if i.val < t.val.1.val then (TensorCall.major t.val i).1.val else a := by sorry

theorem mbReadMajor (r : Key l) (i : Fin l) (h : AtBits v 0 (code (header r))) :
    Encodes v (bits l) (mbRowPort l i.val) (TensorCall.major r i).1.val := by sorry

theorem mbReadLen (r : Key l) (h : AtBits v 0 (code (header r))) :
    Encodes v (bits (l+1)) id r.1.val := by sorry

theorem mbTagCell_run (ha : 2≤a) (t : T l a) (i : Fin l) :
    ComputesBits (mbTagCell ha i) (code (header t.val)) (code ((tag ha t).val i)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Encoder Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      200*n*(digits n+bits d) := by sorry

theorem pvExchange_absorb (hn : 2≤n) (d q : ℕ) :
    pvTagWidth n + pvExchangeWidth n d + (pvExchange hn d).length ≤ pvCost n d q := by sorry

theorem pvEncoderSpace_eq (hn : 2≤n) (hd : 2≤d) (B : pvParameter → ℕ) (q : ℕ) :
    pvEncoderSpace B (n,d,q) =
      pvProgramWidth B (n,d,q)+pvExchangeWidth n d+(pvTagWidth n+pvProgramWidth B (n,d,q)) := by sorry

theorem pvEncoderProgram_cost (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) :
    pvEncoderSpace B (n,d,q)+pvEncoderExtra hn hd q ≤ 2*B (n,d,3*q)+3*pvCost n d q := by sorry

theorem pvEncoderExtra_cost (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    pvEncoderExtra hn hd q ≤ 3*pvCost n d q := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Tags
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem mbCompare_fast (hf : Fast f) : Fast (fun i => mbCompare (f i)) := by sorry

theorem mbCellFee_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun i => mbCellFee (f i) (g i)) := by sorry

theorem mbTagCell_print {i : ∀ q, Fin (f q)}
    (hf : Fast f) (hg : Fast g) (hi : Fast (fun q => (i q).val)) (ha : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => mbTagCell (ha q) (i q)) := by sorry

def mbTagStream (hl : 0<l) (ha : 2≤a) (j : ℕ) := mbTagCell ha (positiveClamp hl j)

def mbTags (hl : 0<l) (ha : 2≤a) : BinaryMap (pvTagWidth l) (digitLength l (a+1)) :=
  BinaryMap.tab (mbTagStream hl ha) (mbCellFee l a) (fun _ => le_rfl) hl

theorem mbTags_print (hf : Fast f) (hg : Fast g) (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbTags (hl i) (ha i)) := by sorry

theorem mbTags_run [NeZero l] (hl : 0<l) (ha : 2≤a) (t : T l a) :
    ComputesBits (mbTags hl ha) (code (header t.val)) (code (Packed.mk (tag ha t).val)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Figure
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
            2*(B (n,d,3*q):ℝ)+K*n*GateBounds.bits d*Real.log (2*(n:ℝ)*q)^s := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Attach
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem mbData_pos (hl : 0<l) (ha : 2≤a) : 0<digitLength l a := by sorry

theorem mbSource_pos (hl : 0<l) (a : ℕ) : 0<pvSourceSpan l a := by sorry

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

theorem mbStartIn (l a : ℕ) : pvEncodedWidth l a ≤ mbStartWidth l a := by sorry

theorem mbStartOut (l a : ℕ) : mbInWidth l a ≤ mbStartWidth l a := by sorry

variable [NeZero l]

def mbRaw (t : T l a) (y : TensorBundle.Data l a) : Bits (pvEncodedWidth l a) :=
  join (code (header t.val)) (join (code t.val.1) (code (Packed.mk y)))

def mbTagged (ha : 2≤a) (t : T l a) (y : TensorBundle.Data l a) : Bits (mbInWidth l a) :=
  join (code (header t.val)) (mbRow y (tag ha t).val)

theorem mbAttach_run (hl : 0<l) (ha : 2≤a) (t : T l a) (y : TensorBundle.Data l a) :
    ComputesBits (mbAttach hl ha) (mbRaw t y) (mbTagged ha t y) := by sorry

theorem mbHead_length (hl : 0<l) (t : T l a) :
    ComputesBits (BinaryMap.fst (mbTag_pos' hl) (l*loc l+l*loc l)) (code (header t.val)) (code t.val.1) := by sorry

theorem mbDetach_run (hl : 0<l) (ha : 2≤a) (t : T l a) (y : TensorBundle.Data l a) :
    ComputesBits (mbDetach hl ha) (mbTagged ha t y) (mbRaw t y) := by sorry

def mbInitial [NeZero a] (ha : 2≤a) (x : VariableInput l a) : Space (mbInWidth l a) :=
  ∑ t : T l a, ∑ y, TensorPad.f x t y • ket (mbTagged ha t y)

end FourierSchur.SmallUniform

end
end

-- Main Tensor Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem frame_room (hi : i ≤ m) : i ≤ m+n+m := by sorry

theorem frame_length (C : Circuit m) (T : Circuit n) :
    (frame C T).length = 2*C.length+T.length := by sorry

theorem frame_uniform {C : ∀ q, Circuit (f q)} {T : ∀ q, Circuit (g q)}
    (hc : Uniform parameters f C) (ht : Uniform parameters g T) :
    Uniform parameters (fun q => f q+g q+f q) (fun q => frame (C q) (T q)) := by sorry

theorem reverse_error (C : Circuit m) {x y : Space m}
    (h : ‖run C x-y‖ ≤ δ) : ‖run (dagger C) y-x‖ ≤ δ := by sorry

theorem frame_run {C : Circuit m} {T : Circuit n} {x y : Space i} {r s : Space j}
    {hi : i ≤ m} {ho : j ≤ m} {ht : j ≤ n} (hfit : i ≤ m+n+m)
    (hx : ‖run C (ReachPad hi x) - ReachPad ho r‖ ≤ δ)
    (hy : ‖run C (ReachPad hi y) - ReachPad ho s‖ ≤ δ)
    (hm : ‖run T (ReachPad ht r) - ReachPad ht s‖ ≤ η) :
    ‖run (frame C T) (ReachPad hfit x) - ReachPad hfit y‖ ≤ 2*δ+η := by sorry

theorem matrix_injective : Function.Injective (matrix (b:=a) (w:=p)) := by sorry

theorem result_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun z => result (f z) (g z)) := by sorry

theorem kept_error {C : Circuit m} {X : Type} {x : X → Space i} {y : X → Space j}
    {hi : i ≤ m} {ho : j ≤ m} (hδ : 0 ≤ δ)
    (hc : ∀ v, ‖run C (ReachPad hi (x v)) - ReachPad ho (y v)‖ ≤ δ)
    (z : Block a p → X) (μ : Block a p → ℂ) (hn : ∑ h, ‖μ h‖^2 = 1) :
    ‖run (SchurControl.carry (result a p) C)
      (ReachPad (Nat.add_le_add_left hi _) (controlled matrix (x ∘ z) μ)) -
      ReachPad (Nat.add_le_add_left ho _) (controlled matrix (y ∘ z) μ)‖ ≤ δ := by sorry

end FourierSchur.MainTensor

end
end

-- Small Uniform Chronology Positive Variable Middle Figure Tiny
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    code (TensorCall.tiny k) = code k := by sorry

theorem pvTiny_encoded (hd : 2≤d) (x : VariableInput 1 d) :
    pvEncoded hd x = ∑ k : Fin 2, ∑ y : Word k.val d, x.val k y •
      ket (join (code k) (pvWord (n:=1) hd k y)) := by sorry

theorem pvTiny_digit (hd : 2≤d) : 0<digitLength 1 d := by sorry

def pvTinySave (hd : 2≤d) : BinaryMap (pvSourceSpan 1 d) (pvEncodedWidth 1 d) :=
  let F := BinaryMap.fst (by decide : 0<bits 2) (digitLength 1 d)
  F.pair (F.pair (BinaryMap.snd (bits 2) (pvTiny_digit hd)))

def pvTinyRestore (d : ℕ) : BinaryMap (pvEncodedWidth 1 d) (pvSourceSpan 1 d) :=
  BinaryMap.snd (bits 2) (Nat.add_pos_left (by decide : 0<bits 2) (digitLength 1 d))

theorem pvTinySave_run (hd : 2≤d) (k : Fin 2) (y : Word k.val d) :
    ComputesBits (pvTinySave hd) (pvWord (n:=1) hd k y)
      (join (code k) (pvWord (n:=1) hd k y)) := by sorry

theorem pvTinyRestore_run (d : ℕ) (k : Fin 2) (y : Bits (pvSourceSpan 1 d)) :
    ComputesBits (pvTinyRestore d) (join (code k) y) y := by sorry

theorem pvTinySave_print (hf : Fast f) (hd : ∀ i, 2≤f i) :
    WordPrinted (fun i => pvTinySave (hd i)) := by sorry

theorem pvTinyRestore_print (hf : Fast f) :
    WordPrinted (fun i => pvTinyRestore (f i)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Start
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    run (mbStart hl ha) (basisPad _ (mbRaw t y)) = basisPad _ (mbTagged ha t y) := by sorry

theorem mbStart_reach (hl : 0<l) (ha : 2≤a) (t : T l a) (y : TensorBundle.Data l a) :
    run (mbStart hl ha) (ReachPad (mbStartIn l a) (ket (mbRaw t y))) =
      ReachPad (mbStartOut l a) (ket (mbTagged ha t y)) := by sorry

variable [NeZero a]

theorem mbExpansion (ha : 2≤a) (x : VariableInput l a) :
    pvEncoded ha x = ∑ t : T l a, ∑ y, TensorPad.f x t y • ket (mbRaw t y) := by sorry

theorem mbStart_run (hl : 0<l) (ha : 2≤a) (x : VariableInput l a) :
    run (mbStart hl ha) (ReachPad (mbStartIn l a) (pvEncoded ha x)) =
      ReachPad (mbStartOut l a) (mbInitial ha x) := by sorry

theorem mbStart_reverse (hl : 0<l) (ha : 2≤a) (x : VariableInput l a) :
    run (dagger (mbStart hl ha)) (ReachPad (mbStartOut l a) (mbInitial ha x)) =
      ReachPad (mbStartIn l a) (pvEncoded ha x) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Tensor Assemble
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    result a p + i ≤ span a p m n N := by sorry

theorem bill (a p : ℕ) (E : Circuit m) (D : Circuit n) (S : Circuit N) :
    (assemble a p E D S).length = 2*E.length + 2*D.length + S.length := by sorry

theorem total (a p : ℕ) (E : Circuit m) (D : Circuit n) (S : Circuit N) :
    span a p m n N + (assemble a p E D S).length =
      4*result a p + 2*(m+E.length) + 2*(n+D.length) + (N+S.length) := by sorry

theorem generated {E : ∀ z, Circuit (f z)} {D : ∀ z, Circuit (g z)} {S : ∀ z, Circuit (h z)}
    (ha : Fast u) (hp : Fast b) (hE : Uniform parameters f E)
    (hD : Uniform parameters g D) (hS : Uniform parameters h S) :
    let dims := fun z => span (u z) (b z) (f z) (g z) (h z)
    let gates := fun z => assemble (u z) (b z) (E z) (D z) (S z)
    Uniform parameters dims gates ∧ Uniform parameters dims (fun z => dagger (gates z)) := by sorry

theorem span_fast (ha : Fast u) (hp : Fast b) (he : Fast f) (hd : Fast g) (hs : Fast h) :
    Fast (fun z => span (u z) (b z) (f z) (g z) (h z)) := by sorry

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
        ReachPad (source_room a p n N hi) (controlled matrix (x ∘ dst) μ)‖ ≤ 2*δ+(2*η+ε) := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Uniform parameters w (rows D r) := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Small Uniform Chronology Positive Variable Middle Figure Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem pvTinyEncoderIn (d : ℕ) : pvSourceSpan 1 d ≤ pvTinyEncoderWidth d := by sorry

theorem pvTinyEncoderOut (d : ℕ) : pvEncodedWidth 1 d ≤ pvTinyEncoderWidth d := by sorry

theorem pvTinyEncoder_run (hd : 2≤d) (x : VariableInput 1 d) :
    run (pvTinyEncoder hd) (ReachPad (pvTinyEncoderIn d) (pvSource hd x)) =
      ReachPad (pvTinyEncoderOut d) (pvEncoded hd x) := by sorry

theorem pvTinyEncoder_reverse (hd : 2≤d) (x : VariableInput 1 d) :
    run (dagger (pvTinyEncoder hd)) (ReachPad (pvTinyEncoderOut d) (pvEncoded hd x)) =
      ReachPad (pvTinyEncoderIn d) (pvSource hd x) := by sorry

theorem pvTinyEncoder_cost (hd : 2≤d) :
    pvTinyEncoderWidth d + (pvTinyEncoder hd).length ≤ 16*GateBounds.bits d := by sorry

theorem pvTinyEncoder_print (hf : Fast f) (hd : ∀ i, 2≤f i) :
    Uniform parameters (fun i => pvTinyEncoderWidth (f i)) (fun i => pvTinyEncoder (hd i)) := by sorry

open FourierSchur.Uniform (params)

theorem pvTinyEncoder_uniform :
    Uniform params (fun x => pvTinyEncoderWidth (max 2 x.2.1))
      (fun x => pvTinyEncoder (le_max_left 2 x.2.1)) ∧
    Uniform params (fun x => pvTinyEncoderWidth (max 2 x.2.1))
      (fun x => dagger (pvTinyEncoder (le_max_left 2 x.2.1))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Start Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun i => mbInWidth (f i) (g i)) := by sorry

theorem mbEncodedWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun i => pvEncodedWidth (f i) (g i)) := by sorry

theorem mbStartWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun i => mbStartWidth (f i) (g i)) := by sorry

theorem mbAttach_print (hf : Fast f) (hg : Fast g) (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbAttach (hl i) (ha i)) := by sorry

theorem mbDetach_print (hf : Fast f) (hg : Fast g) (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbDetach (hl i) (ha i)) := by sorry

theorem mbStart_print (hf : Fast f) (hg : Fast g) (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    Uniform parameters (fun i => mbStartWidth (f i) (g i)) (fun i => mbStart (hl i) (ha i)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Tensor Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      tagged (matrix H) (pvSource ha x) := by sorry

theorem view_ctrl (ha : 2 ≤ a) (x : Block a p → VariableInput l a) (μ : Block a p → ℂ) :
    view l a p (controlled code (variableSource ha ∘ x) μ) =
      controlled matrix (pvSource ha ∘ x) μ := by sorry

variable [NeZero a]

theorem view_in (ha : 2 ≤ a) (x : Input l a p d) :
    view l a p (exactInput ha x) =
      let w := disintegrate (states x)
      controlled matrix (pvSource ha ∘ w.src) w.weight := by sorry

theorem view_out (ha : 2 ≤ a) (x : Input l a p d) :
    view l a p (exactOutput ha x) =
      let w := disintegrate (states x)
      controlled matrix (pvSource ha ∘ w.dst) w.weight := by sorry

end FourierSchur.MainTensor

end
end
