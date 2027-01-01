import FourierSchur.CircuitAssembly.RowRead
import FourierSchur.PulseGeneration.PathAccept
import FourierSchur.AlphabetCircuits.CoherentBound
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit

-- Small Uniform Chronology Positive Variable Middle Figure Order
section

/-! # Physical interpretation of the complete bypass from the capacity-word state -/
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

def pvEncodedOrder (n d : ℕ) :
    Fin (pvEncodedWidth n d) ≃ Fin (width (Header n)+InputWidth n d) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Equiv.refl (Fin (width (Header n)))) (pvOrder n d)).trans finSumFinEquiv)

def pvEncodedView (n d : ℕ) := transport (pvEncodedOrder n d).symm

theorem pvEncodedView_word (hd : 2≤d) (b : Bits (width (Header n)))
    (k : Fin (n+1)) (y : Word k.val d) :
    join b (SchurFront.variableWord hd k y) ∘ pvEncodedOrder n d = join b (pvWord hd k y) := by
  rw [← pvWord_order]
  apply NandCompiler.bits_ext
  · intro i
    have he : pvEncodedOrder n d (NandCompiler.left _ _ i) =
        NandCompiler.left (width (Header n)) (InputWidth n d) i := by
      rw [pvEncodedOrder,NandCompiler.left,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [Function.comp_apply,he,NandCompiler.join_left]
    exact (NandCompiler.join_left b (SchurFront.variableWord hd k y ∘ pvOrder n d) i).symm
  · intro j
    have he : pvEncodedOrder n d (NandCompiler.right _ _ j) =
        NandCompiler.right (width (Header n)) (InputWidth n d) (pvOrder n d j) := by
      rw [pvEncodedOrder,NandCompiler.right,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [Function.comp_apply,he,NandCompiler.join_right]
    exact (NandCompiler.join_right b (SchurFront.variableWord hd k y ∘ pvOrder n d) j).symm

variable [NeZero n]

theorem pvEncoded_order (hd : 2≤d) (x : VariableInput n d) :
    pvEncodedView n d (TensorCall.encoded hd x) = pvEncoded hd x := by
  rw [pvEncoded_eq]
  simp only [pvEncodedView,TensorCall.encoded,map_sum,map_smul,transport_ket,Equiv.symm_symm,
    pvEncodedView_word]

theorem pvEncoding_order {hn : 2≤n} {hd : 2≤d} {A : Circuit N}
    (he : pvEncodingAction hn hd ε A) (hi : pvSourceSpan n d ≤ N) (ho : pvEncodedWidth n d ≤ N)
    (x : VariableInput n d) :
    ‖run A (ReachPad hi (pvOrdered n d (variableSource hd x))) -
      ReachPad ho (pvEncodedView n d (TensorCall.encoded hd x))‖ ≤ ε ∧
    ‖run (dagger A) (ReachPad ho (pvEncodedView n d (TensorCall.encoded hd x))) -
      ReachPad hi (pvOrdered n d (variableSource hd x))‖ ≤ ε := by
  obtain ⟨_,_,h⟩ := he
  rw [pvEncoded_order,pvSource_order]
  exact h x

end FourierSchur.SmallUniform

end
end

-- Main Bundle
section

/-! # The two exact uniformly generated tensor routing stages -/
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

theorem mbTag_bound (hl : 0<l) (h : l≤a^2) :
    pvTagWidth l ≤ 10*l*(bits a+1) := by
  have hx := mbBits_length h
  have hy : bits l ≤ 2*(bits a+1) := (Nat.clog_mono_right 2 (Nat.le_succ l)).trans hx
  have hz : loc l ≤ 4*(bits a+1) := by unfold loc; omega
  have hh := (Nat.le_mul_of_pos_left _ hl).trans (Nat.mul_le_mul_left l hx)
  have hm := Nat.mul_le_mul_left l hz
  rw [mbLoc]
  linarith only [hh,hm]

theorem mbHeader_lengths (hl : 0<l) (h : l≤a^2) :
    pvEncodedWidth l a ≤ 13*l*(bits a+1) ∧
    mbInWidth l a ≤ 12*l*(bits a+1) ∧
    mbCellFee l a*l ≤ 21*l*(bits a+1) := by
  have hx := mbTag_bound hl h
  have hv := (Nat.le_mul_of_pos_left _ hl).trans (Nat.mul_le_mul_left l (mbBits_length h))
  have hu := Nat.mul_le_mul_left l (mbBits_tag a)
  have hf : mbCellFee l a ≤ 21*(bits a+1) := by
    have hc := mbBits_length h
    have hd := mbBits_tag a
    unfold mbCellFee mbCompare
    omega
  unfold pvEncodedWidth pvSourceSpan mbInWidth mbInput digitLength
  refine ⟨?_,?_,(Nat.mul_le_mul_right l hf).trans_eq (by ring)⟩
  · linarith
  · linarith

theorem mbStart_bound (hl : 0<l) (ha : 2≤a) (h : l≤a^2) :
    mbStartWidth l a + (mbStart hl ha).length ≤ 500*l*(bits a+1) := by
  obtain ⟨hx,hy,hz⟩ := mbHeader_lengths hl h
  have hw : mbStartWidth l a = pvEncodedWidth l a + mbInWidth l a + mbCellFee l a*l + 3 := by
    simp [mbStartWidth]
  have hc : (mbStart hl ha).length ≤
      12*(0+(0+(0+mbCellFee l a*l))+0) + pvEncodedWidth l a + 2*mbInWidth l a :=
    codec_fee (mbAttach hl ha) (mbDetach hl ha)
  rw [Nat.mul_assoc] at hx hy hz ⊢
  have ht : 0<l*(bits a+1) := by positivity
  omega

end FourierSchur.SmallUniform

end
end

-- Main Tensor Joint
section

/-! Arbitrary joint matrix and word amplitudes, including the zero length component and all blank wires. -/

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

variable {E : Circuit m} {D : Circuit n} {S : Circuit N}

def acts (l p d : ℕ) (ha : 2 ≤ a) (T : Circuit N) (ε : ℝ) : Prop :=
  ∃ h : port l a p ≤ N, ∀ x : Input l a p d,
    ‖run T (ReachPad h (view l a p (exactInput ha x))) -
      ReachPad h (view l a p (exactOutput ha x))‖ ≤ ε ∧
    ‖run (dagger T) (ReachPad h (view l a p (exactOutput ha x))) -
      ReachPad h (view l a p (exactInput ha x))‖ ≤ ε

variable [NeZero l]

theorem joint (ha : 2 ≤ a) (z : VariableInput l a → Space k)
    {hi : pvSourceSpan l a ≤ m} {ho : pvEncodedWidth l a ≤ m}
    {hd : pvEncodedWidth l a ≤ n} {hc : k ≤ n} {hs : result a p + k ≤ N}
    (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (he : ∀ v, ‖run E (ReachPad hi (pvSource ha v)) - ReachPad ho (pvEncoded ha v)‖ ≤ δ)
    (hp : ∀ v, ‖run D (ReachPad hd (pvEncoded ha v)) - ReachPad hc (z v)‖ ≤ η)
    (hm : ∀ w : Sample l a p d,
      ‖run S (ReachPad hs (controlled matrix (z ∘ w.src) w.weight)) -
        ReachPad hs (controlled matrix (z ∘ w.dst) w.weight)‖ ≤ ε) :
    acts l p d ha (assemble a p E D S) (2*δ+(2*η+ε)) := by

  let _ : NeZero a := ⟨by omega⟩
  refine ⟨source_room a p n N hi, fun x => ?_⟩
  let w := TensorCall.disintegrate (TensorCall.states x)
  rw [view_in,view_out]
  have h := assemble_pair hδ hη he hp w.src w.dst w.weight w.norm (hm w)
  exact ⟨h,reverse_error _ h⟩

omit [NeZero l] in
theorem acts_mono {ha : 2 ≤ a} {T : Circuit N} (h : acts l p d ha T δ) (he : δ ≤ ε) :
    acts l p d ha T ε := by
  obtain ⟨hi,h⟩ := h
  exact ⟨hi,fun x => ⟨(h x).1.trans he,(h x).2.trans he⟩⟩

end FourierSchur.MainTensor

end
end

-- Small Uniform Chronology Positive Variable Middle Choice
section

/-! # A binary choice of printers with unrelated work registers and gate counts -/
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

def pvChoice (t : Bool) (A : Circuit n) (D : Circuit m) : Σ k, Circuit k :=
  if t then ⟨n,A⟩ else ⟨m,D⟩

theorem pvChoice_uniform {A : ∀ i, Circuit (f i)} {D : ∀ i, Circuit (g i)}
    (ht : Fast v) (ha : Uniform parameters f A) (hd : Uniform parameters g D) :
    Uniform parameters (fun i => (pvChoice (v i) (A i) (D i)).1)
      (fun i => (pvChoice (v i) (A i) (D i)).2) := by
  let l i := if v i then i else 0
  let r i := if v i then 0 else i
  let V i := (pvChoice (v i) (A i) (D i)).2
  have hl : Fast l := ht.branch fast_id (fast_const 0)
  have hr : Fast r := ht.branch (fast_const 0) fast_id
  obtain ⟨y,hy,hy'⟩ := (uniform_iff _ _).mp (uniform_reindex ha hl)
  obtain ⟨z,hz,hz'⟩ := (uniform_iff _ _).mp (uniform_reindex hd hr)
  have hY : Writes (charge parameters V) (query parameters) y := by
    apply hy.reindex id (Polynomial.X + Polynomial.C (A 0).length)
    intro t
    rw [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    simp only [charge,id_eq,V,l,pvChoice]
    cases v t.1 <;> simp <;> omega
  have hZ : Writes (charge parameters V) (query parameters) z := by
    apply hz.reindex id (Polynomial.X + Polynomial.C (D 0).length)
    intro t
    rw [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    simp only [charge,id_eq,V,r,pvChoice]
    cases v t.1 <;> simp <;> omega
  have hb := ht.apply (u:=Prod.fst) (binary_k V)
  have hp := EffectiveLibraryInteger.tuple (f:=fun q : ℕ × ℕ => v q.1)
    (g:=fun q => (y q,z q)) hb (EffectiveLibraryInteger.tuple (f:=y) (g:=z) hY hZ)
  have hi := fast_id (α:=Bool × Tape × Tape)
  have ho := (hi.fst.branch hi.snd.fst hi.snd.snd).apply
    (u:=fun q : ℕ × ℕ => (v q.1,y q,z q)) hp
  apply (uniform_iff parameters V).mpr
  refine ⟨fun q => if v q.1 then y q else z q,ho,?_⟩
  intro q
  let good := fun (P : Σ n, Circuit n) (o : Tape) =>
    ∃ ts, List.Forall₂ (Describes q.2) P.2 ts ∧ o = unsigned P.1 ++ ts.flatten
  change good (pvChoice (v q.1) (A q.1) (D q.1)) (if v q.1 then y q else z q)
  by_cases hv : v q.1=true
  · rw [pvChoice,if_pos hv,if_pos hv]
    have hh : l q.1 = q.1 := if_pos hv
    exact (congrArg (fun i => good ⟨f i,A i⟩ (y q)) hh).mp (hy' q)
  · rw [pvChoice,if_neg hv,if_neg hv]
    have hh : r q.1 = q.1 := if_neg hv
    exact (congrArg (fun i => good ⟨g i,D i⟩ (z q)) hh).mp (hz' q)

end FourierSchur.SmallUniform

end
end

-- Main Tensor Segment Axes
section

/-! The selected interval within the actual word and the complementary positions. -/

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
open DigitalPulse.Edge.Series.Tests.Factors (act tensor Table multiply mass identity)
open ShearGatesAccuracy (target)
open ShearGatesNumbers (decode)
open scoped Matrix.Norms.L2Operator
variable {o s r : ℕ}

def count (o s k : ℕ) := min (k-o) s

def active (o s : ℕ) (i : Fin k) : Prop := o ≤ i.val ∧ i.val < o+s

abbrev Outside (o s k : ℕ) := {i : Fin k // ¬ active o s i}
abbrev Rest (o s k a : ℕ) := Outside o s k → Fin a

def position (o s k : ℕ) (i : Fin (count o s k)) : Fin k :=
  ⟨o+i.val,by have hi : i.val < min (k-o) s := i.isLt; omega⟩

theorem inside (i : Fin (count o s k)) : active o s (position o s k i) := by
  unfold active position
  change o ≤ o+i.val ∧ o+i.val < o+s
  have hi : i.val < min (k-o) s := i.isLt
  omega

theorem offsets (i : Fin k) (h : active o s i) : i.val-o < count o s k := by
  unfold count
  unfold active at h
  omega

def address (o s k : ℕ) : Outside o s k ⊕ Fin (count o s k) ≃ Fin k :=
  Equiv.ofBijective (Sum.elim Subtype.val (position o s k)) <| by
    constructor
    · rintro (x|x) (y|y) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · have he : x.val = position o s k y := h
        exact False.elim (x.property (he.symm ▸ inside y))
      · have he : y.val = position o s k x := h.symm
        exact False.elim (y.property (he.symm ▸ inside x))
      · apply congrArg Sum.inr
        apply Fin.ext
        exact Nat.add_left_cancel (congrArg Fin.val h : o + x.val = o + y.val)
    · intro i
      by_cases hi : active o s i
      · refine ⟨Sum.inr ⟨i.val-o,offsets i hi⟩,?_⟩
        apply Fin.ext
        exact Nat.add_sub_of_le hi.1
      · exact ⟨Sum.inl ⟨i,hi⟩,rfl⟩

def split (o s k a : ℕ) : Word k a ≃ Rest o s k a × Word (count o s k) a :=
  (Equiv.arrowCongr (address o s k).symm (Equiv.refl (Fin a))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem split_rest (x : Word k a) (i : Outside o s k) :
    (split o s k a x).1 i = x i.val := rfl

theorem split_here (x : Word k a) (i : Fin (count o s k)) :
    (split o s k a x).2 i = x (position o s k i) := rfl

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Valid
section

/-! The actual packet order is exactly the one required by the grouped pulse. No permutation gates are assumed for abstract matrix encodings. -/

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

open DigitalPulse.Edge.Binary.Order (letterOrder letters direct outSize letters_width
  matrixOrder tensorOrder interpreted)
open DigitalPulse.Edge.Dispatch.Coordinate.Inline (Valid)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open PulseRoutePlace (transport)
open OriginalAlphabet.RowMove (combine)

theorem cast_pair {e : Fin i ≃ Fin j} (eq : n = m) (f : Fin m ≃ Fin k)
    (hn : i+n ≤ N) (hm : i+m ≤ N) (x : Space (j+k)) :
    ReachPad hn (transport (combine e ((finCongr eq).trans f)).symm x) =
    ReachPad hm (transport (combine e f).symm x) := by
  subst n
  rfl

theorem tensor_pad (h : port (a^2) a p ≤ N) (h' : outSize a p ≤ N)
    (x : Space (BitCircuit.width (Block a p) + TensorCall.InputWidth (a^2) a)) :
    ReachPad h' (transport (tensorOrder a p).symm x) = ReachPad h (view (a^2) a p x) :=
  cast_pair (e:=matrixOrder a p) (letters_width a) (pvOrder (a^2) a) h' h x

theorem valid {ha : 2 ≤ a} {T : Circuit N}
    (h : acts (a^2) (fractionAt d+3) (fractionAt d) ha T ε) :
    Valid ha d T ε := by
  obtain ⟨hi,h⟩ := h
  have ho : outSize a (fractionAt d+3) ≤ N := by
    unfold outSize
    rw [letters_width]
    exact hi
  refine ⟨ho,fun x => ?_⟩
  have e := interpreted (tensorOrder a (fractionAt d+3)) ho T (exactInput ha x) (exactOutput ha x)
  apply e.trans_le
  unfold PulseCompact.defect
  rw [tensor_pad hi ho,tensor_pad hi ho]
  exact (h x).1

end FourierSchur.MainTensor

end
end

-- Small Uniform Chronology Positive Variable Middle Bypass Type
section

/-! # One bypass family including physical capacity one -/
set_option autoImplicit false
set_option maxHeartbeats 160000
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

def pvSelectWidth (t : Bool) (n m : ℕ) := if t then n else m

def pvSelect (t : Bool) (A : Circuit n) (D : Circuit m) : Circuit (pvSelectWidth t n m) :=
  match t with
  | true => A
  | false => D

theorem pvSelect_uniform {A : ∀ i, Circuit (f i)} {D : ∀ i, Circuit (g i)}
    (ht : Fast v) (ha : Uniform parameters f A) (hd : Uniform parameters g D) :
    Uniform parameters (fun i => pvSelectWidth (v i) (f i) (g i))
      (fun i => pvSelect (v i) (A i) (D i)) := by
  have he : (fun i => pvChoice (v i) (A i) (D i)) =
      (fun i => (⟨pvSelectWidth (v i) (f i) (g i),pvSelect (v i) (A i) (D i)⟩ : Σ n, Circuit n)) := by
    funext i
    cases v i <;> rfl
  exact (congrArg (fun P : ℕ → Σ n, Circuit n =>
    Uniform parameters (fun i => (P i).1) (fun i => (P i).2)) he).mp (pvChoice_uniform ht ha hd)

def pvIsTiny (x : pvParameter) := decide (x.1<2)

theorem pvIsTiny_fast : Fast (fun j => pvIsTiny (pvOpen j)) :=
  nat_lt.comp (TMPair.unpair.fst.pair (fast_const 2))

def pvBypassSpace (B : pvParameter → ℕ) (x : pvParameter) :=
  pvSelectWidth (pvIsTiny x) (pvTinyEncoderWidth (max 2 x.2.1)) (pvEncoderSpace B x)

def pvBypass (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (x : pvParameter) :
    Circuit (pvBypassSpace B x) :=
  pvSelect (pvIsTiny x) (pvTinyEncoder (le_max_left 2 x.2.1)) (pvEncoderProgram U x)

theorem pvBypass_uniform (hu : Uniform params (fun x => W x.1+B x) U) :
    Uniform params (pvBypassSpace B) (pvBypass U) := by
  apply pvRepack
  exact pvSelect_uniform pvIsTiny_fast (pvTinyEncoder_print pvD_fast pvD_pos)
    (pvUnpack (pvEncoder_uniform hu).1)

theorem pvBypass_reverse_uniform (hu : Uniform params (fun x => W x.1+B x) U) :
    Uniform params (pvBypassSpace B) (fun x => dagger (pvBypass U x)) :=
  TMAdjoint.uniform_dagger (pvBypass_uniform hu)

theorem pvEncode_fast (hf : Fast f) (hg : Fast g) (hh : Fast h) :
    Fast (fun z => pvEncode (f z,g z,h z)) :=
  by
    unfold pvEncode
    exact fast_two (f:=Nat.pair) TMPair.pair hf (fast_two (f:=Nat.pair) TMPair.pair hg hh)

theorem pvBypassSpace_fast (hb : Fast (fun z => B (pvOpen z))) :
    Fast (fun z => pvBypassSpace B (pvOpen z)) := by
  have hb' : Fast (fun z => B (pvAsk z)) := by
    have ha : Fast (fun z => pvEncode (pvAsk z)) :=
      pvEncode_fast pvN_fast pvD_fast (nprod (fast_const 3) pvQ_fast)
    simpa only [Function.comp_def,pvOpen_encode] using hb.comp ha
  have hq := nprod (fast_const 6) pvQ_fast
  have hs := pvWholeWidth_fast pvN_fast pvD_fast hq hb'
    (psDecoderWidth_fast pvN_fast (nplus pvD_fast pvN_fast) hq)
  have hm := VariableBack.span_fast pvN_fast pvD_fast
  have ht := pvTagWidth_fast pvN_fast
  have hx := nplus (nplus hm (nplus ht hm)) (fast_const 3)
  have hh := nplus (nplus hs hx) (nplus ht hs)
  have hv := nplus (fast_const (bits 2)) (digitLength_fast (fast_const 1) pvD_fast)
  have hw := nplus (nplus hv (nplus (fast_const (pvTagWidth 1)) hv)) (fast_const 3)
  exact pvIsTiny_fast.branch hw hh

end FourierSchur.SmallUniform

end
end

-- Main Tensor Segment Packet
section

/-! The binary packet as an explicit sum over retained Hamiltonians, lengths and words. -/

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
open DigitalPulse.Edge.Series.Tests.Factors (act tensor Table multiply mass identity)
open ShearGatesAccuracy (target)
open ShearGatesNumbers (decode)
open scoped Matrix.Norms.L2Operator
variable {o s r : ℕ}

open NandCompiler (join ket)
open TensorCall (Raw transform)
open PulseRoutePlace (transport_ket)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open DigitalPulse.Edge.Binary.Order (matrix_read)
open SmallCycleControl (tagged)

def label (ha : 2 ≤ a) (H : Block a p) (k : Fin (l+1)) (y : Word k.val a) : Bits (port l a p) :=
  join (matrix H) (pvWord ha k y)

def packet (ha : 2 ≤ a) (x : Block a p → Raw l a) : Space (port l a p) :=
  ∑ H, ∑ k, ∑ y, x H k y • ket (label ha H k y)

theorem view_basis (ha : 2 ≤ a) (H : Block a p) (k : Fin (l+1)) (y : Word k.val a) :
    view l a p (tagged (BitCircuit.code H) (ket (SchurFront.variableWord ha k y))) =
      ket (label ha H k y) := by
  rw [tagged_ket,view,transport_ket,Equiv.symm_symm,layout,join_order,matrix_read,pvWord_order]
  rfl

theorem view_packet (ha : 2 ≤ a) (x : Block a p → Raw l a) :
    view l a p (TensorCall.physical ha BitCircuit.code x) = packet ha x := by
  simp only [TensorCall.physical,TensorCall.vector,map_sum,map_smul,packet]
  exact Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun y _ => congrArg (fun z => x H k y • z) (view_basis ha H k y)

theorem packet_smul (ha : 2 ≤ a) (z : ℂ) (x : Block a p → Raw l a) :
    packet ha (z • x) = z • packet ha x := by
  simp only [packet,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

theorem packet_zero (ha : 2 ≤ a) : packet ha (0 : Block a p → Raw l a) = 0 := by
  simp [packet]

theorem transform_smul (z : ℂ) (x : Block a p → Raw l a) :
    transform (target d) (z • x) = z • transform (target d) x := by
  funext H k
  change SlotBlocks.tensor k.val (target d H) (z • x H k) = _
  rw [map_smul]
  rfl

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Piece
section

/-! A contiguous subword is a genuine tensor-power input even when its active length is zero. -/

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
open DigitalPulse.Edge.Series.Tests.Factors (act tensor Table multiply mass identity)
open ShearGatesAccuracy (target)
open ShearGatesNumbers (decode)
open scoped Matrix.Norms.L2Operator
variable {o s r : ℕ}

def piece (o s k : ℕ) (A : TensorCall.Mat a) : Table k a :=
  fun i => if active o s i then A else 1

theorem left_factor (A : TensorCall.Mat a) (x y : Word k a) :
    (∏ i : Outside o s k, piece o s k A i.val (x i.val) (y i.val)) =
      if (split o s k a x).1 = (split o s k a y).1 then 1 else 0 := by
  split
  · rename_i he
    apply Finset.prod_eq_one
    intro j _
    have ht : x j.val = y j.val := congrFun he j
    rw [piece,if_neg j.property,ht,Matrix.one_apply_eq]
  · rename_i hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hy : x i.val ≠ y i.val := hi
    rw [piece,if_neg i.property,Matrix.one_apply_ne hy]

theorem kernel (o s : ℕ) (A : TensorCall.Mat a) (x y : Word k a) :
    tensor (piece o s k A) x y =
      if (split o s k a x).1 = (split o s k a y).1 then
        HighestWeight.powerMatrix (count o s k) A (split o s k a x).2 (split o s k a y).2
      else 0 := by
  rw [tensor,Matrix.of_apply,← Equiv.prod_comp (address o s k),Fintype.prod_sum_type]
  change (∏ i : Outside o s k, piece o s k A i.val (x i.val) (y i.val)) *
    (∏ j, piece o s k A (position o s k j) (x (position o s k j)) (y (position o s k j))) = _
  rw [left_factor]
  split
  · rw [one_mul]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [piece,if_pos (inside i)]
    rfl
  · rw [zero_mul]

def fetch (v : Word k a → ℂ) (z : Rest o s k a) (u : Word (count o s k) a) :=
  v ((split o s k a).symm (z,u))

theorem extract (A : TensorCall.Mat a) (v : Word k a → ℂ) (z : Rest o s k a) :
    fetch (act (piece o s k A) v) z = SlotBlocks.tensor (count o s k) A (fetch v z) := by
  funext u
  let e := split o s k a
  change (∑ y, tensor (piece o s k A) (e.symm (z,u)) y * v y) = _
  rw [← Equiv.sum_comp e.symm,Fintype.sum_prod_type]
  simp only [kernel,show split o s k a = e from rfl,Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single z]
  · simp only [if_true]
    rfl
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Program
section

/-! Binary composition of all four recursive invocations with the two directions of the occupation converter and one shear. -/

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

open FourierSchur.Uniform (params)
open SchurSlice (W)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {H L Q P : ℕ → ℕ}

abbrev wires (B : pvParameter → ℕ) (l a p q n N : ℕ) :=
  span a p (pvBypassSpace B (l,a,q)) n N

def program (U : ∀ x : pvParameter, Circuit (W x.1+B x))
    (l a p q : ℕ) (D : Circuit n) (S : Circuit N) : Circuit (wires B l a p q n N) :=
  assemble a p (pvBypass U (l,a,q)) D S

theorem program_uniform {D : ∀ z, Circuit (g z)} {S : ∀ z, Circuit (h z)}
    (hl : Fast L) (ha : Fast H) (hp : Fast P) (hq : Fast Q)
    (hu : Uniform params (fun x => W x.1+B x) U)
    (hd : Uniform parameters g D) (hs : Uniform parameters h S) :
    let size := fun z => wires B (L z) (H z) (P z) (Q z) (g z) (h z)
    let prog := fun z => program U (L z) (H z) (P z) (Q z) (D z) (S z)
    Uniform parameters size prog ∧ Uniform parameters size (fun z => dagger (prog z)) :=
  generated ha hp (pvReindex (pvBypass_uniform hu) hl ha hq) hd hs

theorem wires_fast (hl : Fast L) (ha : Fast H) (hp : Fast P) (hq : Fast Q)
    (hb : Fast (fun z => B (pvOpen z))) (hd : Fast g) (hs : Fast h) :
    Fast (fun z => wires B (L z) (H z) (P z) (Q z) (g z) (h z)) := by
  have he : Fast (fun z => pvBypassSpace B (L z,H z,Q z)) := by
    simpa only [Function.comp_def,pvOpen_encode] using
      (pvBypassSpace_fast hb).comp (pvEncode_fast hl ha hq)
  exact span_fast ha hp he hd hs

end FourierSchur.MainTensor

end
end

-- Small Uniform Chronology Multiset Types
section

/-! # Lemma 4.4 on consecutive little-endian word registers -/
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

open ShuffleRow (Row Contents)
open Coset (amp symmetric fullJ)
open SchurBack (UnitInput)
variable {ψ : Row n d}

def msRaw (x : Word n d) : Bits (digitLength n d) := code (Packed.mk x)

theorem msWord_fit (n d : ℕ) : digitLength n d ≤ SchurCode.wires n d :=
  SchurCode.word_fits n d

def msStart (ψ : Row n d) : Space (digitLength n d) :=
  ∑ μ : Contents n d, ψ μ • ket (msRaw μ.val)

def msFinish (ψ : Row n d) : Space (digitLength n d) :=
  ∑ x : Word n d, symmetric n (Fin d) ψ x • ket (msRaw x)

def msMiddle (ψ : Row n d) : Space (packedMiddleWidth n d) :=
  ∑ μ : Contents n d, ψ μ • amp (Perm n) •
    ∑ g : Perm n, ket (cosetRecord μ g)

theorem msStart_norm (ψ : Row n d) : ‖msStart ψ‖ = ‖ψ‖ :=
  ShuffleLift.norm_basis (fun μ : Contents n d => code (Packed.mk μ.val))
    (fun _ _ e => Subtype.ext (congrArg Packed.data (BitCircuit.Encoding.inj e))) (fun μ => ψ μ)

theorem msFinish_norm (ψ : Row n d) : ‖msFinish ψ‖ = ‖ψ‖ :=
  (ShuffleLift.norm_basis (fun x : Word n d => code (Packed.mk x))
    (fun _ _ e => congrArg Packed.data (BitCircuit.Encoding.inj e))
    (fun x => symmetric n (Fin d) ψ x)).trans ((symmetric n (Fin d)).norm_map ψ)

theorem msTiny_eq (hn : n≤1) (ψ : Row n d) : msStart ψ = msFinish ψ := by
  rw [msStart,msFinish,← Equiv.sum_comp (ShuffleRow.small_equiv d hn)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  change _ = symmetric n (Fin d) ψ μ.val • ket (msRaw μ.val)
  rw [Coset.symmetric_apply,Coset.sort_id,ShuffleRow.small_amp hn,one_mul]

theorem msFinish_scale (ψ : Row n d) (z : ℂ) : msFinish (z • ψ) = z • msFinish ψ := by
  simp only [msFinish,map_smul,PiLp.smul_apply,Finset.smul_sum,smul_smul,smul_eq_mul]

theorem msMiddle_scale (ψ : Row n d) (z : ℂ) : msMiddle (z • ψ) = z • msMiddle ψ := by
  simp only [msMiddle,PiLp.smul_apply,Finset.smul_sum,smul_smul,smul_eq_mul,mul_assoc]

def msUnit (ψ : Row n d) (hψ : ‖ψ‖=1) : UnitInput n d :=
  ⟨fun x => symmetric n (Fin d) ψ x,by
    have hu := (symmetric n (Fin d)).norm_map ψ
    rw [hψ] at hu
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [SchurCode.load_norm_sq,← EuclideanSpace.norm_sq_eq (symmetric n (Fin d) ψ),hu,one_pow]⟩

theorem msMiddle_eq (ψ : Row n d) (hψ : ‖ψ‖=1) :
    packedMiddleInput (msUnit ψ hψ) = msMiddle ψ := by
  simp only [msMiddle,packedMiddleInput,Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun g _ => ?_
  have he : fullJ (msUnit ψ hψ).val μ g = amp (Perm n) * ψ μ := Coset.uniform_apply ψ μ g
  rw [he,mul_comm]
  rfl

theorem msWord_eq (x : Word n d) :
    ReachPad (msWord_fit n d) (ket (msRaw x)) = ket (SchurCode.input x) := by
  rw [ReachPad_ket]
  apply congrArg ket
  funext i
  change (if hi : i.val < n*bits d then SchurCode.pack (fun j => code (x j)) ⟨i.val,hi⟩ else false) = _
  simp only [LabelConversion.code_fin]
  rfl

theorem msFinish_eq (ψ : Row n d) (hψ : ‖ψ‖=1) :
    ReachPad (msWord_fit n d) (msFinish ψ) =
      GateBounds.load (SchurCode.code n d).input (msUnit ψ hψ).val := by
  rw [SchurFront.input_expansion]
  simp only [msFinish,map_sum,map_smul,msWord_eq]
  rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Bypass Cost
section

/-! # Physical spans and costs of the joint capacity family -/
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

theorem pvBypass_fit (B : pvParameter → ℕ) (hn : 1≤n) (hd : 2≤d) (hq : 10≤q) :
    pvSourceSpan n d ≤ pvBypassSpace B (n,d,q) ∧
    pvEncodedWidth n d ≤ pvBypassSpace B (n,d,q) := by
  by_cases ht : n<2
  · have hz : n=1 := by omega
    subst n
    simp only [pvBypassSpace,pvSelectWidth,pvIsTiny,decide_eq_true_eq,if_pos ht,max_eq_right hd]
    exact ⟨pvTinyEncoderIn d,pvTinyEncoderOut d⟩
  · have hn' : 2≤n := Nat.le_of_not_gt ht
    simp only [pvBypassSpace,pvSelectWidth,pvIsTiny,decide_eq_true_eq,if_neg ht,
      pvEncoderSpace,max_eq_right hd,max_eq_right hn',pvProgramWidth_eq hn' hd hq]
    have hi := pvSchurIn n d q (B (n,d,3*q))
    exact ⟨pvEncoderIn hi,pvEncoderOut hi⟩

def pvBypassCharge (n d q : ℕ) := 3*pvCost n d q+16*GateBounds.bits d

def pvCostAt (limit : ℕ) (C : Circuit N) := N+C.length ≤ limit

theorem pvCostAt_select (u : ℕ) (t : Bool) (A : Circuit n) (D : Circuit m)
    (hA : t=true → pvCostAt u A) (hD : t=false → pvCostAt u D) :
    pvCostAt u (pvSelect t A D) := by
  cases t
  · exact hD rfl
  · exact hA rfl

theorem pvBypass_cost (U : ∀ x : pvParameter, Circuit (W x.1+B x))
    (hn : 1≤n) (hd : 2≤d) (hq : 10≤q) :
    pvBypassSpace B (n,d,q)+(pvBypass U (n,d,q)).length ≤
      2*B (n,d,3*q)+2*(U (n,d,3*q)).length+pvBypassCharge n d q := by
  refine pvCostAt_select _ (pvIsTiny (n,d,q)) (pvTinyEncoder (le_max_left 2 d))
    (pvEncoderProgram U (n,d,q)) ?_ ?_
  · intro _
    have h : ∀ v (hv : 2≤v), v=d → pvCostAt (16*GateBounds.bits d) (pvTinyEncoder hv) := by
      rintro v hv rfl
      exact pvTinyEncoder_cost hv
    have hc := h _ (le_max_left 2 d) (max_eq_right hd)
    unfold pvCostAt pvBypassCharge at *
    omega
  · intro ht
    have hn' : 2≤n := Nat.le_of_not_gt (of_decide_eq_false ht)
    have hh := pvEncoderProgram_cost hn' hd hq U
    unfold pvCostAt pvBypassCharge
    rw [pvEncoderProgram_length hn' hd hq]
    omega

theorem pvLengthAt_select (u : ℕ) (t : Bool) (A : Circuit n) (D : Circuit m)
    (hA : t=true → A.length≤u) (hD : t=false → D.length≤u) :
    (pvSelect t A D).length ≤ u := by
  cases t
  · exact hD rfl
  · exact hA rfl

theorem pvBypass_length (U : ∀ x : pvParameter, Circuit (W x.1+B x))
    (hn : 1≤n) (hd : 2≤d) (hq : 10≤q) :
    (pvBypass U (n,d,q)).length ≤ 2*(U (n,d,3*q)).length+pvBypassCharge n d q := by
  refine pvLengthAt_select _ (pvIsTiny (n,d,q)) (pvTinyEncoder (le_max_left 2 d))
    (pvEncoderProgram U (n,d,q)) ?_ ?_
  · intro _
    have h : ∀ v (hv : 2≤v), v=d → (pvTinyEncoder hv).length ≤ 16*GateBounds.bits d := by
      rintro v hv rfl
      exact (Nat.le_add_left ..).trans (pvTinyEncoder_cost hv)
    have hc := h _ (le_max_left 2 d) (max_eq_right hd)
    unfold pvBypassCharge
    omega
  · intro ht
    have hn' : 2≤n := Nat.le_of_not_gt (of_decide_eq_false ht)
    have hh := pvEncoderExtra_cost hn' hd q
    unfold pvBypassCharge
    rw [pvEncoderProgram_length hn' hd hq]
    omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Slice Bits
section

/-! # Direct comparison and truncated subtraction on variable-length headers -/
set_option autoImplicit false
set_option maxHeartbeats 250000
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

def pvSliceLess (w j : ℕ) : BinaryMap w 1 :=
  ⟨2+(1+7*w),concatAt 2 firstPair (compareRows (w+2) id (fixedWord w j)),
    (fun _ => w+2+7*w),Nat.succ_pos _,concat_safe (firstPair_safe _)
      (compare_safe (fun _ hi => hi.trans_le (Nat.le_add_right ..)) (fixedWord_safe _ _ _)),
    by intro _ _; dsimp; omega⟩

def pvSliceDiff (w j : ℕ) (ht : 0<t) (h : t≤w) : BinaryMap w t :=
  ⟨2+diffFee w,concatAt 2 firstPair (diffRows (w+2) w w id (fixedWord w j)),diffWord (w+2) w,
    ht,concat_safe (firstPair_safe _)
      (diff_safe le_rfl (fun _ hi => hi.trans_le (Nat.le_add_right ..)) (fixedWord_safe _ _ _)),
    by rw [← Nat.add_assoc]; intro i hi; exact diff_before _ _ _ (hi.trans_le h)⟩

theorem pvSliceLess_print (hf : Fast f) (hg : Fast g) :
    BinaryPrinted (fun i => pvSliceLess (f i) (g i)) := by
  have hw := hf.comp TMPair.unpair.fst
  have hj := hg.comp TMPair.unpair.fst
  have hx : TableBits (fun _ : ℕ => id) := fun {_} hi => hi
  refine ⟨nplus (fast_const 2) (nplus (fast_const 1) (nprod (fast_const 7) hf)),?_,
    fun {_} _ => nplus (nplus hw (fast_const 2)) (nprod (fast_const 7) hw)⟩
  exact concat_fast (fast_const 2) firstPair_fast
    (compare_fast (nplus hw (fast_const 2)) hx (fixedWord_fast hw hj))

theorem pvSliceDiff_print (hf : Fast f) (hg : Fast g)
    (ht : ∀ i, 0<h i) (he : ∀ i, h i ≤ f i) :
    BinaryPrinted (fun i => pvSliceDiff (f i) (g i) (ht i) (he i)) := by
  have hw := hf.comp TMPair.unpair.fst
  have hj := hg.comp TMPair.unpair.fst
  have hx : TableBits (fun _ : ℕ => id) := fun {_} hi => hi
  refine ⟨nplus (fast_const 2) (diffFee_fast hf),?_,diffWord_fast (nplus hw (fast_const 2)) hw⟩
  exact concat_fast (fast_const 2) firstPair_fast
    (diffRows_fast (nplus hw (fast_const 2)) hw hw hx (fixedWord_fast hw hj))

theorem pvSliceNat (k : Fin (m+1)) : k.val < 2^digits m :=
  k.isLt.trans_le (Nat.le_pow_clog (by decide : 1<2) _)

theorem pvSliceRead (k : Fin (m+1)) {v : ℕ → Bool} (hv : AtBits v 0 (code k)) :
    Encodes v (digits m) id k.val :=
  fun i hi => (reads_seq hv ⟨i,hi⟩).trans (LabelRankBits.code_fin k _)

theorem pvSliceLess_run (k : Fin (m+1)) (hj : j≤m) :
    ComputesBits (pvSliceLess (digits m) j) (code k) (positiveBool (decide (k.val < j))) := by
  intro v hv hs
  obtain ⟨hu,ht⟩ := concat_run (show Runs _ (2+(1+7*digits m)) _ v from hs)
  have hj' : j < 2^digits m := pvSliceNat (⟨j,by omega⟩ : Fin (m+1))
  have hx := stores_nat.mp (const_stores (firstPair_run hu) j (digits m))
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hj'] at hx
  exact fun _ => compare_result ht (pvSliceRead k hv) hx (pvSliceNat k) hj'

def pvSliceValue (w t x y : ℕ) : Bits t :=
  fun i => (BitVec.ofNat w x - BitVec.ofNat w y).toNat.testBit i.val

theorem pvSliceDiff_raw (ht : 0<t) (h : t≤digits m) (k : Fin (m+1)) (j : ℕ) :
    ComputesBits (pvSliceDiff (digits m) j ht h) (code k)
      (pvSliceValue (digits m) t k.val j) := by
  intro v hv hs
  obtain ⟨hu,hr⟩ := concat_run (show Runs _ (2+diffFee (digits m)) _ v from hs)
  have hx : Stores v id (BitVec.ofNat (digits m) k.val) := by
    apply stores_nat.mpr
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (pvSliceNat k)]
    exact pvSliceRead k hv
  have he := stores_nat.mp (diff_run (firstPair_run hu) hx
    (const_stores (firstPair_run hu) j (digits m)) hr)
  exact fun i => he i.val (i.isLt.trans_le h)

theorem pvSliceValue_eq {s : ℕ} (k : Fin (m+1)) (hj : j≤m) (hk : j≤k.val) (hz : k.val-j≤s) :
    pvSliceValue (digits m) (digits s) k.val j =
      code (⟨k.val-j,by omega⟩ : Fin (s+1)) := by
  have hj' : j < 2^digits m := pvSliceNat (⟨j,by omega⟩ : Fin (m+1))
  have hle : BitVec.ofNat (digits m) j ≤ BitVec.ofNat (digits m) k.val := by
    rw [BitVec.le_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hj',
      Nat.mod_eq_of_lt (pvSliceNat k)]
    exact hk
  funext i
  rw [pvSliceValue,BitVec.toNat_sub_of_le hle,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hj',Nat.mod_eq_of_lt (pvSliceNat k),LabelRankBits.code_fin]

end FourierSchur.SmallUniform

end
end

-- Main Tensor Segment Weight
section

/-! The tensor contract is homogeneous on each fixed value of the spectator. This formulation allows zero-amplitude fibers. -/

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
open DigitalPulse.Edge.Series.Tests.Factors (act tensor Table multiply mass identity)
open ShearGatesAccuracy (target)
open ShearGatesNumbers (decode)
open scoped Matrix.Norms.L2Operator
variable {o s r : ℕ}

open TensorCall (Raw transform)

def weight2 (x : Block a p → Raw l a) := ∑ H, ∑ k, ∑ y, ‖x H k y‖^2

theorem weight2_nonneg (x : Block a p → Raw l a) : 0 ≤ weight2 x := by
  unfold weight2
  positivity

theorem weight2_smul (z : ℂ) (x : Block a p → Raw l a) :
    weight2 (z • x) = ‖z‖^2 * weight2 x := by
  simp only [weight2,Pi.smul_apply,norm_smul,mul_pow,← Finset.mul_sum]

theorem weight2_zero (x : Block a p → Raw l a) (h : weight2 x = 0) : x = 0 := by
  unfold weight2 at h
  funext H k y
  have hH := (Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp h H (Finset.mem_univ H)
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp hH k (Finset.mem_univ k)
  have hy := (Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp hk y (Finset.mem_univ y)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy)

theorem weighted {ha : 2 ≤ a} {T : Circuit N} (hi : port l a p ≤ N)
    (h : acts l p d ha T ε) (x : Block a p → Raw l a)
    (hv : ∀ H, x H ≠ 0 → IsSelfAdjoint (decode d H) ∧ ‖decode d H‖ ≤ 1) :
    ‖run T (ReachPad hi (packet ha x)) -
      ReachPad hi (packet ha (transform (target d) x))‖^2 ≤ ε^2 * weight2 x := by
  by_cases hz : weight2 x = 0
  · have hx := weight2_zero _ hz
    rw [hz,hx,show transform (target d) (0 : Block a p → Raw l a) = 0 by
      funext H k; exact map_zero _,packet_zero]
    simp
  let z := (Real.sqrt (weight2 x) : ℂ)⁻¹
  have he : ‖z‖^2 = (weight2 x)⁻¹ := by
    simp [z,Real.sq_sqrt (weight2_nonneg x),inv_pow]
  have hn : weight2 (z • x) = 1 := by
    rw [weight2_smul,he,inv_mul_cancel₀ hz]
  let u : Input l a p d := ⟨z • x,hn,fun H hu => hv H fun hx =>
    hu (show z • x H = 0 by rw [hx,smul_zero])⟩
  obtain ⟨_,hh⟩ := h
  have hh' := (hh u).1
  rw [exactInput,exactOutput,view_packet,view_packet] at hh'
  dsimp only [u] at hh'
  rw [transform_smul,packet_smul,packet_smul,map_smul,map_smul,map_smul,← smul_sub,
    norm_smul] at hh'
  have hb := pow_le_pow_left₀ (by positivity) hh' 2
  rw [mul_pow,he] at hb
  rw [mul_comm]
  exact (inv_mul_le_iff₀ (lt_of_le_of_ne (weight2_nonneg x) (Ne.symm hz))).mp hb

end Segment

end FourierSchur.MainTensor

end
end
