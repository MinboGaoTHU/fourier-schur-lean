import FourierSchur.Uniformity.PositiveVariableMiddleSplit
import FourierSchur.Encodings.RectCorner
import FourierSchur.CircuitPrimitives.PulseCompactPhysical
import FourierSchur.SchurTransform.MultisetShuffles
import FourierSchur.Uniformity.CosetBack
import FourierSchur.ExteriorPowers.WireOperations
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.Uniformity.RefinementAmplify
import FourierSchur.QueryCircuits.QueryScanSort

-- Small Uniform Chronology Positive Variable Middle Tiny
section

/-! # A common zero-gate circuit for coherent lengths zero and one -/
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
open TMPlaceCore (fast_unsigned)

def pvTinyWidth (d : ℕ) := 1 + bits d

theorem pvTiny_in (d : ℕ) : pvSourceSpan 1 d ≤ pvTinyWidth d := by
  change 1 + 1*bits d ≤ 1+bits d
  rw [one_mul]

theorem pvTiny_out (d : ℕ) : pvDestSpan 1 d ≤ pvTinyWidth d := by
  change 1 + (1*(0+0+bits d)+1*(0+0)) ≤ 1+bits d
  simp

theorem pvTiny_bound (hd : 2≤d) : pvTinyWidth d ≤ 2*GateBounds.bits d := by
  have h : 0 < bits d := Nat.clog_pos (by decide) hd
  change 1 + bits d ≤ 2*bits d
  omega

theorem pvTiny_print (hf : Fast f) :
    Uniform parameters (fun i => pvTinyWidth (f i)) (fun _ => []) := by
  let w i := pvTinyWidth (f i)
  have hw : Fast w := nplus (fast_const 1) (index_fast.comp hf)
  have h : Poly (fun t : Tape => unsigned (w (TMParse.number t))) :=
    fast_unsigned.comp (hw.comp TMParse.number_fast)
  apply (uniform_iff _ _).mpr
  refine ⟨fun t => unsigned (w t.1),?_,fun t => ⟨[],.nil,by simp [w]⟩⟩
  have ht := h.apply (query_bound parameters (width:=w) (fun _ => []))
  simpa only [query_eq,TMParse.number_unsigned] using ht

def pvTiny (x : pvParameter) : Circuit (pvTinyWidth x.2.1) := []

theorem pvTiny_uniform :
    Uniform params (fun x => pvTinyWidth x.2.1) pvTiny := by
  apply pvRepack
  have hd : Fast (fun i => (pvOpen i).2.1) := TMPair.unpair.fst.comp TMPair.unpair.snd
  exact pvTiny_print hd

theorem pvTiny_exact [NeZero d] (hd : 2≤d) (q : ℕ) (a : VariableInput 1 d) :
    run (pvTiny (1,d,q)) (ReachPad (pvTiny_in d) (pvSource hd a)) =
      ReachPad (pvTiny_out d) (SchurPadBack.dst a) ∧
    run (dagger (pvTiny (1,d,q))) (ReachPad (pvTiny_out d) (SchurPadBack.dst a)) =
      ReachPad (pvTiny_in d) (pvSource hd a) := by
  have he := pvTiny_action hd a (pvTiny_in d) (pvTiny_out d)
  exact ⟨he,he.symm⟩

theorem pvLemma31_tiny :
    Uniform params (fun x => pvTinyWidth x.2.1) pvTiny ∧
    Uniform params (fun x => pvTinyWidth x.2.1) (fun x => dagger (pvTiny x)) ∧
    ∀ d q : ℕ, ∀ [NeZero d] (hd : 2≤d), pvTinyWidth d ≤ 2*GateBounds.bits d ∧
      (pvTiny (1,d,q)).length = 0 ∧ ∀ a : VariableInput 1 d,
      run (pvTiny (1,d,q)) (ReachPad (pvTiny_in d) (pvSource hd a)) =
        ReachPad (pvTiny_out d) (SchurPadBack.dst a) ∧
      run (dagger (pvTiny (1,d,q))) (ReachPad (pvTiny_out d) (SchurPadBack.dst a)) =
        ReachPad (pvTiny_in d) (pvSource hd a) :=
  ⟨pvTiny_uniform,TMAdjoint.uniform_dagger pvTiny_uniform,
    fun _ q _ hd => ⟨pvTiny_bound hd,rfl,pvTiny_exact hd q⟩⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Inverse
section

/-! # Every normalized superposition of output labels occurs in the adjoint guarantee -/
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

abbrev pvOutput (n d : ℕ) :=
  {b : ∀ k : Fin (n+1), SchurLabel k.val d → ℂ // ∑ k, ∑ l, ‖b k l‖^2 = 1}

def pvSynthesis (b : SchurLabel k d → ℂ) :=
  ∑ l, b l • Canonical.basis l

theorem pvSynthesis_eq (b : SchurLabel k d → ℂ) :
    Canonical.transform (pvSynthesis b) = b := by
  obtain ⟨x,rfl⟩ := Canonical.schur_bijective.2 b
  rw [pvSynthesis,Canonical.inversion]

theorem pvSynthesis_norm (b : SchurLabel k d → ℂ) :
    ∑ x, ‖pvSynthesis b x‖^2 = ∑ l, ‖b l‖^2 := by
  have he := Canonical.inner (pvSynthesis b) (pvSynthesis b)
  rw [pvSynthesis_eq] at he
  apply Complex.ofReal_injective
  simpa only [Coset.ip,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow] using he.symm

def pvAdjointInput (b : pvOutput n d) : VariableInput n d :=
  ⟨fun k => pvSynthesis (b.val k), by
    simp only [pvSynthesis_norm]
    exact b.property⟩

variable [NeZero n] [NeZero d]

def pvLabelCode (n d : ℕ) [NeZero n] [NeZero d] : Label n d ↪ Bits (pvDestSpan n d) :=
  ⟨fun l => code (SchurTrim.out l), BitCircuit.Encoding.inj.comp SchurTrim.out_injective⟩

def pvOutputState (b : pvOutput n d) :=
  ∑ k : Fin (n+1), ∑ l : SchurLabel k.val d,
    b.val k l • ket (code (SchurTrim.out (n:=n) ⟨k,l⟩))

theorem pvOutputState_eq (b : pvOutput n d) :
    SchurPadBack.dst (pvAdjointInput b) = pvOutputState b := by
  simp only [SchurPadBack.dst,pvAdjointInput,pvSynthesis_eq,pvOutputState]

theorem pvOutputState_norm (b : pvOutput n d) : ‖pvOutputState b‖ = 1 := by
  let v : Label n d → ℂ := fun i => b.val i.1 i.2
  have h := SchurCode.load_norm_sq (pvLabelCode n d) v
  rw [SignPost.load_eq,Fintype.sum_sigma,Fintype.sum_sigma] at h
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow]
  exact h.trans b.property

theorem pvDestination_norm (a : VariableInput n d) : ‖SchurPadBack.dst a‖ = 1 := by
  have h := SchurCode.load_norm_sq (pvLabelCode n d) (amp a)
  rw [SignPost.load_eq,Fintype.sum_sigma] at h
  have h' := congrArg (fun r : ℝ => r^2) (SchurPadBack.norm_amp a)
  simp only [EuclideanSpace.norm_sq_eq,one_pow] at h'
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow]
  exact h.trans h'

theorem pvAction_adjoint {hn : 2≤n} {hd : 2≤d} {A : Circuit N}
    (h : pvAction hn hd ε A) (hi : pvSourceSpan n d ≤ N) (ho : pvDestSpan n d ≤ N)
    (b : pvOutput n d) :
    ‖run (dagger A) (ReachPad ho (pvOutputState b)) -
      ReachPad hi (pvSource hd (pvAdjointInput b))‖ ≤ ε := by
  obtain ⟨_,_,hh⟩ := h
  rw [← pvOutputState_eq]
  exact (hh (pvAdjointInput b)).2

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Order
section

/-! # Word-register interpretation and the canonical Schur state used in Section 8

Only the interpretation depends on `BitCircuit.loc`. The input to the generated circuit
is a length field followed by consecutive little-endian letters. -/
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

open NandCompiler (left right bits_ext join_left join_right)
open SchurFront (variableWord variableSource zeroWord)
open PulseRoutePlace (transport transport_ket)
open TensorCall (InputWidth tableauState)

def pvOrder (n d : ℕ) : Fin (pvSourceSpan n d) ≃ Fin (InputWidth n d) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin (bits (n+1))))
    (finProdFinEquiv.symm.trans (BitCircuit.loc (Fin n) (width (Fin d))))).trans finSumFinEquiv)

theorem pvWord_order (hd : 2≤d) (k : Fin (n+1)) (x : Word k.val d) :
    variableWord hd k x ∘ pvOrder n d = pvWord hd k x := by
  rw [variableWord,pvWord]
  apply bits_ext
  · intro i
    have he : pvOrder n d (left _ _ i) = left _ _ i := by
      rw [pvOrder,left,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [Function.comp_apply,he,join_left]
    exact join_left (code k) (code (zeroWord hd k x)) i
  · intro j
    let p := BitCircuit.loc (Fin n) (width (Fin d)) (finProdFinEquiv.symm j)
    have he : pvOrder n d (right _ _ j) = right _ _ p := by
      rw [pvOrder,right,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [Function.comp_apply,he,join_right]
    exact (join_right (code k) (code (zeroWord hd k x)) p).trans
      (BitCircuit.code_loc (zeroWord hd k x) (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)

def pvOrdered (n d : ℕ) := transport (pvOrder n d).symm

theorem pvSource_order (hd : 2≤d) (x : VariableInput n d) :
    pvOrdered n d (variableSource hd x) = pvSource hd x := by
  simp only [pvOrdered,variableSource,map_sum,map_smul,transport_ket,Equiv.symm_symm,
    pvWord_order,pvSource]

variable [NeZero n] [NeZero d]

theorem pvDest_order (x : VariableInput n d) :
    tableauState x = SchurPadBack.dst x := rfl

theorem pvAction_order {hn : 2≤n} {hd : 2≤d} {A : Circuit N}
    (h : pvAction hn hd ε A) (hi : pvSourceSpan n d ≤ N) (ho : pvDestSpan n d ≤ N)
    (x : VariableInput n d) :
    ‖run A (ReachPad hi (pvOrdered n d (variableSource hd x))) -
      ReachPad ho (tableauState x)‖ ≤ ε ∧
    ‖run (dagger A) (ReachPad ho (tableauState x)) -
      ReachPad hi (pvOrdered n d (variableSource hd x))‖ ≤ ε := by
  obtain ⟨_,_,he⟩ := h
  rw [pvSource_order,pvDest_order]
  exact he x

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Save Maps
section

/-! # Saving a Schur label and replacing its standard tableau by the row-reading tableau -/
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

abbrev pvTagWidth (n : ℕ) := digits n + (n*loc n+n*loc n)
abbrev pvSavedWidth (n d : ℕ) := pvTagWidth n + span n d

theorem pvTagWidth_pos (hn : 2≤n) : 0<pvTagWidth n :=
  Nat.add_pos_left (VariableBack.keyPos hn) _

theorem pvTagWidth_fast (hf : Fast f) : Fast (fun i => pvTagWidth (f i)) :=
  nplus (digit_function_fast.comp hf)
    (nplus (nprod hf (loc_fast hf)) (nprod hf (loc_fast hf)))

def pvSaveCells (hn : 2≤n) (d : ℕ) : BinaryMap (n*VariableBack.cell n d) (n*loc n) :=
  BinaryMap.wiring (pathPos hn) (interleave (loc n) (wordAt 0 (VariableBack.cell n d))) (by
    apply interleave_safe
    intro i hi j hj
    have ht := wordAt_before 0 n (VariableBack.cell n d) i hi j
      (show j < VariableBack.cell n d by unfold VariableBack.cell;omega)
    rwa [zero_add] at ht)

theorem pvSaveCells_run (hn : 2≤n) (u : Fin n → LabelConversion.Record n d) :
    ComputesBits (pvSaveCells hn d) (SchurCode.pack (fun i => code (u i)))
      (SchurCode.pack (fun i => code (u i).1)) :=
  fun _ hx _ => VariableBack.packedRead (P:=wordAt 0 (VariableBack.cell n d)) (u:=fun i => code (u i).1)
    (fun i => (VariableBack.packedAt (u:=fun i => code (u i)) hx i).parts.1)

theorem pvSaveCells_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) :
    WordPrinted (fun j => pvSaveCells (hn j) (g j)) := by
  have hu := TMPair.unpair.fst
  have hc := VariableBack.cell_fast hf hg
  have ht := loc_fast hf
  exact ⟨nprod hf hc,nprod hf ht,fast_const 0,firstPair_fast,
    interleave_fast (ht.comp hu) (wordAt_fast (fast_const 0) (hc.comp hu))⟩

def pvSave (hn : 2≤n) (d : ℕ) : BinaryMap (span n d) (pvSavedWidth n d) :=
  let first := (pvSaveCells hn d).comp (gridMap hn d)
  ((frontMap hn d).pair (first.pair (pathMap hn d))).pair
    ((frontMap hn d).pair ((gridMap hn d).pair first))

def pvRestore (hn : 2≤n) (d : ℕ) : BinaryMap (pvSavedWidth n d) (span n d) :=
  let tag := BinaryMap.fst (pvTagWidth_pos hn) (span n d)
  let state := BinaryMap.snd (pvTagWidth n) (spanPos hn d)
  let both := BinaryMap.snd (digits n) (Nat.add_pos_left (pathPos hn) (n*loc n))
  let path := BinaryMap.snd (n*loc n) (pathPos hn)
  ((frontMap hn d).comp state).pair (((gridMap hn d).comp state).pair
    (path.comp (both.comp tag)))

theorem pvSave_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) :
    WordPrinted (fun j => pvSave (hn j) (g j)) := by
  have h₁ := frontMap_print hf hg hn
  have h₂ := gridMap_print hf hg hn
  have h₃ := (pvSaveCells_print hf hg hn).comp h₂
  exact (h₁.pair (h₃.pair (pathMap_print hf hg hn))).pair (h₁.pair (h₂.pair h₃))

theorem pvRestore_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) :
    WordPrinted (fun j => pvRestore (hn j) (g j)) := by
  have hp := nprod hf (loc_fast hf)
  have hs := VariableBack.span_fast hf hg
  have ht := pvTagWidth_fast hf
  have h₁ := WordPrinted.fst ht hs (fun j => pvTagWidth_pos (hn j))
  have h₂ := WordPrinted.snd ht hs (fun j => spanPos (hn j) _)
  have h₃ := WordPrinted.snd (digit_function_fast.comp hf) (nplus hp hp)
    (fun j => Nat.add_pos_left (pathPos (hn j)) _)
  have h₄ := WordPrinted.snd hp hp (fun j => pathPos (hn j))
  exact ((frontMap_print hf hg hn).comp h₂).pair (((gridMap_print hf hg hn).comp h₂).pair
    (h₄.comp (h₃.comp h₁)))

end FourierSchur.SmallUniform

end
end

-- Main Payload Codec
section

/-! Reversible conversion under a retained tableau header. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.MainTensor.Payload
open Model SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open BitCircuit (code width)
open TensorRows (Stream cut freq num entries totals starts ends ask updates boundaries)
open RoutingRecord (Word)
open LabelConversion (Packed)
open scoped Classical
variable {n l m k w z a d : ℕ} {v : ℕ → Bool}
  {X Y : DataBank} {f g e r b : ℕ → ℕ} {S T : ℕ → DataBank}

open NandCompiler (ket join)
open Model.Generation
open GridFlagAux Control ShuffleLift SchurControl
open TensorPayload (Support source)
open SchurFront (VariableInput)

def room (l a : ℕ) :=
  size l a + span a +
    (2 + (ledgerJoinSize (l+1) (a*a) (prec a) (prec a) + diffFee (prec a)*(a*a))) +
    (2 + (sumFee (prec a)*(a*a) + ledgerJoinSize (a*a+1) l (prec a) (prec a))) + 3

def wires (l a : ℕ) := pvTagWidth l + room l a

theorem capacity (l a : ℕ) : size l a + span a ≤ room l a := by unfold room; omega

theorem first (l a : ℕ) : pvTagWidth l + size l a ≤ wires l a :=
  Nat.add_le_add_left ((Nat.le_add_right ..).trans (capacity l a)) _

theorem last (l a : ℕ) : pvTagWidth l + span a ≤ wires l a :=
  Nat.add_le_add_left ((Nat.le_add_left ..).trans (capacity l a)) _

def convert (hl : 0<l) (ha : 2≤a) : Circuit (wires l a) :=
  widen le_rfl (carry (pvTagWidth l) (codec (forward l ha) (recover hl ha)))

theorem room_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun i => room (f i) (g i)) := by
  have hx := prec_fast hg
  have ht := nprod hg hg
  have h₁ := ledgerJoinSize_fast (nplus hf (fast_const 1)) ht hx hx
  have h₂ := ledgerJoinSize_fast (nplus ht (fast_const 1)) hf hx hx
  exact nplus (nplus (nplus (nplus (size_fast hf hg) (span_fast hg))
    (nplus (fast_const 2) (nplus h₁ (nprod (diffFee_fast hx) ht))))
    (nplus (fast_const 2) (nplus (nprod (sumFee_fast hx) ht) h₂))) (fast_const 3)

theorem wires_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun i => wires (f i) (g i)) :=
  nplus (pvTagWidth_fast hf) (room_fast hf hg)

theorem convert_print (hf : Fast f) (hg : Fast g) (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    Uniform parameters (fun i => wires (f i) (g i)) (fun i => convert (hl i) (ha i)) :=
  widen_uniform (carry_uniform (codec_print (size_fast hf hg) (span_fast hg)
    (forward_print hf hg ha) (recover_print hf hg hl ha)) (pvTagWidth_fast hf))
    (wires_fast hf hg) (fun _ => le_rfl)

theorem convert_cell [NeZero l] [NeZero a] (hl : 0<l) (ha : 2≤a) (hlt : l ≤ a^2)
    (s : Support l a ha) (x : Bits (pvTagWidth l)) :
    run (convert hl ha) (ReachPad (first l a) (ket (join x (code (digitInput s.val.2.val))))) =
      ReachPad (last l a) (ket (join x
        (labels (TensorRows.flat (TensorRows.counts (source ha s.val.1 s.val.2)))))) := by
  rw [← basisPad_eq (first l a),← basisPad_eq (last l a)]
  exact carryWiden_run _ le_rfl _ _ x _ _
    (codec_run (forward_run ha hlt s) (recover_run hl ha hlt s))

end FourierSchur.MainTensor.Payload

end
end

-- Small Uniform Chronology Positive Variable Middle Save Action
section

/-! # Exact reversible gate list for the row-reading label exchange -/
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

theorem pvSave_run (hn : 2≤n) (x : SchurTrim.Layout n d) :
    ComputesBits (pvSave hn d) (code x) (code (SchurRewrite.save x)) := by
  rcases x with ⟨t,⟨u⟩,⟨p⟩⟩
  have hh := frontMap_run hn t u p
  have hg := gridMap_run hn t u p
  have hp := pathMap_run hn t u p
  have hu := (pvSaveCells_run hn u).comp hg
  simp only [SchurRewrite.save,SchurRewrite.first,pair_join]
  exact (hh.pair (hu.pair hp)).pair (hh.pair (hg.pair hu))

theorem pvRestore_run (hn : 2≤n) (x : SchurTrim.Layout n d) :
    ComputesBits (pvRestore hn d) (code (SchurRewrite.save x)) (code x) := by
  rcases x with ⟨t,⟨u⟩,⟨p⟩⟩
  let v := fun i => (u i).1
  let H := SchurCode.pack (fun i => code (v i))
  let P := SchurCode.pack (fun i => code (p i))
  let X := join (code t) (join H P)
  let Y := page t u v
  have hu := ComputesBits.fst (pvTagWidth_pos hn) X Y
  have hv := ComputesBits.snd (spanPos hn d) X Y
  have hh := (frontMap_run hn t u v).comp hv
  have hg := (gridMap_run hn t u v).comp hv
  have ht := (ComputesBits.snd (Nat.add_pos_left (pathPos hn) (n*loc n))
    (code t) (join H P)).comp hu
  have hp := (ComputesBits.snd (pathPos hn) H P).comp ht
  simp only [SchurRewrite.save,SchurRewrite.first,pair_join]
  exact hh.pair (hg.pair hp)

abbrev pvExchangeWidth (n d : ℕ) := span n d + pvSavedWidth n d + 3

def pvExchange (hn : 2≤n) (d : ℕ) : Circuit (pvExchangeWidth n d) :=
  codec (pvSave hn d) (pvRestore hn d)

theorem pvExchangeIn (n d : ℕ) : pvDestSpan n d ≤ pvExchangeWidth n d :=
  (Nat.le_add_right ..).trans (Nat.le_add_right ..)

theorem pvExchangeOut (n d : ℕ) : pvSavedWidth n d ≤ pvExchangeWidth n d :=
  (Nat.le_add_left ..).trans (Nat.le_add_right ..)

theorem pvExchange_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) :
    Uniform parameters (fun j => pvExchangeWidth (f j) (g j)) (fun j => pvExchange (hn j) (g j)) := by
  have hs := VariableBack.span_fast hf hg
  have ht := nplus (pvTagWidth_fast hf) hs
  exact codec_print hs ht (pvSave_print hf hg hn).printed (pvRestore_print hf hg hn).printed

theorem pvExchange_cost (hn : 2≤n) (d : ℕ) :
    pvExchangeWidth n d + (pvExchange hn d).length ≤
      2*span n d+3*pvSavedWidth n d+3 := by
  have hh := codec_fee (pvSave hn d) (pvRestore hn d)
  change (pvExchange hn d).length ≤ 12*(0+0)+span n d+2*pvSavedWidth n d at hh
  unfold pvExchangeWidth
  omega

variable [NeZero n] [NeZero d]

theorem pvExchange_exact (hn : 2≤n) (x : Label n d) :
    run (pvExchange hn d) (ReachPad (pvExchangeIn n d) (ket (code (SchurTrim.out x)))) =
      ReachPad (pvExchangeOut n d) (TensorCall.targetKet x) := by
  have h := codec_run (pvSave_run hn (SchurTrim.out x)) (pvRestore_run hn (SchurTrim.out x))
  rw [SchurRewrite.bits_eq] at h
  exact h

theorem pvExchange_run (hn : 2≤n) (x : VariableInput n d) :
    run (pvExchange hn d) (ReachPad (pvExchangeIn n d) (tableauState x)) =
      ReachPad (pvExchangeOut n d) (TensorCall.staged x) := by
  rw [TensorCall.staged_sum]
  simp only [tableauState,fixedDst,map_sum,map_smul,pvExchange_exact hn]

end FourierSchur.SmallUniform

end
end

-- Main Payload Action
section

/-! Linear extension of the exact reversible occupation encoder. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.MainTensor.Payload
open Model SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open BitCircuit (code width)
open TensorRows (Stream cut freq num entries totals starts ends ask updates boundaries)
open RoutingRecord (Word)
open LabelConversion (Packed)
open scoped Classical
variable {n l m k w z a d : ℕ} {v : ℕ → Bool}
  {X Y : DataBank} {f g e r b : ℕ → ℕ} {S T : ℕ → DataBank}

open TensorPad (Pairs)
open TensorPayload (Support source)
open SchurFront (VariableInput)
open NandCompiler (ket join)

variable [NeZero l] [NeZero a]

def pairs (ha : 2 ≤ a) (x : VariableInput l a) : Space (pvTagWidth l + size l a) :=
  ∑ t : TensorPad.T l a, ∑ μ : Pairs l a, TensorPayload.coeff ha x t μ •
    ket (join (code (TensorCall.header t.val)) (code (digitInput μ.val)))

theorem exact_forward (hl : 0<l) (ha : 2 ≤ a) (hlt : l ≤ a^2) (x : VariableInput l a) :
    run (convert hl ha) (ReachPad (first l a) (pairs ha x)) =
      ReachPad (last l a) (counts ha x) := by
  rw [← table_eq ha x]
  let Y : TensorPad.T l a → Pairs l a → Space (pvTagWidth l + span a) :=
    fun t μ => ket (join (code (TensorCall.header t.val))
      (labels (TensorRows.flat (TensorRows.counts (source ha t μ)))))
  change _ = ReachPad (last l a) (∑ t, ∑ μ, TensorPayload.coeff ha x t μ • Y t μ)
  simp only [pairs,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro μ _
  by_cases hz : TensorPayload.coeff ha x t μ = 0
  · simp only [hz,zero_smul]
  let s : Support l a ha := ⟨(t,μ),x,hz⟩
  exact congrArg (TensorPayload.coeff ha x t μ • ·)
    (convert_cell hl ha hlt s (code (TensorCall.header t.val)))

theorem exact_reverse (hl : 0<l) (ha : 2 ≤ a) (hlt : l ≤ a^2) (x : VariableInput l a) :
    run (dagger (convert hl ha)) (ReachPad (last l a) (counts ha x)) =
      ReachPad (first l a) (pairs ha x) := by
  rw [← exact_forward hl ha hlt x,run_dagger,LinearIsometryEquiv.symm_apply_apply]

end FourierSchur.MainTensor.Payload

end
end

-- Main Payload Charge
section

/-! The conversion and its inverse have quasilinear gate and wire bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.MainTensor.Payload
open Model SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open BitCircuit (code width)
open TensorRows (Stream cut freq num entries totals starts ends ask updates boundaries)
open RoutingRecord (Word)
open LabelConversion (Packed)
open scoped Classical
variable {n l m k w z a d : ℕ} {v : ℕ → Bool}
  {X Y : DataBank} {f g e r b : ℕ → ℕ} {S T : ℕ → DataBank}

theorem key_le (ha : 2 ≤ a) (hlt : l ≤ a^2) :
    pvTagWidth l ≤ 10*units a := by
  rw [sq] at hlt
  have hm : 0<a*a := by positivity
  have h₁ := log_le a (show l+1 ≤ 4*(a*a) by omega)
  have h₂ := log_le a (show l ≤ 4*(a*a) by omega)
  have hu : scale a ≤ units a :=
    (Nat.le_mul_of_pos_left _ hm).trans (units_cover a)
  have hh : l*VariableBack.loc l ≤ 4*units a := by
    refine (Nat.mul_le_mul hlt (show VariableBack.loc l ≤ 4*scale a by
      unfold VariableBack.loc; omega)).trans ?_
    exact (show _ = 4*(a*a*scale a) by ring).le.trans (Nat.mul_le_mul_left _ (units_cover a))
  change SmallValid.bits (l+1)+(l*VariableBack.loc l+l*VariableBack.loc l) ≤ _
  omega

theorem fees (hl : 0<l) (ha : 2 ≤ a) (hlt : l ≤ a^2) :
    (forward l ha).count + (recover hl ha).count ≤ 21231*units a := by
  rw [sq] at hlt
  have hm : 0<a*a := by positivity
  have hx := (ledgerJoin_bound (m:=l+1) (k:=a*a) (by omega) (prec a) (prec a)).trans
    (join_le ha (by omega))
  have hy := (ledgerJoin_bound (m:=a*a+1) (k:=l) (by omega) (prec a) (prec a)).trans
    (join_le ha (by omega))
  have hp := units_pos ha
  have ho := other a
  simp only [forward,recover]
  omega

theorem billed (hl : 0<l) (ha : 2 ≤ a) (hlt : l ≤ a^2) :
    wires l a + (convert hl ha).length ≤ 280000 * units a := by
  have hu := units_pos ha
  have ht := key_le ha hlt
  have hw := space_le ha hlt
  have hf := fees hl ha hlt
  have hd : room l a = size l a + span a + (forward l ha).count + (recover hl ha).count + 3 := rfl
  have hc := codec_fee (forward l ha) (recover hl ha)
  have hcost (n b : ℕ) (c : Circuit n) :
      (widen le_rfl (SchurControl.carry b c)).length = c.length := by
    rw [widen_length,SchurControl.carry,Control.place_length]
  have hd' : (convert hl ha).length = (codec (forward l ha) (recover hl ha)).length :=
    hcost _ (pvTagWidth l) _
  rw [hd',wires,hd]
  omega

theorem billed_reverse (hl : 0<l) (ha : 2 ≤ a) (hlt : l ≤ a^2) :
    wires l a + (dagger (convert hl ha)).length ≤ 280000 * units a := by
  rw [dagger_cost]
  exact billed hl ha hlt

end FourierSchur.MainTensor.Payload

end
end

-- Small Uniform Chronology Positive Variable Middle Parallel
section

/-! # One inverse Schur call on all saved tableau blocks -/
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
open TensorCall (single store block block_norm staged)
variable [NeZero n] [NeZero d]

def pvEncoded (hd : 2≤d) (x : VariableInput n d) :=
  ∑ r : Key n, store r (pvOrdered n d (fixedSrc hd r.1 (TensorCall.block x r)))

omit [NeZero d] in
theorem pvEncoded_eq (hd : 2≤d) (x : VariableInput n d) :
    pvEncoded hd x =
      ∑ r : Key n, ∑ y : Word r.1.val d, TensorCall.block x r y •
        ket (join (code (TensorCall.header r)) (pvWord hd r.1 y)) := by
  simp only [pvEncoded,pvOrdered,fixedSrc,map_sum,map_smul,transport_ket,Equiv.symm_symm,
    pvWord_order,TensorCall.store_ket]

theorem pvParallel_fixed (hd : 2≤d) {C : Circuit N} (hi : pvSourceSpan n d ≤ N)
    (ho : pvDestSpan n d ≤ N)
    (he : ∀ x : VariableInput n d,
      ‖run C (ReachPad ho (tableauState x)) - ReachPad hi (pvOrdered n d (variableSource hd x))‖ ≤ δ)
    (k : Fin (n+1)) (y : Word k.val d → ℂ) :
    ‖run C (ReachPad ho (fixedDst k y)) - ReachPad hi (pvOrdered n d (fixedSrc hd k y))‖ ≤
      δ*‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Word k.val d))‖ := by
  let w : EuclideanSpace ℂ (Word k.val d) := WithLp.toLp 2 y
  by_cases hw : ‖w‖=0
  · have hy : y=0 := congrArg WithLp.ofLp (norm_eq_zero.mp hw)
    subst y
    simp [fixedDst,fixedSrc]
  let z : ℂ := (‖w‖:ℂ)⁻¹
  have hz : ‖z‖ = ‖w‖⁻¹ := by simp [z]
  have hm : ‖z • w‖ = 1 := by rw [norm_smul,hz,inv_mul_cancel₀ hw]
  have h₁ : ∑ j, ∑ x, ‖single k (z • y) j x‖^2 = 1 := by
    rw [TensorCall.single_norm]
    have h := congrArg (fun t : ℝ => t^2) hm
    rw [EuclideanSpace.norm_sq_eq,one_pow] at h
    exact h
  have h₂ := he ⟨single k (z • y),h₁⟩
  rw [TensorCall.single_dst,TensorCall.single_src,TensorCall.fixed_dst_smul,
    TensorCall.fixed_src_smul,map_smul,map_smul,map_smul,map_smul,← smul_sub,norm_smul,hz] at h₂
  rw [mul_comm]
  exact (inv_mul_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw))).mp h₂

theorem pvParallel (hd : 2≤d) (hδ : 0≤δ) {C : Circuit N}
    (hi : pvSourceSpan n d ≤ N) (ho : pvDestSpan n d ≤ N)
    (he : ∀ x : VariableInput n d,
      ‖run C (ReachPad ho (tableauState x)) - ReachPad hi (pvOrdered n d (variableSource hd x))‖ ≤ δ)
    (x : VariableInput n d) :
    ‖run (carry (width (Header n)) C) (ReachPad (Nat.add_le_add_left ho (width (Header n))) (staged x)) -
      ReachPad (Nat.add_le_add_left hi (width (Header n))) (pvEncoded hd x)‖ ≤ δ := by
  let y := fun r : Key n => pvOrdered n d (fixedSrc hd r.1 (TensorCall.block x r))
  let z := fun r : Key n => fixedDst r.1 (TensorCall.block x r)
  let v := fun r : Key n => run C (ReachPad ho (z r)) - ReachPad hi (y r)
  have hp (r : Key n) :
      run (carry (width (Header n)) C)
        (ReachPad (Nat.add_le_add_left ho (width (Header n))) (store r (z r))) -
      ReachPad (Nat.add_le_add_left hi (width (Header n))) (store r (y r)) = store r (v r) := by
    unfold store v carry
    rw [Reach.pad_front ho,Reach.pad_front hi,ShuffleLift.slot_run,map_sub]
  apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
  have h₁ : staged x = ∑ r : Key n, store r (z r) := rfl
  have h₂ : pvEncoded hd x = ∑ r : Key n, store r (y r) := rfl
  rw [h₁,h₂]
  simp only [map_sum,← Finset.sum_sub_distrib,hp]
  rw [TensorCall.norm_store]
  calc
    _ ≤ ∑ r : Key n, δ^2 * (∑ u, ‖TensorCall.block x r u‖^2) := by
      refine Finset.sum_le_sum fun r _ => ?_
      have hh := pvParallel_fixed hd hi ho he r.1 (TensorCall.block x r)
      have hb := pow_le_pow_left₀ (norm_nonneg _) hh 2
      rw [mul_pow,EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (TensorCall.block x r) : EuclideanSpace ℂ _)] at hb
      exact hb
    _ = δ^2 := by rw [← Finset.mul_sum,block_norm,mul_one]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Encoder
section

/-! # Coherent two-call encoder and its adjoint with the same saved shape -/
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

abbrev pvEncodedWidth (n d : ℕ) := pvTagWidth n + pvSourceSpan n d

abbrev pvEncoderWidth (n d N : ℕ) := N+pvExchangeWidth n d+(pvTagWidth n+N)

def pvEncoder (hn : 2≤n) (d : ℕ) (C : Circuit N) : Circuit (pvEncoderWidth n d N) :=
  pvTie (pvTie C (pvExchange hn d)) (carry (pvTagWidth n) (dagger C))

theorem pvEncoderIn (hi : pvSourceSpan n d ≤ N) : pvSourceSpan n d ≤ pvEncoderWidth n d N :=
  (hi.trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)

theorem pvEncoderOut (hi : pvSourceSpan n d ≤ N) : pvEncodedWidth n d ≤ pvEncoderWidth n d N :=
  (Nat.add_le_add_left hi (pvTagWidth n)).trans (Nat.le_add_left ..)

theorem pvEncoder_print {A : ∀ i, Circuit (h i)}
    (hf : Fast f) (hg : Fast g) (hn : ∀ i, 2≤f i)
    (ha : Uniform parameters h A) :
    Uniform parameters (fun i => pvEncoderWidth (f i) (g i) (h i))
      (fun i => pvEncoder (hn i) (g i) (A i)) :=
  pvTie_print (pvTie_print ha (pvExchange_print hf hg hn))
    (carry_uniform (TMAdjoint.uniform_dagger ha) (pvTagWidth_fast hf))

theorem pvEncoder_length (hn : 2≤n) (d : ℕ) (C : Circuit N) :
    (pvEncoder hn d C).length = 2*C.length + (pvExchange hn d).length := by
  rw [pvEncoder,pvTie_length,pvTie_length,SchurControl.length,pvDagger_length]
  omega

variable [NeZero n] [NeZero d]

theorem pvExchange_comp (hn : 2≤n) (hd : 2≤d) {C : Circuit N}
    (hi : pvSourceSpan n d ≤ N) (ho : pvDestSpan n d ≤ N)
    (x : VariableInput n d)
    (he : ‖run C (ReachPad hi (pvSource hd x)) - ReachPad ho (tableauState x)‖ ≤ δ) :
    ‖run (pvTie C (pvExchange hn d))
        (ReachPad (hi.trans (Nat.le_add_right ..)) (pvSource hd x)) -
      ReachPad ((pvExchangeOut n d).trans (Nat.le_add_left ..)) (TensorCall.staged x)‖ ≤ δ := by
  have hz : ‖run (pvExchange hn d) (ReachPad (pvExchangeIn n d) (tableauState x)) -
      ReachPad (pvExchangeOut n d) (TensorCall.staged x)‖ ≤ 0 := by
    rw [pvExchange_run,sub_self,norm_zero]
  have hh := pvTie_error (hi.trans (Nat.le_add_right ..))
    ((pvExchangeOut n d).trans (Nat.le_add_left ..)) he hz
  rw [add_zero] at hh
  exact hh

theorem pvEncoder_run (hn : 2≤n) (hd : 2≤d) (hδ : 0≤δ) {C : Circuit N}
    (hi : pvSourceSpan n d ≤ N) (ho : pvDestSpan n d ≤ N)
    (he : pvAction hn hd δ C) (x : VariableInput n d) :
    ‖run (pvEncoder hn d C) (ReachPad (pvEncoderIn hi) (pvSource hd x)) -
      ReachPad (pvEncoderOut hi) (pvEncoded hd x)‖ ≤ 2*δ := by
  have hx := (pvAction_order he hi ho x).1
  rw [pvSource_order] at hx
  have hu := pvExchange_comp hn hd hi ho x hx
  have hv := pvParallel hd hδ (C:=dagger C) hi ho
    (fun z => (pvAction_order he hi ho z).2) x
  have hh := pvTie_error (pvEncoderIn hi) (pvEncoderOut hi) hu hv
  rw [← two_mul] at hh
  exact hh

theorem pvEncoder_reverse (hn : 2≤n) (hd : 2≤d) (hδ : 0≤δ) {C : Circuit N}
    (hi : pvSourceSpan n d ≤ N) (ho : pvDestSpan n d ≤ N)
    (he : pvAction hn hd δ C) (x : VariableInput n d) :
    ‖run (dagger (pvEncoder hn d C)) (ReachPad (pvEncoderOut hi) (pvEncoded hd x)) -
      ReachPad (pvEncoderIn hi) (pvSource hd x)‖ ≤ 2*δ := by
  rw [run_dagger,← (run (pvEncoder hn d C)).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact pvEncoder_run hn hd hδ hi ho he x

end FourierSchur.SmallUniform

end
end

-- Main Bundle Row Cell
section

/-! # Computing each row tag from the length and saved row-major cell -/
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

abbrev mbInWidth (l a : ℕ) := pvTagWidth l + mbInput l a
def mbRowPort (l i : ℕ) := wordAt (0+bits (l+1)) (loc l) i
def mbRowBits (l i : ℕ) := zeroHigh (pvTagWidth l) (bits l) (mbRowPort l i)
def mbCompare (l : ℕ) := 1+7*bits (l+1)
def mbMoves (l : ℕ) := pvTagWidth l+2+mbCompare l
def mbFlag (l : ℕ) := pvTagWidth l+2+7*bits (l+1)
def mbCellFee (l a : ℕ) := 2+(mbCompare l+4*bits (a+1))

theorem mbLoc (l : ℕ) : pvTagWidth l = bits (l+1) + (l*loc l + l*loc l) := rfl

theorem mbTag_pos' (hl : 0<l) : 0<bits (l+1) :=
  Nat.clog_pos (by decide) (by omega)

theorem mbHead_pos (hl : 0<l) : 0<pvTagWidth l :=
  Nat.add_pos_left (mbTag_pos' hl) _

theorem mbRow_ready (i : Fin l) :
    Accepts (mbMoves l) (bits (a+1)) (mbRowBits l i.val) := by
  have h := wordAt_before (0+bits (l+1)) l (loc l) i.val i.isLt
  have hm : 0 + bits (l+1) + l*loc l ≤ mbMoves l := by
    rw [mbMoves,mbLoc]
    omega
  exact zeroHigh_safe (by unfold mbMoves; omega)
    (fun j hj => (h _ (hj.trans_le (Nat.le_add_right ..))).trans_le hm) _

def mbTagCell (ha : 2≤a) (i : Fin l) : BinaryMap (pvTagWidth l) (bits (a+1)) where
  count := mbCellFee l a
  rows := concatAt 2 firstPair (concatAt (mbCompare l)
    (compareRows (pvTagWidth l+2) (fixedWord (pvTagWidth l) i.val) id)
    (moveRows (mbMoves l) (mbFlag l) (mbRowBits l i.val) (fixedWord (pvTagWidth l) a)))
  out := moved (mbMoves l)
  pos := mbTag_pos ha
  safe := by
    apply concat_safe (firstPair_safe _)
    apply concat_safe (compare_safe (fixedWord_safe _ _ _) ?_)
    · exact move_safe (mbRow_ready i)
        ((fixedWord_safe _ _ _).weaken (Nat.le_add_right ..))
        (by unfold mbFlag; omega)
    · exact fun j hj => hj.trans_le ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  ready := by
    rw [mbCellFee,←Nat.add_assoc,←Nat.add_assoc]
    exact moved_before _ _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Encoder Program
section

/-! # One machine for both directions of the two-call Schur stage in Figure 4 -/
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

abbrev pvEncoderSpace (B : pvParameter → ℕ) (x : pvParameter) :=
  pvEncoderWidth (max 2 x.1) (max 2 x.2.1) (pvProgramWidth B x)

def pvEncoderProgram (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (x : pvParameter) :
    Circuit (pvEncoderSpace B x) :=
  pvEncoder (le_max_left _ _) (max 2 x.2.1) (pvProgram U x)

theorem pvEncoder_uniform (hu : Uniform params (fun x => W x.1+B x) U) :
    Uniform params (pvEncoderSpace B) (pvEncoderProgram U) ∧
    Uniform params (pvEncoderSpace B) (fun x => dagger (pvEncoderProgram U x)) := by
  suffices h : Uniform params (pvEncoderSpace B) (pvEncoderProgram U) from
    ⟨h,TMAdjoint.uniform_dagger h⟩
  apply pvRepack
  have he := pvUnpack (pvProgram_uniform hu)
  have hh := pvEncoder_print pvN_fast pvD_fast pvN_pos he
  exact hh

def pvEncodingAction (hn : 2≤n) (hd : 2≤d) (δ : ℝ) (A : Circuit N) : Prop :=
  let _ : NeZero n := ⟨by omega⟩
  let _ : NeZero d := ⟨by omega⟩
  ∃ (hi : pvSourceSpan n d ≤ N) (ho : pvEncodedWidth n d ≤ N), ∀ x : VariableInput n d,
    ‖run A (ReachPad hi (pvSource hd x)) - ReachPad ho (pvEncoded hd x)‖ ≤ δ ∧
    ‖run (dagger A) (ReachPad ho (pvEncoded hd x)) - ReachPad hi (pvSource hd x)‖ ≤ δ

def pvEncoderExtra (hn : 2≤n) (hd : 2≤d) (q : ℕ) :=
  2*pvOutside hn hd q + (pvExchange hn d).length

theorem pvEncode_at (hn : 2≤n) (hd : 2≤d) (hδ : 0≤δ)
    {C : Circuit N} (hc : pvAction hn hd δ C) :
    pvEncodingAction hn hd (2*δ) (pvEncoder hn d C) := by
  let _ : NeZero n := ⟨by omega⟩
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨hi,ho,he⟩ := hc
  have h : pvAction hn hd δ C := ⟨hi,ho,he⟩
  exact ⟨pvEncoderIn hi,pvEncoderOut hi,fun x =>
    ⟨pvEncoder_run hn hd hδ hi ho h x,pvEncoder_reverse hn hd hδ hi ho h x⟩⟩

theorem pvEncoderProgram_action (hn : 2≤n) (hd : 2≤d) (hq : 10≤q) (ho : pvOracle U)
    (he : 1/(q:ℝ) ≤ δ) : pvEncodingAction hn hd (2*δ) (pvEncoderProgram U (n,d,q)) := by
  have hc := pvProgram_run hn hd hq ho he
  have hz : 0≤δ := (by positivity : (0:ℝ) ≤ 1/q).trans he
  have hu : ∀ x y (hx : 2≤x), x=n → y=d →
      pvEncodingAction hn hd (2*δ) (pvEncoder hx y (pvProgram U (n,d,q))) := by
    rintro x y hx rfl rfl
    exact pvEncode_at hn hd hz hc
  exact hu _ _ (le_max_left _ _) (max_eq_right hn) (max_eq_right hd)

theorem pvEncoderProgram_length (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) :
    (pvEncoderProgram U (n,d,q)).length =
      2*(U (n,d,3*q)).length + pvEncoderExtra hn hd q := by
  have hu : ∀ x y (hx : 2≤x), x=n → y=d →
      (pvEncoder hx y (pvProgram U (n,d,q))).length =
        2*(U (n,d,3*q)).length + pvEncoderExtra hn hd q := by
    rintro x y hx rfl rfl
    rw [pvEncoder_length,pvProgram_length hn hd hq,pvEncoderExtra]
    omega
  exact hu _ _ (le_max_left _ _) (max_eq_right hn) (max_eq_right hd)

end FourierSchur.SmallUniform

end
end
