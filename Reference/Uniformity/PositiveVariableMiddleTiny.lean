import Reference.Uniformity.PositiveVariableMiddleSplit
import Reference.Encodings.RectCorner
import Reference.CircuitPrimitives.PulseCompactPhysical
import Reference.SchurTransform.MultisetShuffles
import Reference.Uniformity.CosetBack
import Reference.ExteriorPowers.WireOperations
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.Uniformity.RefinementAmplify
import Reference.QueryCircuits.QueryScanSort

-- Small Uniform Chronology Positive Variable Middle Tiny
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem pvTiny_in (d : ℕ) : pvSourceSpan 1 d ≤ pvTinyWidth d := by sorry

theorem pvTiny_out (d : ℕ) : pvDestSpan 1 d ≤ pvTinyWidth d := by sorry

theorem pvTiny_bound (hd : 2≤d) : pvTinyWidth d ≤ 2*GateBounds.bits d := by sorry

theorem pvTiny_print (hf : Fast f) :
    Uniform parameters (fun i => pvTinyWidth (f i)) (fun _ => []) := by sorry

def pvTiny (x : pvParameter) : Circuit (pvTinyWidth x.2.1) := []

theorem pvTiny_uniform :
    Uniform params (fun x => pvTinyWidth x.2.1) pvTiny := by sorry

theorem pvTiny_exact [NeZero d] (hd : 2≤d) (q : ℕ) (a : VariableInput 1 d) :
    run (pvTiny (1,d,q)) (ReachPad (pvTiny_in d) (pvSource hd a)) =
      ReachPad (pvTiny_out d) (SchurPadBack.dst a) ∧
    run (dagger (pvTiny (1,d,q))) (ReachPad (pvTiny_out d) (SchurPadBack.dst a)) =
      ReachPad (pvTiny_in d) (pvSource hd a) := by sorry

theorem pvLemma31_tiny :
    Uniform params (fun x => pvTinyWidth x.2.1) pvTiny ∧
    Uniform params (fun x => pvTinyWidth x.2.1) (fun x => dagger (pvTiny x)) ∧
    ∀ d q : ℕ, ∀ [NeZero d] (hd : 2≤d), pvTinyWidth d ≤ 2*GateBounds.bits d ∧
      (pvTiny (1,d,q)).length = 0 ∧ ∀ a : VariableInput 1 d,
      run (pvTiny (1,d,q)) (ReachPad (pvTiny_in d) (pvSource hd a)) =
        ReachPad (pvTiny_out d) (SchurPadBack.dst a) ∧
      run (dagger (pvTiny (1,d,q))) (ReachPad (pvTiny_out d) (SchurPadBack.dst a)) =
        ReachPad (pvTiny_in d) (pvSource hd a) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Inverse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Canonical.transform (pvSynthesis b) = b := by sorry

theorem pvSynthesis_norm (b : SchurLabel k d → ℂ) :
    ∑ x, ‖pvSynthesis b x‖^2 = ∑ l, ‖b l‖^2 := by sorry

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
    SchurPadBack.dst (pvAdjointInput b) = pvOutputState b := by sorry

theorem pvOutputState_norm (b : pvOutput n d) : ‖pvOutputState b‖ = 1 := by sorry

theorem pvDestination_norm (a : VariableInput n d) : ‖SchurPadBack.dst a‖ = 1 := by sorry

theorem pvAction_adjoint {hn : 2≤n} {hd : 2≤d} {A : Circuit N}
    (h : pvAction hn hd ε A) (hi : pvSourceSpan n d ≤ N) (ho : pvDestSpan n d ≤ N)
    (b : pvOutput n d) :
    ‖run (dagger A) (ReachPad ho (pvOutputState b)) -
      ReachPad hi (pvSource hd (pvAdjointInput b))‖ ≤ ε := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    variableWord hd k x ∘ pvOrder n d = pvWord hd k x := by sorry

def pvOrdered (n d : ℕ) := transport (pvOrder n d).symm

theorem pvSource_order (hd : 2≤d) (x : VariableInput n d) :
    pvOrdered n d (variableSource hd x) = pvSource hd x := by sorry

variable [NeZero n] [NeZero d]

theorem pvDest_order (x : VariableInput n d) :
    tableauState x = SchurPadBack.dst x := by sorry

theorem pvAction_order {hn : 2≤n} {hd : 2≤d} {A : Circuit N}
    (h : pvAction hn hd ε A) (hi : pvSourceSpan n d ≤ N) (ho : pvDestSpan n d ≤ N)
    (x : VariableInput n d) :
    ‖run A (ReachPad hi (pvOrdered n d (variableSource hd x))) -
      ReachPad ho (tableauState x)‖ ≤ ε ∧
    ‖run (dagger A) (ReachPad ho (tableauState x)) -
      ReachPad hi (pvOrdered n d (variableSource hd x))‖ ≤ ε := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Save Maps
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem pvTagWidth_pos (hn : 2≤n) : 0<pvTagWidth n := by sorry

theorem pvTagWidth_fast (hf : Fast f) : Fast (fun i => pvTagWidth (f i)) := by sorry

def pvSaveCells (hn : 2≤n) (d : ℕ) : BinaryMap (n*VariableBack.cell n d) (n*loc n) :=
  BinaryMap.wiring (pathPos hn) (interleave (loc n) (wordAt 0 (VariableBack.cell n d))) (by
    apply interleave_safe
    intro i hi j hj
    have ht := wordAt_before 0 n (VariableBack.cell n d) i hi j
      (show j < VariableBack.cell n d by unfold VariableBack.cell;omega)
    rwa [zero_add] at ht)

theorem pvSaveCells_run (hn : 2≤n) (u : Fin n → LabelConversion.Record n d) :
    ComputesBits (pvSaveCells hn d) (SchurCode.pack (fun i => code (u i)))
      (SchurCode.pack (fun i => code (u i).1)) := by sorry

theorem pvSaveCells_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) :
    WordPrinted (fun j => pvSaveCells (hn j) (g j)) := by sorry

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
    WordPrinted (fun j => pvSave (hn j) (g j)) := by sorry

theorem pvRestore_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) :
    WordPrinted (fun j => pvRestore (hn j) (g j)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Payload Codec
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem capacity (l a : ℕ) : size l a + span a ≤ room l a := by sorry

theorem first (l a : ℕ) : pvTagWidth l + size l a ≤ wires l a := by sorry

theorem last (l a : ℕ) : pvTagWidth l + span a ≤ wires l a := by sorry

def convert (hl : 0<l) (ha : 2≤a) : Circuit (wires l a) :=
  widen le_rfl (carry (pvTagWidth l) (codec (forward l ha) (recover hl ha)))

theorem room_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun i => room (f i) (g i)) := by sorry

theorem wires_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun i => wires (f i) (g i)) := by sorry

theorem convert_print (hf : Fast f) (hg : Fast g) (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    Uniform parameters (fun i => wires (f i) (g i)) (fun i => convert (hl i) (ha i)) := by sorry

theorem convert_cell [NeZero l] [NeZero a] (hl : 0<l) (ha : 2≤a) (hlt : l ≤ a^2)
    (s : Support l a ha) (x : Bits (pvTagWidth l)) :
    run (convert hl ha) (ReachPad (first l a) (ket (join x (code (digitInput s.val.2.val))))) =
      ReachPad (last l a) (ket (join x
        (labels (TensorRows.flat (TensorRows.counts (source ha s.val.1 s.val.2)))))) := by sorry

end FourierSchur.MainTensor.Payload

end
end

-- Small Uniform Chronology Positive Variable Middle Save Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ComputesBits (pvSave hn d) (code x) (code (SchurRewrite.save x)) := by sorry

theorem pvRestore_run (hn : 2≤n) (x : SchurTrim.Layout n d) :
    ComputesBits (pvRestore hn d) (code (SchurRewrite.save x)) (code x) := by sorry

abbrev pvExchangeWidth (n d : ℕ) := span n d + pvSavedWidth n d + 3

def pvExchange (hn : 2≤n) (d : ℕ) : Circuit (pvExchangeWidth n d) :=
  codec (pvSave hn d) (pvRestore hn d)

theorem pvExchangeIn (n d : ℕ) : pvDestSpan n d ≤ pvExchangeWidth n d := by sorry

theorem pvExchangeOut (n d : ℕ) : pvSavedWidth n d ≤ pvExchangeWidth n d := by sorry

theorem pvExchange_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) :
    Uniform parameters (fun j => pvExchangeWidth (f j) (g j)) (fun j => pvExchange (hn j) (g j)) := by sorry

theorem pvExchange_cost (hn : 2≤n) (d : ℕ) :
    pvExchangeWidth n d + (pvExchange hn d).length ≤
      2*span n d+3*pvSavedWidth n d+3 := by sorry

variable [NeZero n] [NeZero d]

theorem pvExchange_exact (hn : 2≤n) (x : Label n d) :
    run (pvExchange hn d) (ReachPad (pvExchangeIn n d) (ket (code (SchurTrim.out x)))) =
      ReachPad (pvExchangeOut n d) (TensorCall.targetKet x) := by sorry

theorem pvExchange_run (hn : 2≤n) (x : VariableInput n d) :
    run (pvExchange hn d) (ReachPad (pvExchangeIn n d) (tableauState x)) =
      ReachPad (pvExchangeOut n d) (TensorCall.staged x) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Payload Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ReachPad (last l a) (counts ha x) := by sorry

theorem exact_reverse (hl : 0<l) (ha : 2 ≤ a) (hlt : l ≤ a^2) (x : VariableInput l a) :
    run (dagger (convert hl ha)) (ReachPad (last l a) (counts ha x)) =
      ReachPad (first l a) (pairs ha x) := by sorry

end FourierSchur.MainTensor.Payload

end
end

-- Main Payload Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    pvTagWidth l ≤ 10*units a := by sorry

theorem fees (hl : 0<l) (ha : 2 ≤ a) (hlt : l ≤ a^2) :
    (forward l ha).count + (recover hl ha).count ≤ 21231*units a := by sorry

theorem billed (hl : 0<l) (ha : 2 ≤ a) (hlt : l ≤ a^2) :
    wires l a + (convert hl ha).length ≤ 280000 * units a := by sorry

theorem billed_reverse (hl : 0<l) (ha : 2 ≤ a) (hlt : l ≤ a^2) :
    wires l a + (dagger (convert hl ha)).length ≤ 280000 * units a := by sorry

end FourierSchur.MainTensor.Payload

end
end

-- Small Uniform Chronology Positive Variable Middle Parallel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        ket (join (code (TensorCall.header r)) (pvWord hd r.1 y)) := by sorry

theorem pvParallel_fixed (hd : 2≤d) {C : Circuit N} (hi : pvSourceSpan n d ≤ N)
    (ho : pvDestSpan n d ≤ N)
    (he : ∀ x : VariableInput n d,
      ‖run C (ReachPad ho (tableauState x)) - ReachPad hi (pvOrdered n d (variableSource hd x))‖ ≤ δ)
    (k : Fin (n+1)) (y : Word k.val d → ℂ) :
    ‖run C (ReachPad ho (fixedDst k y)) - ReachPad hi (pvOrdered n d (fixedSrc hd k y))‖ ≤
      δ*‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Word k.val d))‖ := by sorry

theorem pvParallel (hd : 2≤d) (hδ : 0≤δ) {C : Circuit N}
    (hi : pvSourceSpan n d ≤ N) (ho : pvDestSpan n d ≤ N)
    (he : ∀ x : VariableInput n d,
      ‖run C (ReachPad ho (tableauState x)) - ReachPad hi (pvOrdered n d (variableSource hd x))‖ ≤ δ)
    (x : VariableInput n d) :
    ‖run (carry (width (Header n)) C) (ReachPad (Nat.add_le_add_left ho (width (Header n))) (staged x)) -
      ReachPad (Nat.add_le_add_left hi (width (Header n))) (pvEncoded hd x)‖ ≤ δ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Encoder
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem pvEncoderIn (hi : pvSourceSpan n d ≤ N) : pvSourceSpan n d ≤ pvEncoderWidth n d N := by sorry

theorem pvEncoderOut (hi : pvSourceSpan n d ≤ N) : pvEncodedWidth n d ≤ pvEncoderWidth n d N := by sorry

theorem pvEncoder_print {A : ∀ i, Circuit (h i)}
    (hf : Fast f) (hg : Fast g) (hn : ∀ i, 2≤f i)
    (ha : Uniform parameters h A) :
    Uniform parameters (fun i => pvEncoderWidth (f i) (g i) (h i))
      (fun i => pvEncoder (hn i) (g i) (A i)) := by sorry

theorem pvEncoder_length (hn : 2≤n) (d : ℕ) (C : Circuit N) :
    (pvEncoder hn d C).length = 2*C.length + (pvExchange hn d).length := by sorry

variable [NeZero n] [NeZero d]

theorem pvExchange_comp (hn : 2≤n) (hd : 2≤d) {C : Circuit N}
    (hi : pvSourceSpan n d ≤ N) (ho : pvDestSpan n d ≤ N)
    (x : VariableInput n d)
    (he : ‖run C (ReachPad hi (pvSource hd x)) - ReachPad ho (tableauState x)‖ ≤ δ) :
    ‖run (pvTie C (pvExchange hn d))
        (ReachPad (hi.trans (Nat.le_add_right ..)) (pvSource hd x)) -
      ReachPad ((pvExchangeOut n d).trans (Nat.le_add_left ..)) (TensorCall.staged x)‖ ≤ δ := by sorry

theorem pvEncoder_run (hn : 2≤n) (hd : 2≤d) (hδ : 0≤δ) {C : Circuit N}
    (hi : pvSourceSpan n d ≤ N) (ho : pvDestSpan n d ≤ N)
    (he : pvAction hn hd δ C) (x : VariableInput n d) :
    ‖run (pvEncoder hn d C) (ReachPad (pvEncoderIn hi) (pvSource hd x)) -
      ReachPad (pvEncoderOut hi) (pvEncoded hd x)‖ ≤ 2*δ := by sorry

theorem pvEncoder_reverse (hn : 2≤n) (hd : 2≤d) (hδ : 0≤δ) {C : Circuit N}
    (hi : pvSourceSpan n d ≤ N) (ho : pvDestSpan n d ≤ N)
    (he : pvAction hn hd δ C) (x : VariableInput n d) :
    ‖run (dagger (pvEncoder hn d C)) (ReachPad (pvEncoderOut hi) (pvEncoded hd x)) -
      ReachPad (pvEncoderIn hi) (pvSource hd x)‖ ≤ 2*δ := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Row Cell
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem mbLoc (l : ℕ) : pvTagWidth l = bits (l+1) + (l*loc l + l*loc l) := by sorry

theorem mbTag_pos' (hl : 0<l) : 0<bits (l+1) := by sorry

theorem mbHead_pos (hl : 0<l) : 0<pvTagWidth l := by sorry

theorem mbRow_ready (i : Fin l) :
    Accepts (mbMoves l) (bits (a+1)) (mbRowBits l i.val) := by sorry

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
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Uniform params (pvEncoderSpace B) (fun x => dagger (pvEncoderProgram U x)) := by sorry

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
    pvEncodingAction hn hd (2*δ) (pvEncoder hn d C) := by sorry

theorem pvEncoderProgram_action (hn : 2≤n) (hd : 2≤d) (hq : 10≤q) (ho : pvOracle U)
    (he : 1/(q:ℝ) ≤ δ) : pvEncodingAction hn hd (2*δ) (pvEncoderProgram U (n,d,q)) := by sorry

theorem pvEncoderProgram_length (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) :
    (pvEncoderProgram U (n,d,q)).length =
      2*(U (n,d,3*q)).length + pvEncoderExtra hn hd q := by sorry

end FourierSchur.SmallUniform

end
end
