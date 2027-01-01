import Reference.MatrixMultiplication.Bill

-- Small Uniform Chronology Positive Scan Sweep TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniformly printing the shared folds and interleaving their outputs -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open NandCompiler (ket join)
open BitCircuit (code width)
open CBuildBase (Tick Time Power Powers SlotState SiteInfo RawInput)
open CBuildLists (Half Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
variable {n d w k m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

namespace PS

theorem seed_print (hf : Fast f) (hg : Fast g) : BinaryPrinted (fun q => seed (f q) (g q)) := by sorry

theorem walk_print (hf : Fast f) (hg : Fast g) (hm : ∀ q, 0<f q) (b : Bool) :
    BinaryPrinted (fun q => walk (hm q) (g q) b) := by sorry

theorem stageBank_fast (hf : Fast f) (hg : Fast g) (b : Bool) :
    BinaryBank (fun q => stageBank (f q) (g q) b) := by sorry

theorem sweep_print (hf : Fast f) (hg : Fast g) (hm : ∀ q, 0<f q) (b : Bool) :
    BinaryPrinted (fun q => sweep (hm q) (g q) b) := by sorry

def splitOne (hm : 0<m) (L i : ℕ) :=
  let p := positiveAt (half_pos L) hm i
  let w := m*positiveHalfWidth L
  let hw := Nat.mul_pos hm (half_pos L)
  (p.comp (BinaryMap.fst hw w)).pair (p.comp (BinaryMap.snd w hw))

def zip (hm : 0<m) (L : ℕ) := positiveTab (splitOne hm L) hm

theorem splitOne_run (hm : 0<m) (x : RawInput m L) (i : Fin m) :
    ComputesBits (splitOne hm L i.val) (join (sweepBits x false) (sweepBits x true))
      (positiveContextBits (positiveContexts x i)) := by sorry

theorem zip_run (hm : 0<m) (x : RawInput m L) :
    ComputesBits (zip hm L) (join (sweepBits x false) (sweepBits x true))
      (positiveContextsBits (positiveContexts x)) := by sorry

theorem splitOne_print (hf : Fast f) (hg : Fast g) (hm : ∀ q, 0<f q) (hi : Fast h) :
    BinaryPrinted (fun q => splitOne (hm q) (g q) (h q)) := by sorry

theorem zip_print (hf : Fast f) (hg : Fast g) (hm : ∀ q, 0<f q) :
    BinaryPrinted (fun q => zip (hm q) (g q)) := by sorry

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A binary map to the strip tape before and after insertion -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT Cell Refines letters content row col)
open NandCompiler (ket join)
open SchurCode (rowMajor)
open BitCircuit (code width)
open LabelConversion (Packed Tableau)
variable {n d w k m z i j r s t u N : ℕ} {v : ℕ → Bool}
variable {μ : Shape n} {G : SSYT μ d} {J : Tableau n d} {T : SYT μ} {l : Fin n}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

def stripLookupFee (n d w : ℕ) := 2+stripPlanFee n (stripWork n d w)

def stripLookupRows (n d w k : ℕ) :=
  concatAt 2 firstPair (stripPlan (rfPrefixSpan n d+2) (rfPrefixSpan n d) n (stripWork n d w)
    (stripPrior n d k) (stripDigits n d) (stripRows n d) (stripCols n d))

def stripLookupOut (n d w : ℕ) :=
  stripPlanOut (rfPrefixSpan n d+2) (rfPrefixSpan n d) n (stripWork n d w) w
    (stripRows n d) (stripCols n d)

def stripLookup (n d w k : ℕ) (hn : 0<n) (hw : 0<w) :
    BinaryMap (rfPrefixSpan n d) (n*w) where
  count := stripLookupFee n d w
  rows := stripLookupRows n d w k
  out := stripLookupOut n d w
  pos := Nat.mul_pos hn hw
  safe := by
    obtain ⟨ha,hb,hc,hd⟩ := stripPorts_safe n d k (stripWork n d w)
    exact concat_safe (firstPair_safe _) (stripPlan_safe le_rfl (stripWork_pos n d w) ha hb hc hd)
  ready := by
    obtain ⟨_,_,hc,hd⟩ := stripPorts_safe n d k (stripWork n d w)
    rw [stripLookupFee,← Nat.add_assoc]
    exact stripPlan_before le_rfl (stripWork_room n d w).2.2 hc hd

/-- Unobserved entries can be arbitrary later history. The output is taken modulo the word width. -/
theorem stripLookup_eval (hn : 0<n) (hw : 0<w) (J : Tableau n d) (T : SYT J.1)
    (l : Fin n) (hT : Refines J.2 T) (ht : l.val ≤ t) :
    ComputesBits (stripLookup n d w l.val hn hw) (rfPrefixBits J t T)
      (rfWord n w (rfTape (StripLaw.pool J.2 T l))) := by sorry

theorem stripLookup_run (hn : 0<n) (hw : 0<w) (J : Tableau n d) (T : SYT J.1)
    (l : Fin n) (hT : Refines J.2 T) (_hfit : 2*n<2^w) :
    ComputesBits (stripLookup n d w l.val hn hw) (rfPrefixBits J l.val T)
      (rfWord n w (rfTape (StripLaw.pool J.2 T l))) := by sorry

theorem stripLookup_next (hn : 0<n) (hw : 0<w) (J : Tableau n d) (T : SYT J.1)
    (l : Fin n) (hT : Refines J.2 T) (_hfit : 2*n<2^w) :
    ComputesBits (stripLookup n d w l.val hn hw) (rfPrefixBits J (l.val+1) T)
      (rfWord n w (rfTape (StripLaw.pool J.2 T l))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Wrap Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Four physical stages of the refinement decoder -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM
open SmallCycleControl (bits)
open LabelConversion (Tableau tableau)
open NandCompiler (ket join zeros)
open SchurCode (wires output)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open Tableaux (SchurLabel Shape SSYT SYT Refines)
open scoped Classical
variable {n m N k t u w d a b : ℕ}
variable {R : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {l f g : ℕ → ℕ}

def rfDecoderWidth (n d N : ℕ) :=
  decodeBackWidth n d + (pathSpan n+N) + (pathSpan n+rfTerminalWidth n d) + decodeFrontWidth n d

theorem rfWrapBack (n d N : ℕ) : decodeBackWidth n d ≤ rfDecoderWidth n d N := by sorry

theorem rfWrapCore (_hn : rfPrefixSpan n d ≤ N) : pathSpan n+N ≤ rfDecoderWidth n d N := by sorry

theorem rfWrapTerminal (n d N : ℕ) :
    pathSpan n+rfTerminalWidth n d ≤ rfDecoderWidth n d N := by sorry

theorem rfWrapFront (n d N : ℕ) : decodeFrontWidth n d ≤ rfDecoderWidth n d N := by sorry

theorem rfDecoder_fit (n d N : ℕ) :
    wires n d ≤ rfDecoderWidth n d N ∧ decodeSrcSpan n d ≤ rfDecoderWidth n d N := by sorry

def rfWrapInitial (n d N : ℕ) : Circuit (rfDecoderWidth n d N) :=
  widen (rfWrapBack n d N) (decodeBack n d)

def rfWrapFinal (n d N : ℕ) : Circuit (rfDecoderWidth n d N) :=
  widen (rfWrapTerminal n d N) (carry (pathSpan n) (rfTerminal n d)) ++
    widen (rfWrapFront n d N) (dagger (decodeFront n d))

def rfDecoder (hn : rfPrefixSpan n d ≤ N) (C : Circuit N) : Circuit (rfDecoderWidth n d N) :=
  rfWrapInitial n d N ++ widen (rfWrapCore hn) (carry (pathSpan n) C) ++ rfWrapFinal n d N

def rfDecoderFlow (hn : rfPrefixSpan n d ≤ N) (R : BlockFlow N) : BlockFlow (rfDecoderWidth n d N) :=
  ((BlockFlow.strict (rfWrapInitial n d N)).joinStep
    ((R.beside (pathSpan n)).lift (rfWrapCore hn))).joinStep (BlockFlow.strict (rfWrapFinal n d N))

theorem rfDecoder_implements (hn : rfPrefixSpan n d ≤ N) (hc : R.Implements C η) :
    (rfDecoderFlow hn R).Implements (rfDecoder hn C) η := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Signal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact forward and adjoint signal projections on the legal strip register -/
set_option autoImplicit false
set_option maxHeartbeats 420000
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
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {N' e : ℕ → ℕ}
variable {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)} {coin : Bool}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

variable {v₀ v₁ : Bits (rfControl n a p)}

theorem rfEntry (hv : StripColumn n a V) (i j : Fin (2^a)) (v : Bits (rfControl n a p)) :
    ⟪sampleTag (rfSignalRoom n a p) v i,
      run (rfSignal n a p) (sampleTag _ (rfKey n a p V) j)⟫_ℂ =
      if v=rfKey n a p V then
        if j=0 then channelSine a * (rfMean V n a p i.val:ℂ) else 0
      else 0 := by sorry

theorem rfAdjointEntry (hv : StripColumn n a V) (i j : Fin (2^a)) (v : Bits (rfControl n a p)) :
    ⟪sampleTag (rfSignalRoom n a p) v j,
      (run (rfSignal n a p)).symm (sampleTag _ (rfKey n a p V) i)⟫_ℂ =
      if v=rfKey n a p V then
        if j=0 then channelSine a * (rfMean V n a p i.val:ℂ) else 0
      else 0 := by sorry

def rfPoint (n a p N : ℕ) (V : ℕ → ℕ) (i : Fin (2^a)) :=
  sampleTag N (rfKey n a p V) i

def rfGoal (n a p N : ℕ) (V : ℕ → ℕ) :=
  ∑ i : Fin (2^a), (rfAmp V n i.val:ℂ) • rfPoint n a p N V i

theorem rfSignal_forward (hv : StripColumn n a V) (p : ℕ) :
    tagProject (rfTagWidth n a p) (rfSignalRoom n a p)
      (run (rfSignal n a p) (rfPoint n a p _ V 0)) =
    ∑ i : Fin (2^a), (channelSine a * (rfMean V n a p i.val:ℂ)) • rfPoint n a p _ V i := by sorry

theorem rfSignal_reverse (hv : StripColumn n a V) (p : ℕ) (i : Fin (2^a)) :
    tagProject (rfTagWidth n a p) (rfSignalRoom n a p)
      ((run (rfSignal n a p)).symm (rfPoint n a p _ V i)) =
    (channelSine a * (rfMean V n a p i.val:ℂ)) • rfPoint n a p _ V 0 := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The physical tensor routing circuit and its exact action -/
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

def mbForward (hl : 0<l) (ha : 2≤a) : BinaryMap (mbInput l a) (mbOutput l a) :=
  (mbZip hl ha).comp (mbScatter hl ha)

def mbBackward (hl : 0<l) (ha : 2≤a) : BinaryMap (mbOutput l a) (mbInput l a) :=
  (mbReturn hl ha).comp (mbUnzip hl ha)

def mbJoinFee (a : ℕ) :=
  let fee op := 2+wordOpFee op (mbWidth a)
  0+2 + (2 + (0+2) + fee .times) + fee .plus + 2

def mbLetterFee (a : ℕ) :=
  let fee op := 2+wordOpFee op (mbWidth a)
  2 + (2 + (2+2+fee .times+2) + fee .times) + fee .diff + 2

def mbTagFee (a : ℕ) := 2+2+(2+wordOpFee .times (mbWidth a))+2+2

theorem mbJoin_fee (ha : 2≤a) : (mbJoin ha).count=mbJoinFee a := by sorry

theorem mbLetter_fee (ha : 2≤a) : (mbLetter ha).count=mbLetterFee a := by sorry

theorem mbTag_fee (ha : 2≤a) : (mbTag ha).count=mbTagFee a := by sorry

def mbForwardFee (l a : ℕ) := mbScatterCost l a+mbJoinFee a*l
def mbBackwardFee (l a : ℕ) := mbLetterFee a*l + mbTagFee a*l+mbRecoverCost l a

def mbRouteWidth (l a : ℕ) :=
  mbInput l a+mbOutput l a+mbForwardFee l a+mbBackwardFee l a+3

def mbRoute (hl : 0<l) (ha : 2≤a) : Circuit (mbRouteWidth l a) :=
  codec (mbForward hl ha) (mbBackward hl ha)

theorem mbRoute_fit (l a : ℕ) : mbInput l a + mbOutput l a ≤ mbRouteWidth l a := by sorry

theorem mbRoute_run (hl : 0<l) (ha : 2≤a)
    (y : TensorBundle.Data l a) (w : TensorBundle.RowWord l a) :
    run (mbRoute hl ha) (basisPad _ (join (code (Packed.mk y)) (code (Packed.mk w)))) =
      basisPad _ (code (Packed.mk (TensorBundle.scatter y w))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Readout Ports TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Printing the scalar input, the four grid words and the inverse wiring. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainReadout
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open scoped Classical
variable {q b n w k m : ℕ}
variable {f g l : ℕ → ℕ}
open MainHorner
open NandCompiler (join ket)
open BitCircuit (code)
open CountGate (lift expand)
open ShearGatesWords (Block)
open MainShear (table)

theorem singleton_print (hf : Fast f) (hp : ∀ i, 0<f i) :
    WordPrinted (fun i => singleton (hp i)) := by sorry

theorem lift_print (hf : Fast f) (hp : ∀ i, 0<f i) :
    WordPrinted (fun i => liftMap (hp i)) := by sorry

theorem drop_print (hf : Fast f) (hp : ∀ i, 0<f i) :
    WordPrinted (fun i => dropMap (hp i)) := by sorry

theorem span_pos (q : ℕ) : 0<span q := by sorry

def partMap (q : ℕ) (j : Fin b) (im : Bool) :=
  fill (by decide : 0<1) (span_pos q) (CountGate.size q)
    (fun _ _ => (BitVec.ofInt (span q) (numerator q j im)).toNat)
def constantMap (q : ℕ) (j : Fin b) := (partMap q j false).pair (partMap q j true)
theorem partMap_run (q : ℕ) (j : Fin b) (im : Bool) (x : Bits (CountGate.size q)) :
    ComputesBits (partMap q j im) x
      (table (n:=1) (fun _ _ => BitVec.ofInt (span q) (numerator q j im))) := by sorry

theorem constant_run (q : ℕ) (j : Fin b) (x : Bits (CountGate.size q)) :
    ComputesBits (constantMap q j) x (block (words q j)) := by sorry

theorem partMap_print (hf : Small f) (hg : Small g) {j : ∀ i, Fin (g i)}
    (hj : Fast (fun i => (j i).val)) (im : Bool) :
    WordPrinted (fun i => partMap (f i) (j i) im) := by sorry

end FourierSchur.MainReadout

end
end

-- Small Uniform Chronology Positive Scan Map
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform bidirectional construction of valid records in site order -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open NandCompiler (ket join)
open BitCircuit (code width)
open CBuildBase (Tick Time Power Powers SlotState SiteInfo RawInput)
open CBuildLists (Half Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
variable {n d w k m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

def positiveScan (m L : ℕ) (hm : 0<m) :
    BinaryMap (m*positiveRawWidth L) (m*positiveContextWidth L) :=
  (PS.zip hm L).comp ((PS.sweep hm L false).pair (PS.sweep hm L true))

theorem positiveScan_run (hm : 0<m) (x : RawInput m L) :
    ComputesBits (positiveScan m L hm) (positiveInputBits x) (positiveContextsBits (positiveContexts x)) := by sorry

theorem positiveScan_fast (hf : Fast f) (hg : Fast g) (hm : ∀ q, 0<f q) :
    BinaryPrinted (fun q => positiveScan (f q) (g q) (hm q)) := by sorry

theorem positiveScan_print (hf : Fast f) (hg : Small g) (hm : ∀ q, 0<f q) :
    BinaryPrinted (fun q => positiveScan (f q) (g q) (hm q)) := by sorry

theorem positiveInputWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => f q*positiveRawWidth (g q)) := by sorry

theorem positiveContextsWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => f q*positiveContextWidth (g q)) := by sorry

theorem positiveScan_valid (p : COneLaw.Lists m n) (hN : 32*n≤2^L) (a : Fin p.count)
    (i : Fin (p.len a)) :
    CBuildLists.Valid (CBuildLists.sites p hN a) i
      (positiveContexts (CBuildLists.encoded p L) (p.ix ⟨a,i⟩)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Banks TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform generation of all physical and intermediate field addresses -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT Cell Refines letters content row col)
open NandCompiler (ket join)
open SchurCode (rowMajor)
open BitCircuit (code width)
open LabelConversion (Packed Tableau)
variable {n d w k m z i j r s t u N : ℕ} {v : ℕ → Bool}
variable {μ : Shape n} {G : SSYT μ d} {J : Tableau n d} {T : SYT μ} {l : Fin n}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

theorem stripWork_fast (hn : Fast f) (hd : Fast g) (hw : Fast e) :
    Fast (fun q => stripWork (f q) (g q) (e q)) := by sorry

theorem stripLookupFee_fast (hn : Fast f) (hd : Fast g) (hw : Fast e) :
    Fast (fun q => stripLookupFee (f q) (g q) (e q)) := by sorry

theorem stripDigits_fast (hn : Fast f) (hd : Fast g) :
    BinaryBank (fun q => stripDigits (f q) (g q)) := by sorry

theorem stripRows_fast (hn : Fast f) (hd : Fast g) :
    BinaryBank (fun q => stripRows (f q) (g q)) := by sorry

theorem stripCols_fast (hn : Fast f) (hd : Fast g) :
    BinaryBank (fun q => stripCols (f q) (g q)) := by sorry

theorem stripPrior_fast (hn : Fast f) (hd : Fast g) (hk : Fast h) :
    BinaryBank (fun q => stripPrior (f q) (g q) (h q)) := by sorry

theorem stripMidBase_fast (hN : Fast a) (hn : Fast f) (hw : Fast e) :
    Fast (fun q => stripMidBase (a q) (f q) (e q)) := by sorry

theorem stripFinal_fast (hN : Fast a) (hn : Fast f) (hw : Fast e) :
    Fast (fun q => stripFinal (a q) (f q) (e q)) := by sorry

theorem stripUsedBank_fast (hN : Fast a) (hz : Fast b) (hn : Fast f) (hw : Fast e) :
    BinaryBank (fun q => stripUsedBank (a q) (b q) (f q) (e q)) := by sorry

theorem stripLessBank_fast (hN : Fast a) (hz : Fast b) (hn : Fast f) (hw : Fast e) :
    BinaryBank (fun q => stripLessBank (a q) (b q) (f q) (e q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Wrap Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # All Schur columns with coherent cleanup, including vanishing coefficients -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM
open SmallCycleControl (bits)
open LabelConversion (Tableau tableau)
open NandCompiler (ket join zeros)
open SchurCode (wires output)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open Tableaux (SchurLabel Shape SSYT SYT Refines)
open scoped Classical
variable {n m N k t u w d a b : ℕ}
variable {R : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {l f g : ℕ → ℕ}

def rfWrapStart (m : SchurLabel n d) : Bits (pathSpan n+rfPrefixSpan n d) :=
  join (decodeTab m.2.2) (join (decodeData (tableau m)) (zeros (n*bits n)))

def rfWrapHistory (m : SchurLabel n d) (T : SYT m.1) : Bits (pathSpan n+rfPrefixSpan n d) :=
  join (decodeTab m.2.2) (rfPrefixBits (tableau m) n T)

theorem rfWrapInitial_run (hn : 2≤n) (hd : 2≤d) (m : SchurLabel n d) :
    run (rfWrapInitial n d N) (basisPad (rfDecoderWidth n d N) (output m)) =
      basisPad (rfDecoderWidth n d N) (rfWrapStart m) := by sorry

theorem rfWrapFinal_run (hn : 2≤n) (hd : 2≤d) (m : SchurLabel n d) (T : SYT m.1)
    (h : Refines m.2.1 T) :
    run (rfWrapFinal n d N) (basisPad (rfDecoderWidth n d N) (rfWrapHistory m T)) =
      basisPad (rfDecoderWidth n d N) (decodeSrcBit m T) := by sorry

theorem rfWrapFinal_sum (hn : 2≤n) (hd : 2≤d) (m : SchurLabel n d) :
    run (rfWrapFinal n d N) (∑ T : SYT m.1, ((Canonical.vectors m.1 m.2.1).coeff T : ℂ) •
      basisPad (rfDecoderWidth n d N) (rfWrapHistory m T)) =
    ∑ T : SYT m.1, ((Canonical.vectors m.1 m.2.1).coeff T : ℂ) •
      basisPad (rfDecoderWidth n d N) (decodeSrcBit m T) := by sorry

theorem rfDecoder_step (hn : rfPrefixSpan n d ≤ N) (hn₂ : 2≤n) (hd₂ : 2≤d)
    (he : ∀ J : Tableau n d, R.step (basisPad N (join (decodeData J) (zeros (n*bits n))))
      (∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T : ℂ) • basisPad N (rfPrefixBits J n T)))
    (m : SchurLabel n d) :
    (rfDecoderFlow hn R).step (basisPad (rfDecoderWidth n d N) (output m))
      (∑ T : SYT m.1, ((Canonical.vectors m.1 m.2.1).coeff T : ℂ) •
        basisPad (rfDecoderWidth n d N) (decodeSrcBit m T)) := by sorry

theorem rfDecoder_action (hn : rfPrefixSpan n d ≤ N) (hn₂ : 2≤n) (hd₂ : 2≤d)
    (hc : R.Implements C η)
    (he : ∀ J : Tableau n d, R.step (basisPad N (join (decodeData J) (zeros (n*bits n))))
      (∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T : ℂ) • basisPad N (rfPrefixBits J n T))) :
    ∃ R' : BlockFlow (rfDecoderWidth n d N), R'.Implements (rfDecoder hn C) η ∧
      ∀ m : SchurLabel n d, R'.step (basisPad (rfDecoderWidth n d N) (output m))
        (∑ T : SYT m.1, ((Canonical.vectors m.1 m.2.1).coeff T : ℂ) •
          basisPad (rfDecoderWidth n d N) (decodeSrcBit m T)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Retrace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Two-sided projected error without any multiplicity factor for the labels -/
set_option autoImplicit false
set_option maxHeartbeats 420000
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
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {N' e : ℕ → ℕ}
variable {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)} {coin : Bool}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

variable {v₀ v₁ : Bits (rfControl n a p)}

theorem rfEntry_error (hv : StripColumn n a V) (p : ℕ) (i : Fin (2^a))
    (x : Space N) (hx : ‖x‖ = 1) :
    ‖(channelSine a * (rfMean V n a p i.val:ℂ)) • x -
      channelSine a • (rfAmp V n i.val : ℂ) • x‖ ≤ 2*((2:ℝ)^p)⁻¹ := by sorry

theorem rfForward_error (hv : StripColumn n a V) (p : ℕ) :
    ‖tagProject (rfTagWidth n a p) (rfSignalRoom n a p)
      (run (rfSignal n a p) (rfPoint n a p _ V 0)) -
      channelSine a • rfGoal n a p _ V‖ ≤ (2:ℝ)^a * (2*((2:ℝ)^p)⁻¹) := by sorry

theorem rfRetrace (hv : StripColumn n a V) (p N : ℕ) :
    ∑ i : Fin (2^a), (rfAmp V n i.val:ℂ) • (rfAmp V n i.val:ℂ) • rfPoint n a p N V 0 =
      rfPoint n a p N V 0 := by sorry

theorem rfReturn_error (hv : StripColumn n a V) (p : ℕ) :
    ‖tagProject (rfTagWidth n a p) (rfSignalRoom n a p)
      ((run (rfSignal n a p)).symm (rfGoal n a p _ V)) -
      channelSine a • rfPoint n a p _ V 0‖ ≤ (2:ℝ)^a * (2*((2:ℝ)^p)⁻¹) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Route Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Single binary machine for the physical tensor router -/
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

theorem mbForward_print (hf : Fast f) (hg : Fast g) (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbForward (hl i) (ha i)) := by sorry

theorem mbBackward_print (hf : Fast f) (hg : Fast g) (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbBackward (hl i) (ha i)) := by sorry

theorem mbRoute_print (hf : Fast f) (hg : Fast g) (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    Uniform parameters (fun i => mbRouteWidth (f i) (g i)) (fun i => mbRoute (hl i) (ha i)) := by sorry

theorem mbRouteWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun i => mbRouteWidth (f i) (g i)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Readout Permutation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compile a constant scalar as two map directions with the same workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainReadout
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open scoped Classical
variable {q b n w k m : ℕ}
variable {f g l : ℕ → ℕ}
open MainHorner
open NandCompiler (join ket)
open BitCircuit (code)
open CountGate (lift expand)
open ShearGatesWords (Block)
open MainShear (table)

theorem exponent : Rank.omega < 4 := by sorry

def backend : MainShear.Family 4 := Classical.choice (MainShear.uniform_product exponent)
theorem room (q : ℕ) : q+1+q ≤ span q := by sorry

def budget (q : ℕ) := 4 + 54*MainHorner.cap backend (by decide : 0<1) (span_pos q)
def attach (hq : 0<q) (j : Fin b) := (constantMap q j).pair (liftMap hq)
def detach (hq : 0<q) :=
  (dropMap hq).comp (BinaryMap.snd (MainHorner.size 1 (span q)) (pl (by decide : 0<1) hq))

def maps (hq : 0<q) (j : Fin b) (rev : Bool) : BinaryMap (CountGate.size q) (CountGate.size q) :=
  let mid := if rev then pullTriple backend (by decide : 0<1) (span_pos q) hq (room q)
    else pushTriple backend (by decide : 0<1) (span_pos q) hq (room q)
  (detach hq).comp (mid.comp (attach hq j))

theorem attach_run (hq : 0<q) (j : Fin b) (x : CountGate.Data q) :
    ComputesBits (attach hq j) (code x) (reg (words q j,expand q x)) := by sorry

theorem detach_run (hq : 0<q) (x : ShearGatesCost.Reg 1 (span q) q) :
    ComputesBits (detach hq) (reg x) (code ((expand q).symm x.2)) := by sorry

theorem maps_bound (hq : 0<q) (j : Fin b) (rev : Bool) : (maps hq j rev).count ≤ budget q := by sorry

def pass (hq : 0<q) (j : Fin b) (rev : Bool) :=
  (maps hq j rev).pad (budget q) (maps_bound hq j rev)

theorem forward (hq : 0<q) (j : Fin b) (x : Bits (CountGate.size q)) :
    ComputesBits (pass hq j false) x (CountGate.perm (rounded q j) q x) := by sorry

theorem reverse (hq : 0<q) (j : Fin b) (x : Bits (CountGate.size q)) :
    ComputesBits (pass hq j true) x ((CountGate.perm (rounded q j) q).symm x) := by sorry

end FourierSchur.MainReadout

end
end

-- Small Uniform Chronology Positive Scan Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact NAND counts for one step without expanding the program traces -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open NandCompiler (ket join)
open BitCircuit (code width)
open CBuildBase (Tick Time Power Powers SlotState SiteInfo RawInput)
open CBuildLists (Half Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
variable {n d w k m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

namespace PS

theorem routeOne_count (L i : ℕ) :
    (routeOne L i).count=0+(0+0)+positiveCellFee L true := by sorry

theorem routeAll_count (L : ℕ) :
    (routeAll L).count=positiveCellFee L true * positiveCodes L := by sorry

theorem hit_count (L t i : ℕ) : (hitOne L t i).count=positiveCellFee L true+6 := by sorry

theorem plusAll_count (L : ℕ) :
    (plusAll L).count=sumFee (positivePowerWidth L)*positiveDegrees L := by sorry

theorem merge_count (L : ℕ) :
    (merge L).count=2+(plusAll L).count+4*positiveSlotWidth L := by sorry

theorem roll_fee (L : ℕ) :
    (roll L 0 0).count=positiveCellFee L true+6+(2+(plusAll L).count+4*positiveSlotWidth L) := by sorry

theorem empty_count (L : ℕ) : (empty L).count=4 := by sorry

theorem state_count (L : ℕ) (cont : Bool) :
    (state L cont).count =
      (2+(2+(if cont then (collect L 0).count else 4))+4*positiveSlotWidth L)*positiveCodes L := by sorry

theorem advance_count (L : ℕ) :
    (advance L).count=(state L true).count+(routeAll L).count+
      ((state L false).count+2)+4*positiveHalfWidth L := by sorry

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Plan TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Compiling the three passes to binary row and output addresses -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT Cell Refines letters content row col)
open NandCompiler (ket join)
open SchurCode (rowMajor)
open BitCircuit (code width)
open LabelConversion (Packed Tableau)
variable {n d w k m z i j r s t u N : ℕ} {v : ℕ → Bool}
variable {μ : Shape n} {G : SSYT μ d} {J : Tableau n d} {T : SYT μ} {l : Fin n}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

variable {H L R C : ℕ → DataBank}

theorem stripFirst_fast (hz : Fast b) (hh : BinaryBank H) {i j : ℕ → ℕ}
    (hj : Fast j) (hi : Fast i) (x : RfArg) :
    TableBits (fun q => stripFirst (b q) (H q) (j q) (i q) x) := by sorry

theorem stripSecond_fast (hu : BinaryBank H) (hl : BinaryBank L) {i j : ℕ → ℕ}
    (hj : Fast j) (hi : Fast i) (x : RfArg) :
    TableBits (fun q => stripSecond (H q) (L q) (j q) (i q) x) := by sorry

theorem stripLast_fast (hN : Fast a) (hz : Fast b) (hn : Fast f) (hw : Fast e)
    (hr : BinaryBank R) (hc : BinaryBank C) {j : ℕ → ℕ} (hj : Fast j) (x : StripField) :
    TableBits (fun q => stripLast (a q) (b q) (f q) (e q) (R q) (C q) (j q) x) := by sorry

theorem stripPlan_fast (hN : Fast a) (hz : Fast b) (hn : Fast f) (hw : Fast e)
    (hh : BinaryBank H) (hl : BinaryBank L) (hr : BinaryBank R) (hc : BinaryBank C) :
    TableRows (fun q => stripPlan (a q) (b q) (f q) (e q) (H q) (L q) (R q) (C q)) := by sorry

theorem stripPlanOut_fast (hN : Fast a) (hz : Fast b) (hn : Fast f) (hw : Fast e) (hs : Fast c)
    (hr : BinaryBank R) (hc : BinaryBank C) :
    TableBits (fun q => stripPlanOut (a q) (b q) (f q) (e q) (c q) (R q) (C q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Wrap Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform printing for the complete decoder and its adjoint -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM
open SmallCycleControl (bits)
open LabelConversion (Tableau tableau)
open NandCompiler (ket join zeros)
open SchurCode (wires output)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open Tableaux (SchurLabel Shape SSYT SYT Refines)
open scoped Classical
variable {n m N k t u w d a b : ℕ}
variable {R : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {l f g : ℕ → ℕ}

theorem rfDecoderWidth_fast (hf : Fast f) (hg : Fast g) (hl : Fast l) :
    Fast (fun q => rfDecoderWidth (f q) (g q) (l q)) := by sorry

variable {D : ∀ q, Circuit (l q)}

theorem rfDecoder_print (hf : Fast f) (hg : Fast g) (hl : Fast l)
    (hn : ∀ q, rfPrefixSpan (f q) (g q) ≤ l q)
    (hn₂ : ∀ q, 2≤f q) (hd₂ : ∀ q, 2≤g q)
    (hc : Uniform parameters l D) :
    Uniform parameters (fun q => rfDecoderWidth (f q) (g q) (l q))
      (fun q => rfDecoder (hn q) (D q)) := by sorry

theorem rfDecoder_reverse_print (hf : Fast f) (hg : Fast g) (hl : Fast l)
    (hn : ∀ q, rfPrefixSpan (f q) (g q) ≤ l q)
    (hn₂ : ∀ q, 2≤f q) (hd₂ : ∀ q, 2≤g q)
    (hc : Uniform parameters l D) :
    Uniform parameters (fun q => rfDecoderWidth (f q) (g q) (l q))
      (fun q => dagger (rfDecoder (hn q) (D q))) := by sorry

end FourierSchur.SmallUniform

end
end
