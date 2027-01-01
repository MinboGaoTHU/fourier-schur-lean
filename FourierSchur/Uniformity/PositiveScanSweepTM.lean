import FourierSchur.MatrixMultiplication.Bill

-- Small Uniform Chronology Positive Scan Sweep TM
section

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

theorem seed_print (hf : Fast f) (hg : Fast g) : BinaryPrinted (fun q => seed (f q) (g q)) :=
  positiveZeros_print (input_fast hf hg) (fun _ => half_pos _)

theorem walk_print (hf : Fast f) (hg : Fast g) (hm : ∀ q, 0<f q) (b : Bool) :
    BinaryPrinted (fun q => walk (hm q) (g q) b) := by
  apply BinaryPrinted.fold (D:=fun q => iteration (hm q) (g q) b)
    (seed_print hf hg) (input_fast hf hg) (half_fast hg) (rate_fast hg b) hf
  exact iteration_print (hf.comp TMPair.unpair.fst) (hg.comp TMPair.unpair.fst)
    TMPair.unpair.snd (fun q => hm q.unpair.1) b

theorem stageBank_fast (hf : Fast f) (hg : Fast g) (b : Bool) :
    BinaryBank (fun q => stageBank (f q) (g q) b) := by
  intro i hi j hj
  exact BinaryMap.foldOut_fast (seed_print hf hg) (input_fast hf hg) (half_fast hg)
    (rate_fast hg b) (nplus (rank_fast hf hi b) (fast_const 1)) hj

theorem sweep_print (hf : Fast f) (hg : Fast g) (hm : ∀ q, 0<f q) (b : Bool) :
    BinaryPrinted (fun q => sweep (hm q) (g q) b) := by
  have he := walk_print hf hg hm b
  have hu := TMPair.unpair.fst
  exact ⟨he.count,he.rows,interleave_fast (half_fast (hg.comp hu))
    (stageBank_fast (hf.comp hu) (hg.comp hu) b)⟩

def splitOne (hm : 0<m) (L i : ℕ) :=
  let p := positiveAt (half_pos L) hm i
  let w := m*positiveHalfWidth L
  let hw := Nat.mul_pos hm (half_pos L)
  (p.comp (BinaryMap.fst hw w)).pair (p.comp (BinaryMap.snd w hw))

def zip (hm : 0<m) (L : ℕ) := positiveTab (splitOne hm L) hm

theorem splitOne_run (hm : 0<m) (x : RawInput m L) (i : Fin m) :
    ComputesBits (splitOne hm L i.val) (join (sweepBits x false) (sweepBits x true))
      (positiveContextBits (positiveContexts x i)) := by
  have ht (b : Bool) := positiveAt_run (half_pos L) hm i
    (fun j => positiveHalfBits (positiveContexts x j b))
  have hh := Nat.mul_pos hm (half_pos L)
  exact ((ht false).comp (ComputesBits.fst hh (sweepBits x false) (sweepBits x true))).pair
    ((ht true).comp (ComputesBits.snd hh (sweepBits x false) (sweepBits x true)))

theorem zip_run (hm : 0<m) (x : RawInput m L) :
    ComputesBits (zip hm L) (join (sweepBits x false) (sweepBits x true))
      (positiveContextsBits (positiveContexts x)) :=
  positiveTab_run _ (splitOne_run hm x) _

theorem splitOne_print (hf : Fast f) (hg : Fast g) (hm : ∀ q, 0<f q) (hi : Fast h) :
    BinaryPrinted (fun q => splitOne (hm q) (g q) (h q)) := by
  have hs := half_fast hg
  have hu := nprod hf hs
  have hh := nplus hu hu
  have hx := positiveAt_print hf hs hi (fun _ => half_pos _) hm
  have hw (q : ℕ) := Nat.mul_pos (hm q) (half_pos (g q))
  exact (hx.comp (BinaryPrinted.fst hw _) hh hu).pair
    (hx.comp (BinaryPrinted.snd hu hw) hh hu) hh hs

theorem zip_print (hf : Fast f) (hg : Fast g) (hm : ∀ q, 0<f q) :
    BinaryPrinted (fun q => zip (hm q) (g q)) := by
  have hu := nprod hf (half_fast hg)
  apply positiveTab_print (nplus hu hu) (context_fast hg) hf
  intro a b ha hb
  exact splitOne_print (hf.comp ha) (hg.comp ha) (fun q => hm (a q)) hb

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Circuit
section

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
      (rfWord n w (rfTape (StripLaw.pool J.2 T l))) := by
  intro v hx hu
  obtain ⟨ha,hb⟩ := at_join.mp hx
  rw [Nat.zero_add] at hb
  obtain ⟨hc,hd⟩ := concat_run (n:=rfPrefixSpan n d) (t:=2)
    (f:=firstPair) (g:=stripPlan (rfPrefixSpan n d+2) (rfPrefixSpan n d) n (stripWork n d w)
      (stripPrior n d l.val) (stripDigits n d) (stripRows n d) (stripCols n d))
    (u:=stripPlanFee n (stripWork n d w)) hu
  have hz := firstPair_run hc
  obtain ⟨hl,hr,hq⟩ := stripData_read (J:=J) ha hz (stripWork n d w)
  have he := stripPrior_read T l.val (stripWork n d w) hb hz
  obtain ⟨h₁,h₂,h₃⟩ := stripWork_room n d w
  exact stripPlan_run hT ht hz (stripWork_pos n d w) h₁ h₂ h₃ he hl hr hq hd

theorem stripLookup_run (hn : 0<n) (hw : 0<w) (J : Tableau n d) (T : SYT J.1)
    (l : Fin n) (hT : Refines J.2 T) (_hfit : 2*n<2^w) :
    ComputesBits (stripLookup n d w l.val hn hw) (rfPrefixBits J l.val T)
      (rfWord n w (rfTape (StripLaw.pool J.2 T l))) :=
  stripLookup_eval hn hw J T l hT le_rfl

theorem stripLookup_next (hn : 0<n) (hw : 0<w) (J : Tableau n d) (T : SYT J.1)
    (l : Fin n) (hT : Refines J.2 T) (_hfit : 2*n<2^w) :
    ComputesBits (stripLookup n d w l.val hn hw) (rfPrefixBits J (l.val+1) T)
      (rfWord n w (rfTape (StripLaw.pool J.2 T l))) :=
  stripLookup_eval hn hw J T l hT (Nat.le_succ _)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Wrap Circuit
section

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

theorem rfWrapBack (n d N : ℕ) : decodeBackWidth n d ≤ rfDecoderWidth n d N := by
  unfold rfDecoderWidth
  omega

theorem rfWrapCore (_hn : rfPrefixSpan n d ≤ N) : pathSpan n+N ≤ rfDecoderWidth n d N := by
  unfold rfDecoderWidth
  omega

theorem rfWrapTerminal (n d N : ℕ) :
    pathSpan n+rfTerminalWidth n d ≤ rfDecoderWidth n d N := by
  unfold rfDecoderWidth
  omega

theorem rfWrapFront (n d N : ℕ) : decodeFrontWidth n d ≤ rfDecoderWidth n d N :=
  Nat.le_add_left ..

theorem rfDecoder_fit (n d N : ℕ) :
    wires n d ≤ rfDecoderWidth n d N ∧ decodeSrcSpan n d ≤ rfDecoderWidth n d N :=
  ⟨(decodeBackIn n d).trans (rfWrapBack n d N),(decodeFrontIn n d).trans (rfWrapFront n d N)⟩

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
    (rfDecoderFlow hn R).Implements (rfDecoder hn C) η := by
  have hm := (rfBeside_ok hc (pathSpan n)).lift (rfWrapCore hn)
  have hh := ((BlockFlow.strict_ok (rfWrapInitial n d N)).append hm).append
    (BlockFlow.strict_ok (rfWrapFinal n d N))
  rw [zero_add,add_zero] at hh
  exact hh

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Signal
section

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
      else 0 := by
  erw [rfSignal,rfCalibrated_entry,rfWeight_sum hv]
  split
  · split
    · unfold channelSine
      field_simp
    · simp
  · rfl

theorem rfAdjointEntry (hv : StripColumn n a V) (i j : Fin (2^a)) (v : Bits (rfControl n a p)) :
    ⟪sampleTag (rfSignalRoom n a p) v j,
      (run (rfSignal n a p)).symm (sampleTag _ (rfKey n a p V) i)⟫_ℂ =
      if v=rfKey n a p V then
        if j=0 then channelSine a * (rfMean V n a p i.val:ℂ) else 0
      else 0 := by
  rw [← (run (rfSignal n a p)).inner_map_map,LinearIsometryEquiv.apply_symm_apply,← inner_conj_symm]
  by_cases he : v=rfKey n a p V
  · subst v
    rw [rfEntry hv,if_pos rfl]
    split
    · rw [map_mul]
      simp only [channelSine,Complex.conj_ofReal]
    exact map_zero _
  rw [if_neg he]
  have hh := rfCalibrated_entry (v₀:=v) (v₁:=rfKey n a p V) (i₁:=i) (j₁:=j)
    (rfKickBound n a p) (rfMirrorBound _ _ _)
  rw [if_neg (Ne.symm he)] at hh
  exact (congrArg (starRingEnd ℂ) hh).trans (map_zero _)

def rfPoint (n a p N : ℕ) (V : ℕ → ℕ) (i : Fin (2^a)) :=
  sampleTag N (rfKey n a p V) i

def rfGoal (n a p N : ℕ) (V : ℕ → ℕ) :=
  ∑ i : Fin (2^a), (rfAmp V n i.val:ℂ) • rfPoint n a p N V i

theorem rfSignal_forward (hv : StripColumn n a V) (p : ℕ) :
    tagProject (rfTagWidth n a p) (rfSignalRoom n a p)
      (run (rfSignal n a p) (rfPoint n a p _ V 0)) =
    ∑ i : Fin (2^a), (channelSine a * (rfMean V n a p i.val:ℂ)) • rfPoint n a p _ V i := by
  apply tagProject_expansion (rfTagBound n a p).le (rfKey n a p V)
  intro v i
  rw [rfPoint,rfEntry hv,if_pos rfl]

theorem rfSignal_reverse (hv : StripColumn n a V) (p : ℕ) (i : Fin (2^a)) :
    tagProject (rfTagWidth n a p) (rfSignalRoom n a p)
      ((run (rfSignal n a p)).symm (rfPoint n a p _ V i)) =
    (channelSine a * (rfMean V n a p i.val:ℂ)) • rfPoint n a p _ V 0 := by
  have he := tagProject_expansion (rfTagBound n a p).le (rfKey n a p V)
    ((run (rfSignal n a p)).symm (rfPoint n a p _ V i))
    (fun j : Fin (2^a) => if j=0 then channelSine a * (rfMean V n a p i.val:ℂ) else 0)
    (fun v j => rfAdjointEntry hv i j v)
  simpa [ite_smul,rfPoint] using he
end FourierSchur.SmallUniform

end
end

-- Main Bundle Route
section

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

theorem mbJoin_fee (ha : 2≤a) : (mbJoin ha).count=mbJoinFee a := rfl
theorem mbLetter_fee (ha : 2≤a) : (mbLetter ha).count=mbLetterFee a := rfl
theorem mbTag_fee (ha : 2≤a) : (mbTag ha).count=mbTagFee a := rfl

def mbForwardFee (l a : ℕ) := mbScatterCost l a+mbJoinFee a*l
def mbBackwardFee (l a : ℕ) := mbLetterFee a*l + mbTagFee a*l+mbRecoverCost l a

def mbRouteWidth (l a : ℕ) :=
  mbInput l a+mbOutput l a+mbForwardFee l a+mbBackwardFee l a+3

def mbRoute (hl : 0<l) (ha : 2≤a) : Circuit (mbRouteWidth l a) :=
  codec (mbForward hl ha) (mbBackward hl ha)

theorem mbRoute_fit (l a : ℕ) : mbInput l a + mbOutput l a ≤ mbRouteWidth l a := by
  unfold mbRouteWidth
  omega

theorem mbRoute_run (hl : 0<l) (ha : 2≤a)
    (y : TensorBundle.Data l a) (w : TensorBundle.RowWord l a) :
    run (mbRoute hl ha) (basisPad _ (join (code (Packed.mk y)) (code (Packed.mk w)))) =
      basisPad _ (code (Packed.mk (TensorBundle.scatter y w))) := by
  have hf : ComputesBits (mbForward hl ha) (mbRow y w) (mbJoined (mbUndo y w) w) :=
    (mbZip_run hl ha _ _).comp (mbScatter_run hl ha y w)
  have hg : ComputesBits (mbBackward hl ha) (mbJoined (mbUndo y w) w) (mbRow y w) := by
    have hx := (mbReturn_run hl ha (mbUndo y w) w).comp (mbUnzip_run hl ha (mbUndo y w) w)
    rw [mbCancel] at hx
    exact hx
  have hr := codec_run hf hg
  rw [←basisPad_eq,←basisPad_eq] at hr
  exact hr

end FourierSchur.SmallUniform

end
end

-- Main Readout Ports TM
section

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
    WordPrinted (fun i => singleton (hp i)) := by
  apply grid_print (fast_const 1) hf hf (fast_const 0) (fun _ => by decide)
  intro a i j ha _ _
  exact ⟨hf.comp ha,hf.comp ha,positiveId_print (fun x => hp (a x))⟩

theorem lift_print (hf : Fast f) (hp : ∀ i, 0<f i) :
    WordPrinted (fun i => liftMap (hp i)) := by
  have hi := singleton_print hf hp
  have hl := duo_print hp hp hi hi
  exact duo_print (fun i => pair_pos (hp i)) (fun i => pair_pos (hp i)) hl hl

theorem drop_print (hf : Fast f) (hp : ∀ i, 0<f i) :
    WordPrinted (fun i => dropMap (hp i)) := by
  have h := cell_print (f:=fun _ => 1) (i:=fun _ => 0) (j:=fun _ => 0)
    (fast_const 1) hf hp (fast_const 0) (fast_const 0)
  have hc := duo_print (fun i => sp (by decide : 0<1) (hp i))
    (fun i => sp (by decide : 0<1) (hp i)) h h
  exact duo_print (fun i => sz (by decide : 0<1) (hp i))
    (fun i => sz (by decide : 0<1) (hp i)) hc hc

theorem span_pos (q : ℕ) : 0<span q := by unfold span; omega
def partMap (q : ℕ) (j : Fin b) (im : Bool) :=
  fill (by decide : 0<1) (span_pos q) (CountGate.size q)
    (fun _ _ => (BitVec.ofInt (span q) (numerator q j im)).toNat)
def constantMap (q : ℕ) (j : Fin b) := (partMap q j false).pair (partMap q j true)
theorem partMap_run (q : ℕ) (j : Fin b) (im : Bool) (x : Bits (CountGate.size q)) :
    ComputesBits (partMap q j im) x
      (table (n:=1) (fun _ _ => BitVec.ofInt (span q) (numerator q j im))) := by
  simpa only [partMap,BitVec.ofNat_toNat,BitVec.setWidth_eq] using
    fill_run (by decide : 0<1) (span_pos q) x
      (fun _ _ => (BitVec.ofInt (span q) (numerator q j im)).toNat)

theorem constant_run (q : ℕ) (j : Fin b) (x : Bits (CountGate.size q)) :
    ComputesBits (constantMap q j) x (block (words q j)) :=
  (partMap_run q j false x).pair (partMap_run q j true x)

theorem partMap_print (hf : Small f) (hg : Small g) {j : ∀ i, Fin (g i)}
    (hj : Fast (fun i => (j i).val)) (im : Bool) :
    WordPrinted (fun i => partMap (f i) (j i) im) := by
  apply fill_print (fast_const 1) (span_small hf).binary (q_fast hf.binary)
    (fun _ => by decide) (fun i => span_pos (f i))
  intro a i k ha _ _
  exact (residue_print hf hg hj im).comp ha

end FourierSchur.MainReadout

end
end

-- Small Uniform Chronology Positive Scan Map
section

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
    ComputesBits (positiveScan m L hm) (positiveInputBits x) (positiveContextsBits (positiveContexts x)) :=
  (PS.zip_run hm x).comp ((PS.sweep_run hm x false).pair (PS.sweep_run hm x true))

theorem positiveScan_fast (hf : Fast f) (hg : Fast g) (hm : ∀ q, 0<f q) :
    BinaryPrinted (fun q => positiveScan (f q) (g q) (hm q)) := by
  have hu := nprod hf (PS.half_fast hg)
  have hh := PS.input_fast hf hg
  exact (PS.zip_print hf hg hm).comp ((PS.sweep_print hf hg hm false).pair
    (PS.sweep_print hf hg hm true) hh hu) hh (nplus hu hu)

theorem positiveScan_print (hf : Fast f) (hg : Small g) (hm : ∀ q, 0<f q) :
    BinaryPrinted (fun q => positiveScan (f q) (g q) (hm q)) :=
  positiveScan_fast hf hg.binary hm

theorem positiveInputWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => f q*positiveRawWidth (g q)) := PS.input_fast hf hg

theorem positiveContextsWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => f q*positiveContextWidth (g q)) := nprod hf (PS.context_fast hg)

theorem positiveScan_valid (p : COneLaw.Lists m n) (hN : 32*n≤2^L) (a : Fin p.count)
    (i : Fin (p.len a)) :
    CBuildLists.Valid (CBuildLists.sites p hN a) i
      (positiveContexts (CBuildLists.encoded p L) (p.ix ⟨a,i⟩)) := positiveValid p hN a i

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Banks TM
section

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
    Fast (fun q => stripWork (f q) (g q) (e q)) :=
  nplus (nplus (nplus (index_fast.comp (nplus hd (fast_const 1)))
    (index_fast.comp (nplus hn (fast_const 1)))) hw) (fast_const 1)

theorem stripLookupFee_fast (hn : Fast f) (hd : Fast g) (hw : Fast e) :
    Fast (fun q => stripLookupFee (f q) (g q) (e q)) := by
  have ht := stripWork_fast hn hd hw
  exact nplus (fast_const 2) (nplus (stripMatrixFee_fast hn ht stripHit)
    (nplus (stripMatrixFee_fast hn ht stripEarlier) (nprod (eUnit_fast stripWrite ht) hn)))

theorem stripDigits_fast (hn : Fast f) (hd : Fast g) :
    BinaryBank (fun q => stripDigits (f q) (g q)) :=
  highBank_fast (rfPrefixSpan_fast hn hd) (index_fast.comp hd) (symbolPorts_fast hn hd)

theorem stripRows_fast (hn : Fast f) (hd : Fast g) :
    BinaryBank (fun q => stripRows (f q) (g q)) :=
  highBank_fast (rfPrefixSpan_fast hn hd) (index_fast.comp hn) (cellPorts_fast hn hd)

theorem stripCols_fast (hn : Fast f) (hd : Fast g) :
    BinaryBank (fun q => stripCols (f q) (g q)) :=
  highBank_fast (rfPrefixSpan_fast hn hd) (index_fast.comp hn)
    (placeBank_fast (index_fast.comp hn) (cellPorts_fast hn hd))

theorem stripPrior_fast (hn : Fast f) (hd : Fast g) (hk : Fast h) :
    BinaryBank (fun q => stripPrior (f q) (g q) (h q)) := by
  intro i hi j hj
  have hz := rfPrefixSpan_fast hn hd
  have hm := index_fast.comp (nplus hn (fast_const 1))
  simp only [stripPrior,ite_apply]
  exact A2TM.choose (p:=fun q => i q<h q) (nat_lt.comp (hi.pair hk))
    (zeroHigh_fast hz hm (wordAt_fast (compactCellsSize_fast hn hd) hm hi) hj)
    (fixedWord_fast hz hn hj)

theorem stripMidBase_fast (hN : Fast a) (hn : Fast f) (hw : Fast e) :
    Fast (fun q => stripMidBase (a q) (f q) (e q)) :=
  nplus hN (stripMatrixFee_fast hn hw stripHit)

theorem stripFinal_fast (hN : Fast a) (hn : Fast f) (hw : Fast e) :
    Fast (fun q => stripFinal (a q) (f q) (e q)) :=
  nplus (stripMidBase_fast hN hn hw) (stripMatrixFee_fast hn hw stripEarlier)

theorem stripUsedBank_fast (hN : Fast a) (hz : Fast b) (hn : Fast f) (hw : Fast e) :
    BinaryBank (fun q => stripUsedBank (a q) (b q) (f q) (e q)) :=
  stripMatrixPort_fast hN hz hn hw stripHit

theorem stripLessBank_fast (hN : Fast a) (hz : Fast b) (hn : Fast f) (hw : Fast e) :
    BinaryBank (fun q => stripLessBank (a q) (b q) (f q) (e q)) :=
  stripMatrixPort_fast (stripMidBase_fast hN hn hw) hz hn hw stripEarlier

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Wrap Action
section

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
      basisPad (rfDecoderWidth n d N) (rfWrapStart m) := by
  have hh := widen_padded (rfWrapBack n d N) (decodeBackIn n d) (decodeBackOut n d)
    (decodeBack_run hn hd m)
  have he (k : ℕ) :
      basisPad (rfDecoderWidth n d N)
        (join (decodeTab m.2.2) (join (decodeData (tableau m)) (zeros k))) =
      basisPad (rfDecoderWidth n d N) (join (decodeTab m.2.2) (decodeData (tableau m))) := by
    rw [← basisPad_assoc,basisPad_trailing]
  exact hh.trans ((he (pathSpan n)).trans (he (n*bits n)).symm)

theorem rfWrapFinal_run (hn : 2≤n) (hd : 2≤d) (m : SchurLabel n d) (T : SYT m.1)
    (h : Refines m.2.1 T) :
    run (rfWrapFinal n d N) (basisPad (rfDecoderWidth n d N) (rfWrapHistory m T)) =
      basisPad (rfDecoderWidth n d N) (decodeSrcBit m T) := by
  have ht := rfCarry_run (decodeTab m.2.2) (rfTerminal_fit n d).1 (rfTerminal_fit n d).2
    (rfWrapTerminal n d N) (rfTerminal_run (tableau m) T)
  rw [rfWrapFinal,run_append,rfWrapHistory,ht]
  exact widen_padded (rfWrapFront n d N) (decodeFrontOut n d) (decodeFrontIn n d)
    (decodeFront_reverse hn hd m T h)

theorem rfWrapFinal_sum (hn : 2≤n) (hd : 2≤d) (m : SchurLabel n d) :
    run (rfWrapFinal n d N) (∑ T : SYT m.1, ((Canonical.vectors m.1 m.2.1).coeff T : ℂ) •
      basisPad (rfDecoderWidth n d N) (rfWrapHistory m T)) =
    ∑ T : SYT m.1, ((Canonical.vectors m.1 m.2.1).coeff T : ℂ) •
      basisPad (rfDecoderWidth n d N) (decodeSrcBit m T) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [map_smul]
  by_cases h : Refines m.2.1 T
  · rw [rfWrapFinal_run hn hd m T h]
  · rw [(Canonical.vectors m.1 m.2.1).support T h,Complex.ofReal_zero,zero_smul,zero_smul]

theorem rfDecoder_step (hn : rfPrefixSpan n d ≤ N) (hn₂ : 2≤n) (hd₂ : 2≤d)
    (he : ∀ J : Tableau n d, R.step (basisPad N (join (decodeData J) (zeros (n*bits n))))
      (∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T : ℂ) • basisPad N (rfPrefixBits J n T)))
    (m : SchurLabel n d) :
    (rfDecoderFlow hn R).step (basisPad (rfDecoderWidth n d N) (output m))
      (∑ T : SYT m.1, ((Canonical.vectors m.1 m.2.1).coeff T : ℂ) •
        basisPad (rfDecoderWidth n d N) (decodeSrcBit m T)) := by
  have hh := rfLiftBeside (x:=join (decodeData (tableau m)) (zeros (n*bits n)))
    (y:=fun T => rfPrefixBits (tableau m) n T)
    (decodeTab m.2.2) (fun T : SYT m.1 => ((Canonical.vectors m.1 m.2.1).coeff T : ℂ))
    hn (rfWrapCore hn) (he (tableau m))
  exact ⟨_,⟨_,rfWrapInitial_run hn₂ hd₂ m,hh⟩,rfWrapFinal_sum hn₂ hd₂ m⟩

theorem rfDecoder_action (hn : rfPrefixSpan n d ≤ N) (hn₂ : 2≤n) (hd₂ : 2≤d)
    (hc : R.Implements C η)
    (he : ∀ J : Tableau n d, R.step (basisPad N (join (decodeData J) (zeros (n*bits n))))
      (∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T : ℂ) • basisPad N (rfPrefixBits J n T))) :
    ∃ R' : BlockFlow (rfDecoderWidth n d N), R'.Implements (rfDecoder hn C) η ∧
      ∀ m : SchurLabel n d, R'.step (basisPad (rfDecoderWidth n d N) (output m))
        (∑ T : SYT m.1, ((Canonical.vectors m.1 m.2.1).coeff T : ℂ) •
          basisPad (rfDecoderWidth n d N) (decodeSrcBit m T)) :=
  ⟨_,rfDecoder_implements hn hc,rfDecoder_step hn hn₂ hd₂ he⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Retrace
section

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
      channelSine a • (rfAmp V n i.val : ℂ) • x‖ ≤ 2*((2:ℝ)^p)⁻¹ := by
  let f := fun j => rfMean V n a p j
  let g := fun j => rfAmp V n j
  change ‖(channelSine a * (f i.val:ℂ)) • x - channelSine a • (g i.val:ℂ) • x‖ ≤ _
  rw [mul_smul,← smul_sub,← sub_smul,← Complex.ofReal_sub,norm_smul,norm_smul,
    hx,Complex.norm_real (f i.val - g i.val),Real.norm_eq_abs,mul_one]
  exact (mul_le_of_le_one_left (abs_nonneg _) (channelSine_bound a)).trans (hv.mean_error p i)

theorem rfForward_error (hv : StripColumn n a V) (p : ℕ) :
    ‖tagProject (rfTagWidth n a p) (rfSignalRoom n a p)
      (run (rfSignal n a p) (rfPoint n a p _ V 0)) -
      channelSine a • rfGoal n a p _ V‖ ≤ (2:ℝ)^a * (2*((2:ℝ)^p)⁻¹) := by
  rw [rfSignal_forward hv,rfGoal,Finset.smul_sum,← Finset.sum_sub_distrib]
  exact finiteError (by positivity) (Fintype.card_fin _).le _
    (fun i => rfEntry_error hv p i _ (sampleTag_norm _ _))

theorem rfRetrace (hv : StripColumn n a V) (p N : ℕ) :
    ∑ i : Fin (2^a), (rfAmp V n i.val:ℂ) • (rfAmp V n i.val:ℂ) • rfPoint n a p N V 0 =
      rfPoint n a p N V 0 := by
  simp only [smul_smul,← sq,← Complex.ofReal_pow,← Finset.sum_smul,← Complex.ofReal_sum,hv.unit,
    Complex.ofReal_one,one_smul]

theorem rfReturn_error (hv : StripColumn n a V) (p : ℕ) :
    ‖tagProject (rfTagWidth n a p) (rfSignalRoom n a p)
      ((run (rfSignal n a p)).symm (rfGoal n a p _ V)) -
      channelSine a • rfPoint n a p _ V 0‖ ≤ (2:ℝ)^a * (2*((2:ℝ)^p)⁻¹) := by
  rw [← rfRetrace hv,rfGoal]
  simp only [map_sum,map_smul,Finset.smul_sum,← Finset.sum_sub_distrib]
  apply finiteError (by positivity) (Fintype.card_fin _).le
  intro i
  rw [rfSignal_reverse hv,smul_comm (channelSine a),← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hv.amp_bound i)).trans
    (rfEntry_error hv p i _ (sampleTag_norm _ _))
end FourierSchur.SmallUniform

end
end

-- Main Bundle Route Print
section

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
    BinaryPrinted (fun i => mbForward (hl i) (ha i)) :=
  (mbZip_print hf hg hl ha).comp (mbScatter_print hf hg hl ha)
    (mbInput_fast hf hg) (mbInput_fast hf hg)

theorem mbBackward_print (hf : Fast f) (hg : Fast g) (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbBackward (hl i) (ha i)) :=
  (mbReturn_print hf hg hl ha).comp (mbUnzip_print hf hg hl ha)
    (mbOutput_fast hf hg) (mbInput_fast hf hg)

theorem mbRoute_print (hf : Fast f) (hg : Fast g) (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    Uniform parameters (fun i => mbRouteWidth (f i) (g i)) (fun i => mbRoute (hl i) (ha i)) :=
  codec_print (mbInput_fast hf hg) (mbOutput_fast hf hg)
    (mbForward_print hf hg hl ha) (mbBackward_print hf hg hl ha)

theorem mbRouteWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun i => mbRouteWidth (f i) (g i)) := by
  have hh := mbWidth_fast hg
  have ht := nplus (fast_const 2) (wordOpFee_fast .times hh)
  have hs := nplus (fast_const 2) (wordOpFee_fast .diff hh)
  have hp := nplus (fast_const 2) (wordOpFee_fast .plus hh)
  have h₂ := fast_const (α:=ℕ) 2
  have h₄ := fast_const (α:=ℕ) 4
  have h₁ : Fast (fun i => mbJoinFee (g i)) :=
    nplus (nplus (nplus h₂ (nplus h₄ ht)) hp) h₂
  have h₃ : Fast (fun i => mbLetterFee (g i)) :=
    nplus (nplus (nplus h₂ (nplus (nplus h₂ (nplus (nplus h₄ ht) h₂)) ht)) hs) h₂
  have h₅ : Fast (fun i => mbTagFee (g i)) :=
    nplus (nplus (nplus h₄ ht) h₂) h₂
  have hc := nplus (mbPass_fast hf hg)
    (stableCost_fast hf (bits_small.binary.comp hf) (index_fast.comp hg))
  have hr := stableCost_fast hf (bits_small.binary.comp hg) (index_fast.comp hg)
  have hx := nplus hc (nprod h₁ hf)
  have hy := nplus (nplus (nprod h₃ hf) (nprod h₅ hf)) hr
  exact nplus (nplus (nplus (nplus (mbInput_fast hf hg) (mbOutput_fast hf hg)) hx) hy)
    (fast_const 3)

end FourierSchur.SmallUniform

end
end

-- Main Readout Permutation
section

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

theorem exponent : Rank.omega < 4 := lt_of_le_of_lt Rank.omega_le_three (by norm_num)
def backend : MainShear.Family 4 := Classical.choice (MainShear.uniform_product exponent)
theorem room (q : ℕ) : q+1+q ≤ span q := by unfold span; omega
def budget (q : ℕ) := 4 + 54*MainHorner.cap backend (by decide : 0<1) (span_pos q)
def attach (hq : 0<q) (j : Fin b) := (constantMap q j).pair (liftMap hq)
def detach (hq : 0<q) :=
  (dropMap hq).comp (BinaryMap.snd (MainHorner.size 1 (span q)) (pl (by decide : 0<1) hq))

def maps (hq : 0<q) (j : Fin b) (rev : Bool) : BinaryMap (CountGate.size q) (CountGate.size q) :=
  let mid := if rev then pullTriple backend (by decide : 0<1) (span_pos q) hq (room q)
    else pushTriple backend (by decide : 0<1) (span_pos q) hq (room q)
  (detach hq).comp (mid.comp (attach hq j))

theorem attach_run (hq : 0<q) (j : Fin b) (x : CountGate.Data q) :
    ComputesBits (attach hq j) (code x) (reg (words q j,expand q x)) :=
  (constant_run _ _ _).pair (lift_run hq x)

theorem detach_run (hq : 0<q) (x : ShearGatesCost.Reg 1 (span q) q) :
    ComputesBits (detach hq) (reg x) (code ((expand q).symm x.2)) :=
  (drop_run hq x.2).comp (ComputesBits.snd (pl (by decide : 0<1) hq)
    (block x.1) (join (block x.2.1) (block x.2.2)))

theorem maps_bound (hq : 0<q) (j : Fin b) (rev : Bool) : (maps hq j rev).count ≤ budget q := by
  have hi : (attach hq j).count = 4 := rfl
  have ho : (detach hq).count = 0 := rfl
  have h₀ := cap_push (F:=backend) (hn:=(by decide : 0<1)) (hw:=span_pos q) hq (room q) false
  have h₁ := cap_push (F:=backend) (hn:=(by decide : 0<1)) (hw:=span_pos q) hq (room q) true
  have h₂ := cap_pull (F:=backend) (hn:=(by decide : 0<1)) (hw:=span_pos q) hq (room q) false
  have h₃ := cap_pull (F:=backend) (hn:=(by decide : 0<1)) (hw:=span_pos q) hq (room q) true
  cases rev <;> simp only [maps,Bool.false_eq_true,if_false,if_true,pushTriple,pullTriple,
    charge_c,hi,ho,budget] <;> omega

def pass (hq : 0<q) (j : Fin b) (rev : Bool) :=
  (maps hq j rev).pad (budget q) (maps_bound hq j rev)

theorem forward (hq : 0<q) (j : Fin b) (x : Bits (CountGate.size q)) :
    ComputesBits (pass hq j false) x (CountGate.perm (rounded q j) q x) := by
  obtain ⟨z,rfl⟩ := (CountGate.bits q).surjective x
  have hp : CountGate.perm (rounded q j) q (CountGate.bits q z) =
      CountGate.bits q (CountGate.action (rounded q j) q z) := by
    simp only [CountGate.perm,Equiv.trans_apply,Equiv.symm_apply_apply]
  rw [hp,rounded,CountGate.forward]
  exact ((detach_run hq _).comp ((pushTriple_run backend (by decide : 0<1) (span_pos q) hq
    (room q) _).comp (attach_run hq j z))).pad (maps_bound hq j false)

theorem reverse (hq : 0<q) (j : Fin b) (x : Bits (CountGate.size q)) :
    ComputesBits (pass hq j true) x ((CountGate.perm (rounded q j) q).symm x) := by
  obtain ⟨z,rfl⟩ := (CountGate.bits q).surjective x
  have hp : (CountGate.perm (rounded q j) q).symm (CountGate.bits q z) =
      CountGate.bits q ((CountGate.action (rounded q j) q).symm z) := by
    simp only [CountGate.perm,Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.symm_apply_apply]
  rw [hp,rounded,CountGate.backward]
  exact ((detach_run hq _).comp ((pullTriple_run backend (by decide : 0<1) (span_pos q) hq
    (room q) _).comp (attach_run hq j z))).pad (maps_bound hq j true)

end FourierSchur.MainReadout

end
end

-- Small Uniform Chronology Positive Scan Charge
section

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
    (routeOne L i).count=0+(0+0)+positiveCellFee L true := rfl

theorem routeAll_count (L : ℕ) :
    (routeAll L).count=positiveCellFee L true * positiveCodes L := by
  change (routeOne L 0).count * positiveCodes L = _
  rw [routeOne_count]
  simp

theorem hit_count (L t i : ℕ) : (hitOne L t i).count=positiveCellFee L true+6 := by
  rw [hitOne,positiveAnd,count_choice,count_tileBit]
  have hl : ((live L).comp (source L i)).count=0 := rfl
  rw [hl,count_flag]
  omega

theorem plusAll_count (L : ℕ) :
    (plusAll L).count=sumFee (positivePowerWidth L)*positiveDegrees L := by
  change (plusOne L 0).count*positiveDegrees L = _
  rw [show (plusOne L 0).count=0+0+sumFee (positivePowerWidth L) from rfl]
  simp

theorem merge_count (L : ℕ) :
    (merge L).count=2+(plusAll L).count+4*positiveSlotWidth L := by
  have hu : (mergeNew L).count = 2+(0+(0+0+(plusAll L).count)) := rfl
  change 0 + ((0+(mergeNew L).count) + (0+0)) + 4*positiveSlotWidth L = _
  rw [hu]
  omega

theorem roll_fee (L : ℕ) :
    (roll L 0 0).count=positiveCellFee L true+6+(2+(plusAll L).count+4*positiveSlotWidth L) := by
  change 0+(hitOne L 0 0).count+(0+0+0)+(merge L).count=_
  rw [hit_count,merge_count]
  omega

theorem empty_count (L : ℕ) : (empty L).count=4 := rfl

theorem state_count (L : ℕ) (cont : Bool) :
    (state L cont).count =
      (2+(2+(if cont then (collect L 0).count else 4))+4*positiveSlotWidth L)*positiveCodes L := by
  change (nextSlot L cont 0).count*positiveCodes L=_
  rw [nextSlot,count_choice,lastSlot,count_flag]
  have hu : (own L).count=2 := rfl
  cases cont <;> simp only [hu,Bool.false_eq_true,if_false,if_true,empty_count]

theorem advance_count (L : ℕ) :
    (advance L).count=(state L true).count+(routeAll L).count+
      ((state L false).count+2)+4*positiveHalfWidth L := by
  have h₁ : (fullRecord L).count=(0+(state L true).count)+(routeAll L).count := rfl
  have h₂ : (resetRecord L).count=(0+(state L false).count)+2 := rfl
  change 0+(0+(fullRecord L).count+(0+(resetRecord L).count))+4*positiveHalfWidth L=_
  rw [h₁,h₂]
  omega

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Plan TM
section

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
    TableBits (fun q => stripFirst (b q) (H q) (j q) (i q) x) := by
  cases x
  · exact hh hi
  · exact fixedWord_fast hz hj
  exact fixedWord_fast hz hj

theorem stripSecond_fast (hu : BinaryBank H) (hl : BinaryBank L) {i j : ℕ → ℕ}
    (hj : Fast j) (hi : Fast i) (x : RfArg) :
    TableBits (fun q => stripSecond (H q) (L q) (j q) (i q) x) := by
  cases x
  · exact hu hi
  · exact hl hi
  exact hl hj

theorem stripLast_fast (hN : Fast a) (hz : Fast b) (hn : Fast f) (hw : Fast e)
    (hr : BinaryBank R) (hc : BinaryBank C) {j : ℕ → ℕ} (hj : Fast j) (x : StripField) :
    TableBits (fun q => stripLast (a q) (b q) (f q) (e q) (R q) (C q) (j q) x) := by
  cases x
  · exact stripUsedBank_fast hN hz hn hw hj
  · exact stripLessBank_fast hN hz hn hw hj
  · exact hr hj
  · exact hc hj
  exact fixedWord_fast hz hn

theorem stripPlan_fast (hN : Fast a) (hz : Fast b) (hn : Fast f) (hw : Fast e)
    (hh : BinaryBank H) (hl : BinaryBank L) (hr : BinaryBank R) (hc : BinaryBank C) :
    TableRows (fun q => stripPlan (a q) (b q) (f q) (e q) (H q) (L q) (R q) (C q)) := by
  intro i hi
  exact concat_fast (stripMatrixFee_fast hn hw stripHit)
    (stripMatrixRows_fast hN hz hn hw stripHit (stripFirst_fast hz hh))
    (concat_fast (stripMatrixFee_fast hn hw stripEarlier)
      (stripMatrixRows_fast (stripMidBase_fast hN hn hw) hz hn hw stripEarlier
        (stripSecond_fast (stripUsedBank_fast hN hz hn hw) hl))
      (eRows_fast stripWrite (stripFinal_fast hN hn hw) hz hw (stripLast_fast hN hz hn hw hr hc))) hi

theorem stripPlanOut_fast (hN : Fast a) (hz : Fast b) (hn : Fast f) (hw : Fast e) (hs : Fast c)
    (hr : BinaryBank R) (hc : BinaryBank C) :
    TableBits (fun q => stripPlanOut (a q) (b q) (f q) (e q) (c q) (R q) (C q)) :=
  interleave_fast hs (fun {_} hi => eItem_fast stripWrite (stripFinal_fast hN hn hw) hz hw
    (stripLast_fast hN hz hn hw hr hc) hi)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Wrap Print
section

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
    Fast (fun q => rfDecoderWidth (f q) (g q) (l q)) :=
  nplus (nplus (nplus (decodeBackWidth_fast hf hg) (nplus (pathSpan_fast.comp hf) hl))
    (nplus (pathSpan_fast.comp hf) (rfTerminalWidth_fast hf hg))) (decodeFrontWidth_fast hf hg)

variable {D : ∀ q, Circuit (l q)}

theorem rfDecoder_print (hf : Fast f) (hg : Fast g) (hl : Fast l)
    (hn : ∀ q, rfPrefixSpan (f q) (g q) ≤ l q)
    (hn₂ : ∀ q, 2≤f q) (hd₂ : ∀ q, 2≤g q)
    (hc : Uniform parameters l D) :
    Uniform parameters (fun q => rfDecoderWidth (f q) (g q) (l q))
      (fun q => rfDecoder (hn q) (D q)) := by
  have hw := rfDecoderWidth_fast hf hg hl
  have hp := pathSpan_fast.comp hf
  have ha := widen_uniform (decodeBack_print hf hg hn₂ hd₂) hw (fun _ => rfWrapBack _ _ _)
  have hb := widen_uniform (carry_uniform hc hp) hw (fun q => rfWrapCore (hn q))
  have ht := widen_uniform (carry_uniform (rfTerminal_print hf hg) hp) hw
    (fun _ => rfWrapTerminal _ _ _)
  have he := widen_uniform (decodeFront_reverse_print hf hg hn₂ hd₂) hw (fun _ => rfWrapFront _ _ _)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append ha hb) (TMAdjoint.uniform_append ht he)

theorem rfDecoder_reverse_print (hf : Fast f) (hg : Fast g) (hl : Fast l)
    (hn : ∀ q, rfPrefixSpan (f q) (g q) ≤ l q)
    (hn₂ : ∀ q, 2≤f q) (hd₂ : ∀ q, 2≤g q)
    (hc : Uniform parameters l D) :
    Uniform parameters (fun q => rfDecoderWidth (f q) (g q) (l q))
      (fun q => dagger (rfDecoder (hn q) (D q))) :=
  TMAdjoint.uniform_dagger (rfDecoder_print hf hg hl hn hn₂ hd₂ hc)

end FourierSchur.SmallUniform

end
end
