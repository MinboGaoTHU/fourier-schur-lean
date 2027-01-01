import FourierSchur.CircuitAssembly.CountRates
import FourierSchur.Uniformity.StageIOBounds
import FourierSchur.Interactions.ApproximateDesigns
import FourierSchur.CircuitPrimitives.SmallAmplify
import FourierSchur.RowOperations.RowRecursionSplitLength
import FourierSchur.Hecke.SuccessiveMeasurements
import FourierSchur.Uniformity.BranchBchRate

-- Small Uniform Chronology Positive Matrix Sign
section

/-! # Signed multiplication and sign comparison for a quotient -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join)
open CTwoDet (Words)
open scoped Classical
variable {n m N k t s r w z i j d a b c p L : ℕ} {v : ℕ → Bool}
variable {X Y Z : ℕ → ℕ} {x y : BitVec w} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}

def pmSignFee (w : ℕ) := mulFee (2*w+2)+sltFee (2*w+2)
def pmSignBit (n w : ℕ) := sltAddr (n+mulFee (2*w+2)) (2*w+2)
def pmSign (n z w : ℕ) (X Y : ℕ → ℕ) :=
  let t := 2*w+2
  concatAt (mulFee t) (mulRows n z t (signHigh w X) (signHigh w Y))
    (sltRows (n+mulFee t) t (mulWord n t) (fun _ => z))

theorem pmSign_before (n w : ℕ) : pmSignBit n w < n+pmSignFee w := by
  rw [pmSignFee,← Nat.add_assoc]
  exact slt_before _ _

theorem pmSign_safe (hw : 0<w) (hz : z<n) (hx : Accepts n w X) (hy : Accepts n w Y) :
    Live n (pmSignFee w) (pmSign n z w X Y) :=
  concat_safe (mul_safe hz (signHigh_safe hw hx _) (signHigh_safe hw hy _))
    (slt_safe (by omega) (mul_before _ _) (fun _ _ => hz.trans_le (Nat.le_add_right ..)))

theorem pmSign_run (hw : 0<w) (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (hr : Runs n (pmSignFee w) (pmSign n z w X Y) v) :
    v (pmSignBit n w) = decide (x.toInt*y.toInt < 0) := by
  obtain ⟨ha,hb⟩ := concat_run hr
  have hp := mul_run hz (signHigh_stores hw hx _) (signHigh_stores hw hy _) ha
  have hh := slt_run (by omega) hp (zero_stores hz _) hb
  rw [ElementaryBits.signed_mul,show (0 : BitVec (2*w+2)).toInt = 0 by simp] at hh
  exact hh

theorem pmSignFee_fast (he : Fast e) : Fast (fun q => pmSignFee (e q)) := by
  have ht := nplus (nprod (fast_const 2) he) (fast_const 2)
  exact nplus (mulFee_fast ht) (sltFee_fast ht)

theorem pmSignBit_fast (hl : Fast l) (he : Fast e) :
    Fast (fun q => pmSignBit (l q) (e q)) := by
  have ht := nplus (nprod (fast_const 2) he) (fast_const 2)
  exact sltAddr_fast (nplus hl (mulFee_fast ht)) ht

theorem pmSign_fast (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => pmSign (l q) (f q) (e q) (S q) (T q)) := by
  intro i hi
  have ha := nplus (nprod (fast_const 2) he) (fast_const 2)
  exact concat_fast (mulFee_fast ha)
    (mulRows_fast hl hf ha (signHigh_fast he hs) (signHigh_fast he ht))
    (sltRows_fast (nplus hl (mulFee_fast ha)) ha (mulWord_fast hl ha) (fun {_} _ => hf)) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Quotient
section

/-! # Magnitude by integer binary search on the two squared words -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join)
open CTwoDet (Words)
open scoped Classical
variable {n m N k t s r w z i j d a b c p L : ℕ} {v : ℕ → Bool}
variable {X Y Z : ℕ → ℕ} {x y : BitVec w} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}

open ElementaryRatio (divWidth divInputs root division)

def pmQFee (w p : ℕ) :=
  let t := divWidth w p
  mulFee t + (mulFee t + (mulFee t + rootFee t (w+p+1)))
def pmQWord (n z w p : ℕ) :=
  let t := divWidth w p
  rootWord (n+mulFee t+mulFee t+mulFee t) z t (w+p+1)
def pmQuot (n z w p : ℕ) (X Y : ℕ → ℕ) :=
  let t := divWidth w p
  let a := n+mulFee t
  let b := a+mulFee t
  concatAt (mulFee t) (mulRows n z t (signHigh w X) (signHigh w X))
    (concatAt (mulFee t) (mulRows a z t (mulWord n t) (powerWord z (2*p)))
      (concatAt (mulFee t) (mulRows b z t (signHigh w Y) (signHigh w Y))
        (rootRows (b+mulFee t) z t (w+p+1) (mulWord a t) (mulWord b t))))

theorem pmQuot_before (hz : z<n) (w p : ℕ) :
    Accepts (n+pmQFee w p) (w+p+1) (pmQWord n z w p) := by
  unfold pmQFee
  dsimp only
  rw [← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
  exact root_before (hz.trans_le ((Nat.le_add_right ..).trans
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))) _ _

theorem pmQuot_safe (hw : 0<w) (hz : z+2≤n) (hx : Accepts n w X) (hy : Accepts n w Y) (p : ℕ) :
    Live n (pmQFee w p) (pmQuot n z w p X Y) := by
  let t := divWidth w p
  have ht : z<n := by omega
  have ha : n≤n+mulFee t := Nat.le_add_right ..
  have hb := ha.trans (Nat.le_add_right _ (mulFee t))
  have hc := hb.trans (Nat.le_add_right _ (mulFee t))
  have hh := (signHigh_safe hw hy t).weaken hb
  exact concat_safe (mul_safe ht (signHigh_safe hw hx _) (signHigh_safe hw hx _))
    (concat_safe (mul_safe (ht.trans_le ha) (mul_before _ _) (power_safe (hz.trans ha) _ _))
      (concat_safe (mul_safe (ht.trans_le hb) hh hh)
        (root_safe (by unfold t divWidth;omega) (hz.trans hc)
          ((mul_before _ _).weaken (Nat.le_add_right ..)) (mul_before _ _) _)))

theorem pmQuot_run (hw : 0<w) (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (hr : Runs n (pmQFee w p) (pmQuot n z w p X Y) v) :
    Stores v (pmQWord n z w p) (division p (x,y)).2 := by
  obtain ⟨ha,hb⟩ := concat_run hr
  obtain ⟨hc,hd⟩ := concat_run hb
  obtain ⟨he,hf⟩ := concat_run hd
  have h₁ := signHigh_stores hw hx (divWidth w p)
  have h₂ := signHigh_stores hw hy (divWidth w p)
  have h₃ := mul_run hz (mul_run hz h₁ h₁ ha) (power_int hz (2*p) _) hc
  have h₄ := mul_run hz h₂ h₂ he
  have h₅ := root_run (by unfold divWidth;omega) hz h₃ h₄ hf
  simp only [division,divInputs,sq,BitVec.ofInt_mul]
  exact h₅

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Division
section

/-! # Actual ratio division on all pairs, including a zero divisor -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join)
open CTwoDet (Words)
open scoped Classical
variable {n m N k t s r w z i j d a b c p L : ℕ} {v : ℕ → Bool}
variable {X Y Z : ℕ → ℕ} {x y : BitVec w} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}

open ElementaryRatio (divWidth division)

def pmDivFee (w p : ℕ) := pmSignFee w + pmQFee w p
def pmDivWord (n z w p : ℕ) := pmQWord (n+pmSignFee w) z w p
def pmDiv (n z w p : ℕ) (X Y : ℕ → ℕ) :=
  concatAt (pmSignFee w) (pmSign n z w X Y) (pmQuot (n+pmSignFee w) z w p X Y)

theorem pmDiv_before (hz : z<n) (w p : ℕ) :
    pmSignBit n w < n+pmDivFee w p ∧
    Accepts (n+pmDivFee w p) (w+p+1) (pmDivWord n z w p) := by
  rw [pmDivFee,← Nat.add_assoc]
  exact ⟨(pmSign_before _ _).trans_le (Nat.le_add_right ..),
    pmQuot_before (hz.trans_le (Nat.le_add_right ..)) _ _⟩

theorem pmDiv_safe (hw : 0<w) (hz : z+2≤n) (hx : Accepts n w X) (hy : Accepts n w Y) (p : ℕ) :
    Live n (pmDivFee w p) (pmDiv n z w p X Y) := by
  have ha := Nat.le_add_right n (pmSignFee w)
  exact concat_safe (pmSign_safe hw (by omega) hx hy)
    (pmQuot_safe hw (hz.trans ha) (hx.weaken ha) (hy.weaken ha) p)

theorem pmDiv_run (hw : 0<w) (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (hr : Runs n (pmDivFee w p) (pmDiv n z w p X Y) v) :
    v (pmSignBit n w) = (division p (x,y)).1 ∧
      Stores v (pmDivWord n z w p) (division p (x,y)).2 := by
  obtain ⟨ha,hb⟩ := concat_run hr
  exact ⟨pmSign_run hw hz hx hy ha,pmQuot_run hw hz hx hy hb⟩

theorem pmDivWidth_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => divWidth (e q) (g q)) :=
  nplus (nplus (nprod (fast_const 2) he) (nprod (fast_const 2) hg)) (fast_const 4)

theorem pmDivFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => pmDivFee (e q) (g q)) := by
  have hw := pmDivWidth_fast he hg
  have ha := mulFee_fast hw
  exact nplus (pmSignFee_fast he) (nplus ha (nplus ha (nplus ha
    (rootFee_fast hw (nplus (nplus he hg) (fast_const 1))))))

theorem pmDivWord_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) :
    TableBits (fun q => pmDivWord (l q) (f q) (e q) (g q)) := by
  intro i hi
  have hw := pmDivWidth_fast he hg
  have ha := mulFee_fast hw
  have ht := nplus hl (pmSignFee_fast he)
  exact rootWord_fast (nplus (nplus (nplus ht ha) ha) ha) hf hw (nplus (nplus he hg) (fast_const 1)) hi

theorem pmDiv_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => pmDiv (l q) (f q) (e q) (g q) (S q) (T q)) := by
  intro i hi
  have hw := pmDivWidth_fast he hg
  have ha := mulFee_fast hw
  have hn := nplus hl (pmSignFee_fast he)
  have hb := nplus hn ha
  have hc := nplus hb ha
  exact concat_fast (pmSignFee_fast he) (pmSign_fast hl hf he hs ht)
    (concat_fast ha (mulRows_fast hn hf hw (signHigh_fast he hs) (signHigh_fast he hs))
      (concat_fast ha (mulRows_fast hb hf hw (mulWord_fast hn hw)
        (powerWord_fast hf (nprod (fast_const 2) hg)))
        (concat_fast ha (mulRows_fast hc hf hw (signHigh_fast he ht) (signHigh_fast he ht))
          (rootRows_fast (nplus hc ha) hf hw (nplus (nplus he hg) (fast_const 1))
            (mulWord_fast hb hw) (mulWord_fast hc hw))))) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Update
section

/-! # Applying a trace correction to every matrix entry -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join)
open CTwoDet (Words)
open scoped Classical
variable {n m N k t s r w z i j d a b c p L : ℕ} {v : ℕ → Bool}
variable {X Y Z : ℕ → ℕ} {x y : BitVec w} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}

variable {D E F : PMat} {M U : Words (Fin r) w} {D' E' F' : ℕ → PMat}

def pmPick (z i j : ℕ) (X : ℕ → ℕ) := if i=j then X else (fun _ => z)
def pmStepFee (w : ℕ) := mulFee w+diffFee w
def pmStepWord (n w : ℕ) := diffWord (n+mulFee w) w
def pmEntryStep (n z w k i j : ℕ) (X Y : ℕ → ℕ) :=
  concatAt (mulFee w) (mulRows n z w (fixedWord z (k+1)) Y)
    (diffRows (n+mulFee w) z w (pmPick z i j X) (mulWord n w))

theorem pmStep_before (n w : ℕ) :
    Accepts (n+pmStepFee w) w (pmStepWord n w) := by
  rw [pmStepFee,← Nat.add_assoc]
  exact diff_before _ _

theorem pmStep_safe (hz : z+2≤n) (hx : Accepts n w X) (hy : Accepts n w Y) (k i j : ℕ) :
    Live n (pmStepFee w) (pmEntryStep n z w k i j X Y) := by
  have ha := Nat.le_add_right n (mulFee w)
  have hu : Accepts n w (pmPick z i j X) := by
    unfold pmPick
    split
    · exact hx
    exact fun _ _ => show z<n by omega
  exact concat_safe (mul_safe (by omega) ((fixedWord_safe _ _ _).weaken hz) hy)
    (diff_safe (hz.trans ha) (hu.weaken ha) (mul_before _ _))

theorem pmStep_run (hz : FixedPair v z) (hx : Stores v X (CTwoDet.tr M)) (i j : Fin r)
    (hy : Stores v Y (M i j))
    (hr : Runs n (pmStepFee w) (pmEntryStep n z w k i.val j.val X Y) v) :
    Stores v (pmStepWord n w) (CTwoDet.update k M i j) := by
  obtain ⟨ha,hb⟩ := concat_run hr
  have hp : Stores v (pmPick z i.val j.val X)
      (CTwoDet.tr M * (((1 : Matrix (Fin r) (Fin r) ℤ) i j) : BitVec w)) := by
    by_cases h : i=j
    · subst j
      simpa only [pmPick,if_true,Matrix.one_apply_eq,Int.cast_one,mul_one] using hx
    · have hu : i.val ≠ j.val := fun hh => h (Fin.ext hh)
      simpa only [pmPick,if_neg hu,Matrix.one_apply_ne h,Int.cast_zero,mul_zero] using zero_stores hz w
  have hc : Stores v (fixedWord z (k+1)) (((k:ℤ)+1):BitVec w) := by
    rw [Int.cast_natCast,← Nat.cast_succ]
    exact const_stores hz _ _
  rw [CTwoDet.update,neg_mul,← sub_eq_add_neg]
  exact diff_run hz hp (mul_run hz hc hy ha) hb

theorem pmStepFee_fast (he : Fast e) : Fast (fun q => pmStepFee (e q)) :=
  nplus (mulFee_fast he) (diffFee_fast he)

theorem pmStepWord_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => pmStepWord (l q) (e q)) :=
  fun {_} hi => diffWord_fast (nplus hl (mulFee_fast he)) he hi

theorem pmStep_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hu : Fast u) (ho : Fast o) (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => pmEntryStep (l q) (f q) (e q) (g q) (u q) (o q) (S q) (T q)) := by
  intro i hi
  have hh : TableBits (fun q => pmPick (f q) (u q) (o q) (S q)) := by
    intro j hj
    simp only [pmPick,ite_apply]
    exact A2TM.choose (p:=fun q => u q=o q) (nat_eq.comp (hu.pair ho)) (hs hj) hf
  exact concat_fast (mulFee_fast he)
    (mulRows_fast hl hf he (fixedWord_fast hf (nplus hg (fast_const 1))) ht)
    (diffRows_fast (nplus hl (mulFee_fast he)) hf he hh (mulWord_fast hl he)) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Round
section

/-! # One division-free step, sharing the matrix product and its trace -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join)
open CTwoDet (Words)
open scoped Classical
variable {n m N k t s r w z i j d a b c p L : ℕ} {v : ℕ → Bool}
variable {X Y Z : ℕ → ℕ} {x y : BitVec w} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}

variable {D E F : PMat} {M U : Words (Fin r) w} {D' E' F' : ℕ → PMat}

def pmRoundFee (r w : ℕ) := pmMFee r w+(hornerFee w r+pmFee r (pmStepFee w))
def pmRoundBase (n r w : ℕ) := n+pmMFee r w+hornerFee w r
def pmRoundBank (n r w i j : ℕ) :=
  pmStepWord (pmAt (pmRoundBase n r w) r (pmStepFee w) i j) w
def pmRound (n z r w k : ℕ) (D E : PMat) :=
  let a := n+pmMFee r w
  let B := pmMBank n z r w
  concatAt (pmMFee r w) (pmMM n z r w D E)
    (concatAt (hornerFee w r) (pmTrace a z w B)
      (pmGrid r (pmStepFee w) (fun i j =>
        pmEntryStep (pmAt (pmRoundBase n r w) r (pmStepFee w) i j) z w k i j
          (hornerPrev a z w r) (B i j))))

theorem pmRound_before (n r w : ℕ) :
    PMReady (n+pmRoundFee r w) r w (pmRoundBank n r w) := by
  rw [pmRoundFee,← Nat.add_assoc,← Nat.add_assoc]
  exact pmGrid_before (fun _ _ _ _ => pmStep_before _ _)

theorem pmRound_safe (hz : z+2≤n) (ha : PMReady n r w D) (hb : PMReady n r w E) (k : ℕ) :
    Live n (pmRoundFee r w) (pmRound n z r w k D E) := by
  have ht : z<n := by omega
  have hp := pmMM_before ht r w
  have hh := Nat.le_add_right n (pmMFee r w)
  apply concat_safe (pmMM_safe ht ha hb)
  apply concat_safe (pmTrace_safe (hz.trans hh) hp)
  apply pmGrid_safe
  intro i hi j hj
  have hx := pmAt_le (pmRoundBase n r w) r (pmStepFee w) i j
  have hu := (Nat.le_add_right (n+pmMFee r w) (hornerFee w r)).trans hx
  exact pmStep_safe ((hz.trans hh).trans hu)
    ((horner_before (ht.trans_le hh) w r).weaken hx) ((hp i hi j hj).weaken hu) _ _ _

theorem pmRound_run (hz : FixedPair v z) (ha : PMRead v D M) (hb : PMRead v E U)
    (hr : Runs n (pmRoundFee r w) (pmRound n z r w k D E) v) :
    PMRead v (pmRoundBank n r w) (CTwoDet.update k (CTwoDet.mm (M,U))) := by
  obtain ⟨hh,hs⟩ := concat_run hr
  obtain ⟨ht,he⟩ := concat_run hs
  have hm := pmMM_run hz ha hb hh
  have hu := pmTrace_run hz hm ht
  exact fun i j => pmStep_run hz hu i j (hm i j) (pmGrid_run he i j)

theorem pmRoundFee_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmRoundFee (f q) (e q)) :=
  nplus (pmMFee_fast hf he) (nplus (hornerFee_fast he hf) (pmFee_fast hf (pmStepFee_fast he)))

theorem pmRoundBase_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmRoundBase (l q) (f q) (e q)) :=
  nplus (nplus hl (pmMFee_fast hf he)) (hornerFee_fast he hf)

theorem pmRoundBank_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    PMFast (fun q => pmRoundBank (l q) (f q) (e q)) :=
  fun {_} hi {_} hj {_} hb => pmStepWord_fast
    (pmAt_fast (pmRoundBase_fast hl hf he) hf (pmStepFee_fast he) hi hj) he hb

theorem pmRound_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e) (hu : Fast u)
    (hd : PMFast D') (hx : PMFast E') :
    TableRows (fun q => pmRound (l q) (g q) (f q) (e q) (u q) (D' q) (E' q)) := by
  intro t ht
  have hb := nplus hl (pmMFee_fast hf he)
  have hm : PMFast (fun q => pmMBank (l q) (g q) (f q) (e q)) := pmMBank_fast hl hg hf he
  exact concat_fast (pmMFee_fast hf he) (pmMM_fast hl hg hf he hd hx)
    (concat_fast (hornerFee_fast he hf) (pmTrace_fast hb hg he hm)
      (pmGrid_fast hf (pmStepFee_fast he)
        (fun {_ _} hi hj => pmStep_fast
          (pmAt_fast (pmRoundBase_fast hl hf he) hf (pmStepFee_fast he) hi hj) hg he hu hi hj
          (hornerPrev_fast hb hg he hf) (hm hi hj)))) ht

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Recurrence
section

/-! # Unrolling the shared trace recurrence at every admission rank -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join)
open CTwoDet (Words)
open scoped Classical
variable {n m N k t s r w z i j d a b c p L : ℕ} {v : ℕ → Bool}
variable {X Y Z : ℕ → ℕ} {x y : BitVec w} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}

variable {D E F : PMat} {M U : Words (Fin r) w} {D' E' F' : ℕ → PMat}

def pmEye (z i j : ℕ) := fixedWord z (if i=j then 1 else 0)
def pmLoopFee (r w k : ℕ) := pmRoundFee r w*k
def pmLoopAt (n r w k : ℕ) := n+pmLoopFee r w k
def pmLoopBank (n z r w k : ℕ) :=
  if k=0 then pmEye z else pmRoundBank (pmLoopAt n r w (k-1)) r w
def pmLoop (n z r w : ℕ) (D : PMat) :=
  tile (pmRoundFee r w) (fun k =>
    pmRound (pmLoopAt n r w k) z r w k (pmLoopBank n z r w k) D)

theorem pmEye_run (hz : FixedPair v z) (r w : ℕ) :
    PMRead v (pmEye z) (CTwoDet.encode w (1 : Matrix (Fin r) (Fin r) ℤ)) := by
  intro i j
  by_cases h : i=j
  · subst j
    simp only [pmEye,if_true,CTwoDet.encode,Matrix.one_apply_eq,Int.cast_one]
    exact const_stores hz 1 w
  · have hn : i.val≠j.val := fun hh => h (Fin.ext hh)
    simp only [pmEye,if_neg hn,CTwoDet.encode,Matrix.one_apply_ne h,Int.cast_zero]
    exact const_stores hz 0 w

theorem pmLoop_next (n z r w k : ℕ) :
    pmLoopBank n z r w (k+1) = pmRoundBank (pmLoopAt n r w k) r w := by
  rw [pmLoopBank,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]

theorem pmLoop_before (hz : z+2≤n) (r w k : ℕ) :
    PMReady (pmLoopAt n r w k) r w (pmLoopBank n z r w k) := by
  cases k with
  | zero =>
    rw [pmLoopBank,if_pos rfl,pmLoopAt,pmLoopFee,Nat.mul_zero,Nat.add_zero]
    exact fun _ _ _ _ => (fixedWord_safe _ _ _).weaken hz
  | succ k =>
    rw [pmLoop_next,pmLoopAt,pmLoopFee,Nat.mul_succ,← Nat.add_assoc]
    exact pmRound_before _ _ _

theorem pmLoop_safe (hz : z+2≤n) (hd : PMReady n r w D) (k : ℕ) :
    Live n (pmLoopFee r w k) (pmLoop n z r w D) := by
  apply tile_safe
  intro i hi
  have hp : n ≤ pmLoopAt n r w i := Nat.le_add_right ..
  exact pmRound_safe (hz.trans hp) (pmLoop_before hz _ _ _) (hd.lift hp) i

theorem pmLoop_run {M : Matrix (Fin r) (Fin r) ℤ} (hz : FixedPair v z)
    (hd : PMRead v D (CTwoDet.encode w M))
    (hr : Runs n (pmLoopFee r w k) (pmLoop n z r w D) v) :
    PMRead v (pmLoopBank n z r w k) (CTwoDet.encode w (CTwoDet.recur M k)) := by
  suffices hg : ∀ i≤k, PMRead v (pmLoopBank n z r w i)
      (CTwoDet.encode w (CTwoDet.recur M i)) from hg k le_rfl
  intro i hi
  induction i with
  | zero =>
    rw [pmLoopBank,if_pos rfl,CTwoDet.recur]
    exact pmEye_run hz _ _
  | succ i ih =>
    rw [pmLoop_next,← CTwoDet.cast_update]
    exact pmRound_run hz (ih (by omega)) hd (tile_run hr i hi)

theorem pmLoopFee_fast (hf : Fast f) (he : Fast e) (hu : Fast u) :
    Fast (fun q => pmLoopFee (f q) (e q) (u q)) :=
  nprod (pmRoundFee_fast hf he) hu

theorem pmLoopAt_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hu : Fast u) :
    Fast (fun q => pmLoopAt (l q) (f q) (e q) (u q)) :=
  nplus hl (pmLoopFee_fast hf he hu)

theorem pmLoopBank_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e) (hu : Fast u) :
    PMFast (fun q => pmLoopBank (l q) (g q) (f q) (e q) (u q)) := by
  intro i hi j hj b hb
  have ht := pmLoopAt_fast hl hf he (nat_sub.comp (hu.pair (fast_const 1)))
  simp only [pmLoopBank,ite_apply,pmEye]
  exact fast_if_eq (z:=0) hu (fixedWord_fast hg
    (A2TM.choose (p:=fun q => i q=j q) (nat_eq.comp (hi.pair hj)) (fast_const 1) (fast_const 0)) hb)
    (pmRoundBank_fast ht hf he hi hj hb)

theorem pmLoop_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e) (hd : PMFast D') :
    TableRows (fun q => pmLoop (l q) (g q) (f q) (e q) (D' q)) := by
  intro i hi
  apply tile_fast (pmRoundFee_fast hf he) hi
  intro j k hj hk
  exact pmRound_fast (pmLoopAt_fast hl hf he hj) hg hf he hj
    (pmLoopBank_fast hl hg hf he hj) hd hk

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Clock Error
section

/-! # A uniform binary precision schedule for the complete positive decoder -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallCycleControl (bits)
open ElementarySize (IsPolynomial)
open scoped Classical
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {ε : ℝ} {f g : ℕ → ℕ}

def psClock (n q : ℕ) := bits n+bits q+6

theorem psClock_small {α : Type} [Data α] {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Small (fun i => psClock (f i) (g i)) :=
  ((bits_small.comp hf).add (bits_small.comp hg)).add (Small.const 6)

theorem psClock_pos (n q : ℕ) : 0<psClock n q := by unfold psClock;omega

theorem psClock_size (n q : ℕ) : 64*((n+1)*(q+1)) ≤ 2^psClock n q := by
  rw [psClock,pow_add,pow_add,Nat.mul_comm 64]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (prefix_digits n) (prefix_digits q))

theorem psClock_capacity (n q : ℕ) : 32*n ≤ 2^psClock n q := by
  have h := psClock_size n q
  rw [Nat.mul_succ] at h
  omega

theorem psClock_scale (n q : ℕ) :
    64*((n:ℝ)*q) ≤ (2:ℝ)^psClock n q := by
  have h := (Nat.mul_le_mul_left 64 (Nat.mul_le_mul (Nat.le_succ n)
    (Nat.le_succ q))).trans (psClock_size n q)
  exact_mod_cast h

theorem psClock_error_aux (h : 64*((n:ℝ)*q) ≤ (2:ℝ)^L) (hq : 0<q) :
    2*((↑(4*L:ℕ):ℝ)*(6*(n:ℝ)*COneError.scale L))+(n:ℝ)/((2:ℝ)^L)^2 ≤ 1/(q:ℝ) := by
  let X := (2:ℝ)^L
  have hx : 1 ≤ X := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hl : (L:ℝ) ≤ X := by
    unfold X
    exact_mod_cast (Nat.lt_two_pow_self (n:=L)).le
  have hp : 0 < X := by linarith
  have h₁ : (L:ℝ) ≤ X^4 := hl.trans (le_self_pow₀ hx (by decide))
  have h₂ : 49*((n:ℝ)*q) ≤ X^2 := by
    have he : 49*((n:ℝ)*q) ≤ 64*((n:ℝ)*q) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact (he.trans h).trans (le_self_pow₀ hx (by decide))
  have hh : (48*(L:ℝ)+X^4)*((n:ℝ)*q) ≤ X^6 := by
    calc
      _ ≤ (49*X^4)*((n:ℝ)*q) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = X^4*(49*((n:ℝ)*q)) := by ring
      _ ≤ X^4*X^2 := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = X^6 := by ring
  change 2*((↑(4*L:ℕ):ℝ)*(6*(n:ℝ)*(X⁻¹^6)))+(n:ℝ)/X^2 ≤ 1/(q:ℝ)
  push_cast
  rw [inv_pow]
  field_simp
  nlinarith only [hh]

theorem psClock_error (n : ℕ) (hq : 0<q) :
    let L := psClock n q
    2*((↑(4*L:ℕ):ℝ)*(6*(n:ℝ)*COneError.scale L))+(n:ℝ)/((2:ℝ)^L)^2 ≤ 1/(q:ℝ) :=
  psClock_error_aux (psClock_scale n q) hq

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Scale
section

/-! # Scaling by dimension, constant powers and precision changes -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join)
open CTwoDet (Words)
open scoped Classical
variable {n m N k t s r w z i j d a b c p L : ℕ} {v : ℕ → Bool}
variable {X Y Z : ℕ → ℕ} {x y : BitVec w} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}

variable {D E F : PMat} {M U : Words (Fin r) w} {D' E' F' : ℕ → PMat}

def pmSFee (r w : ℕ) := pmFee r (mulFee w)
def pmSBank (n r w i j : ℕ) := mulWord (pmAt n r (mulFee w) i j) w
def pmScale (n z r w : ℕ) (D : PMat) :=
  pmGrid r (mulFee w) (fun i j => mulRows (pmAt n r (mulFee w) i j) z w (fixedWord z r) (D i j))

theorem pmScale_before (n r w : ℕ) : PMReady (n+pmSFee r w) r w (pmSBank n r w) :=
  pmGrid_before (fun _ _ _ _ => mul_before _ _)

theorem pmScale_safe (hz : z+2≤n) (hd : PMReady n r w D) :
    Live n (pmSFee r w) (pmScale n z r w D) := by
  apply pmGrid_safe
  intro i hi j hj
  have ha := pmAt_le n r (mulFee w) i j
  exact mul_safe ((show z<n by omega).trans_le ha) ((fixedWord_safe _ _ _).weaken (hz.trans ha))
    ((hd i hi j hj).weaken ha)

theorem pmScale_run {M : Matrix (Fin r) (Fin r) ℤ} (hz : FixedPair v z)
    (hd : PMRead v D (CTwoDet.encode w (CTwoDet.recur M (r-1))))
    (hr : Runs n (pmSFee r w) (pmScale n z r w D) v) :
    PMRead v (pmSBank n r w) (CTwoDet.encode w (CTwoDet.numerator M)) := by
  intro i j
  simp only [CTwoDet.encode,CTwoDet.numerator,Fintype.card_fin,Matrix.smul_apply,
    smul_eq_mul,Int.cast_mul,Int.cast_natCast]
  exact mul_run hz (const_stores hz r w) (hd i j) (pmGrid_run hr i j)

def pmHigh (w : ℕ) (D : PMat) (i j : ℕ) := signHigh w (D i j)

theorem pmHigh_safe (hw : 0<w) (hd : PMReady n r w D) (p : ℕ) :
    PMReady n r p (pmHigh w D) :=
  fun i hi j hj => signHigh_safe hw (hd i hi j hj) _

theorem pmHigh_run (hw : 0<w) (hd : PMRead v D M) (p : ℕ) :
    PMRead v (pmHigh w D) (CTwoDet.encode p (CTwoDet.decode M)) :=
  fun i j => signHigh_stores hw (hd i j) _

theorem pmHigh_fast (he : Fast e) (hd : PMFast D') :
    PMFast (fun q => pmHigh (e q) (D' q)) :=
  fun {_} hi {_} hj {_} hb => signHigh_fast he (hd hi hj) hb

theorem pmSFee_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmSFee (f q) (e q)) := pmFee_fast hf (mulFee_fast he)

theorem pmSBank_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    PMFast (fun q => pmSBank (l q) (f q) (e q)) :=
  fun {_} hi {_} hj {_} hb => mulWord_fast (pmAt_fast hl hf (mulFee_fast he) hi hj) he hb

theorem pmScale_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e) (hd : PMFast D') :
    TableRows (fun q => pmScale (l q) (g q) (f q) (e q) (D' q)) :=
  fun {_} ht => pmGrid_fast hf (mulFee_fast he)
    (fun {_ _} hi hj => mulRows_fast (pmAt_fast hl hf (mulFee_fast he) hi hj) hg he
      (fixedWord_fast hg hf) (hd hi hj)) ht

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Clock Log
section

/-! # Logarithmic clock and address bounds for reciprocal error requests -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallCycleControl (bits)
open ElementarySize (IsPolynomial)
open scoped Classical
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {ε : ℝ} {f g : ℕ → ℕ}

theorem psClock_six (q : ℕ) : bits (6*q) ≤ bits q+3 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  have := prefix_digits q
  omega

theorem psClock_length (n q : ℕ) :
    psClock n (6*q) ≤ precisionSize n q + 8 := by
  have := psClock_six q
  unfold precisionSize psClock
  omega

def psClockFactor := (8/Real.log 2)*8+8

theorem psClockFactor_pos : 0<psClockFactor := by
  have h := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold psClockFactor
  positivity

theorem psClock_log (hn : 2≤n) (he : 0<ε) (hu : ε≤1/10) (hq : q = ⌈1/ε⌉₊) :
    (psClock n (6*q):ℝ) ≤ psClockFactor*Real.log (n/ε) := by
  subst q
  have hq := (bchRequest_control he hu).1
  have hL := (Krovi.logarithm hn he hu).1
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have h₁ : (10:ℝ) ≤ ⌈1/ε⌉₊ := by exact_mod_cast hq
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h : Real.log (2*(n:ℝ)*⌈1/ε⌉₊) ≤ 8*Real.log (n/ε) :=
    (Real.log_le_log (by positivity)
      (show 2*(n:ℝ)*(⌈1/ε⌉₊:ℝ) ≤ 2*(n:ℝ)*(2*(⌈1/ε⌉₊:ℝ)) by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith)).trans (bchRequest_log hn he hu).2
  have ht := (precisionSize_log hn hq).trans (mul_le_mul_of_nonneg_left h (by positivity))
  have hs : (psClock n (6*⌈1/ε⌉₊):ℝ) ≤ (precisionSize n ⌈1/ε⌉₊:ℝ)+8 := by
    exact_mod_cast psClock_length n ⌈1/ε⌉₊
  unfold psClockFactor
  linarith

theorem psClock_bits (hn : 2≤n) (he : 0<ε) (hu : ε≤1/10) (hq : q = ⌈1/ε⌉₊) :
    (bits n:ℝ)+bits (6*q)+1 ≤ psClockFactor*Real.log (n/ε) := by
  refine le_trans ?_ (psClock_log hn he hu hq)
  exact_mod_cast (show bits n+bits (6*q)+1 ≤ psClock n (6*q) by unfold psClock;omega)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Bits
section

/-! # Two-level row-major packing of fixed-point matrices -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join)
open CTwoDet (Words)
open scoped Classical
variable {n m N k t s r w z i j d a b c p L : ℕ} {v : ℕ → Bool}
variable {X Y Z : ℕ → ℕ} {x y : BitVec w} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}

def pmWidth (r w : ℕ) := r*(r*(2*w+4))

def pmBits (M : CTwoRound.M (Fin r) w) : Bits (pmWidth r w) :=
  code (Packed.mk (fun i : Fin r => Packed.mk (M i)))

def pmFour (M : CTwoRoundMatrix.Data (Fin r) w) :=
  join (pmBits M.1) (join (pmBits M.2.1) (join (pmBits M.2.2.1) (pmBits M.2.2.2)))

def pmThree (M : CTwoRoundMatrix.Last (Fin r) w) :=
  join (pmBits M.1) (join (pmBits M.2.1) (pmBits M.2.2))

theorem pmWidth_pos (hr : 0<r) (w : ℕ) : 0<pmWidth r w := by unfold pmWidth; positivity

theorem pmWidth_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmWidth (f q) (e q)) :=
  nprod hf (nprod hf (nplus (nprod (fast_const 2) he) (fast_const 4)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Clock Polynomial
section

/-! # Transferring any certified polynomial clock cost to the logarithmic scale -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallCycleControl (bits)
open ElementarySize (IsPolynomial)
open scoped Classical
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {ε : ℝ} {f g : ℕ → ℕ}

theorem psClock_eval (P : Polynomial ℕ) (hL : 1≤L) :
    P.eval L ≤ P.eval 1 * L^P.natDegree := by
  rw [P.eval_eq_sum_range L,P.eval_eq_sum_range 1,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [one_pow,mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

theorem psClock_poly_eval (P : Polynomial ℕ) (hL : 1≤L)
    {B x : ℝ} (hb : (L:ℝ) ≤ B*x) :
    ((P.eval L:ℕ):ℝ) ≤ ((((P.eval 1:ℕ):ℝ)+1)*B^P.natDegree)*x^P.natDegree := by
  have he := Nat.cast_le (α:=ℝ) |>.mpr (psClock_eval P hL)
  push_cast at he
  apply he.trans
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hb _)
    (by positivity) (by positivity)

theorem psClock_polynomial (hf : IsPolynomial f) :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n q : ℕ, ∀ ε : ℝ, 2≤n → 0<ε → ε≤1/10 →
      q=⌈1/ε⌉₊ → (f (psClock n (6*q)):ℝ) ≤ K*Real.log (n/ε)^s := by
  obtain ⟨P,hP⟩ := hf
  have h := psClockFactor_pos
  refine ⟨P.natDegree,(((P.eval 1:ℕ):ℝ)+1)*psClockFactor^P.natDegree,by positivity,?_⟩
  intro n q ε hn he hu hq
  rw [← hP]
  exact psClock_poly_eval P (psClock_pos n (6*q)) (psClock_log hn he hu hq)

theorem psClock_bits_bound :
    ∃ K : ℝ, 0<K ∧ ∀ n q : ℕ, ∀ ε : ℝ, 2≤n → 0<ε → ε≤1/10 →
      q=⌈1/ε⌉₊ → ((bits n+bits (6*q)+1:ℕ):ℝ) ≤ K*Real.log (n/ε) := by
  refine ⟨psClockFactor,psClockFactor_pos,?_⟩
  intro n q ε hn he hu hq
  push_cast
  exact psClock_bits hn he hu hq

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Band
section

/-! # Row-major local data in the backward and forward sweeps of Algorithm C.1 -/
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
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

abbrev psBand (m r w : ℕ) := CTwoBase.Data m (Fin r) w
abbrev psM (r w : ℕ) := CTwoRound.M (Fin r) w
abbrev psDataWidth (r w : ℕ) :=
  pmWidth r w+(pmWidth r w+(pmWidth r w+(pmWidth r w+pmWidth r w)))
abbrev psSiteWidth (r w : ℕ) := pmWidth r w+psDataWidth r w

def psData (T : psBand m r w) (j : Fin m) : Bits (psDataWidth r w) :=
  join (pmBits (T j).1) (pmFour (T j).2)

def psDeck (T : psBand m r w) : Bits (m*psDataWidth r w) := SchurCode.pack (psData T)

def psRight (T : psBand m r w) (j : Fin m) :=
  CTwoBase.corr (CTwoRound.kernel (Fin r) w) T (zeros m) true j

def psAhead (T : psBand m r w) (j : Fin m) :=
  if h : j.val+1<m then CTwoBase.side T false ⟨j.val+1,h⟩ else CTwoBase.zero (Fin r) w

def psSite (T : psBand m r w) (j : Fin m) : Bits (psSiteWidth r w) :=
  join (pmBits (T j).1) (join (pmBits (psRight T j))
    (pmFour ((T j).2.1,(T j).2.2.1,psAhead T j,(T j).2.2.2.2)))

def psSites (T : psBand m r w) : Bits (m*psSiteWidth r w) := SchurCode.pack (psSite T)

def psAdvance (T : psBand m r w) (j : Fin m) (U : psM r w) (f : Bool) : psM r w :=
  CTwoRound.product (CTwoBase.diag T j (some f),U,psAhead T j,CTwoBase.side T true j)

def psCurrent (T : psBand m r w) (j : Fin m) (L : ℕ) (a b : Fin r) (U : psM r w) :
    COneFlow.Prob L :=
  CTwoRound.finish L a b (CTwoBase.diag T j none,U,psRight T j)

noncomputable def psLeft (T : psBand m r w) (z : Bits m) : ℕ → psM r w
  | 0 => CTwoBase.zero (Fin r) w
  | k+1 => if h : k<m then psAdvance T ⟨k,h⟩ (psLeft T z k) (z ⟨k,h⟩)
    else CTwoBase.zero (Fin r) w

theorem psDataWidth_fast (hr : Fast r') (hw : Fast w') :
    Fast (fun q => psDataWidth (r' q) (w' q)) := by
  have h := pmWidth_fast hr hw
  exact nplus h (nplus h (nplus h (nplus h h)))

theorem psSiteWidth_fast (hr : Fast r') (hw : Fast w') :
    Fast (fun q => psSiteWidth (r' q) (w' q)) := nplus (pmWidth_fast hr hw) (psDataWidth_fast hr hw)
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Determinant
section

/-! # Joint denominator and adjugate with their exact common scaling -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join)
open CTwoDet (Words)
open scoped Classical
variable {n m N k t s r w z i j d a b c p L : ℕ} {v : ℕ → Bool}
variable {X Y Z : ℕ → ℕ} {x y : BitVec w} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}

variable {D E F : PMat} {M U : Words (Fin r) w} {D' E' F' : ℕ → PMat}

def pmDetFee (r w : ℕ) :=
  pmLoopFee r w (r-1) + (pmSFee r w + (pmMFee r w + hornerFee w r))

def pmNumBank (n r w : ℕ) := pmSBank (pmLoopAt n r w (r-1)) r w
def pmDenWord (n z r w : ℕ) :=
  hornerPrev (pmLoopAt n r w (r-1)+pmSFee r w+pmMFee r w) z w r

def pmDet (n z r w : ℕ) (D : PMat) :=
  let a := pmLoopAt n r w (r-1)
  let b := a + pmSFee r w
  let B := pmLoopBank n z r w (r-1)
  concatAt (pmLoopFee r w (r-1)) (pmLoop n z r w D)
    (concatAt (pmSFee r w) (pmScale a z r w B)
      (concatAt (pmMFee r w) (pmMM b z r w B D)
        (pmTrace (b+pmMFee r w) z w (pmMBank b z r w))))

theorem pmDet_before (hz : z<n) (r w : ℕ) :
    PMReady (n+pmDetFee r w) r w (pmNumBank n r w) ∧
      Accepts (n+pmDetFee r w) w (pmDenWord n z r w) := by
  rw [pmDetFee,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
  have ht := (pmScale_before (pmLoopAt n r w (r-1)) r w).lift
    ((Nat.le_add_right _ (pmMFee r w)).trans (Nat.le_add_right _ (hornerFee w r)))
  exact ⟨ht,horner_before (hz.trans_le ((Nat.le_add_right ..).trans
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))) _ _⟩

theorem pmDet_safe (hz : z+2≤n) (hd : PMReady n r w D) :
    Live n (pmDetFee r w) (pmDet n z r w D) := by
  let a := pmLoopAt n r w (r-1)
  have ha : n≤a := Nat.le_add_right ..
  have hb := Nat.le_add_right a (pmSFee r w)
  have hc := Nat.le_add_right (a+pmSFee r w) (pmMFee r w)
  have hh := pmLoop_before hz r w (r-1)
  have hu := (hz.trans ha).trans hb
  have ht : z<a+pmSFee r w := by omega
  exact concat_safe (pmLoop_safe hz hd _)
    (concat_safe (pmScale_safe (hz.trans ha) hh)
      (concat_safe (pmMM_safe ht (hh.lift hb) (hd.lift (ha.trans hb)))
        (pmTrace_safe (hu.trans hc) (pmMM_before ht _ _))))

theorem pmDet_run {M : Matrix (Fin r) (Fin r) ℤ}
    (hr : 0<r) (hz : FixedPair v z) (hd : PMRead v D (CTwoDet.encode w M))
    (hh : Runs n (pmDetFee r w) (pmDet n z r w D) v) :
    PMRead v (pmNumBank n r w) (CTwoDet.encode w (CTwoDet.numerator M)) ∧
      Stores v (pmDenWord n z r w) ((CTwoDet.denominator M : ℤ) : BitVec w) := by
  obtain ⟨ha,hb⟩ := concat_run hh
  obtain ⟨hc,he⟩ := concat_run hb
  obtain ⟨hf,hg⟩ := concat_run he
  have ht := pmLoop_run hz hd ha
  refine ⟨pmScale_run hz ht hc,?_⟩
  have hu := pmTrace_run hz (pmMM_run hz ht hd hf) hg
  rw [CTwoDet.cast_prod,CTwoDet.cast_tr] at hu
  rw [CTwoDet.denominator,Fintype.card_fin,if_neg hr.ne']
  exact hu

theorem pmCompute_run (hr : 0<r) (hw : 0<w) (hz : FixedPair v z) (hd : PMRead v D M)
    (hh : Runs n (pmDetFee r (CTwoDet.digits (Fintype.card (Fin r)) w))
      (pmDet n z r (CTwoDet.digits (Fintype.card (Fin r)) w) (pmHigh w D)) v) :
    PMRead v (pmNumBank n r (CTwoDet.digits (Fintype.card (Fin r)) w)) (CTwoDet.compute M).1 ∧
      Stores v (pmDenWord n z r (CTwoDet.digits (Fintype.card (Fin r)) w)) (CTwoDet.compute M).2 :=
  pmDet_run hr hz (pmHigh_run hw hd _) hh

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Fixed Dimension
section

/-! # Fixed alphabet corollary, with the same machine on all word lengths -/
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
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open Tableaux (SYT Cell SchurLabel Word)
open SmallFourier (grow Covers)
open CanonicalGT (amplitude)

open SmallFourier (grow_inv grow_inv_last extra old)
variable {x : Word n D}

open SchurCode (wires input output)
open GateBounds (schur)
open BitCircuit (width)

open FourierSchur.Uniform (Instance params)
variable {q p : ℕ} {q' : ℕ → ℕ}

variable {κ β L : ℝ}

def fixedCharge (D : ℕ) : ℝ := GateBounds.bits D+(D:ℝ)^4

theorem fixedCharge_pos (hd : 2≤D) : 0<fixedCharge D := by
  have hp : 0<D := by omega
  unfold fixedCharge
  positivity

theorem bch_fixed_cost (n D : ℕ) : bchCost n D ≤ (n:ℝ)*fixedCharge D := by
  rw [bchCost,fixedCharge,mul_add]
  have hm : ((min n D:ℕ):ℝ) ≤ D := by exact_mod_cast min_le_right n D
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 4)
    (by positivity))

theorem fixed_schur_generated (hd : 2≤D) :
    FourierSchur.Uniform.generated (schur Main.data)
      (fun n d => 2≤n ∧ d=D) (fun n _ => (n:ℝ)) (fixedCharge D*bchConstant) 5 := by
  obtain ⟨a,U,hU,hV,h⟩ := bch_generated
  refine ⟨a,U,hU,hV,?_⟩
  rintro x ⟨hn,rfl⟩ hq
  obtain ⟨ht,hc⟩ := h x ⟨hn,hd⟩ hq
  refine ⟨ht.trans ?_,hc⟩
  have := bchConstant_pos
  have hp : 0≤Real.log (2*(x.1:ℝ)*x.2.2) := by
    apply Real.log_nonneg
    exact_mod_cast (by nlinarith : 1≤2*x.1*x.2.2)
  exact (mul_le_mul_of_nonneg_right (bch_fixed_cost _ _) (by positivity)).trans_eq (by ring)

/-- The fixed-dimension conclusion of the main theorem holds independently
of the exponent of matrix multiplication. -/
theorem fixed_dimension (D : ℕ) (hd : 2 ≤ D) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, ∀ ε : ℝ,
      2 ≤ n → 0 < ε → ε ≤ 1/10 →
        (schur Main.data n D).both ((n:ℝ) * (C * Real.log (2*n/ε)^c)) ε := by
  have hp := mul_pos (fixedCharge_pos hd) bchConstant_pos
  refine ⟨fixedCharge D*bchConstant*2^(5:ℝ),5,by positivity,by norm_num,?_⟩
  intro n ε hn he hu
  exact FourierSchur.Uniform.specialize (fixed_schur_generated hd) hp (by norm_num)
    (n:=n) (v:=D) ⟨hn,rfl⟩ (by positivity) hn he hu

theorem fixed_alphabet_occupied (D : ℕ) (hd : 2≤D) :
    ∃ C : ℝ, 0<C ∧ ∀ (n : ℕ) (ε : ℝ) (hn : 2≤n), 0<ε → ε≤1/10 →
      PrintedOccupied hn hd (C*n*Real.log (n/ε)^5) ε
        (printedSchur bchProgram (n,D,⌈1/ε⌉₊)) := by
  have := fixedCharge_pos hd
  have := bchConstant_pos
  refine ⟨fixedCharge D*(bchConstant*8^5+96000000006600*3^4),by positivity,?_⟩
  intro n ε hn he hu
  apply (bch_dual_output hn hd he hu _).2
  apply (add_le_add (bch_compact_rate hn hd he hu) (bch_conversion_rate hn hd he hu)).trans
  rw [← mul_add]
  have hp := zero_lt_one.trans_le (Krovi.logarithm hn he hu).1
  exact (mul_le_mul_of_nonneg_right (bch_fixed_cost _ _) (by positivity)).trans_eq (by ring)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Clock
section

/-! # Uniform clock certificates for real and binary accuracy conventions -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallCycleControl (bits)
open ElementarySize (IsPolynomial)
open scoped Classical
variable {n m N d w p q k a b c t L i j r z : ℕ}
variable {ε : ℝ} {f g : ℕ → ℕ}

theorem psClock_certificate (_hn : 2≤n) (hq : 0<q) :
    let L := psClock n q
    0<L ∧ 32*n≤2^L ∧
      2*((↑(4*L:ℕ):ℝ)*(6*(n:ℝ)*COneError.scale L))+(n:ℝ)/((2:ℝ)^L)^2 ≤ 1/(q:ℝ) :=
  ⟨psClock_pos n q,psClock_capacity n q,psClock_error n hq⟩

theorem psClock_six_small {α : Type} [Data α] {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Small (fun i => psClock (f i) (6*g i)) :=
  psClock_small hf (nprod (fast_const 6) hg)

theorem psClock_alphabet (hd : 2≤d) : bits d+1 ≤ 3*GateBounds.bits d := by
  have h : bits d ≤ GateBounds.bits d+1 := SmallRows.digits_le d
  have hp : 0<GateBounds.bits d := Nat.clog_pos (by decide) hd
  omega

def psClockBinaryFactor := 9*(8/Real.log 2)

theorem psClockBinaryFactor_pos : 0<psClockBinaryFactor := by
  have h := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold psClockBinaryFactor
  positivity

theorem psClock_binary_log (hn : 2≤n) (hq : 10≤q) :
    (psClock n (6*q):ℝ) ≤ psClockBinaryFactor*Real.log (2*(n:ℝ)*q) := by
  have hs := psClock_length n q
  have h : psClock n (6*q) ≤ 9*precisionSize n q := by unfold precisionSize at *;omega
  have hc : (psClock n (6*q):ℝ) ≤ 9*(precisionSize n q:ℝ) := by exact_mod_cast h
  exact hc.trans ((mul_le_mul_of_nonneg_left (precisionSize_log hn hq) (by norm_num : (0:ℝ)≤9)).trans_eq
    (by unfold psClockBinaryFactor;ring))

theorem psClock_binary_polynomial (hf : IsPolynomial f) :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n q : ℕ, 2≤n → 10≤q →
      (f (psClock n (6*q)):ℝ) ≤ K*Real.log (2*(n:ℝ)*q)^s := by
  obtain ⟨P,hP⟩ := hf
  have h := psClockBinaryFactor_pos
  refine ⟨P.natDegree,(((P.eval 1:ℕ):ℝ)+1)*psClockBinaryFactor^P.natDegree,by positivity,?_⟩
  intro n q hn hq
  rw [← hP]
  exact psClock_poly_eval P (psClock_pos n (6*q)) (psClock_binary_log hn hq)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Determinant TM
section

/-! # Printing both outputs of the determinant word circuit -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join)
open CTwoDet (Words)
open scoped Classical
variable {n m N k t s r w z i j d a b c p L : ℕ} {v : ℕ → Bool}
variable {X Y Z : ℕ → ℕ} {x y : BitVec w} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}

variable {D E F : PMat} {M U : Words (Fin r) w} {D' E' F' : ℕ → PMat}

theorem pmDetFee_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmDetFee (f q) (e q)) :=
  nplus (pmLoopFee_fast hf he (nat_sub.comp (hf.pair (fast_const 1))))
    (nplus (pmSFee_fast hf he) (nplus (pmMFee_fast hf he) (hornerFee_fast he hf)))

theorem pmNumBank_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    PMFast (fun q => pmNumBank (l q) (f q) (e q)) :=
  fun {_} hi {_} hj {_} hb => pmSBank_fast
    (pmLoopAt_fast hl hf he (nat_sub.comp (hf.pair (fast_const 1)))) hf he hi hj hb

theorem pmDenWord_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e) :
    TableBits (fun q => pmDenWord (l q) (g q) (f q) (e q)) :=
  fun {_} hi => hornerPrev_fast (nplus (nplus
    (pmLoopAt_fast hl hf he (nat_sub.comp (hf.pair (fast_const 1))))
    (pmSFee_fast hf he)) (pmMFee_fast hf he)) hg he hf hi

theorem pmDet_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e)
    (hd : PMFast D') :
    TableRows (fun q => pmDet (l q) (g q) (f q) (e q) (D' q)) := by
  intro t ht
  have hi := nat_sub.comp (hf.pair (fast_const 1))
  have ha := pmLoopAt_fast hl hf he hi
  have hb := nplus ha (pmSFee_fast hf he)
  have hc := nplus hb (pmMFee_fast hf he)
  exact concat_fast (pmLoopFee_fast hf he hi) (pmLoop_fast hl hg hf he hd)
    (concat_fast (pmSFee_fast hf he) (pmScale_fast ha hg hf he (pmLoopBank_fast hl hg hf he hi))
      (concat_fast (pmMFee_fast hf he) (pmMM_fast hb hg hf he (pmLoopBank_fast hl hg hf he hi) hd)
        (pmTrace_fast hc hg he (pmMBank_fast hb hg hf he)))) ht

end FourierSchur.SmallUniform

end
end
