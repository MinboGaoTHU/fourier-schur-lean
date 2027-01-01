import Reference.CircuitAssembly.CountRates
import Reference.Uniformity.StageIOBounds
import Reference.Interactions.ApproximateDesigns
import Reference.CircuitPrimitives.SmallAmplify
import Reference.RowOperations.RowRecursionSplitLength
import Reference.Hecke.SuccessiveMeasurements
import Reference.Uniformity.BranchBchRate

-- Small Uniform Chronology Positive Matrix Sign
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem pmSign_before (n w : ℕ) : pmSignBit n w < n+pmSignFee w := by sorry

theorem pmSign_safe (hw : 0<w) (hz : z<n) (hx : Accepts n w X) (hy : Accepts n w Y) :
    Live n (pmSignFee w) (pmSign n z w X Y) := by sorry

theorem pmSign_run (hw : 0<w) (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (hr : Runs n (pmSignFee w) (pmSign n z w X Y) v) :
    v (pmSignBit n w) = decide (x.toInt*y.toInt < 0) := by sorry

theorem pmSignFee_fast (he : Fast e) : Fast (fun q => pmSignFee (e q)) := by sorry

theorem pmSignBit_fast (hl : Fast l) (he : Fast e) :
    Fast (fun q => pmSignBit (l q) (e q)) := by sorry

theorem pmSign_fast (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => pmSign (l q) (f q) (e q) (S q) (T q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Quotient
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Accepts (n+pmQFee w p) (w+p+1) (pmQWord n z w p) := by sorry

theorem pmQuot_safe (hw : 0<w) (hz : z+2≤n) (hx : Accepts n w X) (hy : Accepts n w Y) (p : ℕ) :
    Live n (pmQFee w p) (pmQuot n z w p X Y) := by sorry

theorem pmQuot_run (hw : 0<w) (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (hr : Runs n (pmQFee w p) (pmQuot n z w p X Y) v) :
    Stores v (pmQWord n z w p) (division p (x,y)).2 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Division
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Accepts (n+pmDivFee w p) (w+p+1) (pmDivWord n z w p) := by sorry

theorem pmDiv_safe (hw : 0<w) (hz : z+2≤n) (hx : Accepts n w X) (hy : Accepts n w Y) (p : ℕ) :
    Live n (pmDivFee w p) (pmDiv n z w p X Y) := by sorry

theorem pmDiv_run (hw : 0<w) (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (hr : Runs n (pmDivFee w p) (pmDiv n z w p X Y) v) :
    v (pmSignBit n w) = (division p (x,y)).1 ∧
      Stores v (pmDivWord n z w p) (division p (x,y)).2 := by sorry

theorem pmDivWidth_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => divWidth (e q) (g q)) := by sorry

theorem pmDivFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => pmDivFee (e q) (g q)) := by sorry

theorem pmDivWord_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) :
    TableBits (fun q => pmDivWord (l q) (f q) (e q) (g q)) := by sorry

theorem pmDiv_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => pmDiv (l q) (f q) (e q) (g q) (S q) (T q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Update
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Accepts (n+pmStepFee w) w (pmStepWord n w) := by sorry

theorem pmStep_safe (hz : z+2≤n) (hx : Accepts n w X) (hy : Accepts n w Y) (k i j : ℕ) :
    Live n (pmStepFee w) (pmEntryStep n z w k i j X Y) := by sorry

theorem pmStep_run (hz : FixedPair v z) (hx : Stores v X (CTwoDet.tr M)) (i j : Fin r)
    (hy : Stores v Y (M i j))
    (hr : Runs n (pmStepFee w) (pmEntryStep n z w k i.val j.val X Y) v) :
    Stores v (pmStepWord n w) (CTwoDet.update k M i j) := by sorry

theorem pmStepFee_fast (he : Fast e) : Fast (fun q => pmStepFee (e q)) := by sorry

theorem pmStepWord_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => pmStepWord (l q) (e q)) := by sorry

theorem pmStep_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hu : Fast u) (ho : Fast o) (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => pmEntryStep (l q) (f q) (e q) (g q) (u q) (o q) (S q) (T q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Round
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    PMReady (n+pmRoundFee r w) r w (pmRoundBank n r w) := by sorry

theorem pmRound_safe (hz : z+2≤n) (ha : PMReady n r w D) (hb : PMReady n r w E) (k : ℕ) :
    Live n (pmRoundFee r w) (pmRound n z r w k D E) := by sorry

theorem pmRound_run (hz : FixedPair v z) (ha : PMRead v D M) (hb : PMRead v E U)
    (hr : Runs n (pmRoundFee r w) (pmRound n z r w k D E) v) :
    PMRead v (pmRoundBank n r w) (CTwoDet.update k (CTwoDet.mm (M,U))) := by sorry

theorem pmRoundFee_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmRoundFee (f q) (e q)) := by sorry

theorem pmRoundBase_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmRoundBase (l q) (f q) (e q)) := by sorry

theorem pmRoundBank_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    PMFast (fun q => pmRoundBank (l q) (f q) (e q)) := by sorry

theorem pmRound_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e) (hu : Fast u)
    (hd : PMFast D') (hx : PMFast E') :
    TableRows (fun q => pmRound (l q) (g q) (f q) (e q) (u q) (D' q) (E' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Recurrence
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    PMRead v (pmEye z) (CTwoDet.encode w (1 : Matrix (Fin r) (Fin r) ℤ)) := by sorry

theorem pmLoop_next (n z r w k : ℕ) :
    pmLoopBank n z r w (k+1) = pmRoundBank (pmLoopAt n r w k) r w := by sorry

theorem pmLoop_before (hz : z+2≤n) (r w k : ℕ) :
    PMReady (pmLoopAt n r w k) r w (pmLoopBank n z r w k) := by sorry

theorem pmLoop_safe (hz : z+2≤n) (hd : PMReady n r w D) (k : ℕ) :
    Live n (pmLoopFee r w k) (pmLoop n z r w D) := by sorry

theorem pmLoop_run {M : Matrix (Fin r) (Fin r) ℤ} (hz : FixedPair v z)
    (hd : PMRead v D (CTwoDet.encode w M))
    (hr : Runs n (pmLoopFee r w k) (pmLoop n z r w D) v) :
    PMRead v (pmLoopBank n z r w k) (CTwoDet.encode w (CTwoDet.recur M k)) := by sorry

theorem pmLoopFee_fast (hf : Fast f) (he : Fast e) (hu : Fast u) :
    Fast (fun q => pmLoopFee (f q) (e q) (u q)) := by sorry

theorem pmLoopAt_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hu : Fast u) :
    Fast (fun q => pmLoopAt (l q) (f q) (e q) (u q)) := by sorry

theorem pmLoopBank_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e) (hu : Fast u) :
    PMFast (fun q => pmLoopBank (l q) (g q) (f q) (e q) (u q)) := by sorry

theorem pmLoop_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e) (hd : PMFast D') :
    TableRows (fun q => pmLoop (l q) (g q) (f q) (e q) (D' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Clock Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Small (fun i => psClock (f i) (g i)) := by sorry

theorem psClock_pos (n q : ℕ) : 0<psClock n q := by sorry

theorem psClock_size (n q : ℕ) : 64*((n+1)*(q+1)) ≤ 2^psClock n q := by sorry

theorem psClock_capacity (n q : ℕ) : 32*n ≤ 2^psClock n q := by sorry

theorem psClock_scale (n q : ℕ) :
    64*((n:ℝ)*q) ≤ (2:ℝ)^psClock n q := by sorry

theorem psClock_error_aux (h : 64*((n:ℝ)*q) ≤ (2:ℝ)^L) (hq : 0<q) :
    2*((↑(4*L:ℕ):ℝ)*(6*(n:ℝ)*COneError.scale L))+(n:ℝ)/((2:ℝ)^L)^2 ≤ 1/(q:ℝ) := by sorry

theorem psClock_error (n : ℕ) (hq : 0<q) :
    let L := psClock n q
    2*((↑(4*L:ℕ):ℝ)*(6*(n:ℝ)*COneError.scale L))+(n:ℝ)/((2:ℝ)^L)^2 ≤ 1/(q:ℝ) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem pmScale_before (n r w : ℕ) : PMReady (n+pmSFee r w) r w (pmSBank n r w) := by sorry

theorem pmScale_safe (hz : z+2≤n) (hd : PMReady n r w D) :
    Live n (pmSFee r w) (pmScale n z r w D) := by sorry

theorem pmScale_run {M : Matrix (Fin r) (Fin r) ℤ} (hz : FixedPair v z)
    (hd : PMRead v D (CTwoDet.encode w (CTwoDet.recur M (r-1))))
    (hr : Runs n (pmSFee r w) (pmScale n z r w D) v) :
    PMRead v (pmSBank n r w) (CTwoDet.encode w (CTwoDet.numerator M)) := by sorry

def pmHigh (w : ℕ) (D : PMat) (i j : ℕ) := signHigh w (D i j)

theorem pmHigh_safe (hw : 0<w) (hd : PMReady n r w D) (p : ℕ) :
    PMReady n r p (pmHigh w D) := by sorry

theorem pmHigh_run (hw : 0<w) (hd : PMRead v D M) (p : ℕ) :
    PMRead v (pmHigh w D) (CTwoDet.encode p (CTwoDet.decode M)) := by sorry

theorem pmHigh_fast (he : Fast e) (hd : PMFast D') :
    PMFast (fun q => pmHigh (e q) (D' q)) := by sorry

theorem pmSFee_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmSFee (f q) (e q)) := by sorry

theorem pmSBank_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    PMFast (fun q => pmSBank (l q) (f q) (e q)) := by sorry

theorem pmScale_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e) (hd : PMFast D') :
    TableRows (fun q => pmScale (l q) (g q) (f q) (e q) (D' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Clock Log
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem psClock_six (q : ℕ) : bits (6*q) ≤ bits q+3 := by sorry

theorem psClock_length (n q : ℕ) :
    psClock n (6*q) ≤ precisionSize n q + 8 := by sorry

def psClockFactor := (8/Real.log 2)*8+8

theorem psClockFactor_pos : 0<psClockFactor := by sorry

theorem psClock_log (hn : 2≤n) (he : 0<ε) (hu : ε≤1/10) (hq : q = ⌈1/ε⌉₊) :
    (psClock n (6*q):ℝ) ≤ psClockFactor*Real.log (n/ε) := by sorry

theorem psClock_bits (hn : 2≤n) (he : 0<ε) (hu : ε≤1/10) (hq : q = ⌈1/ε⌉₊) :
    (bits n:ℝ)+bits (6*q)+1 ≤ psClockFactor*Real.log (n/ε) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Bits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem pmWidth_pos (hr : 0<r) (w : ℕ) : 0<pmWidth r w := by sorry

theorem pmWidth_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmWidth (f q) (e q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Clock Polynomial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    P.eval L ≤ P.eval 1 * L^P.natDegree := by sorry

theorem psClock_poly_eval (P : Polynomial ℕ) (hL : 1≤L)
    {B x : ℝ} (hb : (L:ℝ) ≤ B*x) :
    ((P.eval L:ℕ):ℝ) ≤ ((((P.eval 1:ℕ):ℝ)+1)*B^P.natDegree)*x^P.natDegree := by sorry

theorem psClock_polynomial (hf : IsPolynomial f) :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n q : ℕ, ∀ ε : ℝ, 2≤n → 0<ε → ε≤1/10 →
      q=⌈1/ε⌉₊ → (f (psClock n (6*q)):ℝ) ≤ K*Real.log (n/ε)^s := by sorry

theorem psClock_bits_bound :
    ∃ K : ℝ, 0<K ∧ ∀ n q : ℕ, ∀ ε : ℝ, 2≤n → 0<ε → ε≤1/10 →
      q=⌈1/ε⌉₊ → ((bits n+bits (6*q)+1:ℕ):ℝ) ≤ K*Real.log (n/ε) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Band
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => psDataWidth (r' q) (w' q)) := by sorry

theorem psSiteWidth_fast (hr : Fast r') (hw : Fast w') :
    Fast (fun q => psSiteWidth (r' q) (w' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Determinant
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      Accepts (n+pmDetFee r w) w (pmDenWord n z r w) := by sorry

theorem pmDet_safe (hz : z+2≤n) (hd : PMReady n r w D) :
    Live n (pmDetFee r w) (pmDet n z r w D) := by sorry

theorem pmDet_run {M : Matrix (Fin r) (Fin r) ℤ}
    (hr : 0<r) (hz : FixedPair v z) (hd : PMRead v D (CTwoDet.encode w M))
    (hh : Runs n (pmDetFee r w) (pmDet n z r w D) v) :
    PMRead v (pmNumBank n r w) (CTwoDet.encode w (CTwoDet.numerator M)) ∧
      Stores v (pmDenWord n z r w) ((CTwoDet.denominator M : ℤ) : BitVec w) := by sorry

theorem pmCompute_run (hr : 0<r) (hw : 0<w) (hz : FixedPair v z) (hd : PMRead v D M)
    (hh : Runs n (pmDetFee r (CTwoDet.digits (Fintype.card (Fin r)) w))
      (pmDet n z r (CTwoDet.digits (Fintype.card (Fin r)) w) (pmHigh w D)) v) :
    PMRead v (pmNumBank n r (CTwoDet.digits (Fintype.card (Fin r)) w)) (CTwoDet.compute M).1 ∧
      Stores v (pmDenWord n z r (CTwoDet.digits (Fintype.card (Fin r)) w)) (CTwoDet.compute M).2 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Fixed Dimension
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem fixedCharge_pos (hd : 2≤D) : 0<fixedCharge D := by sorry

theorem bch_fixed_cost (n D : ℕ) : bchCost n D ≤ (n:ℝ)*fixedCharge D := by sorry

theorem fixed_schur_generated (hd : 2≤D) :
    FourierSchur.Uniform.generated (schur Main.data)
      (fun n d => 2≤n ∧ d=D) (fun n _ => (n:ℝ)) (fixedCharge D*bchConstant) 5 := by sorry

/-- The fixed-dimension conclusion of the main theorem holds independently
of the exponent of matrix multiplication. -/
theorem fixed_dimension (D : ℕ) (hd : 2 ≤ D) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, ∀ ε : ℝ,
      2 ≤ n → 0 < ε → ε ≤ 1/10 →
        (schur Main.data n D).both ((n:ℝ) * (C * Real.log (2*n/ε)^c)) ε := by sorry

theorem fixed_alphabet_occupied (D : ℕ) (hd : 2≤D) :
    ∃ C : ℝ, 0<C ∧ ∀ (n : ℕ) (ε : ℝ) (hn : 2≤n), 0<ε → ε≤1/10 →
      PrintedOccupied hn hd (C*n*Real.log (n/ε)^5) ε
        (printedSchur bchProgram (n,D,⌈1/ε⌉₊)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      2*((↑(4*L:ℕ):ℝ)*(6*(n:ℝ)*COneError.scale L))+(n:ℝ)/((2:ℝ)^L)^2 ≤ 1/(q:ℝ) := by sorry

theorem psClock_six_small {α : Type} [Data α] {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Small (fun i => psClock (f i) (6*g i)) := by sorry

theorem psClock_alphabet (hd : 2≤d) : bits d+1 ≤ 3*GateBounds.bits d := by sorry

def psClockBinaryFactor := 9*(8/Real.log 2)

theorem psClockBinaryFactor_pos : 0<psClockBinaryFactor := by sorry

theorem psClock_binary_log (hn : 2≤n) (hq : 10≤q) :
    (psClock n (6*q):ℝ) ≤ psClockBinaryFactor*Real.log (2*(n:ℝ)*q) := by sorry

theorem psClock_binary_polynomial (hf : IsPolynomial f) :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n q : ℕ, 2≤n → 10≤q →
      (f (psClock n (6*q)):ℝ) ≤ K*Real.log (2*(n:ℝ)*q)^s := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Determinant TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => pmDetFee (f q) (e q)) := by sorry

theorem pmNumBank_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    PMFast (fun q => pmNumBank (l q) (f q) (e q)) := by sorry

theorem pmDenWord_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e) :
    TableBits (fun q => pmDenWord (l q) (g q) (f q) (e q)) := by sorry

theorem pmDet_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e)
    (hd : PMFast D') :
    TableRows (fun q => pmDet (l q) (g q) (f q) (e q) (D' q)) := by sorry

end FourierSchur.SmallUniform

end
end
