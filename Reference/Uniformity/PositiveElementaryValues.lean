import Reference.Fourier.RestrictedTransform
import Reference.Interactions.ApproximateDesigns
import Reference.RowOperations.LastRow
import Reference.AlphabetCircuits.GridRequestTM
import Reference.CircuitPrimitives.CapacityInput
import Reference.Gaussian.CutoffCircuit
import Reference.Uniformity.AssemblyTM
import Reference.Uniformity.AlphabetSupport
import Reference.Gaussian.RowCircuit
import Reference.CircuitPrimitives.CBuildPadding
import Reference.Uniformity.GridOffset
import Reference.Uniformity.BranchSignTM
import Reference.Interactions.WindowMarks

-- Small Uniform Chronology Positive Elementary Values
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Rational logarithm and exponential on the common fixed-point grid

The word functions here specify the output of explicit circuits.  In particular the
logarithm uses the rational approximation of log 2 from A.2.  No choices of circuits
or real-valued constants are needed in their generation. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open ElementaryFixed (W val)
open ElementaryPolynomial (precision evaluate eval_error)
open ElementaryFunctions (input rescale rescale_degree rescale_value log_magnitude)
open ElementarySeries (expTerms expPoly degree_exp projection_error)
open ElementaryArithmetic (shorten shorten_error)

namespace PositiveElementary
variable {w d p R : ℕ} {x : BitVec w}

def logScale (w d p : ℕ) := precision w (p+1+3) (p+1) (w+d)
def logValue (d p : ℕ) (x : BitVec w) : W (p+(w+d)+1) :=
  shorten (logScale w d p) (p+(w+d)+1) (A2TMLog.logTable w d (p+1) w x)

def expShape (d p R : ℕ) := rescale d (expPoly (expTerms (p+1) R) 1 Complex.reLm)
def expScale (w p R : ℕ) := precision w (expTerms (p+1) R) (p+1) (2*R)
def expValue (d p R : ℕ) (x : BitVec w) : W (p+2*R+1) :=
  if |input d x| ≤ R then
    shorten (expScale w p R) (p+2*R+1)
      (evaluate w (expTerms (p+1) R) (p+1) (2*R) (expShape d p R) x)
  else 0

theorem logScale_ge (w d p : ℕ) : p+(w+d)+1 ≤ logScale w d p := by sorry

theorem expScale_ge (w p R : ℕ) : p+2*R+1 ≤ expScale w p R := by sorry

theorem logValue_error (p : ℕ) (hx : 0 < input d x) :
    |val (logValue d p x) - Real.log (input d x)| ≤ ((2:ℝ)^p)⁻¹ := by sorry

theorem logValue_zero (p : ℕ) (hx : input d x ≤ 0) :
    logValue d p x = 0 := by sorry

theorem expValue_error (p : ℕ) (hx : |input d x| ≤ R) :
    |val (expValue d p R x) - Real.exp (input d x)| ≤ ((2:ℝ)^p)⁻¹ := by sorry

theorem expValue_zero (p : ℕ) (hx : ¬ |input d x| ≤ R) :
    expValue d p R x = 0 := by sorry

end PositiveElementary

open PositiveElementary (logValue expValue logValue_error expValue_error)
open CBuildFixed (Word w p radius)
open CBuildFixedBound (Good B ulp big base_small range_bound ulp_pos)
open CBuildFixedAnalytic (round_ulp)
open CFourNumeric CFourKernel

def positiveLogWord (L : ℕ) (x : Word L) : Word L :=
  shorten _ (p L) (logValue (p L) (p L) x)

def positiveExpWord (L : ℕ) (x : Word L) : Word L :=
  shorten _ (p L) (expValue (p L) (p L) (radius L) x)

variable {L : ℕ} {x : Word L}

theorem positiveLogWord_good (h : 32 ≤ size L) (hd : 1/2 ≤ val x) (hu : val x ≤ 2*size L) :
    Good L 2 (positiveLogWord L x) (Real.log (val x)) := by sorry

theorem positiveExpWord_close (h : 32 ≤ size L) (hx : |val x| ≤ radius L) :
    |val (positiveExpWord L x) - Real.exp (val x)| ≤ 2*ulp L := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Values
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit local weights on the fixed-point grid -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.SmallUniform
open scoped Classical
namespace PositiveFixed
open CFourCoeff (Deg)
open CFourSlots (Code)
open CBuildBase (Scalar)
open CBuildFixed (evalInput rawInput summand index raw)
open CBuildPower (evalArgs evalZero offset)
open CBuildLists (Context)
open ElementaryFixed (val mul)

def evaluate (L : ℕ) (x : evalInput L) : Scalar L :=
  mul (positiveLogWord L x.2.1) (x.2.2 (index L 0)) -
    ∑ k ∈ Finset.range (CFourNumeric.degree L), ∑ a ∈ Finset.range (k+2), summand L x k a

def shifted (L : ℕ) (c : Bool) (t : Bool × Code L) (x : Context L) : Scalar L :=
  evaluate L (evalArgs L c t.1 t.2 (x t.1).1)

def center (L : ℕ) (t : Bool × Code L) (x : Context L) : Scalar L :=
  evaluate L (evalZero L t.1 t.2 (x t.1).1)

def logs (L : ℕ) (c : Bool) (x : Context L) : Scalar L :=
  ∑ t : Bool × Code L, (shifted L c t x - center L t x)

def base (L : ℕ) (c : Bool) (x : Context L) : Scalar L :=
  positiveExpWord L (logs L c x)

def argsRaw (L : ℕ) (c b : Bool) (s : Code L) (x : Context L) : rawInput L :=
  let a := evalArgs L c b s (x b).1
  (base L c x,CBuildPower.offset L c b,a.1,a.2.1)

def coeff (L : ℕ) (c b : Bool) (s : Code L) (a : Deg L) (x : Context L) : Scalar L :=
  if s = none then 0 else
    if ((x b).1.2 s).1 then raw L a (argsRaw L c b s x) else 0

def weights {m L : ℕ} (x : Fin m → Context L) : CBuildModel.Weights m L where
  diag i c := val (base L c (x i))
  tap i c b s a := val (coeff L c b s a (x i))

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Main Short Peers
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Matching the physical comparison bits with the sign of a sorting stage. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainShort
open SmallUniform Model Model.Generation Transpose SignSortTrace
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
variable {n m k b d L w t N : ℕ}

theorem right_left {i : ℕ} (hd : 0 < d) (h : lookRight b d i) :
    lookLeft b d (i+d) = true := by sorry

theorem right_excl {i : ℕ} (h : lookLeft b d i) :
    lookRight b d i = false := by sorry

theorem left_right {i : ℕ} (hb : 0 < 2*b) (hd : 0 < d) (h : lookLeft b d i) :
    lookRight b d (i-d) = true := by sorry

end FourierSchur.MainShort

end
end

-- Main Short Layer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Each disjoint comparison contributes exactly its recorded exchange phase. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainShort
open SmallUniform Model Model.Generation Transpose SignSortTrace
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
variable {n m k b d L w t N : ℕ}

def back (b d L : ℕ) (h : 2*b ∣ L) (i : Fin L) : Fin L :=
  ⟨peer b d i,peer_inside h i.isLt⟩

def switched (b d : ℕ) (x : ℕ → ℕ) (i : ℕ) :=
  if lookLeft b d i then decide (x i < x (peer b d i)) else false

def layerSign (L b d : ℕ) (x : ℕ → ℕ) :=
  ∏ i : Fin L, negbit (switched b d x i)

theorem back_val (h : 2*b ∣ L) {i : Fin L} (hi : lookLeft b d i) :
    (back b d L h i).val = i.val-d := by sorry

theorem back_right (h : 2*b ∣ L) (hd : 0 < d) {i : Fin L} (hi : lookLeft b d i) :
    lookRight b d (back b d L h i) = true := by sorry

theorem layer_partial (h : 2*b ∣ L) (hd : 0 < d) (x : ℕ → ℕ) (s : Finset (Fin L))
    (hs : ∀ i ∈ s, lookLeft b d i) :
    ∃ p : Equiv.Perm (Fin L),
      sign p = ∏ i ∈ s, negbit (switched b d x i.val) ∧
      (∀ i ∈ s, x (p (back b d L h i)) = min (x (back b d L h i)) (x i) ∧
                 x (p i) = max (x (back b d L h i)) (x i)) ∧
      ∀ z, (∀ i ∈ s, back b d L h i ≠ z ∧ i ≠ z) → p z = z := by sorry

theorem layer_tracks (h : 2*b ∣ L) (x : ℕ → ℕ) :
    ∃ p : Equiv.Perm (Fin L), sign p = layerSign L b d x ∧
      ∀ i : Fin L, x (p i) = compareLayer b d x i := by sorry

end FourierSchur.MainShort

end
end

-- Main Short Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sort signs are measured on the very same rectangular tape as the uniform sorter. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainShort
open SmallUniform Model Model.Generation Transpose SignSortTrace
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
variable {n m k b d L w t N : ℕ}

open SmallValid (bits)
open StableRouting (count)
open SignSort (bound extend extend_live extend_other extend_sign)
def traceSign (L : ℕ) (u : StageIndex) (x : ℕ → ℕ) (t : ℕ) :=
  ∏ j : Fin t, layerSign L (u j).1 (u j).2 (applyStages u x j)

theorem stack_tracks {u : StageIndex} (x : ℕ → ℕ) (h : Aligned L t u) :
    ∃ p : Equiv.Perm (Fin L), sign p = traceSign L u x t ∧
      ∀ i : Fin L, x (p i) = applyStages u x t i := by sorry

def gridSign (n : ℕ) (x : ℕ → ℕ) :=
  traceSign (StableRouting.count n) (gridIndex n) x (bits n*bits n)

theorem grid_sign {π : Equiv.Perm (Fin (StableRouting.count n))} {x : ℕ → ℕ}
    (hs : StrictMono (fun i => x (π i))) : gridSign n x = sign π := by sorry

def tagged (keys : Fin n → BitVec w) (i : ℕ) :=
  if h : i < n then (keys ⟨i,h⟩).toNat else 2^w+i

theorem tagged_sorted (keys : Fin n → BitVec w) (π : Equiv.Perm (Fin n))
    (hs : StrictMono (fun i => (keys (π i)).toNat)) :
    StrictMono (fun i : Fin (StableRouting.count n) => tagged keys (extend (bound n) π i)) := by sorry

theorem tagged_sign (keys : Fin n → BitVec w) (π : Equiv.Perm (Fin n))
    (hs : StrictMono (fun i => (keys (π i)).toNat)) :
    gridSign n (tagged keys) = sign π := by sorry

end FourierSchur.MainShort

end
end

-- Main Short Parity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A linear NAND prefix that reads the selected comparison bits. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainShort
open SmallUniform Model Model.Generation Transpose SignSortTrace
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
variable {n m k b d L w t N : ℕ}

variable {x y c : ℕ} {v : ℕ → Bool} {a : ℕ → ℕ}

theorem xor_result (h : Runs n 4 (cmpBody n x y c) v) :
    negbit (v (n+3)) = negbit (v x) * negbit (v y) := by sorry

def xorBody (n : ℕ) (a : ℕ → ℕ) (i : ℕ) :=
  cmpBody (n+1+4*i) (n+4*i) (a i) (n+4*i)

def xorRows (n : ℕ) (a : ℕ → ℕ) :=
  concatAt 1 (fun _ => fixedStep false) (tile 4 (xorBody n a))

theorem xor_safe (h : Accepts n t a) : Live n (1+4*t) (xorRows n a) := by sorry

theorem xor_action (h : Runs n (1+4*t) (xorRows n a) v) :
    negbit (v (n+4*t)) = ∏ i : Fin t, negbit (v (a i)) := by sorry

variable {α : Type} [Data α] {l : α → ℕ} {A : α → ℕ → ℕ}
theorem xor_fast (hl : Fast l) (ha : TableBits A) :
    TableRows (fun q => xorRows (l q) (A q)) := by sorry

end FourierSchur.MainShort

end
end

-- Main Short Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Tap exactly the right-hand comparison at each actual exchange. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainShort
open SmallUniform Model Model.Generation Transpose SignSortTrace
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
variable {n m k b d L w t N : ℕ}

open SmallValid (bits)
abbrev lanes (m : ℕ) := StableRouting.count m
def taps (m : ℕ) := lanes m * (bits m*bits m)
def tap (n m w z j i : ℕ) :=
  if lookLeft (gridIndex m j).1 (gridIndex m j).2 i
  then offsetStage n (lanes m) w j + countPair w*i + 7*w else z
def line (n m w z k : ℕ) := tap n m w z (k/lanes m) (k%lanes m)

variable {z : ℕ} {a : DataBank} {v : ℕ → Bool} {x : ℕ → ℕ}

theorem lanes_pos (m : ℕ) : 0 < lanes m := by sorry

theorem line_safe (hz : z < n) : Accepts (n+sortSteps m w) (taps m) (line n m w z) := by sorry

theorem tap_bit (hz : v z = false) (ha : Contains v (lanes m) w a x)
    (h : Runs n (sortSteps m w) (sortRows n m w a) v)
    (j : Fin (bits m*bits m)) (i : Fin (lanes m)) :
    v (tap n m w z j i) =
      switched (gridIndex m j).1 (gridIndex m j).2 (applyStages (gridIndex m) x j) i := by sorry

theorem prod_taps (v : ℕ → Bool) (n m w z t : ℕ) :
    (∏ i : Fin (lanes m*t), negbit (v (line n m w z i))) =
      ∏ j : Fin t, ∏ i : Fin (lanes m), negbit (v (tap n m w z j i)) := by sorry

theorem line_sign (hz : v z = false) (ha : Contains v (lanes m) w a x)
    (h : Runs n (sortSteps m w) (sortRows n m w a) v) :
    (∏ i : Fin (taps m), negbit (v (line n m w z i))) = gridSign m x := by sorry

variable {α : Type} [Data α] {l e f g : α → ℕ}
theorem taps_fast (he : Fast e) : Fast (fun q => taps (e q)) := by sorry

theorem line_fast (hl : Fast l) (he : Fast e) (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => line (l q) (e q) (f q) (g q)) := by sorry

end FourierSchur.MainShort

end
end

-- Small Uniform Chronology Positive Elementary Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Printed Horner evaluation, signed conditional transfer and final shortening -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open BitCircuit (code)
open ElementaryFixed (W)
open ElementaryArithmetic (shorten)
open ElementaryPolynomial (precision evaluate)
open scoped Classical

namespace PositiveElementary
variable {w d z n m p q t b r : ℕ} {v : ℕ → Bool} {X Y A B : ℕ → ℕ}
variable {x y : BitVec w}
variable {l z' w' d' n' m' p' q' R' i : ℕ → ℕ} {S T U V : ℕ → ℕ → ℕ}

def workWidth (w m p q : ℕ) := 2*precision w m p q+4
def constants (w m p q : ℕ) (P : Polynomial ℝ) (j : ℕ) :=
  (coefficientAt w m p q P (m-1-j)).toNat

def polyFee (w m p q : ℕ) := hornerFee (workWidth w m p q) m
def polyRows (n z w m p q : ℕ) (P : Polynomial ℝ) (X : ℕ → ℕ) :=
  hornerRows n z (workWidth w m p q) (signHigh w X) (constants w m p q P)
def polyOut (n z w m p q : ℕ) := hornerPrev n z (workWidth w m p q) m

theorem poly_before (hz : z < n) (w m p q : ℕ) :
    Accepts (n+polyFee w m p q) (workWidth w m p q) (polyOut n z w m p q) := by sorry

theorem poly_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X)
    (m p q : ℕ) (P : Polynomial ℝ) :
    Live n (polyFee w m p q) (polyRows n z w m p q P X) := by sorry

theorem poly_run (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x)
    {P : Polynomial ℝ} (h : Runs n (polyFee w m p q) (polyRows n z w m p q P X) v) :
    Stores v (polyOut n z w m p q) (evaluate w m p q P x) := by sorry

theorem workWidth_small (hw : Small w') (hm : Small m') (hp : Small p') (hq : Small q') :
    Small (fun a => workWidth (w' a) (m' a) (p' a) (q' a)) := by sorry

theorem constants_fast {P : ℕ → Polynomial ℝ} (hw : Small w') (hm : Small m')
    (hp : Small p') (hq : Small q') (hP : Coeffs P) :
    TableBits (fun a => constants (w' a) (m' a) (p' a) (q' a) (P a)) := by sorry

theorem polyFee_fast (hw : Small w') (hm : Small m') (hp : Small p') (hq : Small q') :
    Fast (fun a => polyFee (w' a) (m' a) (p' a) (q' a)) := by sorry

theorem polyOut_fast (hl : Fast l) (hz : Fast z') (hw : Small w') (hm : Small m')
    (hp : Small p') (hq : Small q') :
    TableBits (fun a => polyOut (l a) (z' a) (w' a) (m' a) (p' a) (q' a)) := by sorry

theorem polyRows_fast {P : ℕ → Polynomial ℝ} (hl : Fast l) (hz : Fast z')
    (hw : Small w') (hm : Small m') (hp : Small p') (hq : Small q') (hP : Coeffs P)
    (hs : TableBits S) :
    TableRows (fun a => polyRows (l a) (z' a) (w' a) (m' a) (p' a) (q' a) (P a) (S a)) := by sorry

def pickFee (w t : ℕ) := sltFee w + 4*t
def pickRows (n w : ℕ) (X Y A B : ℕ → ℕ) :=
  concatAt (sltFee w) (sltRows n w X Y) (moveRows (n+sltFee w) (sltAddr n w) A B)
def pickOut (n w : ℕ) := moved (n+sltFee w)

theorem pick_before (n w t : ℕ) : Accepts (n+pickFee w t) t (pickOut n w) := by sorry

theorem pick_safe (hw : 0 < w) (hx : Accepts n w X) (hy : Accepts n w Y)
    (ha : Accepts n t A) (hb : Accepts n t B) :
    Live n (pickFee w t) (pickRows n w X Y A B) := by sorry

theorem pick_run {a b : BitVec t} (hw : 0 < w) (hx : Stores v X x) (hy : Stores v Y y)
    (ha : Stores v A a) (hb : Stores v B b)
    (h : Runs n (pickFee w t) (pickRows n w X Y A B) v) :
    Stores v (pickOut n w) (if x.toInt < y.toInt then a else b) := by sorry

theorem pickFee_fast (hw : Fast w') (hm : Fast m') :
    Fast (fun a => pickFee (w' a) (m' a)) := by sorry

theorem pickOut_fast (hl : Fast l) (hw : Fast w') :
    TableBits (fun a => pickOut (l a) (w' a)) := by sorry

theorem pickRows_fast (hl : Fast l) (hw : Fast w') (hs : TableBits S) (ht : TableBits T)
    (hu : TableBits U) (hv : TableBits V) :
    TableRows (fun a => pickRows (l a) (w' a) (S a) (T a) (U a) (V a)) := by sorry

theorem short_before (hb : r ≤ b) (hx : Accepts n (2*b+4) X) :
    Accepts n (2*r+4) (beyond (b-r) X) := by sorry

theorem initial_safe (w : ℕ) : Accepts (w+2) w id := by sorry

theorem initial_fast : TableBits (fun _ : ℕ => (id : ℕ → ℕ)) := by sorry

def package (p : ℕ) {rows : ℕ → Step}
    (hs : Live (w+2) t rows) (ha : Accepts (w+2+t) (2*p+4) A) : BinaryMap w (2*p+4) where
  count := 2+t
  rows := concatAt 2 firstPair rows
  out := A
  pos := by omega
  safe := concat_safe (firstPair_safe _) hs
  ready := by rw [← Nat.add_assoc]; exact ha

theorem package_run {rows : ℕ → Step}
    {hs : Live (w+2) t rows} {ha : Accepts (w+2+t) (2*p+4) A} {out : W p}
    (hr : ∀ v, FixedPair v w → Stores v id x → Runs (w+2) t rows v → Stores v A out) :
    ComputesBits (package p hs ha) (code x) (code out) := by sorry

end PositiveElementary

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Elementary Exp
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit exponential circuit, returning zero outside the prescribed interval -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open BitCircuit (code)
open ElementaryFixed (W)
open ElementaryArithmetic (shorten)
open ElementaryPolynomial (precision evaluate)
open scoped Classical

namespace PositiveElementary
variable {w d z n m p q t b r : ℕ} {v : ℕ → Bool} {X Y A B : ℕ → ℕ}
variable {x y : BitVec w}
variable {l z' w' d' n' m' p' q' R' i : ℕ → ℕ} {S T U V : ℕ → ℕ → ℕ}

open ElementaryFunctions (input compareWidth)
open ElementarySeries (expTerms)
variable {R : ℕ}

def edge (d R : ℕ) : ℤ := R * 2^d
def edgeBus (z t : ℕ) (c : ℤ) := fixedWord z (BitVec.ofInt t c).toNat

theorem edge_bound (w d R : ℕ) : |edge d R| < 2^(compareWidth w d R - 1) := by sorry

theorem edge_iff (d R : ℕ) (x : BitVec w) :
    |input d x| ≤ R ↔ -edge d R ≤ x.toInt ∧ x.toInt ≤ edge d R := by sorry

def maskFee (b t : ℕ) := pickFee b t + pickFee b t
def maskRows (n z w d R t : ℕ) (X A : ℕ → ℕ) :=
  let b := compareWidth w d R
  concatAt (pickFee b t)
    (pickRows n b (signHigh w X) (edgeBus z b (-edge d R)) (fun _ => z) A)
    (pickRows (n+pickFee b t) b (edgeBus z b (edge d R)) (signHigh w X)
      (fun _ => z) (pickOut n b))
def maskOut (n b t : ℕ) := pickOut (n+pickFee b t) b

theorem mask_before (n b t : ℕ) : Accepts (n+maskFee b t) t (maskOut n b t) := by sorry

theorem mask_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X) (ha : Accepts n t A)
    (d R : ℕ) :
    Live n (maskFee (compareWidth w d R) t) (maskRows n z w d R t X A) := by sorry

theorem mask_run {a : BitVec t} (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x)
    (ha : Stores v A a)
    (h : Runs n (maskFee (compareWidth w d R) t) (maskRows n z w d R t X A) v) :
    Stores v (maskOut n (compareWidth w d R) t) (if |input d x| ≤ R then a else 0) := by sorry

def expEvalFee (w p R : ℕ) := polyFee w (expTerms (p+1) R) (p+1) (2*R)
def expWidth (p R : ℕ) := 2*(p+2*R+1)+4
def expFee (w d p R : ℕ) :=
  expEvalFee w p R + maskFee (compareWidth w d R) (expWidth p R)
def expOut (n w d p R : ℕ) :=
  maskOut (n+expEvalFee w p R) (compareWidth w d R) (expWidth p R)
def expRows (n z w d p R : ℕ) (X : ℕ → ℕ) :=
  let m := expTerms (p+1) R
  let Y := beyond (expScale w p R - (p+2*R+1)) (polyOut n z w m (p+1) (2*R))
  concatAt (expEvalFee w p R) (polyRows n z w m (p+1) (2*R) (expShape d p R) X)
    (maskRows (n+expEvalFee w p R) z w d R (expWidth p R) X Y)

theorem exp_before (n w d p R : ℕ) :
    Accepts (n+expFee w d p R) (expWidth p R) (expOut n w d p R) := by sorry

theorem exp_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X) (d p R : ℕ) :
    Live n (expFee w d p R) (expRows n z w d p R X) := by sorry

theorem exp_run (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x)
    (h : Runs n (expFee w d p R) (expRows n z w d p R X) v) :
    Stores v (expOut n w d p R) (expValue d p R x) := by sorry

end PositiveElementary

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Elementary Log
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A tiled circuit for all dyadic logarithm intervals

At tile k the previous answer is kept exactly when x is below the new threshold.
Only the coefficient index is clipped outside the valid range of tiles. This keeps
the row machine polynomial-time even on addresses past the end of the circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open BitCircuit (code)
open ElementaryFixed (W)
open ElementaryArithmetic (shorten)
open ElementaryPolynomial (precision evaluate)
open scoped Classical

namespace PositiveElementary
variable {w d z n m p q t b r : ℕ} {v : ℕ → Bool} {X Y A B : ℕ → ℕ}
variable {x y : BitVec w}
variable {l z' w' d' n' m' p' q' R' i : ℕ → ℕ} {S T U V : ℕ → ℕ → ℕ}

open ElementaryFunctions (rescale)
variable {k : ℕ}

def logWidth (w d p : ℕ) := workWidth w (p+1+3) (p+1) (w+d)
def logEvalFee (w d p : ℕ) := polyFee w (p+1+3) (p+1) (w+d)
def logStep (w d p : ℕ) := logEvalFee w d p + pickFee (w+2) (logWidth w d p)
def logBase (n w d p k : ℕ) := n+logStep w d p*k
def logAfter (n w d p k : ℕ) := logBase n w d p k + logEvalFee w d p
def logPrev (n z w d p k : ℕ) :=
  if k = 0 then fun _ => z else pickOut (logAfter n w d p (k-1)) (w+2)

def logTile (n z w d p : ℕ) (X : ℕ → ℕ) (k : ℕ) :=
  let b := logBase n w d p k
  let P := rescale d (A2TMLog.logPoly (p+1) d (min k w))
  concatAt (logEvalFee w d p) (polyRows b z w (p+1+3) (p+1) (w+d) P X)
    (pickRows (logAfter n w d p k) (w+2) (signHigh w X) (powerWord z k)
      (logPrev n z w d p k) (polyOut b z w (p+1+3) (p+1) (w+d)))

def logFee (w d p : ℕ) := logStep w d p*w
def logRows (n z w d p : ℕ) (X : ℕ → ℕ) :=
  tile (logStep w d p) (logTile n z w d p X)
def logOut (n z w d p : ℕ) :=
  beyond (logScale w d p - (p+(w+d)+1)) (logPrev n z w d p w)

theorem logPrev_succ (n z w d p k : ℕ) :
    logPrev n z w d p (k+1) = pickOut (logAfter n w d p k) (w+2) := by sorry

theorem logPrev_before (hz : z < n) (w d p k : ℕ) :
    Accepts (logBase n w d p k) (logWidth w d p) (logPrev n z w d p k) := by sorry

theorem log_before (hz : z < n) (w d p : ℕ) :
    Accepts (n+logFee w d p) (2*(p+(w+d)+1)+4) (logOut n z w d p) := by sorry

theorem log_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X) (d p : ℕ) :
    Live n (logFee w d p) (logRows n z w d p X) := by sorry

theorem log_run (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x)
    (h : Runs n (logFee w d p) (logRows n z w d p X) v) :
    Stores v (logOut n z w d p) (logValue d p x) := by sorry

end PositiveElementary

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Elementary Exp TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform printing of exponential coefficients, signed bounds and circuit rows -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open BitCircuit (code)
open ElementaryFixed (W)
open ElementaryArithmetic (shorten)
open ElementaryPolynomial (precision evaluate)
open scoped Classical

namespace PositiveElementary
variable {w d z n m p q t b r : ℕ} {v : ℕ → Bool} {X Y A B : ℕ → ℕ}
variable {x y : BitVec w}
variable {l z' w' d' n' m' p' q' R' i : ℕ → ℕ} {S T U V : ℕ → ℕ → ℕ}

open ElementaryFunctions (compareWidth)
open EffectiveLibraryBinary (nat_cast int_mul int_neg)

def expMap (w d p R : ℕ) (hw : 0 < w) : BinaryMap w (2*p+4) :=
  package p (exp_safe hw le_rfl (initial_safe w) d p R)
    (short_before (b:=p+2*R+1) (by omega) (exp_before (w+2) w d p R))

theorem expMap_run (d p R : ℕ) (hw : 0 < w) (x : BitVec w) :
    ComputesBits (expMap w d p R hw) (code x) (code (shorten _ p (expValue d p R x))) := by sorry

theorem edge_fast (hd : Small d') (hR : Small R') : Fast (fun a => edge (d' a) (R' a)) := by sorry

theorem compareWidth_small (hw : Small w') (hd : Small d') (hR : Small R') :
    Small (fun a => compareWidth (w' a) (d' a) (R' a)) := by sorry

theorem maskFee_fast (hw : Fast w') (hm : Fast m') :
    Fast (fun a => maskFee (w' a) (m' a)) := by sorry

theorem maskOut_fast (hl : Fast l) (hw : Fast w') (hm : Fast m') :
    TableBits (fun a => maskOut (l a) (w' a) (m' a)) := by sorry

theorem maskRows_fast (hl : Fast l) (hz : Fast z') (hw : Small w') (hd : Small d')
    (hR : Small R') (hm : Fast m') (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun a => maskRows (l a) (z' a) (w' a) (d' a) (R' a) (m' a) (S a) (T a)) := by sorry

theorem expWidth_fast (hp : Small p') (hR : Small R') :
    Fast (fun a => expWidth (p' a) (R' a)) := by sorry

theorem expEvalFee_fast (hw : Small w') (hp : Small p') (hR : Small R') :
    Fast (fun a => expEvalFee (w' a) (p' a) (R' a)) := by sorry

theorem expFee_fast (hw : Small w') (hd : Small d') (hp : Small p') (hR : Small R') :
    Fast (fun a => expFee (w' a) (d' a) (p' a) (R' a)) := by sorry

theorem expOut_fast (hl : Fast l) (hw : Small w') (hd : Small d') (hp : Small p')
    (hR : Small R') :
    TableBits (fun a => expOut (l a) (w' a) (d' a) (p' a) (R' a)) := by sorry

theorem expRows_fast (hl : Fast l) (hz : Fast z') (hw : Small w') (hd : Small d') (hp : Small p')
    (hR : Small R') (hs : TableBits S) :
    TableRows (fun a => expRows (l a) (z' a) (w' a) (d' a) (p' a) (R' a) (S a)) := by sorry

theorem expMap_print (hw : Small w') (hd : Small d') (hp : Small p') (hR : Small R')
    (h : ∀ a, 0 < w' a) :
    BinaryPrinted (fun a => expMap (w' a) (d' a) (p' a) (R' a) (h a)) := by sorry

end PositiveElementary

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Elementary Log TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform generation of a binary map for the positive logarithm -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open BitCircuit (code)
open ElementaryFixed (W)
open ElementaryArithmetic (shorten)
open ElementaryPolynomial (precision evaluate)
open scoped Classical

namespace PositiveElementary
variable {w d z n m p q t b r : ℕ} {v : ℕ → Bool} {X Y A B : ℕ → ℕ}
variable {x y : BitVec w}
variable {l z' w' d' n' m' p' q' R' i : ℕ → ℕ} {S T U V : ℕ → ℕ → ℕ}

def logMap (w d p : ℕ) (hw : 0 < w) : BinaryMap w (2*p+4) :=
  package p (log_safe hw le_rfl (initial_safe w) d p)
    (short_before (by omega) (log_before (by omega : w < w+2) w d p))

theorem logMap_run (d p : ℕ) (hw : 0 < w) (x : BitVec w) :
    ComputesBits (logMap w d p hw) (code x) (code (shorten _ p (logValue d p x))) := by sorry

theorem logScale_small (hw : Small w') (hd : Small d') (hp : Small p') :
    Small (fun a => logScale (w' a) (d' a) (p' a)) := by sorry

theorem logEvalFee_fast (hw : Small w') (hd : Small d') (hp : Small p') :
    Fast (fun a => logEvalFee (w' a) (d' a) (p' a)) := by sorry

theorem logStep_fast (hw : Small w') (hd : Small d') (hp : Small p') :
    Fast (fun a => logStep (w' a) (d' a) (p' a)) := by sorry

theorem logBase_fast (hl : Fast l) (hw : Small w') (hd : Small d') (hp : Small p') (hi : Fast i) :
    Fast (fun a => logBase (l a) (w' a) (d' a) (p' a) (i a)) := by sorry

theorem logAfter_fast (hl : Fast l) (hw : Small w') (hd : Small d') (hp : Small p') (hi : Fast i) :
    Fast (fun a => logAfter (l a) (w' a) (d' a) (p' a) (i a)) := by sorry

theorem logPrev_fast (hl : Fast l) (hz : Fast z') (hw : Small w') (hd : Small d') (hp : Small p')
    (hi : Fast i) :
    TableBits (fun a => logPrev (l a) (z' a) (w' a) (d' a) (p' a) (i a)) := by sorry

theorem logOut_fast (hl : Fast l) (hz : Fast z') (hw : Small w') (hd : Small d') (hp : Small p') :
    TableBits (fun a => logOut (l a) (z' a) (w' a) (d' a) (p' a)) := by sorry

theorem logRows_fast (hl : Fast l) (hz : Fast z') (hw : Small w') (hd : Small d') (hp : Small p')
    (hs : TableBits S) :
    TableRows (fun a => logRows (l a) (z' a) (w' a) (d' a) (p' a) (S a)) := by sorry

theorem logMap_print (hw : Small w') (hd : Small d') (hp : Small p')
    (h : ∀ a, 0 < w' a) :
    BinaryPrinted (fun a => logMap (w' a) (d' a) (p' a) (h a)) := by sorry

end PositiveElementary

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Elementary Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact polynomial gate counts for the two elementary-function maps -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

namespace PositiveElementary
open ElementarySize (IsPolynomial const precision_size)
variable {w d p q m R : ℕ → ℕ}

theorem pickFee_poly (hw : IsPolynomial w) (hm : IsPolynomial m) :
    IsPolynomial (fun a => pickFee (w a) (m a)) := by sorry

theorem workWidth_poly (hw : IsPolynomial w) (hm : IsPolynomial m) (hp : IsPolynomial p)
    (hq : IsPolynomial q) :
    IsPolynomial (fun a => workWidth (w a) (m a) (p a) (q a)) := by sorry

theorem polyFee_poly (hw : IsPolynomial w) (hm : IsPolynomial m) (hp : IsPolynomial p)
    (hq : IsPolynomial q) :
    IsPolynomial (fun a => polyFee (w a) (m a) (p a) (q a)) := by sorry

theorem logMap_cost (hw : IsPolynomial w) (hd : IsPolynomial d) (hp : IsPolynomial p)
    (h : ∀ a, 0 < w a) :
    IsPolynomial (fun a => (logMap (w a) (d a) (p a) (h a)).count) := by sorry

theorem expMap_cost (hw : IsPolynomial w) (hd : IsPolynomial d) (hp : IsPolynomial p)
    (hR : IsPolynomial R) (h : ∀ a, 0 < w a) :
    IsPolynomial (fun a => (expMap (w a) (d a) (p a) (R a) (h a)).count) := by sorry

end PositiveElementary

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Elementary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform signed logarithm and exponential on the C.4 grid

The maps take the entire word, including its sign, as circuit input. The generation
machine receives only the size parameter and a binary gate or wire address. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open CBuildFixed (Word w p radius)
open A2TM (Small)
open BitCircuit (code)
open ElementarySize (IsPolynomial)
open PositiveElementary (logMap expMap logMap_run expMap_run logMap_print expMap_print
  logMap_cost expMap_cost)

def positiveLogMap (L : ℕ) : BinaryMap (w L) (w L) :=
  logMap (w L) (p L) (p L) (by unfold w; omega)

def positiveExpMap (L : ℕ) : BinaryMap (w L) (w L) :=
  expMap (w L) (p L) (p L) (radius L) (by unfold w; omega)

theorem positiveLogMap_run (L : ℕ) (x : Word L) :
    ComputesBits (positiveLogMap L) (code x) (code (positiveLogWord L x)) := by sorry

theorem positiveExpMap_run (L : ℕ) (x : Word L) :
    ComputesBits (positiveExpMap L) (code x) (code (positiveExpWord L x)) := by sorry

theorem positiveLogMap_print {L : ℕ → ℕ} (hL : Small L) :
    BinaryPrinted (fun a => positiveLogMap (L a)) := by sorry

theorem positiveExpMap_print {L : ℕ → ℕ} (hL : Small L) :
    BinaryPrinted (fun a => positiveExpMap (L a)) := by sorry

open ElementarySize (const)

theorem positiveLogMap_cost : IsPolynomial (fun L => (positiveLogMap L).count) := by sorry

theorem positiveExpMap_cost : IsPolynomial (fun L => (positiveExpMap L).count) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Call
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent call to the height-restricted Fourier circuit -/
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

open SchurControl (store difference energy)
open SchurVariableSlice (valid norm_sq)

abbrev pvTag (n d t : ℕ) := ∀ k : Fin (n+1), Sorted k d → Bits t

def pvKeep (r : pvTag n d t) (a : VariableInput n d)
    (F : ∀ k : Fin (n+1), (Word k.val d → ℂ) → Sorted k d → Space (W n)) :=
  store (fun k : Fin (n+1) => code k) (fun k => store (r k) (F k (a.val k)))

theorem pvKeep_norm (r : pvTag n d t) (hr : ∀ k, Function.Injective (r k))
    (a : VariableInput n d) :
    ‖pvKeep r a src‖ = 1 ∧ ‖pvKeep r a dst‖ = 1 := by sorry

abbrev pvCallWidth (n t b : ℕ) := bits (n+1) + (t+(W n+b))

theorem pvCallFit (n t b : ℕ) : bits (n+1) + (t+W n) ≤ pvCallWidth n t b := by sorry

def pvCall (t : ℕ) (c : Circuit (W n+b)) : Circuit (pvCallWidth n t b) :=
  carry (width (Fin (n+1))) (carry t c)

theorem pvCall_run (r : pvTag n d t) (hr : ∀ k, Function.Injective (r k))
    {c : Circuit (W n+b)}
    (hc : ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ b s) - clean _ b t‖ ≤ δ)
    (hδ : 0 ≤ δ) (a : VariableInput n d) :
    ‖run (pvCall t c) (ReachPad (pvCallFit n t b) (pvKeep r a src)) -
      ReachPad (pvCallFit n t b) (pvKeep r a dst)‖ ≤ δ := by sorry

theorem pvCall_length (t : ℕ) (c : Circuit (W n+b)) :
    (pvCall t c).length = c.length := by sorry

theorem pvCall_print {c : ∀ q, Circuit (W (f q)+h q)} (hn : Fast f) (ht : Fast g)
    (hc : Uniform parameters (fun q => W (f q)+h q) c) :
    Uniform parameters (fun q => pvCallWidth (f q) (g q) (h q))
      (fun q => pvCall (g q) (c q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Packed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Concrete instantiation in both field conventions -/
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

def pvKey (n d : ℕ) : pvTag n d (digitLength n (d+n)) :=
  fun k μ => code (Packed.mk (padKey n d k μ))

theorem pvKey_inj (k : Fin (n+1)) : Function.Injective (pvKey n d k) := by sorry

theorem pvKeep_src (a : VariableInput n d) : pvKeep (pvKey n d) a src = pvImages a := by sorry

theorem pvKeep_dst (a : VariableInput n d) : pvKeep (pvKey n d) a dst = pvLabels a := by sorry

theorem pvMiddle_norm (a : VariableInput n d) :
    ‖pvImages a‖ = 1 ∧ ‖pvLabels a‖ = 1 := by sorry

theorem pvMiddle_run {c : Circuit (W n+b)}
    (hc : ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ b s) - clean _ b t‖ ≤ δ)
    (hδ : 0 ≤ δ) (a : VariableInput n d) :
    ‖run (pvMiddle d c) (ReachPad (pvMiddleFit n d b) (pvImages a)) -
      ReachPad (pvMiddleFit n d b) (pvLabels a)‖ ≤ δ := by sorry

theorem pvSpan_fast (hn : Fast f) (hd : Fast g) : Fast (fun q => pvSpan (f q) (g q)) := by sorry

theorem pvMiddleWidth_fast (hn : Fast f) (hd : Fast g) (hb : Fast h) :
    Fast (fun q => pvMiddleWidth (f q) (g q) (h q)) := by sorry

theorem pvMiddle_print {c : ∀ q, Circuit (W (f q)+h q)} (hn : Fast f) (hd : Fast g)
    (hc : Uniform parameters (fun q => W (f q)+h q) c) :
    Uniform parameters (fun q => pvMiddleWidth (f q) (g q) (h q))
      (fun q => pvMiddle (g q) (c q)) := by sorry

theorem pvMiddle_ordinary (r : R n d) (hr : ∀ k, Function.Injective (r k))
    {c : Circuit (W n+b)}
    (hc : ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ b s) - clean _ b t‖ ≤ δ)
    (hδ : 0 ≤ δ) (a : VariableInput n d) :
    ‖run (pvCall (SchurVariable.t n d) c)
        (ReachPad (pvCallFit n (SchurVariable.t n d) b) (SchurVariable.onImages r a)) -
      ReachPad (pvCallFit n (SchurVariable.t n d) b) (SchurVariable.onLabels r a)‖ ≤ δ := by sorry

theorem pvMiddle_ordinary_print {c : ∀ q, Circuit (W (f q)+h q)} (hn : Fast f) (hd : Fast g)
    (hc : Uniform parameters (fun q => W (f q)+h q) c) :
    Uniform parameters (fun q => pvCallWidth (f q) (SchurVariable.t (f q) (g q)) (h q))
      (fun q => pvCall (SchurVariable.t (f q) (g q)) (c q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Update
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A flat NAND implementation of the padded first-row counter -/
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

def pvUpdatePrice (w : ℕ) := sumFee w + (sumFee w + (countPair w + 4*w))
def pvUpdateEnd (N w : ℕ) := N+sumFee w+sumFee w+countPair w
def pvUpdateOut (N w : ℕ) := moved (pvUpdateEnd N w)
def pvUpdateRows (N z w a : ℕ) (X Y : ℕ → ℕ) :=
  concatAt (sumFee w) (sumRows N X (fixedWord z 1))
    (concatAt (sumFee w) (sumRows (N+sumFee w) Y (fixedWord z 1))
      (concatAt (countPair w)
        (pairRows (N+sumFee w+sumFee w) w false X (sumWord (N+sumFee w)))
        (moveRows (pvUpdateEnd N w) a
          (pairResult (N+sumFee w+sumFee w) w) (sumWord N))))

theorem pvUpdate_before (N w : ℕ) : Accepts (N+pvUpdatePrice w) w (pvUpdateOut N w) := by sorry

theorem pvUpdate_safe (hz : z+2 ≤ N) (ha : a<N)
    (hx : Accepts N w X) (hy : Accepts N w Y) :
    Live N (pvUpdatePrice w) (pvUpdateRows N z w a X Y) := by sorry

theorem pvPair_run {x y : BitVec w} (hx : Stores v X x) (hy : Stores v Y y)
    (hr : Runs N (countPair w) (pairRows N w false X Y) v) :
    Stores v (pairResult N w) (if x.ult y then y else x) := by sorry

theorem pvUpdate_run {x y : Digit n} (hz : FixedPair v z) (hx : Stores v X x)
    (hy : Stores v Y y)
    (hr : Runs N (pvUpdatePrice (digits n)) (pvUpdateRows N z (digits n) a X Y) v) :
    Stores v (pvUpdateOut N (digits n)) (SchurPad.update (n:=n) (v a,x,y)) := by sorry

theorem pvUpdatePrice_fast (hw : Fast g) :
    Fast (fun q => pvUpdatePrice (g q)) := by sorry

theorem pvUpdateEnd_fast (hn : Fast f) (hw : Fast g) :
    Fast (fun q => pvUpdateEnd (f q) (g q)) := by sorry

theorem pvUpdateOut_fast (hn : Fast f) (hw : Fast g) :
    TableBits (fun q => pvUpdateOut (f q) (g q)) := by sorry

theorem pvUpdateRows_fast (hn : Fast f) (hz : Fast l) (hw : Fast g) (ha : Fast e)
    (hx : TableBits S) (hy : TableBits T) :
    TableRows (fun q => pvUpdateRows (f q) (l q) (g q) (e q) (S q) (T q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Fold
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform iteration retaining the input and updating a fixed-width register -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)
variable {n m N w a b j k t u z : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {F : ∀ q, BinaryMap (f q) (g q)} {G : ∀ q, BinaryMap (g q) (h q)}
variable {H : ∀ q, BinaryMap (f q) (h q)}
variable {P : BinaryMap n m} {Q : BinaryMap m k} {R : BinaryMap n k}
variable {x : Bits n} {y : Bits m} {z' : Bits k}

namespace BinaryMap

def foldFee (k m : ℕ) := k+4*m
def foldBase (P : BinaryMap n m) (k i : ℕ) := n+P.count+foldFee k m*i
def foldOut (P : BinaryMap n m) (k i : ℕ) :=
  if i=0 then P.out else moved (P.foldBase k (i-1)+k)
def foldIn (P : BinaryMap n m) (k i : ℕ) := joinAt n id (P.foldOut k i)

def foldStep (P : BinaryMap n m) (D : ℕ → BinaryMap (n+m) m) (k i : ℕ)
    (hk : ∀ j, (D j).count≤k) :=
  let X := P.foldIn k i
  let b := P.foldBase k i
  let Q := (D i).pad k (hk i)
  let Y := Q.pushOut b X
  concatAt k (Q.pushRows b X) (moveRows (b+k) (Y 0) Y Y)

theorem foldBase_next (P : BinaryMap n m) (k i : ℕ) :
    P.foldBase k (i+1) = P.foldBase k i+k+4*m := by sorry

theorem foldOut_ready (P : BinaryMap n m) (k i : ℕ) :
    Accepts (P.foldBase k i) m (P.foldOut k i) := by sorry

theorem foldIn_ready (P : BinaryMap n m) (k i : ℕ) :
    Accepts (P.foldBase k i) (n+m) (P.foldIn k i) := by sorry

theorem foldStep_safe (P : BinaryMap n m) (D : ℕ → BinaryMap (n+m) m) (k i : ℕ)
    (hk : ∀ j, (D j).count≤k) :
    Live (P.foldBase k i) (foldFee k m) (P.foldStep D k i hk) := by sorry

def fold (P : BinaryMap n m) (D : ℕ → BinaryMap (n+m) m) (k t : ℕ)
    (hk : ∀ i, (D i).count≤k) : BinaryMap n m where
  count := P.count+foldFee k m*t
  rows := concatAt P.count P.rows (tile (foldFee k m) (fun i => P.foldStep D k i hk))
  out := P.foldOut k t
  pos := P.pos
  safe := concat_safe P.safe (tile_safe (fun i _ => P.foldStep_safe D k i hk))
  ready := by rw [← Nat.add_assoc];exact P.foldOut_ready k t

theorem foldStep_run {D : ℕ → BinaryMap (n+m) m} (hk : ∀ i, (D i).count≤k)
    (P : BinaryMap n m) {i : ℕ} {s y : Bits m}
    (hx : Reads v id x) (hs : Reads v (P.foldOut k i) s)
    (hd : ComputesBits (D i) (join x s) y)
    (hr : Runs (P.foldBase k i) (foldFee k m) (P.foldStep D k i hk) v) :
    Reads v (P.foldOut k (i+1)) y := by sorry

theorem fold_run {D : ℕ → BinaryMap (n+m) m} {u : ℕ → Bits m}
    (hk : ∀ i, (D i).count≤k) (hp : ComputesBits P x (u 0))
    (hd : ∀ i<t, ComputesBits (D i) (join x (u i)) (u (i+1))) (hx : AtBits v 0 x)
    (hr : Runs n (P.fold D k t hk).count (P.fold D k t hk).rows v) (i : ℕ) (hi : i≤t) :
    Reads v (P.foldOut k i) (u i) := by sorry

end BinaryMap

theorem ComputesBits.fold {D : ℕ → BinaryMap (n+m) m} {u : ℕ → Bits m}
    (hp : ComputesBits P x (u 0))
    (hd : ∀ i<t, ComputesBits (D i) (join x (u i)) (u (i+1))) (hk : ∀ i, (D i).count≤k) :
    ComputesBits (P.fold D k t hk) x (u t) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Scan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The first-row prefix scan with a separately retained length -/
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

abbrev pvData (n t : ℕ) := digits n + (t+W n)
def pvShell (n t : ℕ) := pvData n t+1
def pvInput (P : Pairs n) (x : Bits t) (rev : Bool) : Bits (pvData n t) :=
  join (code P.1) (join x ((FourierCode.code n).output (if rev then full P else P)))

def pvWire (n t i j : ℕ) := wordAt (0+digits n+t) (digits n) (j+4*i+1)

theorem pvWire_before (hi : i<n) (hj : j<4) (t : ℕ) :
    Accepts (pvShell n t) (digits n) (pvWire n t i j) := by sorry

theorem pvWire_read {x : Bits t} (hp : AtBits v 0 (pvInput P x rev))
    (i : Fin n) (j : Fin 4) :
    Stores v (pvWire n t i.val j.val)
      (raw (if rev then full P else P) (DecodeWiring.slot i j)) := by sorry

def pvCheckPrice (n : ℕ) := 1+7*digits n
def pvTickPrice (n : ℕ) := pvCheckPrice n+pvUpdatePrice (digits n)
def pvTickStart (n t i : ℕ) := pvShell n t+2+pvTickPrice n*i
def pvLive (n t i : ℕ) := pvTickStart n t i+7*digits n
def pvNext (n t i : ℕ) := pvTickStart n t i+pvCheckPrice n
def pvHistory (n t i : ℕ) :=
  if i=0 then fixedWord (pvShell n t) 0 else pvUpdateOut (pvNext n t (i-1)) (digits n)
def pvTickRows (n t i : ℕ) :=
  concatAt (pvCheckPrice n)
    (compareRows (pvTickStart n t i) (fixedWord (pvShell n t) i) id)
    (pvUpdateRows (pvNext n t i) (pvShell n t) (digits n)
      (pvLive n t i) (pvHistory n t i) (pvWire n t i 1))
def pvScanPrice (n : ℕ) := pvTickPrice n*n
def pvScanRows (n t : ℕ) := tile (pvTickPrice n) (pvTickRows n t)

theorem pvHistory_before (n t i : ℕ) :
    Accepts (pvTickStart n t i) (digits n) (pvHistory n t i) := by sorry

theorem pvScan_safe (n t : ℕ) :
    Live (pvShell n t+2) (pvScanPrice n) (pvScanRows n t) := by sorry

theorem pvLive_run {x : Bits t} (hp : AtBits v 0 (pvInput P x rev))
    (hz : FixedPair v (pvShell n t))
    (hr : Runs (pvShell n t+2) (pvScanPrice n) (pvScanRows n t) v)
    (i : Fin n) : v (pvLive n t i.val) = decide (i.val < P.1.val) := by sorry

theorem pvHistory_run {x : Bits t} (hp : AtBits v 0 (pvInput P x rev))
    (hz : FixedPair v (pvShell n t))
    (hr : Runs (pvShell n t+2) (pvScanPrice n) (pvScanRows n t) v) (i : ℕ) (hi : i ≤ n) :
    Stores v (pvHistory n t i) (state P i) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Fold TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform printing of input-preserving iterations -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)
variable {n m N w a b j k t u z : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {F : ∀ q, BinaryMap (f q) (g q)} {G : ∀ q, BinaryMap (g q) (h q)}
variable {H : ∀ q, BinaryMap (f q) (h q)}
variable {P : BinaryMap n m} {Q : BinaryMap m k} {R : BinaryMap n k}
variable {x : Bits n} {y : Bits m} {z' : Bits k}

namespace BinaryMap

theorem foldFee_fast (hk : Fast l) (hm : Fast g) :
    Fast (fun q => foldFee (l q) (g q)) := by sorry

theorem foldBase_fast (hp : BinaryPrinted F) (hn : Fast f) (hm : Fast g) (hk : Fast l)
    (hi : Fast h) : Fast (fun q => (F q).foldBase (l q) (h q)) := by sorry

theorem foldOut_fast (hp : BinaryPrinted F) (hn : Fast f) (hm : Fast g) (hk : Fast l)
    (hi : Fast h) : TableBits (fun q => (F q).foldOut (l q) (h q)) := by sorry

theorem foldIn_fast (hp : BinaryPrinted F) (hn : Fast f) (hm : Fast g) (hk : Fast l)
    (hi : Fast h) : TableBits (fun q => (F q).foldIn (l q) (h q)) := by sorry

theorem foldStep_fast {D : ∀ q, ℕ → BinaryMap (f q+g q) (g q)}
    (hp : BinaryPrinted F) (hn : Fast f) (hm : Fast g) (hk : Fast l)
    (hi : Fast h) (hb : ∀ q i, (D q i).count ≤ l q)
    (hd : BinaryPrinted (fun q => D q (h q))) :
    TableRows (fun q => (F q).foldStep (D q) (l q) (h q) (hb q)) := by sorry

end BinaryMap

theorem BinaryPrinted.fold {D : ∀ q, ℕ → BinaryMap (f q+g q) (g q)}
    (hp : BinaryPrinted F) (hn : Fast f) (hm : Fast g) (hk : Fast l) (ht : Fast h)
    (hb : ∀ q i, (D q i).count ≤ l q)
    (hd : BinaryPrinted (fun q : ℕ => D q.unpair.1 q.unpair.2)) :
    BinaryPrinted (fun q => (F q).fold (D q) (l q) (h q) (hb q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Fields
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Masking and continuation of both tableau columns in the Fourier frame -/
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

def pvPatchStart (n t : ℕ) := pvShell n t+2+pvScanPrice n
def pvPatchAt (n t i j : ℕ) := pvPatchStart n t + 4*digits n*4*i + 4*digits n*j
def pvPatchPrice (n : ℕ) := 4*digits n*4*n
def pvDefault (n t : ℕ) (rev : Bool) (i j : ℕ) :=
  if rev then fixedWord (pvShell n t) 0
  else if j=1 then pvHistory n t i
  else if j=3 then pvHistory n t i else fixedWord (pvShell n t) 0
def pvPatchRows (n t : ℕ) (rev : Bool) :=
  tile (4*digits n*4) (fun i => tile (4*digits n) (fun j =>
    moveRows (pvPatchAt n t i j) (pvLive n t i)
      (pvWire n t i j) (pvDefault n t rev i j)))
def pvEmit (n t : ℕ) (rev : Bool) (i : ℕ) :=
  if i=0 then (if rev then id else fixedWord (pvShell n t) n)
  else moved (pvPatchAt n t ((i-1)/4) ((i-1)%4))

theorem pvLive_before (hi : i<n) (t : ℕ) :
    pvLive n t i < pvPatchStart n t := by sorry

theorem pvDefault_safe (hi : i<n) (t j : ℕ) (rev : Bool) :
    Accepts (pvPatchStart n t) (digits n) (pvDefault n t rev i j) := by sorry

theorem pvPatch_safe (n t : ℕ) (rev : Bool) :
    Live (pvPatchStart n t) (pvPatchPrice n) (pvPatchRows n t rev) := by sorry

theorem pvEmit_safe (n t : ℕ) (rev : Bool) :
    Available (pvPatchStart n t+pvPatchPrice n) (n*4+1) (digits n) (pvEmit n t rev) := by sorry

theorem pvDefault_run {x : Bits t} (hp : AtBits v 0 (pvInput P x rev))
    (hz : FixedPair v (pvShell n t))
    (hr : Runs (pvShell n t+2) (pvScanPrice n) (pvScanRows n t) v)
    (i : Fin n) (j : Fin 4) :
    Stores v (pvDefault n t rev i.val j.val)
      (if rev then (0 : Digit n) else if j=1 ∨ j=3 then state P i.val else 0) := by sorry

theorem pvPatch_run {x : Bits t} (hp : AtBits v 0 (pvInput P x rev))
    (hz : FixedPair v (pvShell n t))
    (hr : Runs (pvShell n t+2) (pvScanPrice n) (pvScanRows n t) v)
    (hh : Runs (pvPatchStart n t) (pvPatchPrice n) (pvPatchRows n t rev) v)
    (i : Fin n) (j : Fin 4) :
    Stores v (moved (pvPatchAt n t i.val j.val))
      (raw (if !rev then full P else P) (DecodeWiring.slot i j)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Maps
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Bidirectional frame conversion with packed spectators -/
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

theorem pvEmit_run {x : Bits t} (hp : AtBits v 0 (pvInput P x rev))
    (hz : FixedPair v (pvShell n t))
    (hr : Runs (pvShell n t+2) (pvScanPrice n) (pvScanRows n t) v)
    (hh : Runs (pvPatchStart n t) (pvPatchPrice n) (pvPatchRows n t rev) v) :
    Reads v (interleave (digits n) (pvEmit n t rev))
      ((FourierCode.code n).output (if !rev then full P else P)) := by sorry

def pvPrice (n : ℕ) := 2+(pvScanPrice n+pvPatchPrice n)
def pvRows (n t : ℕ) (rev : Bool) :=
  concatAt 2 firstPair
    (concatAt (pvScanPrice n) (pvScanRows n t) (pvPatchRows n t rev))
def pvOut (n t : ℕ) (rev : Bool) :=
  joinAt (pvData n t)
    (joinAt (digits n) id
      (joinAt t (fun i => 0+digits n+i) (interleave (digits n) (pvEmit n t rev))))
    (fixedWord (pvShell n t) 0)

theorem pvOut_before (n t : ℕ) (rev : Bool) :
    Accepts (pvShell n t+pvPrice n) (pvShell n t) (pvOut n t rev) := by sorry

def pvMap (n t : ℕ) (rev : Bool) : BinaryMap (pvShell n t) (pvShell n t) where
  count := pvPrice n
  rows := pvRows n t rev
  out := pvOut n t rev
  pos := Nat.succ_pos _
  safe := concat_safe (firstPair_safe _) (concat_safe (pvScan_safe n t) (pvPatch_safe n t rev))
  ready := pvOut_before n t rev

theorem pvMap_run (P : Pairs n) (x : Bits t) (rev : Bool) :
    ComputesBits (pvMap n t rev) (join (pvInput P x rev) (zeros 1))
      (join (pvInput P x (!rev)) (zeros 1)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Scan TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Direct binary addresses of the counter and tableau scan -/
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

theorem pvDigits_fast (hn : Fast f) : Fast (fun q => digits (f q)) := by sorry

theorem pvData_fast (hn : Fast f) (ht : Fast g) : Fast (fun q => pvData (f q) (g q)) := by sorry

theorem pvShell_fast (hn : Fast f) (ht : Fast g) : Fast (fun q => pvShell (f q) (g q)) := by sorry

theorem pvWire_fast (hn : Fast f) (ht : Fast g) (hi : Fast h) (hj : Fast e) :
    TableBits (fun q => pvWire (f q) (g q) (h q) (e q)) := by sorry

theorem pvCheckPrice_fast (hn : Fast f) :
    Fast (fun q => pvCheckPrice (f q)) := by sorry

theorem pvTickPrice_fast (hn : Fast f) :
    Fast (fun q => pvTickPrice (f q)) := by sorry

theorem pvTickStart_fast (hn : Fast f) (ht : Fast g) (hi : Fast h) :
    Fast (fun q => pvTickStart (f q) (g q) (h q)) := by sorry

theorem pvLive_fast (hn : Fast f) (ht : Fast g) (hi : Fast h) :
    Fast (fun q => pvLive (f q) (g q) (h q)) := by sorry

theorem pvNext_fast (hn : Fast f) (ht : Fast g) (hi : Fast h) :
    Fast (fun q => pvNext (f q) (g q) (h q)) := by sorry

theorem pvHistory_fast (hn : Fast f) (ht : Fast g) (hi : Fast h) :
    TableBits (fun q => pvHistory (f q) (g q) (h q)) := by sorry

theorem pvTickRows_fast (hn : Fast f) (ht : Fast g) (hi : Fast h) :
    TableRows (fun q => pvTickRows (f q) (g q) (h q)) := by sorry

theorem pvScanPrice_fast (hn : Fast f) : Fast (fun q => pvScanPrice (f q)) := by sorry

theorem pvScanRows_fast (hn : Fast f) (ht : Fast g) :
    TableRows (fun q => pvScanRows (f q) (g q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Printing every Boolean row and each output address for either conversion -/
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

theorem pvPatchStart_fast (hn : Fast f) (ht : Fast g) :
    Fast (fun q => pvPatchStart (f q) (g q)) := by sorry

theorem pvPatchAt_fast (hn : Fast f) (ht : Fast g) (hi : Fast h) (hj : Fast e) :
    Fast (fun q => pvPatchAt (f q) (g q) (h q) (e q)) := by sorry

theorem pvDefault_fast (hn : Fast f) (ht : Fast g) (hi : Fast h) (hj : Fast e) (rev : Bool) :
    TableBits (fun q => pvDefault (f q) (g q) rev (h q) (e q)) := by sorry

theorem pvPatchRows_fast (hn : Fast f) (ht : Fast g) (rev : Bool) :
    TableRows (fun q => pvPatchRows (f q) (g q) rev) := by sorry

theorem pvEmit_fast (hn : Fast f) (ht : Fast g) (rev : Bool) :
    BinaryBank (fun q => pvEmit (f q) (g q) rev) := by sorry

theorem pvRows_fast (hn : Fast f) (ht : Fast g) (rev : Bool) :
    TableRows (fun q => pvRows (f q) (g q) rev) := by sorry

theorem pvOut_fast (hn : Fast f) (ht : Fast g) (rev : Bool) :
    TableBits (fun q => pvOut (f q) (g q) rev) := by sorry

theorem pvPrice_fast (hn : Fast f) : Fast (fun q => pvPrice (f q)) := by sorry

theorem pvMap_print (hn : Fast f) (ht : Fast g) (rev : Bool) :
    BinaryPrinted (fun q => pvMap (f q) (g q) rev) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Clean unitary routing for expanded Fourier labels -/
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

def pvRouteWidth (n d : ℕ) :=
  bridgeRoom (pvMap n (digitLength n (d+n)) false) (pvMap n (digitLength n (d+n)) true)

def pvRoute (n d : ℕ) : Circuit (pvRouteWidth n d) :=
  codec (pvMap n (digitLength n (d+n)) false) (pvMap n (digitLength n (d+n)) true)

theorem pvRouteFit (n d : ℕ) : pvSpan n d ≤ pvRouteWidth n d := by sorry

theorem pvRoute_exact (d : ℕ) (P : Pairs n) (x : Bits (digitLength n (d+n))) :
    run (pvRoute n d) (basisPad (pvRouteWidth n d) (pvInput P x false)) =
      basisPad (pvRouteWidth n d) (pvInput P x true) := by sorry

def pvRecord (k : Fin (n+1)) (μ : Sorted k d) (L : FourierLabel k.val) : Bits (pvSpan n d) :=
  join (code k) (join (code (Packed.mk (padKey n d k μ)))
    ((FourierCode.code n).output ⟨Fin.last n,SchurPadLabel.pair (Nat.le_of_lt_succ k.isLt) L⟩))

theorem pvRoute_record (k : Fin (n+1)) (μ : Sorted k d) (L : FourierLabel k.val) :
    run (pvRoute n d) (basisPad (pvRouteWidth n d) (pvLabelFrame k μ L)) =
      basisPad (pvRouteWidth n d) (pvRecord k μ L) := by sorry

theorem pvRouteWidth_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => pvRouteWidth (f q) (g q)) := by sorry

theorem pvRoute_print (hn : Fast f) (hd : Fast g) :
    Uniform parameters (fun q => pvRouteWidth (f q) (g q)) (fun q => pvRoute (f q) (g q)) := by sorry

theorem pvRoute_bound (hn : 0<n) (d : ℕ) :
    pvRouteWidth n d+(pvRoute n d).length ≤ 2000*n*(digits n+bits (d+n)+1) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Image
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact spectral identity for the padded multiset and the two extended tableaux -/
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

def pvAssemble (k : Fin (n+1)) (d : ℕ) : SchurBack.Spectra k.val d →ₗ[ℂ] Space (pvSpan n d) where
  toFun x := ∑ μ : Sorted k d, ∑ L : FourierLabel k.val,
    x μ L.1 L.2.1 L.2.2 • ket (pvRecord k μ L)
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro μ _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun L _ => add_smul _ _ _
  map_smul' z x := by
    rw [RingHom.id_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro μ _
    rw [Finset.smul_sum]
    simp only [Pi.smul_apply,smul_assoc]

def pvColumn (k : Fin (n+1)) (l : SchurLabel n (d+n)) : Space (pvSpan n d) :=
  ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2.1).coeff T : ℂ) •
    ket (join (code k) (decodeSrcBit l T))

theorem pvColumn_eq (k : Fin (n+1)) (l : SchurLabel k.val d) :
    pvColumn k (extend (Nat.le_of_lt_succ k.isLt) l) =
      ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2.1).coeff T : ℂ) •
        ket (pvRecord k (SchurBasis.μ l.2.1) ⟨l.1,T,l.2.2⟩) := by sorry

theorem pvAssemble_column (k : Fin (n+1)) (l : SchurLabel k.val d) :
    pvAssemble k d (CosetJoint.joint l) = pvColumn k (extend (Nat.le_of_lt_succ k.isLt) l) := by sorry

def pvCoreGoal (a : VariableInput n d) : Space (pvSpan n d) :=
  ∑ x : Label n d, amp a x • pvColumn x.1 (padded x)

theorem pvCoreGoal_expansion (a : VariableInput n d) :
    pvCoreGoal a = ∑ k : Fin (n+1), ∑ l : SchurLabel k.val d,
      Canonical.transform (a.val k) l •
        pvColumn k (extend (Nat.le_of_lt_succ k.isLt) l) := by sorry

theorem pvCoreGoal_records (a : VariableInput n d) :
    (∑ k : Fin (n+1), ∑ μ : Sorted k d, ∑ L : FourierLabel k.val,
      CosetJoint.image (a.val k) μ L.1 L.2.1 L.2.2 • ket (pvRecord k μ L)) =
      pvCoreGoal a := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One Fourier call followed by exact expansion to the capacity decoder -/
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

theorem pvRoute_run (a : VariableInput n d) :
    run (pvRoute n d) (ReachPad (pvRouteFit n d) (pvLabels a)) =
      ReachPad (pvRouteFit n d) (pvCoreGoal a) := by sorry

theorem pvRoute_reverse (a : VariableInput n d) :
    run (dagger (pvRoute n d)) (ReachPad (pvRouteFit n d) (pvCoreGoal a)) =
      ReachPad (pvRouteFit n d) (pvLabels a) := by sorry

theorem pvCoreGoal_norm (a : VariableInput n d) : ‖pvCoreGoal a‖ = 1 := by sorry

abbrev pvCoreWidth (n d b : ℕ) := pvMiddleWidth n d b+pvRouteWidth n d

theorem pvCoreFit (n d b : ℕ) : pvSpan n d ≤ pvCoreWidth n d b := by sorry

def pvCore (d : ℕ) (c : Circuit (W n+b)) : Circuit (pvCoreWidth n d b) :=
  widen (Nat.le_add_right ..) (pvMiddle d c) ++ widen (Nat.le_add_left ..) (pvRoute n d)

theorem pvCore_run {c : Circuit (W n+b)}
    (hc : ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ b s) - clean _ b t‖ ≤ δ)
    (hδ : 0 ≤ δ) (a : VariableInput n d) :
    ‖run (pvCore d c) (ReachPad (pvCoreFit n d b) (pvImages a)) -
      ReachPad (pvCoreFit n d b) (pvCoreGoal a)‖ ≤ δ := by sorry

theorem pvCoreWidth_fast (hn : Fast f) (hd : Fast g) (hb : Fast h) :
    Fast (fun q => pvCoreWidth (f q) (g q) (h q)) := by sorry

theorem pvCore_print {c : ∀ q, Circuit (W (f q)+h q)} (hn : Fast f) (hd : Fast g)
    (hb : Fast h) (hc : Uniform parameters (fun q => W (f q)+h q) c) :
    Uniform parameters (fun q => pvCoreWidth (f q) (g q) (h q))
      (fun q => pvCore (g q) (c q)) := by sorry

theorem pvCore_bound (hn : 0<n) (d : ℕ) (c : Circuit (W n+b)) :
    pvCoreWidth n d b+(pvCore d c).length ≤
      (W n+b)+c.length + 2100*n*(digits n+bits (d+n)+1) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Short Ports
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common input convention for permutation and tableau keys. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainShort
open SmallUniform Model Model.Generation Transpose SignSortTrace
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
variable {n m k b d L w t N : ℕ}

open SmallValid (bits)
open GateBounds (Images Pairs)
open FourierCode (pack fields images pairs)
open SignPostKeys (fid)
abbrev Mode := Option Bool
abbrev B (n : ℕ) := bits (n+1)
abbrev D (n : ℕ) := (n*4+1)*B n
def keyLen (n : ℕ) : Mode → ℕ
  | none => B n
  | some _ => B n+B n

def port (n r i : ℕ) := i+B n*r
def recPort (n i r : ℕ) := port n (r+4*i+1)
def live (n : ℕ) : Mode → DataBank
  | none => fun i => recPort n i 0
  | some b => fun i => joinAt (B n) (recPort n i (if b then 3 else 1))
      (recPort n i (if b then 2 else 0))
def dead (n : ℕ) : Mode → DataBank
  | none => fun i => fixedWord (D n) i
  | some _ => fun i => joinAt (B n) (fixedWord (D n) i) (fixedWord (D n) n)

theorem port_ok (n : ℕ) (r : Fin (n*4+1)) :
    Accepts (D n+2) (B n) (port n r) := by sorry

theorem rec_ok (n : ℕ) (i : Fin n) (r : Fin 4) :
    Accepts (D n+2) (B n) (recPort n i r) := by sorry

theorem live_ok (s : Mode) : Available (D n+2) n (keyLen n s) (live n s) := by sorry

theorem dead_ok (s : Mode) : Available (D n+2) n (keyLen n s) (dead n s) := by sorry

variable {v : ℕ → Bool} {u : Fin (n*4+1) → Fin (n+1)}
theorem port_value (h : AtBits v 0 (pack n _ u)) (r : Fin (n*4+1)) :
    Encodes v (B n) (port n r) (u r).val := by sorry

theorem val_lt (i : Fin (n+1)) : i.val < 2^B n := by sorry

theorem lane_bound (n : ℕ) (s : Mode) : lanes n ≤ 2^keyLen n s := by sorry

end FourierSchur.MainShort

end
end

-- Main Short Inputs
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Read the code registers directly. Inactive records get ordered sentinel keys. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainShort
open SmallUniform Model Model.Generation Transpose SignSortTrace
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
variable {n m k b d L w t N : ℕ}

open GateBounds (Images Pairs)
open FourierCode (pack fields images pairs first)
open SignPostKeys (fid keys)
open RoutingCircuit (toBits toBits_val)
variable {v : ℕ → Bool}

structure Issued (v : ℕ → Bool) (n : ℕ) (s : Mode) (l : Fin (n+1))
    (y : Fin n → BitVec (keyLen n s)) : Prop where
  len : Encodes v (B n) (port n 0) l
  active : ∀ i : Fin n, i.val < l.val → Encodes v (keyLen n s) (live n s i) (y i).toNat
  idle : ∀ i : Fin n, ¬i.val < l.val → Encodes v (keyLen n s) (dead n s i) (y i).toNat

theorem input_keys (x : Images n) (h : AtBits v 0 ((FourierCode.code n).input x))
    (hz : FixedPair v (D n)) :
    Issued v n none x.1 (SignSort.slot x) := by sorry

theorem output_keys (x : Pairs n) (b : Bool)
    (h : AtBits v 0 ((FourierCode.code n).output x)) (hz : FixedPair v (D n)) :
    Issued v n (some b) x.1 (keys b x) := by sorry

end FourierSchur.MainShort

end
end

-- Main Short Pick
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Build the keys using one comparator and one selection per live lane. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainShort
open SmallUniform Model Model.Generation Transpose SignSortTrace
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
variable {n m k b d L w t N : ℕ}

def pickFee (n : ℕ) (s : Mode) := (1+7*B n)+4*keyLen n s
def pickStart (n : ℕ) (s : Mode) (i : ℕ) := D n+2+pickFee n s*i
def pickOne (n : ℕ) (s : Mode) (i : ℕ) :=
  let a := pickStart n s i
  concatAt (1+7*B n) (compareRows a (fixedWord (D n) i) (port n 0))
    (moveRows (a+(1+7*B n)) (a+7*B n) (live n s i) (dead n s i))
def pickRows (n : ℕ) (s : Mode) := tile (pickFee n s) (pickOne n s)
def pickBank (n : ℕ) (s : Mode) (i : ℕ) :=
  if i < n then joinAt (keyLen n s) (moved (pickStart n s i+(1+7*B n))) (fixedWord (D n) 0)
  else joinAt (keyLen n s) (fixedWord (D n) i) (fixedWord (D n) 1)
def picked (n : ℕ) (s : Mode) := D n+2+pickFee n s*n

theorem pick_safe (n : ℕ) (s : Mode) :
    Live (D n+2) (pickFee n s*n) (pickRows n s) := by sorry

theorem pick_ready (n : ℕ) (s : Mode) :
    Available (picked n s) (lanes n) (keyLen n s+1) (pickBank n s) := by sorry

variable {s : Mode} {v : ℕ → Bool} {l : Fin (n+1)} {y : Fin n → BitVec (keyLen n s)}

theorem pick_run (hz : FixedPair v (D n)) (hy : Issued v n s l y)
    (hr : Runs (D n+2) (pickFee n s*n) (pickRows n s) v) :
    Contains v (lanes n) (keyLen n s+1) (pickBank n s) (tagged y) := by sorry

end FourierSchur.MainShort

end
end

-- Main Short Pick TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary machine addresses for each selected input and sentinel word. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainShort
open SmallUniform Model Model.Generation Transpose SignSortTrace
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
variable {n m k b d L w t N : ℕ}

variable {l r i j : ℕ → ℕ}

theorem b_fast (hl : Fast l) : Fast (fun q => B (l q)) := by sorry

theorem d_fast (hl : Fast l) : Fast (fun q => D (l q)) := by sorry

theorem key_fast (hl : Fast l) (s : Mode) : Fast (fun q => keyLen (l q) s) := by sorry

theorem port_fast (hl : Fast l) (hr : Fast r) : TableBits (fun q => port (l q) (r q)) := by sorry

theorem rec_fast (hl : Fast l) (hi : Fast i) (z : ℕ) :
    TableBits (fun q => recPort (l q) (i q) z) := by sorry

theorem live_fast (hl : Fast l) (s : Mode) : BinaryBank (fun q => live (l q) s) := by sorry

theorem dead_fast (hl : Fast l) (s : Mode) : BinaryBank (fun q => dead (l q) s) := by sorry

theorem pickFee_fast (hl : Fast l) (s : Mode) : Fast (fun q => pickFee (l q) s) := by sorry

theorem pickStart_fast (hl : Fast l) (s : Mode) (hi : Fast i) :
    Fast (fun q => pickStart (l q) s (i q)) := by sorry

theorem pickBank_fast (hl : Fast l) (s : Mode) :
    BinaryBank (fun q => pickBank (l q) s) := by sorry

theorem pickRows_fast (hl : Fast l) (s : Mode) :
    TableRows (fun q => pickRows (l q) s) := by sorry

end FourierSchur.MainShort

end
end

-- Main Short Map
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two output bits are copies of the physical exchange parity. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainShort
open SmallUniform Model Model.Generation Transpose SignSortTrace
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
variable {n m k b d L w t N : ℕ}

def sortFee (n : ℕ) (s : Mode) := sortSteps n (keyLen n s+1)
def xorAt (n : ℕ) (s : Mode) := picked n s+sortFee n s
def size (n : ℕ) (s : Mode) :=
  2 + (pickFee n s*n + (sortFee n s + (1+4*taps n)))
def phaseRows (n : ℕ) (s : Mode) :=
  concatAt 2 firstPair (concatAt (pickFee n s*n) (pickRows n s)
    (concatAt (sortFee n s) (sortRows (picked n s) n (keyLen n s+1) (pickBank n s))
      (xorRows (xorAt n s) (line (picked n s) n (keyLen n s+1) (D n)))))
def result (n : ℕ) (s : Mode) := xorAt n s+4*taps n

def phaseMap (n : ℕ) (s : Mode) : BinaryMap (D n) 2 where
  count := size n s
  rows := phaseRows n s
  out := fun _ => result n s
  pos := by decide
  safe := concat_safe (firstPair_safe _) (concat_safe (pick_safe n s)
    (concat_safe (sort_safe (pick_ready n s))
      (xor_safe (line_safe (by omega)))))
  ready := by intro i _; simp only [result,xorAt,picked,size]; omega

variable {s : Mode} {v : ℕ → Bool} {l : Fin (n+1)} {y : Fin n → BitVec (keyLen n s)}

theorem result_eq (h : FixedPair v (D n) → Issued v n s l y)
    (hr : Runs (D n) (size n s) (phaseRows n s) v) :
    negbit (v (result n s)) = gridSign n (tagged y) := by sorry

theorem calculates {x : Bits (D n)}
    (h : ∀ v, AtBits v 0 x → FixedPair v (D n) → Issued v n s l y)
    (π : Equiv.Perm (Fin n)) (hs : StrictMono (fun i => (y (π i)).toNat)) :
    ComputesBits (phaseMap n s) x (fun _ => SignSort.parity y) := by sorry

end FourierSchur.MainShort

end
end

-- Main Short Map TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Print the phase oracle and its workspace from the binary size. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainShort
open SmallUniform Model Model.Generation Transpose SignSortTrace
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
variable {n m k b d L w t N : ℕ}

variable {l : ℕ → ℕ}

theorem sortFee_fast (hl : Fast l) (s : Mode) : Fast (fun q => sortFee (l q) s) := by sorry

theorem xorAt_fast (hl : Fast l) (s : Mode) : Fast (fun q => xorAt (l q) s) := by sorry

theorem size_fast (hl : Fast l) (s : Mode) : Fast (fun q => size (l q) s) := by sorry

theorem rows_fast (hl : Fast l) (s : Mode) :
    TableRows (fun q => phaseRows (l q) s) := by sorry

theorem phase_print (hl : Fast l) (s : Mode) :
    BinaryPrinted (fun q => phaseMap (l q) s) := by sorry

theorem uniform_sign (hl : Fast l) (s : Mode) :
    Uniform parameters (fun q => kickRoom (phaseMap (l q) s))
      (fun q => kick (phaseMap (l q) s)) := by sorry

end FourierSchur.MainShort

end
end

-- Main Short Flip
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One spare bit permits an unconditional uniform transposition, including zero width. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainShort
open SmallUniform Model Model.Generation Transpose SignSortTrace
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
variable {n m k b d L w t N : ℕ}

open NandCompiler (ket join zeros left right join_left join_right clean_ket)
open SignPostSwap (flip wire field_at wire_at output_flip flip_twice)
open GateBounds (Pairs)
def exchange (r : ℕ) := if r=0 then 0 else if r%2=1 then r+1 else r-1
def permute (n i : ℕ) :=
  if i < D n then i%B n+B n*exchange (i/B n) else D n

theorem exchange_eq (r : Fin (n*4+1)) :
    exchange r = (SignPostSwap.field n r).val := by sorry

theorem permute_eq (i : Fin (D n)) : permute n i = (wire n i).val := by sorry

def swapMap (n : ℕ) : BinaryMap (D n+1) (D n+1) where
  count := 0
  rows := fun _ => fixedStep false
  out := permute n
  pos := Nat.succ_pos _
  safe := fun i hi => by omega
  ready := by
    intro i _
    by_cases h : i < D n
    · rw [permute_eq (⟨i,h⟩:Fin (D n))]
      exact (wire n ⟨i,h⟩).isLt.trans_le (show D n ≤ D n+1+0 by omega)
    · simp [permute,h]

def enlarged (x : Pairs n) : Bits (D n+1) := join ((FourierCode.code n).output x) (zeros 1)

theorem swap_bits (x : Pairs n) :
    ComputesBits (swapMap n) (enlarged x) (enlarged (flip x)) := by sorry

def flipRoom (n : ℕ) := bridgeRoom (swapMap n) (swapMap n)
def transposeCircuit (n : ℕ) : Circuit (flipRoom n) := codec (swapMap n) (swapMap n)
theorem flip_fit (n : ℕ) : D n ≤ flipRoom n := by sorry

theorem pad_expand (x : Pairs n) {m : ℕ} (h : D n+1 ≤ m) :
    ReachPad h (ket (enlarged x)) =
      ReachPad ((Nat.le_add_right (D n) 1).trans h) (ket ((FourierCode.code n).output x)) := by sorry

theorem flip_run (x : Pairs n) :
    run (transposeCircuit n) (ReachPad (flip_fit n) (ket ((FourierCode.code n).output x))) =
      ReachPad (flip_fit n) (ket ((FourierCode.code n).output (flip x))) := by sorry

variable {l r : ℕ → ℕ}
theorem exchange_fast (hr : Fast r) : Fast (fun q => exchange (r q)) := by sorry

theorem permute_fast (hl : Fast l) : TableBits (fun q => permute (l q)) := by sorry

theorem swap_print (hl : Fast l) :
    BinaryPrinted (fun q => swapMap (l q)) := by sorry

theorem uniform_flip (hl : Fast l) :
    Uniform parameters (fun q => flipRoom (l q)) (fun q => transposeCircuit (l q)) := by sorry

end FourierSchur.MainShort

end
end
