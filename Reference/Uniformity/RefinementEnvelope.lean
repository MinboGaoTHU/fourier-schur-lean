import Reference.Uniformity.PositiveMatrixSign
import Reference.Uniformity.GridOffset
import Reference.Uniformity.PositiveVariableMiddleDecode
import Reference.Uniformity.PositiveElementaryValues
import Reference.SchurTransform.MultisetShuffles
import Reference.Hecke.InitialState
import Reference.ExteriorPowers.MomentEstimates

-- Small Uniform Chronology Refinement Envelope
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform control of every partial product in positive strip refinement -/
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

/-- A zero code denotes an absent cell. Positive codes are translated
contents in the remaining strip. -/
structure StripTape (n : ℕ) (V : ℕ → ℕ) : Prop where
  small : ∀ j<n, V j ≤ 2*n
  unique : ∀ i<n, ∀ j<n, 0<V i → V i=V j → i=j

def rfFactor (x y : ℕ) : ℝ :=
  if x=0 ∨ x=y then 1 else 1+((x:ℝ)-y)⁻¹

def rfUpper (a : ℕ) : ℝ := 1+((a:ℝ)+1)⁻¹

theorem rfFactor_nonneg (x y : ℕ) : 0≤rfFactor x y := by sorry

theorem rfUpper_lower (j : ℕ) : (1:ℝ)≤rfUpper j := by sorry

theorem rfUpper_product (n : ℕ) : ∏ j ∈ Finset.range n, rfUpper j = (n:ℝ)+1 := by sorry

theorem rfFactor_le (x y : ℕ) :
    rfFactor x y ≤ if y<x then rfUpper (x-y-1) else 1 := by sorry

theorem rfFactor_product (hv : StripTape n V) (y : ℕ) (s : Finset ℕ)
    (hs : ∀ j∈s, j<n) : ∏ j ∈ s,rfFactor (V j) y ≤ 2*(n:ℝ)+1 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Lane
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A computable enumeration of the constant, bit and memory lanes -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open CBuildBase (Lane Scalar Power SiteInfo SlotState)
open CBuildLists (Context Half)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
open scoped Classical
variable {n m N w p q k a b t L i j r : ℕ}
variable {l e h f g u z : ℕ → ℕ}
variable {v : ℕ → Bool}

abbrev positiveLanes (L : ℕ) := 3 + 2 * positiveCodes L * positiveDegrees L

theorem positiveLanes_pos (L : ℕ) : 0 < positiveLanes L := by sorry

theorem poCell_lt {a b c d : ℕ} (ha : a<b) (hc : c<d) : b*c+a < d*b := by sorry

def positiveLaneIndex : Lane L → Fin (positiveLanes L)
  | .inl _ => ⟨0,positiveLanes_pos _⟩
  | .inr (.inl c) => ⟨c.toNat+1,by cases c <;> unfold positiveLanes <;> simp <;> omega⟩
  | .inr (.inr (c,s,a)) =>
    ⟨3+(positiveDegrees L*(positiveCodes L*c.toNat+(positiveIndex s).val)+a.val),
      Nat.add_lt_add_left (poCell_lt a.isLt (poCell_lt (positiveIndex s).isLt
        (show c.toNat<2 by cases c <;> decide))) 3⟩

def poDegree (L i : ℕ) : Deg L := ⟨(i-3)%positiveDegrees L,Nat.mod_lt _ (Nat.succ_pos _)⟩
def poSlot (L i : ℕ) : Code L :=
  positiveCode ⟨((i-3)/positiveDegrees L)%positiveCodes L,Nat.mod_lt _ (Nat.succ_pos _)⟩
def poSide (L i : ℕ) := decide ((i-3)/positiveDegrees L/positiveCodes L = 1)
def poBit (i : ℕ) := decide (i=2)

def positiveLane (L i : ℕ) : Lane L :=
  if i=0 then .inl () else if i<3 then .inr (.inl (poBit i))
    else .inr (.inr (poSide L i,poSlot L i,poDegree L i))

theorem poTuple (c : Bool) (s : Code L) (a : Deg L) :
    let j := (positiveLaneIndex (.inr (.inr (c,s,a)))).val
    poSide L j = c ∧ poSlot L j = s ∧ poDegree L j = a := by sorry

theorem positiveLane_left (x : Lane L) : positiveLane L (positiveLaneIndex x).val = x := by sorry

def positiveLaneEnum (L : ℕ) : Fin (positiveLanes L) ≃ Lane L where
  toFun i := positiveLane L i.val
  invFun := positiveLaneIndex
  right_inv := positiveLane_left
  left_inv := by
    have hi : Function.Injective (@positiveLaneIndex L) :=
      Function.LeftInverse.injective (g:=fun i : Fin (positiveLanes L) => positiveLane L i.val) (fun x => positiveLane_left x)
    have hs := (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hi,by rw [CTwoPack.card_lane,Fintype.card_fin];rfl⟩
    intro i
    obtain ⟨x,rfl⟩ := hs.2 i
    exact congrArg positiveLaneIndex (positiveLane_left x)

theorem positiveLane_v (L : ℕ) : ((positiveLaneEnum L).symm CBuildBand.v).val = 0 := by sorry

theorem positiveLane_u (L : ℕ) : ((positiveLaneEnum L).symm (CBuildBand.u false)).val = 1 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Signed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact signed readback of the fixed-point quotient -/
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

def pmSignedFee (p : ℕ) := diffFee (2*p+4)+4*(2*p+4)
def pmSignedWord (n p : ℕ) := moved (n+diffFee (2*p+4))
def pmSigned (n z w p b : ℕ) (X : ℕ → ℕ) :=
  let t := 2*p+4
  let Y := zeroHigh z w X
  concatAt (diffFee t) (diffRows n z t (fun _ => z) Y)
    (moveRows (n+diffFee t) b (diffWord n t) Y)

theorem pmSigned_before (n p : ℕ) :
    Accepts (n+pmSignedFee p) (2*p+4) (pmSignedWord n p) := by sorry

theorem pmSigned_safe (hz : z+2≤n) (hb : b<n) (hx : Accepts n w X) (p : ℕ) :
    Live n (pmSignedFee p) (pmSigned n z w p b X) := by sorry

theorem pmSigned_run {u : Bool} (hz : FixedPair v z) (hb : v b = u) (hx : Stores v X x)
    (hr : Runs n (pmSignedFee p) (pmSigned n z w p b X) v) :
    Stores v (pmSignedWord n p) (CTwoRoundScalar.signed p (u,x)) := by sorry

theorem pmWordWidth_fast (he : Fast e) :
    Fast (fun q => 2*e q+4) := by sorry

theorem pmSignedFee_fast (he : Fast e) : Fast (fun q => pmSignedFee (e q)) := by sorry

theorem pmSignedWord_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => pmSignedWord (l q) (e q)) := by sorry

theorem pmSigned_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) (hu : Fast u)
    (hs : TableBits S) :
    TableRows (fun q => pmSigned (l q) (f q) (e q) (g q) (u q) (S q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A short-word product scan with a uniform absolute error for all active prefixes -/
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

noncomputable def rfAcc (V : ℕ → ℕ) (y b : ℕ) : ℕ → ℕ
  | 0 => 2^b
  | j+1 => ⌊(rfAcc V y b j:ℝ)*rfFactor (V j) y⌋₊

def rfPartial (V : ℕ → ℕ) (y j : ℕ) := ∏ i ∈ Finset.range j,rfFactor (V i) y

theorem rfPartial_nonneg (V : ℕ → ℕ) (y j : ℕ) : 0≤rfPartial V y j := by sorry

theorem rfAcc_upper (V : ℕ → ℕ) (y b j : ℕ) :
    (rfAcc V y b j:ℝ) ≤ (2:ℝ)^b*rfPartial V y j := by sorry

theorem rfAcc_bound (hv : StripTape n V) (y b : ℕ) (hj : j≤n) :
    rfAcc V y b j ≤ 2^b*(2*n+1) := by sorry

def rfDebt (V : ℕ → ℕ) (y b j : ℕ) :=
  (2:ℝ)^b*rfPartial V y j - rfAcc V y b j

theorem rfDebt_step (V : ℕ → ℕ) (y b j : ℕ) :
    rfDebt V y b (j+1) ≤ rfDebt V y b j * rfFactor (V j) y + 1 := by sorry

theorem rfDebt_tail (hv : StripTape n V) (y b : ℕ) (hj : j≤n) :
    rfDebt V y b j * (∏ i ∈ Finset.Ico j n,rfFactor (V i) y) ≤ j*(2*(n:ℝ)+1) := by sorry

theorem rfDebt_le (hv : StripTape n V) (y b : ℕ) :
    rfDebt V y b n ≤ n*(2*(n:ℝ)+1) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Values
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Five exact site blocks using the explicit elementary fixed-point words -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open CBuildBase (Lane Scalar Power SiteInfo SlotState)
open CBuildLists (Context Half)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
open scoped Classical
variable {n m N w p q k a b t L i j r : ℕ}
variable {l e h f g u z : ℕ → ℕ}
variable {v : ℕ → Bool}

namespace PositiveFixed
open CBuildBlocks (one half nextTo)
open ElementaryFixed (ofNatWord)
open CBuildFixed (p)
open CTwoSystem (precision)

def home (L : ℕ) (h : Option Bool) (x : Context L) : Lane L → Lane L → Scalar L
  | .inl _, .inr (.inl c) => if h = none then half L else if h = some c then one L else 0
  | .inr (.inl c), .inl _ => 0 - base L c x
  | .inr (.inl c), .inr (.inl d) => if c = d then one L else 0
  | .inr (.inl c), .inr (.inr (b,s,a)) => 0 - coeff L c b s a x
  | .inr (.inr (b,s,a)), .inl _ =>
    if s = none then 0 - ofNatWord (CBuildFixed.p L) ((x b).1.1.2 a) else 0
  | .inr (.inr t), .inr (.inr t') => if t = t' then one L else 0
  | _, _ => 0

def blocks (L : ℕ) (h : Option Bool) (x : Context L) (k : Fin 3) : Lane L → Lane L → Scalar L :=
  if k = 0 then nextTo L true x else if k = 1 then home L h x else nextTo L false x

def pack (x : Fin m → Context L) : CTwoPack.Output m L :=
  CTwoPack.pack (fun i => blocks L none (x i),fun i => blocks L (some false) (x i),
    fun i => blocks L (some true) (x i))

def single (x : Context L) :=
  pack (m:=1) (fun _ => x) 0

theorem pack_at (x : Fin m → Context L) (i : Fin m) : pack x i = single (x i) := by sorry

def matrix (b : Lane L → Lane L → Scalar L) : CTwoRound.M (Fin (positiveLanes L)) (precision L) :=
  fun i j => CTwoPackFixed.promote (precision L) (b (positiveLaneEnum L i) (positiveLaneEnum L j))

def encoded (x : Context L) :=
  (matrix (home L none x),matrix (home L (some false) x),matrix (home L (some true) x),
   matrix (nextTo L true x),matrix (nextTo L false x))

def reindex (b : CTwoRound.M (Lane L) (precision L)) :
    CTwoRound.M (Fin (positiveLanes L)) (precision L) :=
  fun i j => b (positiveLaneEnum L i) (positiveLaneEnum L j)

theorem encoded_eq (x : Context L) :
    encoded x = (reindex (L:=L) (single x).1,reindex (L:=L) (single x).2.1,
      reindex (L:=L) (single x).2.2.1,reindex (L:=L) (single x).2.2.2.1,
      reindex (L:=L) (single x).2.2.2.2) := by sorry

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Clip
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Clamping the signed quotient to the closed probability interval -/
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

def pmCompareFee (w p : ℕ) := 1+7*(w+p+1)
def pmClipFee (w p : ℕ) := pmCompareFee w p+(4*(p+1)+4*(p+1))
def pmClipWord (n w p : ℕ) := moved (n+pmCompareFee w p+4*(p+1))
def pmClip (n z w p b : ℕ) (X : ℕ → ℕ) :=
  let d := w+p+1
  let a := n+pmCompareFee w p
  concatAt (pmCompareFee w p) (compareRows n (powerWord z p) X)
    (concatAt (4*(p+1))
      (moveRows a (n+7*d) (powerWord z p) (zeroHigh z d X))
      (moveRows (a+4*(p+1)) b (fun _ => z) (moved a)))

theorem pmClip_before (n w p : ℕ) :
    Accepts (n+pmClipFee w p) (p+1) (pmClipWord n w p) := by sorry

theorem pmClip_safe (hz : z+2≤n) (hb : b<n) (hx : Accepts n (w+p+1) X) :
    Live n (pmClipFee w p) (pmClip n z w p b X) := by sorry

theorem pmClip_run {u : Bool} {x : BitVec (w+p+1)}
    (hz : FixedPair v z) (hb : v b = u) (hx : Stores v X x)
    (hr : Runs n (pmClipFee w p) (pmClip n z w p b X) v) :
    Stores v (pmClipWord n w p) (CTwoRoundScalar.clip w p (u,x)) := by sorry

theorem pmCompareFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => pmCompareFee (e q) (g q)) := by sorry

theorem pmClipFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => pmClipFee (e q) (g q)) := by sorry

theorem pmClipWord_fast (hl : Fast l) (he : Fast e) (hg : Fast g) :
    TableBits (fun q => pmClipWord (l q) (e q) (g q)) := by sorry

theorem pmClip_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) (hu : Fast u)
    (hs : TableBits S) :
    TableRows (fun q => pmClip (l q) (f q) (e q) (g q) (u q) (S q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Probability
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Dyadic guard bits for an entire conditional probability -/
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

def rfCount (V : ℕ → ℕ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, if V i=0 then (0:ℕ) else 1

def rfProb (V : ℕ → ℕ) (n y : ℕ) : ℝ :=
  if y=0 then 0 else rfPartial V y n / rfCount V n

def rfNum (V : ℕ → ℕ) (n y b : ℕ) :=
  if y=0 then 0 else rfAcc V y b n

def rfDen (V : ℕ → ℕ) (n b : ℕ) := rfCount V n * 2^b

def rfGuard (a p : ℕ) := 2*p+2*a+2

theorem rfCount_card (V : ℕ → ℕ) (n : ℕ) :
    rfCount V n = ((Finset.range n).filter (fun i => V i≠0)).card := by sorry

theorem rfCount_bound (V : ℕ → ℕ) (n : ℕ) : rfCount V n ≤ n := by sorry

theorem rfProb_nonneg (V : ℕ → ℕ) (n y : ℕ) : 0≤rfProb V n y := by sorry

theorem rfApprox_le (V : ℕ → ℕ) (n y b : ℕ) :
    (rfNum V n y b:ℝ)/rfDen V n b ≤ rfProb V n y := by sorry

theorem rfGuard_bound (hn : n<2^a) (p : ℕ) :
    n*(2*(n:ℝ)+1) / 2^rfGuard a p ≤ ((2:ℝ)^p)⁻¹^2 := by sorry

theorem rfApprox_error (hv : StripTape n V) (hn : n<2^a) (y p : ℕ) :
    rfProb V n y - (rfNum V n y (rfGuard a p):ℝ)/rfDen V n (rfGuard a p) ≤
      ((2:ℝ)^p)⁻¹^2 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary bounds and addresses of the site table -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open CBuildBase (Lane Scalar Power SiteInfo SlotState)
open CBuildLists (Context Half)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
open scoped Classical
variable {n m N w p q k a b t L i j r : ℕ}
variable {l e h f g u z : ℕ → ℕ}
variable {v : ℕ → Bool}
theorem poCodes_fast (hl : Fast l) : Fast (fun q => positiveCodes (l q)) := by sorry

theorem poDegrees_fast (hl : Fast l) : Fast (fun q => positiveDegrees (l q)) := by sorry

theorem poPowerWidth_fast (hl : Fast l) : Fast (fun q => positivePowerWidth (l q)) := by sorry

theorem poSiteWidth_fast (hl : Fast l) : Fast (fun q => positiveSiteWidth (l q)) := by sorry

theorem poSlotWidth_fast (hl : Fast l) : Fast (fun q => positiveSlotWidth (l q)) := by sorry

theorem poStateWidth_fast (hl : Fast l) : Fast (fun q => positiveStateWidth (l q)) := by sorry

theorem poRouteWidth_fast (hl : Fast l) : Fast (fun q => positiveRouteWidth (l q)) := by sorry

theorem poHalfWidth_fast (hl : Fast l) : Fast (fun q => positiveHalfWidth (l q)) := by sorry

theorem poContextWidth_fast (hl : Fast l) : Fast (fun q => positiveContextWidth (l q)) := by sorry

theorem positiveLanes_fast (hl : Fast l) : Fast (fun q => positiveLanes (l q)) := by sorry

theorem poScale_fast (hl : Fast l) : Fast (fun q => CBuildFixed.p (l q)) := by sorry

theorem poWidth_fast (hl : Fast l) : Fast (fun q => CBuildFixed.w (l q)) := by sorry

theorem poPrecision_fast (hl : Fast l) : Fast (fun q => CTwoSystem.precision (l q)) := by sorry

variable {i' : ℕ → ℕ}

theorem poOutputWidth_fast (hl : Fast l) :
    Fast (fun q => 2*CTwoSystem.precision (l q)+4) := by sorry

theorem poBit_fast (hi : Fast i') : Fast (fun q => poBit (i' q)) := by sorry

theorem poDegree_fast (hl : Fast l) (hi : Fast i') :
    Fast (fun q => (poDegree (l q) (i' q)).val) := by sorry

theorem poSide_fast (hl : Fast l) (hi : Fast i') :
    Fast (fun q => poSide (l q) (i' q)) := by sorry

theorem poSlot_fast (hl : Fast l) (hi : Fast i') :
    Fast (fun q => (positiveIndex (poSlot (l q) (i' q))).val) := by sorry

theorem positiveLane_v_fast (l : ℕ → ℕ) :
    Fast (fun q => ((positiveLaneEnum (l q)).symm CBuildBand.v).val) := by sorry

theorem positiveLane_u_fast (l : ℕ → ℕ) :
    Fast (fun q => ((positiveLaneEnum (l q)).symm (CBuildBand.u false)).val) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Convert
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Both output types of the matrix kernel -/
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

def pmRatioFee (w p : ℕ) := pmDivFee w p + pmSignedFee p
def pmRatioWord (n w p : ℕ) := pmSignedWord (n+pmDivFee w p) p
def pmRatio (n z w p : ℕ) (X Y : ℕ → ℕ) :=
  concatAt (pmDivFee w p) (pmDiv n z w p X Y)
    (pmSigned (n+pmDivFee w p) z (w+p+1) p (pmSignBit n w) (pmDivWord n z w p))

theorem pmRatio_before (n w p : ℕ) :
    Accepts (n+pmRatioFee w p) (2*p+4) (pmRatioWord n w p) := by sorry

theorem pmRatio_safe (hw : 0<w) (hz : z+2≤n) (hx : Accepts n w X) (hy : Accepts n w Y) (p : ℕ) :
    Live n (pmRatioFee w p) (pmRatio n z w p X Y) := by sorry

theorem pmRatio_run (hw : 0<w) (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (hr : Runs n (pmRatioFee w p) (pmRatio n z w p X Y) v) :
    Stores v (pmRatioWord n w p) (CTwoRoundScalar.signed p (ElementaryRatio.division p (x,y))) := by sorry

theorem pmRatioFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => pmRatioFee (e q) (g q)) := by sorry

theorem pmRatioWord_fast (hl : Fast l) (he : Fast e) (hg : Fast g) :
    TableBits (fun q => pmRatioWord (l q) (e q) (g q)) := by sorry

theorem pmRatio_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => pmRatio (l q) (f q) (e q) (g q) (S q) (T q)) := by sorry

def pmFinalFee (w p : ℕ) := pmDivFee w p + pmClipFee w p
def pmFinalWord (n w p : ℕ) := pmClipWord (n+pmDivFee w p) w p
def pmFinal (n z w p : ℕ) (X Y : ℕ → ℕ) :=
  concatAt (pmDivFee w p) (pmDiv n z w p X Y)
    (pmClip (n+pmDivFee w p) z w p (pmSignBit n w) (pmDivWord n z w p))

theorem pmFinal_before (n w p : ℕ) :
    Accepts (n+pmFinalFee w p) (p+1) (pmFinalWord n w p) := by sorry

theorem pmFinal_safe (hw : 0<w) (hz : z+2≤n) (hx : Accepts n w X) (hy : Accepts n w Y) (p : ℕ) :
    Live n (pmFinalFee w p) (pmFinal n z w p X Y) := by sorry

theorem pmFinal_run (hw : 0<w) (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (hr : Runs n (pmFinalFee w p) (pmFinal n z w p X Y) v) :
    Stores v (pmFinalWord n w p) (CTwoRoundScalar.clip w p (ElementaryRatio.division p (x,y))) := by sorry

theorem pmFinalFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => pmFinalFee (e q) (g q)) := by sorry

theorem pmFinalWord_fast (hl : Fast l) (he : Fast e) (hg : Fast g) :
    TableBits (fun q => pmFinalWord (l q) (e q) (g q)) := by sorry

theorem pmFinal_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => pmFinal (l q) (f q) (e q) (g q) (S q) (T q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Amplitude
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Pointwise error for the positive square-root sampling law -/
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

/-- The column selected by a retained strip, padded to a power of two. -/
structure StripColumn (n a : ℕ) (V : ℕ → ℕ) : Prop extends StripTape n V where
  fits : n < 2^a
  outside : ∀ j, n≤j → V j=0
  total : ∑ i : Fin (2^a), rfProb V n (V i.val) = 1

def rfAmp (V : ℕ → ℕ) (n j : ℕ) := Real.sqrt (rfProb V n (V j))
def rfMean (V : ℕ → ℕ) (n a p j : ℕ) := radicalAverage
  (rfNum V n (V j) (rfGuard a p)) (rfDen V n (rfGuard a p)) (2^p)

theorem StripColumn.unit (hv : StripColumn n a V) :
    ∑ i : Fin (2^a), (rfAmp V n i.val)^2 = 1 := by sorry

theorem StripColumn.prob_le (hv : StripColumn n a V) (j : Fin (2^a)) :
    rfProb V n (V j.val) ≤ 1 := by sorry

theorem StripColumn.amp_bound (hv : StripColumn n a V) (j : Fin (2^a)) :
    |rfAmp V n j.val| ≤ 1 := by sorry

theorem rfRoot_error {x y e : ℝ} (hx : 0≤x) (hy : x≤y) (he : 0≤e) (h : y-x≤e^2) :
    |Real.sqrt x - Real.sqrt y| ≤ e := by sorry

theorem StripColumn.mean_error (hv : StripColumn n a V) (p : ℕ) (j : Fin (2^a)) :
    |rfMean V n a p j.val - rfAmp V n j.val| ≤ 2*((2:ℝ)^p)⁻¹ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Cases
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform generation through static address choices -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open CBuildBase (Lane Scalar Power SiteInfo SlotState)
open CBuildLists (Context Half)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
open scoped Classical
variable {n m N w p q k a b t L i j r : ℕ}
variable {l e h f g u z : ℕ → ℕ}
variable {v : ℕ → Bool}

variable {F G : ∀ q, BinaryMap (f q) (g q)}
variable {p' : ℕ → Prop} [DecidablePred p']

theorem poChoose (h : Fast (fun q => decide (p' q))) (hf : BinaryPrinted F)
    (hg : BinaryPrinted G) :
    BinaryPrinted (fun q => if p' q then F q else G q) := by sorry

theorem poDecide (hp : Fast (fun q => decide (p' q))) {q' : ℕ → Prop} [DecidablePred q']
    (he : ∀ q, q' q ↔ p' q) : Fast (fun q => decide (q' q)) := by sorry

theorem poAnd (hp : Fast (fun q => decide (p' q))) {q' : ℕ → Prop} [DecidablePred q']
    (hq : Fast (fun q => decide (q' q))) : Fast (fun q => decide (p' q ∧ q' q)) := by sorry

theorem poBool_true {c : ℕ → Bool} (hc : Fast c) :
    Fast (fun q => decide (c q = true)) := by sorry

theorem poBool_false {c : ℕ → Bool} (hc : Fast c) :
    Fast (fun q => decide (c q = false)) := by sorry

theorem poBool_eq {c b : ℕ → Bool} (hc : Fast c) (hb : Fast b) :
    Fast (fun q => decide (c q = b q)) := by sorry

theorem poSlot_eq {s t : ∀ q, Code (l q)}
    (hs : Fast (fun q => (positiveIndex (s q)).val))
    (ht : Fast (fun q => (positiveIndex (t q)).val)) :
    Fast (fun q => decide (s q=t q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Precision
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Precision parameters, signed power-of-two rescaling and the numerator identity -/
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

open CTwoRound (wide)
open CTwoRoundWords (size scale State num term)
abbrev pmP (r w : ℕ) := CTwoRoundWords.bits (Fin r) w
abbrev pmV (r w : ℕ) := size (Fin r) w

theorem pmP_pos (r w : ℕ) : 0<pmP r w := by sorry

theorem pmV_pos (r w : ℕ) : 0<pmV r w := by sorry

theorem pmWide_pos (w : ℕ) : 0<wide w := by sorry

theorem pmWide_fast (he : Fast e) : Fast (fun q => wide (e q)) := by sorry

theorem pmP_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmP (f q) (e q)) := by sorry

theorem pmV_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmV (f q) (e q)) := by sorry

def pmShift (z w k : ℕ) (X : ℕ → ℕ) := shifted z k (signHigh w X)

theorem pmShift_safe (hw : 0<w) (hz : z<n) (hx : Accepts n w X) (k p : ℕ) :
    Accepts n p (pmShift z w k X) := by sorry

theorem pmShift_run (hw : 0<w) (hz : FixedPair v z) (hx : Stores v X x) (k p : ℕ) :
    Stores v (pmShift z w k X) (scale p (2^k) x) := by sorry

theorem pmShift_fast (hf : Fast f) (he : Fast e) (hg : Fast g) (hs : TableBits S) :
    TableBits (fun q => pmShift (f q) (e q) (g q) (S q)) := by sorry

theorem pmNum_eq (Q : State (Fin r) w) (i j : Fin r) :
    num i j Q = CTwoDet.encode (pmV r w)
      ((CTwoDet.decode Q.1.2.2.1 * CTwoDet.decode Q.2.1) * CTwoDet.decode Q.1.2.2.2) i j := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Tape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A fixed row-major tape for each remaining horizontal strip -/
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

open SchurCode (rowMajor)
variable {μ : Shape n} {G : SSYT μ d} {T U : SYT μ} {l : Fin n}
  {A : Finset (Cell μ)}

def rfIndex (c : Cell μ) := ((rowMajor μ).symm c).val

theorem rfIndex_injective : Function.Injective (rfIndex (μ:=μ)) := by sorry

theorem rfIndex_lt (c : Cell μ) : rfIndex c < n := by sorry

def rfCode (c : Cell μ) := (content c+n).toNat

theorem rfCode_positive (c : Cell μ) : 0<rfCode c := by sorry

theorem rfCode_small (c : Cell μ) : rfCode c ≤ 2*n := by sorry

theorem rfCode_real (c : Cell μ) : (rfCode c:ℝ) = (content c:ℝ)+n := by sorry

def rfTape (A : Finset (Cell μ)) (j : ℕ) :=
  if h : j<n then
    let c := rowMajor μ ⟨j,h⟩
    if c∈A then rfCode c else 0
  else 0

theorem rfTape_at (A : Finset (Cell μ)) (c : Cell μ) :
    rfTape A (rfIndex c) = if c∈A then rfCode c else 0 := by sorry

theorem rfTape_apply {c : Cell μ} (hc : c∈A) : rfTape A (rfIndex c)=rfCode c := by sorry

theorem rfTape_nonzero (A : Finset (Cell μ)) (j : ℕ) :
    rfTape A j ≠ 0 ↔ j ∈ A.image rfIndex := by sorry

theorem rfTape_count (A : Finset (Cell μ)) : rfCount (rfTape A) n = A.card := by sorry

def rfSeparated (A : Finset (Cell μ)) :=
  Set.InjOn (fun c => (content c:ℝ)) (A : Set (Cell μ))

theorem rfTape_valid (ha : rfSeparated A) : StripTape n (rfTape A) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Wire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Fixed flags, signed subtraction and exact precision promotion -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open CBuildBase (Lane Scalar Power SiteInfo SlotState)
open CBuildLists (Context Half)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
open scoped Classical
variable {n m N w p q k a b t L i j r : ℕ}
variable {l e h f g u z : ℕ → ℕ}
variable {v : ℕ → Bool}

variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ}

def poWire (hm : 0<m) (hx : Accepts (n+2) m X) : BinaryMap n m :=
  ⟨2,firstPair,X,hm,firstPair_safe _,hx⟩

theorem poWire_run (hm : 0<m) (hx : Accepts (n+2) m X) {x : Bits n} {y : BitVec m}
    (h : ∀ v, AtBits v 0 x → FixedPair v n → Stores v X y) :
    ComputesBits (poWire hm hx) x (code y) := by sorry

theorem poWire_print (hm : ∀ q, 0<g q) (hx : ∀ q, Accepts (f q+2) (g q) (T q))
    (ht : TableBits (fun q : ℕ => T q.unpair.1)) : BinaryPrinted (fun q => poWire (hm q) (hx q)) := by sorry

def poNeg (hw : 0<w) : BinaryMap w w where
  count := 2+wordOpFee .diff w
  rows := concatAt 2 firstPair (wordOpRows .diff (w+2) w w (fun _ => w) id)
  out := wordOpPort .diff (w+2) w w
  pos := hw
  safe := concat_safe (firstPair_safe _) (wordOp_safe .diff hw le_rfl
    (fun _ _ => by omega) ((seq_safe _).weaken (Nat.le_add_right _ _)))
  ready := by
    rw [← Nat.add_assoc]
    exact wordOp_before .diff w le_rfl

theorem poNeg_run (hw : 0<w) (x : BitVec w) :
    ComputesBits (poNeg hw) (code x) (code (0-x)) := by sorry

theorem poNeg_print (hw : Fast g) (h : ∀ q, 0<g q) :
    BinaryPrinted (fun q => poNeg (h q)) := by sorry

def poPromote (L : ℕ) : BinaryMap (CBuildFixed.w L) (2*CTwoSystem.precision L+4) :=
  poWire (by omega)
    (shifted_safe (z:=CBuildFixed.w L) (by omega)
      (signHigh_safe (show 0<CBuildFixed.w L by unfold CBuildFixed.w;omega)
        ((seq_safe _).weaken (Nat.le_add_right _ _)) _)
      (CTwoSystem.precision L-CBuildFixed.p L))

theorem poPromote_run (x : Scalar L) :
    ComputesBits (poPromote L) (code x) (code (CTwoPackFixed.promote (CTwoSystem.precision L) x)) := by sorry

theorem poPromote_print (hl : Fast l) : BinaryPrinted (fun q => poPromote (l q)) := by sorry

end FourierSchur.SmallUniform

end
end
