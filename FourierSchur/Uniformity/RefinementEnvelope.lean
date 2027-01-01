import FourierSchur.Uniformity.PositiveMatrixSign
import FourierSchur.Uniformity.GridOffset
import FourierSchur.Uniformity.PositiveVariableMiddleDecode
import FourierSchur.Uniformity.PositiveElementaryValues
import FourierSchur.SchurTransform.MultisetShuffles
import FourierSchur.Hecke.InitialState
import FourierSchur.ExteriorPowers.MomentEstimates

-- Small Uniform Chronology Refinement Envelope
section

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

theorem rfFactor_nonneg (x y : ℕ) : 0≤rfFactor x y := by
  rw [rfFactor]
  split
  · exact zero_le_one
  next hn =>
    rcases lt_or_gt_of_ne (not_or.mp hn).2 with h|h
    · have hp : (x:ℝ)+1≤y := by exact_mod_cast h
      rw [← neg_sub (y:ℝ) x, inv_neg, ← sub_eq_add_neg, sub_nonneg]
      exact inv_le_one_of_one_le₀ (by linarith)
    · have hp : (y:ℝ)<x := by exact_mod_cast h
      exact add_nonneg zero_le_one (inv_nonneg.mpr (sub_nonneg.mpr hp.le))

theorem rfUpper_lower (j : ℕ) : (1:ℝ)≤rfUpper j :=
  le_add_of_nonneg_right (by positivity)

theorem rfUpper_product (n : ℕ) : ∏ j ∈ Finset.range n, rfUpper j = (n:ℝ)+1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,ih,rfUpper,mul_add,mul_one,
      mul_inv_cancel₀ (by positivity),Nat.cast_succ]

theorem rfFactor_le (x y : ℕ) :
    rfFactor x y ≤ if y<x then rfUpper (x-y-1) else 1 := by
  by_cases h : y<x
  · rw [if_pos h,rfFactor,if_neg (by omega),rfUpper]
    have he : ((x-y-1:ℕ):ℝ)+1=(x:ℝ)-y := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
      ring
    rw [he]
  rw [if_neg h,rfFactor]
  split
  · exact le_rfl
  exact add_le_of_nonpos_right (inv_nonpos.mpr (sub_nonpos.mpr (by exact_mod_cast le_of_not_gt h)))

theorem rfFactor_product (hv : StripTape n V) (y : ℕ) (s : Finset ℕ)
    (hs : ∀ j∈s, j<n) : ∏ j ∈ s,rfFactor (V j) y ≤ 2*(n:ℝ)+1 := by
  have hu := Finset.prod_le_prod (s:=s) (fun j _ => rfFactor_nonneg (V j) y)
    (fun j _ => rfFactor_le (V j) y)
  apply hu.trans
  rw [← Finset.prod_filter]
  let T := s.filter (fun j => y<V j)
  let f := fun j => V j-y-1
  have hi : Set.InjOn f T := by
    intro j hj k hk he
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hj
    obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp hk
    unfold f at he
    exact hv.unique j (hs j h₁) k (hs k h₃) (by omega) (by omega)
  have ht : T.image f ⊆ Finset.range (2*n) := by
    intro r hr
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hj
    have := hv.small j (hs j h₁)
    rw [Finset.mem_range]
    unfold f
    omega
  change (∏ j ∈ T,rfUpper (f j)) ≤ _
  rw [← Finset.prod_image hi]
  apply (Finset.prod_le_prod_of_subset_of_one_le ht
    (fun _ _ => zero_le_one.trans (rfUpper_lower _)) (fun _ _ _ => rfUpper_lower _)).trans_eq
  rw [rfUpper_product,Nat.cast_mul,Nat.cast_ofNat]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Lane
section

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

theorem positiveLanes_pos (L : ℕ) : 0 < positiveLanes L := by unfold positiveLanes;omega

theorem poCell_lt {a b c d : ℕ} (ha : a<b) (hc : c<d) : b*c+a < d*b := by
  have h := Nat.mul_le_mul_left b (show c+1≤d from hc)
  rw [Nat.mul_succ,Nat.mul_comm b d] at h
  omega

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
    poSide L j = c ∧ poSlot L j = s ∧ poDegree L j = a := by
  have h : 0<positiveCodes L := Nat.succ_pos _
  have hd : 0<positiveDegrees L := Nat.succ_pos _
  have ha : a.val < positiveDegrees L := a.isLt
  have he : ((positiveLaneIndex (.inr (.inr (c,s,a)))).val-3)/positiveDegrees L =
      positiveCodes L*c.toNat+(positiveIndex s).val := by
    simp only [positiveLaneIndex,Nat.add_sub_cancel_left,Nat.mul_add_div hd,Nat.div_eq_of_lt ha,
      Nat.add_zero]
  dsimp only
  refine ⟨?_,?_,Fin.ext ?_⟩
  · unfold poSide
    rw [he,Nat.mul_add_div h,Nat.div_eq_of_lt (positiveIndex s).isLt,Nat.add_zero]
    cases c <;> rfl
  · apply (positiveEnum L).symm.injective
    change positiveIndex (positiveCode _) = positiveIndex s
    rw [positiveIndex_code]
    apply Fin.ext
    simp only [he,Nat.mul_add_mod,Nat.mod_eq_of_lt (positiveIndex s).isLt]
  · simp only [poDegree,positiveLaneIndex,Nat.add_sub_cancel_left,Nat.mul_add_mod,
      Nat.mod_eq_of_lt ha]

theorem positiveLane_left (x : Lane L) : positiveLane L (positiveLaneIndex x).val = x := by
  rcases x with _|c|⟨b,s,a⟩
  · rfl
  · cases c <;> rfl
  have h₁ : 3≤(positiveLaneIndex (.inr (.inr (b,s,a)))).val := Nat.le_add_right _ _
  obtain ⟨hb,hs,ha⟩ := poTuple b s a
  rw [positiveLane,if_neg (by omega),if_neg (by omega),hb,hs,ha]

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

theorem positiveLane_v (L : ℕ) : ((positiveLaneEnum L).symm CBuildBand.v).val = 0 := rfl
theorem positiveLane_u (L : ℕ) : ((positiveLaneEnum L).symm (CBuildBand.u false)).val = 1 := rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Signed
section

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
    Accepts (n+pmSignedFee p) (2*p+4) (pmSignedWord n p) := by
  rw [pmSignedFee,← Nat.add_assoc]
  exact moved_before _ _

theorem pmSigned_safe (hz : z+2≤n) (hb : b<n) (hx : Accepts n w X) (p : ℕ) :
    Live n (pmSignedFee p) (pmSigned n z w p b X) := by
  have ht : z<n := by omega
  have hu := zeroHigh_safe ht hx (2*p+4)
  exact concat_safe (diff_safe hz (fun _ _ => ht) hu)
    (move_safe (diff_before _ _) (hu.weaken (Nat.le_add_right ..)) (hb.trans_le (Nat.le_add_right ..)))

theorem pmSigned_run {u : Bool} (hz : FixedPair v z) (hb : v b = u) (hx : Stores v X x)
    (hr : Runs n (pmSignedFee p) (pmSigned n z w p b X) v) :
    Stores v (pmSignedWord n p) (CTwoRoundScalar.signed p (u,x)) := by
  obtain ⟨ha,hh⟩ := concat_run hr
  have ht := zeroHigh_stores hz hx (2*p+4)
  have hu := move_stores hh (diff_run hz (zero_stores hz _) ht ha) ht
  rw [hb] at hu
  exact hu

theorem pmWordWidth_fast (he : Fast e) :
    Fast (fun q => 2*e q+4) := nplus (nprod (fast_const 2) he) (fast_const 4)

theorem pmSignedFee_fast (he : Fast e) : Fast (fun q => pmSignedFee (e q)) :=
  nplus (diffFee_fast (pmWordWidth_fast he)) (nprod (fast_const 4) (pmWordWidth_fast he))

theorem pmSignedWord_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => pmSignedWord (l q) (e q)) :=
  fun {_} hi => moved_fast (nplus hl (diffFee_fast (pmWordWidth_fast he))) hi

theorem pmSigned_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) (hu : Fast u)
    (hs : TableBits S) :
    TableRows (fun q => pmSigned (l q) (f q) (e q) (g q) (u q) (S q)) := by
  intro i hi
  have hw := pmWordWidth_fast hg
  have hd := diffFee_fast hw
  exact concat_fast hd (diffRows_fast hl hf hw (fun {_} _ => hf) (zeroHigh_fast hf he hs))
    (move_fast (nplus hl hd) hu (diffWord_fast hl hw) (zeroHigh_fast hf he hs)) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Product
section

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

theorem rfPartial_nonneg (V : ℕ → ℕ) (y j : ℕ) : 0≤rfPartial V y j :=
  Finset.prod_nonneg (fun _ _ => rfFactor_nonneg _ _)

theorem rfAcc_upper (V : ℕ → ℕ) (y b j : ℕ) :
    (rfAcc V y b j:ℝ) ≤ (2:ℝ)^b*rfPartial V y j := by
  induction j with
  | zero => simp [rfAcc,rfPartial]
  | succ j ih =>
    rw [rfAcc,rfPartial,Finset.prod_range_succ,← mul_assoc]
    have hp := rfFactor_nonneg (V j) y
    exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right ih hp)

theorem rfAcc_bound (hv : StripTape n V) (y b : ℕ) (hj : j≤n) :
    rfAcc V y b j ≤ 2^b*(2*n+1) := by
  have he := rfFactor_product hv y (Finset.range j) (fun r h => (Finset.mem_range.mp h).trans_le hj)
  have ht := (rfAcc_upper V y b j).trans (mul_le_mul_of_nonneg_left he (by positivity))
  exact_mod_cast ht

def rfDebt (V : ℕ → ℕ) (y b j : ℕ) :=
  (2:ℝ)^b*rfPartial V y j - rfAcc V y b j

theorem rfDebt_step (V : ℕ → ℕ) (y b j : ℕ) :
    rfDebt V y b (j+1) ≤ rfDebt V y b j * rfFactor (V j) y + 1 := by
  simp only [rfDebt,rfPartial,Finset.prod_range_succ,rfAcc]
  linarith only [Nat.lt_floor_add_one ((rfAcc V y b j:ℝ)*rfFactor (V j) y)]

theorem rfDebt_tail (hv : StripTape n V) (y b : ℕ) (hj : j≤n) :
    rfDebt V y b j * (∏ i ∈ Finset.Ico j n,rfFactor (V i) y) ≤ j*(2*(n:ℝ)+1) := by
  induction j with
  | zero => simp [rfDebt,rfPartial,rfAcc]
  | succ j ih =>
    let f := fun i => rfFactor (V i) y
    have hp : 0≤∏ i ∈ Finset.Ico (j+1) n, f i := Finset.prod_nonneg (fun _ _ => rfFactor_nonneg _ _)
    have hh := rfFactor_product hv y (Finset.Ico (j+1) n)
      (fun i h => (Finset.mem_Ico.mp h).2)
    apply (mul_le_mul_of_nonneg_right (rfDebt_step V y b j) hp).trans
    have h₀ : f j * (∏ i ∈ Finset.Ico (j+1) n, f i) = ∏ i ∈ Finset.Ico j n,f i := by
      have he : Finset.Ico j j.succ = {j} := by ext i;simp
      simpa only [he,Finset.prod_singleton] using
        Finset.prod_Ico_consecutive f (Nat.le_succ j) hj
    unfold f at *
    rw [add_mul,one_mul,mul_assoc,h₀,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih (by omega)) hh

theorem rfDebt_le (hv : StripTape n V) (y b : ℕ) :
    rfDebt V y b n ≤ n*(2*(n:ℝ)+1) := by
  simpa using rfDebt_tail hv y b (Nat.le_refl n)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Values
section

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

theorem pack_at (x : Fin m → Context L) (i : Fin m) : pack x i = single (x i) := rfl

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
      reindex (L:=L) (single x).2.2.2.2) := rfl

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Clip
section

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
    Accepts (n+pmClipFee w p) (p+1) (pmClipWord n w p) := by
  rw [pmClipFee,← Nat.add_assoc,← Nat.add_assoc]
  exact moved_before _ _

theorem pmClip_safe (hz : z+2≤n) (hb : b<n) (hx : Accepts n (w+p+1) X) :
    Live n (pmClipFee w p) (pmClip n z w p b X) := by
  have ht : z<n := by omega
  have ha := Nat.le_add_right n (pmCompareFee w p)
  have hu := ha.trans (Nat.le_add_right _ (4*(p+1)))
  exact concat_safe (compare_safe (power_safe hz _ _) hx)
    (concat_safe (move_safe (power_safe (hz.trans ha) _ _)
      ((zeroHigh_safe ht hx _).weaken ha) (by unfold pmCompareFee;omega))
      (move_safe (fun _ _ => ht.trans_le hu) (moved_before _ _) (hb.trans_le hu)))

theorem pmClip_run {u : Bool} {x : BitVec (w+p+1)}
    (hz : FixedPair v z) (hb : v b = u) (hx : Stores v X x)
    (hr : Runs n (pmClipFee w p) (pmClip n z w p b X) v) :
    Stores v (pmClipWord n w p) (CTwoRoundScalar.clip w p (u,x)) := by
  obtain ⟨ha,hh⟩ := concat_run hr
  obtain ⟨hc,he⟩ := concat_run hh
  have hp := stores_nat.mp (power_stores hz p (w+p+1))
  have ht := CTwoRoundScalar.pow_fits w p
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ht] at hp
  have hf := compare_result ha hp (stores_nat.mp hx) ht x.isLt
  have hu := move_stores hc (power_stores hz p (p+1)) (zeroHigh_stores hz hx (p+1))
  simp only [hf,decide_eq_true_eq] at hu
  have hv := move_stores he (zero_stores hz _) hu
  rw [hb] at hv
  exact hv

theorem pmCompareFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => pmCompareFee (e q) (g q)) :=
  nplus (fast_const 1) (nprod (fast_const 7) (nplus (nplus he hg) (fast_const 1)))

theorem pmClipFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => pmClipFee (e q) (g q)) := by
  have ha := nprod (fast_const 4) (nplus hg (fast_const 1))
  exact nplus (pmCompareFee_fast he hg) (nplus ha ha)

theorem pmClipWord_fast (hl : Fast l) (he : Fast e) (hg : Fast g) :
    TableBits (fun q => pmClipWord (l q) (e q) (g q)) :=
  fun {_} hi => moved_fast (nplus (nplus hl (pmCompareFee_fast he hg))
    (nprod (fast_const 4) (nplus hg (fast_const 1)))) hi

theorem pmClip_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) (hu : Fast u)
    (hs : TableBits S) :
    TableRows (fun q => pmClip (l q) (f q) (e q) (g q) (u q) (S q)) := by
  intro i hi
  have hw := nplus (nplus he hg) (fast_const 1)
  have hd := pmCompareFee_fast he hg
  have ha := nplus hl hd
  have hb := nprod (fast_const 4) (nplus hg (fast_const 1))
  exact concat_fast hd (compare_fast hl (powerWord_fast hf hg) hs)
    (concat_fast hb
      (move_fast ha (nplus hl (nprod (fast_const 7) hw)) (powerWord_fast hf hg)
        (zeroHigh_fast hf hw hs))
      (move_fast (nplus ha hb) hu (fun {_} _ => hf) (fun {_} ht => moved_fast ha ht))) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Probability
section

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
    rfCount V n = ((Finset.range n).filter (fun i => V i≠0)).card := by
  simp [rfCount,Finset.card_filter]

theorem rfCount_bound (V : ℕ → ℕ) (n : ℕ) : rfCount V n ≤ n :=
  (rfCount_card V n).trans_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))

theorem rfProb_nonneg (V : ℕ → ℕ) (n y : ℕ) : 0≤rfProb V n y := by
  rw [rfProb]
  split
  · exact le_rfl
  exact div_nonneg (rfPartial_nonneg _ _ _) (Nat.cast_nonneg _)

theorem rfApprox_le (V : ℕ → ℕ) (n y b : ℕ) :
    (rfNum V n y b:ℝ)/rfDen V n b ≤ rfProb V n y := by
  rw [rfNum,rfDen,rfProb]
  split
  · simp
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm,← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀' (by positivity)).mpr (rfAcc_upper V y b n))
    (by positivity)

theorem rfGuard_bound (hn : n<2^a) (p : ℕ) :
    n*(2*(n:ℝ)+1) / 2^rfGuard a p ≤ ((2:ℝ)^p)⁻¹^2 := by
  have ht : (n:ℝ)+1≤2^a := by exact_mod_cast hn
  have ha : n*(2*(n:ℝ)+1) ≤ (2^a)^2*2^2 := by nlinarith
  rw [rfGuard,Nat.mul_comm 2 p,Nat.mul_comm 2 a,pow_add,pow_add,pow_mul,pow_mul,
    div_le_iff₀ (by positivity),inv_pow, mul_assoc]
  rwa [← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

theorem rfApprox_error (hv : StripTape n V) (hn : n<2^a) (y p : ℕ) :
    rfProb V n y - (rfNum V n y (rfGuard a p):ℝ)/rfDen V n (rfGuard a p) ≤
      ((2:ℝ)^p)⁻¹^2 := by
  let b := rfGuard a p
  rw [rfProb,rfNum,rfDen]
  split
  · simp
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm,← div_div,← sub_div]
  by_cases hc : rfCount V n=0
  · rw [hc,Nat.cast_zero,div_zero]
    positivity
  have hh : (1:ℝ)≤rfCount V n := by exact_mod_cast Nat.pos_of_ne_zero hc
  have hA : (rfAcc V y b n:ℝ)/(2:ℝ)^b ≤ rfPartial V y n :=
    (div_le_iff₀' (by positivity)).mpr (rfAcc_upper V y b n)
  apply (div_le_self (sub_nonneg.mpr hA) hh).trans
  apply le_trans _ (rfGuard_bound hn p)
  apply le_trans _ (div_le_div_of_nonneg_right (rfDebt_le hv y b) (by positivity :
    (0:ℝ) ≤ 2^b))
  rw [rfDebt,sub_div,mul_div_cancel_left₀ _ (by positivity)]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Address
section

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
theorem poCodes_fast (hl : Fast l) : Fast (fun q => positiveCodes (l q)) := nplus (nprod (nplus hl (fast_const 1)) (fast_const 3)) (fast_const 1)
theorem poDegrees_fast (hl : Fast l) : Fast (fun q => positiveDegrees (l q)) := nplus (nprod (fast_const 100) hl) (fast_const 1)
theorem poPowerWidth_fast (hl : Fast l) : Fast (fun q => positivePowerWidth (l q)) := by
  simp only [positivePowerWidth,sq]
  exact nplus (nprod (fast_const 500) (nprod hl hl)) (fast_const 2)
theorem poSiteWidth_fast (hl : Fast l) : Fast (fun q => positiveSiteWidth (l q)) := nplus (nplus hl (fast_const 2)) (nprod (poDegrees_fast hl) (poPowerWidth_fast hl))
theorem poSlotWidth_fast (hl : Fast l) : Fast (fun q => positiveSlotWidth (l q)) := nplus (fast_const 1) (poSiteWidth_fast hl)
theorem poStateWidth_fast (hl : Fast l) : Fast (fun q => positiveStateWidth (l q)) := nprod (poCodes_fast hl) (poSlotWidth_fast hl)
theorem poRouteWidth_fast (hl : Fast l) : Fast (fun q => positiveRouteWidth (l q)) := nprod (poCodes_fast hl) (poCodes_fast hl)
theorem poHalfWidth_fast (hl : Fast l) : Fast (fun q => positiveHalfWidth (l q)) := nplus (nplus (poSiteWidth_fast hl) (poStateWidth_fast hl)) (poRouteWidth_fast hl)
theorem poContextWidth_fast (hl : Fast l) : Fast (fun q => positiveContextWidth (l q)) := nplus (poHalfWidth_fast hl) (poHalfWidth_fast hl)
theorem positiveLanes_fast (hl : Fast l) : Fast (fun q => positiveLanes (l q)) := nplus (fast_const 3) (nprod (nprod (fast_const 2) (poCodes_fast hl)) (poDegrees_fast hl))
theorem poScale_fast (hl : Fast l) : Fast (fun q => CBuildFixed.p (l q)) := by
  simp only [CBuildFixed.p,sq]
  exact nprod (fast_const 5000) (nprod hl hl)
theorem poWidth_fast (hl : Fast l) : Fast (fun q => CBuildFixed.w (l q)) := nplus (nprod (fast_const 2) (poScale_fast hl)) (fast_const 4)
theorem poPrecision_fast (hl : Fast l) : Fast (fun q => CTwoSystem.precision (l q)) := by
  simp only [CTwoSystem.precision,sq]
  exact nprod (fast_const 200000) (nprod hl hl)

variable {i' : ℕ → ℕ}

theorem poOutputWidth_fast (hl : Fast l) :
    Fast (fun q => 2*CTwoSystem.precision (l q)+4) :=
  nplus (nprod (fast_const 2) (poPrecision_fast hl)) (fast_const 4)

theorem poBit_fast (hi : Fast i') : Fast (fun q => poBit (i' q)) :=
  nat_eq.comp (hi.pair (fast_const 2))

theorem poDegree_fast (hl : Fast l) (hi : Fast i') :
    Fast (fun q => (poDegree (l q) (i' q)).val) :=
  TMDiv.nat_mod.comp ((nat_sub.comp (hi.pair (fast_const 3))).pair (poDegrees_fast hl))

theorem poSide_fast (hl : Fast l) (hi : Fast i') :
    Fast (fun q => poSide (l q) (i' q)) := by
  have hh := TMDiv.nat_div.comp ((nat_sub.comp (hi.pair (fast_const 3))).pair (poDegrees_fast hl))
  exact nat_eq.comp ((TMDiv.nat_div.comp (hh.pair (poCodes_fast hl))).pair (fast_const 1))

theorem poSlot_fast (hl : Fast l) (hi : Fast i') :
    Fast (fun q => (positiveIndex (poSlot (l q) (i' q))).val) := by
  have hh := TMDiv.nat_div.comp ((nat_sub.comp (hi.pair (fast_const 3))).pair (poDegrees_fast hl))
  simp only [poSlot,positiveIndex_code]
  exact TMDiv.nat_mod.comp (hh.pair (poCodes_fast hl))

theorem positiveLane_v_fast (l : ℕ → ℕ) :
    Fast (fun q => ((positiveLaneEnum (l q)).symm CBuildBand.v).val) := fast_const 0

theorem positiveLane_u_fast (l : ℕ → ℕ) :
    Fast (fun q => ((positiveLaneEnum (l q)).symm (CBuildBand.u false)).val) := fast_const 1

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Convert
section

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
    Accepts (n+pmRatioFee w p) (2*p+4) (pmRatioWord n w p) := by
  rw [pmRatioFee,← Nat.add_assoc]
  exact pmSigned_before _ _

theorem pmRatio_safe (hw : 0<w) (hz : z+2≤n) (hx : Accepts n w X) (hy : Accepts n w Y) (p : ℕ) :
    Live n (pmRatioFee w p) (pmRatio n z w p X Y) := by
  obtain ⟨ha,hb⟩ := pmDiv_before (show z<n by omega) w p
  exact concat_safe (pmDiv_safe hw hz hx hy p) (pmSigned_safe (hz.trans (Nat.le_add_right ..)) ha hb p)

theorem pmRatio_run (hw : 0<w) (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (hr : Runs n (pmRatioFee w p) (pmRatio n z w p X Y) v) :
    Stores v (pmRatioWord n w p) (CTwoRoundScalar.signed p (ElementaryRatio.division p (x,y))) := by
  obtain ⟨ha,hb⟩ := concat_run hr
  obtain ⟨hf,hu⟩ := pmDiv_run hw hz hx hy ha
  exact pmSigned_run hz hf hu hb

theorem pmRatioFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => pmRatioFee (e q) (g q)) :=
  nplus (pmDivFee_fast he hg) (pmSignedFee_fast hg)

theorem pmRatioWord_fast (hl : Fast l) (he : Fast e) (hg : Fast g) :
    TableBits (fun q => pmRatioWord (l q) (e q) (g q)) :=
  fun {_} hi => pmSignedWord_fast (nplus hl (pmDivFee_fast he hg)) hg hi

theorem pmRatio_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => pmRatio (l q) (f q) (e q) (g q) (S q) (T q)) := by
  intro i hi
  have hd := pmDivFee_fast he hg
  exact concat_fast hd (pmDiv_fast hl hf he hg hs ht)
    (pmSigned_fast (nplus hl hd) hf (nplus (nplus he hg) (fast_const 1)) hg (pmSignBit_fast hl he)
      (pmDivWord_fast hl hf he hg)) hi

def pmFinalFee (w p : ℕ) := pmDivFee w p + pmClipFee w p
def pmFinalWord (n w p : ℕ) := pmClipWord (n+pmDivFee w p) w p
def pmFinal (n z w p : ℕ) (X Y : ℕ → ℕ) :=
  concatAt (pmDivFee w p) (pmDiv n z w p X Y)
    (pmClip (n+pmDivFee w p) z w p (pmSignBit n w) (pmDivWord n z w p))

theorem pmFinal_before (n w p : ℕ) :
    Accepts (n+pmFinalFee w p) (p+1) (pmFinalWord n w p) := by
  rw [pmFinalFee,← Nat.add_assoc]
  exact pmClip_before _ _ _

theorem pmFinal_safe (hw : 0<w) (hz : z+2≤n) (hx : Accepts n w X) (hy : Accepts n w Y) (p : ℕ) :
    Live n (pmFinalFee w p) (pmFinal n z w p X Y) := by
  obtain ⟨ha,hb⟩ := pmDiv_before (show z<n by omega) w p
  exact concat_safe (pmDiv_safe hw hz hx hy p) (pmClip_safe (hz.trans (Nat.le_add_right ..)) ha hb)

theorem pmFinal_run (hw : 0<w) (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (hr : Runs n (pmFinalFee w p) (pmFinal n z w p X Y) v) :
    Stores v (pmFinalWord n w p) (CTwoRoundScalar.clip w p (ElementaryRatio.division p (x,y))) := by
  obtain ⟨ha,hb⟩ := concat_run hr
  obtain ⟨hf,hu⟩ := pmDiv_run hw hz hx hy ha
  exact pmClip_run hz hf hu hb

theorem pmFinalFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => pmFinalFee (e q) (g q)) :=
  nplus (pmDivFee_fast he hg) (pmClipFee_fast he hg)

theorem pmFinalWord_fast (hl : Fast l) (he : Fast e) (hg : Fast g) :
    TableBits (fun q => pmFinalWord (l q) (e q) (g q)) :=
  fun {_} hi => pmClipWord_fast (nplus hl (pmDivFee_fast he hg)) he hg hi

theorem pmFinal_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => pmFinal (l q) (f q) (e q) (g q) (S q) (T q)) := by
  intro i hi
  have hd := pmDivFee_fast he hg
  exact concat_fast hd (pmDiv_fast hl hf he hg hs ht)
    (pmClip_fast (nplus hl hd) hf he hg (pmSignBit_fast hl he)
      (pmDivWord_fast hl hf he hg)) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Amplitude
section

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
    ∑ i : Fin (2^a), (rfAmp V n i.val)^2 = 1 := by
  simp only [rfAmp,Real.sq_sqrt (rfProb_nonneg _ _ _)]
  exact hv.total

theorem StripColumn.prob_le (hv : StripColumn n a V) (j : Fin (2^a)) :
    rfProb V n (V j.val) ≤ 1 := by
  have he := Finset.single_le_sum (f:=fun i : Fin (2^a) => rfProb V n (V i.val))
    (fun _ _ => rfProb_nonneg _ _ _) (Finset.mem_univ j)
  exact he.trans_eq hv.total

theorem StripColumn.amp_bound (hv : StripColumn n a V) (j : Fin (2^a)) :
    |rfAmp V n j.val| ≤ 1 := by
  rw [rfAmp,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_one]
  exact hv.prob_le j

theorem rfRoot_error {x y e : ℝ} (hx : 0≤x) (hy : x≤y) (he : 0≤e) (h : y-x≤e^2) :
    |Real.sqrt x - Real.sqrt y| ≤ e := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.sqrt_le_sqrt hy))]
  have hu : Real.sqrt y ≤ Real.sqrt x + e := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]⟩
  linarith

theorem StripColumn.mean_error (hv : StripColumn n a V) (p : ℕ) (j : Fin (2^a)) :
    |rfMean V n a p j.val - rfAmp V n j.val| ≤ 2*((2:ℝ)^p)⁻¹ := by
  let N := rfNum V n (V j.val) (rfGuard a p)
  let D := rfDen V n (rfGuard a p)
  have hN := rfApprox_le V n (V j.val) (rfGuard a p)
  have h₁ : Real.sqrt ((N:ℝ)/D) ≤ 1 := Real.sqrt_le_one.mpr (hN.trans (hv.prob_le j))
  have h₂ := radicalAverage_error N D (show 0<2^p by positivity) h₁
  rw [Nat.cast_pow,Nat.cast_ofNat] at h₂
  have h₃ := rfRoot_error (by positivity : (0:ℝ) ≤ N/(D:ℝ)) hN
    (by positivity : (0:ℝ) ≤ ((2:ℝ)^p)⁻¹) (rfApprox_error hv.toStripTape hv.fits (V j.val) p)
  exact (abs_sub_le _ (Real.sqrt ((N:ℝ)/D)) _).trans ((add_le_add h₂ h₃).trans_eq (two_mul _).symm)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Cases
section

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
    BinaryPrinted (fun q => if p' q then F q else G q) := by
  letI : DecidablePred (fun q : ℕ => p' q.unpair.1) := fun q => inferInstanceAs (Decidable (p' q.unpair.1))
  have hp := h.comp TMPair.unpair.fst
  constructor
  · convert A2TM.choose h hf.count hg.count using 1
    funext q
    split <;> rfl
  · intro i hi
    convert A2TM.choose (p:=fun q => p' q.unpair.1) hp (hf.rows hi) (hg.rows hi) using 1
    funext q
    dsimp only
    split <;> rfl
  · intro i hi
    convert A2TM.choose (p:=fun q => p' q.unpair.1) hp (hf.ports hi) (hg.ports hi) using 1
    funext q
    dsimp only
    split <;> rfl

theorem poDecide (hp : Fast (fun q => decide (p' q))) {q' : ℕ → Prop} [DecidablePred q']
    (he : ∀ q, q' q ↔ p' q) : Fast (fun q => decide (q' q)) := by
  convert hp using 1
  funext q
  simp only [he]

theorem poAnd (hp : Fast (fun q => decide (p' q))) {q' : ℕ → Prop} [DecidablePred q']
    (hq : Fast (fun q => decide (q' q))) : Fast (fun q => decide (p' q ∧ q' q)) := by
  convert A2TM.choose hp hq (fast_const false) using 1
  funext q
  by_cases h : p' q <;> simp [h]

theorem poBool_true {c : ℕ → Bool} (hc : Fast c) :
    Fast (fun q => decide (c q = true)) := by simpa

theorem poBool_false {c : ℕ → Bool} (hc : Fast c) :
    Fast (fun q => decide (c q = false)) := by
  convert A2TM.choose (poBool_true hc) (fast_const false) (fast_const true) using 1
  funext q
  cases c q <;> rfl

theorem poBool_eq {c b : ℕ → Bool} (hc : Fast c) (hb : Fast b) :
    Fast (fun q => decide (c q = b q)) := by
  convert A2TM.choose (poBool_true hb) (poBool_true hc) (poBool_false hc) using 1
  funext q
  cases b q <;> rfl

theorem poSlot_eq {s t : ∀ q, Code (l q)}
    (hs : Fast (fun q => (positiveIndex (s q)).val))
    (ht : Fast (fun q => (positiveIndex (t q)).val)) :
    Fast (fun q => decide (s q=t q)) := by
  apply poDecide (p':=fun q => (positiveIndex (s q)).val = (positiveIndex (t q)).val)
    (nat_eq.comp (hs.pair ht))
  intro q
  exact ⟨fun h => congrArg (fun a => (positiveIndex a).val) h,
    fun h => (positiveEnum _).symm.injective (Fin.ext h)⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Precision
section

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

theorem pmP_pos (r w : ℕ) : 0<pmP r w := CTwoRoundWords.det_pos _ _
theorem pmV_pos (r w : ℕ) : 0<pmV r w := CTwoRoundWords.size_pos _ _
theorem pmWide_pos (w : ℕ) : 0<wide w := by unfold wide;omega
theorem pmWide_fast (he : Fast e) : Fast (fun q => wide (e q)) :=
  nplus (pmWordWidth_fast he) (fast_const 4)

theorem pmP_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmP (f q) (e q)) := by
  simp only [pmP,CTwoRoundWords.bits,Fintype.card_fin]
  exact nplus (nprod (nplus hf (fast_const 1))
    (nplus (nplus (pmWide_fast he) (nprod (fast_const 2) hf)) (fast_const 5))) (fast_const 2)

theorem pmV_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmV (f q) (e q)) := by
  have hp := pmP_fast hf he
  simp only [pmP,CTwoRoundWords.bits,pmV,CTwoRoundWords.size,Fintype.card_fin] at hp ⊢
  exact nplus (nplus (nplus (nplus hp (nprod (fast_const 2) (pmWordWidth_fast he)))
    (nprod (fast_const 2) hf)) he) (fast_const 8)

def pmShift (z w k : ℕ) (X : ℕ → ℕ) := shifted z k (signHigh w X)

theorem pmShift_safe (hw : 0<w) (hz : z<n) (hx : Accepts n w X) (k p : ℕ) :
    Accepts n p (pmShift z w k X) :=
  shifted_safe hz (signHigh_safe hw hx _) k

theorem pmShift_run (hw : 0<w) (hz : FixedPair v z) (hx : Stores v X x) (k p : ℕ) :
    Stores v (pmShift z w k X) (scale p (2^k) x) := by
  have ht := shifted_stores hz (signHigh_stores hw hx p) k
  rw [BitVec.shiftLeft_eq_mul_twoPow,BitVec.signExtend,CTwoPackFixed.pow_int,← BitVec.ofInt_mul] at ht
  exact ht

theorem pmShift_fast (hf : Fast f) (he : Fast e) (hg : Fast g) (hs : TableBits S) :
    TableBits (fun q => pmShift (f q) (e q) (g q) (S q)) :=
  fun {_} hi => shifted_fast hf hg (signHigh_fast he hs) hi

theorem pmNum_eq (Q : State (Fin r) w) (i j : Fin r) :
    num i j Q = CTwoDet.encode (pmV r w)
      ((CTwoDet.decode Q.1.2.2.1 * CTwoDet.decode Q.2.1) * CTwoDet.decode Q.1.2.2.2) i j := by
  rw [num,Fintype.sum_prod_type,CTwoDet.encode]
  congr 1
  simp only [Matrix.mul_apply,CTwoDet.decode,Matrix.of_apply,Finset.sum_mul,term]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Tape
section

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

theorem rfIndex_injective : Function.Injective (rfIndex (μ:=μ)) :=
  fun _ _ h => (rowMajor μ).symm.injective (Fin.ext h)

theorem rfIndex_lt (c : Cell μ) : rfIndex c < n := ((rowMajor μ).symm c).isLt

def rfCode (c : Cell μ) := (content c+n).toNat

theorem rfCode_positive (c : Cell μ) : 0<rfCode c := by unfold rfCode content;omega

theorem rfCode_small (c : Cell μ) : rfCode c ≤ 2*n := by unfold rfCode content;omega

theorem rfCode_real (c : Cell μ) : (rfCode c:ℝ) = (content c:ℝ)+n := by
  have he : ((rfCode c:ℕ):ℤ) = content c+n := by unfold rfCode content;omega
  exact_mod_cast he

def rfTape (A : Finset (Cell μ)) (j : ℕ) :=
  if h : j<n then
    let c := rowMajor μ ⟨j,h⟩
    if c∈A then rfCode c else 0
  else 0

theorem rfTape_at (A : Finset (Cell μ)) (c : Cell μ) :
    rfTape A (rfIndex c) = if c∈A then rfCode c else 0 := by
  simp [rfTape,rfIndex]

theorem rfTape_apply {c : Cell μ} (hc : c∈A) : rfTape A (rfIndex c)=rfCode c :=
  (rfTape_at _ _).trans (if_pos hc)

theorem rfTape_nonzero (A : Finset (Cell μ)) (j : ℕ) :
    rfTape A j ≠ 0 ↔ j ∈ A.image rfIndex := by
  by_cases hj : j<n
  · let c := rowMajor μ ⟨j,hj⟩
    have he : rfIndex c = j := by simp [c,rfIndex]
    rw [← he,rfTape_at]
    simp [rfIndex_injective.eq_iff,(rfCode_positive c).ne']
  rw [rfTape,dif_neg hj]
  simp only [ne_eq,not_true_eq_false,false_iff]
  intro h
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp h
  exact hj (rfIndex_lt c)

theorem rfTape_count (A : Finset (Cell μ)) : rfCount (rfTape A) n = A.card := by
  rw [rfCount_card,show (Finset.range n).filter (fun i => rfTape A i≠0)=A.image rfIndex by
    ext i
    rw [Finset.mem_filter,rfTape_nonzero,Finset.mem_range,and_iff_right_of_imp]
    intro h
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp h
    exact rfIndex_lt c]
  exact Finset.card_image_of_injective _ rfIndex_injective

def rfSeparated (A : Finset (Cell μ)) :=
  Set.InjOn (fun c => (content c:ℝ)) (A : Set (Cell μ))

theorem rfTape_valid (ha : rfSeparated A) : StripTape n (rfTape A) := by
  constructor
  · intro j hj
    rw [rfTape,dif_pos hj]
    dsimp only
    split
    · exact rfCode_small _
    exact Nat.zero_le _
  intro i _ j _ hi he
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ((rfTape_nonzero A i).mp hi.ne')
  obtain ⟨e,he',rfl⟩ := Finset.mem_image.mp ((rfTape_nonzero A j).mp (he.symm.trans_ne hi.ne'))
  rw [rfTape_apply hc,rfTape_apply he'] at he
  have ht := congrArg (fun k : ℕ => (k:ℝ)) he
  rw [rfCode_real,rfCode_real] at ht
  exact congrArg rfIndex (ha hc he' (add_right_cancel ht))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Wire
section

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
    ComputesBits (poWire hm hx) x (code y) :=
  fun v hv hr => stores_code.mp (h v hv (firstPair_run hr))

theorem poWire_print (hm : ∀ q, 0<g q) (hx : ∀ q, Accepts (f q+2) (g q) (T q))
    (ht : TableBits (fun q : ℕ => T q.unpair.1)) : BinaryPrinted (fun q => poWire (hm q) (hx q)) :=
  ⟨fast_const 2,firstPair_fast,ht⟩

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
    ComputesBits (poNeg hw) (code x) (code (0-x)) := by
  intro v hv hr
  obtain ⟨h₁,h₂⟩ := concat_run hr
  have hz := firstPair_run h₁
  exact stores_code.mp (wordOp_run .diff hw hz (zero_stores hz w)
    (stores_code.mpr (reads_seq hv)) h₂)

theorem poNeg_print (hw : Fast g) (h : ∀ q, 0<g q) :
    BinaryPrinted (fun q => poNeg (h q)) := by
  have hh := hw.comp TMPair.unpair.fst
  refine ⟨nplus (fast_const 2) (wordOpFee_fast .diff hw),?_,?_⟩
  · intro i hi
    exact concat_fast (fast_const 2) firstPair_fast
      (wordOpRows_fast .diff (nplus hh (fast_const 2)) hh hh
        (S:=fun z _ => g z.unpair.1) (T:=fun _ => id) (fun {_} _ => hh) (fun {_} hi => hi)) hi
  exact wordOpPort_fast .diff (nplus hh (fast_const 2)) hh hh

def poPromote (L : ℕ) : BinaryMap (CBuildFixed.w L) (2*CTwoSystem.precision L+4) :=
  poWire (by omega)
    (shifted_safe (z:=CBuildFixed.w L) (by omega)
      (signHigh_safe (show 0<CBuildFixed.w L by unfold CBuildFixed.w;omega)
        ((seq_safe _).weaken (Nat.le_add_right _ _)) _)
      (CTwoSystem.precision L-CBuildFixed.p L))

theorem poPromote_run (x : Scalar L) :
    ComputesBits (poPromote L) (code x) (code (CTwoPackFixed.promote (CTwoSystem.precision L) x)) := by
  apply poWire_run
  intro v hv hz
  exact shifted_stores hz (signHigh_stores (by omega)
    (stores_code.mpr (reads_seq hv)) (2*CTwoSystem.precision L+4)) _

theorem poPromote_print (hl : Fast l) : BinaryPrinted (fun q => poPromote (l q)) := by
  apply poWire_print
  have ha := hl.comp TMPair.unpair.fst
  have he := poWidth_fast ha
  intro i hi
  exact shifted_fast he (nat_sub.comp ((poPrecision_fast ha).pair (poScale_fast ha)))
    (signHigh_fast he (S:=fun _ => id) (fun {_} hi => hi)) hi

end FourierSchur.SmallUniform

end
end
