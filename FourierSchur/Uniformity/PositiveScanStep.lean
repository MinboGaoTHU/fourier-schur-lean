import FourierSchur.Uniformity.PositiveMatrixDifference
import FourierSchur.Uniformity.PositiveFixedAtoms
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.CircuitAssembly.Dyadic

-- Small Uniform Chronology Positive Scan Step
section

/-! # Correctness of deterministic slot merging at the next occupied site -/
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

open CBuildScan (Good bucket prior hit hit_iff hit_slot total_eq mem_bucket bucket_none)
open CFourSlots (slot own)
open CFourKernel (Sites rank)
variable {A : Sites m L} {b' : Bool} {i' j' : Fin m} {q : SlotState L}

theorem positiveStep_slot (z : SiteInfo L) (h : Good A b' j' q)
    (hij : rank b' i'=rank b' j'+1) (hz : z.1.toNat = A.tick b' i') (t : Code L) :
    ((positiveStep q z t).1 = true ↔ (bucket A b' i' t).Nonempty) ∧
    ∃ k, rank b' k ≤ rank b' i' ∧ A.tick b' k = (positiveStep q z t).2.1.toNat ∧
      (if (positiveStep q z t).1 then slot A b' i' k = t else k = i') := by
  by_cases ht : t=none
  · subst t
    simp [positiveStep,bucket_none]
    exact ⟨i',le_rfl,hz.symm,own A b' i'⟩
  have hh : rank b' j'<rank b' i' := by omega
  rw [positiveStep,if_neg ht]
  rcases positiveAccum_spec q z t (positiveCodes L) with ⟨hall,he⟩|⟨s,hs,ha,he⟩
  · have h₀ : ¬(bucket A b' i' t).Nonempty := by
      rintro ⟨k,hk⟩
      obtain ⟨hk,hk'⟩ := (prior hij ht).mp hk
      let s := slot A b' j' k
      have hu := (hit_iff z h hh hz s t).mpr ⟨k,mem_bucket.mpr ⟨hk,rfl⟩,hk'⟩
      have hv := hall (positiveIndex s).val (positiveIndex s).isLt
      rw [positiveSlot_eq,positiveCode_index,hu] at hv
      contradiction
    rw [he]
    exact ⟨iff_of_false Bool.false_ne_true h₀,i',le_rfl,hz.symm,rfl⟩
  obtain ⟨k,hk,he',hr⟩ := h.witness s
  have hu : (q s).1=true := ((Bool.and_eq_true _ _).mp hs).1
  rw [if_pos hu] at hr
  have hh' := (hit_slot z h hh hz t (mem_bucket.mpr ⟨hk,hr⟩)).mp hs
  have hm := (prior (A:=A) hij ht).mpr ⟨hk,hh'⟩
  rw [ha,he]
  exact ⟨iff_of_true rfl ⟨k,hm⟩,k,hk.trans hh.le,he',hh'⟩

theorem positiveStep_good (z : SiteInfo L) (h : Good A b' j' q)
    (hij : rank b' i'=rank b' j'+1) (hz : z.1.toNat = A.tick b' i')
    (hp : ∀ a, (z.2 a).toNat = A.tick b' i' ^ a.val) :
    Good A b' i' (positiveStep q z) := by
  refine ⟨fun s => (positiveStep_slot z h hij hz s).1,fun s => (positiveStep_slot z h hij hz s).2,?_⟩
  intro s a
  by_cases hs : s=none
  · subst s
    simp [positiveStep,bucket_none,hp]
  rw [positiveStep,if_neg hs,positiveAccum_total]
  exact total_eq z h hij hz hs a

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Table
section

/-! # All output entries from one common inverse computation -/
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
open CTwoRound (wide)
open CTwoRoundWords (scale State num)
open CTwoRoundMatrix (triple)

def pmTableFee (r w : ℕ) := pmFee r (pmRatioFee (pmV r w) w)
def pmTableBank (n r w i j : ℕ) :=
  pmRatioWord (pmAt n r (pmRatioFee (pmV r w) w) i j) (pmV r w) w
def pmTable (n z r w : ℕ) (D : PMat) (X : ℕ → ℕ) :=
  let t := pmV r w
  let a := pmRatioFee t w
  pmGrid r a (fun i j =>
    pmRatio (pmAt n r a i j) z t w (D i j) (pmShift z (pmP r w) w X))

theorem pmTable_before (n r w : ℕ) :
    PMReady (n+pmTableFee r w) r (2*w+4) (pmTableBank n r w) :=
  pmGrid_before (fun _ _ _ _ => pmRatio_before _ _ _)

theorem pmTable_safe (hz : z+2≤n) (hd : PMReady n r (pmV r w) D) (hx : Accepts n (pmP r w) X) :
    Live n (pmTableFee r w) (pmTable n z r w D X) := by
  apply pmGrid_safe
  intro i hi j hj
  have ha := pmAt_le n r (pmRatioFee (pmV r w) w) i j
  exact pmRatio_safe (pmV_pos r w) (hz.trans ha) ((hd i hi j hj).weaken ha)
    ((pmShift_safe (pmP_pos r w) (by omega) hx _ _).weaken ha) _

theorem pmTable_run (Q : State (Fin r) w) (hz : FixedPair v z)
    (hd : PMRead v D (fun i j => CTwoRoundWords.num i j Q)) (hx : Stores v X Q.2.2)
    (hr : Runs n (pmTableFee r w) (pmTable n z r w D X) v) :
    PMRead v (pmTableBank n r w) (fun i j => CTwoRound.entry i j Q) :=
  fun i j => pmRatio_run (pmV_pos r w) hz (hd i j)
    (pmShift_run (pmP_pos r w) hz hx w _) (pmGrid_run hr i j)

theorem pmTableFee_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmTableFee (f q) (e q)) := pmFee_fast hf (pmRatioFee_fast (pmV_fast hf he) he)

theorem pmTableBank_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    PMFast (fun q => pmTableBank (l q) (f q) (e q)) :=
  fun {_} hi {_} hj {_} hb => pmRatioWord_fast
    (pmAt_fast hl hf (pmRatioFee_fast (pmV_fast hf he) he) hi hj) (pmV_fast hf he) he hb

theorem pmTable_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e)
    (hd : PMFast D') (hx : TableBits S) :
    TableRows (fun q => pmTable (l q) (g q) (f q) (e q) (D' q) (S q)) := by
  intro i hi
  have ht := pmV_fast hf he
  have hw := pmRatioFee_fast ht he
  apply pmGrid_fast hf hw _ hi
  intro a b ha hb j hj
  exact pmRatio_fast (pmAt_fast hl hf hw ha hb) hg ht he (hd ha hb)
    (pmShift_fast hg (pmP_fast hf he) he hx) hj

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Divide
section

/-! # The physical division primitive computes every rounded factor exactly -/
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

open ElementaryRatio ElementaryBits

theorem rfQuotient_floor (p : ℕ) (z : Pair w) (hy : z.2.toInt ≠ 0) :
    (division p z).2.toNat = ⌊abs ((z.1.toInt:ℝ)/z.2.toInt)*2^p⌋₊ := by
  let v := divWidth w p
  have hv : 0 < v := by unfold v divWidth; omega
  have h₁ : (divInputs p z).1.toInt = z.1.toInt^2 * 2^(2*p) := by
    apply exact_cast hv
    rw [abs_mul, abs_of_pos (by positivity : (0:ℤ) < 2^(2*p)), abs_pow]
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (abs_word z.1) 2) (by positivity)).trans_lt ?_
    rw [← pow_mul, ← pow_add]
    exact pow_lt_pow_right₀ (by norm_num) (by unfold v divWidth; omega)
  have h₂ : (divInputs p z).2.toInt = z.2.toInt^2 := by
    apply exact_cast hv
    rw [abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_word z.2) 2).trans_lt ?_
    rw [← pow_mul]
    exact pow_lt_pow_right₀ (by norm_num) (by unfold v divWidth; omega)
  apply root_exact (divInputs p z) (by rw [h₂]; positivity) (by positivity)
  · have hb : 1 ≤ |(z.2.toInt:ℝ)| := by
      have hh : 0 < |z.2.toInt| := abs_pos.mpr hy
      exact_mod_cast (show 1 ≤ |z.2.toInt| by omega)
    have h₃ : |(z.1.toInt:ℝ)/z.2.toInt| ≤ 2^w := by
      rw [abs_div]
      exact (div_le_self (abs_nonneg _) hb).trans (abs_word_real z.1)
    rw [pow_succ, pow_add]
    exact (mul_le_mul_of_nonneg_right h₃ (by positivity)).trans_lt (by
      linarith [show 0 < (2:ℝ)^w*2^p by positivity])
  · rw [h₁,h₂,mul_pow,sq_abs,div_pow]
    push_cast
    rw [Nat.mul_comm 2 p, pow_mul]
    have hne : (z.2.toInt:ℝ) ≠ 0 := by exact_mod_cast hy
    field_simp

def rfDenPart (x y : ℕ) : ℤ := if x=0 ∨ x=y then 1 else (x:ℤ)-y
def rfNumPart (x y : ℕ) : ℤ := if x=0 ∨ x=y then 1 else (x:ℤ)-y+1

theorem rfDenPart_ne (x y : ℕ) : rfDenPart x y ≠ 0 := by
  unfold rfDenPart
  split <;> omega

theorem rfFraction (x y : ℕ) : (rfNumPart x y:ℝ) / rfDenPart x y = rfFactor x y := by
  unfold rfFactor rfNumPart rfDenPart
  split
  · norm_num
  next hn =>
    have hh : (x:ℝ)≠y := by exact_mod_cast (not_or.mp hn).2
    push_cast
    rw [add_div,div_self (sub_ne_zero.mpr hh),one_div]

theorem rfDivide (hw : 0<w) (x y P : ℕ)
    (h₁ : SmallInt w ((P:ℤ)*rfNumPart x y)) (h₂ : SmallInt w (rfDenPart x y)) :
    (division 0 (BitVec.ofInt w ((P:ℤ)*rfNumPart x y),BitVec.ofInt w (rfDenPart x y))).2.toNat =
      ⌊(P:ℝ)*rfFactor x y⌋₊ := by
  rw [rfQuotient_floor]
  · simp only [eSmall hw h₁,eSmall hw h₂,pow_zero,mul_one,Int.cast_mul,Int.cast_natCast,
      mul_div_assoc,rfFraction]
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (rfFactor_nonneg _ _))]
  exact (eSmall hw h₂).trans_ne (rfDenPart_ne x y)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Home
section

/-! # Dispatch and evaluation for the three diagonal blocks -/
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

def poVote (L : ℕ) (h : Option Bool) (c : Bool) :=
  if h=none then poHalf L else if h=some c then poOne L else poZero L

theorem poVote_run (x : Context L) (h : Option Bool) (c : Bool) :
    ComputesBits (poVote L h c) (positiveContextBits x) (code
      (if h=none then CBuildBlocks.half L else if h=some c then CBuildBlocks.one L else 0)) := by
  unfold poVote
  split_ifs
  · exact poHalf_run x
  · exact poOne_run x
  · exact poZero_run x

theorem poVote_print (hl : Fast l) (h : Option Bool) {c : ℕ → Bool} (hc : Fast c) :
    BinaryPrinted (fun q => poVote (l q) h (c q)) := by
  cases h with
  | none => simp only [poVote,if_true];exact poHalf_print hl
  | some b =>
    simp only [poVote,reduceCtorEq,if_false,Option.some.injEq]
    exact poChoose (poBool_eq (fast_const b) hc) (poOne_print hl) (poZero_print hl)

theorem poVote_count (L : ℕ) (h : Option Bool) (c : Bool) :
    (poVote L h c).count = 2 := by unfold poVote;split_ifs <;> rfl

namespace PositiveWeights
variable (B : PositiveWeights)

def home (L : ℕ) (h : Option Bool) (i j : ℕ) : poScalar L :=
  if i=0 then
    if j=0 then poZero L else if j<3 then poVote L h (poBit j) else poZero L
  else if i<3 then
    if j=0 then poMinus (B.base L (poBit i)) else
      if j<3 then if poBit i=poBit j then poOne L else poZero L
      else poMinus (B.coeff L (poBit i) (poSide L j) (poSlot L j) (poDegree L j))
  else if j=0 then
    if poSlot L i = none then poInitial L (poSide L i) (poDegree L i) else poZero L
  else if j<3 then poZero L
  else if poSide L i=poSide L j ∧ poSlot L i=poSlot L j ∧ poDegree L i=poDegree L j
    then poOne L else poZero L

theorem home_run (x : Context L) (h : Option Bool) (i j : ℕ) :
    ComputesBits (B.home L h i j) (positiveContextBits x) (code
      (PositiveFixed.home L h x (positiveLane L i) (positiveLane L j))) := by
  unfold home positiveLane
  by_cases hi : i=0
  · by_cases hj : j=0
    · simp only [hi,hj,if_true,PositiveFixed.home]
      exact poZero_run x
    by_cases hj' : j<3
    · simp only [hi,if_true,if_neg hj,if_pos hj',PositiveFixed.home]
      exact poVote_run x h _
    · simp only [hi,if_true,if_neg hj,if_neg hj',PositiveFixed.home]
      exact poZero_run x
  by_cases hi' : i<3
  · by_cases hj : j=0
    · simp only [if_neg hi,if_pos hi',if_pos hj,PositiveFixed.home]
      exact poMinus_run (B.base_eval x _)
    by_cases hj' : j<3
    · simp only [if_neg hi,if_pos hi',if_neg hj,if_pos hj',PositiveFixed.home]
      split
      · exact poOne_run x
      · exact poZero_run x
    · simp only [if_neg hi,if_pos hi',if_neg hj,if_neg hj',PositiveFixed.home]
      exact poMinus_run (B.coeff_eval x _ _ _ _)
  by_cases hj : j=0
  · simp only [if_neg hi,if_neg hi',if_pos hj,PositiveFixed.home]
    split
    · exact poInitial_run x _ _
    · exact poZero_run x
  by_cases hj' : j<3
  · simp only [if_neg hi,if_neg hi',if_neg hj,if_pos hj',PositiveFixed.home]
    exact poZero_run x
  simp only [if_neg hi,if_neg hi',if_neg hj,if_neg hj',PositiveFixed.home,Prod.mk.injEq]
  split
  · exact poOne_run x
  · exact poZero_run x

theorem home_cap (L : ℕ) (h : Option Bool) (i j : ℕ) :
    (B.home L h i j).count ≤ B.cap L := by
  unfold home
  split_ifs
  all_goals first
    | exact B.cap_zero L
    | rw [poVote_count]; exact B.cap_zero L
    | apply cap_neg; rw [B.base_count]; omega
    | apply cap_neg; rw [B.coeff_count]; omega
    | rw [poInitial_count]; unfold cap; have := wordOp_fee .diff (CBuildFixed.w L); omega

end PositiveWeights

end FourierSchur.SmallUniform

end
end

-- Main Dag Atoms
section

/-! A fixed-point bit family for arbitrary fractional precision. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6700
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.SmallUniform
open Model EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt)
open BitCircuit (code width)
open NandCompiler (join)
open ElementaryFixed (W C quant mul cmul ofNatWord)
open ElementarySize (IsPolynomial const index)
open LinearOccupationOracle (precision depth evaluator)
open LinearOccupationDAG (Aux Input)
open scoped Classical
namespace MainDag
variable {n m p k l i b κ : ℕ} {N M P K L B J : ℕ → ℕ}

abbrev widthOf (p : ℕ) := 2*p+4
abbrev span (p : ℕ) := widthOf p + widthOf p

theorem width_pos (p : ℕ) : 0 < widthOf p := by unfold widthOf; omega
theorem span_pos (p : ℕ) : 0 < span p := Nat.add_pos_left (width_pos p) _

theorem width_small (hp : Small P) : Small (fun q => widthOf (P q)) :=
  ((Small.const 2).mul hp).add (Small.const 4)

theorem span_fast (hp : Small P) : Fast (fun q => span (P q)) :=
  nplus (width_small hp).binary (width_small hp).binary

theorem width_cost : IsPolynomial widthOf :=
  ((const 2).mul index).add (const 4)

variable {L : ℕ} {L' f : ℕ → ℕ}
def constant (n L : ℕ) (x : W L) : BinaryMap n (widthOf L) :=
  ⟨2,firstPair,fixedWord n x.toNat,width_pos L,firstPair_safe n,fixedWord_safe _ _ _⟩

theorem constant_run (z : Bits n) (x : W L) :
    ComputesBits (constant n L x) z (code x) := by
  intro v hv hs
  apply stores_code.mp
  change Stores v (fixedWord n x.toNat) x
  have h (w : ℕ) (a : BitVec w) : Stores v (fixedWord n a.toNat) a := by
    simpa using const_stores (firstPair_run hs) a.toNat w
  exact h _ x

theorem constant_print {X : ∀ q, W (L' q)} (hf : Fast f) (hL : Small L')
    (hx : Fast (fun q => (X q).toNat)) :
    WordPrinted (fun q => constant (f q) (L' q) (X q)) :=
  ⟨hf,(width_small hL).binary,fast_const 2,firstPair_fast,
    fixedWord_fast (hf.comp TMPair.unpair.fst) (hx.comp TMPair.unpair.fst)⟩

theorem zero_print (hf : Fast f) (hL : Small L') :
    WordPrinted (fun q => constant (f q) (L' q) 0) := by
  apply constant_print hf hL
  exact fast_const 0

theorem quant_print {X : ℕ → ℝ} (hf : Fast f) (hL : Small L') (hx : Exact X) :
    WordPrinted (fun q => constant (f q) (L' q) (quant (L' q) (X q))) :=
  constant_print hf hL (intWord_fast (width_small hL) (hx.mul (Exact.two.pow hL)).floor)

def addMap (L : ℕ) : BinaryMap (widthOf L+widthOf L) (widthOf L) :=
  let w := widthOf L
  ⟨sumFee w,sumRows (w+w) id (fun i => w+i),sumWord (w+w),width_pos L,
    sum_safe (fun _ hi => hi.trans_le (Nat.le_add_right ..)) (seq_at w w),sum_before _ _⟩

def subMap (L : ℕ) : BinaryMap (widthOf L+widthOf L) (widthOf L) :=
  let w := widthOf L
  let z := w+w
  ⟨2+diffFee w,concatAt 2 firstPair (diffRows (z+2) z w id (fun i => w+i)),diffWord (z+2) w,
    width_pos L,concat_safe (firstPair_safe _) (diff_safe le_rfl
      (fun i hi => hi.trans_le ((Nat.le_add_right w w).trans (Nat.le_add_right ..)))
      ((seq_at w w).weaken (Nat.le_add_right ..))),
    by rw [← Nat.add_assoc];exact diff_before _ _⟩

theorem addMap_run (x y : W L) :
    ComputesBits (addMap L) (join (code x) (code y)) (code (x+y)) := by
  intro v hv hs
  obtain ⟨hx,hy⟩ := at_join.mp hv
  rw [Nat.zero_add] at hy
  apply stores_code.mp
  exact sum_run (stores_code.mpr (reads_seq hx)) (stores_code.mpr hy) hs

theorem subMap_run (x y : W L) :
    ComputesBits (subMap L) (join (code x) (code y)) (code (x-y)) := by
  intro v hv hs
  obtain ⟨hx,hy⟩ := at_join.mp hv
  rw [Nat.zero_add] at hy
  apply stores_code.mp
  obtain ⟨hz,ht⟩ := concat_run (show Runs _ (2+diffFee (widthOf L)) _ v from hs)
  exact diff_run (firstPair_run hz) (stores_code.mpr (reads_seq hx)) (stores_code.mpr hy) ht

theorem addMap_print (hL : Small L') : WordPrinted (fun q => addMap (L' q)) := by
  have hw := (width_small hL).binary
  have hn := nplus hw hw
  have hx : TableBits (fun _ : ℕ => id) := fun {_} hi => hi
  refine ⟨hn,hw,sumFee_fast hw,?_,sumWord_fast (hn.comp TMPair.unpair.fst)⟩
  exact sumRows_fast (hn.comp TMPair.unpair.fst) hx
    (fun {_} hi => nplus (hw.comp TMPair.unpair.fst) hi)

theorem subMap_print (hL : Small L') : WordPrinted (fun q => subMap (L' q)) := by
  have hw := (width_small hL).binary
  have hn := nplus hw hw
  have hu := hw.comp TMPair.unpair.fst
  have hz := hn.comp TMPair.unpair.fst
  have hk := nplus hz (fast_const 2)
  have hx : TableBits (fun _ : ℕ => id) := fun {_} hi => hi
  refine ⟨hn,hw,nplus (fast_const 2) (diffFee_fast hw),?_,diffWord_fast hk hu⟩
  exact concat_fast (fast_const 2) firstPair_fast (diffRows_fast hk hz hu hx
    (fun {_} hi => nplus hu hi))

theorem addMap_cost : IsPolynomial (fun L => (addMap L).count) :=
  (const 1).add ((const 9).mul width_cost)

theorem subMap_cost : IsPolynomial (fun L => (subMap L).count) :=
  (const 2).add (width_cost.add (addMap_cost.add addMap_cost))

end MainDag

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan History
section

/-! # Both directional histories restart at the exact list boundaries -/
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

open CBuildScan (Good first route rank_range position position_rank)
open CBuildLists (chain)
open CFourKernel (rank)

def positiveAdvance (z : SiteInfo L) (b : Bool) (q : SlotState L) : Half L :=
  ((z,if b then positiveStep q z else first L z),
    if b then route L (q,z) else fun _ _ => false)

def positiveZero (L : ℕ) : Half L :=
  (((0,fun _ => 0),CBuildScan.blank L),fun _ _ => false)

noncomputable def positiveHistory (x : RawInput m L) (b : Bool) : ℕ → Half L
  | 0 => positiveZero L
  | k+1 =>
    let u := CBuildScan.feed b (chain m L b x) k
    positiveAdvance u.1 u.2 (positiveHistory x b k).1.2

def positiveContexts (x : RawInput m L) (i : Fin m) (b : Bool) : Half L :=
  positiveHistory x b (rank b i+1)

theorem positiveContexts_eq (x : RawInput m L) (i : Fin m) (b : Bool) :
    positiveContexts x i b =
      positiveAdvance (chain m L b x i).1 (chain m L b x i).2
        (positiveHistory x b (rank b i)).1.2 := by
  rw [positiveContexts,positiveHistory,CBuildScan.feed_rank]

open COneLaw (Lists)
open CBuildLists (sites encoded flag encoded_tick encoded_powers link rank_prev Valid)
open CBuildScan (first_good route_good)

variable (p : Lists m n) (hN : 32*n ≤ 2^L) (a : Fin p.count)
theorem positiveGood (b : Bool) (i : Fin (p.len a)) :
    Good (sites p hN a) b i (positiveContexts (encoded p L) (p.ix ⟨a,i⟩) b).1.2 := by
  induction h : rank b i generalizing i with
  | zero =>
    rw [positiveContexts_eq,flag,h]
    exact first_good _ h (encoded_tick p hN a i b) (encoded_powers p hN a i b)
  | succ r ih =>
    obtain ⟨j,hj⟩ := rank_prev b i (by omega)
    rw [positiveContexts_eq,flag,decide_eq_true (show 0<rank b i by omega),link p a b hj]
    exact positiveStep_good _ (ih j (by omega)) hj (encoded_tick p hN a i b)
      (encoded_powers p hN a i b)

theorem positiveValid (i : Fin (p.len a)) :
    Valid (sites p hN a) i (positiveContexts (encoded p L) (p.ix ⟨a,i⟩)) := by
  intro b
  have he := positiveGood p hN a b i
  rw [positiveContexts_eq] at he
  rw [positiveContexts_eq]
  refine ⟨encoded_tick p hN a i b,encoded_powers p hN a i b,he,?_,?_⟩
  · intro j hij t r
    simp only [positiveAdvance,flag,decide_eq_true (show 0 < rank b i by omega),
      if_true,link p a b hij]
    exact route_good _ (positiveGood p hN a b j) (i := i) (by omega)
      (encoded_tick p hN a i b) t r
  intro hi t r
  simp [positiveAdvance,flag,hi]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Ports
section

/-! # Exact binary wire order of both matrix coordinates -/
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
open CTwoRound (wide)
open CTwoRoundWords (scale State num)
open CTwoRoundMatrix (triple)

def pmPorts (n r w i : ℕ) := wordAt (n+(r*(2*w+4))*i) (2*w+4)
def pmWrite (r w : ℕ) (D : PMat) :=
  interleave (r*(2*w+4)) (fun i => interleave (2*w+4) (D i))

theorem pmPorts_before (n r w : ℕ) :
    PMReady (n+pmWidth r w) r (2*w+4) (pmPorts n r w) := by
  intro i hi
  apply lift_bank (wordAt_before _ _ _)
  rw [Nat.add_assoc,← Nat.mul_succ,pmWidth,Nat.mul_comm r (r*(2*w+4))]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

theorem pmPorts_read {M : CTwoRound.M (Fin r) w} (hx : AtBits v n (pmBits M)) :
    PMRead v (pmPorts n r w) M := by
  intro i j
  have hp : AtBits v (n+(r*(2*w+4))*i.val) (code (Packed.mk (M i))) :=
    packed_at (P:=Packed.mk (fun k : Fin r => Packed.mk (M k))) hx i
  exact stores_code.mpr (packed_at hp j)

theorem pmWrite_safe (hh : PMReady n r (2*w+4) D) :
    Accepts n (pmWidth r w) (pmWrite r w D) :=
  interleave_safe (fun i hi => interleave_safe (hh i hi))

theorem pmWrite_read {M : CTwoRound.M (Fin r) w} (hh : PMRead v D M) :
    Reads v (pmWrite r w D) (pmBits M) :=
  reads_packed (x:=Packed.mk (fun i : Fin r => Packed.mk (M i)))
    (Z:=fun i => interleave (2*w+4) (D i)) (fun i =>
      reads_packed (x:=Packed.mk (M i)) (Z:=D i.val) (fun j => stores_code.mp (hh i j)))

theorem pmPorts_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    PMFast (fun q => pmPorts (l q) (f q) (e q)) :=
  fun {_} hi {_} hj {_} hb =>
    wordAt_fast (nplus hl (nprod (nprod hf (pmWordWidth_fast he)) hi)) (pmWordWidth_fast he) hj hb

theorem pmWrite_fast (hf : Fast f) (he : Fast e) (hd : PMFast D') :
    TableBits (fun q => pmWrite (f q) (e q) (D' q)) :=
  fun {_} hi => interleave_fast (nprod hf (pmWordWidth_fast he))
    (fun {_} hj => interleave_fast (pmWordWidth_fast he) (hd hj)) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Width
section

/-! # A single short register width suffices for signed factors and the entire product -/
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

def rfSpan (a b : ℕ) := b+2*(a+1)
def rfWidth (a b p : ℕ) := judgeWidth 1 (rfSpan a b) p

theorem rfSpan_cap (hn : n<2^a) (b : ℕ) :
    2^b*(2*n+1)*(2*n+1) ≤ 2^rfSpan a b := by
  have hm : 2*n+1 ≤ 2^(a+1) := by rw [pow_succ];omega
  rw [rfSpan,Nat.mul_comm 2 (a+1),pow_add,pow_mul,sq, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hm)

theorem rfWidth_large (a b p : ℕ) :
    3<rfWidth a b p ∧ a≤rfWidth a b p ∧ p≤rfWidth a b p ∧ rfSpan a b < rfWidth a b p-1 := by
  simp only [rfWidth,judgeWidth,rfSpan,Nat.mul_one]
  omega

structure StripWidth (n b w : ℕ) : Prop where
  size : 3<w
  bound : 2^b*(2*n+1)*(2*n+1)<2^(w-1)

theorem rfWidth_fit (hn : n<2^a) (b p : ℕ) :
    StripWidth n b (rfWidth a b p) :=
  ⟨(rfWidth_large _ _ _).1,(rfSpan_cap hn b).trans_lt
    (Nat.pow_lt_pow_of_lt (by decide) (rfWidth_large _ _ _).2.2.2)⟩

theorem StripWidth.mid (hw : StripWidth n b w) : 2^b*(2*n+1)<2^(w-1) :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans_lt hw.bound

theorem StripWidth.short (hw : StripWidth n b w) : 2*n+1<2^(w-1) :=
  (Nat.le_mul_of_pos_left _ (by positivity : 0<2^b)).trans_lt hw.mid

theorem rfDivide_step (hw : StripWidth n b w) (hv : StripTape n V)
    (hy : r≤2*n) (hj : j<n) :
    (ElementaryRatio.division 0
      (BitVec.ofInt w ((rfAcc V r b j:ℤ)*rfNumPart (V j) r),
       BitVec.ofInt w (rfDenPart (V j) r))).2.toNat = rfAcc V r b (j+1) := by
  have hx := hv.small j hj
  have hu : (rfNumPart (V j) r).natAbs ≤ 2*n+1 := by unfold rfNumPart;split <;> omega
  have hd : (rfDenPart (V j) r).natAbs ≤ 2*n+1 := by unfold rfDenPart;split <;> omega
  rw [rfAcc]
  apply rfDivide (by have := hw.size;omega)
  · rw [SmallInt,Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul (rfAcc_bound hv r b hj.le) hu).trans_lt hw.bound
  exact hd.trans_lt hw.short

theorem rfAcc_fits (hw : StripWidth n b w) (hv : StripTape n V)
    (y : ℕ) (hj : j≤n) : rfAcc V y b j < 2^w :=
  (rfAcc_bound hv y b hj).trans_lt (hw.mid.trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.sub_le _ _)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Home TM
section

/-! # One generator for all diagonal matrix entries -/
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

variable {i' j' : ℕ → ℕ}

theorem poDegree_eq {a b : ∀ q, Deg (l q)}
    (ha : Fast (fun q => (a q).val)) (hb : Fast (fun q => (b q).val)) :
    Fast (fun q => decide (a q=b q)) := by
  apply poDecide (p':=fun q => (a q).val = (b q).val) (nat_eq.comp (ha.pair hb))
  intro q
  exact Fin.ext_iff

theorem poNone_fast (hl : Fast l) :
    Fast (fun q => (positiveIndex (L:=l q) none).val) :=
  nprod (nplus hl (fast_const 1)) (fast_const 3)

namespace PositiveWeights
variable (B : PositiveWeights)

theorem home_print (hl : Small l) (h : Option Bool) (hi : Fast i') (hj : Fast j') :
    BinaryPrinted (fun q => B.home (l q) h (i' q) (j' q)) := by
  have he := hl.binary
  have hi₀ := nat_eq.comp (hi.pair (fast_const 0))
  have hj₀ := nat_eq.comp (hj.pair (fast_const 0))
  have hi₃ := nat_lt.comp (hi.pair (fast_const 3))
  have hj₃ := nat_lt.comp (hj.pair (fast_const 3))
  have hzero := poZero_print he
  have hone := poOne_print he
  have hc := poBit_fast hi
  have hd := poBit_fast hj
  have hu := poSide_fast he hi
  have hv := poSide_fast he hj
  have hs := poSlot_fast he hi
  have ht := poSlot_fast he hj
  have ha := poDegree_fast he hi
  have hb := poDegree_fast he hj
  unfold home
  refine poChoose (p':=fun q => i' q=0) hi₀ ?_ ?_
  · exact poChoose (p':=fun q => j' q=0) hj₀ hzero
      (poChoose (p':=fun q => j' q<3) hj₃ (poVote_print he h hd) hzero)
  refine poChoose (p':=fun q => i' q<3) hi₃ ?_ ?_

  · exact poChoose (p':=fun q => j' q=0) hj₀ (poMinus_print he (B.base_print hl hc))
      (poChoose (p':=fun q => j' q<3) hj₃ (poChoose (poBool_eq hc hd) hone hzero)
        (poMinus_print he (B.coeff_print hl hc hv ht hb)))
  exact poChoose (p':=fun q => j' q=0) hj₀
    (poChoose (poSlot_eq hs (poNone_fast he)) (poInitial_print he hu ha) hzero)
    (poChoose (p':=fun q => j' q<3) hj₃ hzero
      (poChoose (poAnd (poBool_eq hu hv) (poAnd (poSlot_eq hs ht) (poDegree_eq ha hb))) hone hzero))

end PositiveWeights

end FourierSchur.SmallUniform

end
end

-- Main Dag Euler
section

/-! Exact dyadic floors of exp(1). The partial sum through n has denominator dividing n!, and its positive remainder is strictly below one unit of that denominator. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6700
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.SmallUniform
open Model EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt)
open BitCircuit (code width)
open NandCompiler (join)
open ElementaryFixed (W C quant mul cmul ofNatWord)
open ElementarySize (IsPolynomial const index)
open LinearOccupationOracle (precision depth evaluator)
open LinearOccupationDAG (Aux Input)
open scoped Classical
namespace MainDag
variable {n m p k l i b κ : ℕ} {N M P K L B J : ℕ → ℕ}

def partialE (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n+1), 1 / (i.factorial:ℝ)

theorem partialE_int (n : ℕ) : ∃ m : ℤ, partialE n * n.factorial = (m:ℝ) := by
  induction n with
  | zero => exact ⟨1,by simp [partialE]⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨m*(n+1)+1,?_⟩
    have hf : (0:ℝ) < (n+1).factorial := by exact_mod_cast Nat.factorial_pos _
    rw [partialE,Finset.sum_range_succ,add_mul,one_div,inv_mul_cancel₀ hf.ne']
    change partialE n * ((n+1).factorial:ℝ) + 1 = _
    rw [Nat.factorial_succ]
    push_cast
    rw [mul_comm ((n:ℝ)+1),← mul_assoc,hm]

theorem partialE_floor (hn : 2 ≤ n) :
    ⌊Real.exp 1 * (n.factorial:ℝ)⌋ = ⌊partialE n * n.factorial⌋ := by
  obtain ⟨m,hm⟩ := partialE_int n
  rw [hm,Int.floor_intCast,Int.floor_eq_iff,← hm]
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos _
  constructor
  · apply mul_le_mul_of_nonneg_right _ hf.le
    simpa [partialE] using Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) (n+1)
  have h := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 1) le_rfl (Nat.succ_pos n)
  simp only [one_pow] at h
  apply (mul_le_mul_of_nonneg_right h hf.le).trans_lt
  rw [add_mul]
  apply add_lt_add_right
  rw [Nat.factorial_succ]
  push_cast
  have he : (2:ℝ) ≤ n := by exact_mod_cast hn
  field_simp
  nlinarith

theorem pow_factor (n : ℕ) : 2^n ∣ (2*n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ 2 n,Nat.factorial_succ,Nat.factorial_succ]
    rw [mul_comm (2^n)]
    exact mul_dvd_mul (show 2 ∣ 2*n+2 from dvd_add (dvd_mul_right 2 n) (dvd_refl _))
      (dvd_mul_of_dvd_right ih _)

theorem scaled_floor (p : ℕ) :
    ⌊Real.exp 1 * (2:ℝ)^p⌋ = ⌊partialE (2*(p+1)) * (2:ℝ)^p⌋ := by
  let n := 2*(p+1)
  have hd : 2^p ∣ n.factorial :=
    dvd_trans (pow_dvd_pow 2 (Nat.le_succ p)) (pow_factor (p+1))
  obtain ⟨a,ha⟩ := hd
  have h0 : a ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at ha
    exact Nat.factorial_ne_zero n ha
  have h := partialE_floor (n:=n) (by unfold n; omega)
  rw [ha,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,← mul_assoc] at h
  exact (Int.mul_natCast_floor_div_cancel h0 _).symm.trans
    ((congrArg (fun i : ℤ => i / (a:ℤ)) h).trans (Int.mul_natCast_floor_div_cancel h0 _))

end MainDag

end FourierSchur.SmallUniform

end
end

-- Main Dag Mul
section

/-! A double-width signed product followed by the fixed-point arithmetic shift. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6700
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.SmallUniform
open Model EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt)
open BitCircuit (code width)
open NandCompiler (join)
open ElementaryFixed (W C quant mul cmul ofNatWord)
open ElementarySize (IsPolynomial const index)
open LinearOccupationOracle (precision depth evaluator)
open LinearOccupationDAG (Aux Input)
open scoped Classical
namespace MainDag
variable {n m p k l i b κ : ℕ} {N M P K L B J : ℕ → ℕ}

open PositiveElementary (package initial_fast signedSlice_stores mulFee_poly)
def wordMul (L : ℕ) : BinaryMap (widthOf L + widthOf L) (widthOf L) :=
  let n := widthOf L+widthOf L
  let d := 2*widthOf L+2
  let hl : Accepts (n+2) (widthOf L) id := fun _ hi => hi.trans_le (by unfold n; omega)
  let hr : Accepts (n+2) (widthOf L) (fun i => widthOf L+i) :=
    fun i hi => (Nat.add_lt_add_left hi (widthOf L)).trans_le (Nat.le_add_right ..)
  package (L) (mul_safe (by omega : n < n+2)
    (signHigh_safe (width_pos L) hl d) (signHigh_safe (width_pos L) hr d))
    (beyond_safe (a:=L) (mul_before (n+2) d) (by unfold d widthOf; omega))

theorem wordMul_run (L : ℕ) (x y : W L) :
    ComputesBits (wordMul L) (join (code x) (code y)) (code (mul x y)) := by
  intro v hxy h
  obtain ⟨hf,hm⟩ := concat_run h
  obtain ⟨hx,hy⟩ := at_join.mp hxy
  rw [Nat.zero_add] at hy
  have hz := firstPair_run hf
  have ha := signHigh_stores (width_pos L) (stores_code.mpr (reads_seq hx)) (2*widthOf L+2)
  have hb := signHigh_stores (width_pos L) (stores_code.mpr (reads_at hy)) (2*widthOf L+2)
  have hh := signedSlice_stores (b:=L) (d:=widthOf L) (by unfold widthOf; omega) (mul_run hz ha hb hm)
  rw [ElementaryBits.signed_mul (w:=widthOf L) x y] at hh
  exact stores_code.mp hh

theorem wordMul_print_fast {L : ℕ → ℕ} (hL : Fast L) :
    BinaryPrinted (fun a => wordMul (L a)) := by
  have hp := hL
  have hw := nplus (nprod (fast_const 2) hp) (fast_const 4)
  have hd := nplus (nprod (fast_const 2) hw) (fast_const 2)
  have he := hw.comp TMPair.unpair.fst
  have hg := hp.comp TMPair.unpair.fst
  have hz := nplus he he
  have hl := nplus hz (fast_const 2)
  have ht := hd.comp TMPair.unpair.fst
  refine ⟨nplus (fast_const 2) (mulFee_fast hd),?_,?_⟩
  · intro j hj
    exact concat_fast (fast_const 2) firstPair_fast
      (mulRows_fast hl hz ht (signHigh_fast he initial_fast)
        (signHigh_fast he (S:=fun a i => widthOf (L a.unpair.1) + i) (fun {_} hi => nplus he hi))) hj
  · intro j hj
    exact beyond_fast hg (mulWord_fast hl ht) hj

theorem wordMul_print {L : ℕ → ℕ} (hL : Small L) :
    BinaryPrinted (fun a => wordMul (L a)) :=
  wordMul_print_fast hL.binary

theorem wordMul_cost : IsPolynomial (fun L => (wordMul L).count) :=
  (const 2).add (mulFee_poly (((const 2).mul width_cost).add (const 2)))

end MainDag

end FourierSchur.SmallUniform

end
end
