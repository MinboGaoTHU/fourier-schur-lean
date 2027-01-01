import FourierSchur.Uniformity.RefinementEnvelope
import FourierSchur.Uniformity.PositiveVariableMiddleDecode
import FourierSchur.CircuitPrimitives.SmallAmplify
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.TensorPowers.ControlledTransform

-- Small Uniform Chronology Positive Matrix Difference
section

/-! # Two diagonal subtractions, followed by signed extension -/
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

def pmDiffFee (r w : ℕ) := pmFee r (diffFee w)
def pmDBank (n r w i j : ℕ) := diffWord (pmAt n r (diffFee w) i j) w
def pmDiff (n z r w : ℕ) (D E : PMat) :=
  pmGrid r (diffFee w) (fun i j => diffRows (pmAt n r (diffFee w) i j) z w (D i j) (E i j))

theorem pmDiff_before (n r w : ℕ) :
    PMReady (n+pmDiffFee r w) r w (pmDBank n r w) :=
  pmGrid_before (fun _ _ _ _ => diff_before _ _)

theorem pmDiff_safe (hz : z+2≤n) (hd : PMReady n r w D) (he : PMReady n r w E) :
    Live n (pmDiffFee r w) (pmDiff n z r w D E) := by
  apply pmGrid_safe
  intro i hi j hj
  have hp := pmAt_le n r (diffFee w) i j
  exact diff_safe (hz.trans hp) ((hd i hi j hj).weaken hp) ((he i hi j hj).weaken hp)

theorem pmDiff_run (hz : FixedPair v z) (hd : PMRead v D M) (he : PMRead v E U)
    (hr : Runs n (pmDiffFee r w) (pmDiff n z r w D E) v) :
    PMRead v (pmDBank n r w) (fun i j => M i j - U i j) :=
  fun i j => diff_run hz (hd i j) (he i j) (pmGrid_run hr i j)

theorem pmDiffFee_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmDiffFee (f q) (e q)) := pmFee_fast hf (diffFee_fast he)

theorem pmDBank_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    PMFast (fun q => pmDBank (l q) (f q) (e q)) :=
  fun {_} hi {_} hj {_} hb => diffWord_fast (pmAt_fast hl hf (diffFee_fast he) hi hj) he hb

theorem pmDiff_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e)
    (hd : PMFast D') (hx : PMFast E') :
    TableRows (fun q => pmDiff (l q) (g q) (f q) (e q) (D' q) (E' q)) :=
  fun {_} ht => pmGrid_fast hf (diffFee_fast he)
    (fun {_ _} hi hj => diffRows_fast (pmAt_fast hl hf (diffFee_fast he) hi hj)
      hg he (hd hi hj) (hx hi hj)) ht

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Law
section

/-! # Exact agreement with the normalized conditional branch law, including dead branches -/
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

open StripLaw (pool branch next_mem mem_pool content_separates branch_sum)

theorem rfTape_partial (ha : rfSeparated A) {c : Cell μ} (hc : c∈A) :
    rfPartial (rfTape A) (rfCode c) n =
      ∏ e ∈ A.erase c, (1+((content e:ℝ)-content c)⁻¹) := by
  let f := fun i => rfFactor (rfTape A i) (rfCode c)
  have hs : A.image rfIndex ⊆ Finset.range n := by
    intro i hi
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (rfIndex_lt e)
  change (∏ i ∈ Finset.range n,f i) = _
  rw [← Finset.prod_subset hs (show ∀ i∈Finset.range n,i∉A.image rfIndex → f i=1 by
    intro i _ hi
    have he := not_ne_iff.mp (mt (rfTape_nonzero _ _).mp hi)
    simp [f,he,rfFactor]),Finset.prod_image rfIndex_injective.injOn,
    ← Finset.mul_prod_erase A (fun i => f (rfIndex i)) hc,
    show f (rfIndex c)=1 by simp [f,rfTape_apply hc,rfFactor],one_mul]
  refine Finset.prod_congr rfl fun e he => ?_
  obtain ⟨hne,hE⟩ := Finset.mem_erase.mp he
  have ht : rfCode e ≠ rfCode c := by
    intro h
    have hu := congrArg (fun k : ℕ => (k:ℝ)) h
    rw [rfCode_real,rfCode_real] at hu
    exact hne (ha hE hc (add_right_cancel hu))
  rw [show f (rfIndex e) = _ from congrArg (fun k => rfFactor k (rfCode c)) (rfTape_apply hE),
    rfFactor,if_neg (not_or.mpr ⟨(rfCode_positive _).ne',ht⟩),
    rfCode_real,rfCode_real,add_sub_add_right_eq_sub]

theorem rfTape_probability (ha : rfSeparated A) {c : Cell μ} (hc : c∈A) :
    rfProb (rfTape A) n (rfTape A (rfIndex c)) = branch A c := by
  rw [rfTape_apply hc,rfProb,if_neg (rfCode_positive _).ne',rfTape_count,
    rfTape_partial ha hc,StripLaw.branch,div_eq_inv_mul]

theorem rfTape_amplitude (ha : rfSeparated A) {c : Cell μ} (hc : c∈A) :
    rfAmp (rfTape A) n (rfIndex c) = Real.sqrt (branch A c) :=
  congrArg Real.sqrt (rfTape_probability ha hc)

theorem rfTape_column (ha : rfSeparated A) (hp : A.Nonempty) (hn : n<2^a) :
    StripColumn n a (rfTape A) := by
  refine ⟨rfTape_valid ha,hn,fun j hj => dif_neg hj.not_gt,?_⟩
  let f := fun i => rfProb (rfTape A) n (rfTape A i)
  have hs : A.image rfIndex ⊆ Finset.range (2^a) := by
    intro i hi
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr ((rfIndex_lt e).trans hn)
  change (∑ i : Fin (2^a),f i.val) = _
  rw [Fin.sum_univ_eq_sum_range f,← Finset.sum_subset hs
    (show ∀ i∈Finset.range (2^a),i∉A.image rfIndex → f i=0 by
      intro i _ hi
      have he := not_ne_iff.mp (mt (rfTape_nonzero _ _).mp hi)
      simp [f,he,rfProb]),Finset.sum_image rfIndex_injective.injOn]
  exact (Finset.sum_congr rfl (fun _ h => rfTape_probability ha h)).trans (branch_sum A hp ha)

theorem rfPool_column (ht : Refines G T) (l : Fin n) :
    StripColumn n (bits n) (rfTape (pool G T l)) :=
  rfTape_column (content_separates G T ht l) ⟨_,next_mem G T ht l⟩ (prefix_digits n)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Static
section

/-! # Fixed-point constants and nonnegative integer embedding -/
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

abbrev poScalar (L : ℕ) := BinaryMap (positiveContextWidth L) (CBuildFixed.w L)

theorem poWidth_pos (L : ℕ) : 0<CBuildFixed.w L := Nat.succ_pos _

def poZero (L : ℕ) : poScalar L :=
  poWire (poWidth_pos L) (X:=fun _ => positiveContextWidth L) (fun _ _ => by dsimp;omega)

def poPower (L j : ℕ) : poScalar L := poWire (poWidth_pos L) (power_safe le_rfl j _)

def poOne (L : ℕ) := poPower L (CBuildFixed.p L)
def poHalf (L : ℕ) := poPower L (CBuildFixed.p L - 1)

theorem poZero_run (x : Context L) :
    ComputesBits (poZero L) (positiveContextBits x) (code (0 : Scalar L)) := by
  apply poWire_run
  exact fun v _ hz => zero_stores hz _

theorem poPower_run (x : Context L) (j : ℕ) :
    ComputesBits (poPower L j) (positiveContextBits x)
      (code (BitVec.ofInt (CBuildFixed.w L) (2^j))) := by
  rw [show (2:ℤ)^j = ((2^j : ℕ):ℤ) by simp,BitVec.ofInt_natCast]
  apply poWire_run
  exact fun v _ hz => power_stores hz _ _

theorem poOne_run (x : Context L) :
    ComputesBits (poOne L) (positiveContextBits x) (code (CBuildBlocks.one L)) :=
  poPower_run x _

theorem poHalf_run (x : Context L) :
    ComputesBits (poHalf L) (positiveContextBits x) (code (CBuildBlocks.half L)) :=
  poPower_run x _

theorem poZero_print (hl : Fast l) : BinaryPrinted (fun q => poZero (l q)) := by
  apply poWire_print
  exact fun {_} _ => (poContextWidth_fast hl).comp TMPair.unpair.fst

theorem poPower_print (hl : Fast l) (he : Fast e) :
    BinaryPrinted (fun q => poPower (l q) (e q)) := by
  apply poWire_print
  intro i hi
  exact powerWord_fast ((poContextWidth_fast hl).comp TMPair.unpair.fst) (he.comp TMPair.unpair.fst) hi

theorem poOne_print (hl : Fast l) : BinaryPrinted (fun q => poOne (l q)) :=
  poPower_print hl (poScale_fast hl)

theorem poHalf_print (hl : Fast l) : BinaryPrinted (fun q => poHalf (l q)) :=
  poPower_print hl (nat_sub.comp ((poScale_fast hl).pair (fast_const 1)))

def poEncode (L n : ℕ) : BinaryMap n (CBuildFixed.w L) :=
  poWire (poWidth_pos L)
    (shifted_safe (z:=n) (by omega) (zeroHigh_safe (z:=n) (by omega)
      ((seq_safe n).weaken (Nat.le_add_right _ _)) _) (CBuildFixed.p L))

theorem poEncode_run (L : ℕ) (x : BitVec n) :
    ComputesBits (poEncode L n) (code x) (code (ElementaryFixed.ofNatWord (CBuildFixed.p L) x)) := by
  unfold ElementaryFixed.ofNatWord
  rw [← CTwoPackFixed.pow_int,← BitVec.shiftLeft_eq_mul_twoPow]
  apply poWire_run
  intro v hv hz
  exact shifted_stores hz (zeroHigh_stores hz (stores_code.mpr (reads_seq hv)) _) _

theorem poEncode_print (hl : Fast l) (hf : Fast f) :
    BinaryPrinted (fun q => poEncode (l q) (f q)) := by
  apply poWire_print
  have hh := hf.comp TMPair.unpair.fst
  intro i hi
  exact shifted_fast hh (poScale_fast (hl.comp TMPair.unpair.fst))
    (zeroHigh_fast hh hh (S:=fun _ => id) (fun {_} h => h)) hi

theorem poEncode_bool (L : ℕ) (b : Bool) :
    ComputesBits (poEncode L 1) (fun _ : Fin 1 => b) (code (if b then CBuildBlocks.one L else 0)) := by
  have h := poEncode_run L (BitVec.ofNat 1 b.toNat)
  have hx : code (BitVec.ofNat 1 b.toNat) = (fun _ : Fin 1 => b) := by
    funext i
    change Fin 1 at i
    obtain rfl := Subsingleton.elim i 0
    cases b <;> rfl
  rw [hx] at h
  convert h using 2
  cases b <;> simp [ElementaryFixed.ofNatWord,CBuildBlocks.one]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Inverse
section

/-! # Uniform construction of the scaled inverse for a Schur complement -/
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

def pmIFee (r w : ℕ) :=
  pmDiffFee r (wide w) + (pmDiffFee r (wide w) + pmDetFee r (pmP r w))
def pmIAt (n r w : ℕ) := n+pmDiffFee r (wide w)+pmDiffFee r (wide w)
def pmINum (n r w : ℕ) := pmNumBank (pmIAt n r w) r (pmP r w)
def pmIDen (n z r w : ℕ) := pmDenWord (pmIAt n r w) z r (pmP r w)
def pmInverse (n z r w : ℕ) (D E F : PMat) :=
  let t := wide w
  let u := pmDiffFee r t
  let a := n+u
  let high := pmHigh (2*w+4)
  concatAt u (pmDiff n z r t (high D) (high E))
    (concatAt u (pmDiff a z r t (pmDBank n r t) (high F))
      (pmDet (pmIAt n r w) z r (pmP r w) (pmHigh t (pmDBank a r t))))

theorem pmInverse_before (hz : z<n) (r w : ℕ) :
    PMReady (n+pmIFee r w) r (pmP r w) (pmINum n r w) ∧
      Accepts (n+pmIFee r w) (pmP r w) (pmIDen n z r w) := by
  rw [pmIFee,← Nat.add_assoc,← Nat.add_assoc]
  exact pmDet_before (hz.trans_le ((Nat.le_add_right ..).trans (Nat.le_add_right ..))) _ _

theorem pmInverse_safe (hz : z+2≤n) (hd : PMReady n r (2*w+4) D)
    (he : PMReady n r (2*w+4) E) (hf : PMReady n r (2*w+4) F) :
    Live n (pmIFee r w) (pmInverse n z r w D E F) := by
  have hw : 0<2*w+4 := by omega
  have ha := Nat.le_add_right n (pmDiffFee r (wide w))
  have hb := ha.trans (Nat.le_add_right _ (pmDiffFee r (wide w)))
  exact concat_safe (pmDiff_safe hz (pmHigh_safe hw hd _) (pmHigh_safe hw he _))
    (concat_safe (pmDiff_safe (hz.trans ha) (pmDiff_before n _ _) ((pmHigh_safe hw hf _).lift ha))
      (pmDet_safe (hz.trans hb) (pmHigh_safe (pmWide_pos w) (pmDiff_before _ _ _) _)))

theorem pmInverse_run {D₀ E₀ F₀ : CTwoRound.M (Fin r) w} (hr : 0<r)
    (hz : FixedPair v z) (hd : PMRead v D D₀) (he : PMRead v E E₀) (hf : PMRead v F F₀)
    (hh : Runs n (pmIFee r w) (pmInverse n z r w D E F) v) :
    PMRead v (pmINum n r w) (CTwoDet.compute (CTwoRoundMatrix.triple D₀ E₀ F₀)).1 ∧
      Stores v (pmIDen n z r w) (CTwoDet.compute (CTwoRoundMatrix.triple D₀ E₀ F₀)).2 := by
  obtain ⟨ha,hb⟩ := concat_run hh
  obtain ⟨hc,ht⟩ := concat_run hb
  have hw : 0<2*w+4 := by omega
  have h₁ := pmDiff_run hz (pmHigh_run hw hd _) (pmHigh_run hw he _) ha
  have h₂ := pmDiff_run hz h₁ (pmHigh_run hw hf _) hc
  have h₃ : PMRead v (pmDBank (n+pmDiffFee r (wide w)) r (wide w)) (CTwoRoundMatrix.triple D₀ E₀ F₀) := by
    intro i j
    rw [CTwoRoundMatrix.triple,CTwoRoundMatrix.triple_word]
    exact h₂ i j
  exact pmCompute_run hr (pmWide_pos w) hz h₃ ht

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Prefix
section

/-! # Positive prefix amplitudes without a choice of representative for prefix classes -/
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

open StripLaw (pool fibre child next_mem mem_pool content_separates branch_sum
  dead_branch mem_fibre prefixProb prefix_step prefix_eq pool_eq)
variable {R : BlockFlow N} {F : ℕ → SYT μ → Space N}

theorem BlockFlow.finite {α : Type} (s : Finset α) {x y : α → Space N}
    (h : ∀ i∈s, R.step (x i) (y i)) : R.step (∑ i∈s,x i) (∑ i∈s,y i) := by
  induction s using Finset.induction_on with
  | empty => simpa using R.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact R.add (h i (Finset.mem_insert_self _ _)) (ih (fun j hj =>
      h j (Finset.mem_insert_of_mem hj)))

def rfPrefix (G : SSYT μ d) (T : SYT μ) (k : ℕ) := Real.sqrt (prefixProb G T k)

theorem rfPrefix_next (ht : Refines G T) {c : Cell μ} (hc : c∈pool G T l)
    (hu : U∈child G T l c) :
    rfPrefix G U (l.val+1) =
      rfPrefix G T l.val * rfAmp (rfTape (pool G T l)) n (rfIndex c) := by
  obtain ⟨hu',huc⟩ := Finset.mem_filter.mp hu
  have ha := ((mem_fibre G T U l.val).mp hu').2
  have he := content_separates G T ht l
  rw [rfTape_amplitude he hc]
  have hn := rfProb_nonneg (rfTape (pool G T l)) n (rfTape (pool G T l) (rfIndex c))
  rw [rfTape_probability he hc] at hn
  rw [rfPrefix,rfPrefix,prefix_step,StripLaw.step,huc,prefix_eq G T U _ ha,
    ← pool_eq G T U l ha,Real.sqrt_mul hn,mul_comm]

theorem rfPrefix_last (ht : Refines G T) :
    rfPrefix G T n = (Canonical.vectors μ G).coeff T := by
  rw [StripLaw.coefficient_product _ T ht,rfPrefix,prefixProb,
    Finset.filter_true_of_mem (fun i _ => i.isLt)]
  exact Real.sqrt_prod _ (fun i _ => (StripLaw.step_pos G T ht i).le)

def StripTransfer (G : SSYT μ d) (l : Fin n) (R : BlockFlow N)
    (F : ℕ → SYT μ → Space N) : Prop :=
  ∀ T, Refines G T → ∃ Y : Cell μ → Space N,
    R.step (F l.val T) (∑ c ∈ pool G T l, (rfAmp (rfTape (pool G T l)) n (rfIndex c):ℂ) • Y c)
      ∧ ∀ c, ∀ U∈child G T l c, Y c=F (l.val+1) U

def StripCompletion (G : SSYT μ d) (k : ℕ) (R : BlockFlow N)
    (F : ℕ → SYT μ → Space N) : Prop :=
  ∀ T, Refines G T → R.step ((rfPrefix G T k:ℂ) • F k T)
    (∑ U ∈ fibre G T k, ((Canonical.vectors μ G).coeff U:ℂ) • F n U)

theorem stripCompletion_last (G : SSYT μ d) (F : ℕ → SYT μ → Space N) :
    StripCompletion G n (BlockFlow.strict []) F := by
  intro T ht
  rw [StripLaw.fibre_top G T ht,Finset.sum_singleton,rfPrefix_last ht]
  rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Access
section

/-! # Direct binary addresses into the two directional scan halves -/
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

variable {c : Bool} {s' t' : ∀ q, Code (l q)} {a' : ∀ q, Deg (l q)} {b' : ℕ → Bool}

def poHead (L : ℕ) (c : Bool) := if c then positiveHalfWidth L else 0

theorem poHead_fit (L : ℕ) (c : Bool) : poHead L c + positiveHalfWidth L ≤ positiveContextWidth L := by
  unfold poHead positiveContextWidth
  split <;> omega

theorem poHead_at {x : Context L} (h : AtBits v 0 (positiveContextBits x)) (c : Bool) :
    AtBits v (poHead L c) (positiveHalfBits (x c)) := by
  cases c
  · exact (at_join.mp h).1
  simpa [poHead] using (at_join.mp h).2

theorem poHead_fast (hl : Fast l) (hb : Fast b') :
    Fast (fun q => poHead (l q) (b' q)) :=
  A2TM.choose (poBool_true hb) (poHalfWidth_fast hl) (fast_const 0)

def poPowerStart (L : ℕ) (b : Bool) (a : Deg L) :=
  poHead L b + (L+2) + positivePowerWidth L*a.val

theorem poPowerStart_fit (L : ℕ) (b : Bool) (a : Deg L) :
    poPowerStart L b a + positivePowerWidth L ≤ positiveContextWidth L := by
  have hu := Nat.mul_le_mul_left (positivePowerWidth L)
    (show a.val+1 ≤ positiveDegrees L from a.isLt)
  rw [Nat.mul_succ,Nat.mul_comm (positivePowerWidth L) (positiveDegrees L)] at hu
  have hh := poHead_fit L b
  unfold positiveHalfWidth positiveSiteWidth at hh
  unfold poPowerStart
  omega

def poReadPower (L : ℕ) (b : Bool) (a : Deg L) :
    BinaryMap (positiveContextWidth L) (positivePowerWidth L) :=
  BinaryMap.slice (Nat.succ_pos _) (poPowerStart L b a) (poPowerStart_fit L b a)

theorem poReadPower_run (x : Context L) (b : Bool) (a : Deg L) :
    ComputesBits (poReadPower L b a) (positiveContextBits x) (code ((x b).1.1.2 a)) := by
  intro v hv _ i
  have hx := (at_join.mp (at_join.mp (at_join.mp (poHead_at hv b)).1).1).2
  change Fin (positivePowerWidth L) at i
  change v (poPowerStart L b a+i.val) = _
  let Z : Fin (positiveDegrees L) → Bits (positivePowerWidth L) :=
    fun j => code ((x b).1.1.2 j)
  change AtBits v (poHead L b + (L+2)) (pack Z) at hx
  rw [poPowerStart,Nat.add_assoc,Nat.add_comm (positivePowerWidth L*a.val)]
  exact (hx (finProdFinEquiv (a,i))).trans (SchurCode.pack_bit Z a i)

theorem poReadPower_print (hl : Fast l) (hb : Fast b') (ha : Fast (fun q => (a' q).val)) :
    BinaryPrinted (fun q => poReadPower (l q) (b' q) (a' q)) :=
  BinaryPrinted.slice (fun _ => Nat.succ_pos _) (fun q => poPowerStart_fit (l q) (b' q) (a' q))
    (nplus (nplus (poHead_fast hl hb) (nplus hl (fast_const 2))) (nprod (poPowerWidth_fast hl) ha))

def poRouteStart (L : ℕ) (b : Bool) (t s : Code L) :=
  poHead L b + (positiveSiteWidth L + positiveStateWidth L) +
    ((positiveIndex s).val+positiveCodes L*(positiveIndex t).val)

theorem poRouteStart_fit (L : ℕ) (b : Bool) (t s : Code L) :
    poRouteStart L b t s + 1 ≤ positiveContextWidth L := by
  have hu := poCell_lt (positiveIndex s).isLt (positiveIndex t).isLt
  have hh := poHead_fit L b
  unfold positiveHalfWidth positiveRouteWidth at hh
  unfold poRouteStart
  omega

def poReadRoute (L : ℕ) (b : Bool) (t s : Code L) : BinaryMap (positiveContextWidth L) 1 :=
  BinaryMap.slice (by decide) (poRouteStart L b t s) (poRouteStart_fit L b t s)

theorem poReadRoute_run (x : Context L) (b : Bool) (t s : Code L) :
    ComputesBits (poReadRoute L b t s) (positiveContextBits x) (fun _ : Fin 1 => (x b).2 t s) := by
  intro v hv _ i
  have hx := (at_join.mp (poHead_at hv b)).2
  obtain rfl := Subsingleton.elim i 0
  let Z : Fin (positiveCodes L) → Bits (positiveCodes L) :=
    fun i j => (x b).2 (positiveCode i) (positiveCode j)
  change AtBits v (poHead L b + (positiveSiteWidth L + positiveStateWidth L)) (pack Z) at hx
  have he := (hx (finProdFinEquiv (positiveIndex t,positiveIndex s))).trans
    (SchurCode.pack_bit Z (positiveIndex t) (positiveIndex s))
  simp only [Z,positiveCode_index] at he
  exact he

theorem poReadRoute_print (hl : Fast l) (hb : Fast b')
    (ht : Fast (fun q => (positiveIndex (t' q)).val))
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    BinaryPrinted (fun q => poReadRoute (l q) (b' q) (t' q) (s' q)) :=
  BinaryPrinted.slice (fun _ => by decide) (fun q => poRouteStart_fit (l q) (b' q) (t' q) (s' q))
    (nplus (nplus (poHead_fast hl hb) (nplus (poSiteWidth_fast hl) (poStateWidth_fast hl)))
      (nplus hs (nprod (poCodes_fast hl) ht)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Inverse TM
section

/-! # Printing the inverse computation and both ports -/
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

theorem pmIFee_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmIFee (f q) (e q)) := by
  have hd := pmDiffFee_fast hf (pmWide_fast he)
  exact nplus hd (nplus hd (pmDetFee_fast hf (pmP_fast hf he)))

theorem pmIAt_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmIAt (l q) (f q) (e q)) := by
  have hd := pmDiffFee_fast hf (pmWide_fast he)
  exact nplus (nplus hl hd) hd

theorem pmINum_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    PMFast (fun q => pmINum (l q) (f q) (e q)) :=
  fun {_} hi {_} hj {_} hb =>
    pmNumBank_fast (pmIAt_fast hl hf he) hf (pmP_fast hf he) hi hj hb

theorem pmIDen_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e) :
    TableBits (fun q => pmIDen (l q) (g q) (f q) (e q)) :=
  fun {_} hi => pmDenWord_fast (pmIAt_fast hl hf he) hg hf (pmP_fast hf he) hi

theorem pmInverse_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e)
    (hd : PMFast D') (hx : PMFast E') (hy : PMFast F') :
    TableRows (fun q => pmInverse (l q) (g q) (f q) (e q) (D' q) (E' q) (F' q)) := by
  intro i hi
  have ht := pmWide_fast he
  have hw := pmWordWidth_fast he
  have hm := pmDiffFee_fast hf ht
  have ha := nplus hl hm
  exact concat_fast hm (pmDiff_fast hl hg hf ht (pmHigh_fast hw hd) (pmHigh_fast hw hx))
    (concat_fast hm (pmDiff_fast ha hg hf ht (pmDBank_fast hl hf ht) (pmHigh_fast hw hy))
      (pmDet_fast (pmIAt_fast hl hf he) hg hf (pmP_fast hf he)
        (pmHigh_fast ht (pmDBank_fast ha hf ht)))) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Completion
section

/-! # Coherent completion from any prefix by descending induction over the true refinement fibres -/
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

open StripLaw (pool fibre child next_mem mem_pool content_separates branch_sum
  dead_branch mem_fibre prefixProb prefix_step prefix_eq pool_eq)
variable {R : BlockFlow N} {F : ℕ → SYT μ → Space N}

theorem stripCompletion_step {S : BlockFlow N} (hr : StripTransfer G l R F)
    (hs : StripCompletion G (l.val+1) S F) :
    StripCompletion G l.val (R.joinStep S) F := by
  intro T ht
  obtain ⟨Y,hy,he⟩ := hr T ht
  have hm : ∀ U∈fibre G T l.val, U.val.symm l ∈ pool G T l := by
    intro U hu
    obtain ⟨hur,hag⟩ := (mem_fibre G T U _).mp hu
    rw [pool_eq G T U l hag]
    exact next_mem _ _ hur _
  refine ⟨_,R.scale (rfPrefix G T l.val:ℂ) hy,?_⟩
  rw [Finset.smul_sum,← Finset.sum_fiberwise_of_maps_to
    (g:=fun U : SYT μ => U.val.symm l) hm]
  apply BlockFlow.finite
  intro c hc
  change S.step _ (∑ U∈child G T l c, ((Canonical.vectors μ G).coeff U:ℂ) • F n U)
  rcases (child G T l c).eq_empty_or_nonempty with h|⟨U,hU⟩
  · rw [h,Finset.sum_empty,rfTape_amplitude (content_separates G T ht l) hc,
      dead_branch G T ht l c hc h,Real.sqrt_zero,Complex.ofReal_zero,zero_smul,smul_zero]
    exact S.zero
  have hu := ((mem_fibre G T U _).mp (Finset.mem_filter.mp hU).1).1
  rw [StripLaw.child_eq G T l c U hU,he c U hU,smul_smul,← Complex.ofReal_mul,
    ← rfPrefix_next ht hc hU]
  exact hs U hu

theorem stripCompletion_first (hr : StripCompletion G 0 R F) :
    R.step (F 0 (Tableaux.standardize G))
      (∑ U, ((Canonical.vectors μ G).coeff U:ℂ) • F n U) := by
  have h := hr _ (Tableaux.standardize_refines G)
  have hp : ∀ T, rfPrefix G T 0=1 := by simp [rfPrefix,prefixProb]
  rw [hp,Complex.ofReal_one,one_smul] at h
  refine Eq.mp (congrArg (fun v => R.step (F 0 (Tableaux.standardize G)) v) ?_) h
  apply Finset.sum_subset (Finset.subset_univ _)
  intro U _ hu
  have hn : ¬Refines G U := fun hr => hu ((mem_fibre _ _ _ _).mpr
    ⟨hr,fun j hj => (Nat.not_lt_zero _ hj).elim⟩)
  rw [(Canonical.vectors μ G).support U hn,Complex.ofReal_zero,zero_smul]

def refinementLoop (n k : ℕ) (H : ℕ → Circuit N) :=
  (List.range' k (n-k)).flatMap H

theorem refinementLoop_next (H : ℕ → Circuit N) (hk : k<n) :
    refinementLoop n k H = H k ++ refinementLoop n (k+1) H := by
  rw [refinementLoop,show n-k=n-(k+1)+1 by omega,List.range'_succ,List.flatMap_cons]
  rfl

theorem refinementLoop_last (n : ℕ) (H : ℕ → Circuit N) : refinementLoop n n H = [] := by
  simp [refinementLoop]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Cells
section

/-! # Local coefficient words and reading the scan powers and transport bits -/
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

variable {c' : ℕ → Bool} {s' t' : ∀ q, Code (l q)} {a' : ∀ q, Deg (l q)}

def poMinus (M : poScalar L) : poScalar L := (poNeg (poWidth_pos L)).comp M

theorem poMinus_run {M : poScalar L} {x : Context L} {y : Scalar L}
    (h : ComputesBits M (positiveContextBits x) (code y)) :
    ComputesBits (poMinus M) (positiveContextBits x) (code (0-y)) :=
  (poNeg_run (poWidth_pos L) y).comp h

theorem poMinus_print (hl : Fast l) {M : ∀ q, poScalar (l q)} (h : BinaryPrinted M) :
    BinaryPrinted (fun q => poMinus (M q)) :=
  (poNeg_print (poWidth_fast hl) (fun _ => poWidth_pos _)).comp h (poContextWidth_fast hl)
    (poWidth_fast hl)

def poInitial (L : ℕ) (c : Bool) (a : Deg L) : poScalar L :=
  poMinus ((poEncode L (positivePowerWidth L)).comp (poReadPower L c a))

def poRoute (L : ℕ) (c : Bool) (t s : Code L) : poScalar L :=
  poMinus ((poEncode L 1).comp (poReadRoute L c t s))

theorem poInitial_run (x : Context L) (c : Bool) (a : Deg L) :
    ComputesBits (poInitial L c a) (positiveContextBits x)
      (code (0 - ElementaryFixed.ofNatWord (CBuildFixed.p L) ((x c).1.1.2 a))) :=
  poMinus_run ((poEncode_run L _).comp (poReadPower_run x c a))

theorem poRoute_run (x : Context L) (c : Bool) (t s : Code L) :
    ComputesBits (poRoute L c t s) (positiveContextBits x)
      (code (if (x c).2 t s then 0 - CBuildBlocks.one L else 0)) := by
  have hh := poMinus_run ((poEncode_bool L _).comp (poReadRoute_run x c t s))
  cases he : (x c).2 t s <;> simpa [he,poRoute] using hh

theorem poInitial_print (hl : Fast l) (hc : Fast c') (ha : Fast (fun q => (a' q).val)) :
    BinaryPrinted (fun q => poInitial (l q) (c' q) (a' q)) :=
  poMinus_print hl ((poEncode_print hl (poPowerWidth_fast hl)).comp (poReadPower_print hl hc ha)
    (poContextWidth_fast hl) (poPowerWidth_fast hl))

theorem poRoute_print (hl : Fast l) (hc : Fast c')
    (ht : Fast (fun q => (positiveIndex (t' q)).val))
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    BinaryPrinted (fun q => poRoute (l q) (c' q) (t' q) (s' q)) :=
  poMinus_print hl ((poEncode_print hl (fast_const 1)).comp (poReadRoute_print hl hc ht hs)
    (poContextWidth_fast hl) (fast_const 1))

theorem poMinus_count (M : poScalar L) :
    (poMinus M).count = M.count + (2+wordOpFee .diff (CBuildFixed.w L)) := rfl

theorem poInitial_count (L : ℕ) (c : Bool) (a : Deg L) :
    (poInitial L c a).count = 2 + (2+wordOpFee .diff (CBuildFixed.w L)) := rfl

theorem poRoute_count (L : ℕ) (c : Bool) (t s : Code L) :
    (poRoute L c t s).count = 2 + (2+wordOpFee .diff (CBuildFixed.w L)) := rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Accum
section

/-! # Explicit left-to-right merging of live representative and moment registers -/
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

open CBuildScan (hit total)

abbrev PositiveSlot (L : ℕ) := Bool × SiteInfo L

def positiveClamp (h : 0<n) (i : ℕ) : Fin n := ⟨min i (n-1),by omega⟩
theorem positiveClamp_eq (h : 0<n) (i : Fin n) : positiveClamp h i.val=i := by
  exact Fin.ext (min_eq_left (by omega))

def positiveSlot (L i : ℕ) := positiveCode (positiveClamp (Nat.succ_pos _) i : Fin (positiveCodes L))
theorem positiveSlot_eq (i : Fin (positiveCodes L)) : positiveSlot L i.val=positiveCode i := by
  rw [positiveSlot,positiveClamp_eq]

def positiveEmpty (z : SiteInfo L) : PositiveSlot L := (false,z.1,fun _ => 0)

def positiveMerge (b : Bool) (x y : PositiveSlot L) : PositiveSlot L :=
  if b then (true,x.2.1,fun a => y.2.2 a + x.2.2 a) else y

noncomputable def positiveAccum (q : SlotState L) (z : SiteInfo L) (t : Code L) : ℕ → PositiveSlot L
  | 0 => positiveEmpty z
  | i+1 => positiveMerge (hit L (q,z) t (positiveSlot L i)) (q (positiveSlot L i))
      (positiveAccum q z t i)

def positiveStep (q : SlotState L) (z : SiteInfo L) : SlotState L :=
  fun t => if t=none then (true,z) else positiveAccum q z t (positiveCodes L)

theorem positiveAccum_spec (q : SlotState L) (z : SiteInfo L) (t : Code L) (u : ℕ) :
    ((∀ i<u, hit L (q,z) t (positiveSlot L i)=false) ∧ positiveAccum q z t u=positiveEmpty z) ∨
    ∃ s, hit L (q,z) t s=true ∧ (positiveAccum q z t u).1=true ∧
      (positiveAccum q z t u).2.1=(q s).2.1 := by
  induction u with
  | zero => exact Or.inl ⟨fun i hi => by omega,rfl⟩
  | succ u ih =>
    rw [positiveAccum,positiveMerge]
    cases he : hit L (q,z) t (positiveSlot L u)
    · rw [if_neg Bool.false_ne_true]
      rcases ih with ⟨hh,hu⟩|hh
      · left
        refine ⟨?_,hu⟩
        intro i hi
        by_cases h : i=u
        · rwa [h]
        exact hh i (by omega)
      exact Or.inr hh
    rw [if_pos rfl]
    exact Or.inr ⟨_,he,rfl,rfl⟩

theorem positiveAccum_total (q : SlotState L) (z : SiteInfo L) (t : Code L) (a : Deg L) :
    (positiveAccum q z t (positiveCodes L)).2.2 a = total L (q,z) t a := by
  let F (s : Code L) := if hit L (q,z) t s then (q s).2.2 a else 0
  have he (u : ℕ) : (positiveAccum q z t u).2.2 a =
      ∑ i ∈ Finset.range u, F (positiveSlot L i) := by
    induction u with
    | zero => simp [positiveAccum,positiveEmpty]
    | succ u ih =>
      rw [positiveAccum,positiveMerge,Finset.sum_range_succ,← ih]
      unfold F
      split <;> simp_all only [if_true,if_false,add_zero]
  rw [he,← Fin.sum_univ_eq_sum_range]
  simp only [positiveSlot_eq]
  exact (positiveEnum L).sum_comp F

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Numerator
section

/-! # Two shared products for the numerator of every entry -/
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

def pmTripleFee (r w : ℕ) := pmMFee r (pmV r w)+pmMFee r (pmV r w)
def pmTripleBank (n z r w : ℕ) := pmMBank (n+pmMFee r (pmV r w)) z r (pmV r w)
def pmTriple (n z r w : ℕ) (D E F : PMat) :=
  let t := pmV r w
  concatAt (pmMFee r t) (pmMM n z r t (pmHigh (2*w+4) D) (pmHigh (pmP r w) E))
    (pmMM (n+pmMFee r t) z r t (pmMBank n z r t) (pmHigh (2*w+4) F))

theorem pmTriple_before (hz : z<n) (r w : ℕ) :
    PMReady (n+pmTripleFee r w) r (pmV r w) (pmTripleBank n z r w) := by
  rw [pmTripleFee,← Nat.add_assoc]
  exact pmMM_before (hz.trans_le (Nat.le_add_right ..)) _ _

theorem pmTriple_safe (hz : z<n) (ha : PMReady n r (2*w+4) D) (hb : PMReady n r (pmP r w) E)
    (hc : PMReady n r (2*w+4) F) :
    Live n (pmTripleFee r w) (pmTriple n z r w D E F) := by
  have ht : 0<2*w+4 := by omega
  have hp := Nat.le_add_right n (pmMFee r (pmV r w))
  exact concat_safe (pmMM_safe hz (pmHigh_safe ht ha _) (pmHigh_safe (pmP_pos r w) hb _))
    (pmMM_safe (hz.trans_le hp) (pmMM_before hz _ _) ((pmHigh_safe ht hc _).lift hp))

theorem pmTriple_run (Q : State (Fin r) w) (hz : FixedPair v z)
    (ha : PMRead v D Q.1.2.2.1) (hb : PMRead v E Q.2.1) (hc : PMRead v F Q.1.2.2.2)
    (hr : Runs n (pmTripleFee r w) (pmTriple n z r w D E F) v) :
    PMRead v (pmTripleBank n z r w) (fun i j => CTwoRoundWords.num i j Q) := by
  have ht : 0<2*w+4 := by omega
  obtain ⟨hh,hs⟩ := concat_run hr
  have hm := pmMM_run hz (pmHigh_run ht ha _) (pmHigh_run (pmP_pos r w) hb _) hh
  have hu := pmMM_run hz hm (pmHigh_run ht hc _) hs
  rw [CTwoDet.cast_prod,CTwoDet.cast_prod] at hu
  intro i j
  dsimp only
  rw [pmNum_eq]
  exact hu i j

theorem pmTripleFee_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmTripleFee (f q) (e q)) :=
  nplus (pmMFee_fast hf (pmV_fast hf he)) (pmMFee_fast hf (pmV_fast hf he))

theorem pmTripleBank_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e) :
    PMFast (fun q => pmTripleBank (l q) (g q) (f q) (e q)) :=
  fun {_} hi {_} hj {_} hb => pmMBank_fast
    (nplus hl (pmMFee_fast hf (pmV_fast hf he))) hg hf (pmV_fast hf he) hi hj hb

theorem pmTriple_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e)
    (hd : PMFast D') (hx : PMFast E') (hy : PMFast F') :
    TableRows (fun q => pmTriple (l q) (g q) (f q) (e q) (D' q) (E' q) (F' q)) := by
  intro i hi
  have ht := pmV_fast hf he
  have hw := pmWordWidth_fast he
  have hm := pmMFee_fast hf ht
  exact concat_fast hm
    (pmMM_fast hl hg hf ht (pmHigh_fast hw hd) (pmHigh_fast (pmP_fast hf he) hx))
    (pmMM_fast (nplus hl hm) hg hf ht (pmMBank_fast hl hg hf ht) (pmHigh_fast hw hy)) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Roll
section

/-! # The entire positive refinement transform on arbitrary superpositions -/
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

open StripLaw (pool fibre child next_mem mem_pool content_separates branch_sum
  dead_branch mem_fibre prefixProb prefix_step prefix_eq pool_eq)
variable {R : BlockFlow N} {F : ℕ → SYT μ → Space N}

variable {H : ℕ → Circuit N}
variable {f : ∀ {μ : Shape n}, SSYT μ d → ℕ → SYT μ → Space N}

def StripStages (H : ℕ → Circuit N) (δ : ℝ)
    (f : ∀ {μ : Shape n}, SSYT μ d → ℕ → SYT μ → Space N) : Prop :=
  ∀ l : Fin n, ∃ R : BlockFlow N, R.Implements (H l.val) δ ∧
    ∀ {μ : Shape n} (G : SSYT μ d), StripTransfer G l R (f G)

theorem refinementLoop_action (h : StripStages H δ f) (hk : k≤n) :
    ∃ R : BlockFlow N, R.Implements (refinementLoop n k H) ((n-k:ℕ)*δ) ∧
      ∀ {μ : Shape n} (G : SSYT μ d), StripCompletion G k R (f G) := by
  induction hk using Nat.decreasingInduction with
  | self =>
    rw [refinementLoop_last,Nat.sub_self,Nat.cast_zero,zero_mul]
    exact ⟨_,BlockFlow.strict_ok _,fun G => stripCompletion_last G _⟩
  | of_succ k hk ih =>
    obtain ⟨R,hr,hR⟩ := h ⟨k,hk⟩
    obtain ⟨S,hs,hS⟩ := ih
    rw [refinementLoop_next H hk,show n-k=1+(n-(k+1)) by omega,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine ⟨R.joinStep S,hr.append hs,?_⟩
    intro μ G
    exact stripCompletion_step (l:=⟨k,hk⟩) (F:=f G) (R:=R) (S:=S) (G:=G) (hR G) (hS G)

theorem refinementRoll (h : StripStages H δ f) :
    ∃ R : BlockFlow N, R.Implements ((List.range n).flatMap H) (n*δ) ∧
      ∀ {μ : Shape n} (G : SSYT μ d), R.step (f G 0 (Tableaux.standardize G))
        (∑ T, ((Canonical.vectors μ G).coeff T:ℂ) • f G n T) := by
  obtain ⟨R,hr,hR⟩ := refinementLoop_action h (Nat.zero_le n)
  rw [refinementLoop,Nat.sub_zero,← List.range_eq_range'] at hr
  exact ⟨R,hr,fun G => stripCompletion_first (hR G)⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Weights
section

/-! # Combining uniformly generated local weights at a fixed polynomial cell budget -/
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

open ElementarySize (IsPolynomial const index)

structure PositiveWeights where
  base : ∀ L, Bool → poScalar L
  coeff : ∀ L, Bool → Bool → Code L → Deg L → poScalar L
  base_eval : ∀ {L} (x : Context L) c, ComputesBits (base L c) (positiveContextBits x)
    (code (PositiveFixed.base L c x))
  coeff_eval : ∀ {L} (x : Context L) c b s a, ComputesBits (coeff L c b s a) (positiveContextBits x)
    (code (PositiveFixed.coeff L c b s a x))
  base_print : ∀ {l : ℕ → ℕ} {c : ℕ → Bool}, Small l → Fast c →
    BinaryPrinted (fun q => base (l q) (c q))
  coeff_print : ∀ {l : ℕ → ℕ} {c b : ℕ → Bool} {s : ∀ q, Code (l q)} {a : ∀ q, Deg (l q)},
    Small l → Fast c → Fast b → Fast (fun q => (positiveIndex (s q)).val) →
    Fast (fun q => (a q).val) → BinaryPrinted (fun q => coeff (l q) (c q) (b q) (s q) (a q))
  base_count : ∀ L c, (base L c).count = (base L false).count
  coeff_count : ∀ L c b s a, (coeff L c b s a).count = (coeff L false false none 0).count
  base_poly : IsPolynomial (fun L => (base L false).count)
  coeff_poly : IsPolynomial (fun L => (coeff L false false none 0).count)

namespace PositiveWeights
variable (B : PositiveWeights)

def cap (L : ℕ) :=
  (B.base L false).count+(B.coeff L false false none 0).count+4+24*(CBuildFixed.w L+1)^2

theorem cap_fast (hl : Small l) : Fast (fun q => B.cap (l q)) := by
  have hb := (B.base_print hl (fast_const false)).count
  have ht : Fast (fun q => (positiveIndex (L:=l q) none).val) :=
    nprod (nplus hl.binary (fast_const 1)) (fast_const 3)
  have hc := (B.coeff_print (s:=fun _ => none) (a:=fun _ => 0) hl
    (fast_const false) (fast_const false) ht (fast_const 0)).count
  have hw := nplus (poWidth_fast hl.binary) (fast_const 1)
  simp only [cap,sq]
  exact nplus (nplus (nplus hb hc) (fast_const 4)) (nprod (fast_const 24) (nprod hw hw))

theorem cap_poly : IsPolynomial B.cap := by
  have hw : IsPolynomial CBuildFixed.w :=
    ((const 2).mul ((const 5000).mul (index.pow 2))).add (const 4)
  exact (((B.base_poly.add B.coeff_poly).add (const 4)).add
    ((const 24).mul ((hw.add (const 1)).pow 2)))

theorem cap_zero (L : ℕ) : 2 ≤ B.cap L := by unfold cap;omega

theorem cap_neg {M : poScalar L}
    (hm : M.count ≤ (B.base L false).count + (B.coeff L false false none 0).count + 2) :
    (poMinus M).count ≤ B.cap L := by
  rw [poMinus_count]
  have hh := wordOp_fee .diff (CBuildFixed.w L)
  unfold cap
  omega

end PositiveWeights

end FourierSchur.SmallUniform

end
end

-- Main Readout Root
section

/-! Binary numerators for the dyadic scalar phases of the count readout. -/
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

abbrev Input := Ix × Ix
def angle (a : ℕ) := Real.pi / 2^a

theorem root_eq (j : Fin b) :
    CountPhase.root j = Complex.exp ((angle (b-j.val-1) : ℂ) * Complex.I) := by
  have he : (2 : ZMod (2^b))^j.val = (((2:ℤ)^j.val : ℤ) : ZMod (2^b)) := by push_cast; rfl
  rw [CountPhase.root,he,ZMod.stdAddChar_coe,angle]
  push_cast
  congr 1
  rw [show (2:ℂ)^b = 2^j.val*2^(b-j.val-1)*2 by
    rw [← pow_add,← pow_succ,show j.val+(b-j.val-1)+1=b by omega]]
  field_simp

theorem angle_bound (a : ℕ) : |angle a| ≤ 4 := by
  unfold angle
  rw [abs_of_nonneg (by positivity)]
  exact (div_le_self Real.pi_pos.le (one_le_pow₀ (by norm_num))).trans Real.pi_le_four

theorem angle_print : Printable (fun x : Input => angle x.2.val) := by
  have hs : Small (fun x : Input => x.2.val) := Small.of_fast (fast_id (α:=Input)).snd
  exact @Printable.divide Input _ _ _ (@printable_pi Input _)
    (Exact.two.pow hs) (fun _ => one_le_pow₀ (by norm_num))

def part (a : ℕ) (im : Bool) := if im then Real.sin (angle a) else Real.cos (angle a)
theorem part_print (im : Bool) : Printable (fun x : Input => part x.2.val im) := by
  cases im
  · exact @Printable.cosine Input _ _ angle_print (fun _ => angle_bound _)
  · exact @Printable.sine Input _ _ angle_print (fun _ => angle_bound _)

theorem part_machine (im : Bool) :
    ∃ z : Input → ℤ, Fast z ∧ ∀ x, AccurateReal (part x.2.val im) (z x) x.1.val :=
  Printable.numerators (part_print im) (Small.of_fast (fast_id (α:=Input)).fst)

def numerator (q : ℕ) (j : Fin b) (im : Bool) :=
  (part_machine im).choose (Ix.mk q,Ix.mk (b-j.val-1))

theorem numerator_fast (hf : Small f) (hg : Small g) {j : ∀ i, Fin (g i)}
    (hj : Fast (fun i => (j i).val)) (im : Bool) :
    Fast (fun i => numerator (f i) (j i) im) := by
  have hs := PositiveFixed.bounded_small hj hg (fun i => (j i).isLt.le)
  have hh := (hg.sub hs).sub (Small.const 1)
  exact (part_machine im).choose_spec.1.comp (Fast.pair hf hh)

theorem part_eq (j : Fin b) (im : Bool) :
    part (b-j.val-1) im = (if im then (CountPhase.root j).im else (CountPhase.root j).re) := by
  rw [root_eq]
  simp [part,Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_re]

theorem numerator_error (q : ℕ) (j : Fin b) (im : Bool) :
    |(numerator q j im:ℝ)/2^q - part (b-j.val-1) im| ≤ 1/2^q := by
  rw [abs_sub_comm]
  exact (accurateReal_iff _ _ _).mp
    ((part_machine im).choose_spec.2 (Ix.mk q,Ix.mk (b-j.val-1)))

end FourierSchur.MainReadout

end
end
