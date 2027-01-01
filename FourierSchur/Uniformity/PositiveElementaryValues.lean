import FourierSchur.Fourier.RestrictedTransform
import FourierSchur.Interactions.ApproximateDesigns
import FourierSchur.RowOperations.LastRow
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.CircuitPrimitives.CapacityInput
import FourierSchur.Gaussian.CutoffCircuit
import FourierSchur.Uniformity.AssemblyTM
import FourierSchur.Uniformity.AlphabetSupport
import FourierSchur.Gaussian.RowCircuit
import FourierSchur.CircuitPrimitives.CBuildPadding
import FourierSchur.Uniformity.GridOffset
import FourierSchur.Uniformity.BranchSignTM
import FourierSchur.Interactions.WindowMarks

-- Small Uniform Chronology Positive Elementary Values
section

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

theorem logScale_ge (w d p : ℕ) : p+(w+d)+1 ≤ logScale w d p := by
  unfold logScale precision
  omega

theorem expScale_ge (w p R : ℕ) : p+2*R+1 ≤ expScale w p R := by
  unfold expScale precision
  omega

theorem logValue_error (p : ℕ) (hx : 0 < input d x) :
    |val (logValue d p x) - Real.log (input d x)| ≤ ((2:ℝ)^p)⁻¹ := by
  rw [input, lt_div_iff₀ (by positivity), zero_mul] at hx
  have hp : 0 < x.toInt := by exact_mod_cast hx
  have ht : x.toInt < (2:ℤ)^w :=
    BitVec.toInt_lt.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.sub_le ..))
  exact shorten_error (logScale_ge w d p) (log_magnitude d x hp)
    (A2TMLog.log_accuracy d (p+1) w x hp ht)

theorem logValue_zero (p : ℕ) (hx : input d x ≤ 0) :
    logValue d p x = 0 := by
  rw [input, div_le_iff₀ (by positivity), zero_mul] at hx
  rw [logValue,A2TMLog.log_zero _ _ _ (by exact_mod_cast hx)]
  unfold logScale shorten
  rw [show (0 : W (precision w (p+1+3) (p+1) (w+d))).toInt = 0 from BitVec.toInt_zero,
    Int.cast_zero,zero_div,Int.floor_zero]
  exact BitVec.eq_of_toNat_eq (by simp)

theorem expValue_error (p : ℕ) (hx : |input d x| ≤ R) :
    |val (expValue d p R x) - Real.exp (input d x)| ≤ ((2:ℝ)^p)⁻¹ := by
  rw [expValue, if_pos hx]
  have hb : |Real.exp (input d x)| ≤ 2^(2*R) := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr ((le_abs_self _).trans hx)).trans (GridGaussian.exp_power_two R)
  have hd : (expShape d p R).natDegree < expTerms (p+1) R :=
    (rescale_degree _ _).trans_lt (degree_exp (by unfold expTerms; omega) _ _)
  refine shorten_error (expScale_ge w p R) hb (eval_error (p+1) (2*R) hd x hb ?_)
  rw [expShape, rescale_value]
  have ht := projection_error (p+1) R 1 Complex.reLm Complex.abs_re_le_norm
    (x:=input d x) (by simpa using hx)
  simpa [Complex.reLm, ← Complex.ofReal_exp] using ht

theorem expValue_zero (p : ℕ) (hx : ¬ |input d x| ≤ R) :
    expValue d p R x = 0 := if_neg hx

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
    Good L 2 (positiveLogWord L x) (Real.log (val x)) := by
  have hb := big h
  have hp : 0 < val x := by linarith
  have hl : |Real.log (val x)| ≤ B L^2 := by
    have hm : (val x)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hp]; linarith
    have hn := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hn
    rw [abs_le]
    constructor <;> nlinarith [Real.log_le_sub_one_of_pos hp,base_small h]
  have he := logValue_error (w:=w L) (d:=p L) (x:=x) (p L) hp
  have hr := round_ulp (b:=p L+(w L+p L)+1) (by omega) (hl.trans
    (range_bound L (by decide : 2 ≤ 100))) he
  exact ⟨hl,hr.trans (mul_le_mul_of_nonneg_right (by nlinarith) (ulp_pos _).le)⟩

theorem positiveExpWord_close (h : 32 ≤ size L) (hx : |val x| ≤ radius L) :
    |val (positiveExpWord L x) - Real.exp (val x)| ≤ 2*ulp L := by
  have hm : 2*radius L ≤ p L := by
    have := L_pos h
    unfold radius p
    nlinarith [Nat.mul_le_mul_left L this]
  have hv : |Real.exp (val x)| ≤ 2^(p L) := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr ((le_abs_self _).trans hx)).trans
      ((GridGaussian.exp_power_two _).trans (pow_le_pow_right₀ (by norm_num) hm))
  have he := expValue_error (w:=w L) (d:=p L) (R:=radius L) (x:=x) (p L) hx
  exact round_ulp (b:=p L+2*radius L+1) (by omega) hv he

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Values
section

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
    lookLeft b d (i+d) = true := by
  have e := right_in_block h
  rw [lookLeft,Nat.add_mod,Nat.mod_eq_of_lt (show d < 2*b by omega),
      Nat.mod_eq_of_lt e]
  unfold lookRight toRight at h
  unfold toLeft
  by_cases hbd : b = d
  · simp [hbd]
  rw [if_neg hbd,if_pos e,decide_eq_true_eq] at h
  rw [if_neg hbd,if_pos (by omega : d ≤ i % (2*b)+d),Nat.add_div_right _ hd,
    decide_eq_true_eq]
  omega

theorem right_excl {i : ℕ} (h : lookLeft b d i) :
    lookRight b d i = false := by
  unfold lookLeft toLeft at h
  unfold lookRight toRight
  split_ifs at * <;> simp only [decide_eq_true_eq,decide_eq_false_iff_not] at * <;> omega

theorem left_right {i : ℕ} (hb : 0 < 2*b) (hd : 0 < d) (h : lookLeft b d i) :
    lookRight b d (i-d) = true := by
  have he : d ≤ i%(2*b) := by
    unfold lookLeft toLeft at h
    split_ifs at h <;> simp only [decide_eq_true_eq] at h <;> omega
  have hi := Nat.mod_lt i hb
  have e : (i-d)%(2*b) = i%(2*b)-d := by
    have h' : i-d = i%(2*b)-d+2*b*(i/(2*b)) := by
      have := Nat.mod_add_div i (2*b)
      omega
    rw [h',Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  rw [lookRight,e]
  unfold lookLeft toLeft at h
  unfold toRight
  by_cases hbd : b = d
  · rw [if_pos hbd,decide_eq_true_eq]
    omega
  rw [if_neg hbd,if_pos he,decide_eq_true_eq] at h
  rw [if_neg hbd,if_pos (by omega : i%(2*b)-d+d < 2*b),decide_eq_true_eq]
  have hm := Nat.add_div_right (i%(2*b)-d) hd
  rw [Nat.sub_add_cancel he] at hm
  omega

end FourierSchur.MainShort

end
end

-- Main Short Layer
section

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
    (back b d L h i).val = i.val-d := by
  simp only [back,peer,right_excl hi,hi,if_true,Bool.false_eq_true,if_false]

theorem back_right (h : 2*b ∣ L) (hd : 0 < d) {i : Fin L} (hi : lookLeft b d i) :
    lookRight b d (back b d L h i) = true := by
  rw [back_val h hi]
  exact left_right (Nat.pos_of_dvd_of_pos h (Nat.zero_lt_of_lt i.isLt)) hd hi

theorem layer_partial (h : 2*b ∣ L) (hd : 0 < d) (x : ℕ → ℕ) (s : Finset (Fin L))
    (hs : ∀ i ∈ s, lookLeft b d i) :
    ∃ p : Equiv.Perm (Fin L),
      sign p = ∏ i ∈ s, negbit (switched b d x i.val) ∧
      (∀ i ∈ s, x (p (back b d L h i)) = min (x (back b d L h i)) (x i) ∧
                 x (p i) = max (x (back b d L h i)) (x i)) ∧
      ∀ z, (∀ i ∈ s, back b d L h i ≠ z ∧ i ≠ z) → p z = z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp [sign_one],by simp,fun _ _ => rfl⟩
  | @insert i s hi ih =>
    have hi' := hs i (Finset.mem_insert_self _ _)
    have hs' : ∀ j ∈ s, lookLeft b d j := fun j hj => hs j (Finset.mem_insert_of_mem hj)
    have sep : ∀ {u v : Fin L}, lookLeft b d u → lookLeft b d v → back b d L h u ≠ v := by
      rintro u v hu hv rfl
      have eh := right_excl hv
      rw [back_right h hd hu] at eh
      contradiction
    have diff : ∀ j ∈ s, back b d L h i ≠ back b d L h j := by
      intro j hj e
      have ee := congrArg Fin.val e
      rw [back_val h hi',back_val h (hs' j hj)] at ee
      have := enough_left hi'
      have := enough_left (hs' j hj)
      exact hi (by rwa [show i = j by omega])
    obtain ⟨p,hp,hx,hf⟩ := ih hs'
    have ea : p (back b d L h i) = back b d L h i :=
      hf _ (fun j hj => ⟨(diff j hj).symm,(sep hi' (hs' j hj)).symm⟩)
    have eb : p i = i := hf _ (fun j hj => ⟨sep (hs' j hj) hi',by rintro rfl; contradiction⟩)
    obtain ⟨q,hq,eq₁,eq₂,g⟩ := comparator (fun j => x (p j)) _ _ (sep hi' hi')
    simp only [ea,eb] at hq eq₁ eq₂
    refine ⟨p*q,?_,?_,?_⟩
    · rw [Transpose.sign_mul,hp,hq,Finset.prod_insert hi,mul_comm,switched,if_pos hi']
      rfl
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact ⟨eq₁,eq₂⟩
      have hne : i ≠ j := by rintro rfl; contradiction
      rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
          g _ (diff j hj) (sep (hs' j hj) hi').symm,g _ (sep hi' (hs' j hj)) hne]
      exact hx _ hj
    · intro z hz
      obtain ⟨h₁,h₂⟩ := hz i (Finset.mem_insert_self _ _)
      rw [Equiv.Perm.mul_apply,g _ h₁ h₂]
      exact hf z fun j hj => hz j (Finset.mem_insert_of_mem hj)

theorem layer_tracks (h : 2*b ∣ L) (x : ℕ → ℕ) :
    ∃ p : Equiv.Perm (Fin L), sign p = layerSign L b d x ∧
      ∀ i : Fin L, x (p i) = compareLayer b d x i := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · refine ⟨1,?_,?_⟩
    · simp [layerSign,switched,peer,sign_one,negbit]
    · intro i
      simp [compareLayer]
  let s := Finset.univ.filter (fun i : Fin L => lookLeft b d i)
  have hs : ∀ i ∈ s, lookLeft b d i := fun i hi => (Finset.mem_filter.mp hi).2
  obtain ⟨p,hp,he,hf⟩ := layer_partial h hd x s hs
  refine ⟨p, hp.trans ?_, ?_⟩
  · apply Finset.prod_subset (Finset.filter_subset _ _)
    intro i _ hi
    have h' : lookLeft b d i ≠ true :=
      fun e => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
    simp [switched,h',negbit]
  · intro i
    rw [compareLayer]
    split
    · rename_i hr
      let j := back b d L h i
      have hj : j.val = i.val+d := by simp [j,back,peer,hr]
      have hj' : lookLeft b d j := hj.symm ▸ right_left hd hr
      have ee : back b d L h j = i := by
        apply Fin.ext
        rw [back_val h hj',hj]
        omega
      have em := (he j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj'⟩)).1
      rwa [ee,hj] at em
    · rename_i hr
      split
      · rename_i hl
        have em := (he i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩)).2
        rwa [back_val h hl] at em
      · rename_i hl
        rw [hf]
        intro j hj
        constructor
        · rintro rfl; exact hr (back_right h hd (hs j hj))
        · rintro rfl; exact hl (hs _ hj)

end FourierSchur.MainShort

end
end

-- Main Short Sort
section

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
      ∀ i : Fin L, x (p i) = applyStages u x t i := by
  induction t with
  | zero =>
    exact ⟨1,by simp [traceSign,sign_one],fun i => rfl⟩
  | succ t ih =>
    obtain ⟨p,hp,hx⟩ := ih fun i hi => h i (by omega)
    obtain ⟨q,hq,hy⟩ := layer_tracks (d:=(u t).2) (h t (by omega)) (applyStages u x t)
    refine ⟨p*q,?_,?_⟩
    · rw [Transpose.sign_mul,hp,hq,traceSign,traceSign,Fin.prod_univ_castSucc]
      rfl
    · intro i
      rw [Equiv.Perm.mul_apply,hx,hy,applyStages]

def gridSign (n : ℕ) (x : ℕ → ℕ) :=
  traceSign (StableRouting.count n) (gridIndex n) x (bits n*bits n)

theorem grid_sign {π : Equiv.Perm (Fin (StableRouting.count n))} {x : ℕ → ℕ}
    (hs : StrictMono (fun i => x (π i))) : gridSign n x = sign π := by
  obtain ⟨σ,hσ,he⟩ := stack_tracks x (grid_aligned n)
  let z (i : Fin (StableRouting.count n)) := x i
  have hmono : Monotone (z ∘ σ) := by
    intro i j hij
    change x (σ i) ≤ x (σ j)
    rw [he,he,grid_evaluation]
    exact gridSort_ordered _ _ _ _ hij j.isLt
  have hs' : StrictMono (z ∘ π) := hs
  have hστ := Tuple.unique_monotone hmono hs'.monotone
  have hz : Function.Injective z := by
    intro i j h
    apply π.symm.injective
    apply hs'.injective
    simp [h]
  have heq : σ = π := Equiv.ext (fun i => hz (congrFun hστ i))
  rw [gridSign,← hσ,heq]

def tagged (keys : Fin n → BitVec w) (i : ℕ) :=
  if h : i < n then (keys ⟨i,h⟩).toNat else 2^w+i

theorem tagged_sorted (keys : Fin n → BitVec w) (π : Equiv.Perm (Fin n))
    (hs : StrictMono (fun i => (keys (π i)).toNat)) :
    StrictMono (fun i : Fin (StableRouting.count n) => tagged keys (extend (bound n) π i)) := by
  intro i j hij
  dsimp only
  by_cases hj : j.val < n
  · have hi : i.val < n := Nat.lt_trans hij hj
    rw [extend_live _ _ _ hi,extend_live _ _ _ hj]
    simp only [tagged,dif_pos (π ⟨i.val,hi⟩).isLt,dif_pos (π ⟨j.val,hj⟩).isLt]
    exact hs (show (⟨i.val,hi⟩:Fin n) < ⟨j.val,hj⟩ from hij)
  rw [extend_other _ _ _ hj]
  by_cases hi : i.val < n
  · rw [extend_live _ _ _ hi]
    simp only [tagged,dif_pos (π ⟨i.val,hi⟩).isLt,dif_neg hj]
    exact lt_of_lt_of_le (BitVec.isLt _) (Nat.le_add_right _ _)
  · rw [extend_other _ _ _ hi]
    simp only [tagged,dif_neg hi,dif_neg hj]
    exact Nat.add_lt_add_left hij _

theorem tagged_sign (keys : Fin n → BitVec w) (π : Equiv.Perm (Fin n))
    (hs : StrictMono (fun i => (keys (π i)).toNat)) :
    gridSign n (tagged keys) = sign π := by
  rw [grid_sign (tagged_sorted keys π hs),extend_sign]

end FourierSchur.MainShort

end
end

-- Main Short Parity
section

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
    negbit (v (n+3)) = negbit (v x) * negbit (v y) := by
  have h₀ : v n = !(v x && v y) := h 0 (by decide)
  have h₁ : v (n+1) = !(v x && v n) := h 1 (by decide)
  have h₂ : v (n+2) = !(v y && v n) := h 2 (by decide)
  have h₃ : v (n+3) = !(v (n+1) && v (n+2)) := h 3 (by decide)
  rw [h₃,h₂,h₁,h₀]
  cases v x <;> cases v y <;> norm_num [negbit]

def xorBody (n : ℕ) (a : ℕ → ℕ) (i : ℕ) :=
  cmpBody (n+1+4*i) (n+4*i) (a i) (n+4*i)

def xorRows (n : ℕ) (a : ℕ → ℕ) :=
  concatAt 1 (fun _ => fixedStep false) (tile 4 (xorBody n a))

theorem xor_safe (h : Accepts n t a) : Live n (1+4*t) (xorRows n a) := by
  apply concat_safe (by intro i hi; simp [fixedStep,permitted])
  apply tile_safe
  intro i hi j hj
  have h' := h i hi
  exact cmp_safe (n:=n+1+4*i) (x:=n+4*i) (y:=a i) (c:=n+4*i)
    (by omega) (by omega) (by omega) j (by omega)

theorem xor_action (h : Runs n (1+4*t) (xorRows n a) v) :
    negbit (v (n+4*t)) = ∏ i : Fin t, negbit (v (a i)) := by
  obtain ⟨hz,hf⟩ := concat_run h
  have h₀ : v n = false := hz 0 (by decide)
  suffices ∀ k ≤ t, negbit (v (n+4*k)) = ∏ i : Fin k, negbit (v (a i)) from this t le_rfl
  intro k hk
  induction k with
  | zero => simp [h₀,negbit]
  | succ i ih =>
    rw [show n+4*(i+1) = n+1+4*i+3 by omega,xor_result (tile_run hf i hk),
      ih (by omega),Fin.prod_univ_castSucc]
    rfl

variable {α : Type} [Data α] {l : α → ℕ} {A : α → ℕ → ℕ}
theorem xor_fast (hl : Fast l) (ha : TableBits A) :
    TableRows (fun q => xorRows (l q) (A q)) := by
  intro i hi
  apply concat_fast (f:=fun _ _ => fixedStep false) (g:=fun q => tile 4 (xorBody (l q) (A q)))
    (fast_const 1) (fun {_} _ => fast_fixed (fast_const false)) _ hi
  intro j hj
  apply tile_fast (f:=fun q => xorBody (l q) (A q)) (fast_const 4) hj
  intro i j hi hj
  have ht := nprod (fast_const 4) hi
  exact cmp_fast (nplus (nplus hl (fast_const 1)) ht) (nplus hl ht) (ha hi) (nplus hl ht) hj

end FourierSchur.MainShort

end
end

-- Main Short Read
section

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

theorem lanes_pos (m : ℕ) : 0 < lanes m := by
  unfold lanes StableRouting.count
  rw [Primitives.width_pow]
  positivity

theorem line_safe (hz : z < n) : Accepts (n+sortSteps m w) (taps m) (line n m w z) := by
  intro k hk
  unfold line tap
  split
  · have hi := Nat.mod_lt k (lanes_pos m)
    have hj : k/lanes m < bits m*bits m := (Nat.div_lt_iff_lt_mul (lanes_pos m)).mpr
      (by rw [Nat.mul_comm]; exact hk)
    have ha := Nat.mul_le_mul_left (countPair w) hi
    have hb := Nat.mul_le_mul_left (layerSize (lanes m) w) hj
    rw [Nat.mul_succ] at ha hb
    have hc : 7*w < countPair w := by unfold countPair; omega
    change _ < n + layerSize (lanes m) w * (bits m*bits m)
    unfold offsetStage
    unfold layerSize at hb ⊢
    omega
  · omega

theorem tap_bit (hz : v z = false) (ha : Contains v (lanes m) w a x)
    (h : Runs n (sortSteps m w) (sortRows n m w a) v)
    (j : Fin (bits m*bits m)) (i : Fin (lanes m)) :
    v (tap n m w z j i) =
      switched (gridIndex m j).1 (gridIndex m j).2 (applyStages (gridIndex m) x j) i := by
  unfold tap switched
  split
  · have hn := stack_prefix ha (grid_aligned m) h j.isLt.le
    have hy := hn _ (peer_inside (d:=(gridIndex m j).2) (grid_aligned m _ j.isLt) i.isLt)
    have hx := hn _ i.isLt
    have hp := tile_run (tile_run h _ j.isLt) _ i.isLt
    exact compare_result (concat_run hp).1 hx.2 hy.2 hx.1 hy.1
  · exact hz

theorem prod_taps (v : ℕ → Bool) (n m w z t : ℕ) :
    (∏ i : Fin (lanes m*t), negbit (v (line n m w z i))) =
      ∏ j : Fin t, ∏ i : Fin (lanes m), negbit (v (tap n m w z j i)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,Fin.prod_univ_add,Fin.prod_univ_castSucc]
    refine congrArg₂ (· * ·) ih ?_
    apply Finset.prod_congr rfl
    intro i _
    change negbit (v (line n m w z (lanes m*t+i.val))) = _
    rw [line,Nat.add_comm,Nat.add_mul_div_left _ _ (lanes_pos m),Nat.div_eq_of_lt i.isLt,
        Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt]
    rfl

theorem line_sign (hz : v z = false) (ha : Contains v (lanes m) w a x)
    (h : Runs n (sortSteps m w) (sortRows n m w a) v) :
    (∏ i : Fin (taps m), negbit (v (line n m w z i))) = gridSign m x := by
  rw [taps,prod_taps]
  unfold gridSign traceSign layerSign
  simp_rw [tap_bit hz ha h]

variable {α : Type} [Data α] {l e f g : α → ℕ}
theorem taps_fast (he : Fast e) : Fast (fun q => taps (e q)) := by
  have h := small_index.binary.comp he
  exact nprod (packedCount_fast he) (nprod h h)

theorem line_fast (hl : Fast l) (he : Fast e) (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => line (l q) (e q) (f q) (g q)) := by
  intro k hk
  have ht := packedCount_fast he
  have hi := TMDiv.nat_mod.comp (hk.pair ht)
  have hj := TMDiv.nat_div.comp (hk.pair ht)
  have hd := gridIndex_fast he hj
  exact (left_fast hd.fst hd.snd hi).branch
    (nplus (nplus (offsetStage_fast hl ht hf hj) (nprod (countPair_fast hf) hi))
      (nprod (fast_const 7) hf)) hg

end FourierSchur.MainShort

end
end

-- Small Uniform Chronology Positive Elementary Core
section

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
    Accepts (n+polyFee w m p q) (workWidth w m p q) (polyOut n z w m p q) :=
  horner_before hz _ _

theorem poly_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X)
    (m p q : ℕ) (P : Polynomial ℝ) :
    Live n (polyFee w m p q) (polyRows n z w m p q P X) :=
  horner_safe hz (signHigh_safe hw hx _) _ _

theorem poly_run (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x)
    {P : Polynomial ℝ} (h : Runs n (polyFee w m p q) (polyRows n z w m p q P X) v) :
    Stores v (polyOut n z w m p q) (evaluate w m p q P x) := by
  have ht := horner_run (F:=coefficientAt w m p q P) hz
    (signHigh_stores hw hx (workWidth w m p q)) h (fun _ _ => rfl) m le_rfl
  unfold workWidth at ht
  rw [suffix_value] at ht
  exact ht

theorem workWidth_small (hw : Small w') (hm : Small m') (hp : Small p') (hq : Small q') :
    Small (fun a => workWidth (w' a) (m' a) (p' a) (q' a)) :=
  ((Small.const 2).mul (hw.precision hm hp hq)).add (Small.const 4)

theorem constants_fast {P : ℕ → Polynomial ℝ} (hw : Small w') (hm : Small m')
    (hp : Small p') (hq : Small q') (hP : Coeffs P) :
    TableBits (fun a => constants (w' a) (m' a) (p' a) (q' a) (P a)) := by
  intro j hj
  have hi := small_of_cap
    (nat_sub.comp ((nat_sub.comp (hm.binary.pair (fast_const 1))).pair hj))
    hm (fun _ => Nat.sub_le _ _ |>.trans (Nat.sub_le _ _))
  exact coefficientAt_fast hw hm hp hq hP hi

theorem polyFee_fast (hw : Small w') (hm : Small m') (hp : Small p') (hq : Small q') :
    Fast (fun a => polyFee (w' a) (m' a) (p' a) (q' a)) :=
  hornerFee_fast (workWidth_small hw hm hp hq).binary hm.binary

theorem polyOut_fast (hl : Fast l) (hz : Fast z') (hw : Small w') (hm : Small m')
    (hp : Small p') (hq : Small q') :
    TableBits (fun a => polyOut (l a) (z' a) (w' a) (m' a) (p' a) (q' a)) :=
  hornerPrev_fast hl hz (workWidth_small hw hm hp hq).binary hm.binary

theorem polyRows_fast {P : ℕ → Polynomial ℝ} (hl : Fast l) (hz : Fast z')
    (hw : Small w') (hm : Small m') (hp : Small p') (hq : Small q') (hP : Coeffs P)
    (hs : TableBits S) :
    TableRows (fun a => polyRows (l a) (z' a) (w' a) (m' a) (p' a) (q' a) (P a) (S a)) :=
  hornerRows_fast hl hz (workWidth_small hw hm hp hq).binary (signHigh_fast hw.binary hs)
    (constants_fast hw hm hp hq hP)

def pickFee (w t : ℕ) := sltFee w + 4*t
def pickRows (n w : ℕ) (X Y A B : ℕ → ℕ) :=
  concatAt (sltFee w) (sltRows n w X Y) (moveRows (n+sltFee w) (sltAddr n w) A B)
def pickOut (n w : ℕ) := moved (n+sltFee w)

theorem pick_before (n w t : ℕ) : Accepts (n+pickFee w t) t (pickOut n w) := by
  rw [pickFee,← Nat.add_assoc]
  exact moved_before _ _

theorem pick_safe (hw : 0 < w) (hx : Accepts n w X) (hy : Accepts n w Y)
    (ha : Accepts n t A) (hb : Accepts n t B) :
    Live n (pickFee w t) (pickRows n w X Y A B) :=
  concat_safe (slt_safe hw hx hy)
    (move_safe (ha.weaken (Nat.le_add_right ..)) (hb.weaken (Nat.le_add_right ..))
      (slt_before _ _))

theorem pick_run {a b : BitVec t} (hw : 0 < w) (hx : Stores v X x) (hy : Stores v Y y)
    (ha : Stores v A a) (hb : Stores v B b)
    (h : Runs n (pickFee w t) (pickRows n w X Y A B) v) :
    Stores v (pickOut n w) (if x.toInt < y.toInt then a else b) := by
  obtain ⟨hs,hm⟩ := concat_run h
  have ht := move_stores hm ha hb
  simp only [slt_run hw hx hy hs,decide_eq_true_eq] at ht
  exact ht

theorem pickFee_fast (hw : Fast w') (hm : Fast m') :
    Fast (fun a => pickFee (w' a) (m' a)) :=
  nplus (sltFee_fast hw) (nprod (fast_const 4) hm)

theorem pickOut_fast (hl : Fast l) (hw : Fast w') :
    TableBits (fun a => pickOut (l a) (w' a)) :=
  fun {_} hi => moved_fast (nplus hl (sltFee_fast hw)) hi

theorem pickRows_fast (hl : Fast l) (hw : Fast w') (hs : TableBits S) (ht : TableBits T)
    (hu : TableBits U) (hv : TableBits V) :
    TableRows (fun a => pickRows (l a) (w' a) (S a) (T a) (U a) (V a)) :=
  fun {_} hi => concat_fast (sltFee_fast hw) (sltRows_fast hl hw hs ht)
    (fun {_} hj => move_fast (nplus hl (sltFee_fast hw)) (sltAddr_fast hl hw) hu hv hj) hi

theorem short_before (hb : r ≤ b) (hx : Accepts n (2*b+4) X) :
    Accepts n (2*r+4) (beyond (b-r) X) :=
  beyond_safe hx (by omega)

theorem initial_safe (w : ℕ) : Accepts (w+2) w id :=
  fun _ hi => hi.trans_le (Nat.le_add_right ..)

theorem initial_fast : TableBits (fun _ : ℕ => (id : ℕ → ℕ)) := fun {_} hi => hi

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
    ComputesBits (package p hs ha) (code x) (code out) := by
  intro v hx h
  obtain ⟨hf,hg⟩ := concat_run h
  exact stores_code.mp (hr v (firstPair_run hf) (stores_code.mpr (reads_seq hx)) hg)

end PositiveElementary

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Elementary Exp
section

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

theorem edge_bound (w d R : ℕ) : |edge d R| < 2^(compareWidth w d R - 1) := by
  unfold edge
  rw [abs_of_nonneg (by positivity)]
  have hb : (R:ℤ) ≤ 2^R := by exact_mod_cast (Nat.lt_two_pow_self (n:=R)).le
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans_lt ?_
  rw [← pow_add]
  exact pow_lt_pow_right₀ (by norm_num) (by unfold compareWidth; omega)

theorem edge_iff (d R : ℕ) (x : BitVec w) :
    |input d x| ≤ R ↔ -edge d R ≤ x.toInt ∧ x.toInt ≤ edge d R := by
  rw [ElementaryFunctions.input,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^d),div_le_iff₀ (by positivity),abs_le]
  unfold edge
  norm_cast

def maskFee (b t : ℕ) := pickFee b t + pickFee b t
def maskRows (n z w d R t : ℕ) (X A : ℕ → ℕ) :=
  let b := compareWidth w d R
  concatAt (pickFee b t)
    (pickRows n b (signHigh w X) (edgeBus z b (-edge d R)) (fun _ => z) A)
    (pickRows (n+pickFee b t) b (edgeBus z b (edge d R)) (signHigh w X)
      (fun _ => z) (pickOut n b))
def maskOut (n b t : ℕ) := pickOut (n+pickFee b t) b

theorem mask_before (n b t : ℕ) : Accepts (n+maskFee b t) t (maskOut n b t) := by
  rw [maskFee,← Nat.add_assoc]
  exact pick_before _ _ _

theorem mask_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X) (ha : Accepts n t A)
    (d R : ℕ) :
    Live n (maskFee (compareWidth w d R) t) (maskRows n z w d R t X A) := by
  let b := compareWidth w d R
  have hb : 0 < b := by unfold b compareWidth; omega
  have hc (c : ℤ) : Accepts n b (edgeBus z b c) := (fixedWord_safe _ _ _).weaken hz
  have h₀ : Accepts n t (fun _ => z) := fun _ _ => (show z < n by omega)
  have h₁ := signHigh_safe hw hx b
  exact concat_safe (pick_safe hb h₁ (hc _) h₀ ha)
    (pick_safe hb ((hc _).weaken (Nat.le_add_right ..)) (h₁.weaken (Nat.le_add_right ..))
      (h₀.weaken (Nat.le_add_right ..)) (pick_before _ _ _))

theorem mask_run {a : BitVec t} (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x)
    (ha : Stores v A a)
    (h : Runs n (maskFee (compareWidth w d R) t) (maskRows n z w d R t X A) v) :
    Stores v (maskOut n (compareWidth w d R) t) (if |input d x| ≤ R then a else 0) := by
  let b := compareWidth w d R
  have hb : 0 < b := by unfold b compareWidth; omega
  have ht : w ≤ b := by unfold b compareWidth; omega
  have hc := edge_bound w d R
  have hn : |-edge d R| < 2^(b-1) := by rw [abs_neg]; exact hc
  obtain ⟨h₁,h₂⟩ := concat_run h
  have hl := pick_run hb (signHigh_stores hw hx b)
    (fixed_stores hz (BitVec.ofInt b (-edge d R))) (zero_stores hz t) ha h₁
  have hu := pick_run hb (fixed_stores hz (BitVec.ofInt b (edge d R)))
    (signHigh_stores hw hx b) (zero_stores hz t) hl h₂
  rw [BitVec.toInt_signExtend_of_le ht,ElementaryBits.exact_cast hb hc,
    ElementaryBits.exact_cast hb hn] at hu
  have he : (if |input d x| ≤ R then a else 0) =
      (if edge d R < x.toInt then 0 else if x.toInt < -edge d R then 0 else a) := by
    simp only [edge_iff]
    split_ifs <;> first | rfl | omega
  rw [he]
  exact hu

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
    Accepts (n+expFee w d p R) (expWidth p R) (expOut n w d p R) := by
  rw [expFee,← Nat.add_assoc]
  exact mask_before _ _ _

theorem exp_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X) (d p R : ℕ) :
    Live n (expFee w d p R) (expRows n z w d p R X) := by
  have hl : n ≤ n + expEvalFee w p R := Nat.le_add_right _ _
  have ha := poly_before (by omega : z < n) w (expTerms (p+1) R) (p+1) (2*R)
  exact concat_safe (poly_safe hw hz hx _ _ _ _)
    (mask_safe hw (hz.trans hl) (hx.weaken hl) (short_before (expScale_ge w p R) ha) d R)

theorem exp_run (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x)
    (h : Runs n (expFee w d p R) (expRows n z w d p R X) v) :
    Stores v (expOut n w d p R) (expValue d p R x) := by
  obtain ⟨he,hm⟩ := concat_run h
  exact mask_run hw hz hx (shorten_stores (expScale_ge w p R) (poly_run hw hz hx he)) hm

end PositiveElementary

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Elementary Log
section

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
    logPrev n z w d p (k+1) = pickOut (logAfter n w d p k) (w+2) := by
  rw [logPrev,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]

theorem logPrev_before (hz : z < n) (w d p k : ℕ) :
    Accepts (logBase n w d p k) (logWidth w d p) (logPrev n z w d p k) := by
  cases k with
  | zero =>
    rw [logPrev,if_pos rfl,logBase,Nat.mul_zero,Nat.add_zero]
    exact fun _ _ => hz
  | succ k =>
    rw [logPrev_succ,logBase,Nat.mul_succ,← Nat.add_assoc]
    change Accepts (logBase n w d p k+logStep w d p) _ _
    rw [logStep,← Nat.add_assoc]
    exact pick_before _ _ _

theorem log_before (hz : z < n) (w d p : ℕ) :
    Accepts (n+logFee w d p) (2*(p+(w+d)+1)+4) (logOut n z w d p) :=
  short_before (logScale_ge w d p) (logPrev_before hz w d p w)

theorem log_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X) (d p : ℕ) :
    Live n (logFee w d p) (logRows n z w d p X) := by
  apply tile_safe
  intro k hk
  have hn : n ≤ logBase n w d p k := Nat.le_add_right _ _
  have ht : logBase n w d p k ≤ logAfter n w d p k := Nat.le_add_right _ _
  refine concat_safe (poly_safe hw (hz.trans hn) (hx.weaken hn) _ _ _ _) ?_
  exact pick_safe (by omega : 0 < w+2) (signHigh_safe hw (hx.weaken (hn.trans ht)) _)
    (power_safe (hz.trans (hn.trans ht)) _ _)
    ((logPrev_before (by omega : z < n) w d p k).weaken ht)
    (poly_before (by omega) _ _ _ _)

theorem log_run (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x)
    (h : Runs n (logFee w d p) (logRows n z w d p X) v) :
    Stores v (logOut n z w d p) (logValue d p x) := by
  suffices hu : ∀ k ≤ w, Stores v (logPrev n z w d p k) (A2TMLog.logTable w d (p+1) k x) from
    shorten_stores (logScale_ge w d p) (hu w le_rfl)
  intro k hk
  induction k with
  | zero =>
    rw [logPrev,if_pos rfl,A2TMLog.logTable]
    exact zero_stores hz _
  | succ k ih =>
    obtain ⟨he,hs⟩ := concat_run (tile_run h k hk)
    have ht := pick_run (by omega : 0 < w+2) (signHigh_stores hw hx _) (power_int hz k _)
      (ih (by omega)) (poly_run hw hz hx he) hs
    have hb : |(2:ℤ)^k| < 2^(w+2-1) := by
      rw [abs_of_pos (by positivity)]
      exact pow_lt_pow_right₀ (by norm_num) (by omega)
    rw [BitVec.toInt_signExtend_of_le (by omega),ElementaryBits.exact_cast (by omega) hb,
      min_eq_left (by omega : k ≤ w)] at ht
    rw [logPrev_succ,A2TMLog.logTable]
    exact ht

end PositiveElementary

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Elementary Exp TM
section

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
    ComputesBits (expMap w d p R hw) (code x) (code (shorten _ p (expValue d p R x))) := by
  apply package_run
  intro v hz hx h
  exact shorten_stores (by omega) (exp_run hw hz hx h)

theorem edge_fast (hd : Small d') (hR : Small R') : Fast (fun a => edge (d' a) (R' a)) := by
  have h := nat_cast.comp (nprod hR.binary (A2TMSqrt.power hd))
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

theorem compareWidth_small (hw : Small w') (hd : Small d') (hR : Small R') :
    Small (fun a => compareWidth (w' a) (d' a) (R' a)) :=
  ((hw.add hd).add hR).add (Small.const 4)

theorem maskFee_fast (hw : Fast w') (hm : Fast m') :
    Fast (fun a => maskFee (w' a) (m' a)) :=
  nplus (pickFee_fast hw hm) (pickFee_fast hw hm)

theorem maskOut_fast (hl : Fast l) (hw : Fast w') (hm : Fast m') :
    TableBits (fun a => maskOut (l a) (w' a) (m' a)) :=
  pickOut_fast (nplus hl (pickFee_fast hw hm)) hw

theorem maskRows_fast (hl : Fast l) (hz : Fast z') (hw : Small w') (hd : Small d')
    (hR : Small R') (hm : Fast m') (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun a => maskRows (l a) (z' a) (w' a) (d' a) (R' a) (m' a) (S a) (T a)) := by
  have hb := compareWidth_small hw hd hR
  have hp := pickFee_fast hb.binary hm
  have he := edge_fast hd hR
  have h₀ : TableBits (fun a _ => z' a) := fun {_} _ => hz
  intro j hj
  exact concat_fast hp
    (pickRows_fast hl hb.binary (signHigh_fast hw.binary hs)
      (fixedWord_fast hz (intWord_fast hb (int_neg.comp he))) h₀ ht)
    (pickRows_fast (nplus hl hp) hb.binary (fixedWord_fast hz (intWord_fast hb he))
      (signHigh_fast hw.binary hs) h₀ (pickOut_fast hl hb.binary)) hj

theorem expWidth_fast (hp : Small p') (hR : Small R') :
    Fast (fun a => expWidth (p' a) (R' a)) := by
  have hu := (hp.add ((Small.const 2).mul hR)).add (Small.const 1)
  exact nplus (nprod (fast_const 2) hu.binary) (fast_const 4)

theorem expEvalFee_fast (hw : Small w') (hp : Small p') (hR : Small R') :
    Fast (fun a => expEvalFee (w' a) (p' a) (R' a)) := by
  have hu := hp.add (Small.const 1)
  exact polyFee_fast hw (hu.exp_terms hR) hu ((Small.const 2).mul hR)

theorem expFee_fast (hw : Small w') (hd : Small d') (hp : Small p') (hR : Small R') :
    Fast (fun a => expFee (w' a) (d' a) (p' a) (R' a)) :=
  nplus (expEvalFee_fast hw hp hR)
    (maskFee_fast (compareWidth_small hw hd hR).binary (expWidth_fast hp hR))

theorem expOut_fast (hl : Fast l) (hw : Small w') (hd : Small d') (hp : Small p')
    (hR : Small R') :
    TableBits (fun a => expOut (l a) (w' a) (d' a) (p' a) (R' a)) :=
  maskOut_fast (nplus hl (expEvalFee_fast hw hp hR)) (compareWidth_small hw hd hR).binary
    (expWidth_fast hp hR)

theorem expRows_fast (hl : Fast l) (hz : Fast z') (hw : Small w') (hd : Small d') (hp : Small p')
    (hR : Small R') (hs : TableBits S) :
    TableRows (fun a => expRows (l a) (z' a) (w' a) (d' a) (p' a) (R' a) (S a)) := by
  have hv := hp.add (Small.const 1)
  have hm := hv.exp_terms hR
  have hq := (Small.const 2).mul hR
  have hP := (A2TM.exponential hm).rescaled hd
  have he := expEvalFee_fast hw hp hR
  have hu := (hw.precision hm hv hq).sub ((hp.add hq).add (Small.const 1))
  intro j hj
  exact concat_fast he (polyRows_fast hl hz hw hm hv hq hP hs)
    (maskRows_fast (nplus hl he) hz hw hd hR (expWidth_fast hp hR) hs
      (beyond_fast hu.binary (polyOut_fast hl hz hw hm hv hq))) hj

theorem expMap_print (hw : Small w') (hd : Small d') (hp : Small p') (hR : Small R')
    (h : ∀ a, 0 < w' a) :
    BinaryPrinted (fun a => expMap (w' a) (d' a) (p' a) (R' a) (h a)) := by
  have h₁ := hw.comp TMPair.unpair.fst
  have h₂ := hd.comp TMPair.unpair.fst
  have h₃ := hp.comp TMPair.unpair.fst
  have h₄ := hR.comp TMPair.unpair.fst
  have hl := nplus h₁.binary (fast_const 2)
  refine ⟨nplus (fast_const 2) (expFee_fast hw hd hp hR),?_,?_⟩
  · intro j hj
    exact concat_fast (fast_const 2) firstPair_fast
      (expRows_fast hl h₁.binary h₁ h₂ h₃ h₄ initial_fast) hj
  · intro j hj
    have hr := ((h₃.add ((Small.const 2).mul h₄)).add (Small.const 1)).sub h₃
    exact beyond_fast hr.binary (expOut_fast hl h₁ h₂ h₃ h₄) hj

end PositiveElementary

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Elementary Log TM
section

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
    ComputesBits (logMap w d p hw) (code x) (code (shorten _ p (logValue d p x))) := by
  apply package_run
  intro v hz hx h
  exact shorten_stores (by omega) (log_run hw hz hx h)

theorem logScale_small (hw : Small w') (hd : Small d') (hp : Small p') :
    Small (fun a => logScale (w' a) (d' a) (p' a)) :=
  hw.precision ((hp.add (Small.const 1)).add (Small.const 3))
    (hp.add (Small.const 1)) (hw.add hd)

theorem logEvalFee_fast (hw : Small w') (hd : Small d') (hp : Small p') :
    Fast (fun a => logEvalFee (w' a) (d' a) (p' a)) :=
  polyFee_fast hw ((hp.add (Small.const 1)).add (Small.const 3))
    (hp.add (Small.const 1)) (hw.add hd)

theorem logStep_fast (hw : Small w') (hd : Small d') (hp : Small p') :
    Fast (fun a => logStep (w' a) (d' a) (p' a)) :=
  nplus (logEvalFee_fast hw hd hp)
    (pickFee_fast (nplus hw.binary (fast_const 2))
      (nplus (nprod (fast_const 2) (logScale_small hw hd hp).binary) (fast_const 4)))

theorem logBase_fast (hl : Fast l) (hw : Small w') (hd : Small d') (hp : Small p') (hi : Fast i) :
    Fast (fun a => logBase (l a) (w' a) (d' a) (p' a) (i a)) :=
  nplus hl (nprod (logStep_fast hw hd hp) hi)

theorem logAfter_fast (hl : Fast l) (hw : Small w') (hd : Small d') (hp : Small p') (hi : Fast i) :
    Fast (fun a => logAfter (l a) (w' a) (d' a) (p' a) (i a)) :=
  nplus (logBase_fast hl hw hd hp hi) (logEvalFee_fast hw hd hp)

theorem logPrev_fast (hl : Fast l) (hz : Fast z') (hw : Small w') (hd : Small d') (hp : Small p')
    (hi : Fast i) :
    TableBits (fun a => logPrev (l a) (z' a) (w' a) (d' a) (p' a) (i a)) := by
  intro j hj
  simp only [logPrev,ite_apply]
  have hb := logAfter_fast hl hw hd hp (nat_sub.comp (hi.pair (fast_const 1)))
  exact fast_if_eq (z:=0) hi hz (pickOut_fast hb (nplus hw.binary (fast_const 2)) hj)

theorem logOut_fast (hl : Fast l) (hz : Fast z') (hw : Small w') (hd : Small d') (hp : Small p') :
    TableBits (fun a => logOut (l a) (z' a) (w' a) (d' a) (p' a)) :=
  beyond_fast ((logScale_small hw hd hp).sub ((hp.add (hw.add hd)).add (Small.const 1))).binary
    (logPrev_fast hl hz hw hd hp hw.binary)

theorem logRows_fast (hl : Fast l) (hz : Fast z') (hw : Small w') (hd : Small d') (hp : Small p')
    (hs : TableBits S) :
    TableRows (fun a => logRows (l a) (z' a) (w' a) (d' a) (p' a) (S a)) := by
  intro j hj
  apply tile_fast (logStep_fast hw hd hp) hj
  intro k i hk hi
  have hb := logBase_fast hl hw hd hp hk
  have hc := logAfter_fast hl hw hd hp hk
  have hu := small_of_cap (min_binary hk hw.binary) hw (fun _ => min_le_right ..)
  have hv := hp.add (Small.const 1)
  have hm := hv.add (Small.const 3)
  have hq := hw.add hd
  have hP := (A2TM.logarithm hv hd hu).rescaled hd
  exact concat_fast (logEvalFee_fast hw hd hp) (polyRows_fast hb hz hw hm hv hq hP hs)
    (pickRows_fast hc (nplus hw.binary (fast_const 2)) (signHigh_fast hw.binary hs)
      (powerWord_fast hz hk) (logPrev_fast hl hz hw hd hp hk) (polyOut_fast hb hz hw hm hv hq)) hi

theorem logMap_print (hw : Small w') (hd : Small d') (hp : Small p')
    (h : ∀ a, 0 < w' a) :
    BinaryPrinted (fun a => logMap (w' a) (d' a) (p' a) (h a)) := by
  refine ⟨nplus (fast_const 2) (nprod (logStep_fast hw hd hp) hw.binary),?_,?_⟩
  · intro j hj
    have h₁ := hw.comp TMPair.unpair.fst
    have h₂ := hd.comp TMPair.unpair.fst
    have h₃ := hp.comp TMPair.unpair.fst
    exact concat_fast (fast_const 2) firstPair_fast
      (logRows_fast (nplus h₁.binary (fast_const 2)) h₁.binary h₁ h₂ h₃ initial_fast) hj
  · have h₁ := hw.comp TMPair.unpair.fst
    have h₂ := hd.comp TMPair.unpair.fst
    have h₃ := hp.comp TMPair.unpair.fst
    have hr := ((h₃.add (h₁.add h₂)).add (Small.const 1)).sub h₃
    intro j hj
    exact beyond_fast hr.binary
      (logOut_fast (nplus h₁.binary (fast_const 2)) h₁.binary h₁ h₂ h₃) hj

end PositiveElementary

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Elementary Cost
section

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
    IsPolynomial (fun a => pickFee (w a) (m a)) :=
  (((const 1).add ((const 7).mul hw)).add (const 9)).add ((const 4).mul hm)

theorem workWidth_poly (hw : IsPolynomial w) (hm : IsPolynomial m) (hp : IsPolynomial p)
    (hq : IsPolynomial q) :
    IsPolynomial (fun a => workWidth (w a) (m a) (p a) (q a)) :=
  ((const 2).mul (precision_size hw hm hp hq)).add (const 4)

theorem polyFee_poly (hw : IsPolynomial w) (hm : IsPolynomial m) (hp : IsPolynomial p)
    (hq : IsPolynomial q) :
    IsPolynomial (fun a => polyFee (w a) (m a) (p a) (q a)) := by
  have hb := workWidth_poly hw hm hp hq
  have hs := (const 1).add ((const 9).mul hb)
  have ht := (((const 4).mul hb).add hs).mul (hb.add (const 1))
  exact (ht.add hs).mul hm

theorem logMap_cost (hw : IsPolynomial w) (hd : IsPolynomial d) (hp : IsPolynomial p)
    (h : ∀ a, 0 < w a) :
    IsPolynomial (fun a => (logMap (w a) (d a) (p a) (h a)).count) := by
  have hv := hp.add (const 1)
  have hm := hv.add (const 3)
  have hq := hw.add hd
  have he := polyFee_poly hw hm hv hq
  have hs := pickFee_poly (hw.add (const 2)) (workWidth_poly hw hm hv hq)
  exact (const 2).add ((he.add hs).mul hw)

theorem expMap_cost (hw : IsPolynomial w) (hd : IsPolynomial d) (hp : IsPolynomial p)
    (hR : IsPolynomial R) (h : ∀ a, 0 < w a) :
    IsPolynomial (fun a => (expMap (w a) (d a) (p a) (R a) (h a)).count) := by
  have hv := hp.add (const 1)
  have hm := (((const 4).mul hR).add hv).add (const 2)
  have hq := (const 2).mul hR
  have he := polyFee_poly hw hm hv hq
  have hc := ((hw.add hd).add hR).add (const 4)
  have ht := ((const 2).mul ((hp.add hq).add (const 1))).add (const 4)
  have hs := pickFee_poly hc ht
  exact (const 2).add (he.add (hs.add hs))

end PositiveElementary

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Elementary
section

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
    ComputesBits (positiveLogMap L) (code x) (code (positiveLogWord L x)) :=
  logMap_run (p L) (p L) (by unfold w; omega : 0 < w L) x

theorem positiveExpMap_run (L : ℕ) (x : Word L) :
    ComputesBits (positiveExpMap L) (code x) (code (positiveExpWord L x)) :=
  expMap_run (p L) (p L) (radius L) (by unfold w; omega : 0 < w L) x

theorem positiveLogMap_print {L : ℕ → ℕ} (hL : Small L) :
    BinaryPrinted (fun a => positiveLogMap (L a)) := by
  have hp := (Small.const 5000).mul (hL.pow 2)
  have hw := ((Small.const 2).mul hp).add (Small.const 4)
  exact logMap_print hw hp hp (fun _ => by omega)

theorem positiveExpMap_print {L : ℕ → ℕ} (hL : Small L) :
    BinaryPrinted (fun a => positiveExpMap (L a)) := by
  have hp := (Small.const 5000).mul (hL.pow 2)
  have hw := ((Small.const 2).mul hp).add (Small.const 4)
  have hR := ((Small.const 2).mul hL).add (Small.const 4)
  exact expMap_print hw hp hp hR (fun _ => by omega)

open ElementarySize (const)

theorem positiveLogMap_cost : IsPolynomial (fun L => (positiveLogMap L).count) := by
  have hp := (const 5000).mul (ElementarySize.index.pow 2)
  have hw := ((const 2).mul hp).add (const 4)
  exact logMap_cost hw hp hp (fun _ => by omega)

theorem positiveExpMap_cost : IsPolynomial (fun L => (positiveExpMap L).count) := by
  have hp := (const 5000).mul (ElementarySize.index.pow 2)
  have hw := ((const 2).mul hp).add (const 4)
  have hR := ((const 2).mul ElementarySize.index).add (const 4)
  exact expMap_cost hw hp hp hR (fun _ => by omega)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Call
section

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
    ‖pvKeep r a src‖ = 1 ∧ ‖pvKeep r a dst‖ = 1 := by
  have hi : Function.Injective (fun k : Fin (n+1) => code k) := BitCircuit.Encoding.inj
  have h (k : Fin (n+1)) (μ : Sorted k d) := SchurMiddle.norm_eq _ _ (valid k (a.val k) μ)
  have hv : ‖pvKeep r a src‖^2 = 1 := by
    rw [pvKeep,energy _ hi]
    simp only [energy _ (hr _),norm_sq,SchurCode.load_norm_sq]
    exact a.property
  have hw : ‖pvKeep r a dst‖^2 = ‖pvKeep r a src‖^2 := by
    simp only [pvKeep,energy _ hi,energy _ (hr _),h]
  constructor
  · exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hv.trans (one_pow _).symm)
  · exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hw.trans (hv.trans (one_pow _).symm))

abbrev pvCallWidth (n t b : ℕ) := bits (n+1) + (t+(W n+b))

theorem pvCallFit (n t b : ℕ) : bits (n+1) + (t+W n) ≤ pvCallWidth n t b :=
  Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_right _ _) _) _

def pvCall (t : ℕ) (c : Circuit (W n+b)) : Circuit (pvCallWidth n t b) :=
  carry (width (Fin (n+1))) (carry t c)

theorem pvCall_run (r : pvTag n d t) (hr : ∀ k, Function.Injective (r k))
    {c : Circuit (W n+b)}
    (hc : ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ b s) - clean _ b t‖ ≤ δ)
    (hδ : 0 ≤ δ) (a : VariableInput n d) :
    ‖run (pvCall t c) (ReachPad (pvCallFit n t b) (pvKeep r a src)) -
      ReachPad (pvCallFit n t b) (pvKeep r a dst)‖ ≤ δ := by
  have hw := Nat.le_add_right (W n) b
  have ht := Nat.add_le_add_left hw t
  apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
  have hi : Function.Injective (fun k : Fin (n+1) => code k) := BitCircuit.Encoding.inj
  rw [pvCall,pvKeep,pvKeep,difference ht _ hi]
  calc
    _ ≤ ∑ k, δ^2 * (∑ x, ‖a.val k x‖^2) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [difference hw _ (hr k),← SchurCode.load_norm_sq (SchurCode.code k.val d).input,
        ← norm_sq k (a.val k),Finset.mul_sum]
      refine Finset.sum_le_sum fun μ _ => ?_
      rw [ReachPad_add,← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (SchurMiddle.scaled c hc _ _ (valid k (a.val k) μ)) 2
    _ = δ^2 := by rw [← Finset.mul_sum,a.property,mul_one]

theorem pvCall_length (t : ℕ) (c : Circuit (W n+b)) :
    (pvCall t c).length = c.length := by
  rw [pvCall,SchurControl.length,SchurControl.length]

theorem pvCall_print {c : ∀ q, Circuit (W (f q)+h q)} (hn : Fast f) (ht : Fast g)
    (hc : Uniform parameters (fun q => W (f q)+h q) c) :
    Uniform parameters (fun q => pvCallWidth (f q) (g q) (h q))
      (fun q => pvCall (g q) (c q)) :=
  carry_uniform (carry_uniform hc ht) (small_index.comp (nplus hn (fast_const 1))).binary

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Packed
section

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

theorem pvKey_inj (k : Fin (n+1)) : Function.Injective (pvKey n d k) :=
  fun _ _ he => SchurVariable.injective k (congrArg Packed.data (BitCircuit.Encoding.inj he))

theorem pvKeep_src (a : VariableInput n d) : pvKeep (pvKey n d) a src = pvImages a := by
  simp only [pvKeep,SchurControl.store,src,map_sum,map_smul,slot_ket,pack_turn]
  rfl

theorem pvKeep_dst (a : VariableInput n d) : pvKeep (pvKey n d) a dst = pvLabels a := by
  simp only [pvKeep,SchurControl.store,dst,map_sum,map_smul,slot_ket,pack_turn]
  rfl

theorem pvMiddle_norm (a : VariableInput n d) :
    ‖pvImages a‖ = 1 ∧ ‖pvLabels a‖ = 1 := by
  rw [← pvKeep_src,← pvKeep_dst]
  exact pvKeep_norm _ pvKey_inj a

theorem pvMiddle_run {c : Circuit (W n+b)}
    (hc : ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ b s) - clean _ b t‖ ≤ δ)
    (hδ : 0 ≤ δ) (a : VariableInput n d) :
    ‖run (pvMiddle d c) (ReachPad (pvMiddleFit n d b) (pvImages a)) -
      ReachPad (pvMiddleFit n d b) (pvLabels a)‖ ≤ δ := by
  rw [← pvKeep_src,← pvKeep_dst]
  exact pvCall_run _ pvKey_inj hc hδ a

theorem pvSpan_fast (hn : Fast f) (hd : Fast g) : Fast (fun q => pvSpan (f q) (g q)) :=
  nplus (small_index.comp (nplus hn (fast_const 1))).binary (decodeSrcSpan_fast hn (nplus hd hn))

theorem pvMiddleWidth_fast (hn : Fast f) (hd : Fast g) (hb : Fast h) :
    Fast (fun q => pvMiddleWidth (f q) (g q) (h q)) :=
  nplus (small_index.comp (nplus hn (fast_const 1))).binary
    (nplus (digitLength_fast hn (nplus hd hn)) (nplus (recordSize_fast.comp hn) hb))

theorem pvMiddle_print {c : ∀ q, Circuit (W (f q)+h q)} (hn : Fast f) (hd : Fast g)
    (hc : Uniform parameters (fun q => W (f q)+h q) c) :
    Uniform parameters (fun q => pvMiddleWidth (f q) (g q) (h q))
      (fun q => pvMiddle (g q) (c q)) :=
  pvCall_print hn (digitLength_fast hn (nplus hd hn)) hc

theorem pvMiddle_ordinary (r : R n d) (hr : ∀ k, Function.Injective (r k))
    {c : Circuit (W n+b)}
    (hc : ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ b s) - clean _ b t‖ ≤ δ)
    (hδ : 0 ≤ δ) (a : VariableInput n d) :
    ‖run (pvCall (SchurVariable.t n d) c)
        (ReachPad (pvCallFit n (SchurVariable.t n d) b) (SchurVariable.onImages r a)) -
      ReachPad (pvCallFit n (SchurVariable.t n d) b) (SchurVariable.onLabels r a)‖ ≤ δ := by
  have hj (k : Fin (n+1)) : Function.Injective (fun μ => code (r k μ)) :=
    BitCircuit.Encoding.inj.comp (hr k)
  have hv := pvCall_run _ hj hc hδ a
  simp only [pvKeep,SchurControl.store,src,dst,map_sum,map_smul,slot_ket,pack_turn,
    SchurVariable.onImages,SchurVariable.onLabels] at hv ⊢
  exact hv

theorem pvMiddle_ordinary_print {c : ∀ q, Circuit (W (f q)+h q)} (hn : Fast f) (hd : Fast g)
    (hc : Uniform parameters (fun q => W (f q)+h q) c) :
    Uniform parameters (fun q => pvCallWidth (f q) (SchurVariable.t (f q) (g q)) (h q))
      (fun q => pvCall (SchurVariable.t (f q) (g q)) (c q)) := by
  apply pvCall_print hn _ hc
  have he : (fun q => SchurVariable.t (f q) (g q)) =
      (fun q => digitLength (f q) (g q+f q)) := by
    funext q
    unfold SchurVariable.t Tableaux.Word
    rw [BitCircuit.width_function,Fintype.card_fin]
    rfl
  rw [he]
  exact digitLength_fast hn (nplus hd hn)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Update
section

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

theorem pvUpdate_before (N w : ℕ) : Accepts (N+pvUpdatePrice w) w (pvUpdateOut N w) := by
  simp only [pvUpdatePrice,← Nat.add_assoc]
  exact moved_before _ _

theorem pvUpdate_safe (hz : z+2 ≤ N) (ha : a<N)
    (hx : Accepts N w X) (hy : Accepts N w Y) :
    Live N (pvUpdatePrice w) (pvUpdateRows N z w a X Y) := by
  have hu := (fixedWord_safe z 1 w).weaken hz
  refine concat_safe (sum_safe hx hu) (concat_safe
    (sum_safe (hy.weaken (Nat.le_add_right ..)) (hu.weaken (Nat.le_add_right ..))) ?_)
  refine concat_safe (pair_safe (hx.weaken ?_) (sum_before _ _) false)
    (move_safe (pair_before _ _) ((sum_before _ _).weaken ?_) ?_) <;> omega

theorem pvPair_run {x y : BitVec w} (hx : Stores v X x) (hy : Stores v Y y)
    (hr : Runs N (countPair w) (pairRows N w false X Y) v) :
    Stores v (pairResult N w) (if x.ult y then y else x) := by
  obtain ⟨hc,hm⟩ := concat_run hr
  have he := compare_result hc (stores_nat.mp hx) (stores_nat.mp hy) x.isLt y.isLt
  rw [BitVec.ult_eq_decide,← he]
  exact move_stores (X:=Y) (Y:=X) hm hy hx

theorem pvUpdate_run {x y : Digit n} (hz : FixedPair v z) (hx : Stores v X x)
    (hy : Stores v Y y)
    (hr : Runs N (pvUpdatePrice (digits n)) (pvUpdateRows N z (digits n) a X Y) v) :
    Stores v (pvUpdateOut N (digits n)) (SchurPad.update (n:=n) (v a,x,y)) := by
  obtain ⟨ht,hr⟩ := concat_run hr
  obtain ⟨hu,hr⟩ := concat_run hr
  obtain ⟨hp,hm⟩ := concat_run hr
  have h1 := const_stores hz 1 (digits n)
  exact move_stores hm (pvPair_run hx (sum_run hy h1 hu) hp) (sum_run hx h1 ht)

theorem pvUpdatePrice_fast (hw : Fast g) :
    Fast (fun q => pvUpdatePrice (g q)) :=
  nplus (sumFee_fast hw) (nplus (sumFee_fast hw)
    (nplus (countPair_fast hw) (nprod (fast_const 4) hw)))

theorem pvUpdateEnd_fast (hn : Fast f) (hw : Fast g) :
    Fast (fun q => pvUpdateEnd (f q) (g q)) :=
  nplus (nplus (nplus hn (sumFee_fast hw)) (sumFee_fast hw)) (countPair_fast hw)

theorem pvUpdateOut_fast (hn : Fast f) (hw : Fast g) :
    TableBits (fun q => pvUpdateOut (f q) (g q)) :=
  fun {_} hi => moved_fast (pvUpdateEnd_fast hn hw) hi

theorem pvUpdateRows_fast (hn : Fast f) (hz : Fast l) (hw : Fast g) (ha : Fast e)
    (hx : TableBits S) (hy : TableBits T) :
    TableRows (fun q => pvUpdateRows (f q) (l q) (g q) (e q) (S q) (T q)) := by
  have hs := sumFee_fast hw
  have hu : TableBits (fun q => fixedWord (l q) 1) := fixedWord_fast hz (fast_const 1)
  have hb := nplus hn hs
  have hc := nplus hb hs
  intro i hi
  apply concat_fast hs (sumRows_fast hn hx hu) _ hi
  intro j hj
  apply concat_fast hs (sumRows_fast hb hy hu) _ hj
  intro k hk
  apply concat_fast (countPair_fast hw)
    (pairRows_fast hc hw (fast_const false) hx (sumWord_fast hb)) _ hk
  intro a ha'
  exact move_fast (pvUpdateEnd_fast hn hw) ha (pairResult_fast hc hw) (sumWord_fast hn) ha'

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Fold
section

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
    P.foldBase k (i+1) = P.foldBase k i+k+4*m := by
  unfold foldBase foldFee
  rw [Nat.mul_succ]
  omega

theorem foldOut_ready (P : BinaryMap n m) (k i : ℕ) :
    Accepts (P.foldBase k i) m (P.foldOut k i) := by
  cases i with
  | zero =>
    rw [foldOut,if_pos rfl,foldBase,Nat.mul_zero,Nat.add_zero]
    exact P.ready
  | succ i =>
    rw [foldOut,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one,foldBase_next]
    exact moved_before _ _

theorem foldIn_ready (P : BinaryMap n m) (k i : ℕ) :
    Accepts (P.foldBase k i) (n+m) (P.foldIn k i) :=
  join_safe (fun _ hi => hi.trans_le ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
    (P.foldOut_ready k i)

theorem foldStep_safe (P : BinaryMap n m) (D : ℕ → BinaryMap (n+m) m) (k i : ℕ)
    (hk : ∀ j, (D j).count≤k) :
    Live (P.foldBase k i) (foldFee k m) (P.foldStep D k i hk) := by
  let Q := (D i).pad k (hk i)
  have hr := Q.push_ready (P.foldIn_ready k i)
  exact concat_safe (Q.push_safe (P.foldIn_ready k i)) (move_safe hr hr (hr 0 P.pos))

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
    Reads v (P.foldOut k (i+1)) y := by
  obtain ⟨ha,hb⟩ := concat_run hr
  have hh := push_run (hd.pad (hk i)) (hx.joined hs) ha
  have ht := move_reads hh hh hb
  rw [ite_self] at ht
  rw [foldOut,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
  exact ht

theorem fold_run {D : ℕ → BinaryMap (n+m) m} {u : ℕ → Bits m}
    (hk : ∀ i, (D i).count≤k) (hp : ComputesBits P x (u 0))
    (hd : ∀ i<t, ComputesBits (D i) (join x (u i)) (u (i+1))) (hx : AtBits v 0 x)
    (hr : Runs n (P.fold D k t hk).count (P.fold D k t hk).rows v) (i : ℕ) (hi : i≤t) :
    Reads v (P.foldOut k i) (u i) := by
  dsimp only [fold] at hr
  obtain ⟨ha,hb⟩ := concat_run hr
  induction i with
  | zero =>
    rw [foldOut,if_pos rfl]
    exact hp _ hx ha
  | succ i ih =>
    exact foldStep_run hk P (reads_seq hx) (ih (by omega)) (hd i hi) (tile_run hb i hi)

end BinaryMap

theorem ComputesBits.fold {D : ℕ → BinaryMap (n+m) m} {u : ℕ → Bits m}
    (hp : ComputesBits P x (u 0))
    (hd : ∀ i<t, ComputesBits (D i) (join x (u i)) (u (i+1))) (hk : ∀ i, (D i).count≤k) :
    ComputesBits (P.fold D k t hk) x (u t) :=
  fun _ hx hr => BinaryMap.fold_run hk hp hd hx hr t le_rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Scan
section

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
    Accepts (pvShell n t) (digits n) (pvWire n t i j) := by
  refine (wordAt_before _ (n*4+1) _ _ (by omega)).weaken ?_
  change 0+digits n+t+(n*4+1)*digits n ≤ digits n+(t+(n*4+1)*digits n)+1
  omega

theorem pvWire_read {x : Bits t} (hp : AtBits v 0 (pvInput P x rev))
    (i : Fin n) (j : Fin 4) :
    Stores v (pvWire n t i.val j.val)
      (raw (if rev then full P else P) (DecodeWiring.slot i j)) := by
  have hv := (at_join.mp (at_join.mp hp).2).2
  rw [← SchurPad.frame_code] at hv
  exact stores_code.mpr (packed_at hv (DecodeWiring.slot i j))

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
    Accepts (pvTickStart n t i) (digits n) (pvHistory n t i) := by
  cases i with
  | zero =>
    simp only [pvHistory,if_true,pvTickStart,Nat.mul_zero,Nat.add_zero]
    exact fixedWord_safe _ _ _
  | succ i =>
    rw [pvHistory,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
    rw [show pvTickStart n t (i+1) = pvNext n t i+pvUpdatePrice (digits n) by
      simp only [pvNext,pvTickStart,pvTickPrice,Nat.mul_succ,Nat.add_assoc]]
    exact pvUpdate_before _ _

theorem pvScan_safe (n t : ℕ) :
    Live (pvShell n t+2) (pvScanPrice n) (pvScanRows n t) := by
  apply tile_safe
  intro i hi
  have he : pvShell n t+2 ≤ pvTickStart n t i := Nat.le_add_right _ _
  have hd : digits n ≤ pvShell n t := by unfold pvShell pvData; omega
  have hc : pvLive n t i < pvNext n t i := by unfold pvLive pvNext pvCheckPrice; omega
  have hn : pvTickStart n t i ≤ pvNext n t i := Nat.le_add_right _ _
  exact concat_safe (compare_safe ((fixedWord_safe _ _ _).weaken he)
    ((seq_safe _).weaken (by omega)))
    (pvUpdate_safe (he.trans hn) hc ((pvHistory_before _ _ _).weaken hn)
      ((pvWire_before hi (by decide : 1<4) t).weaken (by omega)))

theorem pvLive_run {x : Bits t} (hp : AtBits v 0 (pvInput P x rev))
    (hz : FixedPair v (pvShell n t))
    (hr : Runs (pvShell n t+2) (pvScanPrice n) (pvScanRows n t) v)
    (i : Fin n) : v (pvLive n t i.val) = decide (i.val < P.1.val) := by
  have h := (concat_run (tile_run hr i.val i.isLt)).1
  have he := (reads_word (fin_numbered P.1)).mp (reads_seq (at_join.mp hp).1)
  have hd := SchurPad.digit_bound n
  exact compare_result h (fixedWord_run hz _ (digits n)) he (by omega) (by omega)

theorem pvHistory_run {x : Bits t} (hp : AtBits v 0 (pvInput P x rev))
    (hz : FixedPair v (pvShell n t))
    (hr : Runs (pvShell n t+2) (pvScanPrice n) (pvScanRows n t) v) (i : ℕ) (hi : i ≤ n) :
    Stores v (pvHistory n t i) (state P i) := by
  induction i with
  | zero => exact const_stores hz 0 _
  | succ i ih =>
    rw [pvHistory,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
    let j : Fin n := ⟨i,hi⟩
    have he := (concat_run (tile_run hr i hi)).2
    have ht := pvUpdate_run hz (ih (by omega)) (pvWire_read hp j 1) he
    rw [pvLive_run hp hz hr j] at ht
    rw [← SchurPad.update_eq P j]
    cases rev
    · exact ht
    · by_cases hj : j.val < P.1.val
      · simp only [if_true,SchurPad.raw_eq P j 1 hj] at ht
        exact ht
      · simp only [SchurPad.update,decide_eq_false hj,Bool.false_eq_true,if_false] at ht ⊢
        exact ht

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Fold TM
section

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
    Fast (fun q => foldFee (l q) (g q)) :=
  nplus hk (nprod (fast_const 4) hm)

theorem foldBase_fast (hp : BinaryPrinted F) (hn : Fast f) (hm : Fast g) (hk : Fast l)
    (hi : Fast h) : Fast (fun q => (F q).foldBase (l q) (h q)) :=
  nplus (nplus hn hp.count) (nprod (foldFee_fast hk hm) hi)

theorem foldOut_fast (hp : BinaryPrinted F) (hn : Fast f) (hm : Fast g) (hk : Fast l)
    (hi : Fast h) : TableBits (fun q => (F q).foldOut (l q) (h q)) := by
  intro j hj
  simp only [foldOut,ite_apply]
  exact fast_if_eq (z:=0) hi (hp.out_at fast_id hj)
    (moved_fast (nplus (foldBase_fast hp hn hm hk (nat_sub.comp (hi.pair (fast_const 1)))) hk) hj)

theorem foldIn_fast (hp : BinaryPrinted F) (hn : Fast f) (hm : Fast g) (hk : Fast l)
    (hi : Fast h) : TableBits (fun q => (F q).foldIn (l q) (h q)) :=
  joinAt_fast hn (A:=fun _ => id) (fun {_} hj => hj) (foldOut_fast hp hn hm hk hi)

theorem foldStep_fast {D : ∀ q, ℕ → BinaryMap (f q+g q) (g q)}
    (hp : BinaryPrinted F) (hn : Fast f) (hm : Fast g) (hk : Fast l)
    (hi : Fast h) (hb : ∀ q i, (D q i).count ≤ l q)
    (hd : BinaryPrinted (fun q => D q (h q))) :
    TableRows (fun q => (F q).foldStep (D q) (l q) (h q) (hb q)) := by
  have hu := hd.pad hk (fun q => hb q (h q))
  have ht := foldBase_fast hp hn hm hk hi
  have he : TableBits (fun q => (F q).foldIn (l q) (h q)) :=
    foldIn_fast hp hn hm hk hi
  have hy : TableBits (fun q => (D q (h q)).pushOut ((F q).foldBase (l q) (h q))
      ((F q).foldIn (l q) (h q))) :=
    pushOut_fast (nplus hn hm) ht he (hd.out_at fast_id)
  intro j hj
  exact concat_fast hk (pushRows_fast (nplus hn hm) ht he (hu.rows_at fast_id))
    (move_fast (nplus ht hk) (hy (fast_const 0)) hy hy) hj

end BinaryMap

theorem BinaryPrinted.fold {D : ∀ q, ℕ → BinaryMap (f q+g q) (g q)}
    (hp : BinaryPrinted F) (hn : Fast f) (hm : Fast g) (hk : Fast l) (ht : Fast h)
    (hb : ∀ q i, (D q i).count ≤ l q)
    (hd : BinaryPrinted (fun q : ℕ => D q.unpair.1 q.unpair.2)) :
    BinaryPrinted (fun q => (F q).fold (D q) (l q) (h q) (hb q)) := by
  have ha := TMPair.unpair.fst
  have hx := hn.comp ha
  have hy := hm.comp ha
  have hz := hk.comp ha
  have hu := hp.reindex ha
  refine ⟨nplus hp.count (nprod (BinaryMap.foldFee_fast hk hm) ht),?_,
    BinaryMap.foldOut_fast hu hx hy hz (ht.comp ha)⟩
  intro i hi
  apply concat_fast (hp.count.comp ha) hp.rows _ hi
  intro j hj
  apply tile_fast (BinaryMap.foldFee_fast hz hy) hj
  intro r s hr hs
  exact BinaryMap.foldStep_fast (D:=fun q => D q.unpair.1) hu hx hy hz hr
    (fun q => hb q.unpair.1) (atPair (D:=D) hd ha hr) hs

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Fields
section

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
    pvLive n t i < pvPatchStart n t := by
  have h := Nat.mul_le_mul_left (pvTickPrice n) hi
  rw [Nat.mul_succ] at h
  have hu : 7*digits n < pvTickPrice n := by unfold pvTickPrice pvCheckPrice; omega
  unfold pvLive pvTickStart pvPatchStart pvScanPrice
  omega

theorem pvDefault_safe (hi : i<n) (t j : ℕ) (rev : Bool) :
    Accepts (pvPatchStart n t) (digits n) (pvDefault n t rev i j) := by
  have hb := pvLive_before hi t
  have hp := (pvHistory_before n t i).weaken
    (show pvTickStart n t i ≤ pvPatchStart n t from (Nat.le_add_right _ _).trans hb.le)
  have hz := (fixedWord_safe (pvShell n t) 0 (digits n)).weaken
    (show pvShell n t+2 ≤ pvPatchStart n t from Nat.le_add_right ..)
  unfold pvDefault
  split_ifs <;> assumption

theorem pvPatch_safe (n t : ℕ) (rev : Bool) :
    Live (pvPatchStart n t) (pvPatchPrice n) (pvPatchRows n t rev) := by
  apply tile_safe
  intro i hi
  apply tile_safe
  intro j hj
  have hu : pvPatchStart n t ≤ pvPatchAt n t i j :=
    (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have hb : pvShell n t ≤ pvPatchAt n t i j := by unfold pvPatchStart at hu; omega
  exact move_safe ((pvWire_before hi hj t).weaken hb)
    ((pvDefault_safe hi t j rev).weaken hu) ((pvLive_before hi t).trans_le hu)

theorem pvEmit_safe (n t : ℕ) (rev : Bool) :
    Available (pvPatchStart n t+pvPatchPrice n) (n*4+1) (digits n) (pvEmit n t rev) := by
  intro i hi
  have hu : pvShell n t+2 ≤ pvPatchStart n t+pvPatchPrice n :=
    (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  rw [pvEmit]
  split
  · split
    · apply (seq_safe _).weaken
      unfold pvShell pvData at hu
      omega
    · exact (fixedWord_safe _ _ _).weaken hu
  · have hb : (i-1)/4<n := by omega
    have hc : (i-1)%4<4 := by omega
    have h₁ := Nat.mul_le_mul_left (4*digits n*4) hb
    have h₂ := Nat.mul_le_mul_left (4*digits n) hc
    rw [Nat.mul_succ] at h₁ h₂
    refine (moved_before _ _).weaken ?_
    unfold pvPatchAt pvPatchPrice
    omega

theorem pvDefault_run {x : Bits t} (hp : AtBits v 0 (pvInput P x rev))
    (hz : FixedPair v (pvShell n t))
    (hr : Runs (pvShell n t+2) (pvScanPrice n) (pvScanRows n t) v)
    (i : Fin n) (j : Fin 4) :
    Stores v (pvDefault n t rev i.val j.val)
      (if rev then (0 : Digit n) else if j=1 ∨ j=3 then state P i.val else 0) := by
  have hf : Stores v (fixedWord (pvShell n t) 0) (0 : Digit n) := const_stores hz 0 _
  have hs := pvHistory_run hp hz hr i.val i.isLt.le
  cases rev <;> fin_cases j <;> first | exact hf | exact hs

theorem pvPatch_run {x : Bits t} (hp : AtBits v 0 (pvInput P x rev))
    (hz : FixedPair v (pvShell n t))
    (hr : Runs (pvShell n t+2) (pvScanPrice n) (pvScanRows n t) v)
    (hh : Runs (pvPatchStart n t) (pvPatchPrice n) (pvPatchRows n t rev) v)
    (i : Fin n) (j : Fin 4) :
    Stores v (moved (pvPatchAt n t i.val j.val))
      (raw (if !rev then full P else P) (DecodeWiring.slot i j)) := by
  have he := move_stores (tile_run (tile_run hh i.val i.isLt) j.val j.isLt)
    (pvWire_read hp i j) (pvDefault_run hp hz hr i j)
  rw [pvLive_run hp hz hr i] at he
  cases rev
  · simp only [Bool.not_false,if_true,SchurPad.fill_eq P i j]
    simp only [Bool.false_eq_true,if_false,decide_eq_true_eq] at he
    exact he
  · simp only [Bool.not_true,Bool.false_eq_true,if_false,SchurPad.clear_eq P i j]
    simp only [if_true,decide_eq_true_eq] at he
    exact he

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Maps
section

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
      ((FourierCode.code n).output (if !rev then full P else P)) := by
  rw [← SchurPad.frame_code]
  refine reads_packed (x:=SchurPad.frame (if !rev then full P else P)) (Z:=pvEmit n t rev) ?_
  intro s
  apply stores_code.mp
  cases s using Fin.cases with
  | zero =>
    cases rev
    · exact const_stores hz n (digits n)
    · change Stores v id (RoutingCircuit.toBits P.1)
      rw [stores_nat,RoutingCircuit.toBits_val]
      exact (reads_word (fin_numbered P.1)).mp (reads_seq (at_join.mp hp).1)
  | succ a =>
    obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin 4 ≃ Fin (n*4)).surjective a
    change Stores v (pvEmit n t rev (j.val+4*i.val+1)) _
    rw [pvEmit,if_neg (by omega),Nat.add_sub_cancel,Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt j.isLt,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
    exact pvPatch_run hp hz hr hh i j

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
    Accepts (pvShell n t+pvPrice n) (pvShell n t) (pvOut n t rev) := by
  rw [pvPrice,← Nat.add_assoc,← Nat.add_assoc]
  have ha : pvShell n t+2 ≤ pvPatchStart n t+pvPatchPrice n :=
    (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have hu : 0+digits n+t ≤ pvPatchStart n t+pvPatchPrice n := by
    unfold pvShell pvData at ha
    omega
  exact join_safe (join_safe ((seq_safe _).weaken ((Nat.le_add_right _ t).trans
    (by rwa [Nat.zero_add] at hu)))
    (join_safe ((seq_at _ _).weaken hu) (interleave_safe (pvEmit_safe n t rev))))
    ((fixedWord_safe _ _ _).weaken ha)

def pvMap (n t : ℕ) (rev : Bool) : BinaryMap (pvShell n t) (pvShell n t) where
  count := pvPrice n
  rows := pvRows n t rev
  out := pvOut n t rev
  pos := Nat.succ_pos _
  safe := concat_safe (firstPair_safe _) (concat_safe (pvScan_safe n t) (pvPatch_safe n t rev))
  ready := pvOut_before n t rev

theorem pvMap_run (P : Pairs n) (x : Bits t) (rev : Bool) :
    ComputesBits (pvMap n t rev) (join (pvInput P x rev) (zeros 1))
      (join (pvInput P x (!rev)) (zeros 1)) := by
  intro v hv hh
  have hp := (at_join.mp hv).1
  obtain ⟨hk,hx⟩ := at_join.mp hp
  obtain ⟨hf,hh⟩ := concat_run hh
  obtain ⟨hr,ha⟩ := concat_run hh
  have hz := firstPair_run hf
  exact ((reads_seq hk).joined ((reads_at (at_join.mp hx).1).joined
    (pvEmit_run hp hz hr ha))).joined
      (fun i => ((fixedWord_run hz 0 1) _ i.isLt).trans (Nat.testBit_lt_two_pow (Nat.two_pow_pos _)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Scan TM
section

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

theorem pvDigits_fast (hn : Fast f) : Fast (fun q => digits (f q)) :=
  (small_index.comp (nplus hn (fast_const 1))).binary

theorem pvData_fast (hn : Fast f) (ht : Fast g) : Fast (fun q => pvData (f q) (g q)) :=
  nplus (pvDigits_fast hn) (nplus ht (recordSize_fast.comp hn))

theorem pvShell_fast (hn : Fast f) (ht : Fast g) : Fast (fun q => pvShell (f q) (g q)) :=
  nplus (pvData_fast hn ht) (fast_const 1)

theorem pvWire_fast (hn : Fast f) (ht : Fast g) (hi : Fast h) (hj : Fast e) :
    TableBits (fun q => pvWire (f q) (g q) (h q) (e q)) :=
  wordAt_fast (nplus (nplus (fast_const 0) (pvDigits_fast hn)) ht) (pvDigits_fast hn)
    (nplus (nplus hj (nprod (fast_const 4) hi)) (fast_const 1))

theorem pvCheckPrice_fast (hn : Fast f) :
    Fast (fun q => pvCheckPrice (f q)) :=
  nplus (fast_const 1) (nprod (fast_const 7) (pvDigits_fast hn))

theorem pvTickPrice_fast (hn : Fast f) :
    Fast (fun q => pvTickPrice (f q)) :=
  nplus (pvCheckPrice_fast hn) (pvUpdatePrice_fast (pvDigits_fast hn))

theorem pvTickStart_fast (hn : Fast f) (ht : Fast g) (hi : Fast h) :
    Fast (fun q => pvTickStart (f q) (g q) (h q)) :=
  nplus (nplus (pvShell_fast hn ht) (fast_const 2)) (nprod (pvTickPrice_fast hn) hi)

theorem pvLive_fast (hn : Fast f) (ht : Fast g) (hi : Fast h) :
    Fast (fun q => pvLive (f q) (g q) (h q)) :=
  nplus (pvTickStart_fast hn ht hi) (nprod (fast_const 7) (pvDigits_fast hn))

theorem pvNext_fast (hn : Fast f) (ht : Fast g) (hi : Fast h) :
    Fast (fun q => pvNext (f q) (g q) (h q)) :=
  nplus (pvTickStart_fast hn ht hi) (pvCheckPrice_fast hn)

theorem pvHistory_fast (hn : Fast f) (ht : Fast g) (hi : Fast h) :
    TableBits (fun q => pvHistory (f q) (g q) (h q)) := by
  intro j hj
  simp only [pvHistory,ite_apply]
  exact fast_if_eq (z:=0) hi (fixedWord_fast (pvShell_fast hn ht) (fast_const 0) hj)
    (pvUpdateOut_fast (pvNext_fast hn ht (nat_sub.comp (hi.pair (fast_const 1))))
      (pvDigits_fast hn) hj)

theorem pvTickRows_fast (hn : Fast f) (ht : Fast g) (hi : Fast h) :
    TableRows (fun q => pvTickRows (f q) (g q) (h q)) := by
  intro j hj
  have hs := pvShell_fast hn ht
  apply concat_fast (pvCheckPrice_fast hn) _
    (pvUpdateRows_fast (pvNext_fast hn ht hi) hs (pvDigits_fast hn) (pvLive_fast hn ht hi)
      (pvHistory_fast hn ht hi) (pvWire_fast hn ht hi (fast_const 1))) hj
  intro i hk
  exact compare_fast (pvTickStart_fast hn ht hi)
    (fixedWord_fast hs hi) (fun {_} hu => hu) hk

theorem pvScanPrice_fast (hn : Fast f) : Fast (fun q => pvScanPrice (f q)) :=
  nprod (pvTickPrice_fast hn) hn

theorem pvScanRows_fast (hn : Fast f) (ht : Fast g) :
    TableRows (fun q => pvScanRows (f q) (g q)) := by
  intro j hj
  apply tile_fast (pvTickPrice_fast hn) hj
  intro i k hi hk
  exact pvTickRows_fast hn ht hi hk

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Print
section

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
    Fast (fun q => pvPatchStart (f q) (g q)) :=
  nplus (nplus (pvShell_fast hn ht) (fast_const 2)) (pvScanPrice_fast hn)

theorem pvPatchAt_fast (hn : Fast f) (ht : Fast g) (hi : Fast h) (hj : Fast e) :
    Fast (fun q => pvPatchAt (f q) (g q) (h q) (e q)) := by
  have hu := nprod (fast_const 4) (pvDigits_fast hn)
  exact nplus (nplus (pvPatchStart_fast hn ht) (nprod (nprod hu (fast_const 4)) hi))
    (nprod hu hj)

theorem pvDefault_fast (hn : Fast f) (ht : Fast g) (hi : Fast h) (hj : Fast e) (rev : Bool) :
    TableBits (fun q => pvDefault (f q) (g q) rev (h q) (e q)) := by
  intro i hu
  have hp := pvHistory_fast hn ht hi hu
  have hz := fixedWord_fast (pvShell_fast hn ht) (fast_const 0) hu
  cases rev
  · simp only [pvDefault,ite_apply,Bool.false_eq_true,if_false]
    exact fast_if_eq (z:=1) hj hp (fast_if_eq (z:=3) hj hp hz)
  · exact hz

theorem pvPatchRows_fast (hn : Fast f) (ht : Fast g) (rev : Bool) :
    TableRows (fun q => pvPatchRows (f q) (g q) rev) := by
  have hu := nprod (fast_const 4) (pvDigits_fast hn)
  intro b hb
  apply tile_fast (nprod hu (fast_const 4)) hb
  intro i k hi hk
  apply tile_fast hu hk
  intro j a hj ha
  exact move_fast (pvPatchAt_fast hn ht hi hj) (pvLive_fast hn ht hi)
    (pvWire_fast hn ht hi hj) (pvDefault_fast hn ht hi hj rev) ha

theorem pvEmit_fast (hn : Fast f) (ht : Fast g) (rev : Bool) :
    BinaryBank (fun q => pvEmit (f q) (g q) rev) := by
  intro i hi j hj
  have hu := (nat_sub.comp (hi.pair (fast_const 1))).pair (fast_const 4)
  simp only [pvEmit,ite_apply]
  apply fast_if_eq (z:=0) hi _
    (moved_fast (pvPatchAt_fast hn ht (TMDiv.nat_div.comp hu) (TMDiv.nat_mod.comp hu)) hj)
  cases rev
  · exact fixedWord_fast (pvShell_fast hn ht) hn hj
  · exact hj

theorem pvRows_fast (hn : Fast f) (ht : Fast g) (rev : Bool) :
    TableRows (fun q => pvRows (f q) (g q) rev) := by
  intro i hi
  apply concat_fast (fast_const 2) firstPair_fast _ hi
  intro j hj
  exact concat_fast (pvScanPrice_fast hn) (pvScanRows_fast hn ht)
    (pvPatchRows_fast hn ht rev) hj

theorem pvOut_fast (hn : Fast f) (ht : Fast g) (rev : Bool) :
    TableBits (fun q => pvOut (f q) (g q) rev) := by
  have hw := pvDigits_fast hn
  intro i hi
  apply joinAt_fast (pvData_fast hn ht) _
    (fixedWord_fast (pvShell_fast hn ht) (fast_const 0)) hi
  intro j hj
  apply joinAt_fast hw (fun {_} hu => hu) _ hj
  intro k hk
  exact joinAt_fast ht (fun {_} hu => nplus (nplus (fast_const 0) hw) hu)
    (interleave_fast hw (pvEmit_fast hn ht rev)) hk

theorem pvPrice_fast (hn : Fast f) : Fast (fun q => pvPrice (f q)) :=
  nplus (fast_const 2) (nplus (pvScanPrice_fast hn)
    (nprod (nprod (nprod (fast_const 4) (pvDigits_fast hn)) (fast_const 4)) hn))

theorem pvMap_print (hn : Fast f) (ht : Fast g) (rev : Bool) :
    BinaryPrinted (fun q => pvMap (f q) (g q) rev) :=
  ⟨pvPrice_fast hn,
    pvRows_fast (hn.comp TMPair.unpair.fst) (ht.comp TMPair.unpair.fst) rev,
    pvOut_fast (hn.comp TMPair.unpair.fst) (ht.comp TMPair.unpair.fst) rev⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Gate
section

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

theorem pvRouteFit (n d : ℕ) : pvSpan n d ≤ pvRouteWidth n d := by
  have hz : pvSpan n d ≤ pvShell n (digitLength n (d+n)) := Nat.le_succ _
  exact hz.trans ((Nat.le_add_right ..).trans (bridgeSpan (pvMap _ _ false) (pvMap _ _ true)))

theorem pvRoute_exact (d : ℕ) (P : Pairs n) (x : Bits (digitLength n (d+n))) :
    run (pvRoute n d) (basisPad (pvRouteWidth n d) (pvInput P x false)) =
      basisPad (pvRouteWidth n d) (pvInput P x true) := by
  have hu : pvData n (digitLength n (d+n)) + 1 ≤ pvRouteWidth n d :=
    (Nat.le_add_right ..).trans (bridgeSpan (pvMap _ _ false) (pvMap _ _ true))
  rw [← basisPad_trailing (pvInput P x false) 1,← basisPad_trailing (pvInput P x true) 1,
    basisPad_eq hu,basisPad_eq hu]
  exact codec_run (pvMap_run P x false) (pvMap_run P x true)

def pvRecord (k : Fin (n+1)) (μ : Sorted k d) (L : FourierLabel k.val) : Bits (pvSpan n d) :=
  join (code k) (join (code (Packed.mk (padKey n d k μ)))
    ((FourierCode.code n).output ⟨Fin.last n,SchurPadLabel.pair (Nat.le_of_lt_succ k.isLt) L⟩))

theorem pvRoute_record (k : Fin (n+1)) (μ : Sorted k d) (L : FourierLabel k.val) :
    run (pvRoute n d) (basisPad (pvRouteWidth n d) (pvLabelFrame k μ L)) =
      basisPad (pvRouteWidth n d) (pvRecord k μ L) :=
  pvRoute_exact d ⟨k,L⟩ (code (Packed.mk (padKey n d k μ)))

theorem pvRouteWidth_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => pvRouteWidth (f q) (g q)) := by
  have ht := digitLength_fast hn (nplus hd hn)
  have hs := pvShell_fast hn ht
  exact bridgeRoom_fast hs hs (pvMap_print hn ht false) (pvMap_print hn ht true)

theorem pvRoute_print (hn : Fast f) (hd : Fast g) :
    Uniform parameters (fun q => pvRouteWidth (f q) (g q)) (fun q => pvRoute (f q) (g q)) := by
  have ht := digitLength_fast hn (nplus hd hn)
  have hs := pvShell_fast hn ht
  exact codec_print hs hs (pvMap_print hn ht false) (pvMap_print hn ht true)

theorem pvRoute_bound (hn : 0<n) (d : ℕ) :
    pvRouteWidth n d+(pvRoute n d).length ≤ 2000*n*(digits n+bits (d+n)+1) := by
  have hu := codec_fee (pvMap n (digitLength n (d+n)) false) (pvMap n (digitLength n (d+n)) true)
  change (pvRoute n d).length ≤ 12*(pvPrice n+pvPrice n)+pvShell n (digitLength n (d+n))+
    2*pvShell n (digitLength n (d+n)) at hu
  have he : pvRouteWidth n d = 2*pvShell n (digitLength n (d+n)) + 2*pvPrice n+3 := by
    change pvShell n (digitLength n (d+n)) + pvShell n (digitLength n (d+n)) +
      pvPrice n+pvPrice n+3 = _
    omega
  have hp : pvPrice n = 2+(4+56*digits n)*n := by
    unfold pvPrice pvScanPrice pvTickPrice pvCheckPrice pvUpdatePrice sumFee countPair pvPatchPrice
    ring
  have hs : pvShell n (digitLength n (d+n)) =
      digits n + (n*bits (d+n)+(n*4+1)*digits n)+1 := rfl
  conv_lhs => lhs; rw [he,hp,hs]
  rw [hp,hs] at hu
  have hw : digits n ≤ n*digits n := Nat.le_mul_of_pos_left _ hn
  nlinarith only [hu,hw,hn,Nat.zero_le (n*bits (d+n)),Nat.zero_le (digits n)]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Image
section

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
        ket (pvRecord k (SchurBasis.μ l.2.1) ⟨l.1,T,l.2.2⟩) := by
  let h := Nat.le_of_lt_succ k.isLt
  let m := extend h l
  have hv := RefinementPad.vector_complex h l.2.1 (Canonical.vectors l.1 l.2.1)
    (Canonical.vectors _ (RefinementPad.ssyt h l.2.1))
    (fun U => ket (join (code k) (decodeSrcBit m U)))
  refine hv.trans ?_
  refine Finset.sum_congr rfl fun T _ => ?_
  dsimp only [decodeSrcBit,m,SchurPadLabel.extend]
  rw [RefinementPad.letters_eq]
  rfl

theorem pvAssemble_column (k : Fin (n+1)) (l : SchurLabel k.val d) :
    pvAssemble k d (CosetJoint.joint l) = pvColumn k (extend (Nat.le_of_lt_succ k.isLt) l) := by
  rw [pvColumn_eq]
  change (∑ μ : Sorted k d, ∑ L : FourierLabel k.val,
    CosetJoint.joint l μ L.1 L.2.1 L.2.2 • ket (pvRecord k μ L)) = _
  rw [Finset.sum_eq_single (SchurBasis.μ l.2.1)]
  · simp only [CosetJoint.joint,if_true,Fintype.sum_sigma]
    rw [Finset.sum_eq_single l.1]
    · rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.sum_eq_single l.2.2]
      · simp [Coset.column,SchurBasis.coeff]
      · intro Y _ hy
        simp [Coset.column,hy]
      · simp
    · intro t _ ht
      simp [Coset.column,ht]
    · simp
  · intro μ _ hμ
    simp [CosetJoint.joint,hμ]
  · simp

def pvCoreGoal (a : VariableInput n d) : Space (pvSpan n d) :=
  ∑ x : Label n d, amp a x • pvColumn x.1 (padded x)

theorem pvCoreGoal_expansion (a : VariableInput n d) :
    pvCoreGoal a = ∑ k : Fin (n+1), ∑ l : SchurLabel k.val d,
      Canonical.transform (a.val k) l •
        pvColumn k (extend (Nat.le_of_lt_succ k.isLt) l) := by
  rw [pvCoreGoal,Fintype.sum_sigma]
  rfl

theorem pvCoreGoal_records (a : VariableInput n d) :
    (∑ k : Fin (n+1), ∑ μ : Sorted k d, ∑ L : FourierLabel k.val,
      CosetJoint.image (a.val k) μ L.1 L.2.1 L.2.2 • ket (pvRecord k μ L)) =
      pvCoreGoal a := by
  rw [pvCoreGoal_expansion]
  apply Finset.sum_congr rfl
  intro k _
  change pvAssemble k d (CosetJoint.image (a.val k)) = _
  rw [CosetJoint.equation_2_6,map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul,pvAssemble_column]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Core
section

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
      ReachPad (pvRouteFit n d) (pvCoreGoal a) := by
  rw [← pvCoreGoal_records,pvLabels]
  have he (k : Fin (n+1)) (μ : Sorted k d) (L : FourierLabel k.val) :=
    pvRoute_record k μ L
  simp only [basisPad_eq (pvRouteFit n d)] at he
  simp only [map_sum,map_smul,he]

theorem pvRoute_reverse (a : VariableInput n d) :
    run (dagger (pvRoute n d)) (ReachPad (pvRouteFit n d) (pvCoreGoal a)) =
      ReachPad (pvRouteFit n d) (pvLabels a) :=
  undo_action (pvRoute_run a)

theorem pvCoreGoal_norm (a : VariableInput n d) : ‖pvCoreGoal a‖ = 1 := by
  rw [← (ReachPad (pvRouteFit n d)).norm_map,← pvRoute_run,
    LinearIsometryEquiv.norm_map,LinearIsometry.norm_map]
  exact (pvMiddle_norm a).2

abbrev pvCoreWidth (n d b : ℕ) := pvMiddleWidth n d b+pvRouteWidth n d

theorem pvCoreFit (n d b : ℕ) : pvSpan n d ≤ pvCoreWidth n d b :=
  (pvMiddleFit n d b).trans (Nat.le_add_right ..)

def pvCore (d : ℕ) (c : Circuit (W n+b)) : Circuit (pvCoreWidth n d b) :=
  widen (Nat.le_add_right ..) (pvMiddle d c) ++ widen (Nat.le_add_left ..) (pvRoute n d)

theorem pvCore_run {c : Circuit (W n+b)}
    (hc : ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ b s) - clean _ b t‖ ≤ δ)
    (hδ : 0 ≤ δ) (a : VariableInput n d) :
    ‖run (pvCore d c) (ReachPad (pvCoreFit n d b) (pvImages a)) -
      ReachPad (pvCoreFit n d b) (pvCoreGoal a)‖ ≤ δ := by
  have hm : pvMiddleWidth n d b ≤ pvCoreWidth n d b := Nat.le_add_right ..
  have hr : pvRouteWidth n d ≤ pvCoreWidth n d b := Nat.le_add_left ..
  have he := widen_action hr (pvRouteFit n d) (pvRouteFit n d) (pvCoreFit n d b)
    (pvCoreFit n d b) (pvRoute_run a)
  rw [pvCore,run_append,← he,← map_sub,LinearIsometryEquiv.norm_map,
    ← ReachPad_comp (pvMiddleFit n d b) hm,widen_run,
    ← ReachPad_comp (pvMiddleFit n d b) hm,← map_sub,LinearIsometry.norm_map]
  exact pvMiddle_run hc hδ a

theorem pvCoreWidth_fast (hn : Fast f) (hd : Fast g) (hb : Fast h) :
    Fast (fun q => pvCoreWidth (f q) (g q) (h q)) :=
  nplus (pvMiddleWidth_fast hn hd hb) (pvRouteWidth_fast hn hd)

theorem pvCore_print {c : ∀ q, Circuit (W (f q)+h q)} (hn : Fast f) (hd : Fast g)
    (hb : Fast h) (hc : Uniform parameters (fun q => W (f q)+h q) c) :
    Uniform parameters (fun q => pvCoreWidth (f q) (g q) (h q))
      (fun q => pvCore (g q) (c q)) := by
  have hu := pvCoreWidth_fast hn hd hb
  exact TMAdjoint.uniform_append
    (widen_uniform (pvMiddle_print hn hd hc) hu (fun _ => Nat.le_add_right ..))
    (widen_uniform (pvRoute_print hn hd) hu (fun _ => Nat.le_add_left ..))

theorem pvCore_bound (hn : 0<n) (d : ℕ) (c : Circuit (W n+b)) :
    pvCoreWidth n d b+(pvCore d c).length ≤
      (W n+b)+c.length + 2100*n*(digits n+bits (d+n)+1) := by
  have he := pvRoute_bound hn d
  have hv : (pvCore d c).length = c.length + (pvRoute n d).length := by
    rw [pvCore,List.length_append,widen_length,widen_length,pvMiddle_length]
  rw [hv]
  unfold pvCoreWidth pvMiddleWidth digitLength
  have hw : digits n ≤ n*digits n := Nat.le_mul_of_pos_left _ hn
  change digits n + (n*bits (d+n) + (W n+b)) + pvRouteWidth n d + _ ≤ _
  nlinarith only [he,hw,hn,Nat.zero_le (n*bits (d+n)),Nat.zero_le (digits n)]

end FourierSchur.SmallUniform

end
end

-- Main Short Ports
section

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
    Accepts (D n+2) (B n) (port n r) := by
  intro i hi
  exact (finProdFinEquiv (r,(⟨i,hi⟩:Fin (B n)))).isLt.trans_le (Nat.le_add_right _ _)

theorem rec_ok (n : ℕ) (i : Fin n) (r : Fin 4) :
    Accepts (D n+2) (B n) (recPort n i r) := port_ok n (fid i r)

theorem live_ok (s : Mode) : Available (D n+2) n (keyLen n s) (live n s) := by
  intro i hi
  let j : Fin n := ⟨i,hi⟩
  cases s with
  | none => exact rec_ok n j 0
  | some b =>
    cases b
    · exact join_safe (rec_ok n j 1) (rec_ok n j 0)
    · exact join_safe (rec_ok n j 3) (rec_ok n j 2)

theorem dead_ok (s : Mode) : Available (D n+2) n (keyLen n s) (dead n s) := by
  intro i _
  cases s with
  | none => exact fixedWord_safe _ _ _
  | some b => exact join_safe (fixedWord_safe _ _ _) (fixedWord_safe _ _ _)

variable {v : ℕ → Bool} {u : Fin (n*4+1) → Fin (n+1)}
theorem port_value (h : AtBits v 0 (pack n _ u)) (r : Fin (n*4+1)) :
    Encodes v (B n) (port n r) (u r).val := by
  intro i hi
  let j : Fin (B n) := ⟨i,hi⟩
  have he := h (finProdFinEquiv (r,j))
  rw [Nat.zero_add] at he
  refine he.trans (FourierCode.at_bit u r j _ ?_)
  change i+B n*r.val = i+r.val*B n
  rw [Nat.mul_comm]

theorem val_lt (i : Fin (n+1)) : i.val < 2^B n :=
  i.isLt.trans_le ((SignSort.bound _).trans_eq (Primitives.width_pow _))

theorem lane_bound (n : ℕ) (s : Mode) : lanes n ≤ 2^keyLen n s := by
  rw [lanes,StableRouting.count,Primitives.width_pow]
  have h : Nat.clog 2 n ≤ B n := Nat.clog_mono_right 2 (by omega)
  apply Nat.pow_le_pow_right (by decide)
  cases s <;> simp only [keyLen] <;> omega

end FourierSchur.MainShort

end
end

-- Main Short Inputs
section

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
    Issued v n none x.1 (SignSort.slot x) := by
  change AtBits v 0 (pack n _ (fields (images x))) at h
  refine ⟨port_value h 0,?_,?_⟩
  · intro i hi
    erw [← SignSort.choose_slot,SignSort.chooseSlot,BitVec.ult_eq_decide,toBits_val,toBits_val,
      FourierCode.first,if_pos (decide_eq_true hi : decide (i.val < x.1.val) = true),toBits_val]
    exact port_value h (SignSort.pos i)
  · intro i hi
    erw [← SignSort.choose_slot,SignSort.chooseSlot,BitVec.ult_eq_decide,toBits_val,toBits_val,
      FourierCode.first,if_neg (by exact fun e => hi (of_decide_eq_true e)),toBits_val]
    exact fixedWord_run hz i (B n)

theorem output_keys (x : Pairs n) (b : Bool)
    (h : AtBits v 0 ((FourierCode.code n).output x)) (hz : FixedPair v (D n)) :
    Issued v n (some b) x.1 (keys b x) := by
  change AtBits v 0 (pack n _ (fields (pairs x))) at h
  refine ⟨port_value h 0,?_,?_⟩
  · intro i hi
    erw [keys,if_pos hi,SignPostKeys.live,SignPostKeys.append_val,toBits_val,toBits_val,
      Nat.mul_comm,Nat.add_comm]
    cases b
    · exact join_value (val_lt _) (port_value h (fid i 1)) (port_value h (fid i 0))
    · exact join_value (val_lt _) (port_value h (fid i 3)) (port_value h (fid i 2))
  · intro i hi
    erw [keys,if_neg hi,SignPostKeys.dead,SignPostKeys.append_val,toBits_val,toBits_val,
      Nat.mul_comm,Nat.add_comm]
    exact join_value (val_lt i.castSucc) (fixedWord_run hz i (B n)) (fixedWord_run hz n (B n))

end FourierSchur.MainShort

end
end

-- Main Short Pick
section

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
    Live (D n+2) (pickFee n s*n) (pickRows n s) := by
  apply tile_safe
  intro i hi
  have h := Nat.le_add_right (D n+2) (pickFee n s*i)
  have h' := h.trans (Nat.le_add_right _ (1+7*B n))
  exact concat_safe (compare_safe ((fixedWord_safe (D n) i (B n)).weaken h)
    ((port_ok n 0).weaken h)) (move_safe ((live_ok s i hi).weaken h')
    ((dead_ok s i hi).weaken h') (by unfold pickStart; omega))

theorem pick_ready (n : ℕ) (s : Mode) :
    Available (picked n s) (lanes n) (keyLen n s+1) (pickBank n s) := by
  intro i _
  have h := Nat.le_add_right (D n+2) (pickFee n s*n)
  unfold pickBank
  split
  · rename_i hi
    apply join_safe _ ((fixedWord_safe _ _ _).weaken h)
    apply (moved_before _ _).weaken
    have h' := Nat.mul_le_mul_left (pickFee n s) hi
    rw [Nat.mul_succ] at h'
    unfold pickStart pickFee
    unfold pickFee at h'
    omega
  · exact join_safe ((fixedWord_safe _ _ _).weaken h) ((fixedWord_safe _ _ _).weaken h)

variable {s : Mode} {v : ℕ → Bool} {l : Fin (n+1)} {y : Fin n → BitVec (keyLen n s)}

theorem pick_run (hz : FixedPair v (D n)) (hy : Issued v n s l y)
    (hr : Runs (D n+2) (pickFee n s*n) (pickRows n s) v) :
    Contains v (lanes n) (keyLen n s+1) (pickBank n s) (tagged y) := by
  intro i hi
  rw [pickBank,tagged,pow_succ]
  split
  · rename_i h
    let j : Fin n := ⟨i,h⟩
    have hlt := (y j).isLt
    refine ⟨hlt.trans_le (by omega),?_⟩
    obtain ⟨hc,hm⟩ := concat_run (tile_run hr i h)
    have he := compare_result hc (fixedWord_run hz i (B n)) hy.len
      (val_lt j.castSucc) (val_lt l)
    have ht : Encodes v (keyLen n s) (moved (pickStart n s i+(1+7*B n))) (y j).toNat := by
      intro k hk
      erw [move_action hm k hk,he]
      split
      · rename_i hh
        exact hy.active j (of_decide_eq_true hh) k hk
      · rename_i hh
        exact hy.idle j (fun e => hh (decide_eq_true e)) k hk
    simpa only [SmallUniform.field,Nat.mul_zero,Nat.add_zero] using
      join_value hlt ht (fixedWord_run hz 0 1)
  · rename_i h
    have hlt := hi.trans_le (lane_bound n s)
    refine ⟨by omega,?_⟩
    simpa only [SmallUniform.field,Nat.mul_one,Nat.add_comm] using
      join_value hlt (fixedWord_run hz i (keyLen n s)) (fixedWord_run hz 1 1)

end FourierSchur.MainShort

end
end

-- Main Short Pick TM
section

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

theorem b_fast (hl : Fast l) : Fast (fun q => B (l q)) :=
  small_index.binary.comp (nplus hl (fast_const 1))
theorem d_fast (hl : Fast l) : Fast (fun q => D (l q)) :=
  nprod (nplus (nprod hl (fast_const 4)) (fast_const 1)) (b_fast hl)
theorem key_fast (hl : Fast l) (s : Mode) : Fast (fun q => keyLen (l q) s) := by
  cases s
  · exact b_fast hl
  · exact nplus (b_fast hl) (b_fast hl)
theorem port_fast (hl : Fast l) (hr : Fast r) : TableBits (fun q => port (l q) (r q)) :=
  fun {_} hi => nplus hi (nprod (b_fast hl) hr)
theorem rec_fast (hl : Fast l) (hi : Fast i) (z : ℕ) :
    TableBits (fun q => recPort (l q) (i q) z) :=
  port_fast hl (nplus (nplus (fast_const z) (nprod (fast_const 4) hi)) (fast_const 1))
theorem live_fast (hl : Fast l) (s : Mode) : BinaryBank (fun q => live (l q) s) := by
  intro i hi j hj
  cases s with
  | none => exact rec_fast hl hi 0 hj
  | some b =>
    exact joinAt_fast (b_fast hl) (rec_fast hl hi (if b then 3 else 1))
      (rec_fast hl hi (if b then 2 else 0)) hj
theorem dead_fast (hl : Fast l) (s : Mode) : BinaryBank (fun q => dead (l q) s) := by
  intro i hi j hj
  have h := d_fast hl
  cases s with
  | none => exact fixedWord_fast h hi hj
  | some _ => exact joinAt_fast (b_fast hl) (fixedWord_fast h hi) (fixedWord_fast h hl) hj
theorem pickFee_fast (hl : Fast l) (s : Mode) : Fast (fun q => pickFee (l q) s) :=
  nplus (nplus (fast_const 1) (nprod (fast_const 7) (b_fast hl)))
    (nprod (fast_const 4) (key_fast hl s))
theorem pickStart_fast (hl : Fast l) (s : Mode) (hi : Fast i) :
    Fast (fun q => pickStart (l q) s (i q)) :=
  nplus (nplus (d_fast hl) (fast_const 2)) (nprod (pickFee_fast hl s) hi)

theorem pickBank_fast (hl : Fast l) (s : Mode) :
    BinaryBank (fun q => pickBank (l q) s) := by
  intro i hi j hj
  have h := d_fast hl
  have hw := key_fast hl s
  have hk := nplus (pickStart_fast hl s hi)
    (nplus (fast_const 1) (nprod (fast_const 7) (b_fast hl)))
  simp only [pickBank,ite_apply]
  exact A2TM.choose (p:=fun q => i q < l q) (nat_lt.comp (hi.pair hl))
    (joinAt_fast hw (fun {_} hg => moved_fast hk hg) (fixedWord_fast h (fast_const 0)) hj)
    (joinAt_fast hw (fixedWord_fast h hi) (fixedWord_fast h (fast_const 1)) hj)

theorem pickRows_fast (hl : Fast l) (s : Mode) :
    TableRows (fun q => pickRows (l q) s) := by
  intro j hj
  apply tile_fast (f:=fun q => pickOne (l q) s) (pickFee_fast hl s) hj
  intro i k hi hk
  have h := nprod (fast_const 7) (b_fast hl)
  have h' := nplus (fast_const 1) h
  have ha := pickStart_fast hl s hi
  exact concat_fast h' (compare_fast ha (fixedWord_fast (d_fast hl) hi) (port_fast hl (fast_const 0)))
    (move_fast (nplus ha h') (nplus ha h) (live_fast hl s hi) (dead_fast hl s hi)) hk

end FourierSchur.MainShort

end
end

-- Main Short Map
section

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
    negbit (v (result n s)) = gridSign n (tagged y) := by
  obtain ⟨h₀,h₁⟩ := concat_run hr
  have hz := firstPair_run h₀
  obtain ⟨ha,h₂⟩ := concat_run h₁
  obtain ⟨hb,hc⟩ := concat_run h₂
  exact (xor_action hc).trans (line_sign hz.1 (pick_run hz (h hz) ha) hb)

theorem calculates {x : Bits (D n)}
    (h : ∀ v, AtBits v 0 x → FixedPair v (D n) → Issued v n s l y)
    (π : Equiv.Perm (Fin n)) (hs : StrictMono (fun i => (y (π i)).toNat)) :
    ComputesBits (phaseMap n s) x (fun _ => SignSort.parity y) := by
  intro v hx hr i
  have he := result_eq (h v hx) hr
  rw [tagged_sign y π hs,← SignSort.parity_eq y π hs] at he
  change v (result n s) = SignSort.parity y
  unfold negbit at he
  cases h₁ : v (result n s) <;> cases h₂ : SignSort.parity y <;>
    first | rfl | norm_num [h₁,h₂] at he

end FourierSchur.MainShort

end
end

-- Main Short Map TM
section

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

theorem sortFee_fast (hl : Fast l) (s : Mode) : Fast (fun q => sortFee (l q) s) :=
  sortSteps_fast hl (nplus (key_fast hl s) (fast_const 1))
theorem xorAt_fast (hl : Fast l) (s : Mode) : Fast (fun q => xorAt (l q) s) :=
  nplus (pickStart_fast hl s hl) (sortFee_fast hl s)
theorem size_fast (hl : Fast l) (s : Mode) : Fast (fun q => size (l q) s) :=
  nplus (fast_const 2) (nplus (nprod (pickFee_fast hl s) hl)
    (nplus (sortFee_fast hl s) (nplus (fast_const 1) (nprod (fast_const 4) (taps_fast hl)))))
theorem rows_fast (hl : Fast l) (s : Mode) :
    TableRows (fun q => phaseRows (l q) s) := by
  intro i hi
  have hw := nplus (key_fast hl s) (fast_const 1)
  have hp := pickStart_fast hl s hl
  exact concat_fast (fast_const 2) firstPair_fast
    (concat_fast (nprod (pickFee_fast hl s) hl) (pickRows_fast hl s)
      (concat_fast (sortFee_fast hl s) (sortRows_fast hp hl hw (pickBank_fast hl s))
        (xor_fast (xorAt_fast hl s) (line_fast hp hl hw (d_fast hl))))) hi

theorem phase_print (hl : Fast l) (s : Mode) :
    BinaryPrinted (fun q => phaseMap (l q) s) := by
  have h := hl.comp TMPair.unpair.fst
  exact ⟨size_fast hl s,fun {_} hi => rows_fast h s hi,
    fun {_} _ => nplus (xorAt_fast h s) (nprod (fast_const 4) (taps_fast h))⟩

theorem uniform_sign (hl : Fast l) (s : Mode) :
    Uniform parameters (fun q => kickRoom (phaseMap (l q) s))
      (fun q => kick (phaseMap (l q) s)) :=
  kick_print (d_fast hl) (phase_print hl s)

end FourierSchur.MainShort

end
end

-- Main Short Flip
section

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
    exchange r = (SignPostSwap.field n r).val := by
  cases r using Fin.cases with
  | zero => rfl
  | succ r =>
    obtain ⟨⟨i,z⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin 4 ≃ _).surjective r
    rw [field_at]
    change exchange (z.val+4*i.val+1) = (SignPostSwap.exchange z).val+4*i.val+1
    fin_cases z
    · change exchange (0+4*i.val+1) = 1+4*i.val+1
      unfold exchange; split_ifs <;> omega
    · change exchange (1+4*i.val+1) = 0+4*i.val+1
      unfold exchange; split_ifs <;> omega
    · change exchange (2+4*i.val+1) = 3+4*i.val+1
      unfold exchange; split_ifs <;> omega
    · change exchange (3+4*i.val+1) = 2+4*i.val+1
      unfold exchange; split_ifs <;> omega

theorem permute_eq (i : Fin (D n)) : permute n i = (wire n i).val := by
  rw [permute,if_pos i.isLt]
  obtain ⟨⟨r,j⟩,rfl⟩ := (finProdFinEquiv : Fin (n*4+1) × Fin (B n) ≃ _).surjective i
  erw [wire_at]
  change (j.val+B n*r.val)%B n+B n*exchange ((j.val+B n*r.val)/B n) =
    j.val+B n*(SignPostSwap.field n r).val
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt,
    Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt j.isLt),Nat.div_eq_of_lt j.isLt,
    Nat.zero_add,exchange_eq]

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
    ComputesBits (swapMap n) (enlarged x) (enlarged (flip x)) := by
  intro v hx _ i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin (D n) ⊕ Fin 1 ≃ _).surjective i
  cases j with
  | inl j =>
    change v (permute n j.val) = join _ _ (left _ _ j)
    have he := hx (left (D n) 1 (wire n j))
    erw [Nat.zero_add,enlarged,join_left] at he
    erw [permute_eq,join_left,output_flip]
    exact he
  | inr j =>
    fin_cases j
    change v (permute n (D n+0)) = join _ _ (right _ _ 0)
    have he := hx (right (D n) 1 0)
    erw [Nat.zero_add,enlarged,join_right] at he
    erw [Nat.add_zero,permute,if_neg (lt_irrefl _),join_right]
    exact he

def flipRoom (n : ℕ) := bridgeRoom (swapMap n) (swapMap n)
def transposeCircuit (n : ℕ) : Circuit (flipRoom n) := codec (swapMap n) (swapMap n)
theorem flip_fit (n : ℕ) : D n ≤ flipRoom n :=
  (Nat.le_add_right _ 1).trans ((Nat.le_add_right ..).trans (bridgeSpan _ _))
theorem pad_expand (x : Pairs n) {m : ℕ} (h : D n+1 ≤ m) :
    ReachPad h (ket (enlarged x)) =
      ReachPad ((Nat.le_add_right (D n) 1).trans h) (ket ((FourierCode.code n).output x)) := by
  have he := clean_ket (n:=D n) ((FourierCode.code n).output x) 1
  rw [← ReachPad_add] at he
  exact (congrArg (ReachPad h) he.symm).trans
    (ReachPad_comp (Nat.le_add_right (D n) 1) h _)

theorem flip_run (x : Pairs n) :
    run (transposeCircuit n) (ReachPad (flip_fit n) (ket ((FourierCode.code n).output x))) =
      ReachPad (flip_fit n) (ket ((FourierCode.code n).output (flip x))) := by
  have h := swap_bits (flip x)
  rw [flip_twice n x] at h
  have e := codec_run (swap_bits x) h
  rw [pad_expand,pad_expand] at e
  exact e

variable {l r : ℕ → ℕ}
theorem exchange_fast (hr : Fast r) : Fast (fun q => exchange (r q)) :=
  fast_if_eq (z:=0) hr (fast_const 0)
    (fast_if_eq (z:=1) (TMDiv.nat_mod.comp (hr.pair (fast_const 2))) (nplus hr (fast_const 1))
      (nat_sub.comp (hr.pair (fast_const 1))))
theorem permute_fast (hl : Fast l) : TableBits (fun q => permute (l q)) := by
  intro i hi
  have h := d_fast hl
  have hb := b_fast hl
  exact A2TM.choose (p:=fun q => i q < D (l q)) (nat_lt.comp (hi.pair h))
    (nplus (TMDiv.nat_mod.comp (hi.pair hb))
      (nprod hb (exchange_fast (TMDiv.nat_div.comp (hi.pair hb))))) h

theorem swap_print (hl : Fast l) :
    BinaryPrinted (fun q => swapMap (l q)) :=
  ⟨fast_const 0,fun {_} _ => fast_fixed (fast_const false),
    fun {_} hi => permute_fast (hl.comp TMPair.unpair.fst) hi⟩

theorem uniform_flip (hl : Fast l) :
    Uniform parameters (fun q => flipRoom (l q)) (fun q => transposeCircuit (l q)) := by
  have hw := nplus (d_fast hl) (fast_const 1)
  exact codec_print hw hw (swap_print hl) (swap_print hl)

end FourierSchur.MainShort

end
end
