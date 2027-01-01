import FourierSchur.Hecke.InitialState
import FourierSchur.CircuitPrimitives.CFourBlocks
import FourierSchur.Fourier.RestrictedTransform
import FourierSchur.CircuitPrimitives.SmallAmplify
import FourierSchur.Arithmetic.ModularOperations
import FourierSchur.Fourier.BinaryTransform
import FourierSchur.Arithmetic.FisherSampling
import FourierSchur.QueryCircuits.QueryCapacityPackBase
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.CircuitPrimitives.CapacityInput
import FourierSchur.CircuitPrimitives.TwistFlatChart
import FourierSchur.CircuitPrimitives.ShearGatesDigits
import FourierSchur.CircuitPrimitives.CountPhase
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.Interactions.TwoGroupLaplacian
import FourierSchur.SchurTransform.TrimmingCircuit
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.Interactions.CommutatorIdentity
set_option Elab.async true

-- C Build Lists Base
section

/-! A site record contains both local directions. The route table
is empty at a list boundary, so no relation crosses that boundary. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildLists
open COneLaw CBuildBase CFourKernel CFourSlots CFourCoeff CBuildScan
variable {m n L : ℕ}

abbrev Context (L : ℕ) := Bool → (SiteInfo L × SlotState L) × (Code L → Code L → Bool)

def Valid (A : Sites m L) (i : Fin m) (x : Context L) : Prop :=
  ∀ b : Bool, let z := x b;
    z.1.1.1.toNat = A.tick b i ∧
    (∀ a, (z.1.1.2 a).toNat = A.tick b i ^ a.val) ∧
    Good A b i z.1.2 ∧
    (∀ j, rank b i = rank b j + 1 → ∀ t r, z.2 t r = decide (r = send A b i j t)) ∧
    (rank b i = 0 → ∀ t r, z.2 t r = false)

end FourierSchur.CBuildLists

end
end

-- C Build Scan Good
section

/-! # C.4. The live slots, their representative sites and their exact moments -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildScan
open CBuildBase CFourKernel CFourSlots CFourCoeff CFourLog CFourNumeric Finset
open scoped Classical

variable {m L : ℕ} {A : Sites m L} {b : Bool} {i j k : Fin m} {s t : Code L}
variable {q : SlotState L}

theorem mem_bucket : j ∈ bucket A b i s ↔ rank b j ≤ rank b i ∧ slot A b i j = s := by
  simp [bucket]

theorem strict {j : Fin m} (hs : s ≠ none) (hj : j ∈ bucket A b i s) :
    rank b j < rank b i := by
  obtain ⟨h,h'⟩ := mem_bucket.mp hj
  exact (before A h).mp (h' ▸ hs)

theorem bucket_none (A : Sites m L) (b : Bool) (i : Fin m) : bucket A b i none = {i} := by
  ext j
  rw [mem_bucket,mem_singleton]
  constructor
  · rintro ⟨h,h'⟩
    exact rank_eq.mp (le_antisymm h (not_lt.mp (fun hl => (before A h).mpr hl h')))
  · rintro rfl
    exact ⟨le_rfl,own _ _ _⟩

theorem bucket_members (A : Sites m L) (b : Bool) (i : Fin m) (hs : s ≠ none) :
    bucket A b i s = members A i (b,s) := by
  ext j
  constructor
  · intro hj
    obtain ⟨hne,hb⟩ := rank_lt.mp (strict hs hj)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne,mem_univ _⟩,by
      rw [key,← hb,(mem_bucket.mp hj).2]⟩
  intro hj
  obtain ⟨h,h'⟩ := mem_filter.mp hj
  have hb : dir i j = b := congrArg Prod.fst h'
  subst b
  exact mem_bucket.mpr ⟨(rank_lt.mpr ⟨(mem_erase.mp h).1,rfl⟩).le,congrArg Prod.snd h'⟩

theorem Good.members (h : Good A b i q) (hs : s ≠ none) (a : Deg L) :
    ((q s).2.2 a).toNat = ∑ j ∈ CFourLog.members A i (b,s), A.tick b j ^ a.val := by
  rw [h.values,bucket_members A b i hs]

theorem Good.live (h : Good A b i q) (hs : s ≠ none) (h1 : (q s).1 = true) :
    ∃ j, rank b j < rank b i ∧ slot A b i j = s ∧ A.tick b j = (q s).2.1.toNat := by
  obtain ⟨j,hj,he,h'⟩ := h.witness s
  rw [if_pos h1] at h'
  exact ⟨j,strict hs (mem_bucket.mpr ⟨hj,h'⟩),h',he⟩

theorem Good.empty (h : Good A b i q) (hs : s ≠ none) (h0 : (q s).1 = false) :
    CFourLog.members A i (b,s) = ∅ := by
  rw [← bucket_members A b i hs,← not_nonempty_iff_eq_empty,← h.active,h0]
  decide

theorem Good.inactive (h : Good A b i q) (h0 : (q s).1 = false) :
    A.tick b i = (q s).2.1.toNat := by
  obtain ⟨j,_,he,h'⟩ := h.witness s
  rw [if_neg (by simp [h0])] at h'
  exact h' ▸ he

theorem sum_bound (A : Sites m L) (b : Bool) (S : Finset (Fin m)) (a : Deg L) :
    (∑ j ∈ S, A.tick b j ^ a.val) < 2^(500*L^2+2) := by
  have hm : m ≤ 2^L := by
    have h : (m : ℝ) ≤ size L := by linarith [A.count]
    unfold size at h
    exact_mod_cast h
  have hs : S.card ≤ m := by simpa using S.card_le_univ
  have hn : L ≤ L^2 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ ∑ _j ∈ S, (2^L)^(degree L) := sum_le_sum fun j _ =>
      (Nat.pow_le_pow_left (A.cap b j) _).trans
        (Nat.pow_le_pow_right (by positivity) (Nat.le_of_lt_succ a.isLt))
    _ ≤ 2^L * (2^L)^(degree L) := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hs.trans hm)
    _ < _ := by
      rw [← pow_mul,← pow_add]
      apply Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ))
      unfold degree
      nlinarith

theorem first_good (z : SiteInfo L) (hi : rank b i = 0) (hz : z.1.toNat = A.tick b i)
    (hp : ∀ a, (z.2 a).toNat = A.tick b i ^ a.val) :
    Good A b i (first L z) := by
  have he (s : Code L) (hs : s ≠ none) : bucket A b i s = ∅ := by
    refine eq_empty_of_forall_notMem fun j hj => ?_
    have := strict hs hj
    omega
  constructor
  · intro s
    by_cases hs : s = none
    · subst s; simp [bucket_none,first]
    · simp [first,hs,he s hs]
  · intro s
    refine ⟨i,le_rfl,?_,?_⟩
    · unfold first
      split <;> exact hz.symm
    by_cases hs : s = none
    · subst s; simp [first,own]
    · simp [first,hs]
  · intro s a
    by_cases hs : s = none
    · subst s; simp [bucket_none,first,hp]
    · simp [first,hs,he s hs]

end FourierSchur.CBuildScan

end
end

-- C Two Complexity
section

/-! # C.2. One fixed polynomial for the causal solver

A step costs a polynomial in L independent of the number of sites.
Initialization and storage of the data for all sites add one linear factor. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024
noncomputable section
namespace FourierSchur.CTwoComplexity
open BitCircuit CBuildBase ElementarySize
open CTwoSystem (precision)
open CTwoRound (M wide full determinantBits scalarCost cost)

variable {r w t : ℕ → ℕ}

theorem lanes : IsPolynomial CFour.width := by
  have h := (((index.add (const 1)).mul (const 3)).add (const 1))
  have d := ((const 100).mul index).add (const 1)
  exact (const 3).add (((const 2).mul h).mul d)

theorem digits : IsPolynomial precision :=
  (const 200000).mul (index.pow 2)

theorem extended (hw : IsPolynomial w) : IsPolynomial (fun i => wide (w i)) :=
  (((const 2).mul hw).add (const 4)).add (const 4)

theorem determinant (hr : IsPolynomial r) (hw : IsPolynomial w) :
    IsPolynomial (fun i => determinantBits (r i) (w i)) :=
  ((hr.add (const 1)).mul (((extended hw).add ((const 2).mul hr)).add (const 5))).add (const 2)

theorem full_digits (hr : IsPolynomial r) (hw : IsPolynomial w) :
    IsPolynomial (fun i => full (r i) (w i)) := by
  have hx := ((const 2).mul hw).add (const 4)
  exact ((((determinant hr hw).add ((const 2).mul hx)).add ((const 2).mul hr)).add hw).add
    (const 8)

theorem scalar (hr : IsPolynomial r) (hw : IsPolynomial w) (ht : IsPolynomial t) :
    IsPolynomial (fun i => scalarCost (r i) (w i) (t i)) := by
  have hv := full_digits hr hw
  have hq := ((const 12).mul ht).add (const 1)
  have hm := (const 16).mul ((hv.add (const 1)).pow 3)
  have hn := (const 2).add ((hr.mul hr).mul (((const 2).mul hm).add hm))
  have hs := (const 100).mul ((((const 2).mul hw).add (const 5)).pow 3)
  have hc := (const 100).mul (((hv.add hq).add (const 2)).pow 3)
  exact ((((hn.add ((const 3).mul ((const 2).add hm))).add
    (divide_size hv hw)).add (divide_size hv hq)).add hs).add hc

theorem kernel (hr : IsPolynomial r) (hw : IsPolynomial w) (ht : IsPolynomial t) :
    IsPolynomial (fun i => cost (r i) (w i) (t i)) := by
  have ha := (extended hw).add (const 1)
  have hs := ((const 2).add ((const 16).mul (ha.pow 3))).add ((const 8).mul (ha.pow 2))
  have hd := ((const 100000).mul ((hr.add (const 1)).pow 8)).mul
    (((determinant hr hw).add (const 1)).pow 3)
  exact ((hr.mul (hr.mul ((const 2).mul hs))).add hd).add
    (((hr.mul hr).add (const 1)).mul (scalar hr hw ht))

theorem per_step : IsPolynomial (fun L => CTwoFlow.step (CFour.width L) (precision L) L) := by
  have h := lanes.mul (lanes.mul (((const 2).mul digits).add (const 4)))
  exact (((kernel lanes digits (const 0)).add (kernel lanes digits index)).add
    ((const 3).mul h)).add (const 2)

def total (L : ℕ) := 6 * CTwoFlow.step (CFour.width L) (precision L) L + 6

theorem polynomial : IsPolynomial total :=
  ((const 6).mul per_step).add (const 6)

def budget : Polynomial ℕ := polynomial.choose

theorem eval_budget (L : ℕ) : budget.eval L =
    6 * CTwoFlow.step (Fintype.card (Lane L)) (precision L) L + 6 := by
  rw [CTwoPack.card_lane]
  exact polynomial.choose_spec L

theorem step_le (L : ℕ) :
    CTwoFlow.step (Fintype.card (Lane L)) (precision L) L ≤ budget.eval L := by
  rw [eval_budget]
  omega

theorem word_le (L : ℕ) : width (M (Lane L) (precision L)) ≤ budget.eval L := by
  rw [CTwoFlow.word_width,eval_budget]
  unfold CTwoFlow.step
  omega

theorem init_arithmetic (m s u v d : ℕ) :
    s + (2+m*(u+2)+2) ≤ s + (m+1)*(6*(u+v+3*d+2)+6) := by
  ring_nf
  omega

theorem base_arithmetic (m u v d : ℕ) :
    (6*m+1)*d ≤ (m+1)*(6*(u+v+3*d+2)+6) := by
  ring_nf
  omega

theorem init_le (m L s : ℕ) :
    CTwoFlow.init m (Fintype.card (Lane L)) (precision L) s ≤
      s + (m+1)*budget.eval L := by
  rw [eval_budget,CTwoFlow.step,CTwoFlow.init]
  exact init_arithmetic _ _ _ _ _

theorem base_le (m L : ℕ) :
    width (CTwoFlow.Base m (Lane L) (precision L)) ≤ (m+1)*budget.eval L := by
  rw [eval_budget,CTwoFlow.step,CTwoFlow.base_width]
  exact base_arithmetic _ _ _ _

end FourierSchur.CTwoComplexity

end
end

-- C Two Storage
section

/-! # C.2. Euclidean bounds on the stored corrections and on each rounding -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoStorage
open CTwoBase CTwoRow CTwoStability CTwoSystem CTwoSweep CTwoPrecision
open CTwoRound (Kernel decode)
open Interpolation (EuclideanLE euclidean_of_entries)

variable {m n L : ℕ} {ι : Type} [Fintype ι]

theorem lanes (hn : 0 < n) (hN : 32*n ≤ 2^L) :
    (Fintype.card (CBuildBase.Lane L) : ℝ)^2 ≤ scale L := by
  have h₁ : 32 ≤ CFourKernel.size L := by
    unfold CFourKernel.size
    exact_mod_cast (show 32 ≤ 2^L by omega)
  have h₂ : 2*((1:ℕ):ℝ) ≤ CFourKernel.size L := by norm_num; linarith
  have h := CFour.card_bound (Finset.univ : Finset (Fin 1)) h₁ h₂
  rw [CFour.variable_count,Finset.card_univ,Fintype.card_fin,one_mul] at h
  rw [CTwoSize.lane_count,scale,← CFourNumeric.budget_exp]
  exact (pow_le_pow_left₀ (by positivity) h 2).trans
    (pow_le_pow_right₀ (by linarith [CFourNumeric.budget_two h₁]) (by decide))

theorem enlarge {M : Block ι} {r s : ℝ} (h : EuclideanLE M r) (he : r ≤ s) :
    EuclideanLE M s :=
  ⟨h.1.trans he, fun v => (h.2 v).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h.1 he 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩

theorem single_round (hL : 0 < L) :
    scale L * ((2:ℝ)^precision L)⁻¹ ≤ 1/(scale L ^ 2)^6 := by
  have e := perturb_budget hL
  rw [show (2:ℝ)/(scale L ^ 2)^6 = 2*(1/(scale L ^ 2)^6) by ring] at e
  linarith

variable [DecidableEq ι]
variable (K : Kernel ι (precision L)) (T : Data m ι (precision L)) (p : Fin m → Bool)

theorem round (h : Stable (band T) L) (hs : Size m ι L) (d : Bool) (i : Fin m) :
    EuclideanLE (debt K T p d i) (1/(scale L ^ 2)^6) := by
  have hc := card_lanes hs i
  exact enlarge (euclidean_of_entries ((by positivity : 0 ≤ (Fintype.card ι:ℝ)).trans hc)
    hc hc (by positivity) (good K T p h hs d i).small) (single_round hs.pos)

theorem product (h : Stable (band T) L) (hs : Size m ι L)
    (hr : (Fintype.card ι:ℝ)^2 ≤ scale L) (d : Bool) (i : Fin m) (a b : ι) :
    |exactAt K T p d i a b| ≤ 2*scale L^5 := by
  have hn : 0 ≤ scale L := by linarith [scale_ge hs.pos]
  by_cases hh : 0 < (pos d i).val
  · let j := prev d i hh
    have e : (pos d j).val+1 = (pos d i).val := prev_eq d i hh
    have e' := (rev_rel d i j).mpr e
    have hc := le_refl (Fintype.card ι : ℝ)
    have h₁ := CFourResolvent.mul_entry hc hn (by positivity) (side_bound T h d e)
      (good K T p h hs d j).bound
    rw [exact_adj K T p d e]
    refine (CFourResolvent.mul_entry hc (by positivity) hn h₁ (side_bound T h (!d) e') a b).trans ?_
    calc
      _ = (Fintype.card ι:ℝ)^2 * (2*scale L^4) := by ring
      _ ≤ scale L * (2*scale L^4) := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = _ := by ring
  · rw [exactAt,dif_neg hh,Matrix.zero_apply,abs_zero]
    positivity

theorem storage (h : Stable (band T) L) (hs : Size m ι L)
    (hr : (Fintype.card ι:ℝ)^2 ≤ scale L) (d : Bool) (i : Fin m) :
    EuclideanLE (decode (corr K T p d i)) (2*(scale L^2)^3+1) := by
  have hn : 1 ≤ scale L := by linarith [scale_ge hs.pos]
  have hc := card_lanes hs i
  have hh : scale L*((2:ℝ)^precision L)⁻¹ ≤ 1 := by
    exact (single_round hs.pos).trans (div_le_self zero_le_one
      (one_le_pow₀ (one_le_pow₀ hn)))
  have he : scale L * (2*scale L^5 + ((2:ℝ)^precision L)⁻¹) ≤ 2*(scale L^2)^3+1 := by
    linarith
  refine enlarge (euclidean_of_entries (zero_le_one.trans hn) hc hc (by positivity) ?_) he
  intro a b
  have h₁ := product K T p h hs hr d i a b
  have h₂ := (good K T p h hs d i).small a b
  rw [debt,Matrix.sub_apply] at h₂
  rw [show decode (corr K T p d i) a b = exactAt K T p d i a b -
    (exactAt K T p d i a b - decode (corr K T p d i) a b) by abel]
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

end FourierSchur.CTwoStorage

end
end

-- C Build Fixed Analytic
section

/-! # C.4. Common precision after logarithm and exponential evaluation -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.CBuildFixedAnalytic
open CBuildFixed CBuildFixedBound ElementaryFixed CFourNumeric CFourKernel
open ElementaryArithmetic (shorten)

variable {L : ℕ} {x : Word L}

theorem round_ulp {b : ℕ} (hb : p L ≤ b) {z : W b} {a : ℝ}
    (ha : |a| ≤ 2^(p L)) (hz : |val z - a| ≤ ulp L) :
    |val (shorten b (p L) z) - a| ≤ 2*ulp L := by
  have he : (2:ℝ)^b = 2^(b-p L)*2^(p L) := by
    rw [← pow_add,Nat.sub_add_cancel hb]
  have hh : shorten b (p L) z = quant (p L) (val z) := by
    rw [shorten,quant,val,he]
    congr 2
    field_simp
  have hu : |val z| ≤ 2*2^(p L) := by
    linarith [abs_sub_abs_le_abs_sub (val z) a,ulp_le L,
      one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=p L)]
  rw [hh,two_mul]
  exact (abs_sub_le _ (val z) a).trans (add_le_add (val_quant' _ hu) hz)

theorem log_good (h : 32 ≤ size L) (hd : 1/2 ≤ val x) (hu : val x ≤ 2*size L) :
    Good L 2 (logWord L x) (Real.log (val x)) := by
  have hb := big h
  have hp : 0 < val x := by linarith
  have hl : |Real.log (val x)| ≤ B L^2 := by
    have hm : (val x)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hp]; linarith
    have hn := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hn
    rw [abs_le]
    constructor <;> nlinarith [Real.log_le_sub_one_of_pos hp,base_small h]
  refine ⟨hl,?_⟩
  have he := (Elementary.logarithm (w L) (p L) (p L) (by unfold w; omega)).choose_spec.2.1 x hp
  have hr := round_ulp (b:=p L+(w L+p L)+1) (by omega) (hl.trans
    (range_bound L (by decide : 2 ≤ 100))) he
  exact hr.trans (mul_le_mul_of_nonneg_right (by nlinarith) (ulp_pos _).le)

theorem exp_close (h : 32 ≤ size L) (hx : |val x| ≤ radius L) :
    |val (diagonal L x) - Real.exp (val x)| ≤ 2*ulp L := by
  have hm : 2*radius L ≤ p L := by
    have := L_pos h
    unfold radius p
    nlinarith [Nat.mul_le_mul_left L this]
  have hv : |Real.exp (val x)| ≤ 2^(p L) := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr ((le_abs_self _).trans hx)).trans
      ((GridGaussian.exp_power_two _).trans (pow_le_pow_right₀ (by norm_num) hm))
  have he := (Elementary.exponential (w L) (p L) (p L) (radius L)
    (by unfold w; omega)).choose_spec.2.1 x hx
  exact round_ulp (b:=p L+2*radius L+1) (by omega) hv he

theorem accuracy {e : ℕ} (L : ℕ) (he : e ≤ 100) : B L^e * ulp L ≤ 1 := by
  rw [ulp,← div_eq_mul_inv,div_le_one (by positivity)]
  exact range_bound L he

theorem exp_transfer (h : 32 ≤ size L) {y : ℝ} (hy : |y| ≤ ((2*L+3:ℕ):ℝ))
    (he : |Real.exp y| ≤ 3*size L) (hx : |val x-y| ≤ B L^80*ulp L) :
    |val (diagonal L x) - Real.exp y| ≤ B L^82 * ulp L := by
  have hb := big h
  have hu := ulp_pos L
  have hs := hx.trans (accuracy L (by decide))
  have hr : |val x| ≤ radius L := by
    unfold radius
    push_cast at hy ⊢
    linarith [abs_sub_abs_le_abs_sub (val x) y]
  have ht : |Real.exp (val x) - Real.exp y| ≤ 2*(B L^80*ulp L)*(3*size L) := by
    rw [show Real.exp (val x) - Real.exp y =
      (Real.exp (val x-y)-1)*Real.exp y by rw [sub_mul,← Real.exp_add,sub_add_cancel,one_mul],
      abs_mul]
    exact mul_le_mul ((Real.abs_exp_sub_one_le hs).trans
      (mul_le_mul_of_nonneg_left hx (by norm_num))) he (abs_nonneg _) (by positivity)
  refine (abs_sub_le _ (Real.exp (val x)) _).trans ((add_le_add (exp_close h hr) ht).trans ?_)
  rw [show 82 = 80+2 by decide,pow_add]
  have hk : 2+6*size L ≤ B L^2 := by nlinarith [base_small h]
  linarith only [le_mul_of_one_le_left hu.le (one_power L 80),
    mul_le_mul_of_nonneg_left hk (show 0 ≤ B L^80 * ulp L by positivity)]

end FourierSchur.CBuildFixedAnalytic

namespace FourierSchur.CBuildFixed
open CFourNumeric CFourKernel CBuildFixedBound ElementaryFixed

theorem diagonal_error {m L : ℕ} (A : Sites m L) (i : Fin m) (c : Bool) (y : Word L)
    (hy : |val y - logSum A i (scale L c)| ≤ ((2:ℝ)^(1000*L^2))⁻¹) :
    |val (diagonal L y) - Real.exp (logSum A i (scale L c))| ≤ ((2:ℝ)^(900*L^2))⁻¹ := by
  have hs := scale_bound A.geom.big c
  have ht : |val y - logSum A i (scale L c)| ≤ B L^80 * ulp L :=
    hy.trans_eq (ulp_power L (n:=80) (k:=20) rfl).symm
  exact (CBuildFixedAnalytic.exp_transfer A.large (CFourExponent.argument_range A i hs)
    (exp_bound A i hs) ht).trans_eq (ulp_power L (n:=82) (k:=18) rfl)

end FourierSchur.CBuildFixed

end
end

-- C Build Fixed Terms
section

/-! # C.4. Accuracy of every expanded polynomial coefficient -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.CBuildFixedTerms
open CBuildFixed CBuildFixedBound CBuildFixedPower ElementaryFixed
open CFourKernel CFourNumeric CFourPolynomial
open Finset hiding val

variable {m L k : ℕ} {x d : Word L}

theorem small_count (h : 32 ≤ size L) {c : ℕ} (hc : c ≤ degree L + 1) :
    (c:ℝ) ≤ B L := by
  refine ((Nat.cast_le.mpr hc).trans (degree_le h)).trans ?_
  rw [B_eq]
  exact pow_le_pow_right₀ (one_size _) (by have := L_pos h; omega)

theorem inverse_small (h : 32 ≤ size L) (hd : 1/2 ≤ val d) : |(val d)⁻¹| ≤ size L := by
  have hp : 0 < val d := by linarith
  rw [abs_of_pos (inv_pos.mpr hp),inv_le_iff_one_le_mul₀ hp]
  nlinarith

theorem lower_small (A : Sites m L) {i j : Fin m} {b : Bool} (hj : rank b j < rank b i) :
    |lower A b i j| ≤ size L := by
  have he := (cell ((A.monotone b i j).mpr hj) L).1.trans (A.cap b j)
  unfold lower size
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast he

theorem gap_upper (A : Sites m L) (i j : Fin m) (b : Bool) {s : ℝ} (hs : |s| ≤ 1/2) :
    gap A b i j s ≤ 2*size L := by
  have hu : (A.tick b i : ℝ) ≤ size L := by unfold size; exact_mod_cast A.cap b i
  have hl : 0 ≤ lower A b i j := by unfold lower; positivity
  unfold gap
  cases b <;> simp only [Interpolation.signed,if_true,Bool.false_eq_true,if_false] <;>
    linarith [(abs_le.mp hs).1,(abs_le.mp hs).2,A.large]

theorem monomial_good (h : 32 ≤ size L) (hx : |val x| ≤ size L) (hd : 1/2 ≤ val d)
    (hk : k ≤ degree L) (a : ℕ) :
    Good L 12 (monomial L x d k a) (mono (val x) (val d) k a) := by
  have hl : val (0-x) = -val x := by
    have hz : val (p:=p L) 0 = 0 := by simp [val]
    have ht : size L ≤ 2^(p L) := (base_small h).trans
      ((le_self_pow₀ (oneB _) (by decide : 1 ≠ 0)).trans (range_bound _ (by decide : 1 ≤ 100)))
    rw [val_sub,hz,zero_sub]
    rw [hz,zero_sub,abs_neg]
    linarith
  have hm := power_good (x:=0-x) (a:=-val x) h (by rwa [abs_neg])
    (by rw [hl,sub_self,abs_zero]; exact (ulp_pos _).le) (show k-a ≤ degree L by omega)
  have hn := power_good h (inverse_small h hd) (inv_error h hd) hk
  have hc : |(k.choose a:ℝ)| ≤ B L^2 := by
    rw [abs_of_nonneg (by positivity)]
    have hu : (k.choose a:ℝ) ≤ 2^k := by exact_mod_cast Nat.choose_le_two_pow k a
    exact hu.trans ((pow_le_pow_left₀ (by norm_num) (by linarith : 2 ≤ size L) k).trans
      (degree_budget L hk))
  rw [mono,div_eq_mul_inv,← inv_pow]
  exact Good.mul h (Good.mul h hm (Good.quantize hc (by decide)) (by decide)) hn (by decide)

theorem series_good (h : 32 ≤ size L) (hx : |val x| ≤ size L) (hd : 1/2 ≤ val d)
    (a : ℕ) : Good L 13 (expansion L x d a) (poly (degree L) (val x) (val d) a) := by
  refine Good.sum (e:=12) _ _ _ (small_count h (by rw [card_range])) (by decide) ?_
  exact fun k hk => monomial_good h hx hd (Nat.le_of_lt_succ (mem_range.mp hk)) a

theorem prefactor_good (h : 32 ≤ size L) (hx : |val x| ≤ size L) (hd : 1/2 ≤ val d)
    {s : Word L} (hs : |val s| ≤ 1/2) (a : ℕ) :
    Good L 16 (mul (mul s (invWord L d)) (expansion L x d a))
      (val s*(val d)⁻¹ * poly (degree L) (val x) (val d) a) := by
  have hi : Good L 1 (invWord L d) (val d)⁻¹ :=
    ⟨by rw [pow_one]; exact (inverse_small h hd).trans (base_small h),
      (inv_error h hd).trans (le_mul_of_one_le_left (ulp_pos _).le (one_power _ _))⟩
  have ht : Good L 0 s (val s) := Good.exact rfl (by rw [pow_zero]; linarith)
  exact Good.mul h (Good.mul h ht hi (by decide)) (series_good h hx hd _) (by decide)

theorem prefactor_small (h : 32 ≤ size L) (hx : |val x| ≤ size L) (hd : 1/2 ≤ val d)
    {s : Word L} (hs : |val s| ≤ 1/2) (a : ℕ) :
    |val s*(val d)⁻¹ * poly (degree L) (val x) (val d) a| ≤ B L^7 := by
  have hp : 0 < val d := by linarith
  have hf : |val s*(val d)⁻¹| ≤ 1 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hp),← div_eq_mul_inv,div_le_one hp]
    exact hs.trans hd
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hf).trans (le_trans
    (poly_bound (by linarith : 2 ≤ size L) hx hd (by simpa using degree_le h)) ?_)
  rw [B_eq,← pow_mul]
  apply pow_le_pow_right₀ (one_size L)
  have := L_pos h
  unfold degree
  omega

end FourierSchur.CBuildFixedTerms

end
end

-- C One Error
section

/-! C.1. A weighted hybrid bound on the exact physical branch amplitudes.
The hypothesis on probabilities is needed only at positive-mass prefixes. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneError
open Model COneTree COneFlow COneRotation Finset

variable {m k L : ℕ}

theorem triangle {ι : Type} [Fintype ι] {f : ι → ℂ} (g : ι → ℂ) {h : ι → ℂ}
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁ : ∑ i, ‖f i - g i‖^2 ≤ u^2) (h₂ : ∑ i, ‖g i - h i‖^2 ≤ v^2) :
    ∑ i, ‖f i - h i‖^2 ≤ (u+v)^2 := by
  let vec (p : ι → ℂ) : EuclideanSpace ℂ ι := WithLp.toLp 2 p
  have ht (p q : ι → ℂ) (r : ℝ) (hr : 0 ≤ r) :
      ∑ i, ‖p i - q i‖^2 ≤ r^2 ↔ ‖vec p - vec q‖ ≤ r := by
    rw [← sq_le_sq₀ (norm_nonneg _) hr,PiLp.norm_sq_eq_of_L2]
    rfl
  exact (ht _ _ _ (add_nonneg hu hv)).mpr
    ((norm_sub_le_norm_sub_add_norm_sub (vec f) (vec g) (vec h)).trans
      (add_le_add ((ht _ _ _ hu).mp h₁) ((ht _ _ _ hv).mp h₂)))

def model (u : ℝ) (b : Bool) : ℂ :=
  (Real.sqrt (if b then 1-u else u) : ℂ)

def scale (L : ℕ) := ((2:ℝ)^L)⁻¹^6

theorem scale_pos (L : ℕ) : 0 < scale L := by unfold scale; positivity

theorem scale_square (L : ℕ) : scale L ^ 2 = ((2:ℝ)^L)⁻¹^12 := by
  rw [scale,← pow_mul]

theorem clipped {p : Prob L} {u ξ : ℝ} (hu : u ≤ 1) (h : |val p-u| ≤ ξ) :
    |clip p-u| ≤ ξ := by
  change |min 1 (val p)-u| ≤ ξ
  rcases le_total (val p) 1 with he | he
  · rwa [min_eq_right he]
  rw [min_eq_left he,abs_of_nonneg (sub_nonneg.mpr hu)]
  exact (sub_le_sub_right he u).trans ((le_abs_self _).trans h)

theorem local_error {p : Prob L} {u : ℝ} {f : Bool → ℂ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (h : |val p-u| ≤ ((2:ℝ)^L)⁻¹^12)
    (hf : ∑ b, ‖f b - ideal p b‖^2 ≤ ((2:ℝ)^L)⁻¹^12) :
    ∑ b, ‖f b - model u b‖^2 ≤ ((1 + Real.sqrt 2)*scale L)^2 := by
  rw [add_mul,one_mul]
  refine triangle (ideal p) (scale_pos _).le (by have := scale_pos L; positivity) ?_ ?_
  · rwa [scale_square]
  rw [mul_pow,Real.sq_sqrt (by norm_num),scale_square]
  have he := Refinement.conditional_rotation_error (clip_range p).1 (clip_range p).2
    hu hu' (clipped hu' h)
  rw [Fintype.sum_bool,add_comm]
  simpa only [ideal,model,Bool.false_eq_true,if_false,if_true,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,sq_abs] using he

theorem child_model {q : Bits m → ℝ} (hq : ∀ y, 0 ≤ q y) (x : Bits k) (hk : k < m) (b : Bool) :
    (Real.sqrt (mass q (snoc k (x,b))) : ℂ) =
      (Real.sqrt (mass q x) : ℂ) * model (chance q (extend x) ⟨k,hk⟩) b := by
  rw [mass_child hq x hk,Real.sqrt_mul (mass_nonneg hq _),Complex.ofReal_mul]
  rfl

theorem tree_error {q : Bits m → ℝ} (hq : ∀ y, 0 ≤ q y) (hsum : ∑ y, q y = 1)
    {f : Bits m → Fin m → Bool → ℂ} (hf : ∀ y i, ∑ b, ‖f y i b‖^2 = 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ {j} (x : Bits j) (hj : j < m), 0 < mass q x →
      ∑ b, ‖f (extend x) ⟨j,hj⟩ b - model (chance q (extend x) ⟨j,hj⟩) b‖^2 ≤ δ^2)
    (hk : k ≤ m) :
    ∑ x : Bits k, ‖branch f k x - (Real.sqrt (mass q x) : ℂ)‖^2 ≤ ((k:ℝ)*δ)^2 := by
  induction k with
  | zero => simp [mass_empty hsum,branch]
  | succ k ih =>
    rw [← Equiv.sum_comp (snoc k),Nat.cast_succ,add_mul,one_mul]
    refine triangle (fun z : Bits k × Bool =>
      (Real.sqrt (mass q z.1) : ℂ) * f (extend z.1) ⟨k,hk⟩ z.2) (by positivity) hδ ?_ ?_
    · rw [Fintype.sum_prod_type]
      refine le_trans (le_of_eq ?_) (ih (by omega))
      refine sum_congr rfl fun x _ => ?_
      simp only [branch_snoc f _ _ hk,← sub_mul,norm_mul,mul_pow,← mul_sum,hf,mul_one]
    · rw [Fintype.sum_prod_type]
      calc
        _ ≤ ∑ x : Bits k, mass q x * δ^2 := by
          refine sum_le_sum fun x _ => ?_
          simp only [child_model hq _ hk,← mul_sub,norm_mul,mul_pow,← mul_sum,
            Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (mass_nonneg hq _)]
          rcases (mass_nonneg hq x).eq_or_lt with h | h
          · rw [← h,zero_mul,zero_mul]
          exact mul_le_mul_of_nonneg_left (he x hk h) h.le
        _ = δ^2 := by rw [← sum_mul,mass_sum hsum (show k ≤ m by omega),one_mul]

def Accurate (q : Bits m → ℝ) (p : Bits m → Fin m → Prob L) : Prop :=
  ∀ z i, 0 < (∑ y : Bits m with ∀ j < i, y j = z j, q y) →
    |val (p z i) - chance q z i| ≤ ((2:ℝ)^L)⁻¹^12

theorem approximate {q : Bits m → ℝ} (hq : ∀ y, 0 ≤ q y) (hsum : ∑ y, q y = 1)
    {p : Bits m → Fin m → Prob L} (hp : Accurate q p)
    {f : Prob L → Bool → ℂ} (hf : ∀ v, ∑ b, ‖f v b‖^2 = 1)
    (hrot : ∀ v, ∑ b, ‖f v b - ideal v b‖^2 ≤ ((2:ℝ)^L)⁻¹^12) :
    ∑ z, ‖branch (fun y i => f (p y i)) m z - (Real.sqrt (q z) : ℂ)‖^2 ≤
      ((m:ℝ)*((1 + Real.sqrt 2)*scale L))^2 := by
  have hδ : 0 ≤ (1 + Real.sqrt 2)*scale L := by have := scale_pos L; positivity
  have h := tree_error hq hsum (f:=fun y i => f (p y i)) (fun _ _ => hf _) hδ
    (fun {_} x hx he => local_error (chance_bounds hq x hx).1 (chance_bounds hq x hx).2
      (hp (extend x) ⟨_,hx⟩ he) (hrot _)) (le_refl m)
  simpa only [mass_full] using h

theorem total {n : ℕ} {q d : Bits m → ℝ} (hm : m ≤ n) (hq : ∀ y, 0 ≤ q y)
    (hsum : ∑ y, q y = 1) {p : Bits m → Fin m → Prob L} (hp : Accurate q p)
    {f : Prob L → Bool → ℂ} (hf : ∀ v, ∑ b, ‖f v b‖^2 = 1)
    (hrot : ∀ v, ∑ b, ‖f v b - ideal v b‖^2 ≤ ((2:ℝ)^L)⁻¹^12)
    (hclose : ∑ z, (Real.sqrt (d z) - Real.sqrt (q z))^2 ≤ ((n:ℝ)*scale L)^2) :
    ∑ z, ‖branch (fun y i => f (p y i)) m z - (Real.sqrt (d z) : ℂ)‖^2 ≤
      (5*(n:ℝ)*scale L)^2 := by
  have h := scale_pos L
  have he : ∑ z, ‖(Real.sqrt (q z) : ℂ) - (Real.sqrt (d z) : ℂ)‖^2 ≤ ((n:ℝ)*scale L)^2 := by
    refine le_trans (le_of_eq (sum_congr rfl fun z _ => ?_)) hclose
    rw [norm_sub_rev,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine (triangle _ (by positivity) (by positivity) (approximate hq hsum hp hf hrot) he).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ h.le
  have hs : Real.sqrt 2 ≤ 3 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hmn : (m:ℝ) ≤ n := by exact_mod_cast hm
  nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) m)]

end FourierSchur.COneError

end
end

-- C One Rotation
section

/-! # C.1. Coherent binary preparation from a dyadic probability

The probability register is preserved. Equality is vector equality with
all auxiliary wires initialized and restored, even when the probability
is clipped. The first branch fires with certainty at the upper endpoint.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.COneRotation
open Model NandCompiler BitCircuit ElementaryFixed ElementarySize Real

def budget (L : ℕ) := (16*angleFee L+1) + (bitsOut L+1)*(384*angleFee L+3)

theorem budget_poly : IsPolynomial budget :=
  (((const 16).mul angleFee_poly).add (const 1)).add
    ((bitsOut_poly.add (const 1)).mul (((const 384).mul angleFee_poly).add (const 3)))

def amplitude (t : ℝ) (b : Bool) : ℂ :=
  if b then (sin (2*t):ℂ) else (cos (2*t):ℂ)

theorem amplitude_unit (t : ℝ) : (∑ b, ‖amplitude t b‖^2) = 1 := by
  simp only [Fintype.sum_bool,amplitude,if_false,if_true,Bool.false_eq_true,
    Complex.norm_real,norm_eq_abs,sq_abs]
  exact sin_sq_add_cos_sq _

theorem amplitude_error {L : ℕ} (x : Word L) (t : ℝ)
    (h : |t - target x| ≤ 4*((2:ℝ)^prec L)⁻¹) :
    (∑ b, ‖amplitude t b - ideal x b‖^2) ≤ ((2:ℝ)^L)⁻¹^12 := by
  simp only [Fintype.sum_bool,amplitude,ideal,if_false,if_true,Bool.false_eq_true,
    ← Complex.ofReal_sub,Complex.norm_real,norm_eq_abs,sq_abs]
  rw [add_comm]
  exact angle_error (clip_range x).1 (clip_range x).2 h

theorem prepare (L : ℕ) :
    ∃ a : ℕ, a ≤ budget L ∧ ∃ c : Circuit (width (Word L)+1+a),
      c.length ≤ budget L ∧ ∃ coeff : Word L → Bool → ℂ, ∀ p,
        run c (ket (join (join (code p) (zeros 1)) (zeros a))) =
          (∑ b : Bool, coeff p b • ket (join (join (code p) (fun _ : Fin 1 => b)) (zeros a))) ∧
        (∑ b, ‖coeff p b‖^2) = 1 ∧
        (∑ b, ‖coeff p b - ideal p b‖^2) ≤ ((2:ℝ)^L)⁻¹^12 ∧
        (2^(12*L+1) ≤ p.toNat → coeff p false = 1 ∧ coeff p true = 0) := by
  obtain ⟨f,hf,he⟩ := half_angle L
  obtain ⟨c,hc,ec⟩ := fixed f hf le_rfl
  refine ⟨16*angleFee L+1,Nat.le_add_right _ _,c,hc.trans (Nat.le_add_left _ _),
    fun p => amplitude (val (f p)),fun p => ⟨?_,amplitude_unit _,
      amplitude_error p _ (he p).1,?_⟩⟩
  · change run c (ket (plain _ p false)) = _
    rw [ec,Fintype.sum_bool]
    exact add_comm _ _
  · intro hp
    simp [amplitude,(he p).2 hp]

end FourierSchur.COneRotation

end
end

-- Query Capacity Physical
section

/-! # Lemma 6.1. A physical router for paired columns

Each packed carrier contains a pair of letters with padding flags and any
auxiliary tags. The last scale uses its original power-of-two stride.
Only its first K cells per row are passed to a K-letter interaction.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacity
open Finset Capacity CapacityCircuit CapacityOrder CapacityRouting RoutingRecord
open CapacityPayload CapacityInput PhysicalRouting
variable {M K b : ℕ}

def stride (K : ℕ) : ℕ := 2^Nat.clog 2 K

def bank (hK : K ∈ buckets M) : Fin (scales (2*M)) :=
  ⟨Nat.clog 2 K,Nat.lt_succ_of_le (Nat.clog_mono_right 2
    ((bucket_spec hK).1.trans (show M ≤ 2*M by omega)))⟩

theorem active_iff (x : Layout (2*M) b) (hx : ∀ i, x.len i ≤ M)
    (hK : K ∈ buckets M) (i : Fin (2*M)) :
    eligible x (stride K) i = true ↔ i ∈ bucket M x.len K := by
  simp only [bucket,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    have he := unique_scale (x.len i) (Nat.clog 2 K) h
    have hf : stride K < 2*x.len i ∧ x.len i ≤ stride K := of_decide_eq_true h
    refine ⟨by omega,?_⟩
    rw [cap,he,(bucket_spec hK).2.2]
  · rintro ⟨hp,rfl⟩
    rw [stride,cap_log (hx i)]
    exact (Primitives.assigned_bin _ M hp (hx i)).1

theorem stable (x : Layout (2*M) b) (hx : ∀ i, x.len i ≤ M)
    (hK : K ∈ buckets M) {i j : Fin (2*M)}
    (hi : i ∈ bucket M x.len K) (hij : i < j) :
    rank x (stride K) i < rank x (stride K) j :=
  rank_strict x ((active_iff x hx hK i).mpr hi) hij

theorem index_bound (x : Layout (2*M) b) (hx : ∀ i, x.len i ≤ M)
    (hK : K ∈ buckets M) (i : Fin (2*M)) (hi : i ∈ bucket M x.len K) :
    rank x (stride K) i < 4*M/K ∧
    ∀ p, p < stride K → rank x (stride K) i * stride K + p < N (2*M) := by
  have hr := rank_lt_slots x i ((active_iff x hx hK i).mpr hi)
  have hl := slots_le x (stride K)
  have hu : K ≤ stride K := (bucket_spec hK).2.1
  have hp := (mem_filter.mp hi).2.1
  have hk := bucket_pos (hp.trans_le (hx i)) hK
  refine ⟨hr.trans_le ((Nat.le_div_iff_mul_le hk).mpr ?_),?_⟩
  · have := (Nat.mul_le_mul_left (CapacityOrder.slots x (stride K)) hu).trans hl
    omega
  · intro p h
    have hm := (Nat.mul_le_mul_right (stride K) hr).trans hl
    rw [Nat.succ_mul] at hm
    exact lt_of_lt_of_le (by omega) (capacity_le (2*M))

theorem routed_letter (x : Layout (2*M) b) (hx : ∀ i, x.len i ≤ M)
    (hK : K ∈ buckets M) (i : Fin (2*M)) (hi : i ∈ bucket M x.len K)
    (v : Fin (2*M) → ℕ → Word b) (p : ℕ) (hp : p < K) :
    (((replace x v).2 (bank hK)).1
      ⟨rank x (stride K) i * stride K + p,
        (index_bound x hx hK i hi).2 p (hp.trans_le (bucket_spec hK).2.1)⟩) =
      slot (write x v) i p := by
  rw [← routed_write]
  have he : eligible (write x v) (stride K) i = true := (active_iff x hx hK i).mpr hi
  have hu : stride K ≤ 2*(2*M) :=
    scale_bound (show 0 < 2*M from Nat.zero_lt_of_lt i.isLt) (bank hK)
  exact (routed (write x v) i he (hp.trans_le (bucket_spec hK).2.1) hu).2

theorem spare (x : Layout (2*M) b) (hx : ∀ i, x.len i ≤ M)
    (hK : K ∈ buckets M) (i : Fin (2*M)) (hi : i ∈ bucket M x.len K)
    (v : Fin (2*M) → ℕ → Word b) (p : ℕ) (hp : K ≤ p) (hp' : p < stride K) :
    (ofLex (ofLex (ofLex (((replace x v).2 (bank hK)).1
      ⟨rank x (stride K) i * stride K + p,
        (index_bound x hx hK i hi).2 p hp'⟩)).2).2).2 = 0 := by
  rw [← routed_write]
  have he : eligible (write x v) (stride K) i = true := (active_iff x hx hK i).mpr hi
  have hu : stride K ≤ 2*(2*M) :=
    scale_bound (show 0 < 2*M from Nat.zero_lt_of_lt i.isLt) (bank hK)
  have hslot := (routed (write x v) i he hp' hu).2
  have hv : x.len i ≤ K := (mem_filter.mp hi).2.2 ▸
    (cap_bounds (mem_filter.mp hi).2.1 (hx i)).1
  change (ofLex (ofLex (ofLex (output (stride K) (write x v)
    (rank (write x v) (stride K) i * stride K + p))).2).2).2 = 0
  rw [hslot]
  simp [slot,write,not_lt.mpr (hv.trans hp)]

def budget (M b : ℕ) :=
  1010000*(2*M)*(b+Nat.clog 2 (2*(2*M)))*(Nat.clog 2 (2*(2*M)))^3

theorem physical (M b : ℕ) (hM : 0 < M) :
    Reversible
      (fun z : Layout (2*M) b × (Fin (2*M) → ℕ → Word b) => input (write z.1 z.2))
      (fun z => replace z.1 z.2) (budget M b) :=
  CapacityPayload.physical (2*M) b (by omega)

end FourierSchur.QueryCapacity

end
end

-- Query Physical Route
section

/-! # Packed routing with time and inactive reference registers
The payload after the pulse need not be the original one.  Compare bits and
headers of the routing network are restored even on a coherent mixture of
different layouts. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryPhysical
open Model NandCompiler BitCircuit RoutingCircuit
open CapacityCircuit CapacityOrder CapacityInput RoutingRecord

theorem reversible {X A B : Type} [Encoding A] [Encoding B] {input : X → A} {output : X → B}
    {G : ℕ} (r : PhysicalRouting.Reversible input output G) :
    Reach (fun i => ket (code (input i))) (fun i => ket (code (output i)))
      (G+(width A+width B)) := by
  obtain ⟨u,hu,c,hc,_,ec⟩ := r
  obtain ⟨d,hd,ed⟩ := Reach.front_permutation (Reach.rotate (width A) (width B)) u
  refine ⟨width A+width B+u,by change width A ≤ _; omega,by change width B ≤ _; omega,
    by omega,by omega,c ++ d,
    by rw [List.length_append]; omega,?_⟩
  intro i
  have h := (ec Unit (fun _ => i) (fun _ => 1)).1
  simp only [Fintype.sum_unique,one_smul,PhysicalRouting.before,PhysicalRouting.after] at h
  rw [Reach.leading_join (code (input i)),Reach.leading_more _ (Nat.le_add_right _ _)] at h
  rw [run_append,ReachPad_ket,ReachPad_ket]
  change run d (run c (ket (Reach.leading _ (code (input i))))) =
    ket (Reach.leading _ (code (output i)))
  rw [h,ed,Reach.rotate_zeros,Reach.leading_more _ (Nat.le_add_left _ _)]

abbrev Raw (m b : ℕ) := Fin m → Record m b
abbrev Sorted (m b : ℕ) := (Fin m → Capacity.Header m) ×
    (Fin (scales m) → (Fin (N m) → Capacity.Token m b) × (Fin (Q m) → Bool))
abbrev RecordSet (m b t : ℕ) := Bits t × Capacity.Layout m b × (Fin m → ℕ → Word b)

def routeFee (m b : ℕ) := 2010000*m*(b+Nat.clog 2 (2*m))*(Nat.clog 2 (2*m))^3

variable {m b t : ℕ}

def initial (z : RecordSet m b t) : Bits (t + width (Raw m b)) :=
  join z.1 (code (input (CapacityPayload.write z.2.1 z.2.2)))

def sorted (z : RecordSet m b t) : Bits (t + width (Sorted m b)) :=
  join z.1 (code (CapacityPayload.replace z.2.1 z.2.2))

theorem width_sum (m b : ℕ) (hm : 0 < m) :
    width (Raw m b)+width (Sorted m b) ≤ CapacityCost.bound m b := by
  simp only [Raw,Sorted,Record,width_function,width_product,Fintype.card_fin,word_width,token_width]
  change m*(bits m+(bits m+(bits m+b))) +
    (m*(bits m+(bits m+(bits m+bits m)))+scales m*(N m*(1+2*bits m+b)+Q m*1)) ≤ _
  rw [Nat.mul_one (Q m)]
  have h := CapacityCost.size_bound m b hm
  nlinarith only [h,Nat.zero_le (m*bits m),
    Nat.zero_le (192 * (scales m * forwardCost m b +
      (scales m * reverseCost m b + m * CapacityRouting.collectCost m b)))]

theorem routed (m b t : ℕ) (hm : 0 < m) :
    Reach (fun z : RecordSet m b t => ket (initial z))
      (fun z => ket (sorted z)) (routeFee m b) := by
  have h := reversible (CapacityPayload.physical m b hm)
  have h' := (h.reindex (fun z : RecordSet m b t => z.2)).left (fun z => z.1)
  simp only [ShuffleLift.slot_ket,GridFlagAux.pack_turn] at h'
  apply h'.mono
  refine (Nat.add_le_add_left (width_sum m b hm) _).trans ?_
  unfold CapacityCost.bound routeFee
  exact le_of_eq (by ring)

theorem coherent {X I : Type} [Fintype I] (hm : 0 < m)
    (records : X → I → RecordSet m b t) (α : X → I → ℂ) :
    Reach (fun x => ∑ i, α x i • ket (initial (records x i)))
      (fun x => ∑ i, α x i • ket (sorted (records x i))) (routeFee m b) := by
  obtain ⟨N,hx,hy,h₁,h₂,c,hc,he⟩ := routed m b t hm
  exact ⟨N,hx,hy,h₁,h₂,c,hc,by simp only [map_sum,map_smul,he,implies_true]⟩

end FourierSchur.QueryPhysical

end
end

-- Query Capacity Pack Layout
section

/-! # Section 6.1. Host addresses form a valid capacity layout
Only the host of each pair contributes a record. The bound is on the
sum of actual list lengths and requires no divisibility or nonempty
hypotheses. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacityPack
open BitCircuit Capacity RoutingRecord
variable {n b : ℕ} {m : Marks n}

def extent (m : Marks n) (j : Fin n) :=
  if (row m j).val = j.val then (len m j).val else 0

abbrev Live (m : Marks n) := Σ j : Fin n, Fin (extent m j)
def name (hm : Valid m) (i : Fin n) : Fin n := ⟨(row m i).val,hm.small i⟩

theorem extent_name (hm : Valid m) (i : Fin n) :
    extent m (name hm i) = (len m i).val := by
  have h := hm.rep i (name hm i) rfl
  rw [extent,h,if_pos (show (row m i).val = (name hm i).val from rfl),hm.same _ _ h]

def ref (hm : Valid m) (i : Fin n) : Live m :=
  ⟨name hm i,⟨(pos m i).val,by rw [extent_name]; exact hm.bound i⟩⟩

def coord (a : Live m) : Fin n × ℕ := (a.1,a.2.val)

theorem coord_inj (m : Marks n) : Function.Injective (coord (m:=m)) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  change (i,p.val) = (j,q.val) at h
  obtain ⟨rfl,v⟩ := Prod.mk.inj h
  rw [Fin.ext v]

theorem ref_eq (hm : Valid m) (i j : Fin n) :
    ref hm i = ref hm j ↔ row m i = row m j ∧ pos m i = pos m j := by
  rw [← (coord_inj m).eq_iff]
  simp only [coord,ref,name,Prod.mk.injEq,Fin.ext_iff]

theorem cover (hm : Valid m) (a : Live m) :
    ∃ i, ref hm i = a ∧ host m i = true := by
  rcases a with ⟨j,p⟩
  have hp := p.isLt
  unfold extent at hp
  split at hp
  · rename_i hj
    obtain ⟨i,hi,he,hu⟩ := hm.full j _ hp
    refine ⟨i,coord_inj m ?_,hu⟩
    exact Prod.ext (Fin.ext ((congrArg Fin.val hi).trans hj)) he
  · omega

def place (hm : Valid m) : Live m ↪ Fin n where
  toFun a := (cover hm a).choose
  inj' := Function.LeftInverse.injective (g:=ref hm) (fun a => (cover hm a).choose_spec.1)

theorem place_ref (hm : Valid m) (i : Fin n) (hi : host m i = true) :
    place hm (ref hm i) = i := by
  obtain ⟨h,g⟩ := (cover hm (ref hm i)).choose_spec
  obtain ⟨u,v⟩ := (ref_eq hm _ _).mp h
  exact hm.uniq _ i u v g hi

theorem extent_sum (hm : Valid m) : ∑ i, extent m i ≤ n := by
  have h := Fintype.card_le_of_injective (place hm) (place hm).injective
  simpa only [Live,Fintype.card_sigma,Fintype.card_fin] using h

def payload (hm : Valid m) (x : Letters n b) (j : Fin n) (p : ℕ) :=
  Function.extend (coord (m:=m)) (fun a => pairCode b (column m x (place hm a)))
    (fun _ => 0) (j,p)

theorem payload_at (hm : Valid m) (x : Letters n b) (a : Live m) :
    payload hm x a.1 a.2.val = pairCode b (column m x (place hm a)) :=
  (coord_inj m).extend_apply _ _ a

def layout (hm : Valid m) (x : Letters n b) : Capacity.Layout n (bits b) :=
  ⟨extent m, payload hm x, extent_sum hm, place hm⟩

theorem idx_round (i : Index n) : idx n i.val = i :=
  Fin.ext (idx_val _ (by omega))

theorem layout_input (hm : Valid m) (x : Letters n b) :
    CapacityInput.input (layout hm x) = output m x := by
  funext i
  unfold CapacityInput.input output
  split
  · rename_i hi
    have he := packed_entry (layout hm x) (ref hm i).1 (ref hm i).2
    change packed (layout hm x) (place hm (ref hm i)) = _ at he
    rw [place_ref hm _ hi] at he
    have hp := payload_at hm x (ref hm i)
    rw [place_ref hm _ hi] at hp
    rw [he]
    change (idx n (row m i).val,idx n (extent m (name hm i)),idx n (pos m i).val,
      payload hm x (ref hm i).1 (ref hm i).2.val) = _
    rw [hp,extent_name,idx_round,idx_round,idx_round]
  · rename_i hi
    rw [packed_blank]
    · rfl
    rintro ⟨a,rfl⟩
    exact hi (cover hm a).choose_spec.2

end FourierSchur.QueryCapacityPack

end
end

-- Query Capacity Pack Wires
section

/-! # Section 6.1. Boolean circuits for pairing and unpairing

All queries for a given side are batched in one sorted join.
The return direction uses a single join at the host addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.QueryCapacityPack
open BitCircuit RoutingCircuit Capacity RoutingRecord RectMark LabelRankJoin LabelRankBits
variable {n b : ℕ}

theorem encode_cost (b : ℕ) : HasCost (pairCode b) 0 := addr_cost (CellPair b)

theorem decode_cost (b : ℕ) : HasCost (pairCode b).symm 0 := by
  refine HasCost.rewire (Fin.cast (SortedJoin.width_word (bits b)).symm) ?_
  intro x
  change digits (bits b) x = _
  exact (digits (bits b)).eq_symm_apply.mp
    ((pairCode b).apply_symm_apply x).symm

abbrev Src (n b : ℕ) := Marks n × Letters n b
abbrev Dst (n b : ℕ) := Marks n × Raw n b

theorem tags_cost {A X : Type} [Encoding A] {v : X → A} {m : X → Marks n}
    (hm : From v m 0) (c : Bool) :
    From v (fun z i => tag (m z) i c) (n*2) := by
  apply From.tab
  intro i
  have t := hm.get i
  exact (t.fst.pair (t.snd.snd.fst.pair (const v c))).map (addr_cost (Key n))

theorem source_cost (n b : ℕ) (c : Bool) :
    From (fun z : Src n b => z) (fun z => source z.1 z.2 c) (n*2) := by
  let h := From.self (fun z : Src n b => z)
  have hv : From (fun z : Src n b => z) (fun z => (source z.1 z.2 c).1) 0 := by
    apply From.wires
    intro i
    have t := h.fst.get i
    exact ((t.fst.pair (t.snd.snd.fst.pair t.snd.fst)).map
      (addr_cost (Key n))).pair (h.snd.get i)
  exact (hv.pair (tags_cost h.fst c)).weaken (by omega)

def joinCost (n b : ℕ) := n*2 + LabelRankJoin.cost (width (Key n)) b n n

theorem read_cost (n b : ℕ) (c : Bool) :
    From (fun z : Src n b => z) (fun z => read z.1 z.2 c) (joinCost n b) :=
  (source_cost n b c).trans ((lookup_cost _ _ n n).restrict (fun z : Src n b => source z.1 z.2 c))

def forward (n b : ℕ) :=
  (joinCost n b + joinCost n b) + n*(2+width (CapacityInput.Record n (bits b))*3)

theorem output_cost (n b : ℕ) :
    From (fun z : Src n b => z) (fun z => output z.1 z.2) (forward n b) := by
  let v := fun z : Src n b => (z.1, read z.1 z.2 false, read z.1 z.2 true)
  have h : From (fun z : Src n b => z) v (joinCost n b + joinCost n b) :=
    ((From.self _).fst.pair ((read_cost n b false).pair (read_cost n b true))).weaken (by omega)
  refine h.trans (t:=n*(2+width (CapacityInput.Record n (bits b))*3)) ?_
  apply From.tab
  intro i
  have r := From.self v
  have t := r.fst.get i
  have u := ((r.snd.fst.get i).pair (r.snd.snd.get i)).map (encode_cost b)
  have k := t.fst.pair (t.snd.snd.snd.fst.pair (t.snd.snd.fst.pair u))
  exact (t.snd.snd.snd.snd.pair
    (k.pair (const v ((0,0,0,0) : CapacityInput.Record n (bits b))))).map
    (RoutingCircuit.select _)

theorem returnTable_cost (n b : ℕ) :
    From (fun z : Dst n b => z) (fun z => returnTable z.1 z.2) (n*2) := by
  let h := From.self (fun z : Dst n b => z)
  have hv : From (fun z : Dst n b => z) (fun z => (returnTable z.1 z.2).1) 0 := by
    apply From.wires
    intro i
    have t := h.fst.get i
    exact ((t.fst.pair (t.snd.snd.fst.pair t.snd.snd.snd.snd)).map
      (addr_cost (Key n))).pair (h.snd.get i).snd.snd.snd
  exact (hv.pair (tags_cost h.fst true)).weaken (by omega)

def backward (n b : ℕ) := joinCost n (bits b) + n*(width (Word b)*3)

theorem unpack_cost (n b : ℕ) :
    From (fun z : Dst n b => z) (fun z => unpack z.1 z.2) (backward n b) := by
  let v := fun z : Dst n b => (z.1, lookup (returnTable z.1 z.2))
  have u := (returnTable_cost n b).trans
    ((lookup_cost _ _ n n).restrict (fun z : Dst n b => returnTable z.1 z.2))
  have h : From (fun z : Dst n b => z) v (joinCost n (bits b)) :=
    ((From.self _).fst.pair u).weaken (by unfold joinCost; omega)
  refine h.trans (t:=n*(width (Word b)*3)) ?_
  apply From.tab
  intro i
  have r := From.self v
  have t := (r.snd.get i).snd.map (decode_cost b)
  exact ((r.fst.get i).snd.fst.select t.snd.snd t.fst.snd).weaken (by omega)

end FourierSchur.QueryCapacityPack

end
end

-- Decode Route
section

/-! # Theorem 4.2. Recovering the semistandard label from a refinement

The row-major address sort carries the sorted letters as payload. The
reverse direction needs just the letter sort, even on tied letters.
Thus no copy of the content or of the sorting traces remains. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.DecodeRoute
open Tableaux RoutingCircuit CosetCode
open LabelConversion (Tableau raw Record)
open SchurCode (rowMajor)
open BitCircuit (code)
variable {n d : ℕ}

abbrev Tab (n : ℕ) := Fin n → Fin n × Fin n
abbrev Data (n d : ℕ) := Fin n → Record n d
def tab {s : Shape n} (T : SYT s) : Tab n := fun i => (T.val.symm i).val

structure Live (n d : ℕ) where
  l : Tableau n d
  T : SYT l.1
  support : Refines l.2 T

def src (x : Live n d) := (letters x.l.2, tab x.T)
def dst (x : Live n d) := (raw x.l, tab x.T)
def keyArray (x : Live n d) := (letters x.l.2,fun i => toLex (tab x.T i))

theorem perm (x : Live n d) :
    Tuple.sort (keyArray x).2 = (rowMajor x.l.1).trans x.T.val := by
  symm
  have h : StrictMono ((keyArray x).2 ∘ (rowMajor x.l.1).trans x.T.val) := by
    simpa only [Function.comp_def,keyArray,tab,Equiv.trans_apply,Equiv.symm_apply_apply]
      using SchurCode.rowMajor_order x.l.1
  exact Tuple.eq_sort_iff.mpr ⟨h.monotone,fun i j hij he => ((h hij).ne he).elim⟩

theorem read_records (x : Live n d) (i : Fin n) :
    (ofLex ((LinearOccupationSort.arrange (keyArray x)).1.2 i),
      (LinearOccupationSort.arrange (keyArray x)).1.1 i) = raw x.l i := by
  simp only [LinearOccupationSort.arrange,Function.comp_apply,perm,Equiv.trans_apply]
  simp only [keyArray,tab,Equiv.symm_apply_apply,raw,ofLex_toLex]
  rw [x.support _]

def bill (n d : ℕ) := LinearOccupationSort.sortBill n
  (2*(4*w n+5)+(4*w n+5)+2) (4*w d+5) (w n+w n) (w d)

theorem forward (hn : 2 ≤ n) (hd : 2 ≤ d) : From (@src n d) dst (bill n d) := by
  let _ : NeZero n := ⟨by omega⟩
  let _ : NeZero d := ⟨by omega⟩
  have a := From.self (@src n d)
  have h : From (@src n d) keyArray 0 :=
    a.fst.pair (From.wires fun i => (a.snd.get i).map (RoutingRecord.asLex _ _))
  have r := LinearOccupationSort.route (show 0 < n by omega)
    (RoutingRecord.lex_compare (fin_compare n) (fin_compare n)) (fin_compare d)
  let f := fun x : Live n d => (LinearOccupationSort.arrange (keyArray x)).1
  have t : From (@src n d) f (bill n d) := by
    have e := (h.trans (r.restrict keyArray)).fst
    rw [zero_add] at e
    exact e
  have g := From.self f
  have b : From f (fun x => raw x.l) 0 := by
    apply From.wires
    intro i
    apply SparseLookup.from_eq (((g.snd.get i).map (RoutingRecord.asPair _ _)).pair (g.fst.get i))
    exact fun x => read_records x i
  exact (t.trans b).pair a.snd

def payload (t : Tableau n d) := fun i => (raw t i).2

theorem sorted_payload (t : Tableau n d) : (Coset.sort (payload t)).val = letters t.2 := by
  let f := t.2.val ∘ (enumerate t.1).symm
  let σ := (rowMajor t.1).trans (enumerate t.1)
  have he : payload t = f ∘ σ := by
    funext i
    simp only [f,σ,Function.comp_apply,Equiv.trans_apply,Equiv.symm_apply_apply,payload,raw]
  rw [he]
  exact Tuple.comp_perm_comp_sort_eq_comp_sort (f:=f) (σ:=σ)

theorem backward (hn : 2 ≤ n) (hd : 2 ≤ d) : From (@dst n d) src (2+sortCost n d) := by
  have h := From.self (@dst n d)
  have r : From (@dst n d) (fun x => payload x.l) 0 := From.wires fun i => (h.fst.get i).snd
  have e := r.trans ((CosetSort.sort_from n d hn hd).restrict (fun x : Live n d => payload x.l))
  rw [zero_add] at e
  exact (SparseLookup.from_eq e (fun x => sorted_payload x.l)).pair h.snd

theorem bill_le (hn : 2 ≤ n) (d : ℕ) : bill n d ≤ sortCost n d := by
  have h := Primitives.width_clog_lt n hn
  change StableRouting.count n < 2*n at h
  have hq : (StableRouting.network n).cost ≤ 2*n*(w n)^2 :=
    (Primitives.sorting_network (α:=ℕ) n hn).1
  have hw : Nat.clog 2 (n+1) ≤ w n+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have := cap n
    omega
  have h₁ := Nat.mul_le_mul (hq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show w n ≤ w n+1 by omega) 2))) (show
      5*((2*1+(2*(2*(4*w n+5)+(4*w n+5)+2)+(2*(4*Nat.clog 2 (n+1)+5)+(4*w d+5)+2)+2)+2)
          +(1+(w n+w n+(Nat.clog 2 (n+1)+w d)))*3) ≤ 500*(w d+w n+1) by omega)
  have h₂ : n ≤ n*(w d+w n+1)*(w n+1)^2 :=
    le_trans (Nat.le_mul_of_pos_right n (by omega : 0 < w d+w n+1))
      (Nat.le_mul_of_pos_right _ (by positivity))
  unfold bill LinearOccupationSort.sortBill sortCost
  nlinarith only [h,h₁,h₂,Nat.zero_le n]

theorem physical (hn : 2 ≤ n) (hd : 2 ≤ d) :
    PhysicalRouting.Reversible (@src n d) dst (1000 * sortCost n d) := by
  refine PhysicalRouting.realize (forward hn hd) (backward hn hd) _ ?_
  simp only [BitCircuit.width_product,BitCircuit.width_function,Fintype.card_fin]
  change 192*(bill n d+(2+sortCost n d))+(n*w d+n*(w n+w n))+
      (n*(w n+w n+w d)+n*(w n+w n)) ≤ _
  have h₁ := bill_le hn d
  have h₂ : n*(w d+w n+1) ≤ sortCost n d := by
    unfold sortCost
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left n (by decide))
  rw [mul_add,mul_add,mul_one] at h₂
  simp only [mul_add]
  omega

end FourierSchur.DecodeRoute

end
end

-- Hodge Permute Sort
section

/-! Lemma 5.2. Sort records carrying both a column and a row key, with
a payload containing the original position. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HodgePermuteSort
open Coset CosetCode BitCircuit RoutingCircuit RoutingRecord StableRouting
open Primitives (width_clog width_clog_lt sorting_network pad sorter_ordered)

variable {k l : ℕ} {X A B : Type} [Encoding A] [Encoding B] [LinearOrder B]
  [Inhabited B] {u : X → A}

def data (x : Fin k → B) (j : ℕ) :=
  if h : j < k then x ⟨j,h⟩ else default

omit [Encoding B] in
theorem sorted_entry (hk : 2 ≤ k) (x : Fin k → B)
    (σ : Coset.Perm k) (hσ : StrictMono (x ∘ σ)) (i : Fin k) :
    (network k).run (pad k (data x)) i.val = ↑(x (σ i)) := by
  have hi : Function.Injective x := by
    intro i j he
    have h : σ.symm i = σ.symm j := hσ.injective (by simp [he])
    exact σ.symm.injective h
  have e (j : Fin k) : data x j.val = x j := dif_pos j.isLt
  obtain ⟨τ,hτ⟩ := permutation (data x) hk (by simpa only [e] using hi)
  have ht : Monotone (x ∘ τ) := by
    intro l r h
    have hr := sorter_ordered (Nat.clog 2 k) (pad k (data x)) l.val r.val h
      (r.isLt.trans_le (width_clog k))
    change (network k).run _ _ ≤ (network k).run _ _ at hr
    rw [hτ,hτ,e,e,WithTop.coe_le_coe] at hr
    exact hr
  rw [hτ,e]
  exact congrArg (fun r : B => (r : WithTop (B)))
    (congrFun (Tuple.unique_monotone ht hσ.monotone) i)

def charge (k h b : ℕ) :=
  2*k*2 + (2*k*(w k)^2)*(5*(2*1+h+2+(1+b)*3))

theorem order (hk : 2 ≤ k) (hc : Compare B l)
    (x : X → Fin k → B) (hx : From u x 0)
    (σ : X → Coset.Perm k) (hσ : ∀ z, StrictMono (x z ∘ σ z)) :
    From u (fun z i => x z (σ z i)) (charge k l (width B)) := by
  let t := fun z => pad k (data (x z))
  have hp : From u (fun z => RoutingNetwork.take (count k) (t z)) (count k*2) := by
    apply From.tab
    intro i
    by_cases h : i.val < k
    · simp only [RoutingNetwork.take,t,pad,if_pos h,data,dif_pos h]
      exact ((hx.get ⟨i.val,h⟩).map (withTop_cost _)).weaken (by decide)
    · simp only [RoutingNetwork.take,t,pad,if_neg h]
      exact ⟨_,HasCost.const _ _,fun _ => rfl⟩
  have hj := top_compare hc
  have hc := (RoutingNetwork.both (network k) hj).1
  have hr := hp.trans ((hc.restrict t).fst)
  have he : count k*2 + (network k).cost*(5*(2*1+l+2+(1+width B)*3)) ≤
      charge k l (width B) :=
    Nat.add_le_add (Nat.mul_le_mul_right _ (width_clog_lt k hk).le)
      (Nat.mul_le_mul_right _ (sorting_network (α:=ℕ) k hk).1)
  refine (hr.weaken he).trans (t:=0) ?_
  apply From.wires
  intro i
  have h := (From.self (fun z => RoutingNetwork.take (count k) ((network k).run (t z)))).get
    ⟨i.val,i.isLt.trans_le (width_clog k)⟩
  have g := ((h.map (unpack_cost _)).map (asPair _ _)).snd
  apply SparseLookup.from_eq g
  intro z
  change (ofLex (unpack ((network k).run (pad k (data (x z))) i.val))).2 = _
  rw [sorted_entry hk _ _ (hσ z)]
  rfl

end FourierSchur.HodgePermuteSort

end
end

-- Query Scan Defs
section

/-! # Section 6.1. Paired lists in an arbitrary flagged stream -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryScan
open RoutingRecord Capacity Finset
variable {n w : ℕ}

abbrev Input (n w : ℕ) := Fin n → Word w × Bool
abbrev Mark (n : ℕ) := Index n × Bool × Index n × Index n × Bool

def pair (z : Input n w) (i : Fin n) : Fin n :=
  (univ.filter fun j => (z j).1 = (z i).1).min' ⟨i,by simp⟩

theorem pair_mem (z : Input n w) (i : Fin n) : (z (pair z i)).1 = (z i).1 :=
  (mem_filter.mp (min'_mem (univ.filter fun j => (z j).1 = (z i).1) ⟨i,by simp⟩)).2

theorem pair_le (z : Input n w) (i : Fin n) : pair z i ≤ i :=
  min'_le _ _ (by simp)

theorem pair_eq_iff (z : Input n w) (i j : Fin n) :
    pair z i = pair z j ↔ (z i).1 = (z j).1 := by
  constructor
  · intro h
    rw [← pair_mem z i,h,pair_mem]
  intro h
  simp only [pair,h]

def freq (z : Input n w) (i : Fin n) (b : Bool) :=
  #{j : Fin n | (z j).1 = (z i).1 ∧ (z j).2 = b}

def pos (z : Input n w) (i : Fin n) :=
  #{j : Fin n | j < i ∧ (z j).1 = (z i).1 ∧ (z j).2 = (z i).2}

def len (z : Input n w) (i : Fin n) := max (freq z i false) (freq z i true)

def anchor (z : Input n w) (i : Fin n) :=
  decide ((z i).2 = decide (freq z i false < freq z i true))

def marks (z : Input n w) (i : Fin n) : Mark n :=
  (idx n (pair z i).val, (z i).2, idx n (pos z i), idx n (len z i), anchor z i)

def bits (n : ℕ) := Nat.clog 2 (2*n+1)

def rate (n w : ℕ) := 10000000000*(w+Nat.clog 2 (2*n+1)+1)^3

end FourierSchur.QueryScan

end
end

-- Rect Wire Sort
section

/-! # D.3. Sorting the cell mask without performing division on data
The columns and rows are attached to the record at compile time. Sorting
first by the mask, then by column and row, produces the requested block order.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.RectWire
open BitCircuit RoutingCircuit RoutingRecord StableRouting
open Primitives (width_clog width_clog_lt sorting_network pad sorter_ordered)

variable {N d v : ℕ}

abbrev Row (d v : ℕ) := Bool ×ₗ Fin v ×ₗ Fin d

def sortBill (N : ℕ) := 1000*N*(Nat.clog 2 (N+1)+1)^3

theorem sorting_cost (hN : 2 ≤ N) (hd : d ≤ N) (hv : v ≤ N) :
    count N*2+(network N).cost*(5*(2*1+(2*1+
      (2*(4*Nat.clog 2 v+5)+(4*Nat.clog 2 d+5)+2)+2)+2+
      (1+(1+(Nat.clog 2 v+Nat.clog 2 d)))*3)) ≤ sortBill N := by
  let w := Nat.clog 2 (N+1)
  have hv' : Nat.clog 2 v ≤ w := Nat.clog_mono_right 2 (by omega)
  have hd' : Nat.clog 2 d ≤ w := Nat.clog_mono_right 2 (by omega)
  have hn : count N < 2*N := width_clog_lt N hN
  have hq : (network N).cost ≤ 2*N*(Nat.clog 2 N)^2 := (sorting_network (α:=ℕ) N hN).1
  have he := Nat.mul_le_mul (hq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show Nat.clog 2 N ≤ w+1 from (Nat.clog_mono_right 2 (Nat.le_succ N)).trans
      (Nat.le_succ w)) 2))) (show 5*(2*1+(2*1+
      (2*(4*Nat.clog 2 v+5)+(4*Nat.clog 2 d+5)+2)+2)+2+
      (1+(1+(Nat.clog 2 v+Nat.clog 2 d)))*3) ≤ 200*(w+1) by omega)
  have hu : N ≤ N*(w+1)^3 := Nat.le_mul_of_pos_right _ (by positivity)
  unfold sortBill
  dsimp [w] at hu he
  nlinarith only [hn,he,hu,Nat.zero_le N]

variable [NeZero d] [NeZero v]

def data (x : Fin N → Row d v) (j : ℕ) :=
  if h : j < N then x ⟨j,h⟩ else default

theorem sorted_entry (hk : 2 ≤ N) (x : Fin N → Row d v)
    (σ : Coset.Perm N) (hσ : StrictMono (x ∘ σ)) (i : Fin N) :
    (network N).run (pad N (data x)) i.val = ↑(x (σ i)) := by
  have hi : Function.Injective x := by
    intro i j he
    have h : σ.symm i = σ.symm j := hσ.injective (by simp [he])
    exact σ.symm.injective h
  have e (j : Fin N) : data x j.val = x j := dif_pos j.isLt
  obtain ⟨τ,hτ⟩ := permutation (data x) hk (by simpa only [e] using hi)
  have ht : Monotone (x ∘ τ) := by
    intro l r h
    have hr := sorter_ordered (Nat.clog 2 N) (pad N (data x)) l.val r.val h
      (r.isLt.trans_le (width_clog N))
    change (network N).run _ _ ≤ (network N).run _ _ at hr
    rw [hτ,hτ,e,e,WithTop.coe_le_coe] at hr
    exact hr
  rw [hτ,e]
  exact congrArg (fun r : Row d v => (r : WithTop (Row d v)))
    (congrFun (Tuple.unique_monotone ht hσ.monotone) i)

variable {X : Type}

theorem sort_rows (hN : 2 ≤ N) (hd : d ≤ N) (hv : v ≤ N)
    (x : X → Fin N → Row d v) (σ : X → Equiv.Perm (Fin N))
    (hσ : ∀ z, StrictMono (x z ∘ σ z)) :
    From x (fun z i => x z (σ z i)) (sortBill N) := by
  let t := fun z => pad N (data (x z))
  have hp : From x (fun z => RoutingNetwork.take (count N) (t z)) (count N*2) := by
    apply From.tab
    intro i
    by_cases h : i.val < N
    · simp only [RoutingNetwork.take,t,pad,if_pos h,data,dif_pos h]
      exact (((From.self x).get ⟨i.val,h⟩).map (withTop_cost _)).weaken (by decide)
    · simp only [RoutingNetwork.take,t,pad,if_neg h]
      exact ⟨_,HasCost.const _ _,fun _ => rfl⟩
  have hb : Compare Bool 1 := HasCost.binary (fun x y => decide (y < x))
  have hj := top_compare (lex_compare hb (lex_compare (fin_compare v) (fin_compare d)))
  have hc := (RoutingNetwork.both (network N) hj).1
  have hr := hp.trans ((hc.restrict t).fst)
  refine (hr.weaken (sorting_cost hN hd hv)).trans (t:=0) ?_
  apply From.wires
  intro i
  have h := (From.self (fun z => RoutingNetwork.take (count N) ((network N).run (t z)))).get
    ⟨i.val,i.isLt.trans_le (width_clog N)⟩
  have g := ((h.map (unpack_cost _)).map (asPair _ _)).snd
  apply SparseLookup.from_eq g
  intro z
  change (ofLex (unpack ((network N).run (pad N (data (x z))) i.val))).2 = _
  rw [sorted_entry hN _ _ (hσ z)]
  rfl

end FourierSchur.RectWire

end
end

-- Tensor Stable
section

/-! # Lemma 3.3. Stable row routing with the original row stream retained

Only the letter register travels with the stable sort. Recomputing the
permutation from the unchanged row register clears every sorting trace.
The inverse uses the sorted list of original positions directly. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.TensorStable
open RoutingCircuit BitCircuit NandCompiler
open CosetCode (sortCost w)
open CosetRoute (small route_on)

variable {l a : ℕ}

abbrev Pair (l a : ℕ) := (Fin l → Fin (a+1)) × (Fin l → Fin a)
def move (z : Pair l a) : Pair l a := (z.1,Coset.move (Coset.sorter z.1) z.2)
def undo (z : Pair l a) : Pair l a := (z.1,Coset.move (Coset.sorter z.1)⁻¹ z.2)

def cost (l a : ℕ) := 2000 * sortCost l (a+1)

theorem undo_move (z : Pair l a) : undo (move z) = z :=
  Prod.ext rfl (Coset.move_cancel _ _)

theorem move_undo (z : Pair l a) : move (undo z) = z := by
  have h := Coset.move_cancel (Coset.sorter z.1)⁻¹ z.2
  rw [inv_inv] at h
  exact Prod.ext rfl h

theorem move_letter (z : Pair l a) (i : Fin l) :
    (move z).2 i = z.2 (Tuple.sort z.1 i) := by
  simp only [move,Coset.move,Coset.sorter,inv_inv,Function.comp_apply]

theorem stable (z : Pair l a) (i j : Fin l) (hij : i < j) :
    z.1 (Tuple.sort z.1 i) < z.1 (Tuple.sort z.1 j) ∨
      z.1 (Tuple.sort z.1 i) = z.1 (Tuple.sort z.1 j) ∧ Tuple.sort z.1 i < Tuple.sort z.1 j := by
  rcases (Tuple.monotone_sort z.1 hij.le).eq_or_lt with he|hle
  · exact Or.inr ⟨he,(Tuple.eq_sort_iff.mp (rfl : Tuple.sort z.1 = _)).2 i j hij he⟩
  · exact Or.inl hle

theorem positions (hl : 2 ≤ l) (ha : 1 ≤ a) :
    From (fun z : Pair l a => z) (fun z => small (Coset.sorter z.1)⁻¹)
      (2+sortCost l (a+1)) := by
  have h := (From.self (fun z : Pair l a => z)).fst
  have k := (CosetSort.sort_pair l (a+1) hl (by omega)).snd
  have e := h.trans (k.restrict (fun z : Pair l a => z.1))
  rw [Nat.zero_add] at e
  simp only [Coset.sorter,inv_inv]
  exact e

theorem route (hl : 2 ≤ l) (ha : 1 ≤ a)
    {g : Pair l a → Coset.Perm l} {s : ℕ}
    (h : From (fun z : Pair l a => z) (fun z => small (g z)) s) :
    From (fun z => z) (fun z => (z.1,Coset.move (g z) z.2)) (s+sortCost l (a+1)) := by
  let _ : NeZero a := ⟨by omega⟩
  have hw : w a ≤ w (a+1) + w l :=
    (Nat.clog_mono_right 2 (Nat.le_succ _)).trans (Nat.le_add_right _ _)
  have j := From.self (fun z : Pair l a => z)
  have k := From.self (fun z : Pair l a => (small (g z),z.2))
  have r := (h.pair j.snd).trans (route_on hl hw g (fun z => z.2) k.fst k.snd)
  exact (j.fst.pair r).weaken (by omega)

theorem build (hl : 2 ≤ l) (ha : 1 ≤ a) :
    From (fun z : Pair l a => z) move (4+3*sortCost l (a+1)) := by
  let p (z : Pair l a) := (Coset.sorter z.1)⁻¹
  have h := CosetRoute.inverse (a+1) hl p (From.self (fun z => small (p z)))
  have h' := (positions hl ha).trans h
  simp only [p,inv_inv] at h'
  exact (route hl ha (g:=fun z => Coset.sorter z.1) h').weaken (by omega)

theorem recover (hl : 2 ≤ l) (ha : 1 ≤ a) :
    From (@move l a) (fun z => z) (2+2*sortCost l (a+1)) := by
  have h : From (fun z : Pair l a => z) undo (2+sortCost l (a+1)+sortCost l (a+1)) :=
    route hl ha (g:=fun z => (Coset.sorter z.1)⁻¹) (positions hl ha)
  have h' := h.restrict move
  simp only [undo_move] at h'
  exact h'.weaken (by omega)

theorem bill (hl : 2 ≤ l) (a : ℕ) :
    192*((4+3*sortCost l (a+1))+(2+2*sortCost l (a+1)))+
       3*(width (Pair l a)+width (Pair l a)) ≤ cost l a := by
  simp only [Pair,width_product,width_function,Fintype.card_fin]
  change 192*((4+3*sortCost l (a+1))+(2+2*sortCost l (a+1)))+
    3*(l*w (a+1)+l*w a+(l*w (a+1)+l*w a)) ≤ _
  have h : l*(w (a+1)+w l+1) ≤ sortCost l (a+1) := by
    unfold sortCost
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))
  have h' : l*w a ≤ l*w (a+1) :=
    Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (Nat.le_succ _))
  rw [mul_add,mul_add,mul_one] at h
  unfold cost
  omega

theorem trivial_case (h : l ≤ 1 ∨ a = 0) (z : Pair l a) : move z = z := by
  refine Prod.ext rfl (funext fun i => ?_)
  rw [move_letter]
  rcases h with hl | ha
  · exact congrArg z.2 (Fin.ext (by omega))
  · exact False.elim (by have := (z.2 i).isLt; omega)

theorem forward (l a : ℕ) :
    Reach (fun z : Pair l a => ket (code z)) (fun z => ket (code (move z))) (cost l a) := by
  by_cases h : l ≤ 1 ∨ a = 0
  · simp only [trivial_case h]
    exact (Reach.refl _).mono (Nat.zero_le _)
  have hl : 2 ≤ l := by omega
  have ha : 1 ≤ a := by omega
  exact (Reach.of_from (build hl ha) (recover hl ha)).mono (bill hl a)

theorem backward (l a : ℕ) :
    Reach (fun z : Pair l a => ket (code (move z))) (fun z => ket (code z)) (cost l a) :=
  (forward l a).symm

theorem inverse (l a : ℕ) :
    Reach (fun z : Pair l a => ket (code z)) (fun z => ket (code (undo z))) (cost l a) := by
  simpa only [move_undo] using (backward l a).reindex undo

/-- No normalization or injectivity of the list of words is required. -/
theorem coherent (l a : ℕ) :
    ∃ t, t ≤ cost l a ∧ ∃ c : Model.Circuit (width (Pair l a)+t), c.length ≤ cost l a ∧
      ∀ (I : Type) [Fintype I] (z : I → Pair l a) (α : I → ℂ),
      let s := Model.clean _ t (∑ i, α i • ket (code (z i)))
      let w := Model.clean _ t (∑ i, α i • ket (code (move (z i))))
      Model.run c s = w ∧ Model.run (Model.dagger c) w = s := by
  obtain ⟨t,ht,c,hc,h⟩ := (forward l a).extract
  refine ⟨t,ht,c,hc,?_⟩
  intro I _ z α s w
  have he : Model.run c s = w := by simp only [s,w,map_sum,map_smul,h]
  exact ⟨he,by rw [← he,Model.run_dagger,LinearIsometryEquiv.symm_apply_apply]⟩

theorem cost_le (hl : l ≤ a^2) : cost l a ≤ 24000000000*l*(w a+1)^3 := by
  have h : w l ≤ 2 * w a := by
    apply Nat.clog_le_of_le_pow
    rw [mul_comm,pow_mul]
    exact hl.trans (Nat.pow_le_pow_left (CosetCode.cap a) _)
  have h' : w (a+1) ≤ w a+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have := CosetCode.cap a
    have : 0 < 2^(w a) := by positivity
    omega
  calc
    _ = 2000000000*l*(w (a+1)+w l+1)*(w l+1)^2 := by unfold cost sortCost; ring
    _ ≤ 2000000000*l*(3*(w a+1))*(2*(w a+1))^2 := by gcongr <;> omega
    _ = _ := by ring

end FourierSchur.TensorStable

end
end

-- Tensor Call Key
section

/-! # Section 8. The shape, original standard tableau, and row-reading label -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorCall
open Tableaux
open LabelConversion (Packed)
open scoped Classical

variable {l a : ℕ}

abbrev Key (l : ℕ) := Σ k : Fin (l+1), Σ s : Shape k.val, SYT s
abbrev Header (l : ℕ) :=
  Fin (l+1) × Packed l (Fin l × Fin l) × Packed l (Fin l × Fin l)

def key (x : SchurTrim.Label l a) : Key l := ⟨x.1,x.2.1,x.2.2.2⟩

def rowLabel (x : SchurTrim.Label l a) : SchurTrim.Label l a :=
  ⟨x.1,x.2.1,x.2.2.1,Bypass.rowTableau x.2.1⟩

theorem fits (r : Key l) : r.1.val ≤ l := Nat.le_of_lt_succ r.1.isLt

def major [NeZero l] (r : Key l) (i : Fin l) : Fin l × Fin l :=
  if h : i.val < r.1.val then
    SchurTrim.keep (fits r) (SchurCode.rowMajor r.2.1 ⟨i,h⟩).val
  else (0,0)

def positions [NeZero l] (r : Key l) (i : Fin l) : Fin l × Fin l :=
  if h : i.val < r.1.val then
    SchurTrim.keep (fits r) (r.2.2.val.symm ⟨i,h⟩).val
  else (0,0)

def header [NeZero l] (r : Key l) : Header l := (r.1,⟨major r⟩,⟨positions r⟩)

def rows (ha : 2 ≤ a) (r : Key l) (i : Fin l) : Fin a :=
  if h : i.val < r.1.val then
    let j := row (SchurCode.rowMajor r.2.1 ⟨i,h⟩)
    if hj : j.val < a then ⟨j,hj⟩ else ⟨0,by omega⟩
  else ⟨0,by omega⟩

def word (ha : 2 ≤ a) (r : Key l) (x : Word r.1.val a) :=
  SchurFront.zeroWord ha r.1 x

def block (x : SchurFront.VariableInput l a) (r : Key l) : Word r.1.val a → ℂ :=
  Bypass.encode (x.val r.1) r.2.2

def encoded [NeZero l] (ha : 2 ≤ a) (x : SchurFront.VariableInput l a) :=
  ∑ r : Key l, ∑ y : Word r.1.val a, block x r y •
    NandCompiler.ket (NandCompiler.join (BitCircuit.code (header r))
      (SchurFront.variableWord ha r.1 y))

end FourierSchur.TensorCall

end
end

-- Shuffle Control
section

/-! # Lemma 4.4. Retain the sorted input on its original wires -/
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open FourierSchur.Model FourierSchur.Coset FourierSchur.CosetCode
open FourierSchur.BitCircuit FourierSchur.NandCompiler FourierSchur.ShuffleCopy
open FourierSchur.ShuffleWire FourierSchur.ShuffleRow FourierSchur.Control
open FourierSchur.GridFlagAux (turn pack_turn pack_zero)
open FourierSchur.ShuffleLift (slot slot_ket slot_run slot_block)
namespace FourierSchur.ShuffleControl

variable {k d u r a b : ℕ}

theorem replicate (z : Bits a → Bits b) (hz : Window (fun _ : Unit => z))
    (h₀ : z (zeros a) = zeros b) :
    ∃ c : Circuit (a+b), c.length ≤ a ∧
      ∀ x, run c (ket (join x (zeros b))) = ket (join x (z x)) := by
  obtain ⟨p,hp⟩ := hz
  obtain ⟨c,hc,h⟩ := (Bennett.physical_library (a+b)).copy
    (left a b) (right a b ∘ p) ((right_inj a b).comp p.injective)
    (fun i j => separate _ _ i (p j))
  refine ⟨c,hc,fun x => ?_⟩
  obtain ⟨y,hy,hy',hf⟩ := h (join x (zeros b))
  rw [hy]
  apply congrArg ket
  apply bits_ext
  · intro i
    rw [hf _ (fun j => (separate a b i (p j)).symm),join_left,join_left]
  intro j
  rw [join_right]
  by_cases hj : j ∈ Set.range p
  · obtain ⟨i,rfl⟩ := hj
    have he := hy' i
    simp only [Function.comp_apply,join_right,join_left,zeros,Bool.false_xor] at he
    exact he.trans ((hp ()).1 x i).symm
  · rw [hf _ (fun l h => hj ⟨l,right_inj a b h⟩),join_right]
    exact (congrFun h₀ j).symm.trans ((hp ()).2 x j hj).symm

abbrev body (k d u r : ℕ) := base k d u + r
abbrev wires (k d u r : ℕ) := n k d + body k d u r

def padded (k u r : ℕ) (x : Bits a) :=
  join (join (join x (zeros (m k))) (zeros u)) (zeros r)

theorem padded_zero (k u r a : ℕ) : padded k u r (zeros a) = zeros _ := by
  have h (x y : ℕ) : join (zeros x) (zeros y) = zeros (x+y) := pack_zero (flat x y)
  rw [padded,h,h,h]

theorem padded_window (k u r a : ℕ) : Window (fun _ : Unit => padded (a := a) k u r) :=
  (((identity Unit a).back (fun _ => zeros (m k))).back (fun _ => zeros u)).back
    (fun _ => zeros r)

def payload (u r : ℕ) (x : Letters k d) : Bits (body k d u r) :=
  padded k u r (code x)

def blank (u r : ℕ) (μ : Contents k d) : Space (wires k d u r) :=
  ket (join (code μ.val) (zeros (body k d u r)))

def uniformRow (u r : ℕ) (μ : Contents k d) : Space (body k d u r) :=
  amp (Orbit μ) • ∑ x : Orbit μ, ket (payload u r x.val)

def saved (u r : ℕ) (μ : Contents k d) : Space (wires k d u r) :=
  amp (Orbit μ) • ∑ x : Orbit μ, ket (join (code μ.val) (payload u r x.val))

theorem initial_basis (u r : ℕ) (μ : Contents k d) :
    clean _ r (initial u (EuclideanSpace.single μ 1)) = ket (payload u r μ.val) := by
  simp only [initial,EuclideanSpace.single,PiLp.single_apply,ite_smul,one_smul,zero_smul]
  simp [clean_ket,payload,padded,inCode]

theorem result_expansion (u r : ℕ) (ψ : Row k d) :
    clean _ r (result u ψ) = ∑ μ, ψ μ • uniformRow u r μ := by
  unfold result
  rw [← Fintype.sum_fiberwise sort]
  simp only [uniformRow,map_sum,map_smul,clean_ket,Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun x _ => ?_
  rw [symmetric_apply,x.property,mul_comm]
  rfl

theorem result_basis (u r : ℕ) (μ : Contents k d) :
    clean _ r (result u (EuclideanSpace.single μ 1)) = uniformRow u r μ := by
  rw [result_expansion]
  simp [EuclideanSpace.single,PiLp.single_apply,ite_smul]

def turnBody (k d u r : ℕ) := turn (flat (n k d) (body k d u r))

theorem saved_slot (u r : ℕ) (μ : Contents k d) :
    saved u r μ = slot (turnBody k d u r) (code μ.val) (uniformRow u r μ) := by
  simp only [saved,uniformRow,turnBody,map_smul,map_sum,slot_ket,pack_turn]
  rfl

def Plain (c : Circuit (body k d u r)) (δ : ℝ) : Prop :=
  ∀ ψ : Row k d, Error c (clean _ r (initial u ψ)) (clean _ r (result u ψ)) (δ * ‖ψ‖)

def Retained (c : Circuit (wires k d u r)) (δ : ℝ) : Prop :=
  ∀ ψ : Row k d, Error c (∑ μ, ψ μ • blank u r μ) (∑ μ, ψ μ • saved u r μ) (δ * ‖ψ‖)

/-- Exact error energy with a retained control, including all work wires. -/
theorem energy {I : Type} [Fintype I] {N : ℕ} (e : Layout N b a)
    (f : I → Bits a) (hf : Function.Injective f) (c : Circuit b)
    (s t : I → Space b) (α : I → ℂ) :
    ‖run (place e c) (∑ i, α i • slot e (f i) (s i)) -
      ∑ i, α i • slot e (f i) (t i)‖^2 =
    ∑ i, ‖run c (s i) - t i‖^2 * ‖α i‖^2 := by
  let v := fun i => α i • slot e (f i) (run c (s i) - t i)
  have hv : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℂ = 0 := by
    intro i j hij
    rw [← (split e).inner_map_map,PiLp.inner_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    simp only [v,map_smul,PiLp.smul_apply,slot_block]
    by_cases hl : l = f i
    · simp [hl,hf.ne hij]
    · simp [hl]
  simp only [map_sum,map_smul,slot_run,← Finset.sum_sub_distrib,← smul_sub,← map_sub]
  change ‖∑ i, v i‖^2 = _
  rw [UniformDigit.pythagoras _ hv]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold v
  rw [norm_smul,LinearIsometry.norm_map,mul_pow,mul_comm]

theorem retain {δ : ℝ} (hδ : 0 ≤ δ) (c : Circuit (body k d u r)) (hc : Plain c δ) :
    ∃ C : Circuit (wires k d u r), C.length ≤ c.length + n k d ∧ Retained C δ := by
  let e := turnBody k d u r
  let f := fun μ : Contents k d => code μ.val
  have hf : Function.Injective f := Encoding.inj.comp Subtype.val_injective
  let s := fun μ : Contents k d => ket (payload u r μ.val)
  have he (μ : Contents k d) : ‖run c (s μ) - uniformRow u r μ‖ ≤ δ := by
    have h := hc (EuclideanSpace.single μ 1)
    rw [initial_basis,result_basis] at h
    simpa only [EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one,Error,s] using h
  obtain ⟨a,ha,h⟩ := replicate (padded k u r) (padded_window k u r (n k d))
    (padded_zero k u r (n k d))
  refine ⟨a ++ place e c,?_,fun ψ => ?_⟩
  · rw [List.length_append,place_length]
    omega
  have h' (μ : Contents k d) : run a (blank u r μ) = slot e (f μ) (s μ) := by
    rw [blank,h]
    unfold s e turnBody
    rw [slot_ket,pack_turn]
    rfl
  unfold Error
  rw [run_append]
  simp only [map_sum,map_smul,h',saved_slot]
  have hh := energy e f hf c s (uniformRow u r) (fun μ => ψ μ)
  simp only [map_sum,map_smul] at hh
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mp
  refine le_trans (le_of_eq hh) ?_
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (he i) _) (sq_nonneg _)

end FourierSchur.ShuffleControl

end
end

-- Shuffle Sorted
section

/-! # Lemma 4.4. Recover the missing control by coherent sorting -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Model FourierSchur.Coset FourierSchur.CosetCode
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.NandCompiler
open FourierSchur.ShuffleCopy FourierSchur.ShuffleRow
namespace FourierSchur.ShuffleSorted

variable {A B X : Type} [Encoding A] [Encoding B] {s t : ℕ}

theorem prepend {f : X → A} {g : X → B} (h : From f g s)
    (p : Wires (width A) t) (z : X → Bits t) (hz : ∀ x, z x ∘ p = code (f x)) :
    ∃ u, u ≤ 16*s ∧ ∃ c : Circuit (width B+t+u), c.length ≤ 192*s+width B ∧
      ∀ x, run c (ket (join (join (zeros (width B)) (z x)) (zeros u))) =
        ket (join (join (code (g x)) (z x)) (zeros u)) := by
  obtain ⟨r,⟨k,hk,d,hd⟩,e⟩ := h
  obtain ⟨u,hu,q,hq⟩ := FanInTwo.lower (pull p d)
  let a := left (width B+t) u ∘ right (width B) t
  let b := left (width B+t) u ∘ left (width B) t
  let l := right (width B+t) u
  have hab : Apart b a := fun i j => (left_inj _ _).ne (separate _ _ i j)
  have hal : Apart a l := fun i j => separate _ _ _ j
  have hbl : Apart b l := fun i j => separate _ _ _ j
  obtain ⟨c,hc,hc'⟩ := Bennett.compile_at q a b l ((left_inj _ _).comp (left_inj _ _))
    (right_inj _ _) hab.symm hal hbl
  refine ⟨u,by omega,c,by omega,fun x => ?_⟩
  let y := join (join (zeros (width B)) (z x)) (zeros u)
  have hy : ZeroOn l y := fun i => join_right _ _ i
  obtain ⟨v,hv,hv',hf⟩ := hc' y hy
  change run c (ket y) = _
  rw [hv]
  apply congrArg ket
  have ha : y ∘ a = z x := by
    funext i
    simp only [a,y,Function.comp_apply,join_left,join_right]
  have hb : y ∘ b = zeros (width B) := by
    funext i
    simp only [b,y,Function.comp_apply,join_left]
  have hq' : q.eval (y ∘ a) = code (g x) := by
    rw [ha,hq,pull_eval,hz,hd,e]
  apply bits_ext
  · intro i
    rw [join_left]
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin (width B) ⊕ Fin t ≃ Fin (width B+t)).surjective i
    cases j with
    | inl j =>
      change v (b j) = join _ _ (left _ _ j)
      rw [hv',join_left,hq',show y (b j) = false from congrFun hb j,Bool.false_xor]
    | inr j =>
      change v (a j) = join _ _ (right _ _ j)
      rw [hf _ (hab · j),join_right]
      exact congrFun ha j
  · intro i
    rw [join_right]
    exact hf.zero hbl.symm hy i

def sortNodes (k d : ℕ) := if k ≤ 1 then 0 else 2+sortCost k d

theorem sorting (k d : ℕ) (hd : 2 ≤ d) :
    From (fun x : Letters k d => x) (fun x => (sort x).val) (sortNodes k d) := by
  unfold sortNodes
  split
  · rename_i hk
    exact ⟨_,HasCost.id _,fun x => (sort_small hk x).symm⟩
  · exact CosetSort.sort_from _ _ (by omega) hd

def rowBits (u r : ℕ) {k d : ℕ} (x : Letters k d) := join (inCode u x) (zeros r)

theorem recover (k d u r : ℕ) (hd : 2 ≤ d) :
    ∃ t, t ≤ 16*sortNodes k d ∧ ∃ c : Circuit (n k d+(base k d u+r)+t),
      c.length ≤ 192*sortNodes k d+n k d ∧
      ∀ (μ : Contents k d) (x : Orbit μ),
        run c (ket (join (join (zeros (n k d)) (rowBits u r x.val)) (zeros t))) =
          ket (join (join (code μ.val) (rowBits u r x.val)) (zeros t)) := by
  let p : Wires (n k d) (base k d u+r) := left _ r ∘ left _ u ∘ left _ (m k)
  have hp (x : Letters k d) : rowBits u r x ∘ p = code x := by
    funext i
    simp only [p,rowBits,inCode,Function.comp_apply,join_left]
  obtain ⟨t,ht,c,hc,h⟩ := prepend (sorting k d hd) p (rowBits u r) hp
  refine ⟨t,ht,c,hc,fun μ x => ?_⟩
  simpa only [x.property] using h x.val

end FourierSchur.ShuffleSorted

end
end

-- Shuffle Orders Circuit
section

/-! # Lemma 4.4. A uniform padded permutation next to every input content -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Model FourierSchur.Coset FourierSchur.CosetCode
open FourierSchur.BitCircuit FourierSchur.NandCompiler FourierSchur.ShuffleCopy
open FourierSchur.ShuffleWire FourierSchur.ShuffleOrder FourierSchur.ShuffleRow
namespace FourierSchur.ShuffleOrdersCircuit

variable {k d u t a : ℕ}

def label (k : ℕ) : Fisher.Labels (w k) := ⟨start k,boundaries k⟩

theorem append_join {r s : ℕ} (x : Bits r) (y : Bits s) :
    Fin.append x y = join x y := by
  apply bits_ext
  · intro i
    rw [join_left]
    exact Fin.append_left _ _ _
  · intro i
    rw [join_right]
    exact Fin.append_right _ _ _

theorem basis_window (k t a : ℕ) :
    Window (fun _ : Unit => Fisher.basisBits t a (start k)) := by
  unfold Fisher.basisBits
  simp only [append_join]
  exact (((identity Unit (m k)).front (fun _ => code (start k))).back
    (fun _ => zeros (width (Fisher.Bundle (w k) t)))).back (fun _ => zeros a)

def frame (u : ℕ) (μ : Contents k d) (x : Bits (m k)) :=
  join (join (code μ.val) x) (zeros u)

theorem frame_window (k d u : ℕ) : Window (frame (k := k) (d := d) u) :=
  ((identity (Contents k d) (m k)).front (fun μ => code μ.val)).back (fun _ => zeros u)

theorem frame_inj (k d u : ℕ) :
    Function.Injective (fun μ : Contents k d => frame u μ (zeros (m k))) :=
  (in_inj k d u).comp Subtype.val_injective

theorem target_eq (hk : 0 < k) (t a : ℕ) :
    Fisher.target t a (label k) =
      amp (Perm k) • ∑ g : Perm k, ket (Fisher.basisBits t a (start k) (code (images g))) :=
  split_sum hk (fun v => ket (Fisher.basisBits t a (start k) (code v)))

theorem place_orders (hk : 0 < k) (d u : ℕ) {ε : ℝ}
    (c : Circuit (Fisher.wires (w k) t a))
    (hc : Error c (Fisher.source t a (label k)) (Fisher.target t a (label k)) ε) :
    ∃ C : Circuit (base k d u + Fisher.wires (w k) t a),
      C.length ≤ c.length + 2*Fisher.wires (w k) t a ∧ ∀ ψ : Row k d,
      Error C (clean _ _ (initial u ψ)) (clean _ _ (mixed u ψ)) (ε * ‖ψ‖) := by
  rw [target_eq hk] at hc
  obtain ⟨C,hC,h⟩ := ShuffleStage.compile _ _ (frame_window k d u) (frame_inj k d u)
    (basis_window k t a) (fun g : Perm k => code (images g)) (amp (Perm k)) ε c hc
  refine ⟨C,hC,fun ψ => ?_⟩
  simp only [initial,mixed,map_sum,map_smul,clean_ket]
  exact h (fun μ => ψ μ)

theorem compose_orders (hk : 0 < k) {ε η : ℝ}
    (c : Circuit (Fisher.wires (w k) t a))
    (hc : Error c (Fisher.source t a (label k)) (Fisher.target t a (label k)) ε)
    (j : Circuit (base k d u)) (hj : Emits j η) :
    ∃ C : Circuit (base k d u + Fisher.wires (w k) t a),
      C.length ≤ j.length + c.length + 2*Fisher.wires (w k) t a ∧ ∀ ψ : Row k d,
      Error C (clean _ _ (initial u ψ)) (clean _ _ (result u ψ)) ((ε+η) * ‖ψ‖) := by
  obtain ⟨C,hC,h⟩ := place_orders hk d u c hc
  refine ⟨C ++ inject _ (dagger j),?_,fun ψ => ?_⟩
  · rw [List.length_append,ShuffleCopy.length,dagger_cost]
    omega
  rw [add_mul]
  exact (h ψ).trans ((erase hj ψ).lift _)

end FourierSchur.ShuffleOrdersCircuit

end
end

-- Small Probability Base
section

/-! # A.7. Computing a branching probability in fixed precision

For a target corner i, the jth removable corner is paired with the
jth addable corner if j < i and the next addable corner otherwise.
Interlacing will put every resulting ratio in the unit interval.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1536
noncomputable section
namespace FourierSchur.SmallProbability
open Finset Tableaux SmallFourier SmallCorner SmallCornersBits
open scoped Classical
variable {k p : ℕ}

abbrev Word (p : ℕ) := BitVec (p+1)

def prob (s : Shape k) (i : Fin (cap k)) : ℝ :=
  if h : i ∈ Set.range (up s) then probability s h.choose.val else 0

theorem prob_up (s : Shape k) (u : Up s) : prob s (up s u) = probability s u.val := by
  have h : up s u ∈ Set.range (up s) := ⟨u,rfl⟩
  rw [prob,dif_pos h,(up s).injective h.choose_spec]

theorem prob_else (s : Shape k) (i : Fin (cap k)) (h : i ∉ Set.range (up s)) :
    prob s i = 0 := by
  rw [prob,dif_neg h]

def rate (k p : ℕ) := 100000000*(Nat.clog 2 (k+1)+p+1)^6

def width (k : ℕ) := Nat.clog 2 (k+1)+3

def delta (a b : Item k) : BitVec (width k) :=
  BitVec.ofInt _ (value a - value b)

def quotient (p : ℕ) (a b c : Item k) : Word p :=
  (ElementaryRatio.division p (delta a b,delta a c)).2.setWidth (p+1)

def unit (p : ℕ) : Word p := BitVec.ofNat _ (2^p)

def mul (p : ℕ) (a b : Word p) : Word p :=
  BitVec.ofNat _ (a.toNat*b.toNat / 2^p)

def skip (i j : Fin (cap k)) : Fin (cap k) :=
  if j < i then j else if h : j.val+1 < cap k then ⟨j.val+1,h⟩ else j

def term (p : ℕ) (z : Data k) (i j : Fin (cap k)) : Word p :=
  if (z.2 j).1 then quotient p (z.1 i) (z.2 j) (z.1 (skip i j)) else unit p

def fold {A : Type} (p : ℕ) (f : A → Word p) : List A → Word p
  | [] => unit p
  | j :: js => mul p (f j) (fold p f js)

def out (k p : ℕ) (z : Data k) (i : Fin (cap k)) : Word p :=
  if (z.1 i).1 then fold p (term p z i) univ.toList else 0

theorem invalid (s : Shape k) (p : ℕ) (i : Fin (cap k)) (h : i ∉ Set.range (up s)) :
    out k p (book s) i = 0 := by
  rw [out,if_neg (mt (up_valid s i).mp h)]

theorem total (s : Shape k) : ∑ i, prob s i = 1 := by
  rw [← SmallFourier.total s]
  refine (Fintype.sum_of_injective (up s) (up s).injective
    (fun i => probability s i.val) (prob s) (fun i hi => prob_else s i hi) ?_).symm
  exact fun i => (prob_up s i).symm

theorem nonneg (s : Shape k) (i : Fin (cap k)) : 0 ≤ prob s i := by
  by_cases h : i ∈ Set.range (up s)
  · obtain ⟨j,rfl⟩ := h
    rw [prob_up]
    exact probability_nonneg _ _
  · rw [prob_else s i h]

end FourierSchur.SmallProbability

end
end

-- Tensor Rows DAG
section

/-! Section 8. Boolean DAGs for the two predecessor joins, the parallel
differences and the shared prefix scan used in occupation conversion. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorRows
open BitCircuit RoutingCircuit RoutingRecord LabelConversion

variable {l m w : ℕ} {X : Type}

def entries (w : ℕ) (x : Stream l m) : Tape l w := fun i => num w (x i).val
def totals (w : ℕ) (x : Stream l m) : Fin m → BitVec w :=
  fun j => BitVec.ofNat w (freq x j)

theorem update_circuit (w l m : ℕ) :
    From (entries (l:=l) (m:=m) w) (updates w) ((l+1)*2) := by
  apply From.tab
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [updates,Fin.cons_zero]
    exact fixed _ _
  | succ i =>
    simp only [updates,Fin.cons_succ]
    exact (((From.self _).get i).pair (fixed _ _)).weaken (by omega)

theorem last_circuit (x : X → Stream l m) (hx : ∀ i, Monotone (x i)) (hm : m < 2^w) :
    From (fun i => entries w (x i)) (fun i => ends w (x i))
      ((l+1)*2 + 2 + joinNodes w w (l+1) m) := by
  have h := (((update_circuit w l m).restrict x).pair (fixed _ (ask w m))).trans
    (lookup_cost (fun i => updates w (x i)) (fun _ => ask w m))
  simpa only [collect (hx _) hm] using h

def diffCost (w : ℕ) := 4+16*(w+1)^3+8*(w+1)^2

theorem difference_circuit (m : ℕ) (hl : l < 2^w) :
    From (ends (l:=l) (m:=m) w) (totals w) (m*diffCost w) := by
  apply From.tab
  intro i
  let src := ends (l:=l) (m:=m) w
  have hi : From src (fun x => num w (cut x i.val)) 2 := by
    by_cases e : i.val = 0
    · simp only [e,cut_zero]
      exact fixed _ _
    let j : Fin m := ⟨i.val-1,by omega⟩
    have he : j.val+1 = i.val := Nat.sub_add_cancel (by omega)
    have h := (From.self src).get j
    simp only [src,ends,he] at h
    exact h.weaken (by decide)
  have hu := ((From.self src).get i).map (Fisher.bits_cost _)
  have hv := hi.map (Fisher.bits_cost _)
  have h := (hu.pair hv).map (ElementaryBits.subtract w)
  have he (x : Stream l m) :
      BitVec.ofFin (src x i) - BitVec.ofFin (num w (cut x i.val)) = totals w x i := by
    change BitVec.ofNat w (cut x (i.val+1)) - BitVec.ofNat w (cut x i.val) = _
    rw [← cut_add x i,BitVec.ofNat_sub_ofNat_of_le _ _ ((cut_le x _).trans_lt hl)
      (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    rfl
  simp only [he] at h
  exact h.weaken (by unfold diffCost; omega)

theorem scan_circuit (l m w : ℕ) :
    From (totals (l:=l) (m:=m) w) (starts w) (2+m*(6*w+2)) := by
  let src := totals (l:=l) (m:=m) w
  let f := fun (x : Stream l m) (j : ℕ) => num w (cut x j)
  apply PrefixCircuit.scan (n:=m) (a:=src) (t:=6*w+2) f
  · simp only [f,cut_zero]; exact fixed _ _
  intro i hi
  let j : Fin m := ⟨i,hi⟩
  have h := From.self (fun x : Stream l m => (src x,f x i))
  have hg := (h.snd.pair ((h.fst.get j).map (Fisher.word_cost w))).map (plus_cost w)
  have he (x : Stream l m) :
      plus (f x i,(src x j).toFin) = f x (i+1) := by
    change (BitVec.ofNat w (cut x j.val) + BitVec.ofNat w (freq x j)).toFin =
      (BitVec.ofNat w (cut x (j.val+1))).toFin
    rw [← BitVec.ofNat_add,cut_add]
  simp only [he] at hg
  exact hg.weaken (by omega)

theorem restore_circuit (x : X → Stream l m) (hx : ∀ i, Monotone (x i))
    (hl : l < 2^w) (p : Tape (m+1) w) :
    From (fun i => totals w (x i)) (fun i => p ∘ x i)
      ((2+m*(6*w+2)) + ((m+1)*2+2+joinNodes w w (m+1) l)) := by
  refine ((scan_circuit l m w).restrict x).trans ?_
  have hb : From (fun i => starts w (x i)) (fun i => boundaries w p (x i)) ((m+1)*2) := by
    apply From.tab
    intro j
    exact (((From.self _).get j).pair (fixed _ _)).weaken (by omega)
  have h := (hb.pair (fixed _ (ask w l))).trans
    (lookup_cost (fun i => boundaries w p (x i)) (fun _ => ask w l))
  simpa only [expand (hx _) hl] using h

end FourierSchur.TensorRows

end
end

-- Tensor Rows Entry
section

/-! Section 8. Encoding a pair (row,letter) into a single address.
A distinct sentinel represents all positions after the retained length. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorRows
open LabelConversion BitCircuit RoutingCircuit RoutingRecord Finset

variable {l a w : ℕ} {A X : Type} [Encoding A]

def address (y : Source l a) : Stream l (a*a) := fun i =>
  if i.val < y.1.val then (slot (y.2.1 i) (y.2.2 i)).castSucc else Fin.last (a*a)

theorem address_mono {y : Source l a} (hy : Valid y) : Monotone (address y) := by
  intro i j h
  by_cases e : j.val < y.1.val
  · rw [address,address,if_pos e,if_pos ((show i.val ≤ j.val from h).trans_lt e)]
    exact Fin.castSucc_le_castSucc_iff.mpr (hy.2 i j h e)
  · rw [show address y j = Fin.last (a*a) by rw [address,if_neg e]]
    exact Fin.le_last _

theorem address_freq (y : Source l a) (r j : Fin a) :
    freq (address y) (slot r j) = count y j r := by
  rw [freq,count]
  congr 1
  ext i
  rw [mem_filter,mem_filter]
  by_cases he : i.val < y.1.val
  · simp [address,he,slot]
  · have hn : Fin.last (a*a) ≠ (slot r j).castSucc := (Fin.castSucc_lt_last _).ne'
    simp [address,he,hn]

def payload (ha : 2 ≤ a) (u : Fin a × Fin a → Fin a) (j : Fin (a*a+1)) : Fin a :=
  if h : j.val < a*a then u (coord ⟨j.val,h⟩) else ⟨0,by omega⟩

theorem read_payload (ha : 2 ≤ a) {y : Source l a} (hy : Valid y)
    (u : Fin a × Fin a → Fin a) (hu : u (⟨0,by omega⟩,⟨0,by omega⟩) = ⟨0,by omega⟩) (i : Fin l) :
    payload ha u (address y i) = u (y.2.1 i,y.2.2 i) := by
  by_cases he : i.val < y.1.val
  · rw [address,if_pos he,payload,dif_pos (show (slot (y.2.1 i) (y.2.2 i)).castSucc.val < a*a
      from (slot _ _).isLt)]
    exact congrArg u (coord_slot _ _)
  · obtain ⟨h₁,h₂⟩ := hy.1 i (le_of_not_gt he)
    rw [address,if_neg he,payload,dif_neg (by simp)]
    rw [show y.2.1 i = ⟨0,by omega⟩ from Fin.ext h₁,
      show y.2.2 i = ⟨0,by omega⟩ from Fin.ext h₂,hu]

theorem cast (a w : ℕ) : HasCost (fun i : Fin a => BitVec.ofNat w i.val) (w*2) := by
  have h : HasCost (fun i : Fin a => toBits i) 0 :=
    HasCost.rewire (fun i => i) (fun _ => rfl)
  have he : (fun i : Fin a => (toBits i).setWidth w) = fun i => BitVec.ofNat w i.val := by
    funext i
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,toBits_val,BitVec.toNat_ofNat]
  rw [← he]
  exact ((ElementaryBits.zero_extend _ w).comp h).mono (by omega)

def addressCost (l w : ℕ) := 4*digits l+13+7*w+16*(w+1)^3+8*(w+1)^2

theorem address_cost (l a w : ℕ) :
    From (fun y : Source l a => y) (fun y i => num w (address y i).val) (l*addressCost l w) := by
  apply From.tab
  intro i
  let src := fun y : Source l a => y
  have sy := From.self src
  have hk := (sy.fst.pair (fixed src i.castSucc)).map (show HasCost _ _ from fin_compare (l+1))
  have hr := (sy.snd.fst.get i).map (cast a w)
  have hj := (sy.snd.snd.get i).map (cast a w)
  have hm := ((fixed src (BitVec.ofNat w a)).pair hr).map (BitArithmetic.mul w)
  have hs := (hj.pair hm).map (BitArithmetic.add w)
  have hp := (hk.pair (hs.pair (fixed src (BitVec.ofNat w (a*a))))).map (RoutingCircuit.select _)
  have ht := hp.map (Fisher.word_cost w)
  have he (y : Source l a) : num w (address y i).val =
      (if decide (i.castSucc < y.1) then BitVec.ofNat w (y.2.2 i).val +
        BitVec.ofNat w a * BitVec.ofNat w (y.2.1 i).val else BitVec.ofNat w (a*a)).toFin := by
    simp only [decide_eq_true_eq,Fin.lt_def,Fin.val_castSucc,address,num,
      ← BitVec.ofNat_mul,← BitVec.ofNat_add]
    split <;> rfl
  simp only [he]
  exact ht.weaken (by rw [width_bitvec]; unfold addressCost digits; omega)

def trimPrice (a : ℕ) := digits a*2 + digits a*(4*digits a+8)

theorem trim_word (ha : 2 ≤ a) (hw : a ≤ 2^w) {f : X → A} {i : X → Fin a}
    (h : From f (fun x => num w (i x).val) 0) : From f i (trimPrice a) := by
  let hv : 0 < a := by omega
  have he (j : Fin a) : (BitVec.ofFin (num w j.val)).setWidth (digits a) =
      BitVec.ofNat _ j.val := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    exact congrArg (· % 2^digits a) (num_val (j.isLt.trans_le hw))
  have ht := ((h.map (Fisher.bits_cost w)).map (ElementaryBits.zero_extend w (digits a))).map
    (Fisher.word_cost (digits a))
  have hg := ht.map (trim_cost hv)
  have hs (x : X) :
      trim hv ((BitVec.ofFin (num w (i x).val)).setWidth (digits a)).toFin = i x := by
    rw [he]
    exact trim_expand hv (i x)
  simp only [hs] at hg
  exact hg.weaken (by unfold trimPrice; omega)

theorem decode_word (ha : 2 ≤ a) (hw : a ≤ 2^w)
    (y : X → Source l a) (hy : ∀ x, Valid (y x)) (u : Fin a × Fin a → Fin a)
    (hu : u (⟨0,by omega⟩,⟨0,by omega⟩) = ⟨0,by omega⟩) :
    From (fun x i => num w (payload ha u (address (y x) i)).val)
      (fun x i => u ((y x).2.1 i,(y x).2.2 i)) (l*trimPrice a) := by
  apply From.tab
  intro i
  apply trim_word ha hw
  simp only [read_payload ha (hy _) _ hu]
  exact (From.self _).get i

end FourierSchur.TensorRows

end
end

-- Height Budget
section

/-! # The transposition field of the gate-bound recursion -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HeightBudget
open Model GateBounds SignComplete
variable {n : ℕ} {ε : ℝ}

theorem binary : (1:ℝ)/2 ≤ Real.log 2 := by
  have h : Real.exp (1:ℝ) ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hh : Real.exp 1 ≤ Real.exp (2 * Real.log 2) := by
    rw [two_mul,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2)]
    linarith
  linarith [Real.exp_le_exp.mp hh]

theorem scale (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/10) :
    2 ≤ Real.log (2*n/ε) ∧
    (Nat.clog 2 (n+1):ℝ) + 1 ≤ 3 * Real.log (2*n/ε) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h : 2*(n:ℝ) ≤ 2*n/ε := (le_div_iff₀ he).mpr (by nlinarith)
  have hu : 2 ≤ Real.log (2*n/ε) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    have h₁ : (40:ℝ) ≤ 2*n/ε := (le_div_iff₀ he).mpr (by linarith)
    nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]
  have hs : (↑(n+1 : ℕ) : ℝ) ≤ Real.exp (1 * Real.log (2*n/ε)) := by
    rw [one_mul,Real.exp_log (by positivity)]
    push_cast
    linarith
  have hl := DyadicCounts.levels_budget (Nat.succ_pos n) hs
  have hd : Real.log (2*n/ε) / Real.log 2 ≤ 2 * Real.log (2*n/ε) :=
    (div_le_iff₀ (by linarith [binary] : 0 < Real.log 2)).mpr (by nlinarith [binary])
  change (Nat.clog 2 (n+1):ℝ) ≤ _ at hl
  rw [one_mul] at hl
  exact ⟨hu,by linarith⟩

theorem budget (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/10) {c : ℝ} (hc : 43 ≤ c) :
    (cost n : ℝ) ≤ n * Real.log (2*n/ε)^c := by
  obtain ⟨hl,hb⟩ := scale hn he he'
  let L := Real.log (2*n/ε)
  have h₂ : (2:ℝ) ≤ L := hl
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hv : (400000000:ℝ) * 3^3 ≤ L^40 :=
    le_trans (by norm_num : (400000000:ℝ) * 3^3 ≤ 2^40) (pow_le_pow_left₀ (by norm_num) h₂ 40)
  have hp : L^43 ≤ L^c := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    norm_num
    exact hc
  unfold cost
  push_cast
  calc
    _ ≤ 200000000 * (2*(n:ℝ)) * (3*L)^3 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hb 3)
        (by positivity) (by positivity)
    _ = (n:ℝ)*((400000000*3^3)*L^3) := by ring
    _ ≤ (n:ℝ)*(L^40*L^3) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hv (by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [← pow_add]; exact hp) (by positivity)

theorem transpose (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/10) {c : ℝ} (hc : 43 ≤ c) :
    ∀ v g, 1 ≤ v → (narrow Main.data n v).has g (ε/3) →
      (short Main.data n v).has (g + n * Real.log (2*n/ε)^c) (ε/3) := by
  intro v g _ h
  obtain ⟨a,C,hC,hv⟩ := SignComplete.height h
  exact ⟨a,C,hC.trans (add_le_add_right (budget hn he he' hc) _),
    fun x y hx hy => (hv x y hx hy).1⟩

end FourierSchur.HeightBudget

end
end

-- Label Conversion Bridge
section

/-!
# Lemma 4.5. Both directions of the packed label conversion

Only the alphabet routines inspect the d-ary letters. All rank records,
row offsets and cells in the two sorted joins use widths depending on n.
The R by R grid is stored in row-major order.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.LabelConversion

open BitCircuit RoutingCircuit RoutingRecord

variable {n d : ℕ}

abbrev AlphabetEntry (d : ℕ) := Bool × Word (Nat.clog 2 d)

abbrev GT (n d : ℕ) :=
  Packed (min n d) (AlphabetEntry d) × Packed (min n d * min n d) (Index n)

def occupied (t : Tableau n d) : Fin (min n d) → AlphabetEntry d :=
  LabelRank.alphabet (symbols t)

def augmented (t : Tableau n d) := (occupied t,(actual t).ranked)

def logical (t : Tableau n d) := (occupied t,(actual t).grid)

def output (t : Tableau n d) : GT n d := (⟨occupied t⟩,⟨(actual t).grid⟩)

def fullOutput (l : Tableaux.SchurLabel n d) := (output (tableau l),standard l)

theorem actual_ranked (t : Tableau n d) :
    (actual t).ranked = (coordinates t,LabelRank.rank (symbols t)) := by
  refine Prod.ext (Prod.ext rfl ?_) (funext (actual_ranks t))
  funext i
  change idx n ((actual t).column i) = idx n (raw t i).1.2.val
  rw [actual_column]

theorem augment (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    From (@splitInput n d) (@augmented n d) (2*LabelRank.budget n d) := by
  have h := From.self (@splitInput n d)
  have r := h.snd.trans ((LabelRank.forward n d hn hd).restrict (@symbols n d))
  have hh := r.fst.pair (h.fst.pair r.snd)
  unfold augmented
  simp only [actual_ranked]
  exact hh.weaken (by omega)

theorem letters (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    From (@augmented n d) (@splitInput n d) (LabelRank.budget n d) := by
  let x := fun t : Tableau n d => (occupied t,coordinates t,LabelRank.rank (symbols t))
  have h := From.self x
  have r := (h.fst.pair h.snd.snd).trans ((LabelRank.backward n d hn hd).restrict (@symbols n d))
  unfold augmented
  simp only [actual_ranked]
  exact (h.snd.fst.pair r).weaken (by omega)

theorem collect_grid (n d : ℕ) :
    From (@augmented n d) (@logical n d) (Layout.forwardNodes n (min n d)) := by
  have h := From.self (@augmented n d)
  have g := h.snd.trans ((Layout.forward n _ (min_le_left n d)).restrict (@actual n d))
  exact (h.fst.pair g).weaken (by omega)

theorem recover_cells (n d : ℕ) :
    From (@logical n d) (@augmented n d) (Layout.backwardNodes n (min n d)) := by
  have h := From.self (@logical n d)
  have g := h.snd.trans ((Layout.backward n _).restrict (@actual n d))
  exact (h.fst.pair g).weaken (by omega)

theorem pack_grid (n d : ℕ) : From (@logical n d) (@output n d) 0 := by
  have h := From.self (@logical n d)
  exact (h.fst.map (pack_cost_zero _ _)).pair (h.snd.map (pack_cost_zero _ _))

theorem unpack_grid (n d : ℕ) : From (@output n d) (@logical n d) 0 := by
  have h := From.self (@output n d)
  exact (h.fst.map (unpack_cost_zero _ _)).pair (h.snd.map (unpack_cost_zero _ _))

def toGT (n d : ℕ) := splitNodes n + 2*LabelRank.budget n d + Layout.forwardNodes n (min n d)

def fromGT (n d : ℕ) := Layout.backwardNodes n (min n d) + LabelRank.budget n d + fuseNodes n

theorem forward (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    From (@cellInput n d) (@output n d) (toGT n d) := by
  exact (((split_cost n d).trans (augment n d hn hd)).trans (collect_grid n d)).trans (pack_grid n d)

theorem backward (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    From (@output n d) (@cellInput n d) (fromGT n d) := by
  have h := ((unpack_grid n d).trans (recover_cells n d)).trans (letters n d hn hd)
  exact (h.trans (fuse_cost n d (by omega))).weaken (by unfold fromGT; omega)

theorem full_forward (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    From (@fullInput n d) (@fullOutput n d) (toGT n d) := by
  have h := From.self (@fullInput n d)
  exact ((h.fst.trans ((forward n d hn hd).restrict (@tableau n d))).pair h.snd).weaken (by omega)

theorem full_backward (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    From (@fullOutput n d) (@fullInput n d) (fromGT n d) := by
  have h := From.self (@fullOutput n d)
  exact ((h.fst.trans ((backward n d hn hd).restrict (@tableau n d))).pair h.snd).weaken (by omega)

end FourierSchur.LabelConversion

end
end

-- Pulse Route Rank
section

/-!
# Stable within-group positions from one all-group sorting network

A single inclusive scan resets at key changes. Unsorting the counts gives
the zero-based occurrence number at each original position. In particular
an extra query appended for a group receives the entire group length.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.StableRouting FourierSchur.RestoreRouting
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingNetwork
namespace FourierSchur.PulseRoute

variable {p n : ℕ}

def earlier (x : Fin n → Word p) (i : Fin n) :=
  Finset.univ.filter fun j => j < i ∧ x j = x i

def widthN (n : ℕ) := Nat.clog 2 (n+1)

theorem room (n : ℕ) : n < 2^widthN n := Nat.le_pow_clog (by decide) (n+1)

theorem earlier_le (x : Fin n → Word p) (i : Fin n) : (earlier x i).card ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

def rank (x : Fin n → Word p) (i : Fin n) : Word (widthN n) :=
  ⟨(earlier x i).card,(earlier_le x i).trans_lt (room n)⟩

theorem rank_perm (x : Fin n → Word p) (σ : Equiv.Perm (Fin n))
    (hs : ∀ i j, i ≤ j → x (σ i) = x (σ j) → σ i ≤ σ j) (i : Fin n) :
    rank x (σ i) = rank (x ∘ σ) i := by
  have he : (earlier (x ∘ σ) i).image σ = earlier x (σ i) := by
    ext k
    obtain ⟨j,rfl⟩ := σ.surjective k
    simp only [Finset.mem_image,earlier,Finset.mem_filter,Finset.mem_univ,true_and,
      Function.comp_apply,σ.injective.eq_iff,exists_eq_right]
    constructor
    · rintro ⟨hj,h⟩
      exact ⟨lt_of_le_of_ne (hs j i hj.le h) (σ.injective.ne hj.ne),h⟩
    · rintro ⟨hj,h⟩
      exact ⟨lt_of_not_ge fun hl => hj.not_ge (hs i j hl h.symm),h⟩
  apply Fin.ext
  change (earlier x (σ i)).card = (earlier (x ∘ σ) i).card
  rw [← he,Finset.card_image_of_injective _ σ.injective]

theorem rank_start (x : Fin n → Word p) (i : Fin n) (hi : i.val = 0) :
    (rank x i).val = 0 := by
  have he : earlier x i = ∅ := by
    ext j
    simp only [earlier,Finset.mem_filter,Finset.notMem_empty,iff_false]
    rintro ⟨_,hj,_⟩
    omega
  change (earlier x i).card = 0
  rw [he,Finset.card_empty]

theorem rank_step (x : Fin n → Word p) (ho : Monotone x)
    (i j : Fin n) (hs : i.val + 1 = j.val) :
    (rank x j).val = if x i < x j then 0 else (rank x i).val + 1 := by
  change (earlier x j).card = if _ then _ else (earlier x i).card + 1
  split
  next h =>
    have e : earlier x j = ∅ := by
      ext t
      simp only [earlier,Finset.mem_filter,Finset.notMem_empty,iff_false]
      rintro ⟨_,ht,he⟩
      exact (lt_of_le_of_lt (ho (show t ≤ i by omega)) h).ne he
    rw [e,Finset.card_empty]
  next h =>
    have hij := le_antisymm (ho (show i ≤ j by omega)) (le_of_not_gt h)
    have e : earlier x j = insert i (earlier x i) := by
      ext t
      simp only [earlier,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,← hij]
      constructor
      · rintro ⟨ht,he⟩
        exact (eq_or_lt_of_le (show t ≤ i by omega)).imp_right (fun h => ⟨h,he⟩)
      · rintro (rfl|⟨ht,he⟩)
        · exact ⟨by omega,rfl⟩
        · exact ⟨by omega,he⟩
    rw [e,Finset.card_insert_of_notMem (by simp [earlier])]

def data (x : Fin n → Word p) : Data p 0 n := fun i => (x i,0)

def run (x : Data p 0 n) : ℕ → BitVec (widthN n)
  | 0 => 0
  | i+1 => if decide (LabelRankScan.read x i < LabelRankScan.read x (i+1)) then 0
    else run x i + 1

theorem run_exact (x : Fin n → Word p) (σ : Equiv.Perm (Fin n))
    (hr : ∀ i : Fin n, LabelRankScan.read (data x) i.val = x (σ i))
    (ho : Monotone (x ∘ σ)) (i : ℕ) (hi : i < n) :
    (run (data x) i).toNat = (rank (x ∘ σ) ⟨i,hi⟩).val := by
  induction i with
  | zero => simp [run,rank_start]
  | succ i ih =>
    let a : Fin n := ⟨i,by omega⟩
    let b : Fin n := ⟨i+1,hi⟩
    have e₀ : LabelRankScan.read (data x) i = (x ∘ σ) a := hr a
    have e₁ : LabelRankScan.read (data x) (i+1) = (x ∘ σ) b := hr b
    have e := rank_step (x ∘ σ) ho a b rfl
    simp only [run,e₀,e₁,decide_eq_true_eq]
    split
    next h =>
      rw [if_pos h] at e
      exact BitVec.toNat_zero.trans e.symm
    next h =>
      rw [if_neg h] at e
      have hu : (1 : BitVec (widthN n)).toNat = 1 :=
        Nat.mod_eq_of_lt ((show 1 ≤ n by omega).trans_lt (room n))
      rw [BitVec.toNat_add,ih a.isLt,hu]
      change ((rank (x ∘ σ) a).val+1) % _ = (rank (x ∘ σ) b).val
      rw [← e,Nat.mod_eq_of_lt (rank _ _).isLt]

theorem rank_exact (x : Fin n → Word p) (i : Fin n) :
    LabelRankBits.toWord (restore (data x) (run (data x)) i) = rank x i := by
  obtain ⟨σ,hσ,ho,hs⟩ := SortedJoin.stable_all (data x)
  obtain ⟨j,rfl⟩ := σ.surjective i
  rw [restore_perm _ _ σ hσ,rank_perm x σ hs]
  exact Fin.ext (run_exact x σ (LabelRankScan.read_pos (data x) σ hσ)
    (fun _ _ h => ho _ _ h) j.val j.isLt)

def stepCost (p n : ℕ) := 4*p + 9*widthN n + 15

theorem run_cost (p n : ℕ) :
    From (fun x : Data p 0 n => result x) (fun x => take (count n) (run x))
      (2 + count n * stepCost p n) := by
  let u := fun x : Data p 0 n => result x
  have h₀ : From u (fun x => run x 0) 2 := PulseSparse.constant u 0
  have h : From u (fun x => take (count n+1) (run x)) (2 + count n * stepCost p n) := by
    apply PrefixCircuit.scan run h₀
    intro i _
    let v := fun x : Data p 0 n => (result x,run x i)
    have h := From.self v
    have c := PulseSparse.cmp (LabelRankScan.read_cost p n (i+1)) (LabelRankScan.read_cost p n i)
    have d := h.fst.trans c
    have a := (h.snd.pair (PulseSparse.constant v 1)).map (PrefixCircuit.ripple (widthN n))
    have f := PulseSparse.mux d (PulseSparse.constant v 0) a
    rw [width_bitvec] at f
    simp only [run]
    exact f.weaken (by unfold stepCost; omega)
  refine h.trans (t:=0) ?_
  exact From.wires (fun i => (From.self _).get i.castSucc)

def rankCost (p n : ℕ) := n*2 + (SortedJoin.nodes p (widthN n) n +
  (2 + count n * stepCost p n))

theorem rank_cost (p n : ℕ) :
    From (fun x : Fin n → Word p => x) rank (rankCost p n) := by
  have hd : From (fun x : Fin n → Word p => x) data (n*2) := by
    apply From.tab
    intro i
    let u := fun x : Fin n → Word p => x
    exact ((From.self u).get i).pair (PulseSparse.constant u (0 : Word 0))
  let v := fun x : Data p 0 n => (take (count n) (run x),(result x).2)
  have a := From.self v
  have hr := restore_cost v run a.fst a.snd
  have hs := (LabelRankScan.sort_cost p (widthN n) n).trans
    (((run_cost p n).pair (From.self _).snd).trans hr)
  have hw : (network n).cost * (4*(width (BitVec (widthN n))*3)) ≤
      SortedJoin.restoreNodes p (widthN n) n := by
    rw [width_bitvec]
    unfold SortedJoin.restoreNodes
    exact Nat.mul_le_mul_left _ (by omega)
  have ht := hd.trans (hs.restrict data)
  refine (ht.weaken (t:=rankCost p n) ?_).trans (t:=0) ?_
  · unfold rankCost SortedJoin.nodes
    omega
  · apply From.wires
    intro i
    simp_rw [← rank_exact]
    exact ((From.self _).get i).map (LabelRankBits.toWord_cost _)

end FourierSchur.PulseRoute

end
end

-- Pulse Sparse Circuit
section

/-!
# A clean two-way circuit for the H.1 auxiliary table

The circuit is shared across all occupied sets and sparse mode vectors.
Overflow selects the old table and sets a bypass flag. Both the address
register and the table are available to downstream controlled operations.
The adjoint drops the flag, reconstructing it from the recomputed union.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
namespace FourierSchur.PulseSparse

variable {p b m K : ℕ}

structure Frame (p b m K : ℕ) where
  x : Modes p b
  q : Requests p K
  bound : (support x).card ≤ m

abbrev Book (p b m K : ℕ) := Table p b m × (Fin K → Word (p+1))

def stored (z : Frame p b m K) : Book p b m K :=
  (rows m z.x (support z.x),codeQ z.q)

def blocked (z : Frame p b m K) := decide (m < (domain z.x z.q).card)

def visible (z : Frame p b m K) :=
  if blocked z then support z.x else domain z.x z.q

def opened (z : Frame p b m K) : Bool × Book p b m K :=
  (blocked z,rows m z.x (visible z),codeQ z.q)

theorem visible_ok (z : Frame p b m K) :
    support z.x ⊆ visible z ∧ (visible z).card ≤ m := by
  simp only [visible,blocked,decide_eq_true_eq]
  split
  · exact ⟨Finset.Subset.refl _,z.bound⟩
  · exact ⟨Finset.subset_union_left,by omega⟩

theorem opened_rep (z : Frame p b m K) :
    Rep z.x (visible z) (opened z).2.1 :=
  rows_rep _ _ _ (visible_ok z).2

theorem insert_zero (z : Frame p b m K) (h : blocked z = false) (a : Word p)
    (ha : a ∈ occupied z.q) (hz : z.x a = 0) :
    ∃ i, (opened z).2.1 i = (key a,0) := by
  have hu : a ∈ visible z := by simp [visible,h,domain,ha]
  simpa only [hz] using (opened_rep z).hit a hu

theorem overflow_bypass (z : Frame p b m K) (h : m < (domain z.x z.q).card) :
    opened z = (true,stored z) := by
  simp only [opened,visible,blocked,decide_eq_true h,if_true,stored]

theorem recover (z : Frame p b m K) :
    (compress (opened z).2.1,(opened z).2.2) = stored z := by
  exact Prod.ext (compress_exact z.x (visible z) (visible_ok z).2 (visible_ok z).1) rfl

theorem addr_inj : Function.Injective (addr (p := p)) := by
  intro a a' h
  cases a <;> cases a'
  · rfl
  · exact ((key_lt _).ne h.symm).elim
  · exact ((key_lt _).ne h).elim
  · exact congrArg some (key_inj h)

theorem stored_inj : Function.Injective (stored (p := p) (b := b) (m := m) (K := K)) := by
  intro z w e
  have eq : z.q = w.q := funext fun i => addr_inj (congrFun (congrArg Prod.snd e) i)
  have et : (stored z).1 = (stored w).1 := congrArg Prod.fst e
  have aux (r s : Frame p b m K) (h : (stored r).1 = (stored s).1) (a : Word p)
      (ha : r.x a ≠ 0) : r.x a = s.x a := by
    have hr : Rep r.x (support r.x) (stored r).1 := rows_rep _ _ _ r.bound
    have hs : Rep s.x (support s.x) (stored s).1 := rows_rep _ _ _ s.bound
    obtain ⟨i,hi⟩ := hr.hit a ((mem_support r.x a).mpr ha)
    rw [h] at hi
    have hc := (hs.value i a (congrArg Prod.fst hi)).2
    rw [hi] at hc
    exact hc
  have ex : z.x = w.x := by
    funext a
    by_cases hz : z.x a = 0
    · by_cases hw : w.x a = 0
      · exact hz.trans hw.symm
      · exact (aux w z et.symm a hw).symm
    · exact aux z w et a hz
  cases z
  cases w
  congr

theorem opened_inj : Function.Injective (opened (p := p) (b := b) (m := m) (K := K)) := by
  intro z w h
  apply stored_inj
  rw [← recover z,← recover w,h]

def workspace (z : Frame p b m K) := (expand (stored z).1 z.q,stored z)

theorem workspace_exact (z : Frame p b m K) :
    (workspace z).1 = rows (m+K) z.x (domain z.x z.q) :=
  expand_exact z.x z.q z.bound

theorem flag_exact (z : Frame p b m K) :
    overflow m K (workspace z).1 = blocked z := by
  rw [workspace_exact]
  exact overflow_rows _ _ ((domain_le _ _).trans (Nat.add_le_add_right z.bound _))

def forwardCost (p b m K : ℕ) := expandCost p b m K +
  ((4*(p+1)+7) + ((4*(p+1)+7) + m*(p+1+b)*3))

theorem forward (p b m K : ℕ) :
    From (stored (p := p) (b := b) (m := m) (K := K)) opened (forwardCost p b m K) := by
  let u := stored (p := p) (b := b) (m := m) (K := K)
  let v := workspace (p := p) (b := b) (m := m) (K := K)
  have h : From u v (expandCost p b m K) :=
    ((expand_cost p b m K).restrict (fun z : Frame p b m K => ((stored z).1,z.q))).pair
      (From.self u)
  have a := From.self v
  have flag : From v blocked (4*(p+1)+7) := by
    have f := a.fst.trans ((overflow_cost p b m K).restrict (fun z => (v z).1))
    exact SparseLookup.from_eq (f.weaken (by omega)) flag_exact
  have bot : From v (fun z => rows m z.x (domain z.x z.q)) 0 := by
    have f := a.fst.trans ((clip_cost p b m K).restrict (fun z => (v z).1))
    refine SparseLookup.from_eq f ?_
    intro z
    change clip (m := m) (K := K) (workspace z).1 = _
    rw [workspace_exact,clip_rows]
  have g := flag.select a.snd.fst bot
  rw [input_width] at g
  refine h.trans (SparseLookup.from_eq (flag.pair (g.pair a.snd.snd)) ?_)
  intro z
  change (blocked z,(if blocked z then (stored z).1 else rows m z.x (domain z.x z.q)),
    (stored z).2) = opened z
  simp only [opened,visible,stored]
  split <;> rfl

theorem backward (p b m K : ℕ) :
    From (opened (p := p) (b := b) (m := m) (K := K)) stored (compressCost p b m) := by
  let u := opened (p := p) (b := b) (m := m) (K := K)
  have h := (From.self u).snd
  have g := h.fst.trans ((compress_cost p b m).restrict (fun z => (u z).2.1))
  exact SparseLookup.from_eq ((g.pair h.snd).weaken (by omega)) recover

def bookWidth (p b m K : ℕ) := m*(p+1+b)+K*(p+1)

theorem book_width (p b m K : ℕ) : width (Book p b m K) = bookWidth p b m K := by
  rw [width_product,input_width,width_function,Fintype.card_fin,SortedJoin.width_word]
  rfl

def price (p b m K : ℕ) :=
  192*(forwardCost p b m K + compressCost p b m) + 3*(bookWidth p b m K+(1+bookWidth p b m K))

theorem physical (p b m K : ℕ) :
    PhysicalRouting.Reversible (stored (p := p) (b := b) (m := m) (K := K)) opened
      (price p b m K) := by
  refine PhysicalRouting.realize (forward p b m K) (backward p b m K) _ ?_
  rw [width_product Bool,book_width]
  change _ + (1 + _) ≤ _
  unfold price
  omega

theorem circuit (p b m K : ℕ) :
    Reach (fun z : Frame p b m K => NandCompiler.ket (code (stored z)))
      (fun z => NandCompiler.ket (code (opened z))) (price p b m K) := by
  apply (Reach.of_from (forward p b m K) (backward p b m K)).mono
  rw [width_product Bool,book_width]
  exact le_rfl

end FourierSchur.PulseSparse

end
end

-- Small Valid Bundle
section

/-! A.7. Reversible simultaneous validation of the two paths. -/
set_option autoImplicit false
set_option maxHeartbeats 770000
noncomputable section
namespace FourierSchur.SmallValid
open BitCircuit SmallBatch
open scoped Classical
variable {k r m : ℕ} (c : Chunks k r m)

theorem read_cost (a : Bool) (k : ℕ) : HasCost (read (k:=k) a) 0 := by
  cases a
  · exact HasCost.fst _ _
  · exact HasCost.snd _ _

def responses (i : Fin (7*r)) (j : Fin r) (z : Raw k) : Fin m → Bool :=
  let t := (groups r i).1
  result c (mode t) (decode (read (side false t) z)) (decode (read (side true t) z))
    (groups r i).2 j

def merge (m : ℕ) (i : Fin (7*r)) : (Fin r → Fin m → Bool) → Bool :=
  combine (mode (groups r i).1)

theorem combine_accepted (hc : Covers c) (z : Raw k) :
    checkAll (fun i => merge m i (fun j => responses c i j z)) = accepted z := by
  apply Bool.eq_iff_iff.mpr
  rw [← tests_iff c hc]
  rw [checkAll,decide_eq_true_eq]
  constructor
  · intro h t b
    have he := h ((groups r).symm (t,b))
    rw [merge,combine,decide_eq_true_eq] at he
    simp only [responses,Equiv.apply_symm_apply] at he
    exact he
  · intro h i
    rw [merge,combine,decide_eq_true_eq]
    exact h (groups r i).1 (groups r i).2

def scratch (k r m : ℕ) :=
  work (7*r) r m (flagPrice k m) (m*(r+3)+2) (7*r+2)

def gates (k r m : ℕ) :=
  cost (7*r) r m (flagPrice k m) (m*(r+3)+2) (7*r+2)

theorem validate (hc : Covers c) (hm : 0 < m) (hm' : m ≤ k) :
    Realizes (accepted (k:=k)) (scratch k r m) (gates k r m) := by
  have hf (i : Fin (7*r)) (j : Fin r) :
      HasCost (responses c i j) (flagPrice k m) :=
    flag_cost c (read_cost _ _) (read_cost _ _) hm hm' _ _ _
  have hg (i : Fin (7*r)) : HasCost (merge m i) (m*(r+3)+2) :=
    combine_cost _ _ _
  have h := realizes (responses c) (merge m) checkAll hf hg (checkAll_cost _)
  rw [funext (combine_accepted c hc)] at h
  exact h

end FourierSchur.SmallValid

end
end

-- Small Rows Match
section

/-! A.7. Chunked stable lookup for nondecreasing payloads at equal keys.
Repeated final records in the last chunk are allowed. Zero is returned
for every missing query, including queries between two occupied keys. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.SmallRows
open BitCircuit RoutingCircuit RoutingRecord SparseLookup Finset
open SmallValid (chunks blocks spanSize)
open scoped Classical
variable {k w m n : ℕ}

def answer (d : Table w m) (q : Arr w n) (i : Fin n) : Word w :=
  let v := SmallValid.fetch d q i
  if v.1 then v.2 else 0

def Ordered (d : Table w m) : Prop :=
  ∀ i j, i ≤ j → (d i).1 = (d j).1 → (d i).2 ≤ (d j).2

def Match (d : Table w m) (q y : Word w) : Prop :=
  (∀ j, (d j).1 = q → (d j).2 ≤ y) ∧
    (y ≠ 0 → ∃ j, (d j).1 = q ∧ (d j).2 = y)

theorem zero_le (x : Word w) : 0 ≤ x := Fin.le_def.mpr (Nat.zero_le _)

theorem answer_le (d : Table w m) (q : Arr w n) (i : Fin n) (y : Word w)
    (h : ∀ j, (d j).1 = q i → (d j).2 ≤ y) : answer d q i ≤ y := by
  rcases SmallValid.fetch_spec d q i with ⟨e,_⟩ | ⟨j,hj,_,e⟩
  · simp only [answer,e,Bool.false_eq_true,if_false]
    exact zero_le y
  · simpa only [answer,e,if_true] using h j hj

theorem payload_le (d : Table w m) (hd : Ordered d) (q : Arr w n) (i : Fin n)
    (j : Fin m) (h : (d j).1 = q i) : (d j).2 ≤ answer d q i := by
  rcases SmallValid.fetch_spec d q i with ⟨_,he⟩ | ⟨u,hu,hm,e⟩
  · exact (he j h).elim
  · simp only [answer,e,if_true]
    exact hd _ _ (hm j h) (h.trans hu.symm)

theorem chunk_order (hk : 0 < k) (d : Table w k) (hd : Ordered d) (a : Fin (blocks k)) :
    Ordered (d ∘ chunks hk a) := by
  intro i j hij e
  apply hd _ _ _ e
  apply Fin.le_def.mpr
  exact min_le_min (Nat.add_le_add_right hij _) le_rfl

def reports (hk : 0 < k) (d : Table w k) (q : Arr w n)
    (a : Fin (blocks k)) (i : Fin n) := answer (d ∘ chunks hk a) q i

def aggregate {r : ℕ} (f : Fin r → Arr w n) (i : Fin n) :=
  univ.sup (fun a => f a i)

theorem aggregate_eq (hk : 0 < k) (d : Table w k) (hd : Ordered d)
    (q y : Arr w n) (h : ∀ i, Match d (q i) (y i)) :
    aggregate (reports hk d q) = y := by
  funext i
  apply le_antisymm
  · unfold aggregate
    apply Finset.sup_le
    intro a _
    exact answer_le (d ∘ chunks hk a) q i (y i) (fun j => (h i).1 (chunks hk a j))
  · by_cases he : y i = 0
    · rw [he]
      exact zero_le _
    obtain ⟨j,hj,hy⟩ := (h i).2 he
    obtain ⟨a,b,rfl⟩ := SmallValid.covering hk j
    rw [← hy]
    exact (payload_le _ (chunk_order hk d hd a) q i b hj).trans
      (le_sup (f:=fun a => reports hk d q a i) (mem_univ a))

end FourierSchur.SmallRows

end
end

-- Fisher Conversion
section

/-!
# Lemma 4.3. Reversible conversion between image lists and digit registers

A single circuit implements this conversion both before and after the
parallel digit preparation. Its inverse restores the boundary map and
removes every flag and digit from the output.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
open FourierSchur.FisherParallel FourierSchur.NandCompiler FourierSchur.Model
open FourierSchur.PhysicalRouting
namespace FourierSchur.Fisher
open scoped InnerProductSpace Classical

variable {w m : ℕ} {X : Type}

def ordered (s y : Vec w) : Vec w × Vec w := (s,fun i => block (reflect y) 0 (2^w) i)

def packed (m : ℕ) (s y : Vec w) : Bundle w m := pack m (reflect s) y

def conversionCost (w : ℕ) :=
  2*(2^w*(20*w+17)) + SparseFisher.budget w + 2^w*(w*(4*w+8)+2)

def price (w m : ℕ) := 384*conversionCost w + 2*(2^w*w) + 2^w*(w+w+w+m)

theorem reflected_valid (y : Vec w) : Valid (reflect y) := by
  exact fun i => gap_le i _

theorem ordered_zero (s : Vec w) : ordered s (fun _ => 0) = (s,id) := by
  have hz : reflect (fun _ : Word w => 0) = id := by
    funext i
    exact Fin.ext (Nat.sub_zero i.val)
  have he (k : ℕ) : block (id : Vec w) 0 k = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [block,ih]; rfl
  rw [ordered,hz,he]
  rfl

theorem images_from (m : ℕ) (s y : X → Vec w) (hs : ∀ x, Valid (s x)) :
    From (fun x => packed m (s x) (y x)) (fun x => ordered (s x) (y x))
      (conversionCost w) := by
  have h := unpacked m (fun x => reflect (s x)) y
  have h₀ : From (fun x => packed m (s x) (y x)) s (2^w*(20*w+17)) := by
    obtain ⟨f,hf,he⟩ := h.fst.map (reflect_cost w)
    exact ⟨f,hf.mono (by omega),fun x => (he x).trans (reflect_inverse (s x) (hs x))⟩
  have h₁ := (h.snd.map (reflect_cost w)).trans
    (SparseFisher.forward (fun x => reflect (y x)))
  exact (h₀.pair h₁).weaken (by unfold conversionCost; omega)

theorem digits_from (m : ℕ) (s y : X → Vec w) (hy : ∀ x, Valid (y x)) :
    From (fun x => ordered (s x) (y x)) (fun x => packed m (s x) (y x))
      (conversionCost w) := by
  have h := From.self (fun x => ordered (s x) (y x))
  have h₀ := h.fst.map (reflect_cost w)
  have ht := h.snd.trans (SparseFisher.inverse (fun x => reflect (y x))
    (fun _ => reflected_valid _))
  have h₁ : From (fun x => ordered (s x) (y x)) y
      (SparseFisher.budget w + 2^w*(20*w+17)) := by
    obtain ⟨g,hg,he⟩ := ht.map (reflect_cost w)
    exact ⟨g,hg.mono (by omega),fun x => (he x).trans (reflect_inverse (y x) (hy x))⟩
  exact ((h₀.pair h₁).map (pack_cost w m)).weaken (by unfold conversionCost; omega)

theorem conversion (m : ℕ) (s y : X → Vec w) (hs : ∀ x, Valid (s x)) (hy : ∀ x, Valid (y x)) :
    Reversible (fun x => ordered (s x) (y x)) (fun x => packed m (s x) (y x)) (price w m) := by
  refine realize (digits_from m s y hy) (images_from m s y hs) _ ?_
  rw [width_product,SparseFisher.register_width]
  have he : width (Bundle w m) = 2^w * (w+w+w+m) := by
    rw [width_function,Fintype.card_fin]
    rfl
  rw [he]
  unfold price
  omega

def entry (m u : ℕ) (s y : Vec w) :=
  join (join (code (ordered s y)) (zeros (width (Bundle w m)))) (zeros u)

theorem ket_inner {n : ℕ} (x : Bits n) (ψ : Space n) : ⟪ket x,ψ⟫_ℂ = ψ x := by
  rw [ket,EuclideanSpace.inner_single_left,map_one,one_mul]

theorem array_coefficients (w m : ℕ) (c : Circuit (w+w+w+m)) :
    ∃ u, u ≤ price w m ∧ ∃ C : Circuit (width (Vec w × Vec w)+width (Bundle w m)+u),
      C.length ≤ 2*price w m+2^w*c.length ∧
        ∀ (s y r z : Vec w), Valid s → Valid y → Valid r → Valid z →
        run C (ket (entry m u s y)) (entry m u r z) =
          ∏ i, run c (ket ((packed m s y i).val)) (packed m r z i).val := by
  let P := {v : Vec w // Valid v}
  let f := fun x : P × P => x.1.val
  let g := fun x : P × P => x.2.val
  obtain ⟨u,hu,D,hD,hD',e⟩ := conversion m f g (fun x => x.1.property) (fun x => x.2.property)
  let a := width (Vec w × Vec w)
  have hd (s y : Vec w) (hs : Valid s) (hy : Valid y) :
      run D (ket (entry m u s y)) = ket (padded a u (packed m s y)) := by
    simpa only [Fintype.sum_unique,one_smul,f,g,before,after,entry,FisherParallel.padded,a] using
      (e Unit (fun _ => (⟨s,hs⟩,⟨y,hy⟩)) (fun _ => 1)).1
  obtain ⟨A,hA,h⟩ := FisherParallel.parallel (Word w) a u c
  refine ⟨u,hu,D ++ A ++ dagger D,?_,?_⟩
  · rw [List.length_append,List.length_append,hA,Fintype.card_fin]
    omega
  intro s y r z hs hy hr hz
  rw [← ket_inner,← LinearIsometryEquiv.inner_map_map (run D),
    run_append,run_dagger,LinearIsometryEquiv.apply_symm_apply,run_append,hd s y hs hy,
    hd r z hr hz,ket_inner,h]

end FourierSchur.Fisher

end
end

-- Design Final
section

/-! # Lemma 7.3. Balanced entry designs from independent nearest-neighbour gates -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.DesignFinal
open Model (UnitaryOn difference)
open DesignWalk (design Comparison qubit)
open DesignSize (steps rate overlap)
open DesignLocal (letter)
open scoped Classical

/-- No algebraicity condition is needed. The rate of convergence is
obtained from finite precision approximation on two qubits. -/
theorem lemma_7_3 {I : Type} [Fintype I] [Nonempty I] (S : I → UnitaryOn 2)
    (hdet : ∀ i, LinearMap.det (S i).toLinearEquiv.toLinearMap = 1)
    (hinv : ∀ i, ∃ j, S j = (S i)⁻¹)
    (hdense : ∀ V : UnitaryOn 2, LinearMap.det V.toLinearEquiv.toLinearMap = 1 →
      ∀ δ : ℝ, 0 < δ → ∃ w : List I, ‖difference V (w.map S).prod‖ ≤ δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b T : ℕ, ∀ δ : ℝ, ∀ hb : 2 ≤ b, 1 ≤ T → 0 < δ → δ < 1 →
      letI : NeZero (b-1) := ⟨by omega⟩
      ∃ n : ℕ, (n:ℝ) ≤ 2*((b:ℝ)^3*(C*(T:ℝ)^4044)+1)*(b*Fintype.card I:ℕ)*
        Real.log (1/δ)+1 ∧ (design (letter S b) n).Good T δ := by
  obtain ⟨C,hC,h⟩ := DesignLocal.comparison S hdet hinv hdense 36
  refine ⟨C,hC,?_⟩
  intro b T δ hb _ hd hd'
  let : NeZero (b-1) := ⟨by omega⟩
  let n := steps C (Fintype.card I) b T δ
  refine ⟨n,DesignSize.length hC.le _ b T hd hd',?_⟩
  have hn : 2*rate C b T * Fintype.card (Fin (b-1) × I) * Real.log (1/δ) ≤ n := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.le_ceil _
  apply DesignWalk.lemma_7_3_positive (letter S b) T n (rate C b T) δ
    (DesignSize.lower hC.le _ _) _ hn hd
  intro t ht ht'
  obtain ⟨h₁,h₂⟩ := DesignSize.valid ht
  have hc : 0 ≤ C*(t:ℝ)^4044 := by positivity
  have localGap (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 4*overlap t) :
      Comparison (qubit t k) (letter S k) (C*(t:ℝ)^4044) := by
    apply (DesignInterval.comparison_iff S).mpr
    apply h k t hk ht
    unfold overlap at hk'
    omega
  have ht0 := DesignInterval.comparison S hb h₁ (DesignInterval.overlap h₂) hc localGap
  intro x y
  exact (ht0 x y).trans (mul_le_mul_of_nonneg_right (DesignSize.increase hC.le b ht')
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end FourierSchur.DesignFinal

end
end

-- Effective Library Binary
section

/-! # Polynomial-time multiplication of arbitrary binary integers
The iterative state consists of unprocessed multiplier bits, the
multiplicand, and a possibly padded accumulator. The padding grows
by at most the multiplicand's length plus two per multiplier bit.
-/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
namespace FourierSchur.EffectiveLibraryMultiply
open Computability EffectiveLibraryBits EffectiveLibraryCarry
open FlipTM (value)
open Polynomial

abbrev Registers := Digits × Digits × Digits

def update (b : Bool) (m acc : Digits) : Digits :=
  if b then plus (false::acc,m) else false::acc

def step (w : Registers) : Registers :=
  (w.1.tail,w.2.1,update (head w.1) w.2.1 w.2.2)

theorem step_fast : Fast step := by
  have h : Fast (fun t : Registers => t) := fast_id
  have h₁ := (fast_const false).cons h.snd.snd
  have h₂ := plus_fast.comp (h₁.pair h.snd.fst)
  exact h.fst.tail.pair (h.snd.fst.pair (h.fst.head.branch h₂ h₁))

theorem update_size (b : Bool) (m acc : Digits) :
    (update b m acc).length ≤ acc.length + (m.length+2) := by
  unfold update
  split_ifs
  · rw [plus_size,List.length_cons]; omega
  · rw [List.length_cons]; omega

theorem step_size (w : Registers) (n : ℕ) :
    size (step^[n] w) ≤ size w + n*(w.2.1.length+2) := by
  have step_bound (s : Registers) : size (step s) ≤ size s + (s.2.1.length+2) := by
    obtain ⟨x,m,z⟩ := s
    have hu := update_size (head x) m z
    simp only [step,size_pair,size_list,List.length_tail]; omega
  have hm (k : ℕ) : (step^[k] w).2.1 = w.2.1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul,← add_assoc]
    have h := step_bound (step^[n] w)
    rw [hm] at h
    exact h.trans (Nat.add_le_add_right ih _)

theorem update_value (b : Bool) (m acc : Digits) :
    value (update b m acc) = 2 * value acc + b.toNat * value m := by
  cases b <;> simp [update,plus_value,value_cons]

theorem step_value (a m z : Digits) (xs : Digits) :
    let r := step^[a.length] (a.reverse ++ xs,m,z)
    r.1 = xs ∧ r.2.1 = m ∧
    value r.2.2 = 2^a.length * value z + value a * value m := by
  induction a generalizing xs with
  | nil => simp [value]
  | cons b a ih =>
    have h := ih (b::xs)
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      Function.iterate_succ_apply']
    dsimp only at h
    rw [step,h.1,h.2.1]
    refine ⟨rfl,rfl,?_⟩
    rw [update_value,h.2.2,pow_succ,value_cons]
    rw [show head (b::xs)=b from rfl]
    ring

def product (v : Digits × Digits) : Digits :=
  (step^[v.1.length] (v.1.reverse,v.2,[])).2.2

theorem product_fast : Fast product := by
  have h : Fast (fun t : Digits × Digits => t) := fast_id
  have hi := (fast_reverse.comp h.fst).pair (h.snd.pair (fast_const ([] : Digits)))
  have hr := EffectiveLibraryBits.iterate h.fst hi step_fast (2*X+1+X*(X+2)) (by
    intro v j hj
    refine (step_size _ _).trans ?_
    obtain ⟨a,b⟩ := v
    simp only [size_pair,size_list,List.length_reverse,List.length_nil,eval_add,
      eval_mul,eval_X,eval_one,eval_ofNat] at hj ⊢
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega)))
  exact hr.snd.snd

theorem product_value (a b : Digits) : value (product (a,b)) = value a * value b := by
  simpa [product,value] using (step_value a b [] []).2.2

end FourierSchur.EffectiveLibraryMultiply

end

/-! # Ordinary signed binary integers without a magnitude restriction -/
noncomputable section
namespace FourierSchur.EffectiveLibraryBinary
open Computability Model.Generation EffectiveLibraryTime EffectiveLibraryBits
open EffectiveLibraryCarry EffectiveLibraryMultiply
open FlipTM (value)

theorem bits : Fast encodeNat := by exact fast_id (α:=ℕ)
theorem from_bits : Fast value := by exact fast_normalize

theorem value_encode (n : ℕ) : value (encodeNat n) = n := by exact (FlipTM.value_nat n).1

theorem nat_add : Fast (fun x : ℕ × ℕ => x.1 + x.2) := by
  have h : Fast (fun x : ℕ × ℕ => x) := fast_id
  have h' := from_bits.comp (plus_fast.comp ((bits.comp h.fst).pair (bits.comp h.snd)))
  simp only [plus_value,value_encode] at h'
  exact h'

theorem nat_sub : Fast (fun x : ℕ × ℕ => x.1 - x.2) := by
  have h : Fast (fun x : ℕ × ℕ => x) := fast_id
  have h' := from_bits.comp (minus_fast.comp ((bits.comp h.fst).pair (bits.comp h.snd)))
  simp only [minus_value,value_encode] at h'
  exact h'

theorem nat_lt : Fast (fun x : ℕ × ℕ => decide (x.1 < x.2)) := by
  have h : Fast (fun x : ℕ × ℕ => x) := fast_id
  have h' := less_fast.comp ((bits.comp h.fst).pair (bits.comp h.snd))
  simp only [less_eq,value_encode] at h'
  exact h'

theorem nat_mul : Fast (fun x : ℕ × ℕ => x.1 * x.2) := by
  have h : Fast (fun x : ℕ × ℕ => x) := fast_id
  have h' := from_bits.comp (product_fast.comp ((bits.comp h.fst).pair (bits.comp h.snd)))
  simp only [product_value,value_encode] at h'
  exact h'

theorem nat_le : Fast (fun z : ℕ × ℕ => decide (z.1 ≤ z.2)) := by
  have h : Fast (fun z : ℕ × ℕ => z) := fast_id
  have hh := (nat_lt.comp (h.snd.pair h.fst)).not
  have he (a b : ℕ) : (!(decide (b < a))) = decide (a ≤ b) := by
    by_cases h : b < a
    · simp [h,not_le_of_gt h]
    · simp [h,le_of_not_gt h]
  simp only [he] at hh
  exact hh

theorem nat_eq : Fast (fun z : ℕ × ℕ => decide (z.1 = z.2)) := by
  have h : Fast (fun z : ℕ × ℕ => z) := fast_id
  have hh := nat_le.and (nat_le.comp (h.snd.pair h.fst))
  have he (a b : ℕ) : (decide (a ≤ b) && decide (b ≤ a)) = decide (a = b) := by
    apply Bool.eq_iff_iff.mpr
    simp [le_antisymm_iff]
  simp only [he] at hh
  exact hh

theorem sign : Fast (fun z : ℤ => decide (z < 0)) := by
  have h : Fast (fun z : ℤ => decide (z < 0) :: encodeNat z.natAbs) := fast_id (α:=ℤ)
  exact h.head

theorem magnitude : Fast Int.natAbs := by
  have h : Fast (fun z : ℤ => decide (z < 0) :: encodeNat z.natAbs) := fast_id (α:=ℤ)
  exact h.tail

theorem restore {α : Type} [Data α] {f : α → ℤ}
    (hs : Fast (fun a => decide (f a < 0))) (hm : Fast (fun a => (f a).natAbs)) :
    Fast f := by
  exact hs.cons (bits.comp hm)

def posPart (z : ℤ) : ℕ := if z < 0 then 0 else z.natAbs
def negPart (z : ℤ) : ℕ := if z < 0 then z.natAbs else 0

theorem positive : Fast posPart := by
  have h := sign.branch (fast_const (0:ℕ)) magnitude
  simp only [decide_eq_true_eq] at h
  exact h

theorem negative : Fast negPart := by
  have h := sign.branch magnitude (fast_const (0:ℕ))
  simp only [decide_eq_true_eq] at h
  exact h

theorem parts (z : ℤ) : (posPart z : ℤ) - negPart z = z := by
  unfold posPart negPart
  split_ifs <;> omega

theorem difference : Fast (fun t : ℕ × ℕ => (t.1 : ℤ) - t.2) := by
  apply restore
  · have he : (fun t : ℕ × ℕ => decide ((t.1 : ℤ) - t.2 < 0)) =
        (fun t => decide (t.1 < t.2)) := by
      funext t; simp
    rw [he]
    exact nat_lt
  · have he : (fun t : ℕ × ℕ => ((t.1 : ℤ) - t.2).natAbs) =
        (fun t => (t.1 - t.2) + (t.2 - t.1)) := by
      funext t; omega
    rw [he]
    have h : Fast (fun t : ℕ × ℕ => t) := fast_id
    exact nat_add.comp (nat_sub.pair (nat_sub.comp (h.snd.pair h.fst)))

theorem nat_cast : Fast (fun n : ℕ => (n:ℤ)) := by
  have h := difference.comp ((fast_id (α:=ℕ)).pair (fast_const 0))
  simpa using h

theorem int_abs : Fast (fun z : ℤ => |z|) := by
  have h := nat_cast.comp magnitude
  simpa using h

theorem int_neg : Fast (fun z : ℤ => -z) := by
  have h := difference.comp (negative.pair positive)
  have he (z : ℤ) : (negPart z : ℤ) - posPart z = -z := by
    rw [← neg_sub,parts]
  simp only [he] at h
  exact h

theorem int_add : Fast (fun z : ℤ × ℤ => z.1 + z.2) := by
  have h : Fast (fun z : ℤ × ℤ => z) := fast_id
  have hp := nat_add.comp ((positive.comp h.fst).pair (positive.comp h.snd))
  have hn := nat_add.comp ((negative.comp h.fst).pair (negative.comp h.snd))
  have hh := difference.comp (hp.pair hn)
  have he (a b : ℤ) :
      ((posPart a + posPart b : ℕ):ℤ) - (negPart a + negPart b : ℕ) = a+b := by
    push_cast
    linarith only [parts a,parts b]
  simp only [he] at hh
  exact hh

theorem int_sub : Fast (fun z : ℤ × ℤ => z.1 - z.2) := by
  have h : Fast (fun z : ℤ × ℤ => z) := fast_id
  have hh := int_add.comp (h.fst.pair (int_neg.comp h.snd))
  simpa only [sub_eq_add_neg] using hh

theorem int_lt : Fast (fun z : ℤ × ℤ => decide (z.1 < z.2)) := by
  simpa only [sub_neg] using sign.comp int_sub

theorem int_le : Fast (fun z : ℤ × ℤ => decide (z.1 ≤ z.2)) := by
  have h : Fast (fun z : ℤ × ℤ => z) := fast_id
  have hh := (int_lt.comp (h.snd.pair h.fst)).not
  have he (a b : ℤ) : (!(decide (b < a))) = decide (a ≤ b) := by
    by_cases h : b < a
    · simp [h,not_le_of_gt h]
    · simp [h,le_of_not_gt h]
  simp only [he] at hh
  exact hh

theorem int_eq : Fast (fun z : ℤ × ℤ => decide (z.1 = z.2)) := by
  have h : Fast (fun z : ℤ × ℤ => z) := fast_id
  have hh := int_le.and (int_le.comp (h.snd.pair h.fst))
  have he (a b : ℤ) : (decide (a ≤ b) && decide (b ≤ a)) = decide (a = b) := by
    apply Bool.eq_iff_iff.mpr
    simp [le_antisymm_iff]
  simp only [he] at hh
  exact hh

theorem int_mul : Fast (fun z : ℤ × ℤ => z.1 * z.2) := by
  have h : Fast (fun z : ℤ × ℤ => z) := fast_id
  have a := positive.comp h.fst
  have b := negative.comp h.fst
  have c := positive.comp h.snd
  have d := negative.comp h.snd
  have hp := nat_add.comp ((nat_mul.comp (a.pair c)).pair (nat_mul.comp (b.pair d)))
  have hn := nat_add.comp ((nat_mul.comp (a.pair d)).pair (nat_mul.comp (b.pair c)))
  have hh := difference.comp (hp.pair hn)
  have he (a b : ℤ) :
      ((posPart a * posPart b + negPart a * negPart b : ℕ):ℤ) -
        (posPart a * negPart b + negPart a * posPart b : ℕ) = a*b := by
    push_cast
    calc
      _ = ((posPart a : ℤ)-negPart a)*((posPart b : ℤ)-negPart b) := by ring
      _ = _ := by rw [parts,parts]
  simp only [he] at hh
  exact hh

end FourierSchur.EffectiveLibraryBinary

end
end

-- TM Eval Precision
section

/-! # A.6. The working precision and final shift are polynomial-time unary outputs -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMEval
open Computability Model Model.Generation SKEvaluate EffectiveLibraryBits EffectiveLibraryLoop
open EffectiveLibraryTime

variable {α : Type} [Data α]

theorem unary_const (n : ℕ) : Writes (size : α → ℕ) code (fun _ => unary n) :=
  fast_const (α := α) (unary n)

theorem fast_precision {x y : α → List Bool} (hx : Fast x) (hy : Fast y) :
    Fast (fun a => List.replicate (precision (x a).length (y a).length) false) := by
  have h := EffectiveLibraryArithmetic.add
    (EffectiveLibraryArithmetic.add (count hx) (EffectiveLibraryArithmetic.mul (unary_const 6) (count hy)))
    (unary_const 2)
  unfold Fast
  change Writes _ _ (fun a => (List.replicate (precision (x a).length (y a).length) false).map Γ'.bit)
  simp only [List.map_replicate]
  exact h

theorem fast_shift {q m : α → List Bool} (hq : Fast q) (hm : Fast m) :
    Fast (fun a => List.replicate (((q a).length + 6)*(m a).length) false) := by
  have h := EffectiveLibraryArithmetic.mul (EffectiveLibraryArithmetic.add (count hq) (unary_const 6)) (count hm)
  unfold Fast
  change Writes _ _ (fun a => (List.replicate (((q a).length + 6)*(m a).length) false).map Γ'.bit)
  simp only [List.map_replicate]
  exact h

end FourierSchur.TMEval

end
end
