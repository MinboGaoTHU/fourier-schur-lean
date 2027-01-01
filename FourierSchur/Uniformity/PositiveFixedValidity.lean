import FourierSchur.Uniformity.PositiveElementaryValues
import FourierSchur.SchurTransform.MultisetShuffles
import FourierSchur.TensorPowers.ControlledTransform
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.Interactions.PriceChecked

-- Small Uniform Chronology Positive Fixed Validity
section

/-! # Accuracy of the explicit local weights -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open scoped Classical
namespace PositiveFixed
open CBuildFixed CBuildFixedBound ElementaryFixed CFourNumeric CFourKernel
open CBuildFixedAnalytic (accuracy)
variable {L : ℕ} {x : Word L}

theorem exp_transfer (h : 32 ≤ size L) {y : ℝ} (hy : |y| ≤ ((2*L+3:ℕ):ℝ))
    (he : |Real.exp y| ≤ 3*size L) (hx : |val x-y| ≤ B L^80*ulp L) :
    |val (positiveExpWord L x) - Real.exp y| ≤ B L^82 * ulp L := by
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
  refine (abs_sub_le _ (Real.exp (val x)) _).trans ((add_le_add (positiveExpWord_close h hr) ht).trans ?_)
  rw [show 82 = 80+2 by decide,pow_add]
  have hk : 2+6*size L ≤ B L^2 := by nlinarith [base_small h]
  linarith only [le_mul_of_one_le_left hu.le (one_power L 80),
    mul_le_mul_of_nonneg_left hk (show 0 ≤ B L^80 * ulp L by positivity)]

theorem diagonal_error {m L : ℕ} (A : Sites m L) (i : Fin m) (c : Bool) (y : Word L)
    (hy : |val y - logSum A i (scale L c)| ≤ ((2:ℝ)^(1000*L^2))⁻¹) :
    |val (positiveExpWord L y) - Real.exp (logSum A i (scale L c))| ≤ ((2:ℝ)^(900*L^2))⁻¹ := by
  have hs := scale_bound A.geom.big c
  have ht : |val y - logSum A i (scale L c)| ≤ B L^80 * ulp L :=
    hy.trans_eq (ulp_power L (n:=80) (k:=20) rfl).symm
  exact (exp_transfer A.large (CFourExponent.argument_range A i hs)
    (exp_bound A i hs) ht).trans_eq (ulp_power L (n:=82) (k:=18) rfl)

open CFourCoeff (Deg)

theorem evaluate_zero {L : ℕ} (x : evalInput L) (hu : ∀ a, val (x.2.2 a) = 0) :
    val (evaluate L x) = 0 := by
  have h (a : Deg L) : (x.2.2 a).toInt = 0 := by
    have hv := hu a
    rw [val,div_eq_zero_iff] at hv
    exact_mod_cast hv.resolve_right (by positivity)
  simp [evaluate,summand,mul,h,val]

section
open CBuildFixedTerms CBuildFixedRows CFourSlots CFourPolynomial Interpolation

variable {m L : ℕ} (A : Sites m L) (i : Fin m) (t : Bool × Code L)

theorem eval_good {s : ℝ} (hs : |s| ≤ 1/2) (x : evalInput L)
    (hl : val x.1 = lower A t.1 i (rep A t.1 i t.2))
    (hd : val x.2.1 = gap A t.1 i (rep A t.1 i t.2) s)
    (hu : ∀ a : Deg L, val (x.2.2 a) = CFourLog.unit A i t a.val)
    (hr : rank t.1 (rep A t.1 i t.2) < rank t.1 i) :
    Good L 21 (evaluate L x) (CFourLog.evaluate A i s t) := by
  have hlog := positiveLogWord_good (x:=x.2.1) A.large (by rw [hd]; exact (separation A hr hs).1)
    (by rw [hd]; exact gap_upper A _ _ _ hs)
  rw [hd] at hlog
  have h₁ := Good.mul A.large hlog (unit_good A i t x hu (Nat.zero_le _)) (by decide)
  rw [log_eq]
  exact Good.sub A.large (h₁.raise (by decide : 6 ≤ 20)) (terms_good A i t hs x hl hd hu hr)
    (by decide)

theorem evaluate_error {m L : ℕ} (A : Sites m L) (i : Fin m) (t : Bool × Code L)
    {s : ℝ} (hs : |s| ≤ 1/2) (x : evalInput L)
    (hl : val x.1 = lower A t.1 i (rep A t.1 i t.2))
    (hd : val x.2.1 = gap A t.1 i (rep A t.1 i t.2) s)
    (hu : ∀ a : Deg L, val (x.2.2 a) = CFourLog.unit A i t a.val) :
    |val (evaluate L x) - CFourLog.evaluate A i s t| ≤ ((2:ℝ)^(2000*L^2))⁻¹ := by
  by_cases ht : (CFourLog.members A i t).Nonempty
  · obtain ⟨j,hj⟩ := ht
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hj
    have hne : j ≠ i := (Finset.mem_erase.mp hm).1
    subst t
    have hr := rep_before A (rank_lt.mpr ⟨hne,rfl⟩)
    have h := eval_good A i _ hs x hl hd hu hr
    exact (h.raise (by decide : 21 ≤ 60)).2.trans_eq (ulp_power L (n:=60) (k:=40) rfl)
  · have he := Finset.not_nonempty_iff_eq_empty.mp ht
    have hz (a : Deg L) : val (x.2.2 a) = 0 := by
      rw [hu]
      simp [CFourLog.unit,he,moment]
    rw [evaluate_zero x hz,CFourLog.bucket_sum,he]
    simp only [Finset.sum_empty,sub_zero,abs_zero]
    positivity

end

open ElementaryFixed (val)
open CFourKernel CFourNumeric CFourSlots CBuildFixed CBuildBase CBuildPower
open CBuildLists (Context Valid)
open CFourCoeff (Deg)
open Finset hiding val
variable {m L : ℕ} {A : Sites m L} {i : Fin m} {x : Context L}

open CBuildCorrect (live vacant grid)

theorem both (hx : Valid A i x) (c : Bool) (t : Bool × Code L) :
    |val (shifted L c t x) - CFourLog.evaluate A i (scale L c) t| ≤ ((2:ℝ)^(2000*L^2))⁻¹ ∧
    |val (center L t x) - CFourLog.evaluate A i 0 t| ≤ ((2:ℝ)^(2000*L^2))⁻¹ := by
  rcases t with ⟨b,s⟩
  have hz := (hx b).1
  have h := (hx b).2.2.1
  by_cases hl : s ≠ none ∧ ((x b).1.2 s).1 = true
  · have hu := args_unit c h hz hl.1 hl.2
    have hr := args_lower c h hz hl.1 hl.2
    exact ⟨evaluate_error A i (b,s) (scale_bound A.geom.big c) _ hr
      (args_gap c h hz hl.1 hl.2) hu,
      evaluate_error A i (b,s) (by norm_num : |(0:ℝ)| ≤ 1/2) (evalZero L b s (x b).1)
        hr (zero_gap h hz hl.1 hl.2) hu⟩
  have he := vacant hx b s hl
  have hz' := args_empty c b s (x b).1.1 (x b).1.2 (by
    by_cases he : s = none
    · exact .inl he
    · exact .inr (Bool.eq_false_iff.mpr fun h' => hl ⟨he,h'⟩))
  have eq₁ : val (shifted L c (b,s) x) = 0 := evaluate_zero _ hz'
  have eq₂ : val (center L (b,s) x) = 0 := evaluate_zero (evalZero L b s (x b).1) hz'
  simp only [eq₁,eq₂,CFourLog.bucket_sum,he,sum_empty,sub_zero,abs_zero]
  exact ⟨by positivity,by positivity⟩

theorem base_error (hx : Valid A i x) (c : Bool) :
    |val (base L c x) - Real.exp (logSum A i (scale L c))| ≤ ((2:ℝ)^(900*L^2))⁻¹ := by
  exact diagonal_error A i c _ (CBuildSum.aggregated A i c
    (fun t => shifted L c t x) (fun t => center L t x)
    (fun t => (both hx c t).1) (fun t => (both hx c t).2))

theorem coeff_error (hx : Valid A i x) (c b : Bool) {j : Fin m}
    (hj : rank b j < rank b i) (a : Deg L) :
    |val (coeff L c b (slot A b i j) a x) - CFourCoeff.raw A i c b j a| ≤
      ((2:ℝ)^(500*L^2))⁻¹ := by
  have hz := (hx b).1
  have h := (hx b).2.2.1
  have hl := live hx hj
  have hs := (CFourSlots.before A hj.le).mpr hj
  rw [coeff,if_neg hs,if_pos hl]
  refine raw_error A i c b hj a (argsRaw L c b (slot A b i j) x) (base_error hx c)
    (offset_eq (L_pos A.large) c b) ?_ ?_
  · exact (args_lower c h hz hs hl).trans (rep_lower A hj)
  · have he : gap A b i (rep A b i (slot A b i j)) (scale L c) =
        gap A b i j (scale L c) := by unfold gap; rw [rep_lower A hj]
    exact (args_gap c h hz hs hl).trans he

theorem empty (hx : Valid A i x) (c b : Bool) (s : Code L)
    (h : ∀ j, rank b j < rank b i → slot A b i j ≠ s) (a : Deg L) :
    coeff L c b s a x = 0 := by
  unfold coeff
  split
  · rfl
  rename_i hs
  split
  · rename_i hl
    obtain ⟨j,hj,he,_⟩ := (hx b).2.2.1.live hs hl
    exact False.elim (h j hj he)
  · rfl

theorem valid (A : Sites m L) (y : Fin m → Context L)
    (h : ∀ i, Valid A i (y i)) : CBuildModel.Valid A (weights y) := by
  constructor
  · intro i c
    rw [grid,one_div]
    exact (base_error (h i) c).trans (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 500*L^2 ≤ 900*L^2)))
  · intro i c b j hj a
    rw [grid,one_div]
    exact coeff_error (h i) c b hj a
  · intro i c b s he a
    simp [weights,empty (h i) c b s he,val]

end PositiveFixed
end FourierSchur.SmallUniform

end
end

-- Main Payload State
section

/-! The occupation labels of Figure 4, in the actual sequential register order. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.MainTensor
open Model NandCompiler BitCircuit
open TensorCall (header block fits)
open SchurFront (VariableInput)
open TensorPad (T Pairs)
open LinearOccupationParallel (Labels)
open scoped Classical
variable {l a : ℕ}

def labels (z : Labels (a*a)) :=
  SchurCode.pack (fun i => code (z i))

theorem labels_injective : Function.Injective (@labels a) := by
  intro z z' h
  have he := SchurCode.pack_injective h
  funext i
  exact Encoding.inj (congrFun he i)

variable [NeZero l]

def counts (ha : 2 ≤ a) (x : VariableInput l a) :=
  ∑ t : T l a, ∑ u : ↥(ShearEndAction.cutoff a l),
    TensorAction.compress (fits t.val) (TensorAction.active ha t) (block x t.val) u •
      ket (join (code (header t.val)) (labels (TensorShear.label u)))

variable [NeZero a]

def table (ha : 2 ≤ a) (x : VariableInput l a) :=
  ∑ t : T l a, ∑ μ : Pairs l a, TensorPayload.coeff ha x t μ •
    ket (join (code (header t.val))
      (labels (TensorRows.flat (TensorRows.counts (TensorPayload.source ha t μ)))))

theorem table_eq (ha : 2 ≤ a) (x : VariableInput l a) :
    table ha x = counts ha x := by
  refine Finset.sum_congr rfl fun t _ => ?_
  exact TensorMatch.sum_labels ha x t (fun v => ket (join (code (header t.val)) (labels v)))

end FourierSchur.MainTensor

end
end

-- Main Payload Stream
section

/-! Read the joint word directly. Its last row has only the zero letter on
the support of the compressed state, so its packed address is the sentinel.
The two joins below can therefore work without a separate length converter. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.MainTensor
open Model NandCompiler BitCircuit
open TensorCall (header block fits)
open SchurFront (VariableInput)
open TensorPad (T Pairs)
open LinearOccupationParallel (Labels)
open scoped Classical
variable {l a : ℕ}

open TensorBundle (row val)
open LabelConversion (slot coord)
open TensorRows (address address_mono address_freq totals flat)
open TensorPayload (source Support)

theorem pair_number (u : Fin ((a+1)*a)) :
    u.val = (val u).val + a*(row u).val := by
  have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply u)
  exact h.symm

theorem stream_number [NeZero l] [NeZero a] (ha : 2 ≤ a) (s : Support l a ha) (i : Fin l) :
    (s.val.2.val i).val = (address (source ha s.val.1 s.val.2) i).val := by
  obtain ⟨hr,hv⟩ := TensorPayload.valid ha s
  have ht := congrFun hr i
  rw [Function.comp_apply] at ht
  rw [pair_number,ht,TensorRows.address,source]
  by_cases hi : i.val < s.val.1.val.1.val
  · rw [TensorPad.tag_active _ _ _ hi,if_pos hi]
    rfl
  · have hz := (hv.1 i (le_of_not_gt hi)).2
    change (val (s.val.2.val i)).val = 0 at hz
    rw [TensorPad.tag_unused _ _ _ (le_of_not_gt hi),if_neg hi,hz,zero_add,Fin.val_last,
      Fin.val_last]

def flip (i : Fin (a*a)) := slot (coord i).2 (coord i).1

theorem flip_flip (i : Fin (a*a)) : flip (flip i) = i := by
  simp only [flip,LabelConversion.coord_slot,LabelConversion.slot_coord]

theorem stream_total (y : TensorRows.Source l a) (i : Fin (a*a)) :
    totals (TensorRows.bits (a*a)) (address y) (flip i) =
      flat (TensorRows.counts y) i := by
  simp only [totals,flip,address_freq,flat,TensorRows.counts]

end FourierSchur.MainTensor

end
end

-- Main Constant Window
section

/-! Dyadic support radius for the occupation oracle, with an effective integer exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
noncomputable section
open scoped Real
namespace FourierSchur.MainConstant
open Model Control BitCircuit
open A2TM (Small Exact)
open EffectiveLibraryBits (Data Fast fast_const)
open OccupationPreparation (step positive_step Fits family scale_bound)
open LinearOccupationSampling (count count_pos error midNo)
open LinearOccupationOracle (precision depth radix evaluator accuracy)
open LinearOccupationDAG (Aux Point)
open GridFlagAux (bitvec bitvec_code bitvec_toNat code_pack)
open ElementaryFixed (W C cv val quant)
variable {κ b p u : ℕ}

open GridAmplification (angle)
open LinearOccupationUniform (uniform)

def winPow (κ b : ℕ) := min (2*κ-1) (κ + b + Nat.clog 2 (3*κ) - 3)
def window (κ b : ℕ) := 2 ^ winPow κ b
def gain (κ b : ℕ) := 4 * (window κ b:ℝ) * step κ * Real.sin (angle (count κ b))
def initial (κ b : ℕ) := uniform (2*κ) (window κ b) (midNo κ)

theorem small_clog : Small (Nat.clog 2) := by
  have hs := SmallEraseTM.bits_small.comp (EffectiveLibraryBinary.nat_sub.comp
    ((EffectiveLibraryBits.fast_id (α:=ℕ)).pair (fast_const 1)))
  have he : (fun x : ℕ => SmallCycleControl.bits (x-1)) = Nat.clog 2 := by
    funext x
    change Nat.clog 2 (x-1+1) = _
    cases x <;> simp
  rwa [he] at hs

theorem winPow_small {α : Type} [Data α] {K B : α → ℕ} (hK : Small K) (hB : Small B) :
    Small (fun a => winPow (K a) (B a)) := by
  have h₁ := ((Small.const 2).mul hK).sub (Small.const 1)
  have h₂ := small_clog.comp ((Small.const 3).mul hK).binary
  have h₃ := ((hK.add hB).add h₂).sub (Small.const 3)
  have he (x y : ℕ) : min x y = x - (x - y) := by omega
  simp only [winPow,he]
  exact h₁.sub (h₁.sub h₃)

theorem window_fast {α : Type} [Data α] {K B : α → ℕ} (hK : Small K) (hB : Small B) :
    Fast (fun a => window (K a) (B a)) :=
  A2TMSqrt.power (winPow_small hK hB)

theorem window_bounds (hκ : 2 ≤ κ) (b : ℕ) :
    0 < window κ b ∧ window κ b ≤ midNo κ ∧ midNo κ + window κ b ≤ 2^(2*κ) := by
  have he : 2^(2*κ) = (2:ℕ)^(2*κ-1) * 2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have h : window κ b ≤ (2:ℕ)^(2*κ-1) :=
    Nat.pow_le_pow_right (by decide) (min_le_left _ _)
  unfold midNo
  rw [he]
  exact ⟨by unfold window; positivity,by omega,by omega⟩

end FourierSchur.MainConstant

end
end

-- Main Constant Scale
section

/-! Calibrating the dyadic window against the Gaussian spacing. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
noncomputable section
open scoped Real
namespace FourierSchur.MainConstant
open Model Control BitCircuit
open A2TM (Small Exact)
open EffectiveLibraryBits (Data Fast fast_const)
open OccupationPreparation (step positive_step Fits family scale_bound)
open LinearOccupationSampling (count count_pos error midNo)
open LinearOccupationOracle (precision depth radix evaluator accuracy)
open LinearOccupationDAG (Aux Point)
open GridFlagAux (bitvec bitvec_code bitvec_toNat code_pack)
open ElementaryFixed (W C cv val quant)
variable {κ b p u : ℕ}

theorem spacing (κ : ℕ) : step κ = √(2*π) / 2^κ := by
  rw [step,Grid.spacing,Nat.cast_pow,Nat.cast_ofNat,
    Real.sqrt_div (by positivity),mul_comm 2 κ,pow_mul,Real.sqrt_sq (by positivity)]

theorem root_bounds : 12 / 5 ≤ √(2*π) ∧ √(2*π) ≤ 8 / 3 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    linarith [Real.pi_gt_three]
  · rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · linarith [Real.pi_lt_d2]

def target (κ b : ℕ) := 2^(κ+b+Nat.clog 2 (3*κ)-3)

theorem target_eq (hκ : 2 ≤ κ) (b : ℕ) :
    (target κ b : ℝ) * step κ = ((2:ℝ)^b * 2^(Nat.clog 2 (3*κ)) * √(2*π)) / 8 := by
  have ht : 3 ≤ κ + b + Nat.clog 2 (3*κ) := by
    have := Nat.clog_pos (by decide : 1<2) (show 1 < 3*κ by omega)
    omega
  have he : (target κ b:ℝ)*8 = (2:ℝ)^κ * 2^b * 2^(Nat.clog 2 (3*κ)) := by
    rw [target,Nat.cast_pow,Nat.cast_ofNat,show (8:ℝ)=2^3 by norm_num,
      ← pow_add,Nat.sub_add_cancel ht,pow_add,pow_add]
  rw [spacing]
  field_simp
  nlinarith [congrArg (fun x:ℝ => x * √(2*π)) he]

theorem target_bounds (hκ : 2 ≤ κ) (b : ℕ) :
    9 / 10 * κ * (2:ℝ)^b ≤ target κ b * step κ ∧
    (target κ b:ℝ) * step κ ≤ 2 * (κ:ℝ) * 2^b ∧
    (κ ≤ 3 → (κ:ℝ) * (2:ℝ)^b ≤ target κ b * step κ) := by
  have h₁ := Nat.le_pow_clog (by decide : 1<2) (3*κ)
  have hp := Nat.pow_pred_clog_lt_self (by decide : 1<2) (show 1 < 3*κ by omega)
  have h₂ : (2:ℕ) ^ (Nat.clog 2 (3*κ)) ≤ 6 * κ := by
    have := Nat.clog_pos (by decide : 1<2) (show 1 < 3*κ by omega)
    rw [Nat.pred_eq_sub_one] at hp
    rw [← Nat.sub_add_cancel this,pow_succ]
    exact (Nat.mul_le_mul_right 2 hp.le).trans (by omega)
  have ht : (2:ℝ)^(Nat.clog 2 (3*κ)) ≤ 6 * κ := by exact_mod_cast h₂
  have hl : 3*(κ:ℝ) ≤ (2:ℝ)^(Nat.clog 2 (3*κ)) := by exact_mod_cast h₁
  rw [target_eq hκ]
  refine ⟨?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left
      (mul_le_mul hl root_bounds.1 (by norm_num) (by positivity)) (by positivity : 0 ≤ (2:ℝ)^b)]
  · linarith [mul_le_mul_of_nonneg_left
      (mul_le_mul ht root_bounds.2 (by positivity) (by positivity)) (by positivity : 0 ≤ (2:ℝ)^b)]
  · intro h
    have hl' : 4*(κ:ℝ) ≤ (2:ℝ)^(Nat.clog 2 (3*κ)) := by
      exact_mod_cast (show 4*κ ≤ 2^(Nat.clog 2 (3*κ)) by interval_cases κ <;> decide)
    linarith [show (0:ℝ) ≤ κ * (2:ℝ)^b by positivity,mul_le_mul_of_nonneg_left
      (mul_le_mul hl' root_bounds.1 (by norm_num) (by positivity)) (by positivity : 0 ≤ (2:ℝ)^b)]

theorem window_eq (hκ : 2 ≤ κ) (b : ℕ) :
    window κ b = min (midNo κ) (target κ b) := by
  have he : midNo κ = (2:ℕ)^(2*κ-1) := by
    unfold midNo
    rw [show 2^(2*κ) = (2:ℕ)^(2*κ-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    omega
  rw [window,winPow,he,target]
  by_cases h : 2*κ-1 ≤ κ+b+Nat.clog 2 (3*κ)-3
  · rw [min_eq_left h,min_eq_left (Nat.pow_le_pow_right (by decide) h)]
  · have h' := le_of_not_ge h
    rw [min_eq_right h',min_eq_right (Nat.pow_le_pow_right (by decide) h')]

theorem size_bound (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) :
    9 / 10 * κ * (2:ℝ)^b ≤ window κ b * step κ ∧
    (window κ b:ℝ) * step κ ≤ 2 * (κ:ℝ) * 2^b ∧
    (κ ≤ 3 → (κ:ℝ) * (2:ℝ)^b ≤ window κ b * step κ) := by
  have he : Even ((2:ℕ)^(2*κ)) := by
    rw [show 2*κ=(2*κ-1)+1 by omega,pow_succ]
    exact even_two.mul_left _
  have hπ : (midNo κ : ℝ) * step κ = π / step κ := Grid.spacing_radius he
  have hs := positive_step κ
  unfold Fits at fit
  push_cast at fit
  have h := target_bounds hκ b
  rw [window_eq hκ]
  rcases le_total (midNo κ) (target κ b) with hl|hl
  · rw [min_eq_left hl]
    have hm : (midNo κ:ℝ) * step κ ≤ target κ b * step κ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hs.le
    exact ⟨by linarith [show (0:ℝ) ≤ κ * (2:ℝ)^b by positivity],
      hm.trans h.2.1,fun _ => by linarith⟩
  · rw [min_eq_right hl]; exact h

end FourierSchur.MainConstant

end
end

-- Main Constant Sample
section

/-! Unchanged gain interval, midpoint accuracy and tail bound for the dyadic support. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
noncomputable section
open scoped Real
namespace FourierSchur.MainConstant
open Model Control BitCircuit
open A2TM (Small Exact)
open EffectiveLibraryBits (Data Fast fast_const)
open OccupationPreparation (step positive_step Fits family scale_bound)
open LinearOccupationSampling (count count_pos error midNo)
open LinearOccupationOracle (precision depth radix evaluator accuracy)
open LinearOccupationDAG (Aux Point)
open GridFlagAux (bitvec bitvec_code bitvec_toNat code_pack)
open ElementaryFixed (W C cv val quant)
variable {κ b p u : ℕ}
open Grid GridGaussian GridCenters GridWindow GridSampling GridAmplification
open OccupationPreparation GaussianPreparation MPSCoordinates LinearOccupationUniform

def signal (κ b : ℕ) (f : ℕ → ℕ → ℂ) (j k : ℕ) : ℂ :=
  (step κ:ℂ) / gain κ b * mask (window κ b) (midNo κ) j k * f j k

theorem window_tail (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) (hu : u+1 ≤ 2^b) :
    Real.exp (-((window κ b:ℝ)*step κ)^2/2) * 2^(u+1) ≤
      Real.exp 3 * tolerance κ ^ 2 := by
  have h₁ : 2 ≤ (κ:ℝ) := by exact_mod_cast hκ
  have h₂ : 1 ≤ (2:ℝ)^b := one_le_pow₀ (by norm_num)
  have h₃ : (u:ℝ)+1 ≤ (2:ℝ)^b := by exact_mod_cast hu
  let r := (window κ b:ℝ)*step κ
  let z := (κ:ℝ)*2^b
  have hz : 2*κ + ((u:ℝ)+1) ≤ 2*z+1 := by
    unfold z
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  have hr : 9/10*z ≤ r := by
    simpa only [z,r,mul_assoc] using (size_bound hκ fit).1
  have hr' : 2*κ + ((u:ℝ)+1) ≤ r^2/2 + 3 := by
    by_cases h : κ ≤ 3
    · have h' : z ≤ r := (size_bound hκ fit).2.2 h
      nlinarith [sq_nonneg (r-2)]
    · have h' : (4:ℝ) ≤ z :=
        (show (4:ℝ) ≤ κ by exact_mod_cast (show 4 ≤ κ by omega)).trans
          (le_mul_of_one_le_right (Nat.cast_nonneg _) h₂)
      nlinarith [sq_nonneg (r-3)]
  rw [tolerance, inv_pow, ← pow_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    mul_assoc, ← pow_add]
  have ht : (2:ℝ)^(u+1+κ*2) ≤ Real.exp ((u+1+κ*2:ℕ):ℝ) := by
    simpa only [← Real.exp_nat_mul, mul_one] using
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le (u+1+κ*2)
  refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  push_cast
  unfold r at hr'
  linarith

theorem gain_bound (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) :
    1/64 ≤ gain κ b ∧ gain κ b ≤ 1/4 := by
  have hcount := count_pos hκ b
  let p := count κ b
  let z := (κ:ℝ) * 2^b
  have hp : (p:ℝ) = 64*z := by unfold p count z; push_cast; ring
  have hz : 1 ≤ z :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ κ by omega))
      (one_le_pow₀ (by norm_num))
  have hs := positive_step κ
  have hu := size_bound hκ fit
  have ha := angle_bounds hcount
  obtain ⟨h₁,h₂⟩ := sin_bounds hcount
  change 0 ≤ Real.sin (angle p) at h₁
  change Real.sin (angle p) ≤ (p:ℝ)⁻¹ at h₂
  have hl : (1:ℝ)/(2*p+1) ≤ Real.sin (angle p) := by
    have h := Real.mul_abs_le_abs_sin (x := angle p)
      (by rw [abs_of_nonneg ha.1]; linarith [ha.2.1,Real.pi_pos])
    rw [abs_of_nonneg ha.1,abs_of_nonneg h₁] at h
    refine le_trans (le_of_eq ?_) h
    unfold GridAmplification.angle
    have hpos := Real.pi_pos
    field_simp
    ring
  have hL : 9/10*z ≤ window κ b * step κ := by simpa only [z,mul_assoc] using hu.1
  have hU : (window κ b:ℝ) * step κ ≤ 2*z := by rw [← mul_assoc]; exact hu.2.1
  unfold gain
  rw [mul_assoc 4]
  change _ ≤ 4*((window κ b:ℝ)*step κ) * Real.sin (angle p) ∧
    4*((window κ b:ℝ)*step κ) * Real.sin (angle p) ≤ _
  constructor
  · refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num))
      hl (by positivity) (by positivity))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left hU (by norm_num))
      h₂ h₁ (by positivity)).trans ?_
    rw [← div_eq_mul_inv,div_le_iff₀ (by rw [hp];linarith : (0:ℝ)<p)]
    linarith

theorem midpoint_error (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) {u : ℕ} (hu : u+1 ≤ 2^b) :
    ‖occupationState κ u - plane (2*κ) (fun j k =>
      (step κ:ℂ) * planeAt u (window κ b) (midNo κ) (step κ) j k)‖ ≤
      (16*(κ:ℝ)*2^b*2^b + 6) * step κ := by
  have hh := positive_step κ
  have hw := (size_bound hκ fit).2.1
  have hu' : (u:ℝ) + 1 ≤ (2:ℝ)^b := by exact_mod_cast hu
  let w := window κ b
  let h := step κ
  have hs : 2 * (w:ℝ) * h * (4*((u:ℝ)+1)*h) ≤ 16*κ*2^b*2^b*h := by
    rw [mul_assoc 2]
    have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ 2 by norm_num))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu' (show (0:ℝ) ≤ 4 by norm_num))
        hh.le) (by positivity) (by positivity)
    exact h₁.trans_eq (by unfold h; ring)
  have htail : Real.exp (-((w:ℝ)*h)^2/2) * 2^(u+1) ≤ (6*h)^2 := by
    have he : Real.exp 3 ≤ 6^2 := by
      rw [show (3:ℝ)=↑(3:ℕ)*1 by norm_num,Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le (show Real.exp 1 ≤ 3 by
        linarith [Real.exp_one_lt_d9]) 3).trans (by norm_num)
    rw [mul_pow (6:ℝ) h]
    exact (window_tail hκ fit hu).trans
      (mul_le_mul he (pow_le_pow_left₀ (tolerance_pos _).le
        (GaussianDeficit.spacing_parameters κ hκ).1 2) (sq_nonneg _) (by norm_num))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  unfold occupationState
  rw [plane_dist_sq]
  refine (plane_samples _ _ w (midNo κ) hh).trans ?_
  rw [← mul_pow]
  refine (add_le_add (pow_le_pow_left₀ (by unfold h; positivity) hs 2) htail).trans ?_
  unfold h
  nlinarith [show 0 ≤ (16*(κ:ℝ)*2^b*2^b*step κ)*(6*step κ) by positivity]

theorem sample_error (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) {u : ℕ} (hu : u+1 ≤ 2^b) (f : ℕ → ℕ → ℂ)
    (hf : ∀ j < 2^(2*κ), ∀ k < 2^(2*κ),
      ‖f j k - (gain κ b:ℂ) * wave u (mid (step κ) (GridWindow.index (midNo κ) j),
        mid (step κ) (GridWindow.index (midNo κ) k))‖ ≤ ((2:ℝ)^(2*κ))⁻¹) :
    ‖plane (2*κ) (signal κ b f) - occupationState κ u‖ ≤ error κ b := by
  let g := fun j k => (step κ:ℂ) * planeAt u (window κ b) (midNo κ) (step κ) j k
  let N := (2:ℝ)^(2*κ)
  have hN : 0 < N := by unfold N; positivity
  have hh := positive_step κ
  have hr := (gain_bound hκ fit).1
  have hpos : 0 < gain κ b := by linarith
  have hp : (step κ) / gain κ b ≤ 64 * step κ := by
    rw [div_le_iff₀ hpos]
    linarith [mul_le_mul_of_nonneg_left hr hh.le]
  have hpt (ij : Fin (2^(2*κ)) × Fin (2^(2*κ))) :
      ‖signal κ b f ij.1 ij.2 - g ij.1 ij.2‖ ≤ 64*step κ*N⁻¹ := by
    let i := ij.1.val
    let j := ij.2.val
    unfold signal g planeAt mask
    split
    · rw [mul_one]
      have hn : (gain κ b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      rw [show ∀ a c : ℂ, (step κ:ℂ)/gain κ b*a - step κ*c =
        (step κ:ℂ)/gain κ b*(a - (gain κ b:ℂ)*c) by intros; field_simp]
      rw [norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_pos hpos,abs_of_pos hh]
      exact mul_le_mul hp (hf i ij.1.isLt j ij.2.isLt) (norm_nonneg _) (by positivity)
    · simp only [mul_zero,zero_mul,sub_zero,norm_zero]
      positivity
  have hsum : ‖plane (2*κ) (signal κ b f) - plane (2*κ) g‖ ≤ 64 * step κ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [plane_dist_sq]
    refine (Finset.sum_le_sum fun ij _ => pow_le_pow_left₀ (norm_nonneg _) (hpt ij) 2).trans ?_
    rw [Finset.sum_const, Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    change N * N * _ ≤ _
    exact le_of_eq (by field_simp)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (plane (2*κ) g) _).trans ?_
  rw [norm_sub_rev (plane (2*κ) g)]
  refine (add_le_add hsum (midpoint_error hκ fit hu)).trans ?_
  unfold error
  linarith
end FourierSchur.MainConstant

end
end

-- Main Constant Root
section

/-! Integer square-root evaluation after binary rounding with explicit input precision. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
noncomputable section
open scoped Real
namespace FourierSchur.MainConstant
open Model Control BitCircuit
open A2TM (Small Exact)
open EffectiveLibraryBits (Data Fast fast_const)
open OccupationPreparation (step positive_step Fits family scale_bound)
open LinearOccupationSampling (count count_pos error midNo)
open LinearOccupationOracle (precision depth radix evaluator accuracy)
open LinearOccupationDAG (Aux Point)
open GridFlagAux (bitvec bitvec_code bitvec_toNat code_pack)
open ElementaryFixed (W C cv val quant)
variable {κ b p u : ℕ}

open A2TM (dyad quantize)
def eps (p : ℕ) := ((2:ℝ)^p)⁻¹

theorem e_pos (p : ℕ) : 0 < eps p := by unfold eps; positivity
theorem e_one (p : ℕ) : eps p ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
theorem e_mono {n p : ℕ} (h : n ≤ p) : eps p ≤ eps n :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem e_shift (p m : ℕ) : (2:ℝ)^m * eps (p+m) = eps p := by
  rw [eps,eps,pow_add]
  field_simp

theorem e_half (p : ℕ) : eps (p+1) + eps (p+1) = eps p := by
  rw [← two_mul,← pow_one (2:ℝ),e_shift]

def digits (p : ℕ) := 2*(p+1)+1
def root (p : ℕ) (x : ℝ) :=
  dyad (p+1+1) (A2TMSqrt.numerator (digits p) (p+1) (quantize (2*(p+1)) x))

theorem digits_small {α : Type} [Data α] {P : α → ℕ} (hp : Small P) :
    Small (fun a => digits (P a)) :=
  ((Small.const 2).mul (hp.add (Small.const 1))).add (Small.const 1)

theorem root_exact {α : Type} [Data α] {P : α → ℕ} {x : α → ℝ}
    (hp : Small P) (hx : Exact x) : Exact (fun a => root (P a) (x a)) := by
  have h := hp.add (Small.const 1)
  exact A2TM.exact_dyad (h.add (Small.const 1))
    (A2TMSqrt.fast (digits_small hp) h (hx.quantize ((Small.const 2).mul h)))

theorem sqrt_delta {x y d : ℝ} (hy : 0 ≤ y) (hd : 0 ≤ d) (h : |x-y| ≤ d^2) :
    |√x - √y| ≤ d := by
  have h₁ := Real.sqrt_nonneg y
  have h₂ := Real.sq_sqrt hy
  have h₃ := Real.sqrt_nonneg x
  rw [abs_le] at h ⊢
  rcases le_total 0 x with hx|hx
  · have h₄ := Real.sq_sqrt hx
    constructor
    · nlinarith [mul_nonneg h₃ hd]
    · nlinarith [mul_nonneg h₁ hd]
  · rw [Real.sqrt_eq_zero_of_nonpos hx]
    constructor <;> nlinarith

theorem root_error {x y : ℝ} (hy : 0 ≤ y) (h : |x-y| ≤ eps (digits p)) :
    |root p x - √y| ≤ eps p := by
  let d := 2*(p+1)
  let z := quantize d x
  have hq : |dyad (d+1) z - y| ≤ eps (p+1)^2 := by
    rw [eps,inv_pow,← pow_mul,mul_comm (p+1) 2]
    exact A2TM.quantize_error d h
  have hs := sqrt_delta hy (e_pos (p+1)).le hq
  exact (abs_sub_le _ (√(dyad (d+1) z)) _).trans
    ((add_le_add (A2TMSqrt.accuracy (d+1) (p+1) z) hs).trans_eq (e_half p))

end FourierSchur.MainConstant

end
end

-- Main Constant Series
section

/-! Uniform sine and exponential approximants, including a binary reflection count. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
noncomputable section
open scoped Real
namespace FourierSchur.MainConstant
open Model Control BitCircuit
open A2TM (Small Exact)
open EffectiveLibraryBits (Data Fast fast_const)
open OccupationPreparation (step positive_step Fits family scale_bound)
open LinearOccupationSampling (count count_pos error midNo)
open LinearOccupationOracle (precision depth radix evaluator accuracy)
open LinearOccupationDAG (Aux Point)
open GridFlagAux (bitvec bitvec_code bitvec_toNat code_pack)
open ElementaryFixed (W C cv val quant)
variable {κ b p u : ℕ}
open A2TM ElementarySeries
open DiscreteGaussianArithmetic (piHat pi_exact pi_error)
def argDenom (b : ℕ) : ℝ := 4 * (b:ℝ) + 2

def trig (b p : ℕ) : ℝ :=
  (expPoly (expTerms p 5) Complex.I Complex.imLm).eval (piHat p / argDenom b)

theorem trig_exact {α : Type} [Data α] {b p : α → ℕ} (hb : Fast b) (hp : Small p) :
    Exact (fun a => trig (b a) (p a)) := by
  have hn := hp.exp_terms (Small.const 5)
  have h4 : Exact (fun _ : α => (4:ℝ)) := by simpa using (Small.const (α:=α) 4).exact
  have hB : Exact (fun a => (b a:ℝ)) := by
    simpa using Exact.integer (EffectiveLibraryBinary.nat_cast.comp hb)
  have hd := (h4.mul hB).add Exact.two
  exact (sine hn).value hn (fun _ => degree_exp (by unfold expTerms; omega) _ _)
    ((pi_exact hp).div hd)

theorem trig_error (b p : ℕ) :
    |trig b p - Real.sin (π / argDenom b)| ≤ 2 * ((2:ℝ)^p)⁻¹ := by
  have hd : 1 ≤ argDenom b := by
    unfold argDenom
    linarith [show 0 ≤ (b:ℝ) by positivity]
  have hdp : 0 < argDenom b := by linarith
  have ht : ((2:ℝ)^p)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have ha := pi_error p
  have hr : |piHat p / argDenom b| ≤ (↑(5:ℕ):ℝ) := by
    rw [abs_div,abs_of_pos hdp]
    refine (div_le_self (abs_nonneg _) hd).trans ?_
    rw [abs_le] at ha ⊢
    push_cast
    constructor <;> linarith [Real.pi_pos,Real.pi_le_four]
  have he : |trig b p - Real.sin (piHat p / argDenom b)| ≤ ((2:ℝ)^(p+1))⁻¹ := by
    unfold trig
    generalize piHat p / argDenom b = x at hr ⊢
    have h := projection_error p 5 Complex.I Complex.imLm Complex.abs_im_le_norm
      (x:=x) (by simpa [norm_mul] using hr)
    rw [mul_comm Complex.I, Complex.exp_mul_I] at h
    simpa [Complex.imLm,← Complex.ofReal_sin,← Complex.ofReal_cos] using h
  rw [two_mul]
  refine (abs_sub_le _ (Real.sin (piHat p / argDenom b)) _).trans (add_le_add
    (he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))) ?_)
  refine (Real.abs_sin_sub_sin_le _ _).trans ?_
  rw [← sub_div,abs_div,abs_of_pos hdp]
  exact (div_le_self (abs_nonneg _) hd).trans ha

def expo (u p : ℕ) :=
  (expPoly (expTerms p u) 1 Complex.reLm).eval (-(u:ℝ))

theorem expo_exact {α : Type} [Data α] {U P : α → ℕ}
    (hu : Small U) (hp : Small P) : Exact (fun a => expo (U a) (P a)) := by
  have hn := hp.exp_terms hu
  exact (exponential hn).value hn (fun _ => degree_exp (by unfold expTerms; omega) _ _)
    hu.exact.neg

theorem expo_error (u p : ℕ) : |expo u p - Real.exp (-u)| ≤ eps p := by
  have h := projection_error p u 1 Complex.reLm Complex.abs_re_le_norm
    (x:=-(u:ℝ)) (by simp)
  apply le_trans _ (e_mono (show p ≤ p+1 by omega))
  rw [one_mul,← Complex.ofReal_exp] at h
  exact h

end FourierSchur.MainConstant

end
end
