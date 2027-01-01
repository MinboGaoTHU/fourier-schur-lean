import FourierSchur.Permutations.RegisterInitialization
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.CollectiveSwaps.Paths
import FourierSchur.Interactions.WindowMarks
import FourierSchur.Uniformity.AlphabetSupport
import FourierSchur.Recursion.PermutationCallsBill
import FourierSchur.PulseCircuits.RegisterLoadingFrontTM
import FourierSchur.CircuitPrimitives.PermutationNetworkPair

-- Permutation Preparation Init Error
section

/-! Norm control at the physical output of the concrete routing circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationPreparation
open Model NandCompiler
open InitLayout (Input Index)
open InitLaunch (Domain)
open InitPacking (Out addr)
open Tableaux (Word)
open FourierSchur.PermutationPreparation.Order (convert convert_in convert_out)
open RowHalvingPrint (pairBits enc state)
open scoped Classical Matrix
variable {M d r v N : ℕ}

def routeColumn (hm : 2≤M) (hd : 2≤d) :=
  column hd (convert hm hd).2 (convert_in hm hd) (convert_out hm hd)

theorem route_at (hm : 2≤M) (hd : 2≤d) (z : Index M) (x : Word z.1.val d) :
    routeColumn hm hd (addr ⟨z,x⟩) =
      run (convert hm hd).2 (ReachPad (convert_in hm hd) (ket (entry hd z x))) := by
  by_cases hi : Function.Injective x
  · rw [Order.convert_run hm hd z x hi]
    rcases z with ⟨k,g⟩
    simp only [routeColumn,addr,InitFlag.label,if_pos hi,column]
  · rcases z with ⟨k,g⟩
    simp only [routeColumn,addr,InitFlag.label,if_neg hi,column,if_true]

theorem route_input (hm : 2≤M) (hd : 2≤d) (a : Input M) :
    ∑ z, (InitCoherent.start M d *ᵥ a.val) z • routeColumn hm hd z =
      run (convert hm hd).2 (ReachPad (convert_in hm hd) (sample hd a)) := by
  simp only [Matrix.mulVec,dotProduct,Finset.sum_smul]
  rw [Finset.sum_comm]
  change _ = run (convert hm hd).2 (ReachPad (convert_in hm hd)
    (∑ z : Index M, a.val z • ∑ x : Word z.1.val d,
      InitFlag.amplitude z.1.val d • (ket (entry hd z x) : Space (short M d))))
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [InitPacking.entry,Finset.sum_mul,Finset.sum_smul,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ite_mul,zero_mul,ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,
    if_true,mul_comm (InitFlag.amplitude _ _),mul_smul,route_at]

theorem route_target (hm : 2≤M) (hd : 2≤d) (hr : r≤d) (a : Domain M r v) :
    ∑ z, (InitCoherent.target M d *ᵥ a.val.val) z • routeColumn hm hd z =
      ReachPad (convert_out hm hd) (state hd hr 1 a) := by
  rw [InitPromise.coefficients a.property hr,state,SignPost.load_eq,map_sum,
    Fintype.sum_sigma,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sum_type]
  simp [InitPromise.clean,HalfOverlap.image,Coherent.block_action,InitFlag.clean,
    routeColumn,column]

theorem route_error (hm : 2≤M) (hd : M≤d) (hr : r≤d) (a : Domain M r v) :
    ‖run (convert hm (hm.trans hd)).2
          (ReachPad (convert_in hm (hm.trans hd)) (sample (hm.trans hd) a.val)) -
        ReachPad (convert_out hm (hm.trans hd)) (state (hm.trans hd) hr 1 a)‖ ≤
      4*(M:ℝ)/Real.sqrt d := by
  let u := (InitCoherent.start M d - InitCoherent.target M d) *ᵥ a.val.val
  have hu : ‖WithLp.toLp 2 u‖ ≤ 2*(M:ℝ)/Real.sqrt d := by
    have he := InitPacking.error (by omega) hd a.val
    rw [InitPacking.difference,Coherent.load_norm] at he
    exact he
  rw [← route_input hm (hm.trans hd) a.val,← route_target hm (hm.trans hd) hr a,
    ← Finset.sum_sub_distrib]
  have hc := column_norm (hm.trans hd) (convert hm (hm.trans hd)).2
    (convert_in hm (hm.trans hd)) (convert_out hm (hm.trans hd)) u
  have he : ‖∑ z, u z • routeColumn hm (hm.trans hd) z‖ ≤ 4*(M:ℝ)/Real.sqrt d :=
    hc.trans ((mul_le_mul_of_nonneg_left hu (by norm_num)).trans_eq (by ring))
  simpa only [u,Matrix.sub_mulVec,Pi.sub_apply,sub_smul] using he

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Pair TM
section

/-! Printing both halves of the reversible routing circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.PermutationPreparation.Order
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits
open RowHalvingPrint (pairBits pairBits_fast)
open InteractionLayerNext (Printed)
variable {f g : ℕ → ℕ}

theorem finish_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    BinaryPrinted (fun j => finish (hn j) (hd j)) := by
  have hw := pvFrameSpan_fast hf hg
  have hu := nplus hg hf
  have hs := digitLength_fast hf hu
  have hp := fun j => pvFits (hd j) (f j)
  have ht := fun j => pvSpectator_pos (hn j) (g j)
  have hb := digit_function_fast.comp hf
  have hh := BinaryPrinted.fst (fun j => pvHead_pos (hn j))
    (fun j => bundle (f j) (g j+f j))
  have hk := (forward_print hf hu hn hp).comp
    (BinaryPrinted.snd hb (fun j => bundle_pos (hn j) (g j))) hw (bundle_fast hf hu)
  have ha := (BinaryPrinted.fst ht (fun j => digitLength (f j) (g j+f j))).comp
    hk hw (nplus hs hs)
  have hc := (BinaryPrinted.snd hs ht).comp hk hw (nplus hs hs)
  have he := pvRewrite_print hf hu hg hn hd false
  exact (he.comp (hh.pair ha hw hb) hw (pvSourceSpan_fast hf hu)).pair
    (he.comp (hh.pair hc hw hb) hw (pvSourceSpan_fast hf hu)) hw (pvSourceSpan_fast hf hg)

theorem recover_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    BinaryPrinted (fun j => recover (hn j) (hd j)) := by
  have hw := pairBits_fast hf hg
  have hs := pvSourceSpan_fast hf hg
  have hu := nplus hg hf
  have hp := fun j => pvFits (hd j) (f j)
  have hb := digit_function_fast.comp hf
  have hy := fun j => side_pos (hn j) (g j)
  have hl := BinaryPrinted.fst hy (fun j => pvSourceSpan (f j) (g j))
  have hr := BinaryPrinted.snd hs hy
  have hh := (BinaryPrinted.fst (fun j => pvHead_pos (hn j))
    (fun j => digitLength (f j) (g j))).comp hl hw hs
  have hx := (BinaryPrinted.snd hb (fun j => pvSpectator_pos (hn j) (g j))).comp
    (pvRewrite_print hf hg hu hn hp true) hs (pvSourceSpan_fast hf hu)
  have ha := (hx.comp hl hw hs).pair (hx.comp hr hw hs) hw (digitLength_fast hf hu)
  exact hh.pair ((backward_print hf hu hn hp).comp ha hw (both_fast hf hu)) hw hb

theorem convert_printed (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    Printed (fun j => convert (hn j) (hd j)) := by
  have hp := short_fast hf hg
  have hw := pairBits_fast hf hg
  have hu := pvFrameSpan_fast hf hg
  have ha := (finish_print hf hg hn hd).comp (raise_print hf hg hn hd) hp hu
  have hb := (lower_print hf hg hn hd).comp (recover_print hf hg hn hd) hw hu
  have hc := codec_print hp hw ha hb
  exact ⟨bridgeRoom_fast hp hw ha hb, hc, TMAdjoint.uniform_dagger hc⟩

end FourierSchur.PermutationPreparation.Order

end
end

-- Permutation Preparation Init Machine
section

/-! The first physical circuit of Algorithm 5.3, driven by the same job key
as all subsequent rounds. All gates, including their dagger, have the TM
printer of Definition 2.1. The output error includes every collision. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationPreparation
open Model SmallUniform SmallEraseTM EffectiveLibraryBits
open InteractionLayerNext (Printed chain chain_printed)
open RowHalvingPrint (explicitJ state small_clog)
open RowHalvingScale (base)
open PermutationNetwork (job)
open RowRecursionPrice (tolerance)
open RecursiveCompiler (Maps)
open InitLaunch (Domain)
open InitSchedule (size precision fits)
variable {M d L r v A : ℕ} {f g : ℕ → ℕ}

def initializer (hm : 2≤M) (hd : 2≤d) : Σ n, Circuit n :=
  chain ⟨room M d d, prepare hm hd d⟩ (Order.convert hm hd)

theorem initializer_printed (hf : Fast f) (hg : Fast g)
    (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    Printed (fun j => initializer (hn j) (hd j)) := by
  have hp := prepare_print hf hg hg hn hd
  exact chain_printed (U:=fun j => ⟨room (f j) (g j) (g j),prepare (hn j) (hd j) (g j)⟩)
    ⟨room_fast hf hg hg,hp,TMAdjoint.uniform_dagger hp⟩ (Order.convert_printed hf hg hn hd)

theorem initializer_run (hm : 2≤M) (hd : M≤d) (hr : r≤d) (x : Domain M r v) :
    Maps (initializer hm (hm.trans hd)) (InitWires.src x.val)
      (state (hm.trans hd) hr 1 x) (5*(M:ℝ)/Real.sqrt d) := by
  have ha : Maps ⟨room M d d,prepare hm (hm.trans hd) d⟩
      (InitWires.src x.val) (sample (hm.trans hd) x.val) ((M:ℝ)*(1/(d:ℝ))) :=
    ⟨room_in M d d,room_out M d d,prepare_run hm _ (by omega) x.val⟩
  have hb : Maps (Order.convert hm (hm.trans hd))
      (sample (hm.trans hd) x.val) (state (hm.trans hd) hr 1 x) (4*(M:ℝ)/Real.sqrt d) :=
    ⟨Order.convert_in hm _,Order.convert_out hm _,route_error hm hd hr x⟩
  apply (ha.seq hb).weaken
  have hn : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1≤d)
  have hh : Real.sqrt d ≤ (d:ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have ht : (M:ℝ)/d ≤ M/Real.sqrt d :=
    div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (by linarith)) hh
  rw [← mul_div_assoc,mul_one]
  exact (add_le_add ht le_rfl).trans_eq (by ring)

theorem accuracy (hl : 2≤L) (hf : fits M (precision A L) d) :
    5*(M:ℝ)/Real.sqrt d ≤ tolerance A L := by
  have hL : (2:ℝ) ≤ L := by exact_mod_cast hl
  have hq : ((A:ℝ)+2)*L ≤ (precision A L:ℝ)*Real.log 2 := by
    have hh : (1:ℝ)/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have h₁ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (precision A L))
    have h₂ : 2*((A:ℝ)+2)*L ≤ (precision A L:ℝ) := Nat.le_ceil _
    linarith only [h₁,h₂]
  have he : 5 ≤ Real.exp (L:ℝ) := by
    nlinarith [Real.quadratic_le_exp_of_nonneg (by positivity : 0≤(L:ℝ))]
  unfold fits at hf
  rw [← Real.exp_log (show (0:ℝ)<2 by norm_num),← Real.exp_nat_mul,← Real.exp_neg] at hf
  have ht := hf.trans (Real.exp_le_exp.mpr (neg_le_neg hq))
  rw [show -(((A:ℝ)+2)*L) = -(((A:ℝ)+1)*L) - L by ring,Real.exp_sub] at ht
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ)≤5)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact mul_le_mul_of_nonneg_left he (Real.exp_pos _).le

def alphabet (L M r A : ℕ) := size (base L r) (explicitJ L M r A)

def circuit (M d : ℕ) := initializer (le_max_left 2 M) (le_max_left 2 d)

theorem circuit_eq (hm : 2≤M) (hd : 2≤d) : circuit M d = initializer hm hd := by
  unfold circuit
  simp only [max_eq_right hm,max_eq_right hd]

def capacity (z : ℕ) := z.unpair.2.unpair.1
def dimension (z : ℕ) :=
  alphabet (Nat.clog 2 z.unpair.1.unpair.1) (capacity z)
    z.unpair.2.unpair.2.unpair.1 (Nat.clog 2 z.unpair.1.unpair.2)

theorem dimension_fast : Fast dimension := by
  have q := TMPair.unpair.comp TMPair.unpair.fst
  have w := TMPair.unpair.comp TMPair.unpair.snd
  have u := TMPair.unpair.comp w.snd
  have l := small_clog.comp q.fst
  have a := small_clog.comp q.snd
  have j := RowHalvingPrint.explicitJ_small l w.fst u.fst a
  exact nprod (A2TMSqrt.power j) (RowHalvingPrint.base_fast l.binary u.fst)

def machine (z : ℕ) := circuit (capacity z) (dimension z)

theorem machine_printed : Printed machine := by
  have hm : Fast capacity := (TMPair.unpair.comp TMPair.unpair.snd).fst
  exact initializer_printed (max_fast (fast_const 2) hm) (max_fast (fast_const 2) dimension_fast)
    (fun _ => le_max_left _ _) (fun _ => le_max_left _ _)

theorem machine_job (L M r v A i : ℕ) :
    machine (job L M r v A i) = circuit M (alphabet L M r A) := by
  simp only [machine,capacity,dimension,job,Nat.unpair_pair,Nat.clog_pow 2 _ (by decide)]

theorem big (L M A : ℕ) (hr : 0<r) : M≤alphabet L M r A :=
  (RowHalvingPrint.schedule L M r A hr).2.2.2.1

theorem start (hm : 2≤M) (hr : 0<r) (hs : r≤M) (i : ℕ) (hl : 2≤L)
    (A : ℕ) (x : Domain M r v) :
    Maps (machine (job L M r v A i)) (InitWires.src x.val)
      (state (hm.trans (big L M A hr)) (hs.trans (big L M A hr)) 1 x) (tolerance A L) := by
  have hd := big L M A hr
  rw [machine_job,circuit_eq hm (hm.trans hd)]
  exact (initializer_run hm hd (hs.trans hd) x).weaken
    (accuracy hl (RowHalvingPrint.schedule L M r A hr).2.1)

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Price
section

/-! Concrete charges for the permutation initializer. The common bound
uses the initial digit width, including the largest padded alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.PermutationPreparation
open Model SmallUniform
open SmallValid (bits)
open Order (head)
variable {M d b a c : ℕ}

def volume (M b : ℕ) := M*(b+1)^3

theorem volume_large (M b : ℕ) : M ≤ volume M b :=
  Nat.le_mul_of_pos_right _ (by positivity)

theorem repeat_bound (M : ℕ) (h : a ≤ c*(b+1)) : a*M ≤ c*volume M b :=
  (Nat.mul_le_mul_right M (h.trans (Nat.mul_le_mul_left c (Nat.le_self_pow (by decide : 3≠0) _)))).trans_eq
    (by unfold volume;ring)

theorem frame_bound (hm : 2≤M) (ht : head M ≤ b) : frameSize M ≤ 5*volume M b := by
  have hu : 5*M*head M ≤ 5*volume M b :=
    (show 5*M*head M = 5*head M*M by ring).trans_le (repeat_bound _ (by omega))
  exact (FourierCode.wires_le (by omega : 1≤M)).trans hu

theorem data_bound (M : ℕ) (hw : bits d ≤ b) : dataSize M d ≤ volume M b :=
  Nat.mul_le_mul_left M ((hw.trans (Nat.le_succ b)).trans (Nat.le_self_pow (by decide) _))

theorem cut_bound (ht : head M ≤ b) (hw : bits d ≤ b) :
    pvCutFee M d * M ≤ 11*volume M b := by
  apply repeat_bound
  unfold pvCutFee
  unfold head at ht
  omega

theorem crop_bound (hm : 2≤M) (ht : head M ≤ b) :
    pvCutFee M (M+1) * (M*4+1) ≤ 55*volume M b := by
  have he := cut_bound ht ht
  exact (Nat.mul_le_mul_left _ (by omega : M*4+1 ≤ M*5)).trans
    (by rw [← Nat.mul_assoc]; omega)

theorem sort_bound (hm : 2≤M) (ht : head M ≤ b) (ha : a≤b) (hc : c≤b) :
    stableCost M a c ≤ 75*volume M b := by
  have he : joinMass M a c ≤ 3*volume M b := by
    have hu : a+c+bits (M+1)+1 ≤ 3*(b+1) := by unfold head at ht; omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left M hu)
      (Nat.pow_le_pow_left (ht.trans (show b≤b+1 from Nat.le_succ b)) 2)).trans_eq (by unfold volume;ring)
  exact (stableCost_bound hm _ _).trans (by omega)

theorem sizes (hm : 2≤M) (hd : 2≤d) (hb : d+M ≤ 2^b) :
    head M ≤ b ∧ bits d ≤ b ∧ bits (d+M) ≤ b ∧ SmallCycleControl.bits d ≤ b :=
  ⟨Nat.clog_le_of_le_pow (by omega : M+1≤2^b),Nat.clog_le_of_le_pow (by omega : d≤2^b),
    Nat.clog_le_of_le_pow hb,Nat.clog_le_of_le_pow (by omega : d+1≤2^b)⟩

theorem insert_budget (hm : 2≤M) (hd : 2≤d) (hb : d+M≤2^b) :
    fillRoom M d ≤ 30*volume M b ∧ (insert hm hd).length ≤ 160*volume M b := by
  obtain ⟨ht,hw,_⟩ := sizes hm hd hb
  have hf := frame_bound hm ht
  have hx := data_bound M hw
  have hc := cut_bound ht hw
  have hm' := volume_large M b
  have ha : short M d ≤ 6*volume M b := by unfold short; omega
  have hz : long M d ≤ 7*volume M b := by unfold long; omega
  constructor
  · unfold fillRoom
    omega
  apply (codec_fee (fill hm hd) (drop hm hd)).trans
  change 12*((0+(pvCutFee M d*M+0))+(0+(0+0))) + short M d + 2*long M d ≤ _
  omega

theorem digit_budget (hm : 2≤M) (hd : 2≤d) (hb : d+M≤2^b) :
    digitRoom M d d + (digits (by omega : 0<M) d d).length ≤ 50000000*volume M b := by
  obtain ⟨_,hw,_,hq⟩ := sizes hm hd hb
  have hx := data_bound M hw
  have hh := fisherDigit_rate (show 0<InitUniform.w d from Nat.clog_pos (by decide) hd) d
  rw [show exprCap fisherExpr = 336 by rfl] at hh
  have ht : InitUniform.w d + SmallCycleControl.bits d + 1 ≤ 2*(b+1) := by
    change bits d + SmallCycleControl.bits d + 1 ≤ _
    omega
  have hs : (InitUniform.w d + SmallCycleControl.bits d + 1)^2 ≤ 4*(b+1)^3 := by
    apply (Nat.pow_le_pow_left ht 2).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have h := Nat.mul_le_mul_left M (hh.trans (Nat.mul_le_mul_left _ hs))
  rw [Nat.mul_add,Nat.mul_left_comm M (4000+30000*336),Nat.mul_left_comm M 4] at h
  have hv := Nat.le_mul_of_pos_left (fisherDigitWidth (InitUniform.w d) d) (by omega : 0<M)
  rw [digits,tape_length]
  change dataSize M d + dataSize M d + fisherDigitWidth (InitUniform.w d) d +
      M * (fisherDigit (InitUniform.w d) d).length ≤ _
  unfold volume at *
  omega

theorem prepare_budget (hm : 2≤M) (hd : 2≤d) (hb : d+M≤2^b) :
    (prepare hm hd d).length + 6*room M d d ≤ 400000000*volume M b := by
  have hu := digit_budget hm hd hb
  obtain ⟨hh,hg⟩ := insert_budget hm hd hb
  have hf := frame_bound hm (sizes hm hd hb).1
  rw [prepare,List.length_append,List.length_append,dagger_cost,SchurControl.length,
    widen_length,widen_length]
  unfold room spare
  omega

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Charge
section

/-! The two classical maps used by the clean reversible conversion are
charged in full, including repeated subexpressions after pairing. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6900
noncomputable section
namespace FourierSchur.PermutationPreparation.Order
open Model SmallUniform SmallValid
open RowHalvingPrint (pairBits)
variable {n d b : ℕ}

abbrev cuts (n d : ℕ) := pvCutFee n d * n
abbrev frameFee (n : ℕ) := pvCutFee n (n+1)*(n*4+1)

theorem raise_count (hn : 2≤n) (hd : 2≤d) :
    (raise hn hd).count = cuts n (d+n) + frameFee n := by
  change (0+((((0+0)+(0+cuts n (d+n)))+0)+0)) + (0+(0+frameFee n)) = _
  omega

theorem lower_count (hn : 2≤n) (hd : 2≤d) :
    (lower hn hd).count = frameFee n + cuts n d := by
  change (0+(0+frameFee n)) + ((0+0)+(((0+(0+0))+(0+cuts n d))+0)) = _
  omega

theorem scatter_count (hn : 2≤n) (hd : 2≤d) :
    (forward hn hd).count = 2 + payloadFee n d := by
  change ((0+(0+2))+payloadFee n d)+0 = _
  omega

theorem reconstruct_count (hn : 2≤n) (hd : 2≤d) :
    (backward hn hd).count = 2*keyFee n d + payloadFee n (n+1) + 2 := by
  change 0+((((0+keyFee n d)+(0+keyFee n d))+payloadFee n (n+1))+2) = _
  omega

theorem finish_count (hn : 2≤n) (hd : 2≤d) :
    (finish hn hd).count = 2*(2 + payloadFee n (d+n) + cuts n d) := by
  let f := (forward hn (pvFits hd n)).count
  change ((0+((0+f)+0))+(0+cuts n d)) + ((0+((0+f)+0))+(0+cuts n d)) = _
  rw [show f = _ from scatter_count hn (pvFits hd n)]
  omega

theorem recover_count (hn : 2≤n) (hd : 2≤d) :
    (recover hn hd).count =
      2*cuts n (d+n) + (2*keyFee n (d+n) + payloadFee n (n+1) + 2) := by
  let f := (backward hn (pvFits hd n)).count
  let a := 0+((0+cuts n (d+n))+0)
  change (0+0)+((a+a)+f) = _
  rw [show f = _ from reconstruct_count hn (pvFits hd n)]
  unfold a
  omega

theorem map_budget (hn : 2≤n) (hd : 2≤d) (hb : d+n≤2^b) :
    (send hn hd).count + (undo hn hd).count ≤ 600*volume n b := by
  obtain ⟨ht,hw,hu,_⟩ := sizes hn hd hb
  have ha : frameFee n ≤ 55*volume n b := crop_bound hn ht
  have hc : cuts n d ≤ 11*volume n b := cut_bound ht hw
  have he : cuts n (d+n) ≤ 11*volume n b := cut_bound ht hu
  have hs : payloadFee n (d+n) ≤ 75*volume n b := sort_bound hn ht ht hu
  have ht' : payloadFee n (n+1) ≤ 75*volume n b := sort_bound hn ht ht ht
  have hk : keyFee n (d+n) ≤ 75*volume n b := sort_bound hn ht hu (Nat.zero_le _)
  have hv := volume_large n b
  change ((raise hn hd).count + (finish hn hd).count) +
    ((recover hn hd).count + (lower hn hd).count) ≤ _
  rw [raise_count,finish_count,recover_count,lower_count]
  omega

theorem convert_budget (hn : 2≤n) (hd : 2≤d) (hb : d+n≤2^b) :
    (convert hn hd).2.length + 6*(convert hn hd).1 ≤ 12000*volume n b := by
  have hc := map_budget hn hd hb
  obtain ⟨ht,hw,_⟩ := sizes hn hd hb
  have hf := frame_bound hn ht
  have hx := data_bound n hw
  have hy : head n ≤ volume n b :=
    (ht.trans (Nat.le_succ b)).trans ((Nat.le_self_pow (by decide : 3≠0) _).trans
      (Nat.le_mul_of_pos_left _ (by omega : 0<n)))
  have ha : short n d ≤ 6*volume n b := by unfold short;omega
  have hz : pairBits n d ≤ 4*volume n b := by
    change head n + dataSize n d + (head n + dataSize n d) ≤ _
    omega
  have hv := volume_large n b
  exact (Nat.add_le_add_right (codec_fee (send hn hd) (undo hn hd))
    (6*bridgeRoom (send hn hd) (undo hn hd))).trans (by unfold bridgeRoom; omega)

end FourierSchur.PermutationPreparation.Order

end
end

-- Permutation Preparation Init Bill
section

/-! Resource bound on the same circuit printed and run in the initializer. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.PermutationPreparation
open Model InteractionLayerNext PermutationNetwork
open RowHalvingPrint (initialWidth)
variable {M d L r v A b : ℕ}

theorem initializer_budget (hm : 2≤M) (hd : 2≤d) (hb : d+M≤2^b) :
    (initializer hm hd).2.length + 6*(initializer hm hd).1 ≤ 10^10*volume M b := by
  have ha := prepare_budget hm hd hb
  have hc := Order.convert_budget hm hd hb
  rw [initializer,chain_length,chain_width]
  change (prepare hm hd d).length + (Order.convert hm hd).2.length +
    6*max (room M d d) (Order.convert hm hd).1 ≤ _
  omega

theorem machine_budget (hm : 2≤M) (hr : 0<r) (L v A i : ℕ) :
    let u := machine (job L M r v A i)
    u.2.length + 6*u.1 ≤ 10^10*M*(initialWidth L M r A+1)^3 := by
  dsimp only
  rw [machine_job,circuit_eq hm (hm.trans (big L M A hr)),Nat.mul_assoc]
  exact initializer_budget hm _ (RowHalvingPrint.schedule L M r A hr).2.2.2.2

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Prepared
section

/-! Discharging the initializer premise of the ordered Algorithm 5.3
circuit, for direct calls as well as the two transposed calls. -/
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.PermutationPreparation
open RowHalvingScale (Input)
open RowHalvingPrint (initialWidth)
open RowRecursionPrice (tolerance)
open PermutationNetwork (job)
open PermutationCalls (Prepared)
open RecursiveCompiler (amount)
variable {L M r v : ℕ}

theorem tolerance_half (hl : 2≤L) (A : ℕ) :
    tolerance A L ≤ Real.exp (-(A:ℝ)*L)/2 := by
  have he : 2 ≤ Real.exp (L:ℝ) := by
    have hh : (2:ℝ) ≤ L := by exact_mod_cast hl
    linarith only [hh,Real.add_one_le_exp (L:ℝ)]
  rw [tolerance,show -(((A:ℝ)+1)*L) = -(A:ℝ)*L - L by ring,Real.exp_sub]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) he

theorem prepared (h : Input L M r v) (A i : ℕ) :
    Prepared (machine (job L M r v A i)) h A (Real.exp (-(A:ℝ)*L)/2) := by
  obtain ⟨_,_,hr,hm,_⟩ := RowHalvingScale.data h
  exact fun x => (start hm (by omega : 0<r) h.site i h.scale A x).weaken
    (tolerance_half h.scale A)

theorem amount_bound (h : Input L M r v) (A i : ℕ) :
    amount (machine (job L M r v A i)) ≤ 10^10*M*(initialWidth L M r A+1)^3 := by
  obtain ⟨_,_,hr,hm,_⟩ := RowHalvingScale.data h
  exact machine_budget hm (by omega : 0<r) L v A i

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Rate
section

/-! A single natural-number exponent for all initializer calls. This also
covers the square leaf, where only r ≤ M is available. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace FourierSchur.PermutationPreparation
open RowHalvingPrint (initialWidth initBits_eq)
open InitCapacity (factor)
open PermutationNetwork (job)
variable {M r L A : ℕ} {C : ℝ}

theorem initial_bits (hr : r≤M) (hM : (M:ℝ) ≤ Real.exp (C*L)) (hC : 0≤C)
    (hl : 16*(factor A C+1) ≤ (L:ℝ)) :
    10≤L ∧ initialWidth L M r A+1 ≤ L^2 := by
  have ha : 0≤factor A C := by unfold factor; positivity
  have hL : 10≤L := by exact_mod_cast (by linarith only [hl,ha] : (10:ℝ)≤L)
  have hp : 0<L := by omega
  have hw := InitCapacity.width (by exact_mod_cast (by omega : 1≤L) : 1≤(L:ℝ))
    (Nat.cast_nonneg (α:=ℝ) A) hC hM hr (by positivity : 0<L^5)
  rw [initBits_eq] at hw
  have hs : (initialWidth L M r A:ℝ)+1 ≤ (L:ℝ)^2 :=
    hw.trans ((mul_le_mul_of_nonneg_right (by linarith only [hl,ha] : factor A C ≤ (L:ℝ))
      (Nat.cast_nonneg L)).trans_eq (pow_two _).symm)
  exact ⟨hL,by exact_mod_cast hs⟩

theorem machine_rate (hm : 2≤M) (hr : 0<r) (hs : r≤M)
    (hM : (M:ℝ) ≤ Real.exp (C*L)) (hC : 0≤C) (hl : 16*(factor A C+1) ≤ (L:ℝ))
    (v i : ℕ) :
    let u := machine (job L M r v A i)
    u.2.length + 6*u.1 ≤ M*(L^2)^8 := by
  obtain ⟨ht,hw⟩ := initial_bits hs hM hC hl
  refine (machine_budget hm hr L v A i).trans ?_
  calc
    _ ≤ L^10*M*(L^2)^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _)) (Nat.pow_le_pow_left hw 3)
    _ = _ := by ring

end FourierSchur.PermutationPreparation

end
end

-- Main Physical Network
section

/-! A common physical library for arbitrary capacities. The union retains
both capacity arguments and a witness of actual membership. Its coarse
price serves to establish applicability of the bank interface. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainPhysical
open Model QueryPhysical
open InteractionLayerNext (Installed)
open TransformReduction (Machine ready)
open scoped Classical
variable {V : Machine} {t K N M D G R S n g : ℕ} {δ : ℝ} {lib lib' : Library}

def access (V : Machine) (table : ℕ → ℕ → ℕ → Library) (t K : ℕ) : Prop :=
  ∀ N ≥ K, ∀ M D : ℕ, 0 < M → 1 ≤ D → (M:ℝ) ≤ Real.exp N →
    (D:ℝ) ≤ Real.exp N →
    ∃ (G R : ℕ) (δ : ℝ), G ≤ N^t ∧ R ≤ N^t ∧
      Installed V (table M D N) N M D G ((M/D+1)^3 * R) δ

def joinBank (table : ℕ → ℕ → ℕ → Library) (N : ℕ) : Library :=
  fun n b F => ∃ M D : ℕ, 0 < M ∧ 1 ≤ D ∧ (M:ℝ) ≤ Real.exp N ∧
    (D:ℝ) ≤ Real.exp N ∧ table M D N n b F

def overhead (t N : ℕ) := (⌈Real.exp N⌉₊ + 1)^3 * N^t

theorem forward {c : Circuit n} {l : List ℕ} (h : Billed lib c g l)
    (hi : ∀ k b (f : Circuit k), lib k b f → lib' k b f) :
    Billed lib' c g l := by
  induction h with
  | gates c => exact .gates c
  | call hc => exact .call (hi _ _ _ hc)
  | seq _ _ i j => exact .seq i j

theorem joined (h : Installed V lib N M D G R δ)
    (hi : ∀ k b (f : Circuit k), lib k b f → lib' k b f) (hp : Priced lib' S) :
    Installed V lib' N M D G S δ := by
  obtain ⟨ht,hδ,hb,hs⟩ := h
  refine ⟨ht,hδ,?_,?_⟩
  · intro d hj hd
    have b := hb d hj hd
    refine ⟨?_,hp,b.tolerance,b.sites,b.letters,b.scale⟩
    intro X Y hX hX' hY hY'
    obtain ⟨a,ha,c,j,hj,l,hl,hdim,hc,hact⟩ := b.compiles X Y hX hX' hY hY'
    exact ⟨a,ha,c,j,hj,l,hl,hdim,forward hc hi,hact⟩
  · intro X Y hX hX' hY hY'
    obtain ⟨hw,⟨j,hj,l,hf,hr,hcost⟩,hact⟩ := hs X Y hX hX' hY hY'
    exact ⟨hw,⟨j,hj,l,forward hf hi,forward hr hi,hcost⟩,hact⟩

variable {table : ℕ → ℕ → ℕ → Library}

theorem union_price (h : access V table t K) (hN : K ≤ N) :
    Priced (joinBank table N) (overhead t N) := by
  rintro n b F ⟨X,Y,hX,hY,hx,hy,hf⟩
  obtain ⟨g,r,ε,_,hr,hi⟩ := h N hN X Y hX hY hx hy
  have hf' := (hi.2.2.1 1 Nat.zero_lt_one hY).prices n b F hf
  have hy' : X/Y ≤ ⌈Real.exp N⌉₊ :=
    (Nat.div_le_self X Y).trans (Nat.cast_le.mp (hx.trans (Nat.le_ceil _)))
  exact hf'.trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_le_add_right hy' 1) 3) hr))

theorem ready_all (h : access V table t K) (hN : K ≤ N)
    {x : RowHalvingScale.Call} (hx : RowHalvingScale.Valid x.change.cap 1 N x) :
    ready V (joinBank table N) t N x := by
  obtain ⟨_,hm,hM,hD,_,_,_,_,_,hd,_⟩ := hx
  obtain ⟨g,r,ε,hg,_,hi⟩ := h N hN _ _ hm hD hM hd
  exact ⟨g,overhead t N,ε,hg,joined hi
    (fun _ _ _ hf => ⟨x.change.cap,x.D,hm,hD,hM,hd,hf⟩) (union_price h hN)⟩

end FourierSchur.MainPhysical

end
end
