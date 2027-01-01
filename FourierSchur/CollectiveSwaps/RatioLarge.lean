import FourierSchur.HarmonicAnalysis.FockUnitaryFlow
import FourierSchur.Fourier.BinaryTransform
import FourierSchur.Synthesis.DenseLibrary
import FourierSchur.QueryCircuits.QueryKeyBase
import FourierSchur.Interactions.PhaseLogCalls
import FourierSchur.TensorPowers.ControlledTransform
import FourierSchur.CircuitPrimitives.SmallQFTLog
import FourierSchur.HarmonicAnalysis.HaarFinalTraceGroup
import FourierSchur.HarmonicAnalysis.Oscillator
import FourierSchur.CircuitPrimitives.UniformDigitPhase
import FourierSchur.HarmonicAnalysis.PieriSpectrum
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.Recursion.RecursionNodeBatch
import FourierSchur.ExteriorPowers.ExteriorHaarOpen
import FourierSchur.PulseGeneration.Flag
import FourierSchur.Recursion.RecursionNodeTreeCost
import FourierSchur.ExteriorPowers.ExteriorFlowFlags

-- Main Swap Ratio Large
section

/-! At a large ratio the cutoff contributes no extra letters.
The remaining dense request uses its true dyadic alphabet, with a
lower as well as upper estimate for the chosen group size. -/
set_option autoImplicit false
set_option maxHeartbeats 410000
noncomputable section
namespace FourierSchur.MainSwap.Ratio
open HaarFinalParam Moments
variable {K N D c e : ℕ}

theorem large (hn : 240 ≤ N) (hd : 1 ≤ D) (hk : K ≤ D^2)
    (h : D*N^(c+4+e) < K) :
    N^(c+4+e) < D ∧ bits N c D = Nat.clog 2 D ∧
    D ≤ 2^bits N c D ∧ 2^bits N c D ≤ 2*D ∧ 2^bits N c D < K ∧
    K ≤ 2^bits N c D * groupSize K (bits N c D) ∧
    2^bits N c D * groupSize K (bits N c D) ≤ 2*K ∧
    N^e < groupSize K (bits N c D) := by
  have h₀ : N^(c+4+e) < D := by
    rw [pow_two] at hk
    exact (Nat.mul_lt_mul_left hd).mp (h.trans_le hk)
  have hN : 1 ≤ N := by omega
  have hc := cut_size hn c
  have he : 4 * cut N c ≤ D :=
    (show 4 * cut N c ≤ N^(c+4) by omega).trans
      ((Nat.pow_le_pow_right hN (Nat.le_add_right _ e)).trans h₀.le)
  have hb : bits N c D = Nat.clog 2 D := by rw [bits,max_eq_left he]
  have h₁ : D ≤ 2^bits N c D := by rw [hb];exact Nat.le_pow_clog (by decide) _
  have h₂ : 2^bits N c D ≤ 2*D := by rw [hb];exact dyadic_upper hd
  have hu : 2^bits N c D * N^e < K := by
    refine lt_of_le_of_lt ((Nat.mul_le_mul_right _ h₂).trans ?_) h
    rw [pow_add,mul_comm 2 D,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have hf : 2^bits N c D < K := lt_of_le_of_lt
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow e N hN)) hu
  have hp : K ≤ 2^bits N c D * groupSize K (bits N c D) :=
    padded_capacity (le_refl D) h₁ (le_refl K) (by simpa only [pow_two] using hk)
  exact ⟨h₀,hb,h₁,h₂,hf,hp,dense_capacity hf.le,
    (Nat.mul_lt_mul_left (by positivity : 0 < 2^bits N c D)).mp (hu.trans_le hp)⟩

end FourierSchur.MainSwap.Ratio

end
end

-- Exterior Select Pins
section

/-! The exact wire injection for one word and one auxiliary bank. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.ExteriorDual.Select
open Model NandCompiler
open Control (place place_length)
open BinaryQFT (localLayout layout_active)
variable {s d a e n u : ℕ}

abbrev size (s d a e n : ℕ) := s+(d+d+a+(e+e))+n

def addr (s d a e : ℕ) (bankSide wordSide : Bool) (i : ℕ) :=
  if i < s then i else
  if i < s+e then s+(d+d+a)+(if bankSide then e else 0)+(i-s) else
  if i < s+e+d then s+(if wordSide then d else 0)+(i-(s+e)) else
  s+(d+d+a+(e+e))+(i-(s+e+d))

theorem addr_lt (s d a e n : ℕ) (bankSide wordSide : Bool) (hu : d ≤ u)
    (hn : u-d ≤ n) (i : Fin (s+e+u)) : addr s d a e bankSide wordSide i.val < size s d a e n := by
  have := Nat.sub_add_cancel hu
  unfold addr size
  split_ifs <;> omega

def pins (s d a e n : ℕ) (bankSide wordSide : Bool) (hu : d ≤ u) (hn : u-d ≤ n) :
    Fin (s+e+u) ↪ Fin (size s d a e n) where
  toFun i := ⟨_,addr_lt s d a e n bankSide wordSide hu hn i⟩
  inj' := by
    intro i j h
    have he := congrArg Fin.val h
    change addr s d a e bankSide wordSide i.val = addr s d a e bankSide wordSide j.val at he
    apply Fin.ext
    unfold addr at he
    split_ifs at he <;> omega

def route (s d a e n : ℕ) (bankSide wordSide : Bool) (hu : d ≤ u) (hn : u-d ≤ n)
    (F : Circuit (s+e+u)) :=
  place (localLayout (pins s d a e n bankSide wordSide hu hn)) F

theorem route_length (s d a e n : ℕ) (bankSide wordSide : Bool) (hu : d ≤ u) (hn : u-d ≤ n)
    (F : Circuit (s+e+u)) : (route s d a e n bankSide wordSide hu hn F).length = F.length :=
  place_length _ _

def side (q : Bool) (x y : Bits d) := if q then y else x
def sideAddr (q : Bool) (j : Fin d) : Fin (d+d) :=
  if q then right _ _ j else left _ _ j

theorem side_read (q : Bool) (x y : Bits d) (j : Fin d) :
    join x y (sideAddr q j) = side q x y j := by
  cases q
  · exact join_left _ _ _
  exact join_right _ _ _

theorem side_val (q : Bool) (j : Fin d) :
    (sideAddr q j).val = (if q then d else 0)+j.val := by
  cases q
  · change j.val = 0+j.val
    omega
  rfl

def full (n : ℕ) (z : Bits s) (x y : Bits d) (scratch : Bits a) (f g : Bits e) :=
  join (join z (join (join (join x y) scratch) (join f g))) (zeros n)

theorem pin_clock (B H : Bool) (hu : d ≤ u) (hn : u-d ≤ n) (j : Fin s) :
    pins s d a e n B H hu hn (left _ _ (left _ _ j)) =
      left _ _ (left _ _ j) := by
  apply Fin.ext
  change addr s d a e B H j.val = j.val
  rw [addr,if_pos j.isLt]

theorem pin_bank (B H : Bool) (hu : d ≤ u) (hn : u-d ≤ n) (j : Fin e) :
    pins s d a e n B H hu hn (left _ _ (right _ _ j)) =
      left _ _ (right _ _ (right _ _ (sideAddr B j))) := by
  apply Fin.ext
  change addr s d a e B H (s+j.val) = s+(d+d+a+(sideAddr B j).val)
  rw [addr,if_neg (by omega),if_pos (by omega),side_val]
  omega

theorem pin_word (B H : Bool) (hu : d ≤ u) (hn : u-d ≤ n) (j : Fin d) :
    pins s d a e n B H hu hn (right _ _ (Fin.castLE hu j)) =
      left _ _ (right _ _ (left _ _ (left _ _ (sideAddr H j)))) := by
  apply Fin.ext
  change addr s d a e B H (s+e+j.val) = s+(sideAddr H j).val
  rw [addr,if_neg (by omega),if_neg (by omega),if_pos (by omega),side_val]
  omega

theorem pin_work (B H : Bool) (hu : d ≤ u) (hn : u-d ≤ n) (j : Fin u) (hj : d ≤ j.val) :
    pins s d a e n B H hu hn (right _ _ j) =
      right _ _ ⟨j.val-d,by omega⟩ := by
  apply Fin.ext
  change addr s d a e B H (s+e+j.val) = s+(d+d+a+(e+e))+(j.val-d)
  rw [addr,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  omega

def padded (_h : d ≤ u) (x : Bits d) : Bits u :=
  fun i => if hi : i.val < d then x ⟨i,hi⟩ else false

theorem pins_read (B H : Bool) (hu : d ≤ u) (hn : u-d ≤ n)
    (z : Bits s) (x y : Bits d) (scratch : Bits a) (f g : Bits e) :
    full n z x y scratch f g ∘ pins s d a e n B H hu hn =
      join (join z (side B f g)) (padded hu (side H x y)) := by
  unfold full
  apply bits_ext
  · intro i
    rw [join_left]
    obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin s ⊕ Fin e ≃ _).surjective i
    cases i with
    | inl j =>
      have hr : finSumFinEquiv (Sum.inl j : Fin s ⊕ Fin e) = left _ _ j := rfl
      rw [hr,Function.comp_apply,pin_clock,join_left,join_left,join_left]
    | inr j =>
      have hr : finSumFinEquiv (Sum.inr j : Fin s ⊕ Fin e) = right _ _ j := rfl
      rw [hr,Function.comp_apply,pin_bank,join_left,join_right,join_right,side_read,join_right]
  intro j
  rw [join_right,padded,Function.comp_apply]
  split
  · rename_i hj
    have e₀ := pin_word (s:=s) (e:=e) (a:=a) B H hu hn ⟨j.val,hj⟩
    change pins s d a e n B H hu hn (right _ _ j) = _ at e₀
    rw [e₀,join_left,join_right,join_left,join_left,side_read]
  · rename_i hj
    rw [pin_work B H hu hn j (Nat.le_of_not_gt hj),join_right]
    rfl

end FourierSchur.ExteriorDual.Select

end
end

-- Exterior Join Vac Precision
section

/-! The dyadic denominator for an alternating bank. Only its binary
length, and never the full denominator, is needed by the printer. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
noncomputable section
namespace FourierSchur.ExteriorJoin

def factor (B a : ℝ) := 2*⌈B⌉₊ + 2*⌈a⌉₊ + 20

def accuracy (B a : ℝ) (L : ℕ) := 2^(factor B a * L)

theorem accuracy_pos (B a : ℝ) (L : ℕ) : 0 < accuracy B a L := Nat.two_pow_pos _

theorem bits_dyadic (u : ℕ) : SmallCycleControl.bits (2^u) = u+1 := by
  change Nat.clog 2 (2^u+1) = u+1
  exact Nat.le_antisymm (Nat.clog_le_of_le_pow (by
      rw [pow_succ]
      have := Nat.two_pow_pos u
      omega))
    ((Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (Nat.lt_succ_self _))

theorem dyadic_error (B a : ℝ) {L K n : ℕ} (hL : 1 ≤ L) (hc : n ≤ 2*K)
    (hk : (K:ℝ) ≤ Real.exp (a*L)) :
    (n:ℝ)*(1/(accuracy B a L:ℝ)) ≤ Real.exp (-B*L) := by
  have ht : B+a+1 ≤ (factor B a : ℝ) * Real.log 2 := by
    have hh : (1:ℝ)/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
    unfold factor
    push_cast
    linarith only [Nat.le_ceil B,Nat.le_ceil a]
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have he : (accuracy B a L:ℝ) = Real.exp (↑(factor B a*L) * Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
    simp [accuracy]
  rw [mul_one_div,div_le_iff₀ (by exact_mod_cast accuracy_pos B a L : (0:ℝ)<accuracy B a L)]
  have h₀ : (n:ℝ) ≤ 2*K := by exact_mod_cast hc
  have h₁ : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  refine h₀.trans ((mul_le_mul h₁ hk (Nat.cast_nonneg _) (Real.exp_pos _).le).trans ?_)
  rw [he,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,Nat.cast_mul]
  linarith only [hl,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg L)]

theorem dyadic_bound {B a : ℝ} {g w L K : ℕ}
    (hL : 240 ≤ L) (hq : factor B a ≤ L) (hw : w ≤ L^2) (hc : g*(2^w)^2 ≤ 2*K) :
    81000200*g*(2^w)^2*((w+1)^5+(w+SmallCycleControl.bits (accuracy B a L)+1)^2)
      ≤ K*L^16 := by
  have hl : 1 ≤ L^2 := Nat.one_le_pow _ L (by omega)
  have hu : factor B a * L ≤ L^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hq
  have h₂ : (w+1)^5 ≤ (2*L^2)^5 := Nat.pow_le_pow_left (by omega) _
  have h₃ : (w+SmallCycleControl.bits (accuracy B a L)+1)^2 ≤ (4*L^2)^2 := by
    rw [accuracy,bits_dyadic]
    exact Nat.pow_le_pow_left (by omega) _
  have hv : (L^2)^2 ≤ (L^2)^5 := Nat.pow_le_pow_right hl (by decide)
  have hm := Nat.add_le_add h₂ h₃
  rw [mul_pow,mul_pow] at hm
  have hn : (w+1)^5+(w+SmallCycleControl.bits (accuracy B a L)+1)^2 ≤ 48*((L^2)^5) := by
    omega
  have h₄ : 81000200*2*48 ≤ L^6 :=
    (by decide : 81000200*2*48 ≤ (240:ℕ)^6).trans (Nat.pow_le_pow_left hL _)
  rw [Nat.mul_assoc 81000200 g]
  calc
    _ ≤ 81000200*(2*K)*(48*((L^2)^5)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hc) hn
    _ = K*((81000200*2*48)*((L^2)^5)) := by ring
    _ ≤ K*(L^6*((L^2)^5)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₄)
    _ = K*L^16 := by ring

end FourierSchur.ExteriorJoin

end
end

-- Main Swap Wide Cost
section

/-! An independent factor multiplies ancillary width alone. A primitive
of size a^p may need a^ceil(p) wires, even though the logical slot
has size O(a² polylog). The ordinary count and dimension bill stay
independent of this factor. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical
variable {P : ℕ} {X Y : Type} {n m k B C F G R : ℕ} {H J δ ε : ℝ} {lib : QueryPhysical.Library}
    {x : X → Space n} {y : X → Space m} {z : X → Space k}

def Paid (P : ℕ) (lib : QueryPhysical.Library) (x : X → Space n) (y : X → Space m)
    (B F : ℕ) (H δ : ℝ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, N ≤ n+B*(P+1) ∧ N ≤ m+B*(P+1) ∧
    ∃ c : Circuit N, ∃ g ≤ B, ∃ l : List ℕ, squares l ≤ F ∧
    (∀ b ∈ l, (b:ℝ) ≤ H) ∧ Billed (Extended lib) c g l ∧
    ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ

theorem Paid.ordinary (h : Close x y B δ) : Paid P lib x y B 0 H δ := by
  obtain ⟨N,hx,hy,ha,hb,c,hc,he⟩ := h
  have hu : B ≤ B*(P+1) := Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨N,hx,hy,by omega,by omega,c,c.length,hc,[],le_rfl,by simp,.gates c,he⟩

theorem Paid.reindex (h : Paid P lib x y B F H δ) (f : Y → X) :
    Paid P lib (fun i => x (f i)) (fun i => y (f i)) B F H δ := by
  obtain ⟨N,hx,hy,ha,hb,c,g,hg,l,hl,hm,hbill,he⟩ := h
  exact ⟨N,hx,hy,ha,hb,c,g,hg,l,hl,hm,hbill,fun i => he (f i)⟩

theorem Paid.mono (h : Paid P lib x y B F H δ) (hb : B ≤ C) (hf : F ≤ G)
    (hm : H ≤ J) (hδ : δ ≤ ε) : Paid P lib x y C G J ε := by
  obtain ⟨N,hx,hy,ha,hw,c,g,hg,l,hl,hd,hbill,he⟩ := h
  have hu := Nat.mul_le_mul_right (P+1) hb
  exact ⟨N,hx,hy,by omega,by omega,c,g,hg.trans hb,l,hl.trans hf,
    fun b h => (hd b h).trans hm,hbill,fun i => (he i).trans hδ⟩

theorem Paid.symm (h : Paid P lib x y B F H δ) : Paid P lib y x B F H δ := by
  obtain ⟨N,hx,hy,ha,hb,c,g,hg,l,hl,hm,hbill,he⟩ := h
  refine ⟨N,hy,hx,hb,ha,dagger c,g,hg,l.reverse,by simpa [squares] using hl,
    fun b h => hm b (List.mem_reverse.mp h),hbill.dagger,?_⟩
  intro i
  rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact he i

theorem Paid.trans (h : Paid P lib x y B F H δ) (h' : Paid P lib y z C G H ε) :
    Paid P lib x z (B+C) (F+G) H (δ+ε) := by
  obtain ⟨N,hx,hy,h₁,h₂,c,g,hg,l,hl,hd,hbill,he⟩ := h
  obtain ⟨M,hy',hz,h₃,h₄,d,g',hg',l',hl',hd',hbill',hf⟩ := h'
  have hN : N ≤ max N M := le_max_left _ _
  have hM : M ≤ max N M := le_max_right _ _
  obtain ⟨p,_,hp,ep⟩ := hbill.pad hN
  obtain ⟨q,_,hq,eq⟩ := hbill'.pad hM
  refine ⟨max N M,hx.trans hN,hz.trans hM,by rw [add_mul];omega,by rw [add_mul];omega,p++q,g+g',
    Nat.add_le_add hg hg',l++l',by rw [squares_append]; exact Nat.add_le_add hl hl',
    fun b h => (List.mem_append.mp h).elim (hd b) (hd' b),hp.seq hq,?_⟩
  intro i
  rw [run_append]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (run q (ReachPad (hy.trans hN) (y i))) _).trans
    (add_le_add ?_ ?_)
  · rw [← map_sub,(run q).norm_map,← ReachPad_comp hx hN,ep,← ReachPad_comp hy hN,
      ← map_sub,LinearIsometry.norm_map]
    exact he i
  · rw [← ReachPad_comp hy' hM,eq,← ReachPad_comp hz hM,← map_sub,LinearIsometry.norm_map]
    exact hf i

open QuerySegmentsConjugate (bar clean_bar run_bar bar_sub bar_norm bar_twice)
open InteractionLayerPrice (pad_bar)

theorem Paid.conjugated {u : X → Space n} {v : X → Space m} (h : Paid P lib u v B F H δ) :
    Paid P lib (fun x => bar (u x)) (fun x => bar (v x)) B F H δ := by
  obtain ⟨N,hx,hy,h₁,h₂,c,g,hg,l,hl,hm,hbill,he⟩ := h
  refine ⟨N,hx,hy,h₁,h₂,c.map QuerySegmentsConjugate.gate,g,hg,l,hl,hm,hbill.conjugate,?_⟩
  intro x
  rw [pad_bar,pad_bar,run_bar,← bar_sub,bar_norm]
  exact he x

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Stage
section

/-! Conjugation and adjoint take place in the same enlarged bank. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ComplexConjugate
namespace FourierSchur.MainSwap.Wide
open Model InteractionLayerShare QuerySegmentsConjugate
open QueryCapacityPack (bar_ket bar_sum)
open QuerySegmentsFlags PrefixCoordinates
open QueryPhysical (Library)
open InteractionLayerLedger
open ShuffleLift (slot slot_block)
open PhaseLogCalls (Query)
open TwoGroupsCoherent (family)

variable {P : ℕ} {X : Type} {M d n m t B F : ℕ} {H δ : ℝ} {lib : Library}

theorem reflect_wide (hd : 1 ≤ d) (b : Bool) (a : X → ℂ) (x y : FullFamily M d X)
    (h : Paid P lib (wave hd (reflect b a) (fun k i => mirror b (x k i)))
      (wave hd (reflect b a) (fun k i => mirror b (y k i))) B F H δ) :
    Paid P lib (wave hd a x) (wave hd a y) B F H δ := by
  cases b
  · exact h
  · have hc := h.conjugated
    simp only [reflect,mirror,if_true,bar_wave,bar_twice,starRingEnd_apply,star_star] at hc
    exact hc

variable [Nonempty (Fin d)]

theorem orient (hd : 1 ≤ d) (q : Query) (a : X → ℂ) (x : FullFamily M d X)
    (h : Paid P lib (wave hd (reflect q.conjugate a) (before q x))
      (wave hd (reflect q.conjugate a) (fun k i =>
        op k.val.val d (family k.val.val d q.parameter) (before q x k i))) B F H δ) :
    Paid P lib (wave hd a x) (wave hd a (action q x)) B F H δ := by
  have e : before q x = fun k i => mirror q.conjugate
      (if q.inverse then action q x k i else x k i) := rfl
  have f : (fun (k : Positive M) i => op k.val.val d (family k.val.val d q.parameter) (before q x k i)) =
      fun k i => mirror q.conjugate (if q.inverse then x k i else action q x k i) := by
    funext k i
    exact gate_start q _ (family_unitary _ _ _) _
  rw [f,e] at h
  cases hb : q.inverse
  · simp only [hb,Bool.false_eq_true,if_false] at h
    exact reflect_wide hd q.conjugate a x (action q x) h
  · simp only [hb,if_true] at h
    exact (reflect_wide hd q.conjugate a (action q x) x h).symm

end FourierSchur.MainSwap.Wide

namespace FourierSchur.MainSwap.Wide
open InteractionLayerShare
open QuerySegmentsFlags PrefixCoordinates
open QueryPhysical (Library)
open InteractionLayerLedger
open PhaseLogCalls (Query Inside)
open PhaseLogRetained (scale)
open PhaseLogResult (program)
open TwoGroupsCoherent (family)
open InteractionLayerLength (UnitInput part part_width)

variable {P : ℕ} {X : Type} {M d w B F L r D : ℕ} {H δ h : ℝ} {lib : Library}
  [Nonempty (Fin d)]

def Forward (P : ℕ) (lib : Library) (M d w L r D B F : ℕ) (H δ : ℝ) (hd : 1 ≤ d) (X : Type)
    [Nonempty (Fin d)] :=
  ∀ t : ℝ, (-1 ≤ t ∧ t ≤ 0 ∧ D * |t| ≤ (L:ℝ)^r) →
    ∀ (x : FullFamily M d X) (a : X → ℂ),
    (∀ k i, QueryNarrow.Supported w (x k i)) → (∀ i, ‖wave hd a x i‖ ≤ 1) →
    Paid P lib (wave hd a x)
      (wave hd a (fun k i => op k.val.val d (family k.val.val d t) (x k i))) B F H δ

theorem program_paid (hd : 2 ≤ d)
    (hc : Forward P lib M d w L r D B F H δ (by omega) X)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r) (l : List Query)
    (hl : Inside (-1) l) (x : FullFamily M d X) (a : X → ℂ)
    (hr : Admissible h w l x) (hx : ∀ i, ‖wave (by omega : 1 ≤ d) a x i‖ ≤ 1) :
    Paid P lib (wave (by omega : 1 ≤ d) a x)
      (wave (by omega : 1 ≤ d) a (output (l.map (scale (-h))) x))
      (l.length*B) (l.length*F) H (l.length*δ) := by
  induction l generalizing x with
  | nil =>
    rw [List.map_nil,output_nil,List.length_nil,Nat.cast_zero,zero_mul,zero_mul,zero_mul]
    exact Paid.ordinary (Reach.refl _).close
  | cons q l ih =>
    have hq : -1 ≤ (scale (-h) q).parameter ∧ (scale (-h) q).parameter ≤ 0 ∧
        D * |(scale (-h) q).parameter| ≤ (L:ℝ)^r :=
      scaled (h:=fun _ : Unit => h) (fun _ => hh) (hl q List.mem_cons_self) ()
    have hv : ∀ k i, QueryNarrow.Supported w (before (scale (-h) q) x k i) := by
      intro k i
      have hs := hr k
      rw [Ready] at hs
      exact hs.1 i ()
    have ht : Admissible h w l (action (scale (-h) q) x) := by
      intro k
      have hs := hr k
      rw [Ready] at hs
      exact hs.2
    have h₁ := orient (by omega : 1 ≤ d) (scale (-h) q) a x
      (hc _ hq (before (scale (-h) q) x) (reflect (scale (-h) q).conjugate a)
        hv (fun i => (before_norm hd _ hq.2.1 x a i).trans (hx i)))
    have h₂ := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
      (action (scale (-h) q) x) ht
      (fun i => (wave_norm hd a (action_norm _ hq.2.1 x) i).trans (hx i))
    rw [List.map_cons,output_cons,List.length_cons,Nat.cast_succ,Nat.succ_mul,Nat.succ_mul,
      add_mul,one_mul,add_comm (l.length*B),add_comm (l.length*F),add_comm ((l.length:ℝ)*δ)]
    exact h₁.trans h₂

theorem script {n p : ℕ} (hd : 2 ≤ d)
    (hc : Forward P lib M d w L r D B F H δ (by omega) (UnitInput M d w))
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hl : Inside (-1) (program n p (-1))) :
    Paid P lib (collect (M:=M) (X:=UnitInput M d w) weight (live (by omega) initial))
      (collect weight (live (by omega) (finalAmp ((program n p (-1)).map (scale (-h))))))
      ((program n p (-1)).length*B) ((program n p (-1)).length*F) H
      ((program n p (-1)).length*δ) := by
  have hr : Admissible h w (program n p (-1)) (data (M:=M) (d:=d) (w:=w)) := by
    intro k
    exact QueryNarrow.all_queries (fun _ => h) (fun _ => ⟨hh.1,hh.2.1⟩)
      n p (part k.val) (part_width k.val)
  have hx : ∀ i, ‖wave (by omega : 1 ≤ d) weight (data (M:=M) (w:=w)) i‖ ≤ 1 := by
    rw [wave,data_starts]
    exact fun i => (InteractionLayerShare.normalized hd i).le
  have hrun := program_paid hd hc hh _ hl data weight hr hx
  rw [wave,data_starts,wave,data_ends] at hrun
  exact hrun

end FourierSchur.MainSwap.Wide

end
end

-- Exterior Flow Bundle
section

/-! The physical error at one time address, with the exact joint
cutoff. Norms are taken after summing all coherent seed branches. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1360
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open FockUnitary HaarDynamics
open scoped Classical InnerProductSpace
variable {n h : ℕ}

open Model (Circuit Bits Space Layout)
open Control (place)
open ShuffleLift (slot slot_block slot_run)
open HaarTail (Flag)

section Payload
variable {E : Type} [NormedAddCommGroup E]
    {m b : ℕ}

def bundle (e : Layout m b h) (tags : Fin n → Bits h)
    (f : E → Space b) (x : Multi (Fin n) E) : Space m :=
  ∑ i, slot e (tags i) (f (x i))

theorem tagged_energy (e : Layout m b h) (tags : Fin n → Bits h)
    (ht : Function.Injective tags) (v : Fin n → Space b) :
    ‖∑ i, slot e (tags i) (v i)‖^2 = ∑ i, ‖v i‖^2 := by
  rw [← (Model.split e).norm_map,map_sum,PiLp.norm_sq_eq_of_L2]
  symm
  refine Fintype.sum_of_injective tags ht _ _ ?_ ?_
  · intro y hy
    have hne : ∀ i, y ≠ tags i := fun i h => hy ⟨i,h.symm⟩
    simp [WithLp.ofLp_sum,Finset.sum_apply,slot_block,hne]
  · intro i
    simp [WithLp.ofLp_sum,Finset.sum_apply,slot_block,ht.eq_iff]

theorem bundle_distance (e : Layout m b h) (tags : Fin n → Bits h)
    (ht : Function.Injective tags) (f : E → Space b)
    (hf : ∀ v w, ‖f v - f w‖ ≤ ‖v-w‖) (x y : Multi (Fin n) E) :
    ‖bundle e tags f x - bundle e tags f y‖ ≤ ‖x-y‖ := by
  have he : bundle e tags f x - bundle e tags f y =
      ∑ i, slot e (tags i) (f (x i) - f (y i)) := by
    simp only [bundle,map_sub,Finset.sum_sub_distrib]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [he,tagged_energy e tags ht,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hf (x i) (y i)) _

theorem bundle_operation (e : Layout m b h) (tags : Fin n → Bits h)
    (ht : Function.Injective tags) (f : E → Space b)
    (U : Circuit b) (x y : Multi (Fin n) E) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : ∀ i, ‖Model.run U (f (x i)) - f (y i)‖ ≤ ε*‖x i‖) :
    ‖Model.run (place e U) (bundle e tags f x) - bundle e tags f y‖ ≤ ε*‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have he : Model.run (place e U) (bundle e tags f x) - bundle e tags f y =
      ∑ i, slot e (tags i) (Model.run U (f (x i)) - f (y i)) := by
    simp only [bundle,map_sum,slot_run,map_sub,Finset.sum_sub_distrib]
  rw [he,tagged_energy e tags ht,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hs i) _

variable [InnerProductSpace ℂ E]

theorem smooth_step (e : Layout m b h) (tags : Fin n → Bits h)
    (ht : Function.Injective tags) (f : E → Space b)
    (hf : ∀ v w, ‖f v - f w‖ ≤ ‖v-w‖)
    (U : Circuit b) (x : Multi (Fin n) E)
    (Q : Module.End ℂ E) (hQ : Flag Q)
    (T : Module.End ℂ (Multi (Fin n) E)) (hT : ∀ v, ‖T v‖ = ‖v‖)
    {ε : ℝ} (hε : 0 ≤ ε) (hX : ‖x‖ ≤ 1)
    (hs : ∀ i, ‖Model.run U (f (x i - Q (x i))) -
      f (T (x - diag (Fin n) Q x) i)‖ ≤ ε*‖x i-Q (x i)‖) :
    ‖Model.run (place e U) (bundle e tags f x) - bundle e tags f (T x)‖ ≤
      ε + 2*‖diag (Fin n) Q x‖ := by
  let y := x - diag (Fin n) Q x
  have hy : ‖y‖ ≤ 1 := by
    refine le_trans ?_ hX
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_le_sum
    intro i _
    exact pow_le_pow_left₀ (norm_nonneg _) (hQ.complement.contract (x i)) _
  have hz : ‖x - y‖ = ‖diag (Fin n) Q x‖ := by rw [show x-y = _ from sub_sub_cancel x _]
  have hc := bundle_operation e tags ht f U y (T y) hε hs
  let V := Model.run (place e U)
  let B := bundle e tags f
  have he : ‖V (B x) - V (B y)‖ ≤ ‖diag (Fin n) Q x‖ := by
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact (bundle_distance e tags ht f hf x y).trans_eq hz
  have hd : ‖B (T y) - B (T x)‖ ≤ ‖diag (Fin n) Q x‖ := by
    rw [norm_sub_rev]
    refine (bundle_distance e tags ht f hf _ _).trans ?_
    rw [← map_sub,hT,hz]
  have hi := norm_sub_le_norm_sub_add_norm_sub (V (B x)) (V (B y)) (B (T x))
  refine hi.trans ?_
  have hj := norm_sub_le_norm_sub_add_norm_sub (V (B y)) (B (T y)) (B (T x))
  refine le_trans (add_le_add he (hj.trans (add_le_add hc hd))) ?_
  linarith [mul_le_mul_of_nonneg_left hy hε]

end Payload
end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Slice Width
section

/-! Project a row functional onto words with a fixed number of letters different from i. Changing one such letter to i gives an exact recurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1400
noncomputable section

namespace FourierSchur.ExteriorSlice
open Tableaux WordCasimir SiteWidth SiteRestriction Collective Finset
open scoped Classical Matrix
variable {k d n b : ℕ}

def misses (x : Word k d) (i : Fin d) := (univ.filter fun a => x a ≠ i).card

theorem misses_bound (x : Word k d) (i : Fin d) : misses x i ≤ k := by
  simpa [misses] using card_filter_le univ (fun a => x a ≠ i)

theorem misses_edit (x : Word k d) (i : Fin d) (a : Fin k) (h : x a ≠ i) :
    misses (Function.update x a i) i + 1 = misses x i := by
  simp only [misses,card_filter]
  rw [← sum_erase_add _ _ (mem_univ a), ← sum_erase_add univ (fun b => if x b ≠ i then 1 else 0)
    (mem_univ a),Function.update_self,if_neg (not_not.mpr rfl),if_pos h,add_zero]
  congr 1
  exact sum_congr rfl fun b hb => by rw [Function.update_of_ne (mem_erase.mp hb).1]

def part (k : ℕ) (i : Fin d) (z : Fin d → ℂ) (n : ℕ) : V k d →ₗ[ℂ] ℂ where
  toFun v := ∑ x, if misses x i = n then (∏ a, z (x a)) * vec k d v x else 0
  map_add' u v := by simp only [← Finset.sum_filter,map_add,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c u := by
    simp only [← Finset.sum_filter,map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem part_ket (x : Word k d) (i : Fin d) (z : Fin d → ℂ) (n : ℕ) :
    part k i z n (ket x) = if misses x i = n then ∏ a, z (x a) else 0 := by
  change (∑ y, if misses y i = n then (∏ a, z (y a)) * vec k d (ket x) y else 0) = _
  rw [sum_eq_single_of_mem x (mem_univ x)]
  · simp [vec,ket]
  · intro y _ hy
    simp [vec,ket,hy]

theorem edit_product (x : Word k d) (a : Fin k) (i : Fin d) (z : Fin d → ℂ) :
    z (x a) * (∏ b, z (Function.update x a i b)) = z i * ∏ b, z (x b) := by
  rw [← mul_prod_erase _ _ (mem_univ a),← mul_prod_erase univ (fun b => z (x b)) (mem_univ a),
    Function.update_self,mul_left_comm]
  congr 2
  exact prod_congr rfl fun b hb => by rw [Function.update_of_ne (mem_erase.mp hb).1]

theorem part_site (x : Word k d) (a : Fin k) (i : Fin d) (z : Fin d → ℂ) (n : ℕ) :
    (∑ j, if j ≠ i then z j * part k i z n (site a i j (ket x)) else 0) =
      if x a ≠ i then z i * part k i z (n+1) (ket x) else 0 := by
  rw [sum_eq_single (x a)]
  · rw [site_ket,if_pos rfl]
    split
    · rename_i h
      have he := misses_edit x i a h
      rw [part_ket,part_ket]
      by_cases hh : misses (Function.update x a i) i = n
      · have ht : misses x i = n+1 := by omega
        rw [if_pos hh,if_pos ht,edit_product]
      · have ht : misses x i ≠ n+1 := by omega
        rw [if_neg hh,if_neg ht,mul_zero,mul_zero]
    · rfl
  · intro j _ hj
    rw [site_ket,if_neg hj,map_zero,mul_zero,ite_self]
  · simp

theorem part_eq (x : Word k d) (i : Fin d) (z : Fin d → ℂ) (n : ℕ) :
    (∑ j, if j ≠ i then z j * part k i z n (E k i j (ket x)) else 0) =
      (↑(n+1:ℕ):ℂ) * (z i * part k i z (n+1) (ket x)) := by
  simp only [E,units,LinearMap.sum_apply,map_sum,mul_sum,← sum_filter]
  rw [sum_comm]
  simp_rw [sum_filter,part_site,← sum_filter,sum_const,nsmul_eq_mul]
  rw [part_ket]
  split
  · rename_i h
    exact congrArg (fun m : ℕ => (m:ℂ) * (z i * ∏ a, z (x a))) h
  · simp

theorem part_step (v : V k d) (i : Fin d) (z : Fin d → ℂ) (n : ℕ) :
    (∑ j, if j ≠ i then z j * part k i z n (E k i j v) else 0) =
      (↑(n+1:ℕ):ℂ) * (z i * part k i z (n+1) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    simp only [← sum_filter,map_add,mul_add,sum_add_distrib] at hv hw ⊢
    rw [hv,hw]
  | single x c =>
    have he : Finsupp.single x c = c • ket x := by simp [ket,Finsupp.smul_single]
    rw [he]
    simp only [← sum_filter,map_smul,smul_eq_mul]
    have h := part_eq x i z n
    rw [← sum_filter] at h
    calc
      _ = c * ∑ j ∈ univ.filter (fun j => j ≠ i), z j * part k i z n (E k i j (ket x)) := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ = _ := by rw [h]; ring

theorem decompose (v : V k d) (i : Fin d) (z : Fin d → ℂ) :
    (∑ n ∈ range (k+1), part k i z n v) = probe (fun _ => z) v := by
  change (∑ n ∈ range (k+1), ∑ y, if misses y i = n then
    (∏ a, z (y a)) * vec k d v y else 0) = ∑ y, (∏ a, z (y a)) * vec k d v y
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by simp [Nat.lt_succ_of_le (misses_bound y i)]

variable {U : Submodule ℂ (V k d)} (s : Finset (Fin k))
theorem local_vanish (F : V s.card d →ₗ[ℂ] ℂ)
    (hU : ∀ i j, ∀ u ∈ U, E k i j u ∈ U)
    (h : ∀ u ∈ U, ∀ z, F (subword s u z) = 0)
    (v : V k d) (hv : v ∈ U) (x : Outside s d) (i j : Fin d) :
    F (E s.card i j (subword s v x)) = 0 := by
  have he : E k i j = units s i j + units sᶜ i j := (sum_add_sum_compl s (fun a => site a i j)).symm
  have hd := h _ (hU i j v hv) x
  change F (BlockWidth.slice s x (E k i j v)) = 0 at hd
  rw [he,LinearMap.add_apply,map_add,map_add] at hd
  have hz : F (BlockWidth.slice s x (units sᶜ i j v)) = 0 := by
    rw [units,LinearMap.sum_apply,map_sum,map_sum]
    refine sum_eq_zero fun a ha => ?_
    change F (subword s (site a i j v) x) = 0
    rw [BlockWidth.outside_site_subword s v x ⟨a,ha⟩ i j]
    split
    · exact h _ hv _
    rw [map_zero]
  rw [hz,add_zero] at hd
  rw [← units_subword]
  exact hd

theorem part_top (hw : b < s.card)
    (hs : ∀ v ∈ U, ∀ (y : Word k d) (i : Fin d), b < count y i → vec k d v y = 0)
    (i : Fin d) (z : Fin d → ℂ)
    (v : V k d) (hv : v ∈ U) (x : Outside s d) :
    part s.card i z 0 (subword s v x) = 0 := by
  change (∑ y, if misses y i = 0 then (∏ a, z (y a)) * vec s.card d (subword s v x) y else 0) = 0
  apply sum_eq_zero
  intro y _
  split
  · rename_i hy
    have hy' : ∀ a, y a = i := by
      intro a
      by_contra hn
      have hp : 0 < misses y i := card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
      exact hp.ne' hy
    rw [subword_apply,hs v hv _ i,mul_zero]
    have hh := BlockWidth.count_partition s ((wordEquiv s).symm (x,y)) i
    rw [Equiv.apply_symm_apply] at hh
    have hc : count y i = s.card := by simp [count,hy']
    rw [hc] at hh
    omega
  rfl

theorem all_parts (hw : b < s.card)
    (hU : ∀ i j, ∀ u ∈ U, E k i j u ∈ U)
    (hs : ∀ v ∈ U, ∀ (y : Word k d) (i : Fin d), b < count y i → vec k d v y = 0)
    (i : Fin d) (z : Fin d → ℂ) (hi : z i ≠ 0) (n : ℕ) :
    ∀ v ∈ U, ∀ x, part s.card i z n (subword s v x) = 0 := by
  induction n with
  | zero => exact part_top s hw hs i z
  | succ n ih =>
    intro v hv x
    have he := (part_step (subword s v x) i z n).symm
    have hu := local_vanish s (part s.card i z n) hU ih v hv x
    simp only [hu,mul_zero,ite_self,sum_const_zero] at he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))).resolve_left hi

theorem one_row (s : Finset (Fin k)) (A : HighestWeight.Mat d)
    (y : Word k d) (i : Fin d) (hy : ∀ a ∈ s, y a = i) (u : V s.card d) :
    SlotBlocks.tensor s.card A (vec s.card d u) (wordEquiv s y).2 =
      probe (fun _ => A i) u := by
  simp only [SlotBlocks.tensor,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Matrix.of_apply,
    Branching.tensorPower,probe]
  refine sum_congr rfl fun x _ => congrArg (· * vec _ _ u x) ?_
  refine prod_congr rfl fun a _ => ?_
  have he : (wordEquiv s y).2 a = i := hy _ (s.orderIsoOfFin rfl a).property
  rw [he]

theorem stable_width {U : Submodule ℂ (V k d)}
    (hU : ∀ i j, ∀ u ∈ U, E k i j u ∈ U)
    (hs : ∀ v ∈ U, ∀ (y : Word k d) (i : Fin d), b < count y i → vec k d v y = 0)
    (v : V k d) (hv : v ∈ U) : Width b v := by
  apply (width_iff _ _).mpr
  intro A y i hi
  let s := univ.filter fun a => y a = i
  have hy : ∀ a ∈ s, y a = i := fun _ h => (mem_filter.mp h).2
  obtain ⟨j,hj⟩ : ∃ j, A.val i j ≠ 0 := by
    by_contra! h
    have he := congrArg (fun M => M i i) A.property.2
    simp [Matrix.mul_apply,h] at he
  rw [BlockWidth.tensor_slice s]
  apply sum_eq_zero
  intro x _
  rw [one_row s _ _ _ hy,← decompose _ j]
  exact mul_eq_zero_of_right _ (sum_eq_zero fun n _ => all_parts s hi hU hs j _ hj n v hv x)

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]

theorem null_eigen {P A : Module.End ℂ X} (hc : Commute P A)
    (hA : ∀ y : X, P y = 0 → ‖A y‖ ≤ (b:ℝ)*‖y‖)
    (F : X →ₗ[ℂ] ℂ) (hf : ∀ y, F (A y) = (n:ℂ)*F y)
    (hn : b < n) (x : X) (hx : P x = 0) : F x = 0 := by
  let S := LinearMap.ker P
  let G : Module.End ℂ X := A - (n:ℂ) • (1 : Module.End ℂ X)
  have hm : ∀ y ∈ S, G y ∈ S := by
    intro y hy
    change P y = 0 at hy
    change P (G y) = 0
    rw [show G y = A y - (n:ℂ) • y from rfl,map_sub,map_smul,← Module.End.mul_apply,hc.eq,
      Module.End.mul_apply,hy,map_zero,smul_zero,sub_self]
  have hi : Function.Injective (G.restrict hm) := by
    rw [injective_iff_map_eq_zero]
    intro y h
    have he : A y.val = (n:ℂ) • y.val := sub_eq_zero.mp (congrArg Subtype.val h)
    have hh := hA y.val y.property
    rw [he,norm_smul,Complex.norm_natCast] at hh
    apply Subtype.ext
    change y.val = 0
    by_contra hy
    exact hn.not_ge (Nat.cast_le.mp (le_of_mul_le_mul_right hh (norm_pos_iff.mpr hy)))
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hi (⟨x,hx⟩ : S)
  have he : A y.val - (n:ℂ) • y.val = x := congrArg Subtype.val hy
  rw [← he,map_sub,map_smul,hf,smul_eq_mul,sub_self]

theorem observe_width {P : Module.End ℂ X} {A : Fin d → Fin d → Module.End ℂ X}
    (hc : ∀ i j, Commute P (A i j))
    (hA : ∀ i y, P y = 0 → ‖A i i y‖ ≤ (b:ℝ)*‖y‖)
    (T : X →ₗ[ℂ] V k d) (hT : ∀ i j y, T (A i j y) = E k i j (T y))
    (x : X) (hx : P x = 0) : T x ∈ TransportWords.filtration k d b 0 := by
  let U := Submodule.map T (LinearMap.ker P)
  have hU : ∀ i j, ∀ u ∈ U, E k i j u ∈ U := by
    rintro i j _ ⟨y,hy,rfl⟩
    refine ⟨A i j y,?_,hT i j y⟩
    change P y = 0 at hy
    change P (A i j y) = 0
    rw [← Module.End.mul_apply,(hc i j).eq,Module.End.mul_apply,hy,map_zero]
  change Width b (T x)
  refine stable_width hU ?_ _ ⟨x,hx,rfl⟩
  rintro _ ⟨v,hv,rfl⟩ w i hi
  let F : X →ₗ[ℂ] ℂ := (LinearMap.proj w).comp ((vec k d).toLinearMap.comp T)
  refine null_eigen (hc i i) (hA i) F ?_ hi v hv
  intro y
  change vec k d (T (A i i y)) w = _ * vec k d (T y) w
  rw [hT,HaarTail.diagonal_word]
  simp only [count,HaarTail.countLetter,eq_comm]

end FourierSchur.ExteriorSlice
end

end

-- Main Swap Printing
section

/-! Reindexing arbitrary binary gate printers with a positive-width fallback. -/
set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.MainSwap
open Model EffectiveLibraryBits SmallUniform A2TM
open SmallEraseTM (parameters)

variable {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)}

def ensure (w : ℕ → ℕ) (z : ℕ) :=
  if w z = 0 then Nat.pair 1 1 else z

theorem ensure_fast (h : Fast w) : Fast (ensure w) :=
  A2TM.choose (p:=fun z => w z = 0)
    (EffectiveLibraryBinary.nat_eq.comp (h.pair (fast_const 0)))
    (fast_const (Nat.pair 1 1)) fast_id

theorem ensure_print (h : Fast w) (hw : 1 ≤ w (Nat.pair 1 1))
    (hf : Generation.Uniform parameters w D) :
    let W := fun i => w (ensure w i)
    let F := fun i => D (ensure w i)
    Fast W ∧ (∀ i, 1 ≤ W i) ∧ Generation.Uniform parameters W F ∧
      Generation.Uniform parameters W (fun z => dagger (F z)) := by
  intro W F
  have hk := ensure_fast h
  refine ⟨h.comp hk,?_,uniform_reindex hf hk,uniform_reindex (TMAdjoint.uniform_dagger hf) hk⟩
  intro i
  unfold W ensure
  split
  · exact hw
  · omega

def cubeKey (L a : ℕ) := Nat.pair a (L^3)

theorem cubeKey_fast {α : Type} [Data α] {l a : α → ℕ} (hl : Fast l) (ha : Fast a) :
    Fast (fun i => cubeKey (l i) (a i)) :=
  TMPair.pair.comp (ha.pair (npow hl 3))

theorem cube_uniform {l b : ℕ → ℕ} (hl : Fast l) (hb : Fast b)
    (hw : Fast w) (hf : Generation.Uniform parameters w D) :
    Fast (fun i => w (cubeKey (l i) (b i))) ∧
    Generation.Uniform parameters (fun i => w (cubeKey (l i) (b i)))
      (fun i => D (cubeKey (l i) (b i))) ∧
    Generation.Uniform parameters (fun i => w (cubeKey (l i) (b i)))
      (fun i => dagger (D (cubeKey (l i) (b i)))) := by
  have h := cubeKey_fast hl hb
  exact ⟨hw.comp h,uniform_reindex hf h,uniform_reindex (TMAdjoint.uniform_dagger hf) h⟩

end FourierSchur.MainSwap

end
end

-- Exterior Tint Parity
section

/-! Alternation across all r copies in every group. The sign of a
simultaneous permutation is the product of the copy signs. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops
open ExteriorPulse (Row Slot)
open ExteriorHaar (W Register)
open Finset (sum_congr)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {k l r g n m d : ℕ}
open ExteriorPulse (Order fill sgn weight)
open ExteriorHaar (initial)
open scoped BigOperators
variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

def siteMap (σ : Order Γ r) : Equiv.Perm (Slot Γ r) where
  toFun z := (z.1,(σ z.1).symm z.2)
  invFun z := (z.1,σ z.1 z.2)
  left_inv z := by simp
  right_inv z := by simp

def reindex (σ : Order Γ r) (z : ExteriorPulse.Register Unit Γ r) :
    ExteriorPulse.Register Unit Γ r := (z.1,z.2 ∘ siteMap σ)

def parity (σ : Order Γ r) := ∏ i, sgn (σ i)

theorem filled_map (σ τ : Order Γ r) :
    reindex σ ((),fill τ) = ((),fill (τ*σ⁻¹)) := by
  refine Prod.ext rfl ?_
  funext s
  rfl

theorem reindex_inj (σ : Order Γ r) : Function.Injective (reindex σ) := by
  intro x y h
  refine Prod.ext (Subsingleton.elim _ _) ?_
  funext z
  obtain ⟨u,rfl⟩ := (siteMap σ).surjective z
  exact congrFun (congrArg Prod.snd h) u

theorem weight_parity (σ τ : Order Γ r) :
    weight (τ*σ⁻¹) = parity σ * weight τ := by
  simp only [weight,parity,Pi.mul_apply,Pi.inv_apply,sgn,Equiv.Perm.sign_mul,Equiv.Perm.sign_inv,
    Units.val_mul,Int.cast_mul,Finset.prod_mul_distrib]
  ring

theorem vacuum_parity (σ : Order Γ r) (z : ExteriorPulse.Register Unit Γ r) :
    ExteriorPulse.vacuum Γ r () (reindex σ z) = parity σ * ExteriorPulse.vacuum Γ r () z := by
  unfold ExteriorPulse.vacuum
  conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight σ⁻¹)]
  rw [Finsupp.finsetSum_apply,Finsupp.finsetSum_apply,Finset.mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  simp only [Equiv.coe_mulRight,Finsupp.smul_apply,smul_eq_mul,weight_parity,
    ← filled_map,Fock.basis,Finsupp.single_apply,(reindex_inj σ).eq_iff,mul_assoc]

def Alternating (v : W k l g r) :=
  ∀ (σ : Order (Bool × Fin g) r) (z : Register g r), v (reindex σ z) = parity σ • v z

theorem initial_alternating (ψ : States k l g r) : Alternating (initial ψ) := by
  intro σ z
  change ExteriorPulse.vacuum (Bool × Fin g) r () (reindex σ z) • ψ =
    parity σ • (ExteriorPulse.vacuum (Bool × Fin g) r () z • ψ)
  rw [vacuum_parity,mul_smul]

theorem seed_alternating (d : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (z : Fin D.n) : Alternating (ExteriorHaar.seed d D ψ z) := initial_alternating _

theorem reindex_change (σ : Order Γ r) (z : ExteriorPulse.Register Unit Γ r)
    (s : Slot Γ r) (i : Row r) :
    reindex σ (z.1,Function.update z.2 (siteMap σ s) i) =
      ((reindex σ z).1,Function.update (reindex σ z).2 s i) := by
  refine Prod.ext rfl ?_
  funext t
  by_cases ht : t = s
  · subst t
    simp only [reindex,Function.comp_apply,Function.update_self]
  simp only [reindex,Function.comp_apply,Function.update_of_ne ht,
    Function.update_of_ne ((siteMap σ).injective.ne ht)]

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Flow Loop
section

/-! The end point and pulse count. The subdivision count is
independent of the real time, including the zero branch. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1360
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open PaddedPhysical (countPower smallPower repetitions)
variable {L : ℕ} {a A : ℝ}

theorem half_bound {x z : ℝ} (hx : |x| ≤ z) : |x/2| ≤ z := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [abs_nonneg x]

theorem loop_error (hL : 240 ≤ L)
    (he : (2*(countPower+4+smallPower (A+1) (a+1)*4+1))^2 ≤ L) :
    ((4*repetitions L A a:ℕ):ℝ) * Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by
  have hp := PaddedTime.power_exp (by omega : 1 ≤ L) he
  rw [pow_succ'] at hp
  rw [repetitions,PaddedTime.rounds,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hh := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 4 ≤ L) :
    (4:ℝ) ≤ L) (pow_nonneg (by positivity : (0:ℝ) ≤ L)
    (countPower+4+smallPower (A+1) (a+1)*4))
  refine (mul_le_mul_of_nonneg_right (hh.trans hp) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem loop_count (hL : 240 ≤ L) (A a : ℝ) (dual : Bool) (y : ℝ) :
    (4*repetitions L A a) * (PaddedPhysical.schedule L dual y).length ≤
      L^(countPower+4+smallPower (A+1) (a+1)*4+countPower+1) := by
  rw [mul_assoc,pow_succ']
  exact Nat.mul_le_mul (by omega) (PaddedPhysical.schedule_count hL A a dual y)

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Batch
section

/-! Literal one-word and repeated gate lists. Hybrids compare with
the ideal vector at each prefix, so no promise is imposed on errors. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1360
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open Model (Circuit Space append_cost)
open PaddedPhysical (iterate_bound)
variable {m s : ℕ} {ε : ℝ}

def gates (V : ℕ → Circuit m) (t : ℕ) : Circuit m := (List.range t).flatMap V
def batch (V : ℕ → Circuit m) (t h : ℕ) := (List.replicate h (gates V t)).flatten

theorem gates_succ (V : ℕ → Circuit m) (t : ℕ) :
    gates V (t+1) = gates V t ++ V t := by simp [gates,List.range_succ]

theorem batch_succ (V : ℕ → Circuit m) (t h : ℕ) :
    batch V t (h+1) = batch V t h ++ gates V t := by
  rw [batch,List.replicate_succ',List.flatten_append,List.flatten_singleton]
  rfl

theorem single_error {E : Type} (V : ℕ → Circuit m) (S : E → Space m)
    (x : ℕ → E) (t : ℕ)
    (he : ∀ i < t, ‖Model.run (V i) (S (x i))-S (x (i+1))‖ ≤ ε) :
    ‖Model.run (gates V t) (S (x 0))-S (x t)‖ ≤ (t:ℝ)*ε := by
  induction t with
  | zero =>
    change ‖S (x 0) - S (x 0)‖ ≤ ((0:ℕ):ℝ)*ε
    simp
  | succ t ih =>
    rw [gates_succ,Model.run_append,Nat.cast_succ,add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Model.run (V t) (S (x t))) _).trans ?_
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact add_le_add (ih (fun i hi => he i (by omega))) (he t (by omega))

theorem batch_power (V : ℕ → Circuit m) (t h : ℕ) (x : Space m) :
    Model.run (batch V t h) x =
      ((Model.run (gates V t)).toLinearEquiv.toLinearMap^h) x := by
  induction h with
  | zero => rfl
  | succ h ih => rw [batch_succ,Model.run_append,ih,pow_succ',Module.End.mul_apply]; rfl

theorem batch_bound {E : Type} (V : ℕ → Circuit m) (S : E → Space m)
    (P : E → Prop) (f : E → E) (t h : ℕ)
    (hf : ∀ y, P y → P (f y)) (x : E) (hx : P x)
    (he : ∀ y, P y → ‖Model.run (gates V t) (S y)-S (f y)‖ ≤ ε) :
    ‖Model.run (batch V t h) (S x)-S (f^[h] x)‖ ≤ (h:ℝ)*ε := by
  rw [batch_power]
  exact iterate_bound P f S (Model.run (gates V t)).toLinearEquiv.toLinearMap ε
    (fun _ => LinearIsometryEquiv.norm_map _ _) hf he x hx h

theorem gates_length (V : ℕ → Circuit m) (t : ℕ)
    (hV : ∀ i < t, (V i).length ≤ s) : (gates V t).length ≤ t*s := by
  induction t with
  | zero => simp [gates]
  | succ t ih =>
    rw [gates_succ,append_cost,Nat.succ_mul]
    exact Nat.add_le_add (ih fun i hi => hV i (by omega)) (hV t (by omega))

theorem batch_length (V : ℕ → Circuit m) (t h : ℕ)
    (hV : ∀ i < t, (V i).length ≤ s) : (batch V t h).length ≤ h*t*s := by
  induction h with
  | zero => simp [batch]
  | succ h ih =>
    rw [batch_succ,append_cost,Nat.succ_mul,Nat.add_mul]
    exact Nat.add_le_add ih (gates_length V t hV)

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Timing
section

/-! Digital timing errors are charged on the actual trajectory of the
seed register. The derivative bound is the length-one observable of
the moment theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1360
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open HaarLoops ExteriorHaar HaarFinalParam FockUnitary
open HaarDynamics (PulseChoice replicateOp diag)
open PaddedPhysical (countPower smallPower repetitions backwards times)
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
variable {k l g r n L c K d h : ℕ} {a A C σ : ℝ}

open FourierSchur.Pulse (reverseWord)
open PaddedPhysical (prefix_budget)

section Rotation
variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : I → Module.End ℂ E} (F : Duhamel.Flow X)

theorem motion_error (j : I) (s t : ℝ) (v : E) :
    ‖F.P j s v - F.P j t v‖ ≤ |s-t| * ‖X j v‖ := by
  have hd (u : ℝ) (_ : u ∈ Set.univ) :
      DifferentiableAt ℝ (fun w => F.P j w v) u :=
    (Duhamel.derivative F j v u).differentiableAt
  have hb (u : ℝ) (_ : u ∈ Set.univ) :
      ‖deriv (fun w => F.P j w v) u‖ ≤ ‖X j v‖ := by
    rw [(Duhamel.derivative F j v u).deriv,F.intertwine,F.norm]
  simpa only [Real.norm_eq_abs,mul_comm] using
    (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le hd hb
      (Set.mem_univ t) (Set.mem_univ s)

theorem reverse_inverse (w : FourierSchur.Pulse.Word I) :
    reverseWord (reverseWord w) = w := by
  simp [reverseWord,List.map_reverse,Function.comp_def]

end Rotation

theorem prefix_timing (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (y : ℝ)
    (x : Total k l g r n)
    (hL : 240 ≤ L) (hσ : |σ| ≤ ((L:ℝ)^(smallPower A a))⁻¹)
    (hm : DuhamelRemainder.Moment (E:=Total k l g r n) (grid k l r n hg dual) L
      (L^countPower) (((L:ℝ)^(degree countPower))⁻¹)
      (Real.exp ((4*a)*L)) ((L:ℝ)^(degree countPower)) σ x)
    (i : ℕ) (q : PulseChoice) (s t : ℝ) :
    let F := grid k l r n hg dual
    let z := Duhamel.evolve (E:=Total k l g r n) F ((PaddedPhysical.schedule L dual y).take i) σ x
    ‖F.P q s z - F.P q t z‖ ≤ |s-t| * (Real.exp ((4*a)*L) * (L:ℝ)^(degree countPower)) := by
  intro F z
  have hp := prefix_budget hL hσ dual y i
  let w := (PaddedPhysical.schedule L dual y).take i
  have he := hm (reverseWord w) (by simpa [reverseWord,w] using hp.1)
    (by rw [FourierSchur.Pulse.charge_reverse]; exact hp.2) [] q (by simp)
  rw [← reverse_evolution,reverse_inverse] at he
  simp only [List.length_nil,zero_add,pow_one,Duhamel.nest] at he
  exact (motion_error (E:=Total k l g r n) F q s t z).trans
    (mul_le_mul_of_nonneg_left he (abs_nonneg _))

end FourierSchur.ExteriorFlow.Program

end
end
