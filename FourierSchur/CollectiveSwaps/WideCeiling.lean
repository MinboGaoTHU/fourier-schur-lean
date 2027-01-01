import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.Recursion.RecursionNodeBatch
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.CollectiveSwaps.RatioLarge
import FourierSchur.Interactions.NextPrintGrid
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.Interactions.NextTracePlan
import FourierSchur.ExteriorPowers.ExteriorFlowBinary
import FourierSchur.AlphabetCircuits.ScheduleTM
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.AlphabetCircuits.BankOuter
import FourierSchur.PulseGeneration.Trace
import FourierSchur.PulseGeneration.EdgePhysical

-- Main Swap Wide Ceiling
section

/-! A monotone binary upper bound for all slot widths up to an address.
A maximum over an exponentially large table is never evaluated by the
printer. An ordinary polynomial bounds the number of output bits. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5200
noncomputable section
open scoped Classical
namespace FourierSchur.MainSwap.Wide
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM Polynomial
open InteractionLayerNext (printSlotKey printSlotKey_fast reqN reqD reqM
  reqN_fast reqD_fast reqM_fast)

theorem poly_small {m : ℕ → ℕ} (h : Small m) (p : Polynomial ℕ) :
    Small (fun i => p.eval (m i)) := by
  induction p using Polynomial.induction_on' with
  | add p q ih ij => simp only [eval_add];exact ih.add ij
  | monomial i a => simp only [eval_monomial];exact (Small.const a).mul (h.pow i)

theorem poly_mono (p : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) :
    p.eval m ≤ p.eval n := by
  induction p using Polynomial.induction_on' with
  | add p q ih ij => rw [eval_add,eval_add];exact Nat.add_le_add ih ij
  | monomial i a => rw [eval_monomial,eval_monomial];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

theorem width_ceiling {f : ℕ → ℕ} (h : Fast f) :
    ∃ W : ℕ → ℕ, Fast W ∧ ∀ i j, i ≤ j → f i ≤ W j := by
  obtain ⟨p,hp⟩ := h.output_bound
  have hm : Small (fun i : ℕ => Nat.clog 2 (i+1)) :=
    RowHalvingPrint.small_clog.comp (SmallUniform.nplus fast_id (fast_const 1))
  refine ⟨_,A2TMSqrt.power (poly_small hm p),?_⟩
  intro i j hij
  refine (TMRequest.value_lt (f i)).le.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((hp i).trans (poly_mono p ?_)))
  exact TMRequest.size_bound _ _ ((Nat.lt_succ_of_le hij).trans_le (Nat.le_pow_clog (by decide) (j+1)))

theorem pair_mono {i j k l : ℕ} (hi : i ≤ k) (hj : j ≤ l) :
    Nat.pair i j ≤ Nat.pair k l := by
  have ha : Nat.pair i j ≤ Nat.pair k j := by
    rcases hi.eq_or_lt with rfl | h
    · exact le_rfl
    exact (Nat.pair_lt_pair_left _ h).le
  refine ha.trans ?_
  rcases hj.eq_or_lt with rfl | h
  · exact le_rfl
  exact (Nat.pair_lt_pair_right _ h).le

def extra (V : ℕ → Σ n, Circuit n) (N M D : ℕ) :=
  if h : Fast (fun i => (V i).1) then
    (width_ceiling h).choose (printSlotKey N D M D)
  else
    (Finset.range (M+1)).sup fun u =>
      (Finset.range (D+1)).sup fun j => (V (printSlotKey N D u j)).1

theorem extra_ge {K j M D : ℕ} (V : ℕ → Σ n, Circuit n) (N : ℕ)
    (hK : K ≤ M) (hj : j ≤ D) :
    (V (printSlotKey N D K j)).1 ≤ extra V N M D := by
  unfold extra
  split
  · rename_i h
    refine (width_ceiling h).choose_spec.2 _ _ ?_
    exact pair_mono (pair_mono le_rfl (pair_mono (pair_mono hK le_rfl) le_rfl)) hj
  · exact (Finset.le_sup (f:=fun j => (V (printSlotKey N D K j)).1)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
      (Finset.le_sup (f:=fun u => (Finset.range (D+1)).sup fun j =>
        (V (printSlotKey N D u j)).1) (Finset.mem_range.mpr (Nat.lt_succ_of_le hK)))

theorem extra_fast {V : ℕ → Σ n, Circuit n} (h : Fast (fun i => (V i).1)) :
    Fast (fun i => extra V (reqN i) (reqM i) (reqD i)) := by
  simp only [extra,dif_pos h]
  exact (width_ceiling h).choose_spec.1.comp (printSlotKey_fast reqN_fast reqD_fast reqM_fast reqD_fast)

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Rack
section

/-! Each job uses the installed gate list with its own workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical InteractionLayerNext
open InteractionLayerNext.Slot (Job)
open InteractionLayerPrice (peak)
open InteractionLayerVoucher (cap book)
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
  {n N M d D G P : ℕ} {δ : ℝ} {X : Type} {x y : X → Space n}

/-- Acts and wiring use a separate workspace multiplier, but price
and square sums always use the smaller logical budget. -/
structure Rack (V : ℕ → Σ n, Circuit n) (lib : Library) (P N M D G : ℕ) (δ : ℝ) : Prop where
  threshold : QueryPulseThreshold.threshold ((1:ℝ)+4+6) 1 10 ≤ N
  positive : 0 < G
  bits : slotBits N ≤ G
  nonneg : 0 ≤ δ
  tolerance : δ ≤ Real.exp (-QueryPulseThreshold.callExponent ((1:ℝ)+4+6) 1 10 * N)
  slots : ∀ K j, 0 < K → K ≤ M → 0 < j → j ≤ D →
    Slot (V (printSlotKey N D K j)) lib (slotBits N) K j D (G*(P+1)) δ
  price : ∀ K j, 0 < K → K ≤ M → 0 < j → j ≤ D →
    let v := V (printSlotKey N D K j)
    ∃ g ≤ K*G, ∃ l : List ℕ, squares l ≤ K*G ∧ Billed lib v.2 g l ∧
      ∀ b ∈ l, (b:ℝ) ≤ max 1 ((K:ℝ)/D)*G

theorem job (h : Rack V lib P N M D G δ) (hD : d ≤ D)
    (u : Job n (slotBits N)) (hk : 0 < u.K) (hm : u.K ≤ M)
    (hj : 0 < u.j) (hd : u.j ≤ d)
    (hs : u.acts D x y) (hx : ∀ i, ‖x i‖ ≤ 1) :
    Paid P (InteractionLayerVoucher.book V N M d D G) x y (u.K*G) (u.K*G) (InteractionLayerVoucher.cap M G)
      (δ + roundoff (slotBits N) M d D) := by
  have hv := h.slots u.K u.j hk hm hj (hd.trans hD)
  have hδ := h.nonneg
  have ht : Slot.width (slotBits N) u.K u.j ≤ (V (printSlotKey N D u.K u.j)).1 ∧
      (V (printSlotKey N D u.K u.j)).1 - Slot.width (slotBits N) u.K u.j ≤ u.K*(G*(P+1)) :=
    hv.fits (le_refl u.K)
  let v := V (printSlotKey N D u.K u.j)
  have hb : Billed (Extended (InteractionLayerVoucher.book V N M d D G)) v.2 0 [Nat.sqrt (u.K*G)] :=
    .call (.seed ⟨u.K,⟨u.j,hk,hm,hj,hd,rfl⟩,rfl⟩)
  refine ⟨n+u.K*(G*(P+1)),Nat.le_add_right ..,Nat.le_add_right ..,
    by rw [Nat.mul_assoc],by rw [Nat.mul_assoc],
    u.code V N D (u.K*(G*(P+1))),0,Nat.zero_le _,[Nat.sqrt (u.K*G)],?_,?_,?_,?_⟩
  · simpa only [squares,List.map_singleton,List.sum_singleton,pow_two] using Nat.sqrt_le (u.K*G)
  · intro b hmem
    rw [List.mem_singleton] at hmem
    subst b
    refine (Nat.cast_le.mpr ((Nat.sqrt_le_self _).trans (Nat.mul_le_mul_right G hm))).trans ?_
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_left _ _)
  · rw [Job.code,Slot.single,dif_pos ht]
    exact (hb.place (Slot.dock u.e ht.1)).place
      (SmallUniform.widenLayout (Nat.add_le_add_left ht.2 n))
  · intro i
    rw [Job.code,ReachPad_add]
    have hf := Slot.Job.error hs hv (M:=u.K) le_rfl le_rfl hd hδ
      (hj.trans_le (hd.trans hD)) i
    have he : 0 ≤ δ + roundoff (slotBits N) u.K d D := by unfold roundoff; positivity
    exact hf.trans ((mul_le_of_le_one_right he (hx i)).trans
      (add_le_add le_rfl (roundoff_mono _ _ hm le_rfl)))

theorem schedule (h : Rack V lib P N M D G δ)
    (hD : d ≤ D) {q : List (ℕ × ℕ)} (hq : Suitable M d q)
    (hs : Schedule (slotBits N) D q x y) (hx : ∀ i, ‖x i‖ ≤ 1) :
    Paid P (InteractionLayerVoucher.book V N M d D G) x y (work q*G) (work q*G) (InteractionLayerVoucher.cap M G)
      (q.length * (δ + roundoff (slotBits N) M d D)) := by
  induction q generalizing x with
  | nil =>
    change x = y at hs
    subst y
    simpa [work] using Paid.ordinary (P:=P) (lib:=InteractionLayerVoucher.book V N M d D G) (H:=InteractionLayerVoucher.cap M G) (Reach.refl x).close
  | cons a q ih =>
    obtain ⟨K,j⟩ := a
    obtain ⟨hk,hK,hj,hd⟩ := hq K j List.mem_cons_self
    obtain ⟨z,hz,hs⟩ := hs
    have ht := ih (fun i j h => hq i j (List.mem_cons_of_mem _ h)) hs
      (fun i => (hz.norm i).trans_le (hx i))
    obtain ⟨u,he,hu⟩ := Slot.step_iff.mp hz
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have ew : work ((u.K,u.j)::q) = u.K + work q := by simp [work]
    rw [ew,add_mul,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm _ (δ+_)]
    exact (job h hD u hk hK hj hd hu hx).trans ht

end FourierSchur.MainSwap.Wide

namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical QueryCapacity InteractionLayerShare
open InteractionLayerNext (Installed slotBits)
open SchurControl (store energy)
open SmallCycleControl (off off_injective)
open InteractionLayerPrice (peak)
open InteractionLayerVoucher (book cap)
open QuerySegmentsBank (Bank reach_norm)
variable {V : ℕ → Σ n, Circuit n} {n m N D M d G P g W : ℕ} {X : Type} {δ ε : ℝ} {lib : Library}
  {u : X × Positive M → Space n} {v : X × Positive M → Space m}

theorem path (h : Path (slotBits N) D M d X u v g W ε) (hV : Rack V lib P N M D G δ)
    (_hd : 0 < d) (hD : d ≤ D)
    (a : X → ℂ) (hx : ∀ i, ‖collect a u i‖ ≤ 1) :
    Paid P (InteractionLayerVoucher.book V N M d D G) (collect a u) (collect a v) (g + W*G) (W*G) (InteractionLayerVoucher.cap M G)
      (ε + W*(δ + roundoff (slotBits N) M d D)) := by
  induction h with
  | wire hw =>
    simp only [zero_mul,add_zero,Nat.cast_zero]
    exact Paid.ordinary (collect_reach a hw).close
  | query hs hq =>
    rw [zero_add,zero_add]
    have ht := hV.nonneg
    exact (schedule hV hD hs (collect_schedule a (fun q hq => (hs q.1 q.2 hq).2.2.1) hq) hx).mono le_rfl le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count_le _ hs))
        (by unfold roundoff; positivity))
  | loss he _ hu =>
    simp only [zero_mul,add_zero,Nat.cast_zero]
    exact Paid.ordinary (Close.of_norm fun i => (sq_le_sq₀ (norm_nonneg _) he).mp
      ((collect_dist a _ _ i).trans_le (hu a hx i)))
  | trans h₁ _ ih₁ ih₂ =>
    have ht := (ih₁ hx).trans (ih₂ (fun i => (collect_mono a h₁.contract i).trans (hx i)))
    exact ht.mono (le_of_eq (by ring)) (le_of_eq (by ring)) le_rfl
      (le_of_eq (by push_cast; ring))
  | mono _ hg hw he ih =>
    have ht := hV.nonneg
    have hf := Nat.mul_le_mul_right G hw
    exact (ih hx).mono (Nat.add_le_add hg hf) hf le_rfl
      (add_le_add he (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw)
        (by unfold roundoff; positivity)))

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Shared
section

/-! The shared bus price uses the logical-bit budget, separately
from the swap workspace. The same holds after all phase queries. -/
set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.MainSwap.Wide
open InteractionLayerVoucher (cap book)
open Model (Circuit)
open InteractionLayerLedger (digits cycles err evolveAll priceBound wide_price wide_precision)
open InteractionLayerLedger.Comb (band_price)
open InteractionLayerShare (collect live weight initial finalAmp gateCost)
open QueryPhysical QuerySegmentsBank
open QueryPulseThreshold (threshold callBits callExponent)
open InteractionLayerPrice (peak)
open PhaseLogCalls (Inside)
open PhaseLogRetained (scale)
open PhaseLogResult (program)
open InteractionLayerLength (UnitInput)

open InteractionLayerNext (Installed)
open InteractionLayerNext.BandTree (BandRoute align table_depth)
variable {M d D N G P t g w : ℕ} {h δ : ℝ} {lib : Library} {X : Type}
    {V : ℕ → Σ n, Circuit n} [Nonempty (Fin d)]

theorem forward (hd : 2 ≤ d)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N) (hMD : M ≤ D^2) (hw : w ≤ D)
    (hj : d ≤ D) (hD : (D:ℝ) ≤ Real.exp N)
    (hV : Rack V lib P N M D G δ)
    (ht : 2 ≤ t) (hG : G ≤ N^t) (hg : gateCost M g ≤ M*N^t)
    (hr : BandRoute M d w D N 10 g (1+4) (by omega) X) :
    Forward P (InteractionLayerVoucher.book V N M d D G) M d w N 10 D (priceBound M N 10 t (1+4))
      (priceBound M N 10 t (1+4)) (cap M G) (Real.exp (-(1+4)*N)) (by omega) X := by
  have hd₁ : 0 < d := by omega
  have hL : threshold ((1:ℝ)+4+6) 1 10 ≤ N := hV.threshold
  intro z hz v a hv hx
  have hs := align (by norm_num : (0:ℝ) ≤ 1+4) hL hd₁ hj hMD hw hm hD hz v hv
  have he : 0 ≤ err N (1+4) := by unfold err; positivity
  have hp := table_depth (n:=cycles N 10 (1+4)) (b:=N^6) (x:=v) (y:=evolveAll z v)
    hd hM he hr hs
  have hpay := path hp hV hd₁ hj a hx
  have hbnd := band_price hL hm ((Nat.cast_le.mpr hj).trans hD)
  have hg' := wide_price hL hm ht hG hg hbnd
  have ht' := wide_precision hL hm ((Nat.cast_le.mpr hj).trans hD)
    (hd₁.trans_le hj) hbnd hV.tolerance
  exact hpay.mono hg' (Nat.le_add_left _ _ |>.trans hg') le_rfl ht'

end FourierSchur.MainSwap.Wide

namespace FourierSchur.MainSwap.Wide
open RowHalvingPaid (rank tag_price)
open InteractionLayerLength (UnitInput tagFee basis result common_script)
open InteractionLayerShare (collect live initial finalAmp weight backward)
open InteractionLayerPrice (peak)
open QueryPhysical (Library)
open InteractionLayerLedger (priceBound)
open QueryPulseThreshold (threshold pulseDegree)
open PhaseLogCalls (Query Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)
open SmallCycleControl (bits registers)
open RectRegisters (A)
variable {M d w L r t D G : ℕ} {a h : ℝ} {lib : Library}

open RowHalvingScale (vec)
open CutWidthProjection (Inputs)
open AppendPort (column)
def Sector (P : ℕ) (lib : Library) (M d v : ℕ) (hd : 1 ≤ d) (t : ℝ)
    (Q F : ℕ) (H δ : ℝ) : Prop :=
  Paid P lib (fun a : RectShift.UnitVec (Inputs M d v) => vec (column hd 1) a.val)
    (fun a => vec (column hd t) a.val) Q F H δ

theorem shared_finish (ha : 0 ≤ a) : ∃ B : ℝ, 0 < B ∧
    ∀ L r : ℕ, threshold (a+4+6) 1 r ≤ L → B ≤ L →
    ∃ n p : ℕ, Odd p ∧ (program n p (-1)).length ≤ L^3 ∧ Inside (-1) (program n p (-1)) ∧
    ∀ {M d w D G t P : ℕ} {lib : Library} [Nonempty (Fin d)], ∀ hd : 2 ≤ d,
      1 ≤ M → (M:ℝ) ≤ Real.exp L → (d:ℝ) ≤ Real.exp L → ∀ h ∈ Set.Icc (-1:ℝ) 0,
      Paid P lib (collect (M:=M) (X:=UnitInput M d w) weight (live (by omega : 1 ≤ d) initial))
        (collect weight (live (by omega : 1 ≤ d) (finalAmp ((program n p (-1)).map (scale (-h))))))
        ((program n p (-1)).length * priceBound M L r t (a+4))
        ((program n p (-1)).length * priceBound M L r t (a+4))
        (peak M D G) ((program n p (-1)).length * Real.exp (-(a+4)*L)) →
      Sector P lib M d w (by omega) (Real.exp (-Real.pi*h))
        (M*L^RowHalvingPaid.rank a r t) (M*L^RowHalvingPaid.rank a r t) (peak M D G) (Real.exp (-a*L)) := by
  obtain ⟨B,hB,hcommon⟩ := common_script (A:=a+1) (by linarith)
  refine ⟨B,hB,?_⟩
  intro L r hl hb
  have hL := (QueryPulseThreshold.base hl).1
  obtain ⟨n,p,ho,hn,hi,he⟩ := hcommon L (by omega) hb
  refine ⟨n,p,ho,hn,hi,?_⟩
  intro M d w D G t P lib inst hd hm hM hd' h hh hs
  have hd₁ : 1 ≤ d := by omega
  have h₁ := (Paid.ordinary (InteractionLayerShare.forward (M:=M) (w:=w) hd₁).close).trans hs
  have h₂ := h₁.trans (Paid.ordinary (backward hd₁ _).close)
  have h₃ := h₂.trans (Paid.ordinary (he (w:=w) hd hM hd' h hh))
  simp only [add_zero,zero_add] at h₃
  let u := pulseDegree (a+4+6) 1 r + 4*t + 21
  have hf : (program n p (-1)).length * priceBound M L r t (a+4) ≤ M*L^u := by
    refine (Nat.mul_le_mul_right _ hn).trans_eq ?_
    unfold priceBound u
    ring
  have ht : tagFee M d + tagFee M d ≤ M*L^u :=
    (tag_price hl hm hM hd').trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega : 0 < L) (by unfold u; omega)))
  have hx : 2*(M*L^u) ≤ M*L^RowHalvingPaid.rank a r t := by
    rw [show RowHalvingPaid.rank a r t = u+1 from rfl,pow_succ L u,← Nat.mul_assoc M (L^u) L,Nat.mul_comm 2 (M*L^u)]
    exact Nat.mul_le_mul_left _ (by omega)
  refine h₃.mono (by omega) (by omega) le_rfl ?_
  have herr := QueryPulse.call_tolerance hn (a+1)
  rw [show a+1+((3:ℕ):ℝ) = a+4 by norm_num; ring] at herr
  linarith only [herr,QueryPulse.three_errors hL a,Real.exp_pos (-(a+1)*L)]

end FourierSchur.MainSwap.Wide

namespace FourierSchur.MainSwap.Wide
open InteractionLayerVoucher (cap book)
open InteractionLayerPanel (common_installed control_price)
open Model (Circuit)
open QueryPhysical (Library)
open InteractionLayerNext (Installed)
open InteractionLayerLedger (priceBound)
open InteractionLayerLength (UnitInput)
open InteractionLayerShare (collect live weight initial finalAmp)
open QueryPulseThreshold (callBits)
open InteractionLayerPrice (peak)
open PhaseLogRetained (scale)
open PhaseLogResult (program)

variable {M d D w N G P t : ℕ} {h δ : ℝ} {lib : Library}
  {V : ℕ → Σ n, Circuit n}

theorem shared [Nonempty (Fin d)] (n p : ℕ) (hd : 2 ≤ d)
    (hc : RowHalvingScale.Valid M 1 N ⟨⟨M,d,w,false⟩,D,h⟩)
    (ht : 2 ≤ t) (hG : G ≤ N^t) (hV : Rack V lib P N M D G δ) :
    Paid P (InteractionLayerVoucher.book V N M d D G) (collect (M:=M) (X:=UnitInput M d w) weight (live (by omega) initial))
      (collect weight (live (by omega) (finalAmp ((program n p (-1)).map (scale (-h))))))
      ((program n p (-1)).length * priceBound M N 10 (4*t+51) ((1:ℝ)+4))
      ((program n p (-1)).length * priceBound M N 10 (4*t+51) ((1:ℝ)+4)) (cap M G)
      ((program n p (-1)).length * Real.exp (-((1:ℝ)+4)*N)) := by
  rcases hc with ⟨_,hM,hm,_,hMD,_,hw,_,hs,hD,hh⟩
  have hl := (QueryPulseThreshold.base hV.threshold).1
  have hg := hG.trans (Nat.pow_le_pow_right (by omega : 0 < N) (by omega : t ≤ 4*t+51))
  exact script hd
    (forward hd hM hm hMD hw hs hD hV (by omega) hg (control_price hV.threshold hM hm t)
      (InteractionLayerPanel.common hV.threshold ht hM hm ((Nat.cast_le.mpr hs).trans hD)
        (hV.bits.trans hG) (by omega) (le_trans (by omega : 1 ≤ d) hs) hw)) hh
    (PhaseLogResult.parameters (by norm_num) n p)

open RowHalvingPaid (rank)

theorem sector : ∃ B : ℝ, 0 < B ∧
    ∀ {M d D w N G P t : ℕ} {h δ : ℝ} {lib : Library} {V : ℕ → Σ n, Circuit n},
    B ≤ N → ∀ hd : 2 ≤ d, RowHalvingScale.Valid M 1 N ⟨⟨M,d,w,false⟩,D,h⟩ →
    2 ≤ t → G ≤ N^t → Rack V lib P N M D G δ →
    Sector P (InteractionLayerVoucher.book V N M d D G) M d w (by omega) (Real.exp (-Real.pi*h))
      (M*N^RowHalvingPaid.rank 1 10 (4*t+51)) (M*N^RowHalvingPaid.rank 1 10 (4*t+51))
      (peak M M (M*G)) (Real.exp (-(N:ℝ))) := by
  obtain ⟨B,hB,hf⟩ := shared_finish (a:=1) (by norm_num)
  refine ⟨B,hB,?_⟩
  intro M d D w N G P t h δ lib V hN hd hc ht hG hV
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨n,p,_,_,_,hs⟩ := hf N 10 hV.threshold hN
  have hrun := shared n p hd hc ht hG hV
  obtain ⟨_,hM,hm,_,_,_,_,_,hj,hD,h₁,h₂,_⟩ := hc
  have hdone := hs (D:=M) (G:=M*G) hd hM hm ((Nat.cast_le.mpr hj).trans hD) h ⟨h₁,h₂⟩ hrun
  simpa only [neg_mul,one_mul] using hdone

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Trace
section

/-! The device width is bounded before the substitution. Only real
ordinary gates, the sum of squared dimensions and the largest label
enter the two prices. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical Control OriginalAlphabet InteractionLayerNext
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
    {N M d D B F n m a k g k' g' K j P G q : ℕ} {δ H J : ℝ}
    {c c' : Circuit n} {l l' ks ks' : List ℕ}

def Trace (V : ℕ → Σ n, Circuit n) (lib : Library) (P N M d D B : ℕ) (H : ℝ)
    (v : Σ n, Circuit n) (l : List ℕ) :=
  v.1 ≤ B*(P+1) ∧
  (∃ g ≤ B, ∃ ks : List ℕ, ks.sum ≤ B ∧ Billed (Extended (slotLibrary V N M d D)) v.2 g ks) ∧
  (∃ g ≤ B, Billed (Extended lib) v.2 g l ∧ Billed (Extended lib) (dagger v.2) g l.reverse) ∧
  squares l ≤ B ∧ ∀ b ∈ l, (b:ℝ) ≤ H

theorem Trace.narrow {v : Σ n, Circuit n} (P : ℕ)
    (h : InteractionLayerNext.Trace V lib N M d D B H v l) : Trace V lib P N M d D B H v l :=
  ⟨h.1.trans (Nat.le_mul_of_pos_right _ (by omega)),h.2⟩

theorem Trace.mono {v : Σ n, Circuit n} (h : Trace V lib P N M d D B H v l)
    (hf : B ≤ F) (hj : H ≤ J) : Trace V lib P N M d D F J v l := by
  obtain ⟨hw,⟨g,hg,ks,hk,hb⟩,⟨g',hg',hc⟩,hs,he⟩ := h
  exact ⟨hw.trans (Nat.mul_le_mul_right _ hf),⟨g,hg.trans hf,ks,hk.trans hf,hb⟩,
    ⟨g',hg'.trans hf,hc⟩,hs.trans hf,fun b h => (he b h).trans hj⟩

namespace Rack
theorem device_call (h : Rack V lib P N M D G δ) (hD : d ≤ D)
    (hc : Extended (slotLibrary V N M d D) n K c) :
    ∃ g ≤ K*G, ∃ l : List ℕ, squares l ≤ K*G ∧ Billed (Extended lib) c g l ∧
      ∀ b ∈ l, (b:ℝ) ≤ max 1 ((M:ℝ)/D)*G := by
  induction hc with
  | seed hs =>
    obtain ⟨j,hk,hM,hj,hd,he⟩ := hs
    have hreal := h.price _ j hk hM hj (hd.trans hD)
    unfold InteractionLayerNext.printSlotKey at hreal
    rw [← he] at hreal
    obtain ⟨g,hg,l,hl,hb,hm⟩ := hreal
    refine ⟨g,hg,l,hl,hb.extend,fun b hb => (hm b hb).trans ?_⟩
    gcongr
  | inverse _ ih =>
    obtain ⟨g,hg,l,hl,hb,hm⟩ := ih
    exact ⟨g,hg,l.reverse,by simpa [squares] using hl,hb.dagger,
      fun b ho => hm b (List.mem_reverse.mp ho)⟩
  | conjugate _ ih =>
    obtain ⟨g,hg,l,hl,hb,hm⟩ := ih
    exact ⟨g,hg,l,hl,hb.conjugate,hm⟩
  | layout e _ ih =>
    obtain ⟨g,hg,l,hl,hb,hm⟩ := ih
    exact ⟨g,hg,l,hl,hb.place e,hm⟩

/-- Compiling all occurrences in an arbitrary routed bill. No extra
ordinary gates are charged for reindexing a device or reversing its list. -/
theorem outer_receipt (h : Rack V lib P N M D G δ) (hD : d ≤ D)
    (hc : Billed (Extended (slotLibrary V N M d D)) c k ks) :
    ∃ g ≤ k + ks.sum*G, ∃ l : List ℕ, squares l ≤ ks.sum*G ∧
      Receipt V lib N M d D (max 1 ((M:ℝ)/D)*G) c k g ks l := by
  induction hc with
  | gates u =>
    exact ⟨u.length,Nat.le_add_right _ _,[],Nat.zero_le _,Receipt.gates u⟩
  | call hu =>
    obtain ⟨g,hg,l,hl,hb,hm⟩ := h.device_call hD hu
    exact ⟨g,by simpa using hg,l,by simpa using hl,.call hu,hb,hm⟩
  | seq _ _ ih ih' =>
    obtain ⟨g,hg,l,hl,hb⟩ := ih
    obtain ⟨g',hg',l',hl',hb'⟩ := ih'
    refine ⟨g+g',?_,l++l',?_,hb.seq hb'⟩
    · rw [List.sum_append,add_mul]; omega
    · rw [squares_append,List.sum_append,add_mul]
      exact Nat.add_le_add hl hl'

theorem trace (h : Rack V lib P N M D G δ) (hD : d ≤ D)
    (hc : Billed (Extended (slotLibrary V N M d D)) c k ks)
    (hn : n ≤ B*(P+1)) (hg : k + ks.sum*G ≤ B) (hj : max 1 ((M:ℝ)/D)*G ≤ J) :
    ∃ l, Trace V lib P N M d D B J ⟨n,c⟩ l := by
  obtain ⟨g,hg',l,hl,hb⟩ := h.outer_receipt hD hc
  have hu := Nat.le_mul_of_pos_right ks.sum h.positive
  exact ⟨l,hn,⟨k,by omega,ks,by omega,hc⟩,⟨g,by omega,hb.inner,hb.inner.dagger⟩,
    by omega,fun a ha => (hb.cap _ ha).trans hj⟩

end Rack

open RectRegisters (A)
open InteractionLayerVoucher (book pay)

theorem close {w : ℕ} {h ε : ℝ} (hV : Rack V lib P N M D G δ) (hd : 2 ≤ d)
    (hj : d ≤ D) (ht : 0 < h)
    (hs : Sector P (InteractionLayerVoucher.book V N M d D G) M d w (by omega) h B F H ε) :
    ∃ v : Σ n, Circuit n, ∃ l,
      Trace V lib P N M d D (A M d+A M d+B+4*F) (max 1 ((M:ℝ)/D)*G) v l ∧
      Acts v M d w (by omega) h ε := by
  obtain ⟨n,hx,hy,hn,_,c,g,hg,u,hu,_,hc,ha⟩ := hs
  obtain ⟨ks,hb,hk⟩ := pay hc
  have hw : n ≤ (A M d+A M d+B+4*F)*(P+1) := by
    have hh := Nat.le_mul_of_pos_right (A M d+A M d) (by omega : 0 < P+1)
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have hg' : g + ks.sum * G ≤ A M d+A M d+B+4*F :=
    Nat.add_le_add (hg.trans (Nat.le_add_left _ _)) (hk.trans (Nat.mul_le_mul_left _ hu))
  obtain ⟨l,hl⟩ := hV.trace hj hb hw hg' le_rfl
  exact ⟨⟨n,c⟩,l,hl,Acts.normalized (v:=⟨n,c⟩) hd ht hx ha⟩

end FourierSchur.MainSwap.Wide

end
end

-- Exterior Flow Printer
section

/-! A binary generator for the literal sequence of timer calls.
Each selected row may be reused for every subdivision. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open Model Model.Generation Control EffectiveLibraryBits
open SmallEraseTM (parameters uniform_flat)
open SmallUniform (uniform_range indexed)
open SmallAmplifyTM (copies copies_succ uniform_copies)
open OriginalAlphabet.GridPrinter (fadd fmul)
open PaddedPhysical (countPower smallPower)
variable {b m h τ p L : ℕ}

def wires (n τ p b m : ℕ) := n*(τ+2)+(2*p+4)+b+m

def cycle {n : ℕ} (τ p b m h : ℕ) (j : ℕ → Fin n) (U : ℕ → Circuit (2*p+4+b+m)) :=
  instanceList (flat (wires n τ p b m) h) (fun i => Timer.row τ (j i)) U

def circuit {n : ℕ} (A a : ℝ) (L τ p b m h : ℕ) (j : ℕ → Fin n)
    (U : ℕ → Circuit (2*p+4+b+m)) :=
  segment A a L (flat (wires n τ p b m) h) (fun i => Timer.row τ (j i)) U

theorem cycle_lower {n : ℕ} (τ p b m h : ℕ) (j : ℕ → Fin n)
    (U : ℕ → Circuit (2*p+4+b+m)) (i : ℕ) :
    i ≤ (gates (cycle τ p b m h j U) i).length := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [gates_succ,append_cost]
    apply Nat.add_le_add ih
    unfold cycle instanceList
    erw [place_length]
    exact Timer.fire_positive _ _

theorem batch_copies {w : ℕ} (V : ℕ → Circuit w) (t r : ℕ) :
    batch V t r = copies (gates V t) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [batch_succ,copies_succ,ih]

theorem period_fast (A a : ℝ) : Fast (period A a) :=
  fmul (fast_const 4) (OriginalAlphabet.WalkPrinter.power_fast fast_id
      (A2TM.Small.const (countPower+4+smallPower ((A+1)+1) (a+1)*4)))

theorem period_lower (A a : ℝ) (hL : 0 < L) : 1 ≤ period A a L := by
  unfold period PaddedPhysical.repetitions PaddedTime.rounds
  exact Nat.mul_pos (by decide) (Nat.pow_pos hL)

variable {X T P B F H N : ℕ → ℕ}

theorem circuit_print (A a : ℝ) (hX : Fast X) (hx : ∀ z, 0 < X z)
    (ht : Fast T) (hp : Fast P) (hb : Fast B) (hf : Fast F) (hh : Fast H)
    (hn : Fast N) (J : ∀ z, ℕ → Fin (N z))
    (hJ : Fast (fun z : ℕ => (J z.unpair.1 z.unpair.2).val))
    {U : ∀ z, ℕ → Circuit (2*P z+4+B z+F z)}
    (hu : Uniform parameters _ (indexed U)) :
    let W := fun z => wires (N z) (T z) (P z) (B z) (F z) + H z
    let S := fun z => circuit A a (X z) (T z) (P z) (B z) (F z) (H z) (J z) (U z)
    Fast W ∧ Uniform parameters W S ∧ Uniform parameters W (fun z => dagger (S z)) := by
  intro W S
  have h₁ := TMPair.unpair.fst
  have hc := OriginalAlphabet.PulseAddress.fast_total.comp hX
  have hw : Fast W := fadd (fadd (fadd (fadd (fmul hn (fadd ht (fast_const 2)))
    (fadd (fmul (fast_const 2) hp) (fast_const 4))) hb) hf) hh
  let V := fun z => cycle (T z) (P z) (B z) (F z) (H z) (J z) (U z)
  have hr : Uniform parameters _ (indexed V) :=
    uniform_flat (Timer.fire_print (fun z : ℕ => J z.unpair.1 z.unpair.2) hJ (hn.comp h₁) (ht.comp h₁) (hp.comp h₁)
      (hb.comp h₁) (hf.comp h₁) hu) (fun z => H z.unpair.1) (hw.comp h₁)
  have hi := uniform_range V hw hc (fun z => cycle_lower _ _ _ _ _ (J z) (U z) _) hr
  have hv := uniform_copies hi ((period_fast A a).comp hX) (fun z => period_lower _ _ (hx z))
  have he : S = fun z => copies (gates (V z) (OriginalAlphabet.PulseAddress.total (X z))) (period A a (X z)) :=
    funext (fun z => batch_copies _ _ _)
  rw [he]
  exact ⟨hw,hv,TMAdjoint.uniform_dagger hv⟩

end FourierSchur.ExteriorFlow.Program

end
end

-- Main Swap Wide Choice
section

/-! A common layer over the seven request fields, using actual slot
widths. The gate and square-sum exponent does not include this width. -/
set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical InteractionLayerNext
open QueryPulseThreshold (base digits)
open InteractionLayerVoucher (degree degree_ge price reprice)
open scoped Classical

abbrev Pool (V : ℕ → Σ n, Circuit n) (lib : Library) (N M D G : ℕ) (δ : ℝ) :=
  Rack V lib (extra V N M D) N M D G δ

def ExistsAt (V : ℕ → Σ n, Circuit n) (t N₀ e : ℕ) : Prop :=
  ∀ N ≥ N₀, ∀ M d w D a b : ℕ, ∀ lib G δ,
    let h := -((a:ℝ)/b)
    let c : RowHalvingScale.Call := ⟨⟨M,d,w,false⟩,D,h⟩
    RowHalvingScale.Valid M 1 N c → 0 < b → (b:ℝ) ≤ 2*Real.exp N →
    G ≤ N^t → Pool V lib N M D G δ →
    ∃ v : Σ n, Circuit n, ∃ l, Trace V lib (extra V N M D) N M d D (M*N^e)
      (max 1 ((M:ℝ)/D)*(N:ℝ)^e) v l ∧
      ∀ hd : 1 ≤ d, Acts v M d w hd (Real.exp (-Real.pi*h)) (Real.exp (-(N:ℝ)))

def Portable (V : ℕ → Σ n, Circuit n) (e N M d w D a b : ℕ)
    (v : Σ n, Circuit n) : Prop :=
  v.1 ≤ M*N^e * (extra V N M D + 1) ∧
  (∃ k ≤ M*N^e, ∃ ks : List ℕ, ks.sum ≤ M*N^e ∧
    Billed (Extended (slotLibrary V N M d D)) v.2 k ks) ∧
  ∀ hd : 1 ≤ d, Acts v M d w hd (Real.exp (-Real.pi*(-((a:ℝ)/b)))) (Real.exp (-(N:ℝ)))

def select (V : ℕ → Σ n, Circuit n) (e q : ℕ) : Σ n, Circuit n :=
  if h : ∃ v, Portable V e (reqN q) (reqM q) (reqd q) (reqw q) (reqD q) (reqa q) (reqb q) v
  then Classical.choose h else ⟨0,[]⟩

variable {V : ℕ → Σ n, Circuit n} {N₀ N M d w D a b e t k G : ℕ}

theorem select_spec (h : ∃ v, Portable V e N M d w D a b v) :
    Portable V e N M d w D a b (select V e (request N M d w D a b)) := by
  unfold select
  simp only [reqN_request,reqM_request,reqd_request,reqw_request,reqD_request,reqa_request,
    reqb_request,dif_pos h]
  exact Classical.choose_spec h

def Layer (V T : ℕ → Σ n, Circuit n) (t N₀ e : ℕ) :=
  ∀ N ≥ N₀, ∀ M d w D a b : ℕ, ∀ lib G δ,
    let h := -((a:ℝ)/b)
    let c : RowHalvingScale.Call := ⟨⟨M,d,w,false⟩,D,h⟩
    RowHalvingScale.Valid M 1 N c → 0 < b → (b:ℝ) ≤ 2*Real.exp N →
    G ≤ N^t → Pool V lib N M D G δ →
    let v := T (request N M d w D a b)
    (∃ l, Trace V lib (extra V N M D) N M d D (M*N^e)
      (max 1 ((M:ℝ)/D)*(N:ℝ)^e) v l) ∧
    ∀ hd : 1 ≤ d, Acts v M d w hd (Real.exp (-Real.pi*h)) (Real.exp (-(N:ℝ)))

theorem select_layer (he : 3 ≤ e) (ht : 2 ≤ t) (hs : ExistsAt V t N₀ e) :
    Layer V (select V e) t N₀ (e+t+1) := by
  intro N hn M d w D a b lib G δ h c hv hb hB hg hi
  have exist : ∃ v, Portable V e N M d w D a b v := by
    obtain ⟨v,_,tr,ha⟩ := hs N hn M d w D a b lib G δ hv hb hB hg hi
    exact ⟨v,tr.1,tr.2.1,ha⟩
  let v := select V e (request N M d w D a b)
  obtain ⟨hw,⟨k,hk,ks,hks,hc⟩,ha⟩ := select_spec exist
  have hD : d ≤ D := hv.2.2.2.2.2.2.2.2.1
  obtain ⟨hw',hk',hp⟩ := reprice (D:=D) he ht (QueryPulseThreshold.base hi.threshold).1 hg hk hks
  exact ⟨hi.trace hD hc (hw.trans (Nat.mul_le_mul_right _ hw')) hk' hp,ha⟩

theorem points (V : ℕ → Σ n, Circuit n) {t : ℕ} (ht : 2 ≤ t) :
    ∃ N₀, ExistsAt V t N₀ (degree t) := by
  obtain ⟨B,_,hs⟩ := sector
  refine ⟨⌈B⌉₊,?_⟩
  intro N hn M d w D a b lib G δ h c hc _ _ hG hV
  have hN := (base hV.threshold).1
  have hB : B ≤ N := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have hc' : RowHalvingScale.Valid M 1 N ⟨⟨M,d,w,false⟩,D,h⟩ := hc
  obtain ⟨_,_,_,_,_,_,_,hd,hj,hD,_⟩ := hc
  change 0 < d at hd
  change d ≤ D at hj
  change (D:ℝ) ≤ Real.exp N at hD
  have hw : Nat.clog 2 d ≤ N^2 := Nat.le_of_succ_le (digits hV.threshold (by
    rw [one_mul]
    exact (Nat.cast_le.mpr hj).trans hD : (d:ℝ) ≤ Real.exp (1*N))).1
  by_cases hd₁ : d = 1
  · have hu := idle_layer V lib N M d w D a b 0 (degree t) (degree_ge t).1 hN hw
      (.inr (.inl hd₁))
    exact ⟨idle M d,[],Trace.narrow _ hu.1,fun hi => (hu.2.2 hi).1⟩
  have hd₂ : 2 ≤ d := by omega
  have hu := hs hB hd₂ hc' ht hG hV
  obtain ⟨v,l,htr,ha⟩ := close hV hd₂ hj (Real.exp_pos _) hu
  have hh : G ≤ N^degree t := hG.trans (Nat.pow_le_pow_right (by omega) (degree_ge t).2)
  have hj' : (G:ℝ) ≤ (N:ℝ)^degree t := by exact_mod_cast hh
  exact ⟨v,l,htr.mono (InteractionLayerVoucher.price hN hw M t)
    (mul_le_mul_of_nonneg_left hj' (by positivity)),fun _ => ha⟩

theorem layer (V : ℕ → Σ n, Circuit n) {t : ℕ} (ht : 2 ≤ t) :
    ∃ N₀ e : ℕ, ∃ T, Layer V T t N₀ e := by
  obtain ⟨N₀,h⟩ := points V ht
  exact ⟨N₀,_,_,select_layer (degree_ge t).1 ht h⟩

end FourierSchur.MainSwap.Wide

end
end

-- Exterior Flow Index
section

/-! Each printed address identifies its exact Lie label and unrounded
time. The index sequence is independent of the input word, retained
clock string, and target sign. -/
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

open HaarTail (firstChoice)
open PulseGrid (traceLabels traceTimes)

def prefixState (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (L : ℕ) (y u : ℝ)
    (x : Total k l g r n) (i : ℕ) :=
  Duhamel.evolve (E:=Total k l g r n) (grid k l r n hg dual)
    ((PaddedPhysical.schedule L dual y).take i) u x

theorem prefix_zero (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (L : ℕ) (y u : ℝ)
    (x : Total k l g r n) :
    prefixState hg dual L y u x 0 = x := by
  rw [prefixState,List.take_zero,Duhamel.evolve,Module.End.one_apply]

theorem prefix_full (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (L : ℕ) (y u : ℝ)
    (x : Total k l g r n) :
    prefixState hg dual L y u x (OriginalAlphabet.PulseAddress.total L) =
      Duhamel.evolve (E:=Total k l g r n) (grid k l r n hg dual)
        (PaddedPhysical.schedule L dual y) u x := by
  rw [prefixState,List.take_of_length_le (le_of_eq (OriginalAlphabet.PulseAddress.count L dual y))]

theorem prefix_next (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (L : ℕ) (y u : ℝ)
    (x : Total k l g r n) (i : ℕ) (hi : i < OriginalAlphabet.PulseAddress.total L) :
    prefixState hg dual L y u x (i+1) =
      (grid k l r n hg dual).P (OriginalAlphabet.PulseAddress.choice L i) (traceTimes L dual y u i)
        (prefixState hg dual L y u x i) := by
  have hw : i < (PaddedPhysical.schedule L dual y).length := by rw [OriginalAlphabet.PulseAddress.count]; exact hi
  have hp := OriginalAlphabet.PulseAddress.physical_at firstChoice _ hw
  rw [List.getElem?_eq_getElem hw,Option.map_some,Option.some.injEq] at hp
  have hq := OriginalAlphabet.PulseAddress.trace_choice dual y hi
  rw [prefixState,prefixState,← hq,traceLabels,traceTimes,times]
  rw [List.take_add_one,List.getElem?_eq_getElem hw,Option.toList_some,
    DuhamelTangent.evolve_append,Module.End.mul_apply,hp]
  simp only [OriginalAlphabet.PulseAddress.neg,neg_mul,neg_neg,Duhamel.evolve,one_mul]

theorem half_time (L : ℕ) (dual : Bool) (y s : ℝ) (i : ℕ) :
    traceTimes L dual y (s/2) i = traceTimes L dual y s i / 2 := by
  rw [traceTimes,traceTimes,times,times]
  ring

end FourierSchur.ExteriorFlow.Program

end
end

-- Main Swap Wide Width
section

/-! Use the binary ceiling, with exactly the same slot occurrences
in the widened circuit. This step introduces no ordinary gates. -/
set_option autoImplicit false
set_option maxRecDepth 5800
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model Model.Generation QueryPhysical EffectiveLibraryBits
open InteractionLayerNext SmallUniform
open InteractionLayerVoucher (fit fit_exact)

variable {V T : ℕ → Σ n, Circuit n}

theorem Trace.pad {lib : Library} {P N M d D B : ℕ} {H : ℝ}
    {v : Σ n, Circuit n} {l : List ℕ} (h : Trace V lib P N M d D B H v l)
    {F : ℕ} (hf : v.1 ≤ F) (hw : F ≤ B*(P+1)) :
    Trace V lib P N M d D B H ⟨F,widen hf v.2⟩ l := by
  obtain ⟨_,⟨g,hg,ks,hks,hb⟩,⟨u,hu,hc,_⟩,hrest⟩ := h
  exact ⟨hw,⟨g,hg,ks,hks,hb.place (widenLayout hf)⟩,
    ⟨u,hu,hc.place (widenLayout hf),(hc.place (widenLayout hf)).dagger⟩,hrest⟩

def room (V : ℕ → Σ n, Circuit n) (e q : ℕ) :=
  reqM q * reqN q ^ e * (extra V (reqN q) (reqM q) (reqD q)+1)

def fixed (V T : ℕ → Σ n, Circuit n) (e q : ℕ) : Σ n, Circuit n :=
  ⟨room V e q,fit (T q) (room V e q)⟩

theorem room_fast (hv : Fast (fun i => (V i).1)) (e : ℕ) : Fast (room V e) :=
  nprod (InteractionLayerVoucher.room_fast e) (nplus (extra_fast hv) (fast_const 1))

theorem fixed_exact (V T : ℕ → Σ n, Circuit n) {e N M d w D a b : ℕ}
    (h : (T (request N M d w D a b)).1 ≤ M*N^e*(extra V N M D+1)) :
    let q := request N M d w D a b
    fixed V T e q = ⟨M*N^e*(extra V N M D+1),widen h (T q).2⟩ ∧ (fixed V T e q).2.length = (T q).2.length := by
  dsimp only [fixed,room]
  rw [reqM_request,reqN_request,reqD_request]
  exact fit_exact _ h

theorem fixed_layer {t N₀ e : ℕ} (ht : Layer V T t N₀ e) :
    Layer V (fixed V T e) t N₀ e := by
  intro N hn M d w D a b lib G δ h c hv hb hB hg hi
  obtain ⟨⟨l,tr⟩,ha⟩ := ht N hn M d w D a b lib G δ hv hb hB hg hi
  have hw : (T (request N M d w D a b)).1 ≤ M*N^e*(extra V N M D+1) := tr.1
  have he := (fixed_exact V T hw).1
  dsimp only
  rw [he]
  exact ⟨⟨l,tr.pad hw le_rfl⟩,fun hd => (ha hd).pad hw⟩

theorem binary_width (V : ℕ → Σ n, Circuit n) {t : ℕ} (ht : 2 ≤ t) :
    ∃ (N₀ e : ℕ) (T : ℕ → Σ n, Circuit n),
      (Fast (fun q => (V q).1) → Fast (fun q => (T q).1)) ∧ (∀ q, (T q).1 = room V e q) ∧ Layer V T t N₀ e := by
  obtain ⟨N₀,e,T,h⟩ := layer V ht
  exact ⟨N₀,e,fixed V T e,fun hv => room_fast hv e,fun _ => rfl,fixed_layer h⟩

end FourierSchur.MainSwap.Wide

end
end

-- Exterior Flow Bank
section

/-! Use the physically prepared signed-digit bank.  The address consists
of digit, contraction index, and pulse index, in that order. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.ExteriorFlow.Timer
open Model EffectiveLibraryBits EffectiveLibraryBinary
open NandCompiler (ket zeros)
open PulseCompact (clock clockWord)
open OriginalAlphabet.GridPrinter (fadd fmul)
open OriginalAlphabet.PulseAddress (total fast_total accuracy clock_eq)
open OriginalAlphabet.PulseAddress.Bank.All
open PaddedPhysical (countPower repetitions)
open PulseGrid (quality clockDepth traceTimes)
variable {A C R B a : ℝ} {dual : Bool} {x : ℕ}

def select (h : Fin (digits A C x)) (u : Fin (outer R a dual x)) (i : ℕ) :
    Fin (cells A C R a dual x) :=
  ⟨min (h.val * stride R a dual x + (u.val * total (L x) + i))
    (cells A C R a dual x - 1),by have := cells_pos A C R a dual x; omega⟩

theorem select_active (h : Fin (digits A C x)) (u : Fin (outer R a dual x))
    (i : ℕ) (hi : i < total (L x)) : select h u i = address h u ⟨i,hi⟩ := by
  have ht := (address h u ⟨i,hi⟩).isLt
  apply Fin.ext
  change min (address h u ⟨i,hi⟩).val _ = _
  exact min_eq_left (by omega)

theorem select_fast {X : ℕ → ℕ} (hx : Fast X)
    {H : ∀ z, Fin (digits A C (X z))} {U : ∀ z, Fin (outer R a dual (X z))}
    (hh : Fast (fun z => (H z).val)) (hu : Fast (fun z => (U z).val)) :
    Fast (fun z : ℕ => (select (H z.unpair.1) (U z.unpair.1) z.unpair.2).val) := by
  have h₁ := TMPair.unpair.fst
  exact fast_min (fadd ((fmul hh ((stride_fast R a dual).comp hx)).comp h₁)
    (fadd ((fmul hu (fast_total.comp (L_fast.comp hx))).comp h₁) TMPair.unpair.snd))
    ((nat_sub.comp (((cells_fast A C R a dual).comp hx).pair (fast_const 1))).comp h₁)

theorem at_select {s : Fin (cells A C R a dual x) → ℝ} (hs : Reads A C R B a dual x s)
    (h : Fin (digits A C x)) (u : Fin (outer R a dual x)) (i : ℕ) (hi : i < total (L x)) :
    let τ := ticks B a x
    let y := angle h u
    let v := s (select h u i)
    let σ := PaddedTime.scale y (repetitions (L x) (accuracy B a+1) a)
    let t := clockDepth a (quality ((accuracy B a+1)+1) a countPower) (L x) countPower
    |v| ≤ 1 ∧ clock τ v = v ∧ tape τ s ∘ row τ (select h u i) =
      BitCircuit.code (clockWord τ v) ∧
      |v-traceTimes (L x) dual y σ i| ≤ ((2:ℝ)^t)⁻¹ := by
  dsimp only
  rw [select_active h u i hi,clock_eq]
  have he := hs h u ⟨i,hi⟩
  exact ⟨he.1,he.2.1,tape_read _ _ _,he.2.2.1⟩

theorem loaded_gate (A C R B a : ℝ) (dual : Bool) :
    ∃ Q : ∀ z, Circuit (width A C R B a dual z),
    Generation.Uniform SmallEraseTM.parameters _ Q ∧
    Generation.Uniform SmallEraseTM.parameters _ (fun z => dagger (Q z)) ∧
    ∀ z, 240 ≤ L z → 1 ≤ d z →
      (Q z).length + (dagger (Q z)).length ≤ 4*price A C R B a dual z ∧
      ∃ s, Reads A C R B a dual z s ∧
      Model.run (Q z) (ket (zeros (width A C R B a dual z))) = ket (tape (ticks B a z) s) ∧
      Model.run (dagger (Q z)) (ket (tape (ticks B a z) s)) =
        ket (zeros (width A C R B a dual z)) := by
  obtain ⟨Q,hu,hv,hw⟩ := algorithm A C R B a dual
  refine ⟨Q,hu,hv,?_⟩
  intro z hL hd
  obtain ⟨hc,s,hs,hf,hg⟩ := hw z hL hd
  have hb : OriginalAlphabet.PulseAddress.Bank.blank (cells A C R a dual z) (ticks B a z) =
      ket (zeros (width A C R B a dual z)) := GridTensor.state_zero _
  have ht : OriginalAlphabet.PulseAddress.Bank.loaded _ (ticks B a z) s = ket (tape (ticks B a z) s) := tape_tensor _ _
  rw [hb,ht] at hf hg
  exact ⟨hc,s,hs,hf,hg⟩

end FourierSchur.ExteriorFlow.Timer

end
end

-- Exterior Flow Clocked
section

/-! Printed evolution using a prepared bank, with its actual clock cost. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open Model Model.Generation EffectiveLibraryBits
open SmallEraseTM (parameters)
open SmallUniform (indexed uniform_reindex)
open OriginalAlphabet.GridPrinter (fadd fmul)
open OriginalAlphabet.PulseAddress (accuracy slope total)
open OriginalAlphabet.PulseAddress.Bank.All
variable {A C R B a : ℝ} {dual : Bool} {x p b m h : ℕ}

/-- A digit and an outer pulse share the same physically generated bank.
The body is addressed in chronological order and runs for the entire period. -/
def clocked (j : Fin (digits A C x)) (u : Fin (outer R a dual x))
    (Q : Circuit (width A C R B a dual x)) (p b m h : ℕ)
    (U : ℕ → Circuit (2*p+4+b+m)) :=
  Timer.withBank Q (2*p+4) b m h
    (circuit (accuracy B a) a (L x) (ticks B a x) p b m h (Timer.select j u) U)

theorem clocked_cost (j : Fin (digits A C x)) (u : Fin (outer R a dual x))
    (Q : Circuit (width A C R B a dual x)) (p b m h : ℕ)
    (U : ℕ → Circuit (2*p+4+b+m)) :
    (clocked (B:=B) j u Q p b m h U).length =
      (circuit (accuracy B a) a (L x) (ticks B a x) p b m h (Timer.select j u) U).length +
      (Q.length + (dagger Q).length) := Timer.withBank_cost _ _ _ _ _ _

variable {X P Y M H : ℕ → ℕ}

theorem clocked_print {Q : ∀ z, Circuit (width A C R B a dual z)}
    (hq : Uniform parameters _ Q)
    (hx : Fast X) (hp : Fast P) (hy : Fast Y) (hm : Fast M) (hh : Fast H)
    {J : ∀ z, Fin (digits A C (X z))} {V : ∀ z, Fin (outer R a dual (X z))}
    (hj : Fast (fun z => (J z).val)) (hv : Fast (fun z => (V z).val))
    {U : ∀ z, ℕ → Circuit (2*P z+4+Y z+M z)}
    (hu : Uniform parameters _ (indexed U)) :
    let W := fun z => width A C R B a dual (X z) + (2*P z+4) + Y z + M z + H z
    let S := fun z => clocked (B:=B) (J z) (V z) (Q (X z)) (P z) (Y z) (M z) (H z) (U z)
    Fast W ∧ Uniform parameters W S ∧ Uniform parameters W (fun z => dagger (S z)) := by
  intro W S
  have hn := (cells_fast A C R a dual).comp hx
  have ht : Fast (fun z => ticks B a (X z)) :=
    fmul (fast_const (OriginalAlphabet.PulseAddress.slope B a)) (L_fast.comp hx)
  have he := fmul hn (fadd ht (fast_const 2))
  have hd := fadd (fmul (fast_const 2) hp) (fast_const 4)
  obtain ⟨hw,hc,_⟩ := circuit_print (accuracy B a) a (L_fast.comp hx)
    (fun z => Nat.succ_pos _) ht hp hy hm hh hn
    (fun z => Timer.select (J z) (V z)) (Timer.select_fast (H:=J) (U:=V) hx hj hv) hu
  exact ⟨hw,Timer.withBank_print he hd hy hm hh (uniform_reindex hq hx) hc⟩

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Dual Selected
section

/-! The same physical call retains its trace on the exact input padding. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.ExteriorDual.Select
open Model NandCompiler
open Control (place place_length)
open BinaryQFT (localLayout layout_active)
variable {s d a e n u : ℕ}

open DigitalPulse.Edge.Guard (Trace)
variable {k m : ℕ}

theorem route_trace (s d a e n : ℕ) (bankSide wordSide : Bool) (hu : d ≤ u) (hn : u-d ≤ n)
    {F : Circuit (s+e+u)} {T : Circuit m} (h : Trace T F k) :
    Trace T (route s d a e n bankSide wordSide hu hn F) k :=
  Trace.atWires _ h

theorem full_read (B H : Bool) (hu : d ≤ u) (hn : u-d ≤ n)
    (z : Bits s) (x y : Bits d) (scratch : Bits a) (f g : Bits e) :
    full n z x y scratch f g ∘ pins s d a e n B H hu hn =
      join (join z (side B f g)) (PulseSlot.padInput hu (side H x y)) :=
  pins_read B H hu hn z x y scratch f g

end FourierSchur.ExteriorDual.Select

end
end

-- Exterior Flow Invoice
section

/-! Both directions of the chronological circuit, including all calls in
the body, timer copy, restoration, and every subdivision. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.ExteriorFlow
open Model Control
open DigitalPulse.Edge.Guard (Trace primitive inverted unmarked)
open PaddedPhysical (countPower smallPower)
variable {b n m M h e τ p i q w j c K L : ℕ} {A a : ℝ}

theorem Timer.fire_trace {F : Circuit w} (f : Fin (τ+2) → Fin e)
    {U : Circuit (2*p+4+b+m)} (hu : Trace F U j) :
    Trace F (Timer.fire b m p f U) j := by
  have hv := Trace.join (Trace.join (primitive F (Timer.prepare b m p f))
    (Trace.atWires (Timer.wires e (2*p+4) b m) hu)) (primitive F (dagger (Timer.prepare b m p f)))
  rw [Nat.zero_add j] at hv
  exact hv

namespace Program

variable {s : ℕ}

theorem gates_trace (V : ℕ → Circuit m) (t : ℕ) (U : Circuit s)
    (hV : ∀ i < t, Trace U (V i) j) : Trace U (gates V t) (t*j) := by
  induction t with
  | zero => rw [Nat.zero_mul]; exact .empty
  | succ t ih =>
    rw [gates_succ,Nat.succ_mul]
    exact .join (ih fun i hi => hV i (by omega)) (hV t (by omega))

theorem batch_trace (V : ℕ → Circuit m) (t h : ℕ) (U : Circuit s)
    (hV : ∀ i < t, Trace U (V i) j) : Trace U (batch V t h) (h*t*j) := by
  induction h with
  | zero => rw [Nat.zero_mul,Nat.zero_mul]; exact .empty
  | succ h ih =>
    rw [batch_succ,Nat.succ_mul,Nat.add_mul]
    exact .join ih (gates_trace V t U hV)

def roundsExponent (A a : ℝ) :=
  countPower+4+smallPower ((A+1)+1) (a+1)*4+countPower+1

def pulses (A a : ℝ) (L : ℕ) := period A a L * OriginalAlphabet.PulseAddress.total L

theorem pulses_bound (A a : ℝ) (hL : 240 ≤ L) : pulses A a L ≤ L^roundsExponent A a := by
  have h := loop_count hL (A+1) a false 0
  rw [OriginalAlphabet.PulseAddress.count] at h
  exact h

variable (A a : ℝ) (L : ℕ) (layout : Layout M (e+(2*p+4)+b+m) h)
  (address : ℕ → Fin (τ+2) → Fin e) (U : ℕ → Circuit (2*p+4+b+m))

theorem segment_trace {F : Circuit w}
    (hu : ∀ i < OriginalAlphabet.PulseAddress.total L, Trace F (U i) j) :
    Trace F (segment A a L layout address U) (pulses A a L * j) :=
  batch_trace _ _ _ F (fun i hi => .atWires layout (Timer.fire_trace (address i) (hu i hi)))

theorem segment_length (hu : ∀ i < OriginalAlphabet.PulseAddress.total L, (U i).length ≤ q) :
    (segment A a L layout address U).length ≤ pulses A a L * (q+2*(2*p+4)) := by
  apply batch_length
  intro i hi
  rw [instanceList,place_length]
  exact (Timer.fire_cost _ _).trans (Nat.add_le_add_right (hu i hi) _)

theorem segment_invoice (F : Circuit w) (hL : 240 ≤ L)
    (ht : ∀ i < OriginalAlphabet.PulseAddress.total L, Trace F (U i) j)
    (hu : ∀ i < OriginalAlphabet.PulseAddress.total L, (U i).length ≤ q+j*F.length)
    (hcost : q+2*(2*p+4) ≤ K*L^c) (harea : j*n^2 ≤ K*L^c) :
    let S := segment A a L layout address U
    let J := pulses A a L*j
    let B := K*L^(roundsExponent A a+c)
    Trace F S J ∧ Trace (dagger F) (dagger S) J ∧ J*n^2 ≤ B ∧
      ∃ fee ≤ B, S.length = fee+J*F.length ∧ (dagger S).length = fee+J*(dagger F).length := by
  intro S J B
  have ht' := segment_trace A a L layout address U ht
  have hc (x : ℕ) (hx : x ≤ K*L^c) : pulses A a L*x ≤ B := by
    apply (Nat.mul_le_mul (pulses_bound A a hL) hx).trans_eq
    unfold B
    rw [pow_add]
    ring
  refine ⟨ht',inverted ht',?_,?_⟩
  · rw [show J = pulses A a L*j from rfl,mul_assoc]
    exact hc _ harea
  · have hl : S.length ≤ B + J*F.length := by
      apply (segment_length A a L layout address U hu).trans
      rw [show q+j*F.length+2*(2*p+4) = q+2*(2*p+4)+j*F.length by omega,
        mul_add,← mul_assoc (pulses A a L) j]
      exact Nat.add_le_add (hc _ hcost) le_rfl
    obtain ⟨f,hf,he⟩ := unmarked ht' hl
    exact ⟨f,hf,he,by rw [dagger_cost,dagger_cost]; exact he⟩

end Program
end FourierSchur.ExteriorFlow

end
end
