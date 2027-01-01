import FourierSchur.CollectiveSwaps.WideStamp
import FourierSchur.CollectiveSwaps.WideCeiling
import FourierSchur.PulseCircuits.PaddedClock
import FourierSchur.PulseCircuits.CircuitPrinterAssemble
import FourierSchur.PulseCircuits.CircuitPrinterCells
import FourierSchur.PulseCircuits.RegisterLoadingCut
import FourierSchur.PulseCircuits.RegisterLoadingPatch
import FourierSchur.PulseCircuits.RegisterLoadingFrontTM

-- Exterior Flow Clocked Error
section

/-! From a physically loaded bank on clean ancillary bits to the exterior
evolution for any digit and either outer parity.  The accuracy needed from
the local gate list is only on the joint retained subspace. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1360
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open Model (Circuit Bits Space Layout)
open Control (flat)
open HaarLoops ExteriorHaar HaarFinalParam FockUnitary
open PaddedPhysical (countPower blockHamiltonian SetZero)
open HaarDynamics (chosen_count)
open OriginalAlphabet.PulseAddress (total accuracy accuracy_large)
open OriginalAlphabet.PulseAddress.Bank.All
open PulseGrid (quality evolutionReady)
open NandCompiler (ket zeros)
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
variable {A C R B a G : ℝ} {dual : Bool} {x p b m h e k l K g r : ℕ}

theorem load_encoded (Q : Circuit e) (D : Haar.Design (g*r)) (tags : Fin D.n → Bits h)
    (t s : Bits e) (ht : Model.run Q (ket t) = ket s)
    (f : W k l g r → Space b) (ψ : States k l g r) :
    let E := flat (e+(2*p+4)+b+m) h
    Model.run (Timer.loadAt (2*p+4) b m h Q)
      (encoded (p:=p) (m:=m) dual D E tags t f ψ) = encoded (p:=p) (m:=m) dual D E tags s f ψ := by
  intro E
  unfold encoded bundle
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Timer.loadAt_run Q (tags i) (f (ready dual D ψ i)) (zeros _) t s ht

variable [NeZero g] [NeZero r]

theorem clocked_error
    (hg : g = Moments.groupCount K (bits (L x) countPower (d x)))
    (hr : r = Moments.groupSize K (bits (L x) countPower (d x)))
    (hL : evolutionReady a (accuracy B a) (L x)) (ha : (HaarFinalParam.power countPower:ℝ) ≤ a) (hB : 0 < B)
    (hd : 1 ≤ d x) (hd' : (d x:ℝ) ≤ Real.exp (a*L x)) (hG : 128*(a+1) ≤ G)
    (D : Haar.Design (g*r))
    (hD : D.Good (4*cut (L x) countPower) (Real.exp (-(G*cut (L x) countPower*L x))))
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (tags : Fin D.n → Bits h) (htags : Function.Injective tags)
    (j : Fin (digits A C x)) (u : Fin (outer R a dual x))
    {Q : Circuit (width A C R B a dual x)} {s : Fin (cells A C R a dual x) → ℝ}
    (hs : Reads A C R B a dual x s)
    (hq : Model.run Q (ket (zeros _)) = ket (Timer.tape (ticks B a x) s))
    (hp : ticks B a x+1 ≤ p)
    (f : W k l g r → Space b) (hf : ∀ v w, ‖f v-f w‖ ≤ ‖v-w‖)
    (U : ℕ → Circuit (2*p+4+b+m))
    {P : W k l g r → Prop}
    (hP : ∀ (v : States k l g r) (y u : ℝ) (i : ℕ), i < total (L x) → ∀ z q,
      let y' := prefixState (chosen_count hg) dual (L x) y u (ready dual D v) i z
      P (y' - discard k l r (chosen_count hg) dual (L x) q y'))
    (hu : ∀ i < total (L x), ∀ (v : ℝ), |v| ≤ 1 → PulseCompact.clock (ticks B a x) v = v →
      let q := OriginalAlphabet.PulseAddress.choice (L x) i
      let loc := fun z => Timer.rack m (BitCircuit.code (ElementaryFixed.quant p (v/2))) (f z)
      let ε := Real.exp (-(quality ((accuracy B a+1)+1) a countPower+1)*L x)
      ∀ z, P z → discard k l r (chosen_count hg) dual (L x) q z = 0 →
        ‖Model.run (U i) (loc z) -
          loc (phase (generator k l g r dual (choice q)) (-(signed q (v/2))) z)‖ ≤ ε * ‖z‖)
    (ψ : States k l g r) (hψ : SetZero ψ) (hn : ‖ψ‖ = 1) :
    let E := flat (width A C R B a dual x + (2*p+4) + b + m) h
    let J := encoded (p:=p) (m:=m) dual D E tags (zeros _) f
    let S := clocked (B:=B) j u Q p b m h U
    let y := QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) (angle j u) ψ
    ‖Model.run S (J ψ) - J y‖ ≤ Real.exp (-B*L x) ∧
    ‖Model.run (Model.dagger S) (J y) - J ψ‖ ≤ Real.exp (-B*L x) := by
  intro E J S y
  let t := Timer.tape (ticks B a x) s
  let J' := encoded (p:=p) (m:=m) dual D E tags t f
  let F := circuit (accuracy B a) a (L x) (ticks B a x) p b m h (Timer.select j u) U
  have ht (v : States k l g r) : Model.run (Timer.loadAt (2*p+4) b m h Q) (J v) = J' v :=
    load_encoded (dual:=dual) (p:=p) (m:=m) Q D tags _ _ hq f v
  have he := Timer.withBank_error Q (2*p+4) b m h F (ht ψ) (ht y)
  have hy : |angle j u| ≤ ((g*r:ℕ):ℝ)/d x := by
    rw [hg,hr,Moments.group_partition]
    exact angle_bound hL.1 hd j u
  let F' : Circuit (width A C R B a dual x+(2*p+4)+b+m+h) := F
  have herr : ‖Model.run F' (J' ψ)-J' y‖ ≤ Real.exp (-B*L x) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (accuracy_large B a)) (Nat.cast_nonneg (L x))))
    refine segment_error hg hr dual (angle j u) D ψ hψ hL ha (hB.trans_le (accuracy_large B a))
      hd hd' hG hD hk hl hn hy E tags htags hp
      (fun i => Timer.row (ticks B a x) (Timer.select j u i)) t f hf U
      (fun i => s (Timer.select j u i)) (fun i hi => (Timer.at_select hs j u i hi).2.1)
      (fun i hi => (Timer.at_select hs j u i hi).2.2.1)
      (fun i hi => (Timer.at_select hs j u i hi).2.2.2) ?_
    intro v _ _ i hi z
    have hc := Timer.at_select hs j u i hi
    refine hu i hi _ hc.1 hc.2.1 _ (hP v _ _ i hi z _) ?_
    rw [map_sub,(discard_flag _ _ _ _ _ _ _).idem,sub_self]
  exact ⟨he.1.trans_le herr,he.2.trans_le herr⟩

end FourierSchur.ExteriorFlow.Program

end
end

-- Main Swap Wide Unit
section

/-! Assemble the printed preparer, left and right phases, routing
circuit, actual binary pulse, and both inverse routes. -/
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model QueryPhysical InteractionLayerNext
open EffectiveLibraryBits EffectiveLibraryBinary
open SmallUniform (nplus)
open RegisterBus (itemPhase itemPhase_printed itemPhase_trace)
open CircuitPrinter (Family requestAt itemDepth itemKey itemDepth_fast requestAt_fast
  cap cap_bound boundedAt lift_bound
  retainAt retainAt_fast retain frame frame_printed bandAt_itemKey requestAt_itemKey)
variable {V A B : Family} {lib : Library} {N M d w D a b i j r c k t G : ℕ} {δ : ℝ}
    {n : ℕ → ℕ}

def itemPulse (V : Family) (t : ℕ) (n : ℕ → ℕ) (z : ℕ) :=
  let q := requestAt z
  pair V t (reqN q) (reqD q) (reqM q-1+1) (reqd q) (itemDepth z) (n z)

theorem itemPulse_printed (hv : Printed V) (t : ℕ) (hn : Fast n) : Printed (itemPulse V t n) :=
  by
    have next {f : ℕ → ℕ} (h : Fast f) : Fast (fun z => f z - 1 + 1) := by
      have hs : Fast (fun z => f z - 1) :=
        EffectiveLibraryBinary.nat_sub.comp (h.pair (fast_const 1))
      exact nplus hs (fast_const 1)
    have h₀ := next (reqM_fast.comp requestAt_fast)
    have hp := pair_printed (N:=fun z => reqN (requestAt z)) (D:=fun z => reqD (requestAt z))
      (M:=fun z => reqM (requestAt z)-1+1) (d:=fun z => reqd (requestAt z))
      (e:=itemDepth) (n:=n) hv t (reqN_fast.comp requestAt_fast) (reqD_fast.comp requestAt_fast)
      h₀ (reqd_fast.comp requestAt_fast) itemDepth_fast hn (fun _ => Nat.succ_pos _)
    unfold itemPulse
    with_reducible exact hp

theorem itemPulse_trace (hi : Pool V lib N M D G δ) (hM : 0 < M)
    (hd : 0 < d) (hD : d ≤ D) (hm : (M:ℝ) ≤ Real.exp N) (hg : G ≤ N^t)
    (hn : n (itemKey (request N M d w D a b) i j r c k) ≤ M*N^t) :
    let z := itemKey (request N M d w D a b) i j r c k
    ∃ l, Trace V lib (extra V N M D) N M d D (M*N^(t+6))
      (cap M D N (t+6)) (itemPulse V t n z) l := by
  simp only [itemPulse,itemDepth,bandAt_itemKey,requestAt_itemKey,reqM_request,
    reqd_request,reqN_request,reqD_request,Nat.sub_add_cancel hM]
  exact depth_trace hi hM hd hD (CircuitPrinter.depth_le M d k) hm hg hn

theorem retainAt_bound (hi : Pool V lib N M D G δ)
    (ht : 2 ≤ t) (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N) (hd : (d:ℝ) ≤ Real.exp N)
    (hn : n (itemKey (request N M d w D a b) i j r c k) ≤ M*N^t) :
    retainAt n (itemKey (request N M d w D a b) i j r c k) ≤ M*N^(t+2) := by
  have hN := (QueryPulseThreshold.base hi.threshold).1
  have hx : M ≤ M*N^t := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have hy : M*N^2 ≤ M*N^t := lift_bound (by omega) ht
  have hz := InteractionLayerLink.label_width (n:=n (itemKey (request N M d w D a b) i j r c k)+2*M)
    hi.threshold hM hm hd
  simp only [retainAt,requestAt_itemKey,bandAt_itemKey,reqM_request,reqd_request]
  calc
    _ ≤ M*N^t*16 := by unfold retain; split <;> omega
    _ ≤ M*N^t*N^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN 2)
    _ = _ := by rw [pow_add,mul_assoc]

def unit (V A B : Family) (t : ℕ) (n : ℕ → ℕ) :=
  let F := CircuitPrinter.frame B (itemPulse V (t+2) (retainAt n))
  CircuitPrinter.frame A (fun z =>
    chain (chain (itemPhase n true z) (F z)) (itemPhase n false z))

theorem unit_printed (hv : Printed V) (ha : Printed A) (hb : Printed B)
    (t : ℕ) (hn : Fast n) : Printed (unit V A B t n) :=
  CircuitPrinter.frame_printed ha (chain_printed (chain_printed (itemPhase_printed hn true)
    (CircuitPrinter.frame_printed hb (itemPulse_printed hv (t+2) (retainAt_fast hn))))
      (itemPhase_printed hn false))

theorem unit_trace (hi : Pool V lib N M D G δ)
    (ht : 2 ≤ t) (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N)
    (hd : 0 < d) (hD : d ≤ D) (hd' : (d:ℝ) ≤ Real.exp N) (hg : G ≤ N^t)
    (hn : ∀ i j r c k,
      let z := itemKey (request N M d w D a b) i j r c k
      n z ≤ M*N^t ∧ boundedAt A z (M*N^t) ∧ boundedAt B z (M*N^t)) :
    ItemTrace V (unit V A B t n) lib N M d w D a b (t+17)
      (M*N^(t+17)) (cap M D N (t+17)) := by
  intro i j r _ c _ k _
  let z := itemKey (request N M d w D a b) i j r c k
  let H := cap M D N (t+17)
  have hN := (QueryPulseThreshold.base hi.threshold).1
  obtain ⟨h,⟨ha,ha'⟩,hb,hb'⟩ := hn i j r c k
  have hv := retainAt_bound (n:=n) hi ht hM hm hd' h
  obtain ⟨l,hl⟩ := (itemPulse_trace (n:=retainAt n) hi hM hd hD hm
    (hg.trans (Nat.pow_le_pow_right (by omega) (by omega : t ≤ t+2))) hv)
  have hl' := hl.mono le_rfl (cap_bound (M:=M) (D:=D) hN
    (by omega : t+2+6 ≤ t+17))
  have h₁ : Trace V lib (extra V N M D) N M d D (M*N^t) H (A z) [] := Trace.narrow _ (.gates _ ha ha')
  have h₂ : Trace V lib (extra V N M D) N M d D (M*N^t) H (B z) [] := Trace.narrow _ (.gates _ hb hb')
  have he (back : Bool) : Trace V lib (extra V N M D) N M d D (M*N^(t+15)) H (itemPhase n back z) [] :=
    Trace.narrow _ (itemPhase_trace (n:=n) back hi.threshold ht hM hm hd' h)
  have hs := chain_trace (chain_trace h₂ hl') h₂.dagger
  have hc := chain_trace (chain_trace (he true) hs) (he false)
  have hw := chain_trace (chain_trace h₁ hc) h₁.dagger
  have hu : M*N^t ≤ M*N^(t+15) := lift_bound (by omega) (by omega)
  have hv' : M*N^(t+2+6) ≤ M*N^(t+15) := lift_bound (by omega) (by omega)
  have hf : M*N^(t+15)*7 ≤ M*N^(t+17) := by
    calc
      _ ≤ M*N^(t+15)*N^2 := Nat.mul_le_mul_left _
        ((by decide : 7 ≤ 4^2).trans (Nat.pow_le_pow_left hN 2))
      _ = _ := by rw [show t+17=t+15+2 by omega,pow_add N (t+15),mul_assoc]
  have h' := hw.mono (by omega : _ ≤ M*N^(t+17)) le_rfl
  exact ⟨h'.1.trans (Nat.le_succ _),_,h'⟩

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Bill
section

/-! Polynomial logical price for the entire mounted stream. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7100
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model InteractionLayerNext QueryPhysical
open CircuitPrinter (Family bandSize ticks phaseCeiling visitCount_bound degree tariff rank
  coreFee fee_bound size_eq lift_bound rank_ge cap cap_bound)
open InteractionLayerLedger.Comb (band_price)

variable {s e a N M d w D x y B r G R t : ℕ} {V A U : Family} {lib : Library} {δ : ℝ}

theorem core_bound (hi : Pool V lib N M D G δ)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N)
    (hd' : (d:ℝ) ≤ Real.exp N) (hp : phaseCeiling ≤ N) (s : ℕ) :
    coreFee N M d s (M*N^s) ≤ M*N^tariff s := by
  have hN := (QueryPulseThreshold.base hi.threshold).1
  have hn : 0 < N := by omega
  have hk : bandSize M d ≤ N^8 := (size_eq M d).trans_le
    (band_price (A:=(1:ℝ)+4) (r:=10) hi.threshold hm hd')
  have ht : ticks N ≤ N^degree := le_rfl
  have hr : N^6 ≤ N^6 := le_rfl
  have h₁ := fee_bound (w:=M*N^s) (e:=s) hN hM le_rfl hk le_rfl
  have h₂ := fee_bound hN hM (lift_bound hn (by omega : s ≤ s+8+2)) ht h₁
  have h₃ := fee_bound hN hM (lift_bound hn (by omega : s ≤ s+8+2+degree+2)) hr h₂
  exact fee_bound (a:=3) (e:=s+8+2+degree+2+6+2) hN hM
    (lift_bound hn (by omega)) (visitCount_bound hp) h₃

theorem mounted_bound (hi : Pool V lib N M D G δ)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N)
    (hd' : (d:ℝ) ≤ Real.exp N) (hp : phaseCeiling ≤ N)
    (ha : Trace V lib (extra V N M D) N M d D (M*N^s) (cap M D N s) (A (request N M d w D x y)) [])
    (hu : ItemTrace V U lib N M d w D x y s (M*N^s) (cap M D N s)) :
    ∃ l, Trace V lib (extra V N M D) N M d D (M*N^CircuitPrinter.rank s) (cap M D N (CircuitPrinter.rank s))
      (mounted V A U s (request N M d w D x y)) l := by
  have hN := (QueryPulseThreshold.base hi.threshold).1
  have he := core_bound hi hM hm hd' hp s
  have hg : M*N^s ≤ M*N^tariff s :=
    lift_bound (by omega) (by unfold tariff; omega)
  obtain ⟨l,hl⟩ := mounted_trace hu ha
  refine ⟨l,hl.mono ?_ (cap_bound hN (rank_ge s))⟩
  calc
    _ ≤ M*N^tariff s * 3 := by omega
    _ ≤ M*N^tariff s * N := Nat.mul_le_mul_left _ (by omega)
    _ = M*N^CircuitPrinter.rank s := by rw [CircuitPrinter.rank,pow_succ,mul_assoc]

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Device
section

/-! Match the gate printer's literal item index with its two
possible physical behaviours. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (width)
open InteractionLayerLedger.Comb (enumerate)
open RegisterBus (Fired itemPhase changed)
open RegisterBus.Clock (header)
open scoped Classical

variable {N M d w D m t G R : ℕ} {V : Family} {lib : Library} {X : Type}
  {δ τ : ℝ} {x y : FullFamily M d X} {en : ℕ → Bool}

theorem itemPulse_eq (V : ℕ → Σ n, Circuit n) (t : ℕ) (n : ℕ → ℕ)
    (N M d w D a b i j r c k : ℕ) (hM : 0 < M) :
    let z := itemKey (request N M d w D a b) i j r c k
    itemPulse V t n z = pair V t N D M d (depth M d k) (n z) := by
  simp only [itemPulse,itemDepth,bandAt_itemKey,requestAt_itemKey,reqM_request,
    reqd_request,reqD_request,reqN_request,Nat.sub_add_cancel hM]

theorem turn_device (hi : Pool V lib N M D G δ) (hm : 0 < M) (hg : G ≤ N^t) (hd : 1 ≤ d)
    (hj : d ≤ D) (hw : w ≤ D) (a b i j r c : ℕ) (α : X → ℂ)
    {g : Fin (bandCount M)} {side : Bool} {e l : Fin (bandCount M)}
    (h : ∀ k : Positive M, Fired D w m (g,.inl (side,e,l)) (en k.val.val) τ (x k) (y k)) :
    let s := (enumerate M d (g,.inl (side,e,l))).val
    let z := itemKey (request N M d w D a b) i j r c s
    Pointwise (itemPulse V t (retainAt width) z)
      (turnTarget N g.val e.val l.val side en τ hd α x)
      (turnTarget N g.val e.val l.val side en τ hd α y)
      (QueryPhysical.accuracy (Slot.bits N) M d D δ) := by
  have he := turn_eq (d:=d) g side e l
  simp only [itemPulse_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm,retainAt,retain,
    Prepare.width_item,requestAt_itemKey,bandAt_itemKey,reqM_request,reqd_request,
    he.1,if_true,he.2.1]
  exact turn_pulse hi hm hg hd hj hw h (keep N 0 (fun _ => false) en τ) α

theorem cut_device (hi : Pool V lib N M D G δ) (hm : 0 < M) (hg : G ≤ N^t) (hd : 1 ≤ d)
    (hj : d ≤ D) (hw : w ≤ D) (a b i j r c : ℕ) (α : X → ℂ)
    (g : Fin (bandCount M)) (l : Fin (cuts M d)) (p : Fin 3)
    (hk : l.val % Nat.clog 2 d ≤ Nat.clog 2 d)
    {rs : InteractionLayerLink.Strips M d} (ha : Panel.Assigned rs en l.val)
    (hb : ∀ k, InteractionLayerLink.Branch D w p (rs k)
      (if en k.val.val then -τ else 0) (x k) (y k)) :
    let s := (enumerate M d (g,.inr (l,p))).val
    let z := itemKey (request N M d w D a b) i j r c s
    Pointwise (itemPulse V t (retainAt width) z)
      (cutPacked N l.val en τ hd hk rs α (changed rs p true x))
      (cutPacked N l.val en τ hd hk rs α (changed rs p true y))
      (QueryPhysical.accuracy (Slot.bits N) M d D δ) := by
  have he := cut_eq g l p
  simp only [itemPulse_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm,retainAt,retain,
    Prepare.width_item,requestAt_itemKey,bandAt_itemKey,reqM_request,reqd_request,
    he.1,Bool.false_eq_true,if_false,he.2.2.2]
  exact retag_pulse hi hm hg hd hj hw hk ha.depth hb (keep N (l.val/Nat.clog 2 d) en en τ) α
    (RegisterLoading.retag _ M d)

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Point
section

/-! Execute each normalized branch in the larger workspace, preserving
the cumulative error asserted for the compact input. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model InteractionLayerNext QueryPhysical
open CircuitPrinter (Family phaseCeiling stream visitCount stream_normalized point point_zero
  point_last step issue visit_tolerance)
open InteractionLayerLength (UnitInput)
open scoped Classical
variable {V U : Family} {N M d w D a b s : ℕ} [Nonempty (Fin d)]

def Visits (V U : Family) (N M d w D a b s : ℕ) [Nonempty (Fin d)] (hd : 1 ≤ d) :=
  let q := request N M d w D a b
  let h := -((a:ℝ)/b)
  ∀ x : UnitInput M d w, ∀ r < visitCount N,
    step (CircuitPrinter.issue (body V U s) q r) (point N hd h x r) (point N hd h x (r+1))
      (Real.exp (-5*N))

theorem core_action (hn : 4 ≤ N) (hp : phaseCeiling ≤ N) (hd : 2 ≤ d)
    (hm : (M:ℝ) ≤ Real.exp N) (hd' : (d:ℝ) ≤ Real.exp N)
    (hh : -((a:ℝ)/b) ∈ Set.Icc (-1:ℝ) 0)
    (hw : Order.compactSize M d ≤ M*N^s*(extra V N M D+1)+1)
    (hv : Visits V U N M d w D a b s (by omega)) :
    PortAction (core V U s (request N M d w D a b)).2
      (Order.compactColumn (M:=M) (w:=w) (by omega : 1 ≤ d) 1)
      (Order.compactColumn (by omega) (Real.exp (-Real.pi*(-((a:ℝ)/b))))) (Real.exp (-(N:ℝ))) := by
  let hd₁ : 1 ≤ d := by omega
  let q := request N M d w D a b
  let f := CircuitPrinter.issue (body V U s) q
  let P := fun v : Σ n, Circuit n => PortAction v.2
    (Order.compactColumn (M:=M) (w:=w) hd₁ 1)
    (Order.compactColumn hd₁ (Real.exp (-Real.pi*(-((a:ℝ)/b))))) (Real.exp (-(N:ℝ)))
  change P (core V U s q)
  have ht : core V U s q = stream (M*N^s*(extra V N M D+1)) (visitCount N) f := by
    simp only [core,room,f,q,reqN_request,reqM_request,reqD_request]
  rw [ht]
  refine stream_normalized (v:=M*N^s*(extra V N M D+1)) (r:=visitCount N) (f:=f) (ε:=Real.exp (-5*N))
    (δ:=Real.exp (-5*N)) hw (Order.compact_norm hd zero_lt_one)
    (Order.compact_norm hd (Real.exp_pos _))
    (point N (by omega) (-((a:ℝ)/b)) (w:=w) (M:=M)) (point_zero _ _ _)
    (point_last (by omega) hd hm hd' hh) ?_ hv (visit_tolerance hn hp)
  intro r
  simp only [f,q,issued_width,room,reqM_request,reqN_request,reqD_request,le_refl]

theorem mounted_action (hn : 4 ≤ N) (hp : phaseCeiling ≤ N) (hd : 2 ≤ d)
    (hm : (M:ℝ) ≤ Real.exp N) (hd' : (d:ℝ) ≤ Real.exp N)
    (hh : -((a:ℝ)/b) ∈ Set.Icc (-1:ℝ) 0)
    (hw : Order.compactSize M d ≤ M*N^s*(extra V N M D+1)+1)
    (hv : Visits V U N M d w D a b s (by omega)) :
    PortAction (mounted V Order.adapter U s (request N M d w D a b)).2
      (Order.column (M:=M) (w:=w) (by omega : 1 ≤ d) 1)
      (Order.column (by omega) (Real.exp (-Real.pi*(-((a:ℝ)/b))))) (Real.exp (-(N:ℝ))) := by
  let hd₁ : 1 ≤ d := by omega
  let t := Real.exp (-Real.pi*(-((a:ℝ)/b)))
  have h₁ := (Order.adapter_columns N M w D a b hd₁ 1).1
  have h₂ := (Order.adapter_columns N M w D a b hd₁ t).2
  have he := core_action hn hp hd hm hd' hh hw hv
  simpa only [zero_add,add_zero] using! chain_action (chain_action h₁ he) h₂

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Port
section

/-! The same printed word-order circuit handles all three idle
conditions and active powers. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model InteractionLayerNext QueryPhysical
open CircuitPrinter (Family phaseCeiling cap rank rank_min OrderedAction)
open scoped Classical

def printedLayer (V U : Family) (s : ℕ) := machine V Order.adapter U s

theorem printedLayer_printed {V U : Family} (hv : Printed V) (hu : Printed U) (s : ℕ) :
    Printed (printedLayer V U s) :=
  machine_printed hv Order.adapter_printed hu s

def OrderedBill (V T : Family) (N M d w D a b e : ℕ) (lib : Library) :=
  let v := T (request N M d w D a b)
  ∃ l, Trace V lib (extra V N M D) N M d D (M*N^e) (cap M D N e) v l

variable {V U : Family} {lib : Library} {N M d w D a b s G : ℕ} {δ : ℝ}

theorem ordered_idle (hi : Pool V lib N M D G δ)
    (h : M = 0 ∨ d = 1 ∨ a = 0) (hd : d ≤ D) (hD : (D:ℝ) ≤ Real.exp N) (s : ℕ) :
    OrderedBill V (printedLayer V U s) N M d w D a b (CircuitPrinter.rank s) lib ∧
      OrderedAction (printedLayer V U s) N M d w D a b := by
  have hN := (QueryPulseThreshold.base hi.threshold).1
  have hc : Nat.clog 2 d ≤ N^2 := Nat.le_of_succ_le
    (QueryPulseThreshold.digits hi.threshold (by
      rw [one_mul]
      exact (Nat.cast_le.mpr hd).trans hD : (d:ℝ) ≤ Real.exp (1*N))).1

  obtain ⟨hl,_,ha⟩ := idle_layer V lib N M d w D a b 0 (CircuitPrinter.rank s) (rank_min s) hN hc h
  unfold OrderedBill OrderedAction printedLayer machine
  dsimp only
  rw [dispatch_idle _ h,idle_request]
  exact ⟨⟨[],Trace.narrow _ hl⟩,fun hp => (Order.acts_iff
    (Order.pairSize_eq M d).le []).mp (ha hp).1⟩

theorem ordered_live [Nonempty (Fin d)] (hi : Pool V lib N M D G δ)
    (hp : phaseCeiling ≤ N) (hs : 4 ≤ s) (hM : 0 < M) (hd : 2 ≤ d) (ha : 0 < a)
    (hm : (M:ℝ) ≤ Real.exp N) (hdD : d ≤ D) (hD : (D:ℝ) ≤ Real.exp N)
    (hh : -((a:ℝ)/b) ∈ Set.Icc (-1:ℝ) 0)
    (hu : ItemTrace V U lib N M d w D a b s (M*N^s) (cap M D N s))
    (hv : Visits V U N M d w D a b s (by omega)) :
    OrderedBill V (printedLayer V U s) N M d w D a b (CircuitPrinter.rank s) lib ∧
      OrderedAction (printedLayer V U s) N M d w D a b := by
  have hN := (QueryPulseThreshold.base hi.threshold).1
  have he := (Nat.cast_le.mpr hdD).trans hD
  have hw := (QueryPulseThreshold.digits hi.threshold (by simpa using he : (d:ℝ) ≤ Real.exp (1*N))).1
  have hc : Nat.clog 2 d ≤ N^2 := by omega
  have hz := (Order.adapter_trace (V:=V) (lib:=lib) (H:=cap M D N s)
    w D a b hM hN hc hs).1

  have hsize : Order.compactSize M d ≤ M*N^s*(extra V N M D+1)+1 :=
    (Order.gather_right M d).trans ((Order.gather_bound hM hN hc hs).1.trans
      ((Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_succ _)))
  obtain ⟨l,hl⟩ := mounted_bound hi hM hm he hp (Trace.narrow _ hz) hu
  unfold OrderedBill OrderedAction printedLayer machine
  dsimp only
  rw [dispatch_live _ hM hd ha]
  exact ⟨⟨l,hl⟩,fun _ => mounted_action hN hp hd hm he hh hsize hv⟩

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Current
section

/-! The public preparation is fixed independently of every exchange.
Its workspace carries the active-key, capacity and chronology inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7900
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model InteractionLayerNext QueryPhysical
open CircuitPrinter (Family itemKey boundedAt lift_bound cap)
open CircuitPrinter.Prepare (ready ready_budget)
open RegisterBus.Schedule (width width_fast)
variable {V B : Family} {lib : Library} {N M d D w a b t G R : ℕ} {δ : ℝ}
  {u : ℕ → ℝ}

def current (V B : Family) (u : ℕ → ℝ) (t : ℕ) :=
  unit V (ready u) B t width

theorem current_print {V B : Family} (hv : Printed V) (hb : Printed B) (t : ℕ) :
    ∃ u, RegisterBus.Schedule.Good CircuitPrinter.funded u ∧ Printed (current V B u t) := by
  obtain ⟨u,hu,ht⟩ := CircuitPrinter.Prepare.available
  exact ⟨u,hu,unit_printed hv ht hb t width_fast⟩

theorem current_trace (hi : Pool V lib N M D G δ)
    (ht : 10 ≤ t) (hp : Slot.bits 1 ≤ N)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N)
    (hd : 0 < d) (hD : d ≤ D) (hd' : (d:ℝ) ≤ Real.exp N) (hg : G ≤ N^t)
    (hb : ∀ i j r c k, boundedAt B (itemKey (request N M d w D a b) i j r c k) (M*N^t)) :
    ItemTrace V (current V B u t) lib N M d w D a b (t+17)
      (M*N^(t+17)) (cap M D N (t+17)) := by
  apply unit_trace hi (by omega) hM hm hd hD hd' hg
  intro i j r c k
  let z := itemKey (request N M d w D a b) i j r c k
  have hr : CircuitPrinter.work z = N := by simp [CircuitPrinter.work,z]
  have ha : RegisterBus.Schedule.limit z = M := by simp [RegisterBus.Schedule.limit,z]
  have he : CircuitPrinter.Prepare.alphabet z = d := by simp [CircuitPrinter.Prepare.alphabet,z]
  have hx := ready_budget u z (by rw [hr]; exact hi.threshold) (by rw [hr]; exact hp)
    (by rw [ha]; exact hM) (by rw [ha,hr]; exact hm) (by rw [he,hr]; exact hd')
  rw [ha,hr] at hx
  have hh := (QueryPulseThreshold.base hi.threshold).1
  have hl := lift_bound (M:=M) (N:=N) (by omega) ht
  exact ⟨hx.1.trans hl,⟨hx.2.1.trans hl,hx.2.2.trans hl⟩,hb i j r c k⟩

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Visits
section

/-! Actual, unrounded width in the chronological execution. The exponent
used in the trajectory lemma is a local upper bound and is never printed. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model InteractionLayerNext QueryPhysical
open CircuitPrinter (Family size_eq bandSize cap placeKey)
open InteractionLayerGeneral (Firing progress Unsigned execute_track iterations packed packed_relative
  row_bound slotError total_error slab_run)
open InteractionLayerLedger (err)
open scoped Classical
variable {N M d w D a b s G : ℕ} {lib : Library} {V U : Family} {δ : ℝ}

theorem visits_of_firing [Nonempty (Fin d)] (hi : Pool V lib N M D G δ)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N) (hd : 2 ≤ d) (hj : d ≤ D)
    (hD : (D:ℝ) ≤ Real.exp N) (hs : 4 ≤ s)
    (hh : let z := -((a:ℝ)/b); -1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^10)
    (hb : ItemTrace V U lib N M d w D a b s (M*N^s) (cap M D N s))
    (hf : Firing U N M d w D a b δ (by omega)) :
    Visits V U N M d w D a b s (by omega) := by
  have hN := (QueryPulseThreshold.base hi.threshold).1
  have he := (Nat.cast_le.mpr hj).trans hD
  have hw := (QueryPulseThreshold.digits hi.threshold
    (by simpa using he : (d:ℝ) ≤ Real.exp (1*N))).1
  have hc : Nat.clog 2 d ≤ N^2 := by omega

  let P := extra V N M D
  let W := M*N^s*(P+1)
  let S := Nat.clog N (N^s*(P+1))
  have hsize : Order.compactSize M d ≤ W+1 :=
    (Order.gather_right M d).trans ((Order.gather_bound hM hN hc hs).1.trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos P)).trans (Nat.le_succ _)))
  have hlarge : W+1 ≤ M*N^S+1 := by
    unfold W S
    rw [Nat.mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by omega) _)) _
  suffices hu : Unsigned (body V U s) N M d w D a b 10 (by omega) from
    progress (by omega) hd hh hu
  intro i j hj' z hz x α hx hn t
  obtain ⟨u,ht,hu⟩ := hf i j hj' hz
  have hd' : 1 ≤ d := by omega
  have hr := execute_track (U:=U) (q:=request N M d w D a b) (i:=i) (j:=j) (s:=S)
    (ε:=slotError N M d D δ) hd α hn (ht x hx)
  have hs' := hr (fun r hr c hc l y y' β hy hβ =>
    ⟨(hb i j r hr c hc l.val (l.isLt.trans_eq (size_eq M d).symm)).1.trans hlarge,
     hu r hr c hc l y y' β hy hβ⟩)
  obtain ⟨f,y,hf',hy⟩ := hs'

  have hrun := slab_run (q:=request N M d w D a b) (i:=i) (j:=j)
    (U:=U) (times:=iterations N 10) (groups:=bandSize M d) (rows:=N^6)
    (δ:=err N (1+4)) (ε:=slotError N M d D δ)
    (fun r => packed hd' α (f r) t) (fun r l => packed hd' α (y r l) t) hsize
    (fun r h => by rw [(hf'.2.2 r h).1])
    (fun r h => packed_relative hd α (by unfold err; positivity)
      (row_bound hd α hf' hn r h.le) (hf'.2.2 r h).2.2 t)
    (fun r h c g k l => ⟨(hb i j r h c g k l).1,(hy r h c g k l).2 t⟩)
  rw [hf'.1,hf'.2.1] at hrun
  rw [body_eq,room,reqN_request,reqM_request,reqD_request,reqd_request]
  obtain ⟨hw',hact⟩ := hrun
  exact ⟨hw',hact.trans (total_error hi.threshold (.inl ⟨rfl,rfl⟩) hm he (by omega) hi.tolerance)⟩

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Signal
section

/-! The binary timing source, the actual wide-slot circuit and its
two generated directions all use the same word positions. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model InteractionLayerNext QueryPhysical
open CircuitPrinter (Family itemKey boundedAt funded rank phaseCeiling)
open MainPhysical (inModel interpret interpret_size interpret_request inModel_acts)
open InteractionLayerGeneral (Signal actual_clock)
open scoped Classical

variable {V T B : Family} {N M d w D a b s G K t : ℕ} {lib : Library} {δ : ℝ}

theorem interpreted_trace {P B : ℕ} {H : ℝ} {v : Σ n, Circuit n} {l : List ℕ}
    (h : Trace V lib P N M d D B H v l) :
    Trace V lib P N M d D B H ⟨v.1,inModel M d v⟩ l := by
  unfold inModel
  split
  · rename_i he
    obtain ⟨hw,⟨k,hk,ks,hs,ho⟩,⟨g,hg,hi,_⟩,hb,hl⟩ := h
    exact ⟨hw,⟨k,hk,ks,hs,Order.bill he ho⟩,
      ⟨g,hg,Order.bill he hi,(Order.bill he hi).dagger⟩,hb,hl⟩
  exact h

def Load (V B : Family) (t K : ℕ) : Prop :=
  ∀ N ≥ K, ∀ M d w D a b : ℕ, ∀ [Nonempty (Fin d)], ∀ lib G δ,
    let h := -((a:ℝ)/b)
    let c : RowHalvingScale.Call := ⟨⟨M,d,w,false⟩,D,h⟩
    RowHalvingScale.Valid M 1 N c → 0 < b → (b:ℝ) ≤ 2*Real.exp N →
    G ≤ N^t → Pool V lib N M D G δ → 0 < a → ∀ hd : 2 ≤ d,
    (∀ i j r c k, boundedAt B (itemKey (request N M d w D a b) i j r c k) (M*N^t)) ∧
    ∀ u, RegisterBus.Schedule.Good funded u →
      Signal (current V B u t) u N M d w D a b δ (by omega)

theorem compiled (ht : 10 ≤ t) {u : ℕ → ℝ} (hu : RegisterBus.Schedule.Good funded u)
    (hl : Load V B t K) :
    Layer V (interpret (printedLayer V (current V B u t) (t+17))) t
      (max (max K (Slot.bits 1)) phaseCeiling) (CircuitPrinter.rank (t+17)) := by
  intro N hn M d w D a b lib G δ θ c hv hb hb' hg hi
  obtain ⟨hK,hN⟩ := max_le_iff.mp hn
  obtain ⟨hK,hbits⟩ := max_le_iff.mp hK
  have hc := hv
  obtain ⟨_,hM,hm,_,hMD,_,hw,hd,hj,hD,hlo,hhi,habs⟩ := hv
  change 0 < d at hd
  change d ≤ D at hj
  change (D:ℝ) ≤ Real.exp N at hD
  change -1 ≤ -((a:ℝ)/b) at hlo

  let U := current V B u t
  let S := printedLayer V U (t+17)
  have he : OrderedBill V S N M d w D a b (CircuitPrinter.rank (t+17)) lib ∧
      CircuitPrinter.OrderedAction S N M d w D a b := by
    by_cases hx : d = 1 ∨ a = 0
    · exact ordered_idle hi (.inr hx) hj hD _
    have hd' : 2 ≤ d := by omega
    have ha : 0 < a := by omega
    letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
    obtain ⟨hs,hf⟩ := hl N hK M d w D a b lib G δ hc hb hb' hg hi ha hd'
    have hab : a ≤ b := by
      have hz := (div_le_iff₀ (by exact_mod_cast hb : 0 < (b:ℝ))).mp
        (neg_le_neg_iff.mp hlo)
      rw [one_mul] at hz
      exact_mod_cast hz
    have hact := actual_clock hu hi.threshold (by omega) hj hMD hw hm hD hab (hf u hu)
    have htr := current_trace (u:=u) hi ht hbits hM hm hd hj
      ((Nat.cast_le.mpr hj).trans hD) hg hs
    have hv := visits_of_firing hi hM hm hd' hj hD (by omega) ⟨hlo,hhi,habs⟩ htr hact
    exact ordered_live hi hN (by omega) hM hd' ha hm hj hD ⟨hlo,hhi⟩ htr hv
  obtain ⟨⟨l,hl⟩,ha⟩ := he
  dsimp only
  rw [interpret_request]
  exact ⟨⟨l,interpreted_trace hl⟩,fun hd => inModel_acts ha hd⟩

theorem installed (ht : 10 ≤ t) (hv : Printed V) (hb : Printed B) (hl : Load V B t K) :
    ∃ u, RegisterBus.Schedule.Good funded u ∧
    let T := printedLayer V (current V B u t) (t+17)
    let J := max (max K (Slot.bits 1)) phaseCeiling
    let e := CircuitPrinter.rank (t+17)
    Printed T ∧ Printed (InteractionLayerNext.Rows.dynamic T) ∧ Layer V (interpret T) t J e ∧
    ∀ q, (interpret T q).1 = (T q).1 ∧ (interpret T q).2.length = (T q).2.length := by
  obtain ⟨u,hu,hc⟩ := current_print hv hb t
  have hp := printedLayer_printed hv hc (t+17)
  exact ⟨u,hu,hp,InteractionLayerNext.Rows.dynamic_printed hp,compiled ht hu hl,interpret_size _⟩

end FourierSchur.MainSwap.Wide

end
end

-- Recursive Compiler Market Exact Raw
section

/-! Expose the printed gate list before the interpretation used by the abstract transfer. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open Model InteractionLayerNext QueryPhysical
open CircuitPrinter (Family itemKey boundedAt funded rank phaseCeiling)
open MainPhysical (inModel interpret interpret_size interpret_request inModel_acts)
open InteractionLayerGeneral (Signal actual_clock)
open scoped Classical

variable {V T B : Family} {N M d w D a b s G K t : ℕ} {lib : Library} {δ : ℝ}

def Raw (V T : Family) (t K e : ℕ) :=
  ∀ N ≥ K, ∀ M d w D a b : ℕ, ∀ lib G δ,
    let h := -((a:ℝ)/b)
    let c : RowHalvingScale.Call := ⟨⟨M,d,w,false⟩,D,h⟩
    RowHalvingScale.Valid M 1 N c → 0 < b → (b:ℝ) ≤ 2*Real.exp N →
    G ≤ N^t → Pool V lib N M D G δ →
    let v := T (request N M d w D a b)
    (∃ l, Trace V lib (extra V N M D) N M d D (M*N^e)
      (max 1 ((M:ℝ)/D)*(N:ℝ)^e) v l) ∧
    MainPhysical.PhysicalAction v M d w (Real.exp (-Real.pi*h)) (Real.exp (-(N:ℝ)))

theorem raw_compiled (ht : 10 ≤ t) {u : ℕ → ℝ} (hu : RegisterBus.Schedule.Good funded u)
    (hl : Load V B t K) :
    Raw V (printedLayer V (current V B u t) (t+17)) t
      (max (max K (Slot.bits 1)) phaseCeiling) (CircuitPrinter.rank (t+17)) := by
  intro N hn M d w D a b lib G δ θ c hv hb hb' hg hi
  obtain ⟨hK,hN⟩ := max_le_iff.mp hn
  obtain ⟨hK,hbits⟩ := max_le_iff.mp hK
  have hc := hv
  obtain ⟨_,hM,hm,_,hMD,_,hw,hd,hj,hD,hlo,hhi,habs⟩ := hv
  change 0 < d at hd
  change d ≤ D at hj
  change (D:ℝ) ≤ Real.exp N at hD
  change -1 ≤ -((a:ℝ)/b) at hlo

  let U := current V B u t
  let S := printedLayer V U (t+17)
  have he : OrderedBill V S N M d w D a b (CircuitPrinter.rank (t+17)) lib ∧
      CircuitPrinter.OrderedAction S N M d w D a b := by
    by_cases hx : d = 1 ∨ a = 0
    · exact ordered_idle hi (.inr hx) hj hD _
    have hd' : 2 ≤ d := by omega
    have ha : 0 < a := by omega
    letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
    obtain ⟨hs,hf⟩ := hl N hK M d w D a b lib G δ hc hb hb' hg hi ha hd'
    have hab : a ≤ b := by
      have hz := (div_le_iff₀ (by exact_mod_cast hb : 0 < (b:ℝ))).mp
        (neg_le_neg_iff.mp hlo)
      rw [one_mul] at hz
      exact_mod_cast hz
    have hact := actual_clock hu hi.threshold (by omega) hj hMD hw hm hD hab (hf u hu)
    have htr := current_trace (u:=u) hi ht hbits hM hm hd hj
      ((Nat.cast_le.mpr hj).trans hD) hg hs
    have hv := visits_of_firing hi hM hm hd' hj hD (by omega) ⟨hlo,hhi,habs⟩ htr hact
    exact ordered_live hi hN (by omega) hM hd' ha hm hj hD ⟨hlo,hhi⟩ htr hv
  obtain ⟨⟨l,hl⟩,ha⟩ := he
  exact ⟨⟨l,hl⟩,ha⟩

theorem raw_installed (ht : 10 ≤ t) (hv : Printed V) (hb : Printed B) (hl : Load V B t K) :
    ∃ u, RegisterBus.Schedule.Good funded u ∧
    let T := printedLayer V (current V B u t) (t+17)
    let J := max (max K (Slot.bits 1)) phaseCeiling
    let e := CircuitPrinter.rank (t+17)
    Printed T ∧ Printed (InteractionLayerNext.Rows.dynamic T) ∧ Raw V T t J e ∧
    ∀ q, (interpret T q).1 = (T q).1 ∧ (interpret T q).2.length = (T q).2.length := by
  obtain ⟨u,hu,hc⟩ := current_print hv hb t
  have hp := printedLayer_printed hv hc (t+17)
  exact ⟨u,hu,hp,InteractionLayerNext.Rows.dynamic_printed hp,raw_compiled ht hu hl,interpret_size _⟩

end FourierSchur.MainSwap.Wide

end
end

-- Main Swap Wide Bus
section

/-! Execute the two bus halves using the same physical pulse whose
width and ordinary-gate accounting were checked separately. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (width active rowClock prec)
open InteractionLayerLedger.Comb (enumerate)
open InteractionLayerLength (UnitInput)
open RegisterBus (Fired itemPhase changed)
open scoped Classical

variable {N M d w D t G R K a b : ℕ} {V A B : Family} {lib : Library} {X : Type}
  {δ τ : ℝ} {x y : FullFamily M d X}

theorem unit_action {n m l z : ℕ} {ε : ℝ} {V B : Family} {w : ℕ → ℕ} {t : ℕ}
    {x y : X → Space n} {u v i j : X → Space m} {a b : X → Space l}
    (h : PortAction (A z).2 x u 0) (g : PortAction (A z).2 y v 0)
    (h₁ : PortAction (RegisterBus.itemPhase w true z).2 u i 0)
    (h₂ : PortAction (RegisterBus.itemPhase w false z).2 j v 0)
    (ha : PortAction (B z).2 i a 0) (hb : PortAction (B z).2 j b 0)
    (hf : PortAction (itemPulse V (t+2) (retainAt w) z).2 a b ε) :
    PortAction (unit V A B t w z).2 x y ε := by
  let F := CircuitPrinter.frame B (itemPulse V (t+2) (retainAt w))
  let c := RegisterBus.itemPhase w true z
  let d := RegisterBus.itemPhase w false z
  have hm : PortAction (F z).2 i j ε := frame_action ha hb hf
  have hc := chain_action (c:=chain c (F z)) (c':=d)
    (chain_action (c:=c) (c':=F z) h₁ hm) h₂
  rw [zero_add,add_zero] at hc
  exact frame_action (A:=A) (F:=fun r => chain (chain (RegisterBus.itemPhase w true r)
    (F r)) (RegisterBus.itemPhase w false r)) h g hc

theorem whole {n m l z : ℕ} {W : ℕ → ℕ}
    {x y : X → Space n} {u v i j : X → Space m} {a b : X → Space l}
    (h : PortAction (A z).2 x u 0) (g : PortAction (A z).2 y v 0)
    (h₁ : PortAction (itemPhase W true z).2 u i 0)
    (h₂ : PortAction (itemPhase W false z).2 j v 0)
    (ha : PortAction (B z).2 i a 0) (hb : PortAction (B z).2 j b 0)
    (hf : Pointwise (itemPulse V (t+2) (retainAt W) z) a b δ) :
    Pointwise (unit V A B t W z) x y δ := by
  intro k
  let f := fun _ : Unit => k
  exact unit_action (A:=A) (B:=B) (V:=V) (w:=W) (z:=z) (t:=t)
    (h.reindex f) (g.reindex f) (h₁.reindex f) (h₂.reindex f)
    (ha.reindex f) (hb.reindex f) (hf k)

theorem current_action (hi : Pool V lib N M D G δ) (hm : 0 < M) (hg : G ≤ N^t)
    (hd : 2 ≤ d) (hj : d ≤ D) (hw : w ≤ D)
    (ht : Turns B N M d w D a b (by omega)) (hc : Splits B N M d w D a b (by omega))
    (u : ℕ → ℝ) :
    Signal (current V B u t) u N M d w D a b δ (by omega) := by
  intro i j _ r _ c _ l x y α hf hx
  let q := request N M d w D a b
  have hd' : 1 ≤ d := by omega
  have hN := (QueryPulseThreshold.base hi.threshold).1
  have hG := hg.trans (Nat.pow_le_pow_right (by omega) (by omega : t ≤ t+2))
  have hε : 0 ≤ slotError N M d D δ := by
    have hδ := hi.nonneg
    unfold slotError roundoff
    positivity
  have hnorm (e) : ‖packed hd' α x e‖ ≤ 1 := (packed_norm hd' α x e).trans_le (hx e)
  obtain ⟨l,rfl⟩ := (enumerate M d).surjective l
  rw [Equiv.symm_apply_apply] at hf
  rcases l with ⟨g,⟨side,e,l⟩|⟨l,p⟩⟩
  · let s := (enumerate M d (g,.inl (side,e,l))).val
    let z := itemKey q i j r c s
    let en := RegisterBus.Schedule.active N M d r c s
    let τ := rowClock u q i j r c s
    have h := whole (A:=Prepare.ready u) (B:=B) (V:=V) (t:=t) (W:=width) (z:=z)
      (prep_turn u hi.threshold hm hd' w D a b i j r c g side e l α x)
      (prep_turn u hi.threshold hm hd' w D a b i j r c g side e l α y)
      (turn_phase hm hd' N w D a b i j r c g side e l true en τ α x)
      (turn_phase hm hd' N w D a b i j r c g side e l false en τ α y)
      (ht i j r c g side e l τ α x) (ht i j r c g side e l τ α y)
      (turn_device hi hm hG hd' hj hw a b i j r c α (en:=en) hf)
    exact h.step hε hnorm
  · let s := (enumerate M d (g,.inr (l,p))).val
    let z := itemKey q i j r c s
    let en := RegisterBus.Schedule.active N M d r c s
    let τ := rowClock u q i j r c s
    obtain ⟨rs,ha,hb⟩ := cut_rows (en:=en) hf
    have hret := cut_phase hm hd N w D a b i j r c g l p false en τ ha α (changed rs p true y)
    rw [changed_cancel] at hret
    have hpos : 0 < Nat.clog 2 d := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hd
    have hk := (Nat.mod_lt l.val hpos).le
    have h := whole (A:=Prepare.ready u) (B:=B) (V:=V) (t:=t) (W:=width) (z:=z)
      (prep_cut u hi.threshold hm hd' w D a b i j r c g l p α x)
      (prep_cut u hi.threshold hm hd' w D a b i j r c g l p α y)
      (cut_phase hm hd N w D a b i j r c g l p true en τ ha α x) hret
      (hc i j r c g l p τ α (changed rs p true x) rs ha hk)
      (hc i j r c g l p τ α (changed rs p true y) rs ha hk)
      (cut_device hi hm hG hd' hj hw a b i j r c α g l p hk ha hb)
    exact h.step hε hnorm

theorem connected (h : Loader B t K) : Load V B t K := by
  intro N hn M d w D a b inst lib G δ θ c hv _ _ hg hi _ hd
  obtain ⟨_,hm,hm',_,hMD,_,hw,_,hj,hD,_⟩ := hv
  change d ≤ D at hj
  change (D:ℝ) ≤ Real.exp N at hD
  obtain ⟨hb,ht,hc⟩ := h N hn M d w D a b hd hm hMD hw hj hi.threshold hm'
    ((Nat.cast_le.mpr hj).trans hD)
  exact ⟨hb,fun u _ => current_action hi hm hg hd hj hw ht hc u⟩

end FourierSchur.MainSwap.Wide

end
end
