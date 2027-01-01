import FourierSchur.PulseCircuits.RegisterBusProgram
import FourierSchur.Interactions.NextTracePlan
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.RowOperations.RowHalvingScaleLayer
import FourierSchur.CircuitPrimitives.ElementarySeries
import FourierSchur.CircuitPrimitives.SmallQFTLog
import FourierSchur.Gaussian.StatePreparation
import FourierSchur.Interactions.NextPrintGrid
import FourierSchur.TensorPowers.ControlledTransform
import FourierSchur.Gaussian.Sign
import FourierSchur.Hecke.InitialState
import FourierSchur.RowOperations.RowHalvingPaidAssembly

-- Retained Registers Path
section

/-! One schedule for the entire quantum clock register. The gate bill
and error carry a factor equal to the number of wires, never the size
of the set of clock values or the number of branches. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model SchurControl
open QueryPhysical (Library)
open InteractionLayerShare (Positive FullFamily)
open InteractionLayerLedger (Guard Path)
open InteractionLayerNext (Installed slotBits)
open InteractionLayerNext.BandTree (Bus Column tick_norm)
open InteractionLayerPrice (Paid)
open InteractionLayerVoucher (book cap)
variable {n a M k d m w D p G R g L t : ℕ} {X J : Type} [Fintype J]
  {δ : ℝ} {V : ℕ → Σ n, Circuit n} {lib : Library} {τ : J → Bits a}

theorem intact (ht : Function.Injective τ) (hd : 2 ≤ d)
    {u v : FullFamily M d (X × J)} (b : X × J → ℂ)
    (hv : ∀ k z, ‖v k z‖ = ‖u k z‖)
    (hn : ∀ z, ‖bus τ (by omega : 1 ≤ d) b u z‖ ≤ 1) :
    ∀ z, ‖bus τ (by omega : 1 ≤ d) b v z‖ ≤ 1 := by
  intro z
  refine le_trans ?_ (hn z)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [bus,energy τ ht,state_norm hd b hv,le_refl]

def DColumn (τ : J → Bits a) (D w m : ℕ) (u v : FullFamily M d (X × J)) :=
  ∀ k, ScaledTick τ D w m (u k) (v k)

theorem split_column (ht : Function.Injective τ) (hd : 2 ≤ d)
    (hm : 0 < M) (hdD : d ≤ D)
    (hb : Bus (slotBits p) D w (m+a) M d g (X × J) (by omega))
    (hi : Installed V lib p M D G R δ)
    {u v : FullFamily M d (X × J)} (h : DColumn τ D w m u v) (b : X × J → ℂ)
    (hn : ∀ z, ‖bus τ (by omega : 1 ≤ d) b u z‖ ≤ 1) :
    Paid (Guard (book V p M d D G)) (bus τ (by omega) b u)
      (bus τ (by omega) b v)
      (a*(22*fee M d g G)) (a*(work M d * G)) (cap M G)
      (a * loss (slotBits p) D M d δ) := by
  choose f hx hy hs using fun k => expand (h k)
  let r : Finset (Fin a) → FullFamily M d (X × J) := fun S k => f k S
  have hz : r ∅ = u := funext hx
  have ha : r Finset.univ = v := funext hy
  let hd' : 1 ≤ d := by omega
  have step (S : Finset (Fin a)) :
      Paid (Guard (book V p M d D G)) (bus τ hd' b u) (bus τ hd' b (r S))
        (S.card*(22*fee M d g G)) (S.card*(work M d * G)) (cap M G)
        (S.card * loss (slotBits p) D M d δ) ∧
      ∀ z, ‖bus τ hd' b (r S) z‖ ≤ 1 := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [hz,Finset.card_empty,Nat.cast_zero,zero_mul]
      exact ⟨Paid.ordinary (Reach.refl _).close,hn⟩
    | @insert i S hiS ih =>
      choose v' hv he using fun k => hs k S i hiS
      have hcol : Column D w (m+a) (r S) v' := hv
      have hstep : r (insert i S) = switch τ i (r S) v' := funext he
      rw [hstep,Finset.card_insert_of_notMem hiS,Nat.add_mul,Nat.add_mul,
        one_mul,one_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      refine ⟨ih.1.trans (column ht i hd hm hdD hb hi hcol b ih.2),
        intact ht hd b ?_ ih.2⟩
      intro k z
      by_cases hj : τ z.2 i = true
      · simp only [switch,hj,if_true]
        exact tick_norm (hcol k) z
      · simp only [switch,hj,Bool.false_eq_true,if_false]
  simpa only [ha,Finset.card_univ,Fintype.card_fin] using (step Finset.univ).1

omit [Fintype J] in
theorem dnorm {u v : FullFamily M d (X × J)} (h : DColumn τ D w m u v) :
    ∀ k z, ‖v k z‖ = ‖u k z‖ := by
  intro k z
  have h' := h k
  rcases h' with e|⟨s,_,hi,ha,i,t,_,x,e,f⟩
  · rw [e]
  · rw [e,f,LinearIsometry.norm_map,LinearIsometry.norm_map]
    exact (QueryFlow.pulses s.H hi ha).norm i _ _

theorem replay (ht : Function.Injective τ) (hd : 2 ≤ d)
    (hm : 0 < M) (hdD : d ≤ D)
    (hb : Bus (slotBits p) D w (m+a) M d g (X × J) (by omega))
    (hi : Installed V lib p M D G R δ)
    {u v : FullFamily M d (X × J)} (h : Path (DColumn τ D w m) n u v) (b : X × J → ℂ)
    (hn : ∀ z, ‖bus τ (by omega : 1 ≤ d) b u z‖ ≤ 1) :
    Paid (Guard (book V p M d D G)) (bus τ (by omega) b u)
      (bus τ (by omega) b v)
      (n*(a*(22*fee M d g G))) (n*(a*(work M d * G))) (cap M G)
      (n * (a * loss (slotBits p) D M d δ)) := by
  induction n generalizing u with
  | zero =>
    change u = v at h
    simp only [h,Nat.cast_zero,zero_mul]
    exact Paid.ordinary (Reach.refl _).close
  | succ n ih =>
    obtain ⟨x,hx,he⟩ := h
    have j := split_column ht hd hm hdD hb hi hx b hn
    have k := ih he (intact ht hd b (dnorm hx) hn)
    rw [Nat.succ_mul n,Nat.succ_mul n,Nat.cast_succ,add_mul (n:ℝ),one_mul,
      add_comm (n*_),add_comm (n*_),add_comm ((n:ℝ)*_)]
    exact j.trans k

theorem live_clock (ht : Function.Injective τ) (hd : 2 ≤ d)
    (hm : 0 < M) (hdD : d ≤ D) (hw : w ≤ D)
    {T : ℝ} {r : ℕ} (hL : QueryPulseThreshold.threshold T 1 r ≤ L) (ht' : 2 ≤ t)
    (hm' : (M : ℝ) ≤ Real.exp L) (hd' : (d : ℝ) ≤ Real.exp L)
    (hp : slotBits p ≤ L^t) (hi : Installed V lib p M D G R δ)
    {u v : FullFamily M d (X × J)}
    (h : ∀ k, Path (ScaledTick τ D w m) n (u k) (v k)) (b : X × J → ℂ)
    (hn : ∀ z, ‖bus τ (by omega : 1 ≤ d) b u z‖ ≤ 1) :
    Paid (Guard (book V p M d D G)) (bus τ (by omega) b u)
      (bus τ (by omega) b v)
      (n*(a*(22*fee M d (M * L^(4*t+44)) G))) (n*(a*(work M d * G))) (cap M G)
      (n * (a * loss (slotBits p) D M d δ)) := by
  have hcol : Path (DColumn τ D w m) n u v :=
    Path.together (V:=fun k : Positive M => X × J → QuerySegmentsLayer.Full k.val.val d)
      (R:=fun _ => ScaledTick τ D w m) (x:=u) (y:=v) h
  exact replay ht hd hm hdD
    (InteractionLayerPanel.common hL ht' hm hm' hd' hp (by omega) (by omega) hw) hi hcol b hn

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Error
section

/-! No branch or clock-value factor in the total endpoint error. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model SchurControl
open InteractionLayerShare (Positive FullFamily collect collect_mass collect_dist stacked fullBox_norm fullBox_dist)
open QueryPhysical (Library)
open InteractionLayerPrice (Paid)
variable {n a M d : ℕ} {X J : Type} [Fintype J]
  {ε H : ℝ} {lib : Library} {τ : J → Bits a}

theorem nearby {x y : X → Space n} (h : ∀ i, ‖x i-y i‖ ≤ ε) :
    Paid lib x y 0 0 H ε := by
  apply Paid.ordinary
  refine ⟨n,le_rfl,le_rfl,le_rfl,le_rfl,[],le_rfl,fun i => ?_⟩
  change ‖ReachPad (le_refl n) (x i) - ReachPad (le_refl n) (y i)‖ ≤ ε
  rw [← map_sub,LinearIsometry.norm_map]
  exact h i

theorem relative (ht : Function.Injective τ) (hd : 2 ≤ d)
    {u v z : FullFamily M d (X × J)} (b : X × J → ℂ)
    (he : 0 ≤ ε) (h : ∀ k i, ‖z k i-v k i‖ ≤ ε * ‖u k i‖)
    (hn : ∀ x, ‖bus τ (by omega : 1 ≤ d) b u x‖ ≤ 1) :
    Paid lib (bus τ (by omega : 1 ≤ d) b z) (bus τ (by omega : 1 ≤ d) b v) 0 0 H ε := by
  let hd' : 1 ≤ d := by omega
  apply nearby
  intro x
  have eq : bus τ hd' b z x - bus τ hd' b v x =
      store τ (fun j => state hd' b z (x,j) - state hd' b v (x,j)) := by
    simp only [bus,store,map_sub,Finset.sum_sub_distrib]
  apply (sq_le_sq₀ (norm_nonneg _) he).mp
  rw [eq,energy τ ht]
  have hu := pow_le_pow_left₀ (norm_nonneg _) (hn x) 2
  rw [one_pow,bus,energy τ ht] at hu
  refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg ε) hu)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [state,state,state,collect_dist]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (collect_mass b (stacked hd' u) (x,j))
    (sq_nonneg ε))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [stacked,stacked,stacked,fullBox_dist hd,fullBox_norm hd,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h k (x,j)) _

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Script
section

/-! Entire phase-repair chronology with a single retained clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model QueryPhysical InteractionLayerShare
open QuerySegmentsFlags PrefixCoordinates
open InteractionLayerPrice (Paid)
open InteractionLayerLedger (reflect)
open PhaseLogCalls (Query Inside)
open PhaseLogRetained (scale)
open TwoGroupsCoherent (family)
variable {X J : Type} [Fintype J] {M d a w D L r B F : ℕ} {H δ h : ℝ} {lib : Library}
    {τ : J → Bits a} [Nonempty (Fin d)]

def Allowed (f : J → ℝ) (w : ℕ) (l : List Query) (x : FullFamily M d (X × J)) :=
  ∀ k : Positive M, QuerySegmentsFlags.Ready f (family k.val.val d) (QueryNarrow.domain w) l
    (fun i j => x k (i,j))

def result (f : J → ℝ) (l : List Query) (x : FullFamily M d (X × J)) :
    FullFamily M d (X × J) :=
  fun k z => op k.val.val d (PhaseLogCalls.run (family k.val.val d)
    (l.map (scale (-(f z.2))))) (x k z)

theorem script (ht : Function.Injective τ) (hd : 2 ≤ d) (s : J → ℝ)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hvalid : ∀ j, -1 ≤ h*s j ∧ h*s j ≤ 0 ∧ D * |h*s j| ≤ (L:ℝ)^r)
    (hc : ∀ t : ℝ, (-1 ≤ t ∧ t ≤ 0 ∧ D * |t| ≤ (L:ℝ)^r) →
      ∀ (u : FullFamily M d (X × J)) (b : X × J → ℂ),
      (∀ k i, QueryNarrow.Supported w (u k i)) →
      (∀ i, ‖bus τ (by omega : 1 ≤ d) b u i‖ ≤ 1) →
      Paid lib (bus τ (by omega : 1 ≤ d) b u)
        (bus τ (by omega) b (fun k z =>
          op k.val.val d (family k.val.val d (t*s z.2)) (u k z))) B F H δ)
    (l : List Query) (hl : Inside (-1) l) (x : FullFamily M d (X × J)) (b : X × J → ℂ)
    (hr : Allowed (fun j => h*s j) w l x)
    (hx : ∀ i, ‖bus τ (by omega : 1 ≤ d) b x i‖ ≤ 1) :
    Paid lib (bus τ (by omega : 1 ≤ d) b x)
      (bus τ (by omega) b (result (fun j => h*s j) l x))
      (l.length*B) (l.length*F) H (l.length*δ) := by
  let f := fun j => h*s j
  induction l generalizing x with
  | nil =>
    have e : result f [] x = x := by
      funext k z
      rw [result,List.map_nil,PhaseLogCalls.run,map_one]
      rfl
    rw [e,List.length_nil,Nat.cast_zero,zero_mul,zero_mul,zero_mul]
    exact Paid.ordinary (Reach.refl _).close
  | cons q l ih =>
    have hq : -1 ≤ (scale (-h) q).parameter ∧ (scale (-h) q).parameter ≤ 0 ∧
        D * |(scale (-h) q).parameter| ≤ (L:ℝ)^r :=
      scaled (h:=fun _ : Unit => h) (fun _ => hh) (hl q List.mem_cons_self) ()
    have hm (j) : (branch f q j).parameter ≤ 0 :=
      (scaled (h:=f) hvalid (hl q List.mem_cons_self) j).2.1
    have hv : ∀ k i, QueryNarrow.Supported w (starting f q x k i) := by
      intro k i
      have hs := hr k
      rw [QuerySegmentsFlags.Ready] at hs
      exact hs.1 i.1 i.2
    have htail : Allowed f w l (rotated f q x) := by
      intro k
      have hs := hr k
      rw [QuerySegmentsFlags.Ready] at hs
      exact hs.2
    have hp := hc _ hq (starting f q x) (reflect q.conjugate b) hv
      (fun i => (begin_norm ht hd f q hm x b i).trans (hx i))
    have ee (j) : (scale (-h) q).parameter * s j = (branch f q j).parameter := by
      simp only [branch,f,scale]
      ring
    simp only [ee] at hp
    have h₁ := orient τ (by omega : 1 ≤ d) f q b x hp
    have hn : ∀ k i, ‖rotated f q x k i‖ = ‖x k i‖ :=
      fun k i => InteractionLayerLedger.action_norm _ (hm i.2) x k i
    have h₂ := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
      (rotated f q x) htail (intact ht hd b hn hx)
    have he : result f (q::l) x = result f l (rotated f q x) := by
      funext k z
      rw [result,List.map_cons,PhaseLogCalls.run,map_mul]
      rfl
    rw [he,List.length_cons,Nat.cast_succ,Nat.succ_mul,Nat.succ_mul,
      add_mul,one_mul,add_comm (l.length*B),add_comm (l.length*F),add_comm ((l.length:ℝ)*δ)]
    exact h₁.trans h₂

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Table
section

/-! Common all-length, all-parameter execution of a connection table.
Both ordinary gates and slot billing use the number of clock wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model
open QueryPhysical (Library)
open InteractionLayerShare (Positive FullFamily)
open InteractionLayerLedger (Guard Path)
open InteractionLayerNext (Installed slotBits)
open InteractionLayerPrice (Paid)
open InteractionLayerVoucher (book cap)
variable {n a M k d m w D p G R g L t c : ℕ} {X J : Type} [Fintype J]
  {δ ε : ℝ} {V : ℕ → Σ n, Circuit n} {lib : Library} {τ : J → Bits a}

def Line (τ : J → Bits a) (D w m n : ℕ) (ε : ℝ)
    (u v : FullFamily M d (X × J)) :=
  ∀ k, ClockRow τ D w m n ε (u k) (v k)

theorem table (ht : Function.Injective τ) (hd : 2 ≤ d)
    (hm : 0 < M) (hdD : d ≤ D) (hw : w ≤ D)
    {T : ℝ} {r : ℕ} (hL : QueryPulseThreshold.threshold T 1 r ≤ L) (ht' : 2 ≤ t)
    (hm' : (M : ℝ) ≤ Real.exp L) (hd' : (d : ℝ) ≤ Real.exp L)
    (hp : slotBits p ≤ L^t) (hi : Installed V lib p M D G R δ)
    {u v : FullFamily M d (X × J)} (he : 0 ≤ ε)
    (h : ∀ k, Path (ClockRow τ D w m n ε) c (u k) (v k)) (b : X × J → ℂ)
    (hn : ∀ z, ‖bus τ (by omega : 1 ≤ d) b u z‖ ≤ 1) :
    Paid (Guard (book V p M d D G)) (bus τ (by omega) b u)
      (bus τ (by omega) b v)
      (c*(n*(a*(22*fee M d (M * L^(4*t+44)) G))))
      (c*(n*(a*(work M d * G)))) (cap M G)
      (c * (n * (a * loss (slotBits p) D M d δ) + ε)) := by
  induction c generalizing u with
  | zero =>
    have e : u = v := funext h
    simp only [e,Nat.cast_zero,zero_mul]
    exact Paid.ordinary (Reach.refl _).close
  | succ c ih =>
    change ∀ k, ∃ y, ClockRow τ D w m n ε (u k) y ∧
      Path (ClockRow τ D w m n ε) c y (v k) at h
    choose y hy hz using h
    unfold ClockRow at hy
    choose s hs hclose hnorm using hy
    have h₁ := live_clock ht hd hm hdD hw hL ht' hm' hd' hp hi (u:=u) (v:=s) hs b hn
    have h₂ := h₁.trans (relative ht hd (u:=u) (z:=s) (v:=y) b he hclose hn)
    have h₃ := ih (u:=y) hz (intact ht hd b hnorm hn)
    rw [Nat.succ_mul c,Nat.succ_mul c,Nat.cast_succ,add_mul (c:ℝ),one_mul,
      add_comm (c*_),add_comm (c*_),add_comm ((c:ℝ)*_)]
    simpa only [add_zero] using h₂.trans h₃

end FourierSchur.RetainedRegisters

end
end

-- Interaction Layer General Clock
section

/-! Lemma 6.1. Keep the arguments to the installed pulse slots linear in
the public length parameter even when the polynomial time degree changes.
The two clocks serve different purposes. The analytic clock pays for
the input size and accuracy. The device clock pays for the degree of
the formula and the slot rounding error. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open QueryPulseThreshold (threshold callBits callExponent)
open InteractionLayerNext (slotBits)
open QueryPhysical (roundoff)

abbrev target := ((1:ℝ)+4+6)

def dilation (A C : ℝ) := ⌈max A C⌉₊ + 1
def multiplier (r : ℕ) := callBits 1 target 1 r + ⌈callExponent target 1 r⌉₊ + 1
def factor (A C : ℝ) (r : ℕ) := multiplier r * dilation A C
def analytic (A C : ℝ) (L : ℕ) := dilation A C * L
def device (A C : ℝ) (r L : ℕ) := factor A C r * L

variable {L N M D d r t G : ℕ} {A C δ : ℝ}

theorem clock (A C : ℝ) (r L : ℕ) :
    L ≤ analytic A C L ∧ A*L ≤ analytic A C L ∧ C*L ≤ analytic A C L ∧
      device A C r L = multiplier r * analytic A C L ∧
      analytic A C L ≤ device A C r L := by
  have hs : max A C ≤ (dilation A C:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have h : device A C r L = multiplier r * analytic A C L := Nat.mul_assoc ..
  refine ⟨Nat.le_mul_of_pos_left _ (Nat.succ_pos _),?_,?_,h,?_⟩
  · unfold analytic
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans hs) (by positivity)
  · unfold analytic
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans hs) (by positivity)
  · rw [h]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem callBits_mul (L r : ℕ) : callBits L target 1 r = callBits 1 target 1 r * L := by
  simp only [callBits,QueryPulseThreshold.bits,QueryPrecision.bits,mul_one]

theorem slotBits_linear (A C : ℝ) (r L : ℕ) :
    slotBits (device A C r L) = (slotBits 1 * factor A C r) * L := by
  rw [slotBits,callBits_mul,device,← Nat.mul_assoc]

theorem enough (hn : multiplier r * L ≤ N)
    (hδ : δ ≤ Real.exp (-callExponent target 1 10 * N)) :
    callBits L target 1 r ≤ slotBits N ∧
    δ ≤ Real.exp (-callExponent target 1 r * L) := by
  have h₀ : 1 ≤ callExponent target 1 10 := by
    unfold callExponent target
    linarith [Nat.cast_nonneg (α:=ℝ) (QueryPulseThreshold.pulseDegree ((1:ℝ)+4+6) 1 10)]
  have hm : 1 ≤ callBits 1 target 1 10 := by
    unfold callBits QueryPulseThreshold.bits QueryPrecision.bits target
    have hp : (0:ℝ) < (1+4+6)+1+QueryPulseThreshold.pulseDegree ((1:ℝ)+4+6) 1 10+6*1+6 := by
      positivity
    have := Nat.ceil_pos.mpr hp
    omega
  have hy : callExponent target 1 r ≤ (multiplier r:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold multiplier; omega))
  refine ⟨?_,hδ.trans (Real.exp_le_exp.mpr ?_)⟩
  · rw [slotBits,callBits_mul L r,callBits_mul N 10]
    exact (Nat.mul_le_mul_right L (by unfold multiplier; omega :
      callBits 1 target 1 r ≤ multiplier r)).trans (hn.trans (Nat.le_mul_of_pos_left _ hm))
  rw [neg_mul,neg_mul,neg_le_neg_iff]
  have hq : (multiplier r:ℝ)*L ≤ N := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_right hy (by positivity)).trans
    (hq.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h₀))

theorem rounded {p q : ℕ} (hp : p ≤ q) (M d D : ℕ) :
    roundoff q M d D ≤ roundoff p M d D := by
  unfold roundoff
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp))
    (by positivity)) (by positivity)

theorem exponent (ht : multiplier r ≤ L) (hg : G ≤ (multiplier r * L)^t) :
    G ≤ L^(2*t) := by
  rw [pow_mul,sq]
  exact hg.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ht) _)

end FourierSchur.InteractionLayerGeneral

end
end

-- Retained Registers Basis
section

/-! Simultaneous removal of the transport phases. The endpoint is the
actual Wref tableau transform on each positive-length word space. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model PrefixCoordinates InteractionLayerShare
open QuerySegmentsTargets (Coeff data data_apply op_data)
open PhaseLogCoherent (Wref)
open PhaseLogCalls (Query Inside)
open PhaseLogRetained (scale)
open PhaseLogResult (program)
open TwoGroupsCoherent (act)
open QueryPhysical (Library)
open InteractionLayerPrice (Paid)
open scoped Matrix Classical
variable {J X : Type} [Fintype J] {a M d w L n p : ℕ}
    {τ : J → Bits a} {A H : ℝ} {lib : Library}

abbrev Coeffs (X J : Type) (M d : ℕ) :=
  ∀ k : Positive M, X → Coeff J k.val.val d

def basis (f : J → ℝ) (x : Coeffs X J M d) : FullFamily M d (X × J) :=
  fun k z => data f (x k z.1) z.2

def Narrow (w : ℕ) (x : Coeffs X J M d) : Prop :=
  ∀ (k : Positive M) (i : X) (j : J) (u : HeckeEncoding.Labels k.val.val d), w < Tableaux.width u.1.val → x k i j u = 0

omit [Fintype J] in
theorem amplitude {k : ℕ} (x : Coeff J k d) (f : J → ℝ) (j : J) :
    ‖data f x j‖ ^ 2 = ∑ a, ‖x j a‖ ^ 2 := by
  have hu := congrArg (fun t : ℝ => t^2)
    (Orthogonality.norm_mulVec (Wref k d (f j))
      (PhaseLogHecke.isometry (HeckeCharacter.realization k d) _) (x j))
  simp only [EuclideanSpace.norm_sq_eq] at hu
  refine Eq.trans ?_ hu
  rw [EuclideanSpace.norm_sq_eq]
  exact Fintype.sum_equiv (β k d) _ _ fun _ => rfl

theorem mass (ht : Function.Injective τ) (hd : 2 ≤ d)
    (b : X × J → ℂ) (x : Coeffs X J M d)
    (hx : ∀ i, ‖bus τ (by omega : 1 ≤ d) b (basis (fun _ => 0) x) i‖ ≤ 1) (i : X) :
    ∑ k, ∑ j, ∑ u, ‖x k i j u‖ ^ 2 ≤ 1 := by
  have hu := pow_le_pow_left₀ (norm_nonneg _) (hx i) 2
  rw [one_pow,bus,SchurControl.energy τ ht] at hu
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) hu
  apply le_trans _ (collect_mass b (stacked (by omega : 1 ≤ d)
    (basis (fun _ => 0) x)) (i,j))
  exact Finset.sum_le_sum fun k _ => by
    rw [stacked,fullBox_norm hd,basis,amplitude]

variable [Nonempty (Fin d)]

theorem corrected (ht : Function.Injective τ) (hd : 2 ≤ d)
    (f : J → ℝ)
    (hs : ∀ j, program n p (f j) = (program n p (-1)).map (scale (-(f j))))
    (b : X × J → ℂ) (x : Coeffs X J M d)
    (hx : ∀ i, ‖bus τ (by omega : 1 ≤ d) b (basis (fun _ => 0) x) i‖ ≤ 1)
    (he : ∀ (k : Positive M) (i : X), (∑ j, ∑ u, ‖(act k.val.val d n p (f j) *ᵥ
      (Wref k.val.val d 0 *ᵥ x k i j) - Wref k.val.val d (f j) *ᵥ x k i j) u‖^2) ≤
        Real.exp (-A*L)^2 * ∑ j, ∑ u, ‖x k i j u‖^2) :
    Paid lib (bus τ (by omega : 1 ≤ d) b (result f (program n p (-1)) (basis (fun _ => 0) x)))
      (bus τ (by omega : 1 ≤ d) b (basis f x)) 0 0 H (Real.exp (-A*L)) := by
  let v := result f (program n p (-1)) (basis (fun _ => 0) x)
  let y := basis f x
  let hd' : 1 ≤ d := by omega
  apply nearby
  intro i
  have eq : bus τ hd' b v i - bus τ hd' b y i =
      SchurControl.store τ (fun j => state hd' b v (i,j) - state hd' b y (i,j)) := by
    simp only [bus,SchurControl.store,map_sub,Finset.sum_sub_distrib]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  rw [eq,SchurControl.energy τ ht]
  refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg _) (mass ht hd b x hx i))
  simp only [state,collect_dist]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => le_trans ?_ (he k i)
  refine Finset.sum_le_sum fun j _ => le_of_eq ?_
  rw [stacked,stacked,fullBox_dist hd,EuclideanSpace.norm_sq_eq]
  refine Fintype.sum_equiv (β k.val.val d) _ _ (fun z => ?_)
  unfold v y
  rw [PiLp.sub_apply,result,basis,basis,op_data,data_apply,Pi.sub_apply,act,hs]

end FourierSchur.RetainedRegisters

end
end

-- Interaction Layer General Bill
section

/-! Equation (6.1) on the actual occurrence history, including adjoints,
conjugation and placements. An admissible seed contains the requested
printer output and its digital pulse specification. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model QueryPhysical InteractionLayerNext
open QueryPulseThreshold (callExponent)

def coefficient (A C : ℝ) (r : ℕ) := callExponent target 1 10 * factor A C r

theorem coefficient_pos (A C : ℝ) (r : ℕ) : 0 < coefficient A C r := by
  unfold coefficient callExponent target factor multiplier dilation
  positivity

theorem fixed_rate (A C : ℝ) (r L : ℕ) :
    Real.exp (-callExponent target 1 10 * device A C r L) =
      Real.exp (-coefficient A C r * L) := by
  simp only [device,coefficient,Nat.cast_mul,neg_mul,mul_assoc]

def Legal (V : ℕ → Σ n, Circuit n) (lib : Library) (N M d D G : ℕ) (δ : ℝ) : Library :=
  fun n K c => ∃ j, 0 < K ∧ K ≤ M ∧ 0 < j ∧ j ≤ d ∧
    (K:ℝ)/D ≤ (M:ℝ)/d ∧ (⟨n,c⟩ : Σ m, Circuit m) = V (slotKey N K D j) ∧
    Slot (V (slotKey N K D j)) lib (slotBits N) K j D G δ

def Calls (V : ℕ → Σ n, Circuit n) (lib : Library) (N M d D G B : ℕ)
    (δ : ℝ) (v : Σ n, Circuit n) : Prop :=
  ∃ k ≤ B, ∃ ks : List ℕ, ks.length ≤ ks.sum ∧ ks.sum ≤ B ∧ ks.reverse.sum ≤ B ∧
    Billed (Extended (Legal V lib N M d D G δ)) v.2 k ks ∧
    Billed (Extended (Legal V lib N M d D G δ)) (dagger v.2) k ks.reverse ∧
    ∀ K ∈ ks, 0 < K ∧ K ≤ M ∧ (K:ℝ)/D ≤ (M:ℝ)/d

variable {V : ℕ → Σ n, Circuit n} {v : Σ n, Circuit n} {lib : Library}
  {N M d D G R K n k B : ℕ} {δ H : ℝ} {c : Circuit n} {l ks : List ℕ}

theorem legal_call (hi : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (hc : Extended (slotLibrary V N M d D) n K c) :
    Extended (Legal V lib N M d D G δ) n K c ∧
    0 < K ∧ K ≤ M ∧ (K:ℝ)/D ≤ (M:ℝ)/d := by
  induction hc with
  | seed hs =>
    obtain ⟨j,hk,hM,hj,hle,he⟩ := hs
    have hr := single_ratio hM hd hD
    exact ⟨.seed ⟨j,hk,hM,hj,hle,hr,he,hi.2.2.2 _ j hk hM hj (hle.trans hD)⟩,hk,hM,hr⟩
  | inverse _ ih => exact ⟨.inverse ih.1,ih.2⟩
  | conjugate _ ih => exact ⟨.conjugate ih.1,ih.2⟩
  | layout e _ ih => exact ⟨.layout e ih.1,ih.2⟩

theorem legal_bill (hi : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (hc : Billed (Extended (slotLibrary V N M d D)) c k ks) :
    Billed (Extended (Legal V lib N M d D G δ)) c k ks ∧ ks.length ≤ ks.sum ∧
    ∀ K ∈ ks, 0 < K ∧ K ≤ M ∧ (K:ℝ)/D ≤ (M:ℝ)/d := by
  induction hc with
  | gates u => exact ⟨.gates u,le_rfl,by simp⟩
  | call hu =>
    have hh := legal_call hi hd hD hu
    exact ⟨.call hh.1,by simpa using Nat.succ_le_of_lt hh.2.1,by simpa using hh.2⟩
  | seq _ _ ih ih' =>
    refine ⟨ih.1.seq ih'.1,?_,fun K hk => (List.mem_append.mp hk).elim
      (ih.2.2 K) (ih'.2.2 K)⟩
    rw [List.length_append,List.sum_append]
    exact Nat.add_le_add ih.2.1 ih'.2.1

theorem eq61 (hi : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (tr : Trace V lib N M d D B H v l) :
    Calls V lib N M d D G B δ v := by
  obtain ⟨k,hk,ks,hks,hc⟩ := tr.2.1
  obtain ⟨hb,hl,hs⟩ := legal_bill hi hd hD hc
  exact ⟨k,hk,ks,hl,hks,by simpa using hks,hb,hb.dagger,hs⟩

end FourierSchur.InteractionLayerGeneral

end
end

-- Interaction Layer General Run
section

/-! General time degree for the physical bus. The common address schedule,
with all lengths present simultaneously, is built at the actual larger
slot width. No device rate is charged as an ordinary gate. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model (Circuit)
open QueryPhysical
open InteractionLayerNext (Installed slotBits)
open InteractionLayerNext.BandTree (align table_depth)
open InteractionLayerVoucher (book path cap)
open InteractionLayerPanel (common control_price)
open InteractionLayerLedger (Forward priceBound cycles err evolveAll wide_price wide_precision)
open InteractionLayerLedger.Comb (band_price)
open RowHalvingPaid (rank shared_finish)
open QueryPulseThreshold (threshold)
open InteractionLayerPrice (peak)
open PhaseLogResult (program)

variable {M d w D L N r G R t : ℕ} {h δ : ℝ} {lib : Library}
  {V : ℕ → Σ n, Circuit n}

theorem forward [Nonempty (Fin d)] {X : Type} (hd : 2 ≤ d)
    (hl : threshold target 1 r ≤ L) (hn : multiplier r * L ≤ N)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hj : d ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hV : Installed V lib N M D G R δ) :
    Forward (book V N M d D G) M d w L r D
      (priceBound M L r (4*t+51) (1+4)) (priceBound M L r (4*t+51) (1+4))
      (cap M G) (Real.exp (-((1:ℝ)+4)*L)) (by omega) X := by
  have hpos : 0 < d := by omega
  have hD₀ := hpos.trans_le hj
  have hb := (Nat.cast_le.mpr hj).trans hD
  have hfloor := hV.floor hM hD₀
  have hbits : slotBits N ≤ L^t := by unfold slotBits; omega
  have hL := (QueryPulseThreshold.base hl).1
  have hg := hG.trans (Nat.pow_le_pow_right (by omega : 0 < L) (by omega : t ≤ 4*t+51))
  have bus := common (X:=X) (u:=InteractionLayerLedger.digits L r (1+4))
    hl ht hM hm hb hbits (by omega : 1 ≤ d) hD₀ hw
  obtain ⟨hp,hδ⟩ := enough hn hV.2.1
  intro z hz v a hv hx
  have hs := align (by norm_num : (0:ℝ) ≤ 1+4) hl hpos hj hMD hw hm hD hz v hv
  have he : 0 ≤ err L (1+4) := by unfold err; positivity
  have hp' := table_depth (n:=cycles L r (1+4)) (b:=L^6) (x:=v) (y:=evolveAll z v)
    hd hM he bus hs
  have hpay := path hp' hV hpos hj a hx
  have hbnd := band_price (A:=(1:ℝ)+4) hl hm hb
  have hg' := wide_price (A:=(1:ℝ)+4) hl hm (by omega) hg (control_price hl hM hm t) hbnd
  have ht' := wide_precision (A:=(1:ℝ)+4) hl hm hb hD₀ hbnd hδ
  apply hpay.mono hg' (Nat.le_add_left _ _ |>.trans hg') le_rfl
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (rounded hp M d D)) (Nat.cast_nonneg _))) ht'

theorem sector : ∃ B : ℝ, 0 < B ∧
    ∀ {M d D w L N r G R t : ℕ} {h δ : ℝ} {lib : Library} {V : ℕ → Σ n, Circuit n},
    B ≤ L → threshold target 1 r ≤ L → multiplier r * L ≤ N →
    ∀ hd : 2 ≤ d, 0 < M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 →
    w ≤ D → d ≤ D → (D:ℝ) ≤ Real.exp L →
    (-1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r) →
    2 ≤ t → G ≤ L^t → Installed V lib N M D G R δ →
    RowHalvingScale.Sector (book V N M d D G) M d w (by omega) (Real.exp (-Real.pi*h))
      (M*L^rank 1 r (4*t+51)) (M*L^rank 1 r (4*t+51))
      (peak M M (M*G)) (Real.exp (-(L:ℝ))) := by
  obtain ⟨B,hB,hf⟩ := shared_finish (a:=1) zero_le_one
  refine ⟨B,hB,?_⟩
  intro M d D w L N r G R t h δ lib V hb hl hn hd hM hm hMD hw hj hD hh ht hG hV
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨n,p,_,_,hi,hs⟩ := hf L r hl hb
  have hrun := InteractionLayerLedger.script hd
    (forward hd hl hn hM hm hMD hw hj hD ht hG hV) hh hi
  have hdone := hs (D:=M) (G:=M*G) hd hM hm ((Nat.cast_le.mpr hj).trans hD)
    h ⟨hh.1,hh.2.1⟩ hrun
  simpa only [neg_mul,one_mul] using hdone

end FourierSchur.InteractionLayerGeneral

end
end

-- Retained Registers Charge
section

/-! Recover the ordered list of real capacities under each one-wire
control, including its exact controlled action and adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model QueryPhysical InteractionLayerNext
open InteractionLayerLedger (Guard)
open InteractionLayerVoucher (book recover sqrt_cost)
open InteractionLayerGeneral (Legal legal_call)
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
  {N M d D G R n k b : ℕ} {δ : ℝ} {c : Circuit n} {l : List ℕ}

theorem base_charge (hi : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (hc : Extended (book V N M d D G) n b c) :
    ∃ K, Extended (Legal V lib N M d D G δ) n K c ∧ b = Nat.sqrt (K*G) ∧
      0 < K ∧ K ≤ M ∧ (K:ℝ)/D ≤ (M:ℝ)/d := by
  obtain ⟨K,hk,he⟩ := recover hc
  obtain ⟨hu,hr⟩ := legal_call hi hd hD hk
  exact ⟨K,hu,he,hr⟩

theorem control_charge (hi : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (hc : Extended (Guard (book V N M d D G)) n b c) :
    ∃ K, Extended (Guard (Legal V lib N M d D G δ)) n K c ∧ b = Nat.sqrt (K*G) ∧
      0 < K ∧ K ≤ M ∧ (K:ℝ)/D ≤ (M:ℝ)/d := by
  induction hc with
  | seed h =>
    cases h with
    | seed h =>
      obtain ⟨K,hk,he⟩ := base_charge hi hd hD h
      exact ⟨K,.seed (.seed hk),he⟩
    | active h hl hu =>
      obtain ⟨K,hk,he⟩ := base_charge hi hd hD h
      exact ⟨K,.seed (.active hk hl hu),he⟩
  | inverse _ ih =>
    obtain ⟨K,hk,he⟩ := ih
    exact ⟨K,.inverse hk,he⟩
  | conjugate _ ih =>
    obtain ⟨K,hk,he⟩ := ih
    exact ⟨K,.conjugate hk,he⟩
  | layout e _ ih =>
    obtain ⟨K,hk,he⟩ := ih
    exact ⟨K,.layout e hk,he⟩

theorem charge (hi : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (hc : Billed (Extended (Guard (book V N M d D G))) c k l) :
    ∃ ks, Billed (Extended (Guard (Legal V lib N M d D G δ))) c k ks ∧
      ks.sum * G ≤ 4 * squares l ∧ ks.length ≤ ks.sum ∧
      ∀ K ∈ ks, 0 < K ∧ K ≤ M ∧ (K:ℝ)/D ≤ (M:ℝ)/d := by
  induction hc with
  | gates u => exact ⟨[],.gates u,by simp,le_rfl,by simp⟩
  | call h =>
    obtain ⟨K,hk,he,hpos,hr⟩ := control_charge hi hd hD h
    refine ⟨[K],.call hk,?_,by simpa using Nat.succ_le_of_lt hpos,by simpa using And.intro hpos hr⟩
    rw [he]
    simpa only [squares,List.map_singleton,List.sum_singleton] using sqrt_cost (K*G)
  | seq _ _ ih ih' =>
    obtain ⟨u,hu,eu,lu,pu⟩ := ih
    obtain ⟨v,hv,ev,lv,pv⟩ := ih'
    refine ⟨u++v,hu.seq hv,?_,?_,fun K hk => (List.mem_append.mp hk).elim (pu K) (pv K)⟩
    · rw [List.sum_append,add_mul,squares_append,mul_add]
      exact Nat.add_le_add eu ev
    · rw [List.length_append,List.sum_append]
      exact Nat.add_le_add lu lv

end FourierSchur.RetainedRegisters

end
end

-- Interaction Layer General Point
section

/-! A single circuit for all lengths at the prescribed real deformation.
The output of the installed device is not reselected when extracting
the forward and adjoint subspace estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model QueryPhysical InteractionLayerNext
open InteractionLayerVoucher (book close)
open RowHalvingPaid (rank)
open QueryPulseThreshold (threshold base digits)
open RectRegisters (A)

def stageDegree (r t : ℕ) := rank 1 r (4*t+51) + 2
def power (r t : ℕ) := 2 * stageDegree r (2*t)

theorem stage_ge (r t : ℕ) : 3 ≤ stageDegree r t ∧ t ≤ stageDegree r t := by
  unfold stageDegree rank
  omega

theorem price {L d : ℕ} (hL : 4 ≤ L) (hd : Nat.clog 2 d ≤ L^2) (M r t : ℕ) :
    A M d + A M d + M*L^rank 1 r (4*t+51) + 4*(M*L^rank 1 r (4*t+51)) ≤
      M*L^stageDegree r t := by
  let j := rank 1 r (4*t+51)
  have hv : A M d + A M d ≤ M*L^3 := idle_bound M hL hd
  have hr : 3 ≤ j := by unfold j rank; omega
  have ha : A M d + A M d ≤ M*L^j :=
    hv.trans (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by omega) hr))
  have hh : 6 ≤ L^2 := (by decide : 6 ≤ 4^2).trans (Nat.pow_le_pow_left hL _)
  rw [stageDegree,pow_add L (rank 1 r (4*t+51)) 2,← mul_assoc M (L^rank 1 r (4*t+51))]
  unfold j at ha
  exact le_trans (by omega) (Nat.mul_le_mul_left (M*L^rank 1 r (4*t+51)) hh)

structure Input (C : ℝ) (r L M d w D : ℕ) (h : ℝ) : Prop where
  alphabet : 1 ≤ d
  letters : d ≤ D
  width : w ≤ D
  capacity : M ≤ D^2
  sites : (M:ℝ) ≤ Real.exp (C*L)
  size : (D:ℝ) ≤ Real.exp (C*L)
  lower : -1 ≤ h
  upper : h ≤ 0
  time : (D:ℝ)*|h| ≤ (L:ℝ)^r

variable {V : ℕ → Σ n, Circuit n} {L M d w D r t : ℕ} {A C h : ℝ}

theorem stretch (h₀ : Input C r L M d w D h) (A : ℝ) :
    (M:ℝ) ≤ Real.exp (analytic A C L) ∧ (D:ℝ) ≤ Real.exp (analytic A C L) ∧
    -1 ≤ h ∧ h ≤ 0 ∧ (D:ℝ)*|h| ≤ (analytic A C L:ℝ)^r := by
  obtain ⟨hl,_,hc,_⟩ := clock A C r L
  exact ⟨h₀.sites.trans (Real.exp_le_exp.mpr hc),h₀.size.trans (Real.exp_le_exp.mpr hc),
    h₀.lower,h₀.upper,h₀.time.trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hl) _)⟩

theorem cost_degree (hx : factor A C r ≤ L) :
    analytic A C L ^ stageDegree r (2*t) ≤ L^power r t := by
  have hh : dilation A C ≤ factor A C r := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [power,pow_mul,sq]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right L (hh.trans hx)) _

theorem cost_device {G : ℕ} (hx : factor A C r ≤ L) (hg : G ≤ device A C r L ^ t) :
    G ≤ L^(2*t) := by
  rw [pow_mul,sq]
  exact hg.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right L hx) _)

def Witness (V : ℕ → Σ n, Circuit n) (A C : ℝ) (r t L M d w D : ℕ) (h : ℝ)
    (v : Σ n, Circuit n) : Prop :=
  let N := device A C r L
  let B := M*L^power r t
  v.1 ≤ B ∧
  (∃ k ≤ B, ∃ ks : List ℕ, ks.sum ≤ B ∧
    Billed (Extended (slotLibrary V N M d D)) v.2 k ks) ∧
  ∀ hd : 1 ≤ d, Acts v M d w hd (Real.exp (-Real.pi*h)) (Real.exp (-A*L))

theorem points (V : ℕ → Σ n, Circuit n) (A C : ℝ) (r : ℕ) (ht : 2 ≤ t) :
    ∃ L₀ : ℕ, max 4 (factor A C r) ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ (M d w D : ℕ) (h : ℝ), Input C r L M d w D h →
    ∀ lib G R δ, G ≤ device A C r L ^ t → Installed V lib (device A C r L) M D G R δ →
    ∃ v, Witness V A C r t L M d w D h v := by
  obtain ⟨B,_,hs⟩ := sector
  refine ⟨max (max 4 (factor A C r)) (max (threshold target 1 r) ⌈B⌉₊),
    le_max_left _ _,?_⟩
  intro L hl M d w D h hx lib G R δ hg hv
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hl
  have hf := (max_le_iff.mp h₀).2
  obtain ⟨hth,hb⟩ := max_le_iff.mp h₁
  obtain ⟨hu,ha,_,hn,_⟩ := clock A C r L
  have hu' := hth.trans hu
  have hb' : B ≤ analytic A C L := (Nat.le_ceil _).trans (Nat.cast_le.mpr (hb.trans hu))
  obtain ⟨hm,hD,hh⟩ := stretch hx A
  have hj := hx.letters
  have hd := hx.alphabet
  have hw : Nat.clog 2 d ≤ analytic A C L ^ 2 :=
    Nat.le_of_succ_le (digits hu' (by
      rw [one_mul]
      exact (Nat.cast_le.mpr hj).trans hD : (d:ℝ) ≤ Real.exp (1*analytic A C L))).1
  have hcost := Nat.mul_le_mul_left M (cost_degree (t:=t) hf)
  have idle_ok : (idle M d).1 ≤ M*L^power r t :=
    (idle_bound M (base hu').1 hw).trans ((Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by have := (base hu').1; omega) (stage_ge r (2*t)).1)).trans hcost)
  by_cases hi : M = 0 ∨ d = 1 ∨ h = 0
  · refine ⟨idle M d,idle_ok,⟨0,Nat.zero_le _,[],Nat.zero_le _,.gates []⟩,fun hp => ?_⟩
    rcases hi with hM|hd'|hh'
    · subst M
      exact idle_vacuum w hp _ (Real.exp_pos _).le
    · subst d
      exact idle_unary M w (Real.exp_pos _) (Real.exp_pos _).le hp
    · subst h
      rw [mul_zero,Real.exp_zero]
      exact idle_zero M w hp (Real.exp_pos _).le
  have hd' : 2 ≤ d := by omega
  have hg' := (cost_device hf hg).trans (Nat.pow_le_pow_left hu _)
  have hrun := hs hb' hu' hn.ge hd' (by omega) hm hx.capacity hx.width hj hD hh (by omega) hg' hv
  obtain ⟨v,l,htr,_,ha'⟩ := close hv hd' hj (Real.exp_pos _) hrun
  have price' := (price (base hu').1 hw M r (2*t)).trans hcost
  obtain ⟨k,hk,ks,hks,hcall⟩ := htr.2.1
  refine ⟨v,htr.1.trans price',⟨k,hk.trans price',ks,hks.trans price',hcall⟩,fun _ => ha'.mono ?_⟩
  rw [neg_mul]
  exact Real.exp_le_exp.mpr (neg_le_neg ha)

end FourierSchur.InteractionLayerGeneral

end
end

-- Circuit Printer Loop
section

/-! Binary counting of the chronological calls.  A marker is emitted after
each occurrence so the list generator can pay for its binary counter even
when the underlying call is empty.  The marker acts as identity. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open QueryPhysical

abbrev Family := ℕ → Σ n, Circuit n

def entry (w : ℕ) (v : Σ n, Circuit n) : Circuit (w+1) :=
  reserve v (w+1) ++ Slot.stamp (Nat.succ_pos w)

def stream (w count : ℕ) (f : Family) : Σ n, Circuit n :=
  ⟨w+1,(List.range count).flatMap (fun i => entry w (f i))⟩

def loop (w count : ℕ → ℕ) (U : Family) (q : ℕ) :=
  stream (w q) (count q) (fun i => U (Nat.pair q i))

theorem entry_length (w : ℕ) (v : Σ n, Circuit n) :
    1 ≤ (entry w v).length := by
  rw [entry,Model.append_cost,Slot.stamp_length]
  omega

theorem entry_print {w : ℕ → ℕ} {U : Family} (hw : Fast w) (hu : Printed U) :
    Uniform parameters (fun q => w q+1) (fun q => entry (w q) (U q)) := by
  have h := nplus hw (fast_const 1)
  exact TMAdjoint.uniform_append (reserve_uniform hu h)
    (Slot.stamp_uniform h (fun _ => Nat.succ_pos _))

theorem loop_printed {w count : ℕ → ℕ} {U : Family} (hw : Fast w) (hc : Fast count)
    (hu : Printed U) : Printed (loop w count U) := by
  let D := fun q i => entry (w q) (U (Nat.pair q i))
  have hp := TMPair.unpair.fst
  have h := SmallUniform.uniform_range D (nplus hw (fast_const 1)) hc
    (fun q => tabulate_length _ (fun _ => entry_length _ _) _)
    (entry_print (hw.comp hp) (hu.reindex (pair_nat hp TMPair.unpair.snd)))
  exact ⟨nplus hw (fast_const 1),h,TMAdjoint.uniform_dagger h⟩

theorem stream_zero (w : ℕ) (f : Family) :
    (stream w 0 f).2 = [] := rfl

theorem stream_succ (w r : ℕ) (f : Family) :
    (stream w (r+1) f).2 = List.append (stream w r f).2 (entry w (f r)) := by
  simp only [stream,List.range_succ,List.flatMap_append,List.flatMap_singleton]
  rfl

section
variable {X : Type} {w r n m : ℕ} {ε : ℝ}
    {v : Σ n, Circuit n} {f : Family} {x : X → Space n} {y : X → Space m}

theorem entry_action (h : PortAction v.2 x y ε) (hv : v.1 ≤ w+1) :
    PortAction (entry w v) x y ε := by
  rw [entry,reserve_eq v hv]
  obtain ⟨hx,hy,ha⟩ := h.pad hv
  refine ⟨hx,hy,?_⟩
  intro I inst g a
  simp only [Model.run_append,Slot.stamp_run]
  exact ha I g a

theorem stream_action (x : ℕ → X → Space n) (hn : n ≤ w+1)
    (h : ∀ i < r, (f i).1 ≤ w+1 ∧ PortAction (f i).2 (x i) (x (i+1)) ε) :
    PortAction (stream w r f).2 (x 0) (x r) (r*ε) := by
  induction r with
  | zero =>
    rw [Nat.cast_zero,zero_mul,stream_zero]
    exact PortAction.of_exact hn hn (fun _ => rfl)
  | succ r ih =>
    obtain ⟨hv,ha⟩ := h r (Nat.lt_succ_self _)
    rw [stream_succ,Nat.cast_succ,add_mul,one_mul]
    exact (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))).seq (entry_action ha hv)

end

section
variable {V : Family} {lib : Library} {N M d D w r B : ℕ} {H : ℝ}
    {l : List ℕ} {v : Σ n, Circuit n} {f : Family}

theorem entry_trace (h : Trace V lib N M d D B H v l) (hv : v.1 ≤ w+1) :
    Trace V lib N M d D (w+1 + (B+2)) H ⟨w+1,entry w v⟩ l := by
  obtain ⟨k,hk,g,hg,ks,hs,hr⟩ := h.receipt
  have ht := (hr.pad hv).seq (Receipt.gates (Slot.stamp (Nat.succ_pos w)))
  rw [List.append_nil,List.append_nil,Slot.stamp_length] at ht
  rw [entry,reserve_eq v hv]
  exact ht.trace (by omega) (by omega) (by omega) (by omega)
    (h.2.2.2.1.trans (by omega))

def fee (w r B : ℕ) := w+1 + r*(w+1+(B+2))

theorem stream_trace
    (h : ∀ i < r, (f i).1 ≤ w+1 ∧ ∃ l, Trace V lib N M d D B H (f i) l) :
    ∃ l, Trace V lib N M d D (fee w r B) H (stream w r f) l := by
  induction r with
  | zero =>
    exact ⟨[],Trace.gates [] (Nat.le_add_right _ _) (Nat.zero_le _)⟩
  | succ r ih =>
    obtain ⟨hv,l,hl⟩ := h r (Nat.lt_succ_self _)
    obtain ⟨l',hl'⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have ht := hl'.seq (entry_trace hl hv)
    rw [show fee w (r+1) B = fee w r B + (w+1+(B+2)) by
      rw [fee,fee,Nat.succ_mul,← Nat.add_assoc (w+1)]]
    refine ⟨l'++l,?_⟩
    change Trace V lib N M d D _ H ⟨w+1,(stream w (r+1) f).2⟩ _
    rw [stream_succ]
    exact ht

end
end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Order
section

/-! Use the explicit linear-order theorem on the real connection product.
These integers are computed by the same binary machine for all word
lengths. This also fixes the endpoints used by the angle generator. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open PhaseLogResult (program)
open PhaseLogCalls (Inside)
open PhaseLogRetained (scale)
open scoped Classical Matrix.Norms.L2Operator

def nLevel (N : ℕ) := 6022*N
def pLevel (N : ℕ) := 2*(181105*N)+1

theorem nLevel_fast {α : Type} [Data α] {N : α → ℕ} (h : Fast N) :
    Fast (fun z => nLevel (N z)) := nprod (fast_const 6022) h

theorem pLevel_fast {α : Type} [Data α] {N : α → ℕ} (h : Fast N) :
    Fast (fun z => pLevel (N z)) :=
  nplus (nprod (fast_const 2) (nprod (fast_const 181105) h)) (fast_const 1)

theorem nLevel_eq (N : ℕ) : PhaseLogOrder.depth (3000+8) N = nLevel N := by
  unfold PhaseLogOrder.depth nLevel
  rw [show (6+2*(3000+8))*(N:ℝ) = ((6022*N:ℕ):ℝ) by push_cast; ring,
    Nat.ceil_natCast]

theorem pLevel_eq (N : ℕ) : PhaseLogOrder.degree 5 (3000+8) 3 N = pLevel N := by
  unfold PhaseLogOrder.degree pLevel
  rw [show PhaseLogOrder.factor 5 (3000+8) 3*(N:ℝ) = ((181105*N:ℕ):ℝ) by
    unfold PhaseLogOrder.factor PhaseLogOrder.budget
    push_cast
    ring, Nat.ceil_natCast]

def phaseList (N : ℕ) (h : ℝ) := program (nLevel N) (pLevel N) h

theorem pLevel_odd (N : ℕ) : Odd (pLevel N) := ⟨181105*N,rfl⟩

theorem phaseList_retained (N : ℕ) (h : ℝ) :
    phaseList N h = (phaseList N (-1)).map (scale (-h)) :=
  (PhaseLogRetained.retained h (nLevel N) (pLevel N)).symm

theorem phaseList_inside (N : ℕ) {h : ℝ} (hh : h ≤ 0) : Inside h (phaseList N h) :=
  PhaseLogResult.parameters hh _ _

theorem phaseList_count (N : ℕ) (h : ℝ) :
    (phaseList N h).length = (nLevel N + 1)*((pLevel N-1)*2)+1 :=
  PhaseLogCalls.queries _ _ _

def phaseCeiling := (6022+1)*(2*181105*2)+1

theorem phaseList_bound {N : ℕ} (hN : phaseCeiling ≤ N) (h : ℝ) :
    (phaseList N h).length ≤ N^3 := by
  have hn : 1 ≤ N := le_trans (by decide : 1 ≤ phaseCeiling) hN
  rw [phaseList_count,nLevel,pLevel,Nat.add_sub_cancel]
  calc
    _ ≤ (6022*N+N)*((2*(181105*N))*2)+N^2 :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_left hn _))
        (one_le_pow₀ hn)
    _ = phaseCeiling*N^2 := by unfold phaseCeiling; ring
    _ ≤ N*N^2 := Nat.mul_le_mul_right _ hN
    _ = _ := by ring

section
open Set Matrix
open TwoGroupsCoherent (family canonical tree)
open TwoGroupsConclusion (compiled exponential)
open TwoGroupsCount (budget_ge)
open HolomorphicPhase (matrix run_eq)
open PhaseLogComplete (Accurate)
open HeckeCharacter (realization)
open InteractionLayerLength (result basis UnitInput)

variable {N M d k w : ℕ} {h : ℝ} [Nonempty (Fin d)]

theorem phaseList_accurate (hn : 1 ≤ N) (hk : (k:ℝ) ≤ Real.exp N)
    (hd : (d:ℝ) ≤ Real.exp N) (hh : h ∈ Icc (-1:ℝ) 0) :
    Accurate (realization k d) (PhaseLogCalls.run (family k d) (phaseList N h))
      h (Real.exp (-5*N)) := by
  have hl : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  obtain ⟨P,_,hp,hf,he,hg⟩ := compiled (realization k d) (tree d).1 (tree d).2.1
  obtain ⟨S,hs,hb,hr,hu,h0⟩ := HolomorphicClean.matrix_data
    (by norm_num : (0:ℝ) ≤ 8) (budget_ge k d) hp hf
  have hkl := (exponential hl hk hd).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ) ≤ 3000+8) (Nat.cast_nonneg _)))
  have hcar : PhaseLogHecke.CarriesLines (realization k d) S := by
    intro a ha
    rw [← hr a ha]
    exact hg a ha
  have ha := PhaseLogOrder.accurate (by norm_num : (0:ℝ) ≤ 5) (by norm_num : (0:ℝ) ≤ 3000+8)
    hl (budget_ge k d) hkl hh hs hb hu h0 hcar
  rw [nLevel_eq,pLevel_eq] at ha
  unfold family
  rw [← he,run_eq (T:=fun a : ℝ => S a)
    (fun a ha => hr a ⟨hh.1.trans ha.1,ha.2⟩) (phaseList_inside N hh.2)]
  exact ha

theorem phaseList_error (hn : 1 ≤ N) (hd : 2 ≤ d) (hm : (M:ℝ) ≤ Real.exp N)
    (hd' : (d:ℝ) ≤ Real.exp N) (hh : h ∈ Icc (-1:ℝ) 0) (x : UnitInput M d w) :
    ‖result (by omega) ((phaseList N (-1)).map (scale (-h))) x -
      basis (by omega) (Real.exp (-Real.pi*h)) x‖ ≤ Real.exp (-5*N) := by
  rw [← phaseList_retained]
  refine InteractionLayerLength.ideal_error (A:=5) (L:=N) hd _ _ x ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact phaseList_accurate hn ((Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans hm)
    hd' hh (InteractionLayerLength.extend x.val i)

end
end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Band
section

/-! Integer decoding of the exact order used by BandTree.grouped. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerLedger.Comb (Band enumerate)

def turns (M : ℕ) := 2*(bandCount M * bandCount M)
def cuts (M d : ℕ) := (Nat.clog 2 M+2)*Nat.clog 2 d
def stride (M d : ℕ) := turns M + cuts M d * 3
def bandSize (M d : ℕ) := bandCount M * stride M d
def code (M d r : ℕ) := r % stride M d
def group (M d r : ℕ) := r / stride M d
def isTurn (M d r : ℕ) := decide (code M d r < turns M)
def cell (M d r : ℕ) := (code M d r - turns M) / 3
def phase (M d r : ℕ) := (code M d r - turns M) % 3
def depth (M d r : ℕ) := if isTurn M d r then 0 else cell M d r % Nat.clog 2 d
def arm (M d r : ℕ) := code M d r / (bandCount M * bandCount M)
def stage (M d r : ℕ) := code M d r / bandCount M % bandCount M
def digit (M d r : ℕ) := code M d r % bandCount M

theorem size_eq (M d : ℕ) : bandSize M d = Fintype.card (Band M d) := by
  simp only [bandSize,stride,turns,cuts,bandCount,Band,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,Fintype.card_sum]

theorem stride_pos (M d : ℕ) : 0 < stride M d := by
  unfold stride turns
  have := bandCount_pos M
  positivity

theorem size_pos (M d : ℕ) : 0 < bandSize M d :=
  Nat.mul_pos (bandCount_pos _) (stride_pos _ _)

theorem depth_le (M d r : ℕ) : depth M d r ≤ Nat.clog 2 d := by
  unfold depth
  split
  · exact Nat.zero_le _
  · rename_i h
    have e : 0 < Nat.clog 2 d := by
      by_contra! h0
      apply h
      apply decide_eq_true
      rw [code,stride,cuts,Nat.eq_zero_of_le_zero h0,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
      exact Nat.mod_lt _ (Nat.mul_pos (by decide) (Nat.mul_pos (bandCount_pos M) (bandCount_pos M)))
    exact (Nat.mod_lt _ e).le

def itemKey (q i j row cycle band : ℕ) :=
  Nat.pair (Nat.pair (Nat.pair (Nat.pair (Nat.pair q i) j) row) cycle) band

section
variable {α : Type} [Data α] {M d r q i j row cycle band : α → ℕ}

theorem itemKey_fast (hq : Fast q) (hi : Fast i) (hj : Fast j)
    (hr : Fast row) (hc : Fast cycle) (hb : Fast band) :
    Fast (fun z => itemKey (q z) (i z) (j z) (row z) (cycle z) (band z)) :=
  pair_nat (pair_nat (pair_nat (pair_nat (pair_nat hq hi) hj) hr) hc) hb

theorem turns_fast (hm : Fast M) : Fast (fun z => turns (M z)) :=
  nprod (fast_const 2) (nprod (bandCount_fast hm) (bandCount_fast hm))

theorem cuts_fast (hm : Fast M) (hd : Fast d) : Fast (fun z => cuts (M z) (d z)) :=
  nprod (nplus (bandLog_small hm).binary (fast_const 2)) (bandLog_small hd).binary

theorem stride_fast (hm : Fast M) (hd : Fast d) : Fast (fun z => stride (M z) (d z)) :=
  nplus (turns_fast hm) (nprod (cuts_fast hm hd) (fast_const 3))

theorem bandSize_fast (hm : Fast M) (hd : Fast d) : Fast (fun z => bandSize (M z) (d z)) :=
  nprod (bandCount_fast hm) (stride_fast hm hd)

theorem rem_fast {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun z => f z % g z) := TMDiv.nat_mod.comp (hf.pair hg)

theorem quot_fast {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun z => f z / g z) := TMDiv.nat_div.comp (hf.pair hg)

theorem diff_fast {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun z => f z - g z) := nat_sub.comp (hf.pair hg)

theorem code_fast (hm : Fast M) (hd : Fast d) (hr : Fast r) :
    Fast (fun z => code (M z) (d z) (r z)) :=
  TMDiv.nat_mod.comp (hr.pair (stride_fast hm hd))

theorem group_fast (hm : Fast M) (hd : Fast d) (hr : Fast r) :
    Fast (fun z => group (M z) (d z) (r z)) :=
  TMDiv.nat_div.comp (hr.pair (stride_fast hm hd))

theorem isTurn_fast (hm : Fast M) (hd : Fast d) (hr : Fast r) :
    Fast (fun z => isTurn (M z) (d z) (r z)) :=
  nat_lt.comp ((code_fast hm hd hr).pair (turns_fast hm))

theorem cell_fast (hm : Fast M) (hd : Fast d) (hr : Fast r) :
    Fast (fun z => cell (M z) (d z) (r z)) :=
  quot_fast (diff_fast (code_fast hm hd hr) (turns_fast hm)) (fast_const 3)

theorem phase_fast (hm : Fast M) (hd : Fast d) (hr : Fast r) :
    Fast (fun z => phase (M z) (d z) (r z)) :=
  rem_fast (diff_fast (code_fast hm hd hr) (turns_fast hm)) (fast_const 3)

theorem depth_fast (hm : Fast M) (hd : Fast d) (hr : Fast r) :
    Fast (fun z => depth (M z) (d z) (r z)) :=
  (isTurn_fast hm hd hr).branch (fast_const 0)
    (TMDiv.nat_mod.comp ((cell_fast hm hd hr).pair (bandLog_small hd).binary))

theorem arm_fast (hm : Fast M) (hd : Fast d) (hr : Fast r) :
    Fast (fun z => arm (M z) (d z) (r z)) :=
  TMDiv.nat_div.comp ((code_fast hm hd hr).pair (nprod (bandCount_fast hm) (bandCount_fast hm)))

theorem stage_fast (hm : Fast M) (hd : Fast d) (hr : Fast r) :
    Fast (fun z => stage (M z) (d z) (r z)) :=
  TMDiv.nat_mod.comp ((TMDiv.nat_div.comp ((code_fast hm hd hr).pair (bandCount_fast hm))).pair
    (bandCount_fast hm))

theorem digit_fast (hm : Fast M) (hd : Fast d) (hr : Fast r) :
    Fast (fun z => digit (M z) (d z) (r z)) :=
  TMDiv.nat_mod.comp ((code_fast hm hd hr).pair (bandCount_fast hm))

end
end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Numeric
section

/-! Dyadic cuts are evaluated with clipped exponents. Their running time
is polynomial in the written precision even for a binary segment index. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open SmallEraseTM (Printable printable_exact printable_pi err)
open Set

namespace Numeric

variable {α : Type} [Data α] {x y : α → ℝ} {n i j p : α → ℕ}

theorem exact_nat (hn : Fast n) : Exact (fun a => (n a:ℝ)) := by
  simpa using Exact.integer (EffectiveLibraryBinary.nat_cast.comp hn)

theorem small_min (hn : Fast n) (hp : Small p) : Small (fun a => min (n a) (p a)) := by
  obtain ⟨P,hP⟩ := hp.bound
  exact EffectiveLibraryArithmetic.decode
    (n:=fun a => min (n a) (p a))
    (EffectiveLibraryInteger.unsigned_iff.mpr (bandMin_fast hn hp.binary))
    P (fun a => (min_le_right _ _).trans (hP a))

theorem piecewise {P : α → Prop} [DecidablePred P] (h : Fast (fun a => decide (P a)))
    (hx : Printable x) (hy : Printable y) :
    Printable (fun a => if P a then x a else y a) := by
  intro p hp
  obtain ⟨u,hu,eu⟩ := hx hp
  obtain ⟨v,hv,ev⟩ := hy hp
  refine ⟨_,Exact.branch h hu hv,fun a => ?_⟩
  dsimp only
  split
  · exact eu a
  · exact ev a

theorem clipped {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 0) (n p : ℕ) :
    |x / (2:ℝ)^min n p - x / (2:ℝ)^n| ≤ err p := by
  rcases le_total n p with h | h
  · rw [min_eq_left h,sub_self,abs_zero,err]
    positivity
  rw [min_eq_right h,abs_of_nonpos (sub_nonpos.mpr ?_),neg_sub]
  · have hl : -(err p) ≤ x / (2:ℝ)^p := by
      rw [err,← one_div,← neg_div]
      exact div_le_div_of_nonneg_right hx.1 (by positivity)
    linarith [div_nonpos_of_nonpos_of_nonneg hx.2 (show (0:ℝ) ≤ 2^n by positivity)]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonpos_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) hx.2

theorem binary_cut (hx : Exact x) (hb : ∀ a, x a ∈ Icc (-1:ℝ) 0)
    (hn : Fast n) (hi : Fast i) :
    Printable (fun a => PhaseTaylorSchedule.cuts (x a) (n a) (i a)) := by
  let d := fun a => n a - (i a-1)
  have hd : Fast d := nat_sub.comp (hn.pair (nat_sub.comp (hi.pair (fast_const 1))))
  have hc : Printable (fun a => x a / 2^(d a)) := by
    intro p hp
    exact ⟨_,hx.div (Exact.two.pow (small_min hd hp)),fun a => clipped (hb a) (d a) (p a)⟩
  have he (a : α) : PhaseTaylorSchedule.cuts (x a) (n a) (i a) =
      if i a = 0 then 0 else x a / 2^(d a) := by
    unfold d
    cases i a <;> simp [PhaseTaylorSchedule.cuts]
  simp only [he]
  intro k hk
  exact piecewise (P:=fun a => i a = 0) (nat_eq.comp (hi.pair (fast_const 0)))
    (printable_exact Exact.zero) hc hk

theorem in_cut {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 0) (n i : ℕ) :
    PhaseTaylorSchedule.cuts t n i ∈ Icc (-1:ℝ) 0 := by
  cases i with
  | zero => norm_num [PhaseTaylorSchedule.cuts]
  | succ i =>
    rw [PhaseTaylorSchedule.cuts]
    refine ⟨(le_div_iff₀ (by positivity)).mpr ?_,div_nonpos_of_nonpos_of_nonneg ht.2 (by positivity)⟩
    have h := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n-i)
    linarith [ht.1]

theorem ratio {a b : ℕ} (h : a ≤ b) : (a:ℝ)/b ∈ Icc (0:ℝ) 1 := by
  refine ⟨by positivity,?_⟩
  by_cases hb : b = 0
  · simp [hb]
  · exact (div_le_one (by positivity : (0:ℝ) < b)).mpr (Nat.cast_le.mpr h)

theorem sine (hp : Fast p) (hj : Fast j) (hb : ∀ a, j a ≤ p a) :
    Printable (fun a => Real.sin (Transport.θ (p a) (j a)/2)) := by
  have hr (a : α) := ratio (hb a)
  have ht : Printable (fun a => Transport.θ (p a) (j a)) := by
    simp only [Transport.θ,mul_div_assoc]
    intro k hk
    exact Printable.mul printable_pi (printable_exact ((exact_nat hj).div (exact_nat hp))) (Small.const 2)
      (fun _ => by rw [abs_of_pos Real.pi_pos]; norm_num; exact Real.pi_le_four)
      (fun a => by rw [abs_of_nonneg (hr a).1]; norm_num; linarith [(hr a).2]) hk
  intro k hk
  refine Printable.sine (ht.divide Exact.two (fun _ => by norm_num)) ?_ hk
  intro a
  rw [Transport.θ,mul_div_assoc,abs_of_nonneg (by positivity)]
  have h := mul_le_mul_of_nonneg_left (hr a).2 Real.pi_pos.le
  linarith [Real.pi_le_four]

theorem node (hx : Printable x) (hy : Printable y) (hx' : ∀ a, x a ∈ Icc (-1:ℝ) 0)
    (hy' : ∀ a, y a ∈ Icc (-1:ℝ) 0) (hp : Fast p) (hj : Fast j) (hb : ∀ a, j a ≤ p a) :
    Printable (fun a => Transport.node (x a) (y a) (p a) (j a)) := by
  let f := fun a => Real.sin (Transport.θ (p a) (j a)/2)
  have hf : Printable f := by intro k hk; exact sine hp hj hb hk
  have he : ∀ a, |f a| ≤ 2^(0:ℕ) := fun _ => by
    rw [pow_zero]
    exact Real.abs_sin_le_one _
  have hv : Printable (fun a => f a^2) := by
    simp only [sq]
    intro k hk
    exact hf.mul hf (Small.const 0) he he hk
  have hu : Printable (fun a => (x a-y a)*f a^2) := by
    intro k hk
    refine Printable.mul (hx.sub hy) hv (Small.const 0) ?_ ?_ hk
    · intro a
      rw [pow_zero,abs_le]
      constructor <;> linarith [(hx' a).1,(hx' a).2,(hy' a).1,(hy' a).2]
    · intro a
      rw [pow_zero,abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (by simpa using he a)
  have h (a : α) : Transport.node (x a) (y a) (p a) (j a) =
      x a - (x a-y a)*f a^2 := by unfold Transport.node f; ring
  simp only [h]
  intro k hk
  exact hx.sub hu hk

end Numeric
end FourierSchur.CircuitPrinter

end
end

-- Interaction Layer General Fixed
section

/-! Padded cuts need only static keys and regular rectangles. In
particular they need not constitute a fresh canonical bisection on M.
Keep the actual pulse order while extending such a cut to extra sites. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open Finset QueryKey QueryCutLevel QuerySegmentsStatic QuerySegmentsTemplate QueryCutLevelRows
open PrefixCoordinates (Sites)
open InteractionLayerRoute (table table_nodup table_mem split_sum)
open InteractionLayerEvolve (sweepFrame sweep_fibers cutFrame cutWidth cut_bound cut_mixture
  sweep_start sweep_end phase_stable fiber prior clocks Mixture fiberFrame)
open InteractionLayerWire (hamiltonian field)
open ModeDecomposition (rotation)
variable {M d w : ℕ} {X : Type} {l : List Item}
  {rs : Layer (Sites M) d} {sizes : Finset ℕ}
  (p : ℕ) (e : Fin (2*M) ≃ Sites M)
  (hl : Level m rs) (hr : Regular Prod.fst rs ∧ QueryKey.Static rs)
  (hsize : ∀ j ∈ sizes, 0 < j) (hj : ∀ r ∈ rs, r.1.I.card ∈ sizes)
  (hw : w ≤ D) (τ : X → ℝ) (ht : ∀ x, |τ x| ≤ 1)
  (tag : X → Bits n) (u : X → QueryFlow.Sector (sector e rs w))

include hl hr hsize hw ht in
theorem fixed_hit {a : List Item} {g : Item} (hg : g ∈ table M sizes) (hn : g ∉ a) :
    let y (P : List Item) (x : X) :=
      sweepFrame p D (τ x) e rs m sizes (tag x) (QueryFlow.embed e _ (u x)) P
    Hit p (cutWidth n M d) D (table M sizes) g (y a) (y (a ++ [g])) := by
  intro y h f rest hp hr' x k
  have hs := hr.2
  have hj : ∀ q ∈ table M sizes, 0 < q.j := fun q hq => hsize _ (table_mem.mp hq).2.1
  dsimp only [y]
  rw [sweep_fibers,sweep_fibers,split_sum,split_sum]
  refine Mixture.ideal (s:=clocks (τ x)) (fun b => ?_) (Mixture.sum ?_)
  · cases b <;> simpa [clocks] using ht x
  intro z
  by_cases hh : ∃ v, fiber e rs m z v
  · obtain ⟨v,hv⟩ := hh
    have hz : ∀ i, QueryScan.len z i ≤ M := by
      rw [← show encode e rs m (v ∘ e) = z from hv]
      exact cut_bound e hl hs hr.1 v
    exact cut_mixture p (tag x) f rest hp hr' hj hz hl hs hr.1 (hj g hg) hn v (τ x) hw (u x) k
  · let _ : IsEmpty {v // fiber e rs m z v} := ⟨fun v => hh ⟨v.val,v.property⟩⟩
    refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => i.elim,?_,?_⟩ <;>
      simp [fiberFrame,PiLp.zero_apply]

include hl hr hsize hj hw ht

theorem fixed_arms (ho : l.Perm (table M sizes)) :
    let hd := ho.symm.nodup (table_nodup M sizes)
    let enc := realize p (cutWidth n M d) hd ho
    Runs D (tableJobs p (cutWidth n M d) hd)
      (fun x => enc (cutFrame p (clocks (τ x)) e rs m sizes (tag x) (QueryFlow.embed e _ (u x))))
      (fun x => enc (cutFrame p (clocks (τ x)) e rs m sizes (tag x)
        (QueryPrecision.evolution (hamiltonian rs) D (τ x) (QueryFlow.embed e _ (u x))))) := by
  intro hd enc
  have hs := hr.2
  let v (a : List Item) (x : X) :=
    sweepFrame p D (τ x) e rs m sizes (tag x) (QueryFlow.embed e _ (u x)) a
  have he : Runs D (tableJobs p (cutWidth n M d) hd)
      (fun x => enc (v [] x)) (fun x => enc (v l x)) := by
    refine table_run hd ho v ?_
    intro a g b h
    have hg : g ∈ table M sizes := ho.mem_iff.mp (by
      rw [← h]
      exact List.mem_append_right _ List.mem_cons_self)
    have hn : g ∉ a := by
      intro ha
      have ht' : (a ++ g :: b).Nodup := h.symm ▸ hd
      exact (List.nodup_append.mp ht').2.2 g ha g List.mem_cons_self rfl
    exact fixed_hit p e hl hr hsize hw τ ht tag u hg hn
  have hend (x : X) : v l x = v (table M sizes) x := by
    have hprior (z) : prior e rs m z l = prior e rs m z (table M sizes) := by
      ext i
      simp only [prior,ho.mem_iff]
    simp only [v,sweepFrame,hprior]
  simp_rw [hend] at he
  simp only [v,sweep_start,sweep_end _ _ _ e hl hs hr.1 hj] at he
  exact he

end FourierSchur.InteractionLayerNext.Slot

namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open PrefixCoordinates (Sites)
open InteractionLayerRoute (table)
open InteractionLayerEvolve (cutFrame cutWidth clocks)
open InteractionLayerShare (Positive collect sizes)
open QueryCutLevel QuerySegmentsTemplate QueryCutLevelRows
open InteractionLayerWire (hamiltonian field)
open ModeDecomposition (rotation)
variable {M d N R w : ℕ} {V : ℕ → Σ n, Circuit n} {X : Type}

variable {b : ℕ}
  (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t) (hd : 0 < d) (hD : d ≤ D)
  (hb : b ≤ Nat.clog 2 d)
  (e : X × Positive M → Fin (2*M) ≃ Sites M)
  {rs : X × Positive M → QueryKey.Layer (Sites M) d}
  (hl : ∀ i, Level m (rs i)) (hr : ∀ i, QuerySegmentsStatic.Regular Prod.fst (rs i) ∧ QueryKey.Static (rs i))
  (hj : ∀ i, ∀ r ∈ rs i, r.1.I.card ∈ sizes d b)
  (hw : w ≤ D) (τ : X × Positive M → ℝ) (ht : ∀ x, |τ x| ≤ 1)
  (tag : X × Positive M → Bits n)
  (u : ∀ i, QueryFlow.Sector (sector (e i) (rs i) w)) (a : X → ℂ)
include hi hg hd hD hb hl hr hj hw ht

theorem depth_fixed :
    let ho := ordered_perm M (widthsAt_perm hd hb)
    let enc := realize (bits N) (cutWidth n M d)
      (orderedNodup M (widthsAt_valid hd hb).1) ho
    delivered V lib N M d D G R (M*N^t) δ (depthGrid V t N D M d b (cutWidth n M d)).2
      (collect a fun i => enc (cutFrame (bits N) (clocks (τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryFlow.embed (e i) _ (u i))))
      (collect a fun i => enc (cutFrame (bits N) (clocks (τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryPrecision.evolution (hamiltonian (rs i)) D (τ i)
          (QueryFlow.embed (e i) _ (u i))))) := by
  intro ho enc
  refine padded_shared_error hi (Nat.mul_le_mul_left M hg) hd hD
    (InteractionLayerShare.sizes_card d b) (InteractionLayerShare.sizes_bound d b)
    (orderedNodup M (widthsAt_valid hd hb).1) ho ?_ (shift_room M _ _) a
  apply Runs.pointwise
  intro i
  exact fixed_arms (bits N) (e i) (hl i) (hr i) (fun j h => (InteractionLayerShare.sizes_bound d b j h).1)
    (hj i) hw (fun _ : Unit => τ i) (fun _ => ht i) (fun _ => tag i) (fun _ => u i) ho

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Retained Registers Receipt
section

/-! Exact ordered receipts for a single circuit and its inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model QueryPhysical InteractionLayerNext
open InteractionLayerLedger (Guard)
open InteractionLayerVoucher (book)
open InteractionLayerGeneral (Legal)
open InteractionLayerPrice (Paid)
variable {V : ℕ → Σ n, Circuit n} {lib : Library} {X : Type}
  {N M d D G R n k b : ℕ} {δ ε H : ℝ} {x y : X → Space n}

def Receipt (V : ℕ → Σ n, Circuit n) (lib : Library) (N M d D G : ℕ)
    (δ : ℝ) (x y : X → Space n) (b : ℕ) (ε : ℝ) : Prop :=
  ∃ m, ∃ hn : n ≤ m, m ≤ n+b ∧
  ∃ c : Circuit m, ∃ k ≤ b, ∃ ks : List ℕ, ks.length ≤ ks.sum ∧ ks.sum ≤ 4*b ∧
    (∀ K ∈ ks, 0 < K ∧ K ≤ M ∧ (K:ℝ)/D ≤ (M:ℝ)/d) ∧
    Billed (Extended (Guard (Legal V lib N M d D G δ))) c k ks ∧
    Billed (Extended (Guard (Legal V lib N M d D G δ))) (dagger c) k ks.reverse ∧
    ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hn (y i)‖ ≤ ε ∧
      ‖run (dagger c) (ReachPad hn (y i)) - ReachPad hn (x i)‖ ≤ ε

theorem receipt (hi : Installed V lib N M D G R δ) (hd : 0 < d) (hD : d ≤ D)
    (hp : Paid (Guard (book V N M d D G)) x y b b H ε) :
    Receipt V lib N M d D G δ x y b ε := by
  obtain ⟨m,hn,_,hb,_,c,g,hg,l,hl,_,hc,he⟩ := hp
  obtain ⟨ks,hk,hs,hℓ,hr⟩ := charge hi hd hD hc
  have ht := (Nat.le_mul_of_pos_right ks.sum (hi.charge_positive hd hD)).trans
    (hs.trans (Nat.mul_le_mul_left 4 hl))
  refine ⟨m,hn,hb,c,g,hg,ks,hℓ,ht,hr,hk,hk.dagger,fun i => ⟨he i,?_⟩⟩
  rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact he i

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Meter
section

/-! Saturate all charges and errors uniformly in the bit precision.
The term from control length is polynomial even for exponentially many
distinct inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model QueryPhysical InteractionLayerNext
open InteractionLayerLedger (priceBound cycles steps err wide_price wide_precision)
open InteractionLayerLedger.Comb (Band band_price)
open InteractionLayerPanel (control_price)
open InteractionLayerGeneral (target multiplier enough)
open InteractionLayerShare (layerFee)
open QueryPulseThreshold (threshold)
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
  {N M d D G R L r t a : ℕ} {δ : ℝ}

abbrev credit (M L r t a : ℕ) := 22*a*priceBound M L r (4*t+51) (1+4)

theorem meters (hl : threshold target 1 r ≤ L)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (ht : 2 ≤ t) (hG : G ≤ L^t) (a : ℕ) :
    L^6 * (cycles L r (1+4) * (a * (22 * fee M d (M * L^(4*t+44)) G))) ≤
        credit M L r t a ∧
    L^6 * (cycles L r (1+4) * (a * (work M d * G))) ≤ credit M L r t a := by
  have hL := (QueryPulseThreshold.base hl).1
  have hg := hG.trans (Nat.pow_le_pow_right (by omega : 0 < L) (by omega : t ≤ 4*t+51))
  have hbnd := band_price (A:=(1:ℝ)+4) hl hm hd
  have hg' := wide_price (A:=(1:ℝ)+4) hl hm (by omega) hg (control_price hl hM hm t) hbnd
  have hfee : L^6 * (cycles L r (1+4) * (a * (22 * fee M d (M * L^(4*t+44)) G))) ≤
      credit M L r t a := by
    refine le_trans ?_ (Nat.mul_le_mul_left (22*a) hg')
    apply le_of_eq
    unfold fee work layerFee cycles steps
    ring
  have hv : work M d * G ≤ 22 * fee M d (M * L^(4*t+44)) G := by
    unfold fee
    omega
  exact ⟨hfee,le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ hv))) hfee⟩

theorem precision (hl : threshold target 1 r ≤ L) (hn : multiplier r * L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) (hD : 0 < D)
    (hz : 0 ≤ δ) (hδ : δ ≤ Real.exp (-QueryPulseThreshold.callExponent target 1 10 * N))
    (ha : a ≤ L^t) (ht : 2*Nat.factorial (t+1) ≤ L) :
    ((L^6:ℕ):ℝ) * (((cycles L r (1+4):ℕ):ℝ) * (a * loss (slotBits N) D M d δ)
      + err L (1+4)) ≤ Real.exp (-((4:ℝ))*L) := by
  obtain ⟨hp,hδ'⟩ := enough hn hδ
  have hbnd := band_price (A:=(1:ℝ)+4) hl hm hd
  have ht' := wide_precision (A:=(1:ℝ)+4) hl hm hd hD hbnd hδ'
  have hr := InteractionLayerGeneral.rounded hp M d D
  have htol := QueryPulse.segment_tolerance (QueryPulseThreshold.base hl).1 ha ht 4
  let x := ((L^6:ℕ):ℝ)
  let y := (cycles L r (1+4):ℝ)
  let u := err L (1+4)
  let z := loss (slotBits N) D M d δ
  have total : x * u + x * y * z ≤ Real.exp (-(1+4)*L) := by
    refine le_trans ?_ ht'
    have hh := mul_le_mul_of_nonneg_left (add_le_add (le_refl δ) hr)
      (show 0 ≤ x*y*(work M d:ℝ) from by unfold x y; positivity)
    have eq : x*y*z = x*y*(work M d:ℝ)*(δ+roundoff (slotBits N) M d D) := by
      unfold z loss
      ring
    rw [eq]
    simpa only [x,u,y,err,work,Nat.cast_mul,cycles,steps,mul_assoc] using
      add_le_add (le_refl (x*u)) hh
  have hu : 0 ≤ x * u := by unfold x u err; positivity
  have hv : 0 ≤ x * y * z := by unfold x y z loss roundoff; positivity
  rw [add_comm (4:ℝ)] at htol
  refine le_trans ?_ htol
  change x * (y * (a*z) + u) ≤ _
  have aux := mul_le_mul_of_nonneg_left total (Nat.cast_nonneg (α:=ℝ) a)
  have hu' := mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) hu
  linarith only [aux,total,hu',hv]

end FourierSchur.RetainedRegisters

end
end

-- Interaction Layer General Select
section

/-! A circuit for each real deformation, selected before the underlying
implementation of the installed calls is specified. For rational
deformations the selector has binary-computable wire count. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model QueryPhysical InteractionLayerNext
open InteractionLayerVoucher (reprice fit fit_exact room_fast)
open SmallUniform (widen_length)
open EffectiveLibraryBits (Fast)
open scoped Classical

def budget (r t : ℕ) := power r t + 2*t + 1

def Result (V : ℕ → Σ n, Circuit n) (lib : Library) (N M d w D L R e : ℕ)
    (A h : ℝ) (v : Σ n, Circuit n) : Prop :=
  let B := M*L^e
  let ε := Real.exp (-A*L)
  (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(L:ℝ)^e) v l) ∧
    v.2.length ≤ B*(1+R) ∧
    ∀ hd : 1 ≤ d, Acts v M d w hd (Real.exp (-Real.pi*h)) ε ∧
      AppendPort.Change M d w hd (Real.exp (-Real.pi*h)) (B*(1+R):ℕ) ε

variable {V : ℕ → Σ n, Circuit n} {v : Σ n, Circuit n} {lib : Library}
  {L M d w D r t N e G R : ℕ} {A C h δ : ℝ}

theorem Witness.result (hv : Witness V A C r t L M d w D h v)
    (hx : Input C r L M d w D h) (hl : max 4 (factor A C r) ≤ L) (ht : 2 ≤ t)
    (hg : G ≤ device A C r L ^ t) (hi : Installed V lib (device A C r L) M D G R δ) :
    Result V lib (device A C r L) M d w D L R (budget r t) A h v := by
  obtain ⟨hw,⟨k,hk,ks,hks,hc⟩,ha⟩ := hv
  have hp : 3 ≤ power r t := by
    have := (stage_ge r (2*t)).1
    unfold power
    omega
  obtain ⟨hL,hf⟩ := max_le_iff.mp hl
  obtain ⟨hw',hk',hh⟩ := reprice (D:=D) hp (by omega : 2 ≤ 2*t) hL (cost_device hf hg) hk hks
  obtain ⟨⟨l,hl⟩,hcost⟩ := hi.outer_trace hx.alphabet hx.letters hc (hw.trans hw') hk' hh
  have tr : Trace V lib (device A C r L) M d D (M*L^budget r t)
    (max 1 ((M:ℝ)/D)*(L:ℝ)^budget r t) v l := hl
  exact ⟨⟨l,tr⟩,hcost,fun hd => ⟨ha hd,(billed_change tr hi hx.letters (ha hd)).2⟩⟩

theorem Result.fit (hv : Result V lib N M d w D L R e A h v)
    (hD : d ≤ D) (hi : Installed V lib N M D G R δ) :
    Result V lib N M d w D L R e A h ⟨M*L^e,fit v (M*L^e)⟩ := by
  obtain ⟨⟨l,tr⟩,hl,ha⟩ := hv
  have hw : v.1 ≤ M*L^e := tr.1
  rw [(fit_exact v hw).1]
  have hp := tr.pad hw le_rfl
  refine ⟨⟨l,hp⟩,?_,?_⟩
  · dsimp only
    rw [widen_length]
    exact hl
  intro hd
  have hx := (ha hd).1.pad hw
  exact ⟨hx,(billed_change hp hi hD hx).2⟩

def pick (V : ℕ → Σ n, Circuit n) (A C : ℝ) (r t L M d w D : ℕ) (h : ℝ) :
    Σ n, Circuit n :=
  if h' : ∃ v, Witness V A C r t L M d w D h v then Classical.choose h' else ⟨0,[]⟩

def gate (V : ℕ → Σ n, Circuit n) (A C : ℝ) (r t L M d w D : ℕ) (h : ℝ) :
    Σ n, Circuit n :=
  ⟨M*L^budget r t,fit (pick V A C r t L M d w D h) (M*L^budget r t)⟩

theorem real_layer (V : ℕ → Σ n, Circuit n) (A C : ℝ) (r : ℕ) (ht : 2 ≤ t) :
    ∃ L₀ : ℕ, max 4 (factor A C r) ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ (M d w D : ℕ) (h : ℝ), Input C r L M d w D h →
    ∀ lib G R δ, G ≤ device A C r L ^ t → Installed V lib (device A C r L) M D G R δ →
    Result V lib (device A C r L) M d w D L R (budget r t) A h
      (gate V A C r t L M d w D h) := by
  obtain ⟨L₀,h₀,hs⟩ := points V A C r ht
  refine ⟨L₀,h₀,?_⟩
  intro L hl M d w D h hx lib G R δ hg hi
  have hh := hs L hl M d w D h hx lib G R δ hg hi
  have hv : Witness V A C r t L M d w D h (pick V A C r t L M d w D h) := by
    rw [pick,dif_pos hh]
    exact Classical.choose_spec hh
  exact (hv.result hx (h₀.trans hl) ht hg hi).fit hx.letters hi

def family (V : ℕ → Σ n, Circuit n) (A C : ℝ) (r t q : ℕ) : Σ n, Circuit n :=
  gate V A C r t (reqN q) (reqM q) (reqd q) (reqw q) (reqD q) (-((reqa q:ℝ)/reqb q))

def Layer (V T : ℕ → Σ n, Circuit n) (A C : ℝ) (r t L₀ e : ℕ) : Prop :=
  ∀ L ≥ L₀, ∀ M d w D a b : ℕ,
    let h := -((a:ℝ)/b)
    Input C r L M d w D h → 0 < b →
    ∀ lib G R δ, G ≤ device A C r L ^ t → Installed V lib (device A C r L) M D G R δ →
    Result V lib (device A C r L) M d w D L R e A h (T (request L M d w D a b))

theorem layer (V : ℕ → Σ n, Circuit n) (A C : ℝ) (r : ℕ) (ht : 2 ≤ t) :
    ∃ (L₀ e : ℕ) (T : ℕ → Σ n, Circuit n),
    Fast (fun q => (T q).1) ∧ (∀ q, (T q).1 = reqM q * reqN q ^ e) ∧
    Layer V T A C r t L₀ e := by
  obtain ⟨L₀,_,hs⟩ := real_layer V A C r ht
  refine ⟨L₀,budget r t,family V A C r t,room_fast _,fun _ => rfl,?_⟩
  intro L hl M d w D a b h hx _ lib G R δ hg hi
  simp only [family,reqN_request,reqM_request,reqd_request,reqw_request,reqD_request,
    reqa_request,reqb_request]
  exact hs L hl M d w D h hx lib G R δ hg hi

end FourierSchur.InteractionLayerGeneral

end
end

-- Circuit Printer Transport
section

/-! Error accumulation along a state trajectory for the literal list
of physical gates. Each visit uses the full padded norm. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open SmallUniform (widen_run)

variable {n w r : ℕ} {v : Σ n, Circuit n} {f : Family}
    {x y : Space n} {ε : ℝ}

def step (v : Σ n, Circuit n) (x y : Space n) (ε : ℝ) : Prop :=
  ∃ h : n ≤ v.1, ‖run v.2 (ReachPad h x) - ReachPad h y‖ ≤ ε

theorem step_entry (hv : v.1 ≤ w+1) (h : n ≤ w+1) (hs : step v x y ε) :
    ‖run (entry w v) (ReachPad h x) - ReachPad h y‖ ≤ ε := by
  obtain ⟨ha,hr⟩ := hs
  rw [entry,Model.run_append,Slot.stamp_run,reserve_eq v hv,
    ← ReachPad_comp ha hv,← ReachPad_comp ha hv,widen_run,← map_sub,LinearIsometry.norm_map]
  exact hr

theorem stream_step (x : ℕ → Space n) (h : n ≤ w+1)
    (hs : ∀ i < r, (f i).1 ≤ w+1 ∧ step (f i) (x i) (x (i+1)) ε) :
    ‖run (n:=w+1) (stream w r f).2 (ReachPad h (x 0)) - ReachPad h (x r)‖ ≤ r*ε := by
  induction r with
  | zero =>
    rw [stream_zero,Nat.cast_zero,zero_mul]
    change ‖ReachPad h (x 0) - ReachPad h (x 0)‖ ≤ 0
    rw [sub_self,norm_zero]
  | succ r ih =>
    obtain ⟨hv,ha⟩ := hs r (Nat.lt_succ_self r)
    rw [stream_succ]
    erw [Model.run_append,Nat.cast_succ,add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (run (entry w (f r)) (ReachPad h (x r))) _).trans
      (add_le_add ?_ (step_entry hv h ha))
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))

end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Lane Layout
section

/-! A selected control is part of the active circuit, between the
payload and the length. The remaining control word is left alone.
All addresses are literal binary operations on request fields. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model Control ShuffleLift InteractionLayerNext
open NandCompiler (ket join zeros clean_ket)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow uniform_place binary_k)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open scoped Classical
variable {a b i m n t : ℕ}

def index (a b i m j : ℕ) :=
  if i < a ∧ b < m then
    if j < b then a+j else if j = b then i else a+(j-1)
  else a+j

def rest (a b i m j : ℕ) := if i < a ∧ b < m ∧ j = i then a+m-1 else j

theorem index_lt (a b i : ℕ) (j : Fin m) : index a b i m j.val < a+m := by
  unfold index
  split_ifs <;> omega

theorem rest_lt (b i m : ℕ) (j : Fin a) : rest a b i m j.val < a+m := by
  unfold rest
  split <;> omega

def loc (a b i m : ℕ) : Fin m ⊕ Fin a → Fin (a+m) :=
  Sum.elim (fun j => ⟨_,index_lt a b i j⟩) (fun j => ⟨_,rest_lt b i m j⟩)

theorem loc_injective (a b i m : ℕ) : Function.Injective (loc a b i m) := by
  intro x y h
  have he := congrArg Fin.val h
  cases x <;> cases y <;> simp only [loc,Sum.elim_inl,Sum.elim_inr,index,rest] at he
  · apply congrArg Sum.inl
    apply Fin.ext
    split_ifs at he <;> omega
  · split_ifs at he <;> omega
  · split_ifs at he <;> omega
  · apply congrArg Sum.inr
    apply Fin.ext
    split_ifs at he <;> omega

def wiring (a b i m : ℕ) : Layout (a+m) m a :=
  Equiv.ofBijective (loc a b i m) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨loc_injective _ _ _ _,by simp [Nat.add_comm]⟩)

theorem wiring_active (a b i : ℕ) (j : Fin m) :
    (wiring a b i m (.inl j)).val = index a b i m j.val := rfl
theorem wiring_idle (b i m : ℕ) (j : Fin a) :
    (wiring a b i m (.inr j)).val = rest a b i m j.val := rfl

def attach (a b i : ℕ) (c : Σ m, Circuit m) : Σ m, Circuit m :=
  ⟨a+c.1,place (wiring a b i c.1) c.2⟩

theorem index_fast {A B I N : ℕ → ℕ} (ha : Fast A) (hb : Fast B) (hi : Fast I) (hn : Fast N) :
    Fast (fun z : ℕ × ℕ => index (A z.1) (B z.1) (I z.1) (N z.1) z.2) := by
  have f := fast_id (α:=ℕ × ℕ)
  have hA := ha.comp f.fst
  have hB := hb.comp f.fst
  have hI := hi.comp f.fst
  have hN := hn.comp f.fst
  have h := nplus hA f.snd
  have x := nplus hA (nat_sub.comp (f.snd.pair (fast_const 1)))
  simp only [index,ite_and]
  exact A2TM.choose (p:=fun z : ℕ × ℕ => I z.1 < A z.1) (nat_lt.comp (hI.pair hA))
    (A2TM.choose (p:=fun z : ℕ × ℕ => B z.1 < N z.1) (nat_lt.comp (hB.pair hN))
      (A2TM.choose (p:=fun z : ℕ × ℕ => z.2 < B z.1) (nat_lt.comp (f.snd.pair hB)) h
        (A2TM.choose (p:=fun z : ℕ × ℕ => z.2 = B z.1) (nat_eq.comp (f.snd.pair hB)) hI x)) h) h

theorem attach_printed {A B I : ℕ → ℕ} {U : Family}
    (ha : Fast A) (hb : Fast B) (hi : Fast I) (hu : Printed U) :
    Printed (fun q => attach (A q) (B q) (I q) (U q)) := by
  let C : ∀ q, Circuit (U q).1 := fun q => (U q).2
  have hw := nplus ha hu.1
  have hk := binary_k C
  have hv := (TMPlaceCore.fast_unsigned.comp hw).apply (u:=Prod.fst) hk
  have hp := uniform_place (C:=C) (w:=fun q => (U q).1) (u:=fun q => A q+(U q).1) (a:=A) hu.2.1
    (fun q => wiring (A q) (B q) (I q) (U q).1) id
    (fun q => index (A q) (B q) (I q) (U q).1) (index_fast ha hb hi hu.1)
    (fun q j => wiring_active (A q) (B q) (I q) j) hv hk
  exact ⟨hw,hp,TMAdjoint.uniform_dagger hp⟩

theorem attach_trace {U : Σ n, Circuit n} {V : Family} {lib : QueryPhysical.Library}
    {N M d D B : ℕ} {H : ℝ} {l : List ℕ} (h : Trace V lib N M d D B H U l) (a b i : ℕ) :
    Trace V lib N M d D (a+B) H (attach a b i U) l :=
  (h.mono (Nat.le_add_left _ _) le_rfl).place (wiring _ _ _ _) (Nat.add_le_add_left h.1 _)

end FourierSchur.CircuitPrinter.Planes

end
end

-- Circuit Printer Script
section

/-! Coordinates of every elementary forward, conjugate and inverse
request in the chronological phase program. No list of angles or
selectors is part of the binary input. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open PhaseLogCalls (Query series script segment pair)
open PhaseTaylorSchedule (cuts)

def indexI (p r : ℕ) := r/2/(p-1)
def indexJ (p r : ℕ) := r/2%(p-1)
def adjoint (r : ℕ) := decide (r%2 = 1)
def barred (j r : ℕ) := !decide (j%2 = r%2)

def angle (t : ℕ → ℝ) (m p i j : ℕ) :=
  if i = m then t m else Transport.node (t i) (t (i+1)) p (j+1)

def queryAt (t : ℕ → ℝ) (m p r : ℕ) : Query :=
  let i := indexI p r
  let j := indexJ p r
  ⟨angle t m p i j,barred j r,adjoint r⟩

theorem indexI_fast {p r : ℕ → ℕ} (hp : Fast p) (hr : Fast r) :
    Fast (fun z => indexI (p z) (r z)) :=
  TMDiv.nat_div.comp ((TMDiv.nat_div.comp (hr.pair (fast_const 2))).pair
    (nat_sub.comp (hp.pair (fast_const 1))))

theorem indexJ_fast {p r : ℕ → ℕ} (hp : Fast p) (hr : Fast r) :
    Fast (fun z => indexJ (p z) (r z)) :=
  TMDiv.nat_mod.comp ((TMDiv.nat_div.comp (hr.pair (fast_const 2))).pair
    (nat_sub.comp (hp.pair (fast_const 1))))

theorem adjoint_fast {r : ℕ → ℕ} (hr : Fast r) :
    Fast (fun z => adjoint (r z)) :=
  nat_eq.comp ((TMDiv.nat_mod.comp (hr.pair (fast_const 2))).pair (fast_const 1))

theorem barred_fast {j r : ℕ → ℕ} (hj : Fast j) (hr : Fast r) :
    Fast (fun z => barred (j z) (r z)) :=
  (nat_eq.comp ((TMDiv.nat_mod.comp (hj.pair (fast_const 2))).pair
    (TMDiv.nat_mod.comp (hr.pair (fast_const 2))))).not

theorem coordinate (i : ℕ) {p j b : ℕ} (hj : j < p-1) (hb : b < 2) :
    let r := i*((p-1)*2)+j*2+b
    indexI p r = i ∧ indexJ p r = j ∧ r%2 = b := by
  intro r
  have hr : r = b + 2*(j+(p-1)*i) := by unfold r; ring
  have hd : r/2 = j+(p-1)*i := by
    rw [hr,Nat.add_mul_div_left _ _ (by decide : 0 < 2),Nat.div_eq_of_lt hb,Nat.zero_add]
  rw [indexI,indexJ,hd,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hj),
    Nat.div_eq_of_lt hj,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj,
    hr,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
  exact ⟨rfl,rfl,rfl⟩

theorem pair_query (t : ℕ → ℝ) {p m i j : ℕ} (hi : i < m) (hj : j < p-1) :
    let r := i*((p-1)*2)+j*2
    [queryAt t m p r,queryAt t m p (r+1)] =
      pair j (Transport.node (t i) (t (i+1)) p (j+1)) := by
  intro r
  obtain ⟨ha,hb,hc⟩ := coordinate i hj (by decide : 0 < 2)
  obtain ⟨hd,he,hf⟩ := coordinate i hj (by decide : 1 < 2)
  change indexI p r = i at ha
  change indexJ p r = j at hb
  change r%2 = 0 at hc
  change indexI p (r+1) = i at hd
  change indexJ p (r+1) = j at he
  change (r+1)%2 = 1 at hf
  simp only [queryAt,ha,hb,hd,he,angle,if_neg hi.ne,adjoint,barred,hc,hf,pair,Nat.even_iff]
  rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with h | h <;> simp [h]

theorem series_query (t : ℕ → ℝ) (p m : ℕ) {i : ℕ} (hi : i ≤ m) :
    (List.range (i*((p-1)*2))).map (queryAt t m p) =
      series (fun a => segment (t a) (t (a+1)) p) i := by
  induction i with
  | zero => simp [series]
  | succ i ih =>
    let base := series (fun a => segment (t a) (t (a+1)) p) i
    have step (j : ℕ) (hj : j ≤ p-1) :
        (List.range (i*((p-1)*2)+j*2)).map (queryAt t m p) =
          base ++ series (fun b => pair b (Transport.node (t i) (t (i+1)) p (b+1))) j := by
      induction j with
      | zero => simpa [series,base] using ih (Nat.le_of_succ_le hi)
      | succ j hj' =>
        rw [Nat.succ_mul,← Nat.add_assoc,List.range_succ,List.range_succ,
          List.map_append,List.map_append,List.map_singleton,List.map_singleton,
          hj' (Nat.le_of_succ_le hj),List.append_assoc,List.singleton_append,
          pair_query t hi hj,series,List.append_assoc]
    rw [Nat.succ_mul,series]
    exact step (p-1) le_rfl

theorem script_query (t : ℕ → ℝ) (m : ℕ) {p : ℕ} (hp : 0 < p-1) :
    (List.range (m*((p-1)*2)+1)).map (queryAt t m p) = script t m p := by
  rw [List.range_succ,List.map_append,series_query _ _ _ le_rfl,List.map_singleton,script]
  have ⟨hi,hj,hr⟩ := coordinate m hp (by decide : 0 < 2)
  simp only [Nat.zero_mul,Nat.add_zero] at hi hj hr
  simp [queryAt,hi,hj,angle,barred,adjoint,hr]

def visitCount (N : ℕ) := (nLevel N+1)*((pLevel N-1)*2)+1

theorem visitCount_fast {N : ℕ → ℕ} (hn : Fast N) :
    Fast (fun z => visitCount (N z)) :=
  nplus (nprod (nplus (nLevel_fast hn) (fast_const 1))
    (nprod (nat_sub.comp ((pLevel_fast hn).pair (fast_const 1))) (fast_const 2))) (fast_const 1)

theorem visitCount_bound {N : ℕ} (hn : phaseCeiling ≤ N) : visitCount N ≤ N^3 :=
  (phaseList_count N 0).symm.trans_le (phaseList_bound hn 0)

theorem visits_exact {N : ℕ} (hn : 0 < N) (h : ℝ) :
    (List.range (visitCount N)).map
      (queryAt (PhaseTaylorSchedule.cuts h (nLevel N)) (nLevel N+1) (pLevel N)) = phaseList N h :=
  script_query (p:=pLevel N) _ _ (by unfold pLevel; rw [Nat.add_sub_cancel]; positivity)

end FourierSchur.CircuitPrinter

end
end

-- Interaction Layer General Prefix
section

/-! Prefix induction for the actual phase program. The switch for the
current query acts on the full prefix, including its vacuum amplitude.
The height restriction and unit norm hold before every forward use. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open CircuitPrinter (phaseList phaseList_inside phaseList_retained nLevel pLevel)
open InteractionLayerShare (Positive FullFamily weight)
open InteractionLayerLedger (Admissible wave before reflect output output_cons output_nil
  action action_norm wave_norm before_norm)
open QuerySegmentsFlags (scaled)
open InteractionLayerLength (UnitInput part part_width)
open PhaseLogCalls (Query Inside)
open scoped Classical

variable {M d w D N r j : ℕ} {h : ℝ} {X : Type} [Nonempty (Fin d)]

theorem output_step (l : List Query) (q : Query) (x : FullFamily M d X) :
    output (l ++ [q]) x = action q (output l x) := by
  induction l generalizing x with
  | nil => rw [List.nil_append,output_cons,output_nil,output_nil]
  | cons z l ih => rw [List.cons_append,output_cons,output_cons,ih]

theorem available (hd : 2 ≤ d) (hh : -1 ≤ h ∧ h ≤ 0 ∧ D*|h| ≤ (N:ℝ)^r)
    (l : List Query) (hl : Inside (-1) l)
    (x : FullFamily M d X) (a : X → ℂ) (hr : Admissible h w l x)
    (hx : ∀ i, ‖wave (by omega : 1 ≤ d) a x i‖ ≤ 1)
    (q : Query) (hq : (l.map (PhaseLogRetained.scale (-h)))[j]? = some q) :
    let y := before q (output ((l.map (PhaseLogRetained.scale (-h))).take j) x)
    (-1 ≤ q.parameter ∧ q.parameter ≤ 0 ∧ D*|q.parameter| ≤ (N:ℝ)^r) ∧
    (∀ k i, QueryNarrow.Supported w (y k i)) ∧
    (∀ i, ‖wave (by omega : 1 ≤ d) (reflect q.conjugate a) y i‖ ≤ 1) := by
  induction l generalizing j x with
  | nil => simp at hq
  | cons z l ih =>
    have hz : -1 ≤ (PhaseLogRetained.scale (-h) z).parameter ∧
        (PhaseLogRetained.scale (-h) z).parameter ≤ 0 ∧
        D*|(PhaseLogRetained.scale (-h) z).parameter| ≤ (N:ℝ)^r :=
      scaled (h:=fun _ : Unit => h) (fun _ => hh) (hl z List.mem_cons_self) ()
    cases j with
    | zero =>
      simp only [List.map_cons,List.getElem?_cons_zero,Option.some.injEq] at hq
      subst q
      simp only [List.take_zero,output_nil]
      refine ⟨hz,?_,fun i => (before_norm hd _ hz.2.1 x a i).trans (hx i)⟩
      intro k i
      have hr' := hr k
      rw [QuerySegmentsFlags.Ready] at hr'
      exact hr'.1 i ()
    | succ j =>
      rw [List.map_cons,List.getElem?_cons_succ] at hq
      simp only [List.map_cons,List.take_succ_cons,output_cons]
      refine ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) _ ?_
        (fun i => (wave_norm hd a (action_norm _ hz.2.1 x) i).trans (hx i)) hq
      intro k
      have hr' := hr k
      rw [QuerySegmentsFlags.Ready] at hr'
      exact hr'.2

theorem current (hd : 2 ≤ d) (hh : -1 ≤ h ∧ h ≤ 0 ∧ D*|h| ≤ (N:ℝ)^r)
    (q : Query) (hq : (phaseList N h)[j]? = some q) :
    let x : FullFamily M d (UnitInput M d w) := InteractionLayerLedger.data
    let y := before q (output ((phaseList N h).take j) x)
    (-1 ≤ q.parameter ∧ q.parameter ≤ 0 ∧ D*|q.parameter| ≤ (N:ℝ)^r) ∧
    (∀ k i, QueryNarrow.Supported w (y k i)) ∧
    (∀ i, ‖wave (by omega : 1 ≤ d) (reflect q.conjugate weight) y i‖ ≤ 1) := by
  let x : FullFamily M d (UnitInput M d w) := InteractionLayerLedger.data
  have hr : Admissible h w (phaseList N (-1)) x := by
    intro k
    exact QueryNarrow.all_queries (fun _ => h) (fun _ => ⟨hh.1,hh.2.1⟩)
      (nLevel N) (pLevel N) (part k.val) (part_width k.val)
  have hx : ∀ i, ‖wave (by omega : 1 ≤ d) weight x i‖ ≤ 1 := by
    rw [wave,show x = InteractionLayerLedger.data from rfl,InteractionLayerLedger.data_starts]
    exact fun i => (InteractionLayerShare.normalized hd i).le
  rw [phaseList_retained N h] at hq ⊢
  exact available hd hh _ (phaseList_inside N (by norm_num : (-1:ℝ) ≤ 0)) x weight hr hx q hq

end FourierSchur.InteractionLayerGeneral

end
end

-- Circuit Printer Sweep
section

/-! The three inner binary counters run in the order of the aligned
product formula. Each call retains its original external request. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerLedger.Comb (Band enumerate)

open QueryPhysical

def ticks (N : ℕ) := InteractionLayerLedger.cycles N 10 (1+4)
def placeKey (q i j : ℕ) := Nat.pair (Nat.pair q i) j

theorem ticks_fast {N : ℕ → ℕ} (h : Fast N) : Fast (fun q => ticks (N q)) :=
  npow h (QueryPulseThreshold.pulseDegree (1+4+6) 1 10)

theorem placeKey_fast {q i j : ℕ → ℕ} (hq : Fast q) (hi : Fast i) (hj : Fast j) :
    Fast (fun z => placeKey (q z) (i z) (j z)) := pair_nat (pair_nat hq hi) hj

def slab (U : Family) (w rows cycles bands q : ℕ) :=
  stream w rows fun r => stream w cycles fun c =>
    stream w bands fun b => U (Nat.pair (Nat.pair (Nat.pair q r) c) b)

def requestOf (z : ℕ) := z.unpair.1.unpair.1

theorem requestOf_fast : Fast requestOf := TMPair.unpair.fst.comp TMPair.unpair.fst

def body (U : Family) (s : ℕ) (z : ℕ) :=
  let q := requestOf z
  slab U (reqM q * reqN q ^ s) (reqN q ^ 6) (ticks (reqN q))
    (bandSize (reqM q) (reqd q)) z

theorem body_eq (U : Family) (s q i j : ℕ) :
    body U s (placeKey q i j) =
      slab U (reqM q * reqN q ^ s) (reqN q ^ 6) (ticks (reqN q))
        (bandSize (reqM q) (reqd q)) (placeKey q i j) := by
  simp only [body,requestOf,placeKey,Nat.unpair_pair]

theorem body_printed {U : Family} (hu : Printed U) (s : ℕ) :
    Printed (body U s) := by
  let w := fun z => reqM (requestOf z) * reqN (requestOf z) ^ s
  let r := fun z => reqN (requestOf z) ^ 6
  let c := fun z => ticks (reqN (requestOf z))
  let b := fun z => bandSize (reqM (requestOf z)) (reqd (requestOf z))
  have hm := reqM_fast.comp requestOf_fast
  have hn := reqN_fast.comp requestOf_fast
  have hw : Fast w := nprod hm (npow hn s)
  have hr : Fast r := npow hn 6
  have hc : Fast c := ticks_fast hn
  have hb : Fast b := bandSize_fast hm (reqd_fast.comp requestOf_fast)
  let f := loop (fun z => w (requestOf z)) (fun z => b (requestOf z)) U
  have hf : Printed f := loop_printed (hw.comp requestOf_fast) (hb.comp requestOf_fast) hu
  let g := loop (fun z => w z.unpair.1) (fun z => c z.unpair.1) f
  have hg : Printed g :=
    loop_printed (hw.comp TMPair.unpair.fst) (hc.comp TMPair.unpair.fst) hf
  have he : body U s = loop w r g := by
    funext z
    simp only [body,slab,g,f,loop,w,r,c,b,requestOf,Nat.unpair_pair]
  rw [he]
  exact loop_printed hw hr hg

def slabFee (w rows cycles bands B : ℕ) :=
  fee w rows (fee w cycles (fee w bands B))

section
variable {V U : Family} {lib : Library} {N M d D w B i j rows cycles bands q : ℕ}
    {H ε : ℝ} {X : Type} {n : ℕ}

theorem slab_trace
    (h : ∀ r < rows, ∀ c < cycles, ∀ b < bands,
      let v := U (itemKey q i j r c b)
      v.1 ≤ w+1 ∧ ∃ l, Trace V lib N M d D B H v l) :
    ∃ l, Trace V lib N M d D (slabFee w rows cycles bands B) H
      (slab U w rows cycles bands (placeKey q i j)) l := by
  refine stream_trace (fun r hr => ⟨le_rfl,stream_trace (fun c hc => ⟨le_rfl,?_⟩)⟩)
  exact stream_trace (h r hr c hc)

theorem slab_action (x : ℕ → X → Space n) (hn : n ≤ w+1)
    (h : ∀ r < rows, ∀ c < cycles, ∀ b < bands,
      let v := U (itemKey q i j r c b)
      let j := (r*cycles+c)*bands+b
      v.1 ≤ w+1 ∧ PortAction v.2 (x j) (x (j+1)) ε) :
    PortAction (slab U w rows cycles bands (placeKey q i j)).2
      (x 0) (x (rows*cycles*bands)) (rows*(cycles*(bands*ε))) := by
  have hc (r : ℕ) (hr : r < rows) (c : ℕ) (hc : c < cycles) :=
    stream_action (r:=bands) (f:=fun b => U (itemKey q i j r c b)) (x:=fun b => x ((r*cycles+c)*bands+b)) hn (h r hr c hc)
  have hr (r : ℕ) (hrow : r < rows) (c : ℕ) (hcycle : c < cycles) :
      let f := fun b => U (itemKey q i j r c b)
      (stream w bands f).1 ≤ w+1 ∧ PortAction (stream w bands f).2
        (x ((r*cycles+c)*bands)) (x ((r*cycles+(c+1))*bands)) (bands*ε) := by
    refine ⟨le_rfl,?_⟩
    simpa only [Nat.add_zero,Nat.add_mul,Nat.one_mul,Nat.add_assoc] using
      hc r hrow c hcycle
  have hrow (r : ℕ) (hrow : r < rows) :
      let f := fun c => stream w bands (fun b => U (itemKey q i j r c b))
      (stream w cycles f).1 ≤ w+1 ∧ PortAction (stream w cycles f).2
        (x (r*cycles*bands)) (x ((r+1)*cycles*bands)) (cycles*(bands*ε)) := by
    refine ⟨le_rfl,?_⟩
    simpa only [Nat.add_zero,Nat.add_mul,Nat.one_mul] using
      stream_action (f:=fun c => stream w bands fun b => U (itemKey q i j r c b))
        (fun c => x ((r*cycles+c)*bands)) hn (hr r hrow)
  simpa only [slab,placeKey,itemKey,Nat.zero_mul] using
    stream_action (f:=fun r => stream w cycles fun c => stream w bands fun b =>
      U (itemKey q i j r c b)) (fun r => x (r*cycles*bands)) hn hrow

end
end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Address
section

/-! Projections from ordinary integers agree with the finite mixed-radix
ordering, including repeated capacities and the final ragged cut. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerLedger.Comb (Band enumerate)

variable {M d : ℕ}

def turnPos (M : ℕ) (b : Bool) (e j : Fin (bandCount M)) : Fin (turns M) :=
  finProdFinEquiv (finTwoEquiv.symm b,finProdFinEquiv (e,j))

def cutPos (M d : ℕ) (i : Fin (cuts M d)) (k : Fin 3) : Fin (cuts M d * 3) :=
  finProdFinEquiv (i,k)

def packBand (M d : ℕ) (u : Band M d) : Fin (stride M d) :=
  match u.2 with
  | .inl (b,e,j) => Fin.castAdd _ (turnPos M b e j)
  | .inr (i,k) => Fin.natAdd _ (cutPos M d i k)

theorem enumerate_eq (u : Band M d) :
    (enumerate M d u).val = (packBand M d u).val + stride M d * u.1.val := by
  rcases u with ⟨g,⟨b,e,j⟩|⟨i,k⟩⟩ <;> rfl

theorem code_eq (u : Band M d) :
    code M d (enumerate M d u).val = (packBand M d u).val := by
  rw [code,enumerate_eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (packBand M d u).isLt]

theorem group_eq (u : Band M d) :
    group M d (enumerate M d u).val = u.1.val := by
  rw [group,enumerate_eq,Nat.add_mul_div_left _ _ (stride_pos _ _),
    Nat.div_eq_of_lt (packBand M d u).isLt,Nat.zero_add]

theorem turn_eq (g : Fin (bandCount M)) (b : Bool) (e j : Fin (bandCount M)) :
    let r := (enumerate M d (g,.inl (b,e,j))).val
    isTurn M d r = true ∧ depth M d r = 0 ∧ arm M d r = (finTwoEquiv.symm b).val ∧
    stage M d r = e.val ∧ digit M d r = j.val := by
  intro r
  have hc : code M d r = (turnPos M b e j).val :=
    code_eq (M:=M) (d:=d) (g,.inl (b,e,j))
  have hi : isTurn M d r = true := decide_eq_true (hc.trans_lt (turnPos M b e j).isLt)
  refine ⟨hi,if_pos hi,?_,?_,?_⟩
  · let t := finProdFinEquiv (e,j)
    rw [arm,hc]
    change (t.val + (bandCount M * bandCount M) * (finTwoEquiv.symm b).val) /
      (bandCount M * bandCount M) = _
    rw [Nat.add_mul_div_left _ _ (Nat.mul_pos (bandCount_pos M) (bandCount_pos M)),
      Nat.div_eq_of_lt t.isLt,Nat.zero_add]
  · rw [stage,hc]
    change (j.val + bandCount M * e.val + bandCount M * bandCount M *
      (finTwoEquiv.symm b).val) / bandCount M % bandCount M = _
    rw [Nat.mul_assoc,Nat.add_mul_div_left _ _ (bandCount_pos M),Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (bandCount_pos M),Nat.div_eq_of_lt j.isLt,Nat.zero_add,
      Nat.mod_eq_of_lt e.isLt]
  · rw [digit,hc]
    change (j.val + bandCount M * e.val + bandCount M * bandCount M *
      (finTwoEquiv.symm b).val) % bandCount M = _
    rw [Nat.mul_assoc,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]

theorem cut_eq (g : Fin (bandCount M)) (i : Fin (cuts M d)) (k : Fin 3) :
    let r := (enumerate M d (g,.inr (i,k))).val
    isTurn M d r = false ∧ cell M d r = i.val ∧ phase M d r = k.val ∧
      depth M d r = i.val % Nat.clog 2 d := by
  intro r
  have hc : code M d r = turns M + (k.val + 3 * i.val) :=
    code_eq (M:=M) (d:=d) (g,.inr (i,k))
  have hi : isTurn M d r = false := by
    rw [isTurn,hc,decide_eq_false (by omega : ¬ turns M + (k.val + 3 * i.val) < turns M)]
  have he : cell M d r = i.val := by
    rw [cell,hc,Nat.add_sub_cancel_left,Nat.add_mul_div_left _ _ (by decide : 0 < 3),
      Nat.div_eq_of_lt k.isLt,Nat.zero_add]
  exact ⟨hi,he,by rw [phase,hc,Nat.add_sub_cancel_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt k.isLt],by simp [depth,hi,he]⟩

def getDepth (M d : ℕ) (b : Band M d) :=
  match b.2 with
  | .inl _ => 0
  | .inr (i,_) => i.val % Nat.clog 2 d

theorem exact_depth (r : Fin (Fintype.card (Band M d))) :
    depth M d r.val = getDepth M d ((enumerate M d).symm r) := by
  obtain ⟨u,rfl⟩ := (enumerate M d).surjective r
  rw [Equiv.symm_apply_apply]
  rcases u with ⟨g,⟨b,e,j⟩|⟨i,k⟩⟩
  · exact (turn_eq (M:=M) (d:=d) g b e j).2.1
  · exact (cut_eq (M:=M) (d:=d) g i k).2.2.2

def bandAt (z : ℕ) := z.unpair.2
theorem bandAt_fast : Fast bandAt := TMPair.unpair.snd
@[simp] theorem bandAt_itemKey (q i j row cycle band : ℕ) :
    bandAt (itemKey q i j row cycle band) = band := by simp [bandAt,itemKey]

def cycleAt (z : ℕ) := z.unpair.1.unpair.2
theorem cycleAt_fast : Fast cycleAt := (TMPair.unpair.snd.comp TMPair.unpair.fst)
@[simp] theorem cycleAt_itemKey (q i j row cycle band : ℕ) :
    cycleAt (itemKey q i j row cycle band) = cycle := by simp [cycleAt,itemKey]

def rowAt (z : ℕ) := z.unpair.1.unpair.1.unpair.2
theorem rowAt_fast : Fast rowAt := ((TMPair.unpair.snd.comp TMPair.unpair.fst).comp TMPair.unpair.fst)
@[simp] theorem rowAt_itemKey (q i j row cycle band : ℕ) :
    rowAt (itemKey q i j row cycle band) = row := by simp [rowAt,itemKey]

def nodeAt (z : ℕ) := z.unpair.1.unpair.1.unpair.1.unpair.2
theorem nodeAt_fast : Fast nodeAt := (((TMPair.unpair.snd.comp TMPair.unpair.fst).comp TMPair.unpair.fst).comp TMPair.unpair.fst)
@[simp] theorem nodeAt_itemKey (q i j row cycle band : ℕ) :
    nodeAt (itemKey q i j row cycle band) = j := by simp [nodeAt,itemKey]

def pieceAt (z : ℕ) := z.unpair.1.unpair.1.unpair.1.unpair.1.unpair.2
theorem pieceAt_fast : Fast pieceAt := ((((TMPair.unpair.snd.comp TMPair.unpair.fst).comp TMPair.unpair.fst).comp TMPair.unpair.fst).comp TMPair.unpair.fst)
@[simp] theorem pieceAt_itemKey (q i j row cycle band : ℕ) :
    pieceAt (itemKey q i j row cycle band) = i := by simp [pieceAt,itemKey]

def requestAt (z : ℕ) := z.unpair.1.unpair.1.unpair.1.unpair.1.unpair.1
theorem requestAt_fast : Fast requestAt := ((((TMPair.unpair.fst.comp TMPair.unpair.fst).comp TMPair.unpair.fst).comp TMPair.unpair.fst).comp TMPair.unpair.fst)
@[simp] theorem requestAt_itemKey (q i j row cycle band : ℕ) :
    requestAt (itemKey q i j row cycle band) = q := by simp [requestAt,itemKey]

end FourierSchur.CircuitPrinter

end
end

-- Main Physical Retain
section

/-! An input-field permutation preserves the charge at every slot.
It acts trivially on all clean ancillas. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model QueryPhysical RetainedRegisters PulseRoutePlace
open InteractionLayerNext.Slot (stack)
open SchurControl (store)
variable {V : ℕ → Σ n, Circuit n} {lib : Library} {X J : Type}
  {N M d D G a n b : ℕ} {δ ε : ℝ} {x y : X → Space n}

theorem inverse (u : Circuit n) (v w : Space n) :
    ‖run (dagger u) w - v‖ = ‖run u v - w‖ := by
  rw [run_dagger,← (run u).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]

theorem perm_receipt (σ : Equiv.Perm (Fin n)) (h : Receipt V lib N M d D G δ x y b ε) :
    Receipt V lib N M d D G δ (fun i => transport σ (x i)) (fun i => transport σ (y i)) b ε := by
  obtain ⟨m,hn,hw,c,k,hk,ks,hl,hs,hK,hc,_,hf⟩ := h
  let f := padWires σ (m-n) (Nat.add_sub_of_le hn) (Nat.add_sub_of_le hn)
  have hp := relabel_price hc f
  refine ⟨m,hn,hw,relabel f c,k,hk,ks,hl,hs,hK,hp,hp.dagger,fun i => ?_⟩
  rw [inverse]
  have hh := defect_norm σ (m-n) (Nat.add_sub_of_le hn) (Nat.add_sub_of_le hn)
    hn hn c (x i) (y i)
  exact ⟨hh.trans_le (hf i).1,hh.trans_le (hf i).1⟩

theorem restore [Fintype J] (σ : Equiv.Perm (Fin a)) (τ : J → Bits a)
    (u v : X → J → Space n)
    (h : Receipt V lib N M d D G δ
      (fun i => store (fun j => τ j ∘ σ) (u i)) (fun i => store (fun j => τ j ∘ σ) (v i))
      b ε) :
    Receipt V lib N M d D G δ (fun i => store τ (u i)) (fun i => store τ (v i)) b ε := by
  have hp := perm_receipt (stack σ (Equiv.refl (Fin n))) h
  simpa only [store_perm] using hp

end FourierSchur.MainPhysical.Digital

end
end

-- Retained Registers Forward
section

/-! Coherent all-length word-sector change of basis under a retained
dyadic parameter. One and the same circuit implements the entire map,
with a gate bill linear in the input register length. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model QueryPhysical InteractionLayerNext
open InteractionLayerShare (FullFamily)
open InteractionLayerLedger (Guard cycles err digits)
open InteractionLayerGeneral (target multiplier Legal)
open InteractionLayerVoucher (book cap)
open InteractionLayerPrice (Paid)
open QueryPulseThreshold (threshold)
open PrefixCoordinates (op)
open TwoGroupsCoherent (family)
variable {J X : Type} [Fintype J] {V : ℕ → Σ n, Circuit n} {lib : Library}
  {N M d D G R L r t a w : ℕ} {δ h : ℝ} {τ : J → Bits a}

def changeAll [Nonempty (Fin d)] (τ : J → Bits a) (h : ℝ) (u : FullFamily M d (X × J)) :
    FullFamily M d (X × J) :=
  fun k z => op k.val.val d (family k.val.val d (h * clock τ z.2)) (u k z)

theorem forward [Nonempty (Fin d)] (hd : 2 ≤ d)
    (hl : threshold target 1 r ≤ L) (hn : multiplier r * L ≤ N)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hj : d ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hi : Installed V lib N M D G R δ)
    (ha : a ≤ L^t) (hf : 2*Nat.factorial (t+1) ≤ L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hτ : Function.Injective τ) (hc : ∀ j, |clock τ j| ≤ 1)
    (u : FullFamily M d (X × J)) (b : X × J → ℂ)
    (hu : ∀ k i, QueryNarrow.Supported w (u k i))
    (hx : ∀ z, ‖bus τ (by omega : 1 ≤ d) b u z‖ ≤ 1) :
    Paid (Guard (book V N M d D G)) (bus τ (by omega) b u)
      (bus τ (by omega) b (changeAll τ h u))
      (credit M L r t a) (credit M L r t a) (cap M G)
      (Real.exp (-((4:ℝ))*L)) := by
  have hpos : 0 < d := by omega
  have hD₀ := hpos.trans_le hj
  have hb := (Nat.cast_le.mpr hj).trans hD
  have hfloor := hi.floor hM hD₀
  have hbits : slotBits N ≤ L^t := by unfold slotBits; omega
  have hδ := (hi.2.2.1 d hpos hj).tolerance
  have hhx := table (D:=D) (w:=w) (n:=cycles L r (1+4)) (c:=L^6)
    (m:=digits L r (1+4)) (u:=u) (v:=changeAll τ h u) (ε:=err L (1+4))
    hτ hd hM hj hw hl ht hm hb hbits hi (by unfold err; positivity)
  have paid := hhx (fun k => by
    have hk : k.val.val ≤ M := Nat.le_of_lt_succ k.val.isLt
    exact execute (by norm_num : (0:ℝ) ≤ 1+4) hl k.property hpos hj
      (hk.trans hMD) hw ((Nat.cast_le.mpr hk).trans hm) hD hh hc (u k) (hu k)) b hx
  have hbnd := meters hl hM hm hb ht hG a
  exact paid.mono hbnd.1 hbnd.2 le_rfl (precision hl hn hm hb hD₀ hδ hi.2.1 ha hf)

end FourierSchur.RetainedRegisters

end
end

-- Interaction Layer General
section

/-! The general parameter range in Lemma 6.1. The height, width and
capacity need only be bounded in terms of D. A fixed coefficient in
the device error suffices for every fixed real time exponent. The
digital interface uses the seven public integer fields and includes
the vacuum. The width function is uniform, the selection of gates is
noncomputable. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model QueryPhysical InteractionLayerNext
open QueryPulseThreshold (threshold)
open EffectiveLibraryBits (Fast)
open scoped Classical

structure Range (C a : ℝ) (L M d w D : ℕ) (h : ℝ) : Prop where
  alphabet : 1 ≤ d
  letters : d ≤ D
  width : w ≤ D
  capacity : M ≤ D^2
  size : (D:ℝ) ≤ Real.exp (C*L)
  lower : -1 ≤ h
  upper : h ≤ 0
  time : (D:ℝ)*|h| ≤ (L:ℝ)^a

def sizeRate (C : ℝ) := max C (2*C)
def scale (A C a : ℝ) := factor A (sizeRate C) ⌈a⌉₊
def required (A C a : ℝ) := coefficient A (sizeRate C) ⌈a⌉₊

variable {V : ℕ → Σ n, Circuit n} {lib : Library}
  {L M d w D a b t e G R N : ℕ} {A C p h δ : ℝ}

theorem Range.input (hx : Range C p L M d w D h) (hl : 1 ≤ L) :
    Input (sizeRate C) ⌈p⌉₊ L M d w D h := by
  refine ⟨hx.alphabet,hx.letters,hx.width,hx.capacity,?_,?_,hx.lower,hx.upper,?_⟩
  · calc
      (M:ℝ) ≤ (D:ℝ)^2 := by exact_mod_cast hx.capacity
      _ ≤ (Real.exp (C*L))^2 := pow_le_pow_left₀ (by positivity) hx.size _
      _ = Real.exp (2*C*L) := by rw [mul_assoc,two_mul,Real.exp_add,sq]
      _ ≤ Real.exp (sizeRate C*L) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · exact hx.size.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · have hh := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hl : (1:ℝ) ≤ L)
      (Nat.le_ceil p)
    rw [Real.rpow_natCast] at hh
    exact hx.time.trans hh

/-- The device assumptions used by the proof. No slot is needed at
zero capacity. The rate R for dense physical gates may depend on M,D. -/
def Ready (V : ℕ → Σ n, Circuit n) (lib : Library) (N M D G R : ℕ) (δ : ℝ) : Prop :=
  0 < M →
  (∀ j, 0 < j → j ≤ D → QuerySegmentsBank.Bank lib (slotBits N) M j D G R δ) ∧
  ∀ K j, 0 < K → K ≤ M → 0 < j → j ≤ D →
    Slot (V (slotKey N K D j)) lib (slotBits N) K j D G δ

theorem ready_of_installed (hi : Installed V lib N M D G R δ) :
    Ready V lib N M D G R δ := fun _ => hi.2.2

theorem vacuum (V : ℕ → Σ n, Circuit n) (lib : Library) (N d w D L R G e : ℕ) (δ A h : ℝ) :
    Result V lib N 0 d w D L R e A h (idle 0 d) ∧
    Calls V lib N 0 d D G (0*L^e) δ (idle 0 d) := by
  have hw : (idle 0 d).1 ≤ 0*L^e := by simp [idle_width]
  refine ⟨⟨⟨[],idle_trace hw⟩,Nat.zero_le _,fun hd => ?_⟩,
    ⟨0,Nat.zero_le _,[],le_rfl,Nat.zero_le _,Nat.zero_le _,.gates [],.gates [],by simp⟩⟩
  have ha := idle_vacuum (ε:=Real.exp (-A*L)) w hd (Real.exp (-Real.pi*h)) (Real.exp_pos _).le
  exact ⟨ha,RectEncoder.weaken ha.change (Nat.cast_le.mpr (Nat.zero_le _)) le_rfl⟩

def circuit (V : ℕ → Σ n, Circuit n) (A C p : ℝ) (t L M d w D : ℕ) (h : ℝ) :
    Σ n, Circuit n :=
  if M = 0 then idle 0 d else gate V A (sizeRate C) ⌈p⌉₊ t L M d w D h

def Certified (V : ℕ → Σ n, Circuit n) (A C p : ℝ) (t L M d w D e : ℕ) (h : ℝ)
    (v : Σ n, Circuit n) : Prop :=
  let N := scale A C p * L
  ∀ lib G R δ, G ≤ N^t → δ ≤ Real.exp (-required A C p * L) →
  Ready V lib N M D G R δ →
    Result V lib N M d w D L R e A h v ∧ Calls V lib N M d D G (M*L^e) δ v

theorem precision (A C p : ℝ) (L : ℕ) :
    0 < required A C p ∧
    Real.exp (-(required A C p)*L) =
      Real.exp (-QueryPulseThreshold.callExponent target 1 10 * (scale A C p * L:ℕ)) ∧
    slotBits (scale A C p * L) = (slotBits 1 * scale A C p) * L :=
  ⟨coefficient_pos A (sizeRate C) ⌈p⌉₊,(fixed_rate A (sizeRate C) ⌈p⌉₊ L).symm,
    slotBits_linear A (sizeRate C) ⌈p⌉₊ L⟩

theorem general (V : ℕ → Σ n, Circuit n) (A C p : ℝ) (ht : 2 ≤ t) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ (M d w D : ℕ) (h : ℝ), Range C p L M d w D h →
      Certified V A C p t L M d w D (budget ⌈p⌉₊ t) h (circuit V A C p t L M d w D h) := by
  obtain ⟨L₀,h₀,hs⟩ := real_layer V A (sizeRate C) ⌈p⌉₊ ht
  refine ⟨max L₀ (threshold target 1 10),?_⟩
  intro L hl M d w D h hx
  unfold Certified
  intro N lib G R δ hg hδ hv
  by_cases hm : M = 0
  · subst M
    rw [circuit,if_pos rfl]
    exact vacuum V lib N d w D L R G (budget ⌈p⌉₊ t) δ A h
  rw [circuit,if_neg hm]
  obtain ⟨hl₀,hl'⟩ := max_le_iff.mp hl
  have hL : L ≤ N := by
    obtain ⟨h₁,_,_,_,h₂⟩ := clock A (sizeRate C) ⌈p⌉₊ L
    exact h₁.trans h₂
  have hi : Installed V lib N M D G R δ :=
    ⟨hl'.trans hL,hδ.trans (precision A C p L).2.1.le,hv (Nat.pos_of_ne_zero hm)⟩
  have hL' := ((max_le_iff.mp h₀).1).trans hl₀
  have hres := hs L hl₀ M d w D h (hx.input (by omega)) lib G R δ hg hi
  refine ⟨hres,?_⟩
  obtain ⟨l,tr⟩ := hres.1
  exact eq61 hi hx.alphabet hx.letters tr

def binary (V : ℕ → Σ n, Circuit n) (A C p : ℝ) (t q : ℕ) :=
  circuit V A C p t (reqN q) (reqM q) (reqd q) (reqw q) (reqD q) (-((reqa q:ℝ)/reqb q))

theorem width (V : ℕ → Σ n, Circuit n) (A C p : ℝ) (t : ℕ) :
    (fun q => (binary V A C p t q).1) = InteractionLayerVoucher.room (budget ⌈p⌉₊ t) := by
  funext q
  unfold binary circuit InteractionLayerVoucher.room
  split
  · rename_i h
    simp [h,idle_width]
  · rfl

theorem lemma_6_1 (V : ℕ → Σ n, Circuit n) (A C p : ℝ) (ht : 2 ≤ t) :
    ∃ (L₀ e : ℕ) (T : ℕ → Σ n, Circuit n),
    Fast (fun q => (T q).1) ∧ 0 < required A C p ∧
    ∀ L ≥ L₀, ∀ M d w D a b : ℕ, 0 < b →
      let h := -((a:ℝ)/b)
      Range C p L M d w D h →
      Certified V A C p t L M d w D e h (T (request L M d w D a b)) := by
  obtain ⟨L₀,hs⟩ := general V A C p ht
  refine ⟨L₀,budget ⌈p⌉₊ t,binary V A C p t,?_,(precision A C p 1).1,?_⟩
  · rw [width]
    exact InteractionLayerVoucher.room_fast _
  intro L hl M d w D a b _ h hx
  simp only [binary,reqN_request,reqM_request,reqd_request,reqw_request,reqD_request,
    reqa_request,reqb_request]
  exact hs L hl M d w D h hx

open EffectiveLibraryBits (fast_const)
open SmallUniform (nprod)

theorem parameters_fast (A C p : ℝ) :
    Fast (fun q => (scale A C p*reqN q,slotBits (scale A C p*reqN q),reqa q,reqb q)) := by
  have h : (fun q => slotBits (scale A C p*reqN q)) =
      (fun q => (slotBits 1 * scale A C p) * reqN q) :=
    funext fun q => (precision A C p (reqN q)).2.2
  have hp : Fast (fun q => slotBits (scale A C p*reqN q)) := by
    rw [h]
    exact nprod (fast_const _) reqN_fast
  exact (nprod (fast_const _) reqN_fast).pair (hp.pair (reqa_fast.pair reqb_fast))

theorem pulse_printed (hv : Printed V) (A C p : ℝ) {K j : ℕ → ℕ} (hk : Fast K)
    (hj : Fast j) :
    Printed (fun q => V (slotKey (scale A C p * reqN q) (K q) (reqD q) (j q))) :=
  hv.single_print (parameters_fast A C p).fst hk reqD_fast hj

end FourierSchur.InteractionLayerGeneral

end
end

-- Interaction Layer General Atom
section

/-! Coherent input vectors index the families in the layer schedule.
Each such vector is arbitrary. Slot.correct supplies its two individual
bounds, which we transport through the exact wire changes. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open scoped Classical

variable {n m r s A N M d D G R : ℕ} {X : Type} {ε δ : ℝ}
  {V : Family} {lib : Library}

def Pointwise (v : Σ n, Circuit n) (x : X → Space n) (y : X → Space m) (ε : ℝ) :=
  ∀ i, PortAction v.2 (fun _ : Unit => x i) (fun _ => y i) ε

theorem single_ports {v : Σ n, Circuit n} {x : X → Space n} {y : X → Space m}
    (h : PortAction v.2 x y ε) : Pointwise v x y ε :=
  fun i => h.reindex (fun _ : Unit => i)

theorem one_correct {x y : X → Space n} {c : Circuit (n+A)} (h : Slot.correct A c x y ε) :
    Pointwise ⟨n+A,c⟩ x y ε := by
  intro i
  refine ⟨Nat.le_add_right _ A,Nat.le_add_right _ A,?_⟩
  intro I inst f a
  dsimp only
  rw [← Finset.sum_smul,← Finset.sum_smul,norm_smul,norm_smul,(h i).1]
  refine ⟨rfl,?_⟩
  simp only [ReachPad_add,map_smul,← smul_sub,norm_smul]
  rw [← (h i).1,mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (h i).2.1 (norm_nonneg _)

theorem shipment {x y : X → Space n} {c : Circuit (n+A)}
    (h : Slot.delivered V lib N M d D G R A δ c x y) :
    Pointwise ⟨n+A,c⟩ x y (QueryPhysical.accuracy (Slot.bits N) M d D δ) :=
  one_correct h.2.2

theorem Pointwise.step {v : Σ n, Circuit n} {x y : X → Space n}
    (h : Pointwise v x y ε) (he : 0 ≤ ε) (hx : ∀ i, ‖x i‖ ≤ 1) (i : X) :
    CircuitPrinter.step v (x i) (y i) ε := by
  obtain ⟨hi,_,ht⟩ := h i
  refine ⟨hi,?_⟩
  have hh := (ht Unit id (fun _ => 1)).2
  simp only [Fintype.sum_unique,one_smul] at hh
  exact hh.trans (mul_le_of_le_one_right he (hx i))

end FourierSchur.InteractionLayerGeneral

end
end

-- Circuit Printer Lane State
section

/-! Insert one retained bit after the payload. The operation is an
isometry on arbitrary superpositions of the payload and length. -/
set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model Control ShuffleLift InteractionLayerNext
open NandCompiler (ket join zeros clean_ket)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow uniform_place binary_k)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open scoped Classical
variable {a b i m n t : ℕ}

theorem prefix_wiring (n : ℕ) : wiring 1 0 1 n = GridFlagAux.turn (flat 1 n) := by
  apply Equiv.ext
  intro j
  apply Fin.ext
  cases j with
  | inl j =>
    rw [wiring_active,index,if_neg (by omega)]
    rfl
  | inr j =>
    rw [wiring_idle,rest,if_neg (by omega)]
    rfl

theorem attach_one (c : Σ n, Circuit n) :
    attach 1 0 1 c = ⟨1+c.1,place (GridFlagAux.turn (flat 1 c.1)) c.2⟩ := by
  rw [attach,prefix_wiring]

def splice (b n : ℕ) : Fin (b+n) ⊕ Fin 1 → Fin (b+(1+n)) :=
  Sum.elim (fun j => ⟨if j.val < b then j.val else j.val+1,by split <;> omega⟩)
    (fun _ => ⟨b,by omega⟩)

theorem splice_injective (b n : ℕ) : Function.Injective (splice b n) := by
  intro x y h
  have he := congrArg Fin.val h
  cases x <;> cases y <;> simp only [splice,Sum.elim_inl,Sum.elim_inr] at he
  · apply congrArg Sum.inl
    apply Fin.ext
    split_ifs at he <;> omega
  · split_ifs at he <;> omega
  · split_ifs at he <;> omega
  · exact congrArg Sum.inr (Subsingleton.elim _ _)

def spliceLayout (b n : ℕ) : Layout (b+(1+n)) (b+n) 1 :=
  Equiv.ofBijective (splice b n) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨splice_injective b n,by simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]⟩)

def insert (b n : ℕ) (s : Bool) : Space (b+n) →ₗᵢ[ℂ] Space (b+(1+n)) :=
  slot (spliceLayout b n) (fun _ => s)

theorem splice_left (j : Fin b) :
    spliceLayout b n (.inl (NandCompiler.left b n j)) = NandCompiler.left b (1+n) j := by
  apply Fin.ext
  change (if j.val < b then j.val else j.val+1) = j.val
  rw [if_pos j.isLt]

theorem splice_right (j : Fin n) :
    spliceLayout b n (.inl (NandCompiler.right b n j)) =
      NandCompiler.right b (1+n) (NandCompiler.right 1 n j) := by
  apply Fin.ext
  change (if b+j.val < b then b+j.val else b+j.val+1) = b+(1+j.val)
  split <;> omega

theorem splice_mid (j : Fin 1) :
    spliceLayout b n (.inr j) =
      NandCompiler.right b (1+n) (NandCompiler.left 1 n j) := by
  apply Fin.ext
  change b = b+j.val
  omega

theorem insert_ket (s : Bool) (x : Bits b) (y : Bits n) :
    insert b n s (ket (join x y)) = ket (join x (join (fun _ : Fin 1 => s) y)) := by
  rw [insert,slot_ket]
  apply congrArg ket
  apply NandCompiler.bits_ext
  · intro j
    rw [NandCompiler.join_left,← splice_left,pack_left,NandCompiler.join_left]
  intro j
  rw [NandCompiler.join_right]
  cases j using Fin.addCases with
  | left j =>
    change Control.pack (spliceLayout b n) (fun _ => s) (join x y) (NandCompiler.right b (1+n) (NandCompiler.left 1 n j)) =
      join (fun _ : Fin 1 => s) y (NandCompiler.left 1 n j)
    rw [← splice_mid,pack_right,NandCompiler.join_left]
  | right j =>
    change Control.pack (spliceLayout b n) (fun _ => s) (join x y) (NandCompiler.right b (1+n) (NandCompiler.right 1 n j)) =
      join (fun _ : Fin 1 => s) y (NandCompiler.right 1 n j)
    rw [← splice_right,pack_left,NandCompiler.join_right,NandCompiler.join_right]

end FourierSchur.CircuitPrinter.Planes

end
end

-- Circuit Printer Program
section

/-! This is the chronological generator. Each address occurs on the
actual physical tape. Conjugation and inversion affect the complete
product, including all of its load and unload operations. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerLedger.Comb (Band enumerate)

open QueryPhysical

def issue (F : Family) (q r : ℕ) :=
  let p := pLevel (reqN q)
  let i := indexI p r
  let j := indexJ p r
  Slot.selectCall (F (placeKey q i j)) (barred j r) (adjoint r)

def core (U : Family) (s q : ℕ) :=
  stream (reqM q*reqN q^s) (visitCount (reqN q)) (issue (body U s) q)

def mounted (A U : Family) (s q : ℕ) :=
  chain (chain (A q) (core U s q)) (Slot.undoCall (A q))

def machine (A U : Family) (s : ℕ) := dispatch (mounted A U s)

section
variable {A U F : Family}

theorem issue_printed (hf : Printed F) {q r : ℕ → ℕ} (hq : Fast q) (hr : Fast r) :
    Printed (fun z => issue F (q z) (r z)) := by
  have hp := pLevel_fast (reqN_fast.comp hq)
  have hi := indexI_fast hp hr
  have hj := indexJ_fast hp hr
  exact Slot.selectCall_printed (hf.reindex (placeKey_fast hq hi hj))
    (barred_fast hj hr) (adjoint_fast hr)

theorem core_printed (hu : Printed U) (s : ℕ) : Printed (core U s) := by
  let F := fun z : ℕ => issue (body U s) z.unpair.1 z.unpair.2
  have hf : Printed F := issue_printed (body_printed hu s) TMPair.unpair.fst TMPair.unpair.snd
  let w := fun q => reqM q*reqN q^s
  let r := fun q => visitCount (reqN q)
  have he : core U s = loop w r F := by
    funext q
    simp only [core,loop,w,r,F,Nat.unpair_pair]
  rw [he]
  exact loop_printed (nprod reqM_fast (npow reqN_fast s)) (visitCount_fast reqN_fast) hf

theorem machine_printed (ha : Printed A) (hu : Printed U) (s : ℕ) :
    Printed (machine A U s) :=
  dispatch_printed (chain_printed (chain_printed ha (core_printed hu s))
    (Slot.undoCall_printed ha))

theorem issued_width (U : Family) (s q r : ℕ) :
    (issue (body U s) q r).1 = reqM q*reqN q^s+1 := by
  simp only [issue,Slot.selectCall_width,body_eq,slab,stream]

end

def coreFee (N M d s B : ℕ) :=
  let w := M*N^s
  fee w (visitCount N) (slabFee w (N^6) (ticks N) (bandSize M d) B)

section
variable {V A U : Family} {lib : Library} {N M d w D a b s B C : ℕ}
    {H : ℝ} {l : List ℕ}

def ItemTrace (V U : Family) (lib : Library) (N M d w D a b s B : ℕ) (H : ℝ) :=
  ∀ i j, ∀ r < N^6, ∀ c < ticks N, ∀ k < bandSize M d,
    let v := U (itemKey (request N M d w D a b) i j r c k)
    v.1 ≤ M*N^s+1 ∧ ∃ l, Trace V lib N M d D B H v l

theorem issued_trace (h : ItemTrace V U lib N M d w D a b s B H) (r : ℕ) :
    let q := request N M d w D a b
    ∃ l, Trace V lib N M d D (slabFee (M*N^s) (N^6) (ticks N) (bandSize M d) B) H
      (issue (body U s) q r) l := by
  intro q
  let i := indexI (pLevel N) r
  let j := indexJ (pLevel N) r
  obtain ⟨l,hl⟩ := slab_trace (h i j)
  have ht := hl.selectCall (barred j r) (adjoint r)
  refine ⟨if adjoint r then l.reverse else l,?_⟩
  simp only [q,issue,body_eq,reqN_request,reqM_request,reqd_request]
  exact ht

theorem core_trace (h : ItemTrace V U lib N M d w D a b s B H) :
    ∃ l, Trace V lib N M d D (coreFee N M d s B) H
      (core U s (request N M d w D a b)) l := by
  simp only [core,reqN_request,reqM_request,coreFee]
  refine stream_trace (fun r _ => ⟨?_,issued_trace h r⟩)
  rw [issued_width,reqM_request,reqN_request]

theorem mounted_trace (h : ItemTrace V U lib N M d w D a b s B H)
    (ha : Trace V lib N M d D C H (A (request N M d w D a b)) l) :
    ∃ v, Trace V lib N M d D (C+coreFee N M d s B+C) H
      (mounted A U s (request N M d w D a b)) v := by
  obtain ⟨v,hv⟩ := core_trace h
  exact ⟨_,chain_trace (chain_trace ha hv) ha.dagger⟩

end
end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Pulse
section

/-! The band counter controls the actual installed slot table. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerLedger.Comb (Band enumerate)

open QueryPhysical

def itemDepth (z : ℕ) :=
  depth (reqM (requestAt z)) (reqd (requestAt z)) (bandAt z)

theorem itemDepth_fast : Fast itemDepth :=
  depth_fast (reqM_fast.comp requestAt_fast) (reqd_fast.comp requestAt_fast) bandAt_fast

def itemPulse (V : ℕ → Σ n, Circuit n) (t : ℕ) (n : ℕ → ℕ) (z : ℕ) :=
  Slot.pulsePrinter V t (Slot.pulseKey (requestAt z) (itemDepth z) (n z))

variable {V : ℕ → Σ n, Circuit n} {n : ℕ → ℕ} {lib : Library}
    {N M d w D a b i j r c k t G R : ℕ} {δ : ℝ}

theorem itemPulse_printed (hv : Printed V) (t : ℕ) (hn : Fast n) : Printed (itemPulse V t n) :=
  (Slot.pulsePrinter_printed hv t).reindex (Slot.pulseKey_fast requestAt_fast itemDepth_fast hn)

theorem itemPulse_eq (V : ℕ → Σ n, Circuit n) (t : ℕ) (n : ℕ → ℕ)
    (N M d w D a b i j r c k : ℕ) (hM : 0 < M) :
    let z := itemKey (request N M d w D a b) i j r c k
    itemPulse V t n z = Slot.depthGrid V t N D M d (depth M d k) (n z) := by
  simp only [itemPulse,itemDepth,bandAt_itemKey,requestAt_itemKey,reqM_request,
    reqd_request,Slot.pulsePrinter_eq _ _ _ _ _ _ _ _ _ _ _ hM]

theorem itemPulse_actual (V : ℕ → Σ n, Circuit n) (t : ℕ) (n : ℕ → ℕ)
    (N M d w D a b i j r c : ℕ) (k : Fin (Fintype.card (Band M d))) (hM : 0 < M) :
    let z := itemKey (request N M d w D a b) i j r c k.val
    itemPulse V t n z =
      Slot.depthGrid V t N D M d (getDepth M d ((enumerate M d).symm k)) (n z) := by
  rw [← exact_depth k]
  exact itemPulse_eq V t n _ _ _ _ _ _ _ _ _ _ _ _ hM

theorem itemPulse_trace (hi : Installed V lib N M D G R δ)
    (hd : 0 < d) (hD : d ≤ D) (hm : (M:ℝ) ≤ Real.exp N) (hg : G ≤ N^t)
    (hn : n (itemKey (request N M d w D a b) i j r c k) ≤ M*N^t) :
    let z := itemKey (request N M d w D a b) i j r c k
    let B := M*N^(t+6)
    (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(N:ℝ)^(t+6)) (itemPulse V t n z) l) ∧
      (itemPulse V t n z).2.length ≤ B*(1+R) := by
  intro z B
  unfold z
  rw [itemPulse_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hi.2.2.1 d hd hD).sites]
  exact hi.depth_trace hd hD (depth_le M d k) hm hg hn

end FourierSchur.CircuitPrinter

end
end

-- Register Bus Schedule
section

/-! The public row and pulse address select a single generator and time.
The coherent length is consulted only when deciding group membership. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.RegisterBus.Schedule
open CircuitPrinter
open QueryPulseThreshold (threshold base params)
open QuerySegments (Mesh meshSize horizon stepSize)
open InteractionLayerLedger.Comb (Band enumerate)
open InteractionLayerNext (bandCount)
open Program

abbrev A : ℝ := 1+4+6
/-- The exponent of the permitted polynomial bound on the total time.
It is fixed for the whole printing machine and never supplied as an oracle. -/
class Timing where
  power : ℕ

instance (priority := 10) standard : Timing := ⟨10⟩
variable [Timing]

abbrev least := threshold A 1 Timing.power
abbrev n (N : ℕ) := meshSize N 2 9 Timing.power (A+1) (5*(1+1)+1)
abbrev T (N : ℕ) := horizon N (A+1) (1+12*(1+1))
abbrev δ (N : ℕ) := stepSize N 2 9 Timing.power (A+1) (5*(1+1)+1)
abbrev prec (N : ℕ) := InteractionLayerLedger.digits N Timing.power (1+4)

theorem mesh {N : ℕ} (h : least ≤ N) : Mesh (T N) (δ N) (n N) := by
  have hp := params (by norm_num [A] : 1 ≤ A) le_rfl h
  exact QuerySegments.mesh _ _ _ _ hp.long hp.accuracy hp.tail hp.horizon

def turnCount (N g : ℕ) := 3*n N*PulseTable.total N 2 (g+1)
def cutCount (N : ℕ) := 4*n N*PulseTable.total N 2 3
def turnLetter (N g c : ℕ) := direction N 2 (Nat.succ_pos g) c
def cutLetter (N c : ℕ) := direction N 2 (Nat.succ_pos 2) c

def turnTime (N g c : ℕ) (b : ℝ) :=
  clock N 2 (Nat.succ_pos g) (finiteAt g (n N) (T N) b) c

def cutTime (N c : ℕ) (b : ℝ) :=
  clock N 2 (Nat.succ_pos 2) (splitAt (n N) (T N) b) c

def turnWord (N g : ℕ) (b : ℝ) := compile N 2 (finitePlan g (n N) (T N) b)
def cutWord (N : ℕ) (b : ℝ) := compile N 2 (splitPlan (n N) (T N) b)

theorem turn_size (N g : ℕ) (b : ℝ) : (turnWord N g b).length = turnCount N g := by
  rw [turnWord,finite_eq,compile_count,turnCount]

theorem cut_size (N : ℕ) (b : ℝ) : (cutWord N b).length = cutCount N := by
  rw [cutWord,split_eq,compile_count,cutCount]

theorem turn_at {N g c : ℕ} (b : ℝ) (hc : c < turnCount N g) :
    (turnWord N g b)[c]? = some (turnLetter N g c,turnTime N g c b) :=
  finite_at _ _ hc

theorem cut_at {N c : ℕ} (b : ℝ) (hc : c < cutCount N) :
    (cutWord N b)[c]? = some (cutLetter N c,cutTime N c b) :=
  split_at _ _ hc

def value (N M d c s : ℕ) (b : ℝ) :=
  if isTurn M d s then turnTime N (group M d s) c b else cutTime N c b

def target (N M d r c s : ℕ) : Bool :=
  let g := group M d s
  if isTurn M d s then
    decide (stage M d s < g) && decide (r = CircuitPrinter.arm M d s*g+stage M d s) &&
      decide (c < turnCount N g) && decide (digit M d s = (turnLetter N g c).val)
  else
    decide (cell M d s < (g+2)*Nat.clog 2 d) && decide (r = 2*g+cell M d s) &&
      decide (c < cutCount N) && decide (CircuitPrinter.phase M d s = (cutLetter N c).val)

def active (N M d r c s k : ℕ) : Bool :=
  decide (0 < k) && decide (Nat.clog 2 k = group M d s) && target N M d r c s

theorem turn_value {N M d c : ℕ} (g : Fin (bandCount M)) (a : Bool)
    (e j : Fin (bandCount M)) (b : ℝ) :
    value N M d c (enumerate M d (g,.inl (a,e,j))).val b = turnTime N g.val c b := by
  have he := (turn_eq (d:=d) g a e j).1
  simp only [value,he,if_true,group_eq]

theorem cut_value {N M d c : ℕ} (g : Fin (bandCount M)) (i : Fin (cuts M d))
    (j : Fin 3) (b : ℝ) :
    value N M d c (enumerate M d (g,.inr (i,j))).val b = cutTime N c b := by
  have he := (cut_eq g i j).1
  simp only [value,he,Bool.false_eq_true,if_false]

theorem active_turn {N M d r c k : ℕ} (g : Fin (bandCount M)) (a : Bool)
    (e j : Fin (bandCount M)) :
    active N M d r c (enumerate M d (g,.inl (a,e,j))).val k = true ↔
      0 < k ∧ Nat.clog 2 k = g.val ∧ e.val < g.val ∧
      r = (finTwoEquiv.symm a).val*g.val+e.val ∧
      c < turnCount N g.val ∧ j.val = (turnLetter N g.val c).val := by
  obtain ⟨h,_,ha,he,hj⟩ := turn_eq (d:=d) g a e j
  simp only [active,target,h,if_true,ha,he,hj,group_eq,Bool.and_eq_true,
    decide_eq_true_eq,and_assoc]
  rw [group_eq]

theorem active_cut {N M d r c k : ℕ} (g : Fin (bandCount M)) (i : Fin (cuts M d))
    (j : Fin 3) :
    active N M d r c (enumerate M d (g,.inr (i,j))).val k = true ↔
      0 < k ∧ Nat.clog 2 k = g.val ∧ i.val < (g.val+2)*Nat.clog 2 d ∧
      r = 2*g.val+i.val ∧ c < cutCount N ∧ j = cutLetter N c := by
  obtain ⟨h,hi,hj,_⟩ := cut_eq g i j
  simp only [active,target,h,Bool.false_eq_true,if_false,hi,hj,group_eq,Bool.and_eq_true,
    decide_eq_true_eq,and_assoc,Fin.ext_iff]

end FourierSchur.RegisterBus.Schedule

end
end

-- Circuit Printer Angle
section

/-! Uniform dyadic interpolation. Invalid inputs are clamped before
evaluation. The requested precision is unary, every other parameter
enters in binary. -/
set_option autoImplicit false
set_option maxHeartbeats 185000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open SmallEraseTM (Printable)
open Numeric
open Set

def sampleAngle (z : ℕ) :=
  let q := requestAt z
  angle (PhaseTaylorSchedule.cuts (-((reqa q:ℝ)/reqb q)) (nLevel (reqN q))) (nLevel (reqN q)+1)
    (pLevel (reqN q)) (pieceAt z) (nodeAt z)

namespace Numeric

def safeH (z : ℕ) :=
  let q := requestAt z
  (-((min (reqa q) (reqb q):ℕ):ℝ) / (reqb q:ℝ))

def safeJ (z : ℕ) := min (nodeAt z+1) (pLevel (reqN (requestAt z)))
def cutAt (z i : ℕ) := PhaseTaylorSchedule.cuts (safeH z) (nLevel (reqN (requestAt z))) i

def bounded (z : ℕ) :=
  let N := reqN (requestAt z)
  if pieceAt z = nLevel N+1 then cutAt z (nLevel N+1)
  else Transport.node (cutAt z (pieceAt z)) (cutAt z (pieceAt z+1)) (pLevel N) (safeJ z)

theorem safeH_range (z : ℕ) : safeH z ∈ Icc (-1:ℝ) 0 := by
  let q := requestAt z
  have h := ratio (min_le_right (reqa q) (reqb q))
  change -((min (reqa q) (reqb q):ℕ):ℝ) / (reqb q:ℝ) ∈ _
  rw [neg_div]
  exact ⟨neg_le_neg h.2,neg_nonpos.mpr h.1⟩

theorem cutAt_range (z i : ℕ) : cutAt z i ∈ Icc (-1:ℝ) 0 :=
  in_cut (safeH_range z) _ _

theorem bounded_range (z : ℕ) : bounded z ∈ Icc (-1:ℝ) 0 := by
  unfold bounded
  dsimp only
  split
  · exact cutAt_range _ _
  · exact PhaseLogCalls.node_mem (cutAt_range _ _) (cutAt_range _ _) _ _

theorem bounded_eq (z : ℕ) (ha : reqa (requestAt z) ≤ reqb (requestAt z))
    (hj : nodeAt z < pLevel (reqN (requestAt z))) : bounded z = sampleAngle z := by
  simp only [bounded,safeJ,cutAt,safeH,min_eq_left ha,min_eq_left (show nodeAt z+1 ≤ _ from hj),
    neg_div,sampleAngle,angle]

theorem safeH_exact : Exact safeH := by
  have ha := reqa_fast.comp requestAt_fast
  have hb := reqb_fast.comp requestAt_fast
  exact (exact_nat (bandMin_fast ha hb)).neg.div (exact_nat hb)

theorem cutAt_print {α : Type} [Data α] {z i : α → ℕ} (hz : Fast z) (hi : Fast i) :
    Printable (fun a => cutAt (z a) (i a)) :=
  fun {_} hm => binary_cut (safeH_exact.comp hz) (fun _ => safeH_range _)
    (nLevel_fast ((reqN_fast.comp requestAt_fast).comp hz)) hi hm

theorem interp {α : Type} [Data α] {i n p j : α → ℕ} {x : α → ℝ}
    (hx : Exact x) (hb : ∀ a, x a ∈ Icc (-1:ℝ) 0)
    (hi : Fast i) (hn : Fast n) (hp : Fast p) (hj : Fast j) :
    Printable (fun a =>
      if i a = n a+1 then PhaseTaylorSchedule.cuts (x a) (n a) (n a+1)
      else Transport.node (PhaseTaylorSchedule.cuts (x a) (n a) (i a))
        (PhaseTaylorSchedule.cuts (x a) (n a) (i a+1)) (p a) (min (j a+1) (p a))) := by
  have hs := nplus hn (fast_const 1)
  have hu := bandMin_fast (nplus hj (fast_const 1)) hp
  have hc := nat_eq.comp (hi.pair hs)
  intro d hd
  exact Numeric.piecewise (P:=fun a => i a = n a+1)
    hc (binary_cut hx hb hn hs)
    (Numeric.node (binary_cut hx hb hn hi) (binary_cut hx hb hn (nplus hi (fast_const 1)))
      (fun a => in_cut (hb a) _ _) (fun a => in_cut (hb a) _ _) hp hu
      (fun _ => min_le_right _ _)) hd

theorem bounded_print {α : Type} [Data α] {z : α → ℕ} (hz : Fast z) :
    Printable (fun a => bounded (z a)) := by
  have hn := (reqN_fast.comp requestAt_fast).comp hz
  intro d hd
  exact interp (safeH_exact.comp hz) (fun a => safeH_range (z a)) (pieceAt_fast.comp hz)
    (nLevel_fast hn) (pLevel_fast hn) (nodeAt_fast.comp hz) hd

theorem numerators : ∃ f : ℕ × Ix → ℤ, Fast f ∧
    ∀ z p, AccurateReal (-(bounded z)) (f (z,Ix.mk p)) p := by
  have h := fast_id (α:=ℕ × Ix)
  have hb : Printable (fun z : ℕ × Ix => bounded z.1) := fun {_} hp => bounded_print h.fst hp
  obtain ⟨f,hf,he⟩ := Printable.numerators (Printable.neg hb) (Small.of_fast h.snd)
  exact ⟨f,hf,fun z p => he (z,Ix.mk p)⟩

def numer := Classical.choose numerators
theorem numer_fast : Fast numer := numerators.choose_spec.1

def crop (p : ℕ) (z : ℤ) := min z.toNat (2^p)

theorem crop_error {x : ℝ} {z : ℤ} {p : ℕ} (hx : x ∈ Icc (0:ℝ) 1)
    (hz : AccurateReal x z p) : AccurateReal x (crop p z) p := by
  have hu := mul_le_mul_of_nonneg_right hx.2 (show (0:ℝ) ≤ 2^p by positivity)
  have hl := mul_nonneg hx.1 (show (0:ℝ) ≤ 2^p by positivity)
  unfold AccurateReal at hz ⊢
  rw [abs_le] at hz ⊢
  rcases le_total z 0 with h | h
  · have he : crop p z = 0 := by simp [crop,Int.toNat_eq_zero.mpr h]
    have hn : (z:ℝ) ≤ 0 := by exact_mod_cast h
    rw [he]
    push_cast
    constructor <;> linarith [hz.1,hz.2]
  rcases le_total z.toNat (2^p) with h' | h'
  · rw [crop,min_eq_left h',Int.toNat_of_nonneg h]
    exact hz
  · have hn : (2:ℝ)^p ≤ z := by
      have he : ((2^p:ℕ):ℤ) ≤ z := by omega
      exact_mod_cast he
    rw [crop,min_eq_right h']
    push_cast
    constructor <;> linarith [hz.1,hz.2]

end Numeric

def approx (z p : ℕ) := crop p (numer (z,Ix.mk p))

theorem approx_fast {α : Type} [Data α] {z p : α → ℕ} (hz : Fast z) (hp : Small p) :
    Fast (fun a => approx (z a) (p a)) := by
  have hn : Fast (fun a => numer (z a,Ix.mk (p a))) := numer_fast.comp (hz.pair hp)
  have e (u : ℤ) : u.toNat = EffectiveLibraryBinary.posPart u := by
    unfold EffectiveLibraryBinary.posPart
    split <;> omega
  simp only [approx,crop,e]
  exact bandMin_fast (EffectiveLibraryBinary.positive.comp hn) (A2TMSqrt.power hp)

theorem approx_bound (z p : ℕ) : approx z p ≤ 2^p := min_le_right _ _

theorem approx_error (z p : ℕ) (ha : reqa (requestAt z) ≤ reqb (requestAt z))
    (hj : nodeAt z < pLevel (reqN (requestAt z))) :
    |sampleAngle z + (approx z p:ℝ)/2^p| ≤ ((2:ℝ)^p)⁻¹ := by
  have hx : -(bounded z) ∈ Icc (0:ℝ) 1 :=
    ⟨neg_nonneg.mpr (bounded_range z).2,neg_le.mpr (bounded_range z).1⟩
  have hu : AccurateReal (-(bounded z)) (approx z p) p :=
    crop_error hx (numerators.choose_spec.2 z p)
  rw [accurateReal_iff,bounded_eq z ha hj,Int.cast_natCast,one_div] at hu
  rw [← abs_neg,neg_add_rev,add_comm,← sub_eq_add_neg]
  exact hu

end FourierSchur.CircuitPrinter

end
end

-- Retained Registers Terminal
section

/-! Full phase-corrected positive-length action, together with the
vacuum and every control label. The actual circuit and its reversed
call list are both exhibited by Receipt. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model QueryPhysical InteractionLayerNext
open InteractionLayerShare (Positive)
open InteractionLayerLedger (Guard)
open InteractionLayerGeneral (target multiplier)
open InteractionLayerVoucher (book cap)
open InteractionLayerPrice (Paid)
open QueryPulseThreshold (threshold)
open PhaseLogResult (program)
variable {J X : Type} [Fintype J] {V : ℕ → Σ n, Circuit n} {lib : Library}
  {N M d D G R L r t a w : ℕ} {δ h : ℝ} {τ : J → Bits a}

omit [Fintype J] in
theorem legal (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hc : ∀ j, |clock τ j| ≤ 1) (j) :
    -1 ≤ h*clock τ j ∧ h*clock τ j ≤ 0 ∧ D*|h*clock τ j| ≤ (L:ℝ)^r := by
  have pos : 0 ≤ clock τ j := by
    unfold clock frac
    exact Finset.sum_nonneg fun i _ => by split <;> [exact (fraction i).1;exact le_rfl]
  have he : |h * clock τ j| ≤ |h| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hc j)
  exact ⟨(abs_le.mp (he.trans (abs_le.mpr ⟨hh.1,hh.2.1.trans zero_le_one⟩))).1,
    mul_nonpos_of_nonpos_of_nonneg hh.2.1 pos,
    le_trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)) hh.2.2⟩

def scriptBase := (TwoGroupsCoherent.coherent (by norm_num : (0:ℝ) ≤ 4)).choose

theorem lemma61 [Nonempty (Fin d)] (hd : 2 ≤ d)
    (hl : threshold target 1 r ≤ L) (hn : multiplier r * L ≤ N)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hj : d ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hi : Installed V lib N M D G R δ)
    (ha : a ≤ L^t) (hf : 2*Nat.factorial (t+1) ≤ L)
    (hb : scriptBase ≤ L) (h24 : 2*Nat.factorial (3+1) ≤ L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hτ : Function.Injective τ) (hc : ∀ j, |clock τ j| ≤ 1)
    (x : Coeffs X J M d) (b : X × J → ℂ)
    (hu : Narrow w x)
    (hx : ∀ i, ‖bus τ (by omega : 1 ≤ d) b (basis (fun _ => 0) x) i‖ ≤ 1) :
    Receipt V lib N M d D G δ (bus τ (by omega : 1 ≤ d) b (basis (fun _ => 0) x))
      (bus τ (by omega) b (basis (fun j => h * clock τ j) x))
      (L^3 * credit M L r t a) (Real.exp (-((3:ℝ))*L)) := by
  have hL := (QueryPulseThreshold.base hl).1
  have hd' : (d : ℝ) ≤ Real.exp L := (Nat.cast_le.mpr hj).trans hD
  let f := fun j => h * clock τ j
  have hs := legal hh hc
  have hh' : ∀ j, f j ∈ Set.Icc (-1:ℝ) 0 := fun j => ⟨(hs j).1,(hs j).2.1⟩
  obtain ⟨p,n,_,_,hi',hacc⟩ :=
    (TwoGroupsCoherent.coherent (by norm_num : (0:ℝ) ≤ 4)).choose_spec.2 L
      (by exact_mod_cast (show 1 ≤ L by omega))
  obtain ⟨_,hin,hcount⟩ := hi' (-1) (by constructor <;> norm_num)
  let l := program n p (-1)
  have hlen : l.length ≤ L^3 := by
    have he := hcount.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
    rw [show (L:ℝ)*(L:ℝ)^2 = (L:ℝ)^3 by ring] at he
    have hnat : (l.length:ℝ) ≤ (L:ℝ)^3 := he
    exact_mod_cast hnat
  have hor : Allowed f w l (basis (fun _ => 0) x) := by
    intro k
    exact QueryNarrow.all_queries f hh' n p (x k) (hu k)
  have hrun := script (lib:=Guard (book V N M d D G)) (H:=cap M G)
    (B:=credit M L r t a) (F:=credit M L r t a) (δ:=Real.exp (-((4:ℝ))*L))
    hτ hd (clock τ) hh hs
    (fun _ e u b h₁ h₂ => forward hd hl hn hM hm hMD hw hj hD ht hG hi ha hf e
      hτ hc u b h₁ h₂)
    l hin (basis (fun _ => 0) x) b hor hx
  have hfinal := hrun.trans (corrected (n:=n) (p:=p) (A:=4) (L:=L)
    hτ hd f (fun j => (hi' _ (hh' j)).1) b x hx (fun k i =>
      (hacc J (fun _ => k.val.val) (fun _ => d) f hh'
        (fun _ => (Nat.cast_le.mpr (Nat.le_of_lt_succ k.val.isLt)).trans hm)
        (fun _ => hd')).2 (x k i)))
  have he := QueryPulse.segment_tolerance hL hlen h24 (3:ℝ)
  rw [show (3:ℝ)+1 = 4 by norm_num,add_comm] at he
  have hg : l.length * credit M L r t a + 0 ≤ L^3 * credit M L r t a :=
    Nat.mul_le_mul_right _ hlen
  exact receipt hi (by omega) hj (hfinal.mono hg hg le_rfl he)

end FourierSchur.RetainedRegisters

end
end

-- Main Physical Budget
section

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model QueryPhysical RetainedRegisters
open InteractionLayerGeneral (target dilation analytic multiplier factor device sizeRate)
open InteractionLayerLedger (priceBound Guard)
open QueryPulseThreshold (pulseDegree)
variable {L M d D r t a G N n b : ℕ} {A C δ ε : ℝ}

def power (r t : ℕ) := pulseDegree target 1 (r+1) + 4*(4*(2*t)+51) + 18
def total (r t : ℕ) := 2*(1 + 3 + 2*t + power r t)

theorem book_bound (hL : 88 ≤ L) (hA : dilation A C ≤ L)
    (ha : a ≤ L^t) (r M : ℕ) :
    let H := analytic A C L
    4 * (H^3 * credit M H (r+1) (2*t) a) ≤ M * L^total r t := by
  intro H
  have hl : L ≤ H := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hp : 0 < H := by omega
  have ha' : a ≤ H^(2*t) := ha.trans ((Nat.pow_le_pow_left hl t).trans
    (Nat.pow_le_pow_right hp (by omega)))
  have hH : H ≤ L^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hA
  change 4 * (H^3 * (22*a*(M*H^power r t))) ≤ _
  calc
    _ = M * (88 * H^3 * a * H^power r t) := by ring
    _ ≤ M * (H^1 * H^3 * H^(2*t) * H^power r t) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_right
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by rw [pow_one]; omega)) ha'
    _ = M * H^(1+3+2*t+power r t) := by rw [pow_add H (1+3+2*t),pow_add H (1+3),pow_add H 1 3]
    _ ≤ M * L^total r t := by
      rw [total,pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH _)

theorem tolerance (A C : ℝ) (L : ℕ) :
    Real.exp (-(3:ℝ)*analytic A C L) ≤ Real.exp (-A*L) := by
  obtain ⟨_,h,_,_,_⟩ := InteractionLayerGeneral.clock A C 0 L
  rw [Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
  exact h.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))

def Exact (V : ℕ → Σ n, Circuit n) (lib : Library) (N M d D G : ℕ)
    (δ : ℝ) {X : Type} {n : ℕ} (x y : X → Space n) (b : ℕ) (ε : ℝ) : Prop :=
    ∃ m, ∃ hn : n ≤ m, m ≤ n+b ∧
    ∃ c : Circuit m, ∃ k ≤ b, ∃ ks : List ℕ, ks.length ≤ ks.sum ∧ ks.sum ≤ b ∧
      (∀ K ∈ ks, 0 < K ∧ K ≤ M ∧ (K:ℝ)/D ≤ (M:ℝ)/d) ∧
      Billed (Extended (Guard (InteractionLayerGeneral.Legal V lib N M d D G δ))) c k ks ∧
      Billed (Extended (Guard (InteractionLayerGeneral.Legal V lib N M d D G δ))) (dagger c) k ks.reverse ∧
      ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hn (y i)‖ ≤ ε ∧
        ‖run (dagger c) (ReachPad hn (y i)) - ReachPad hn (x i)‖ ≤ ε

theorem room {V : ℕ → Σ n, Circuit n} {lib : Library} {X : Type}
    {x y : X → Space n} {b' : ℕ} {ε' : ℝ}
    (hx : Receipt V lib N M d D G δ x y b ε) (h : 4*b ≤ b') (he : ε ≤ ε') :
    Exact V lib N M d D G δ x y b' ε' := by
  obtain ⟨m,hn,hw,c,k,hk,ks,hl,hs,hK,hc,hd,hf⟩ := hx
  exact ⟨m,hn,by omega,c,k,by omega,ks,hl,hs.trans h,hK,hc,hd,
    fun i => ⟨(hf i).1.trans he,(hf i).2.trans he⟩⟩

end FourierSchur.MainPhysical.Digital

end
end

-- Interaction Layer General Bank
section

/-! The concrete states at the two faces of the loaded alphabet pulse.
These definitions expose the padded slot order and every tag. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext QueryPhysical
open InteractionLayerShare (Positive FullFamily collect ordering inflate sizes live_sizes)
open InteractionLayerLink (Branch Strips full phased lift_level lift_regular lift_static
    static_of_cut grow_sector extend_evolution)
open InteractionLayerEvolve (cutWidth cutFrame clocks)
open QuerySegmentsRotation (source)
open QuerySegmentsTemplate (sector)
open QueryCutLevel (Level)
open InteractionLayerWire (hamiltonian)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {M d D w N G R m t n : ℕ} {V : CircuitPrinter.Family} {lib : Library}
  {X : Type} {δ : ℝ} {x y : FullFamily M d X}

def cutState (N : ℕ) (hd : 1 ≤ d) (hm : m ≤ Nat.clog 2 d)
    (rs : Strips M d) (τ : Positive M → ℝ) (tag : X × Positive M → Bits n)
    (a : X → ℂ) (x : FullFamily M d X) :=
  let ho := Slot.ordered_perm M (Slot.widthsAt_perm hd hm)
  let enc := Slot.realize (Slot.bits N) (cutWidth n M d)
    (Slot.orderedNodup M (Slot.widthsAt_valid hd hm).1) ho
  collect a fun z => enc (cutFrame (Slot.bits N) (clocks (τ z.2)) (ordering M) (full rs z.2)
    m (sizes d m) (tag z) (inflate hd z.2.val (x z.2 z.1)))

theorem cut_pulse (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t)
    (hd : 1 ≤ d) (hD : d ≤ D) (hw : w ≤ D) (hm : m ≤ Nat.clog 2 d)
    {rs : Strips M d} (hl : ∀ k, Level m (rs k)) {τ : Positive M → ℝ} {j : Fin 3}
    (hb : ∀ k, Branch D w j (rs k) (τ k) (x k) (y k))
    (tag : X × Positive M → Bits n) (a : X → ℂ) :
    Pointwise (Slot.depthGrid V t N D M d m (cutWidth n M d))
      (cutState N hd hm rs τ tag a (phased rs j x))
      (cutState N hd hm rs τ tag a (phased rs j y))
      (QueryPhysical.accuracy (Slot.bits N) M d D δ) := by
  have hs (z : X × Positive M) :
      ∃ u : QueryFlow.Sector (QuerySegmentsTemplate.sector (ordering M) (full rs z.2) w),
        QueryFlow.embed (ordering M) _ u =
        inflate hd z.2.val (phased rs j x z.2 z.1) := by
    obtain ⟨v,hv⟩ := (hb z.2).initial z.1
    obtain ⟨u,hu⟩ := grow_sector (rs:=rs z.2) (w:=w) hd z.2.val (source z.2.val.val) v
    exact ⟨u,hu.trans (congrArg (inflate hd z.2.val) hv)⟩
  choose u hu using hs
  have ht (z : X × Positive M) :
      QueryPrecision.evolution (hamiltonian (full rs z.2)) D (τ z.2)
        (QueryFlow.embed (ordering M) _ (u z)) =
        inflate hd z.2.val (phased rs j y z.2 z.1) := by
    rw [hu]
    exact (extend_evolution (rs:=rs z.2) hd z.2.val (hb z.2).valid.1 D (τ z.2)
      (phased rs j x z.2 z.1)).symm.trans
        (congrArg (inflate hd z.2.val) ((hb z.2).result z.1))
  have hp := Slot.depth_fixed hi hg hd hD hm (fun _ : X × Positive M => ordering M)
    (rs:=fun z => full rs z.2)
    (fun z => lift_level (k:=z.2.val) (hl z.2))
    (fun z => ⟨lift_regular (k:=z.2.val) (hb z.2).valid.1,
      lift_static (k:=z.2.val) (static_of_cut (hb z.2).valid)⟩)
    (fun z => live_sizes (lift_level (k:=z.2.val) (hl z.2)))
    hw (fun z => τ z.2) (fun z => (hb z.2).clock) tag u a
  simp only [ht] at hp
  simp only [hu] at hp
  exact shipment hp

end FourierSchur.InteractionLayerGeneral

end
end

-- Interaction Layer General Turn
section

/-! Pulse action after loading an enabled rotation. Both endpoints use
exactly the digit, side and hop mask from the public address. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext QueryPhysical
open InteractionLayerShare (Positive FullFamily collect ordering inflate)
open InteractionLayerRoute (fullFrame rotating)
open InteractionLayerAddress (readKeys)
open InteractionLayerCommon (index)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {M d D w N G R m t n : ℕ} {V : CircuitPrinter.Family} {lib : Library}
  {X : Type} {δ τ : ℝ} {x y : FullFamily M d X}

def turnState (N : ℕ) (hd : 1 ≤ d) (g e j : ℕ) (b : Bool) (en : ℕ → Bool)
    (τ : ℝ) (tag : X × Positive M → Bits n) (a : X → ℂ) (x : FullFamily M d X) :=
  let enc := Slot.realize (Slot.bits N) n (Slot.orderedNodup M (Slot.two_nodup d d))
    (Slot.ordered_one M d)
  collect a fun z =>
    enc (fullFrame (Slot.bits N) (fun _ => if en z.2.val.val then -τ else 0)
      (readKeys (ordering M) e b (index g j) (en z.2.val.val) z.2.val)
      (ordering M) ⟨0,hd⟩ (fun _ => false) (tag z) (inflate hd z.2.val (x z.2 z.1)))

theorem turn_pulse (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t)
    (hd : 1 ≤ d) (hD : d ≤ D) (hw : w ≤ D)
    {g e j : Fin (bandCount M)} {b : Bool} {en : ℕ → Bool}
    (h : ∀ k : Positive M, RegisterBus.Fired D w m (g,.inl (b,e,j))
      (en k.val.val) τ (x k) (y k)) (tag : X × Positive M → Bits n) (a : X → ℂ) :
    Pointwise (Slot.depthGrid V t N D M d 0 n)
      (turnState N hd g.val e.val j.val b en τ tag a x)
      (turnState N hd g.val e.val j.val b en τ tag a y)
      (QueryPhysical.accuracy (Slot.bits N) M d D δ) := by
  obtain ⟨r,hr⟩ := RegisterBus.turn_rows h hd
  have hc := Slot.shared_turns hi (Nat.mul_le_mul_left M hg) hd hD
    (fun _ : X × Positive M => ordering M) ⟨0,hd⟩ (fun z => (r z.2).t) (fun z => (r z.2).ht)
    (q:=fun _ => 2^g.val) (w:=fun _ => w) (c:=fun _ => b)
    (P:=fun z => (r z.2).P) (Q:=fun z => (r z.2).Q)
    (fun z => (r z.2).pulse) (fun z => (r z.2).side) (fun _ => hw) tag
    (fun z => inflate hd z.2.val (x z.2 z.1)) (fun z => (r z.2).safe z.1) a
  simp only [← fun k => (r k).result] at hc
  simp only [rotating,← fun k => (r k).key,fun k => (hr k).1,fun k => (hr k).2] at hc
  rw [Slot.depthGrid_root _ _ _ _ _ _ hd]
  exact shipment hc

end FourierSchur.InteractionLayerGeneral

end
end

-- Circuit Printer Lane Lift
section

/-! Placing the active plane in a larger control word commutes with
clean padding and preserves the spectator coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model Control ShuffleLift InteractionLayerNext
open NandCompiler (ket join zeros clean_ket)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow uniform_place binary_k)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open scoped Classical
variable {a b i m n t : ℕ}

def padded (x : Bits n) (j : Fin m) := if h : j.val < n then x ⟨j.val,h⟩ else false

def clear (τ : Bits a) (i j : Fin a) := if j = i then false else τ j

theorem pad_join (τ : Bits a) (x : Bits n) (j : Fin m) :
    padded (join τ x) j = if h : j.val < a then τ ⟨j.val,h⟩
      else if hx : j.val < a+n then x ⟨j.val-a,by omega⟩ else false := by
  unfold padded
  split_ifs with h ha hb <;> try omega
  · exact NandCompiler.join_left τ x ⟨j.val,ha⟩
  · have he : (⟨j.val,h⟩ : Fin (a+n)) =
        NandCompiler.right a n ⟨j.val-a,by omega⟩ := by
      apply Fin.ext
      change j.val = a+(j.val-a)
      omega
    rw [he,NandCompiler.join_right]
  · rfl

theorem pad_insert (s : Bool) (x : Bits (b+n)) (j : Fin m) :
    padded (Control.pack (spliceLayout b n) (fun _ => s) x) j =
      if h : j.val < b then x ⟨j.val,by omega⟩
      else if he : j.val = b then s
      else if h' : j.val < b+(1+n) then x ⟨j.val-1,by omega⟩ else false := by
  unfold padded
  by_cases h : j.val < b
  · rw [dif_pos h,dif_pos (by omega : j.val < b+(1+n))]
    have he : (⟨j.val,by omega⟩ : Fin (b+(1+n))) =
        spliceLayout b n (.inl ⟨j.val,by omega⟩) := by
      apply Fin.ext
      change j.val = if j.val < b then j.val else j.val+1
      rw [if_pos h]
    rw [he,pack_left]
  rw [dif_neg h]
  by_cases he : j.val = b
  · rw [dif_pos he,dif_pos (by omega : j.val < b+(1+n))]
    have hi : (⟨j.val,by omega⟩ : Fin (b+(1+n))) = spliceLayout b n (.inr 0) :=
      Fin.ext he
    rw [hi,pack_right]
  rw [dif_neg he]
  by_cases hj : j.val < b+(1+n)
  · rw [dif_pos hj,dif_pos hj]
    have hi : (⟨j.val,hj⟩ : Fin (b+(1+n))) =
        spliceLayout b n (.inl ⟨j.val-1,by omega⟩) := by
      apply Fin.ext
      change j.val = if j.val-1 < b then j.val-1 else j.val-1+1
      split <;> omega
    rw [hi,pack_left]
  rw [dif_neg hj,dif_neg hj]

theorem place_bits (τ : Bits a) (x : Bits (b+n)) (k : Fin a) (hw : b+(1+n) ≤ m) :
    Control.pack (wiring a b k.val m) (clear τ k)
      (padded (Control.pack (spliceLayout b n) (fun _ => τ k) x)) =
    padded (join τ x) := by
  funext j
  obtain ⟨j,rfl⟩ := (wiring a b k.val m).surjective j
  cases j with
  | inl j =>
    rw [pack_left,pad_join,pad_insert]
    simp only [wiring_active,index,if_pos (show k.val < a ∧ b < m by omega)]
    split_ifs <;> first | omega | rfl | (congr 1; apply Fin.ext; dsimp; omega)
  | inr j =>
    rw [pack_right,pad_join]
    simp only [wiring_idle,rest,clear]
    split_ifs <;> first | omega | rfl

theorem place_vector (τ : Bits a) (x : Space (b+n)) (k : Fin a)
    (hw : b+(1+n) ≤ m) (ha : a+(b+n) ≤ a+m) :
    slot (wiring a b k.val m) (clear τ k) (ReachPad hw (insert b n (τ k) x)) =
      ReachPad ha (RectShift.front τ x) := by
  rw [← NandCompiler.expand x]
  simp only [insert,RectShift.front,map_sum,map_smul]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hf := RectShift.front_ket τ y
  unfold RectShift.front at hf
  rw [hf,slot_ket,ReachPad_ket,ReachPad_ket,slot_ket]
  exact congrArg (fun v => x y • ket v) (place_bits τ y k hw)

end FourierSchur.CircuitPrinter.Planes

end
end

-- Retained Registers Prefix
section

/-! Exact preservation of the selected qubit during the middle circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model InteractionLayerNext ShuffleLift CircuitPrinter.Planes
variable {n m : ℕ} {X : Type} {c : Σ l, Circuit l}
    {x : X → Space n} {y : X → Space m} {ε : ℝ}

theorem spectator (s : Bool) (h : PortAction c.2 x y ε) :
    PortAction (attach 1 0 1 c).2
      (fun i => RectShift.front (fun _ : Fin 1 => s) (x i))
      (fun i => RectShift.front (fun _ : Fin 1 => s) (y i)) ε := by
  rw [attach_one]
  obtain ⟨hn,hm,he⟩ := h
  refine ⟨Nat.add_le_add_left hn 1,Nat.add_le_add_left hm 1,?_⟩
  intro I inst f a
  obtain ⟨hn',hm'⟩ := he I f a
  dsimp only [RectShift.front]
  simp only [← map_smul,← map_sum,LinearIsometry.norm_map]
  refine ⟨hn',?_⟩
  rw [Reach.pad_front hn,Reach.pad_front hm,slot_run,← map_sub,LinearIsometry.norm_map]
  exact hm'

end FourierSchur.RetainedRegisters

end
end

-- Interaction Layer General Sweep
section

/-! Chronological execution with separate public and device lengths.
The third argument to the pulse counter is the fixed time degree.
The case p = 10 is definitionally the original loop printer. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open EffectiveLibraryBits (Fast)
open SmallUniform (nprod npow)
open scoped Classical

def iterations (N p : ℕ) := InteractionLayerLedger.cycles N p (1+4)

def sweep (U : Family) (p s z : ℕ) :=
  let q := requestOf z
  slab U (reqM q * reqN q ^ s) (reqN q ^ 6) (iterations (reqN q) p)
    (bandSize (reqM q) (reqd q)) z

def script (U : Family) (p s q : ℕ) :=
  stream (reqM q*reqN q^s) (visitCount (reqN q)) (issue (sweep U p s) q)

def mountedScript (A U : Family) (p s q : ℕ) :=
  chain (chain (A q) (script U p s q)) (Slot.undoCall (A q))

def emitter (A U : Family) (p s : ℕ) := dispatch (mountedScript A U p s)

theorem original (A U : Family) (s : ℕ) :
    emitter A U 10 s = machine A U s := rfl

theorem sweep_at (U : Family) (p s N M d w D a b i j : ℕ) :
    let q := request N M d w D a b
    sweep U p s (placeKey q i j) =
      slab U (M*N^s) (N^6) (iterations N p) (bandSize M d) (placeKey q i j) := by
  simp only [sweep,requestOf,placeKey,Nat.unpair_pair,reqM_request,reqN_request,reqd_request]

variable {A U V : Family} {p s N M d w D a b H B : ℕ} {J : ℝ} {lib : Library}

theorem sweep_printed (hu : Printed U) (p s : ℕ) : Printed (sweep U p s) := by
  let w := fun z => reqM (requestOf z) * reqN (requestOf z) ^ s
  let r := fun z => reqN (requestOf z) ^ 6
  let c := fun z => iterations (reqN (requestOf z)) p
  let b := fun z => bandSize (reqM (requestOf z)) (reqd (requestOf z))
  have hm := reqM_fast.comp requestOf_fast
  have hn := reqN_fast.comp requestOf_fast
  have hw : Fast w := nprod hm (npow hn s)
  have hr : Fast r := npow hn 6
  have hc : Fast c := npow hn (QueryPulseThreshold.pulseDegree (1+4+6) 1 p)
  have hb : Fast b := bandSize_fast hm (reqd_fast.comp requestOf_fast)
  let f := loop (fun z => w (requestOf z)) (fun z => b (requestOf z)) U
  have hf : Printed f := loop_printed (hw.comp requestOf_fast) (hb.comp requestOf_fast) hu
  let g := loop (fun z => w z.unpair.1) (fun z => c z.unpair.1) f
  have hg : Printed g :=
    loop_printed (hw.comp TMPair.unpair.fst) (hc.comp TMPair.unpair.fst) hf
  have he : sweep U p s = loop w r g := by
    funext z
    simp only [sweep,slab,g,f,loop,w,r,c,b,requestOf,Nat.unpair_pair]
  rw [he]
  exact loop_printed hw hr hg

theorem script_printed (hu : Printed U) (p s : ℕ) : Printed (script U p s) := by
  let F := fun z : ℕ => issue (sweep U p s) z.unpair.1 z.unpair.2
  have hf : Printed F := issue_printed (sweep_printed hu p s) TMPair.unpair.fst TMPair.unpair.snd
  let w := fun q => reqM q*reqN q^s
  let r := fun q => visitCount (reqN q)
  have he : script U p s = loop w r F := by
    funext q
    simp only [script,loop,w,r,F,Nat.unpair_pair]
  rw [he]
  exact loop_printed (nprod reqM_fast (npow reqN_fast s)) (visitCount_fast reqN_fast) hf

theorem emitter_printed (ha : Printed A) (hu : Printed U) (p s : ℕ) :
    Printed (emitter A U p s) :=
  dispatch_printed (chain_printed (chain_printed ha (script_printed hu p s))
    (Slot.undoCall_printed ha))

theorem issue_width (U : Family) (p s N M d w D a b r : ℕ) :
    (issue (sweep U p s) (request N M d w D a b) r).1 = M*N^s+1 := by
  simp only [issue,Slot.selectCall_width,sweep_at,slab,stream]

def Bill (V U : Family) (lib : Library) (H p N M d w D a b s B : ℕ) (J : ℝ) :=
  ∀ i j, ∀ r < N^6, ∀ c < iterations N p, ∀ k < bandSize M d,
    let v := U (itemKey (request N M d w D a b) i j r c k)
    v.1 ≤ M*N^s+1 ∧ ∃ l, Trace V lib H M d D B J v l

def cost (N M d p s B : ℕ) :=
  let w := M*N^s
  CircuitPrinter.fee w (visitCount N) (slabFee w (N^6) (iterations N p) (bandSize M d) B)

theorem bill_script (h : Bill V U lib H p N M d w D a b s B J) :
    ∃ l, Trace V lib H M d D (cost N M d p s B) J
      (script U p s (request N M d w D a b)) l := by
  simp only [script,reqN_request,reqM_request,cost]
  refine stream_trace (fun r _ => ⟨(issue_width U p s N M d w D a b r).le,?_⟩)
  let i := indexI (pLevel N) r
  let j := indexJ (pLevel N) r
  obtain ⟨l,hl⟩ := slab_trace (h i j)
  refine ⟨if adjoint r then l.reverse else l,?_⟩
  simp only [issue,sweep_at,reqN_request]
  exact hl.selectCall (barred j r) (adjoint r)

end FourierSchur.InteractionLayerGeneral

end
end

-- Circuit Printer Bill
section

/-! The polynomial price includes all repeated marker gates. The
physical device latency remains independent of the polynomial. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerLedger.Comb (Band enumerate)

open QueryPhysical
open InteractionLayerLedger.Comb (band_price)

def degree := QueryPulseThreshold.pulseDegree (1+4+6) 1 10
def tariff (s : ℕ) := (((s+8+2)+degree+2)+6+2)+3+2
def rank (s : ℕ) := tariff s+1

variable {s e a N M d w D x y B r G R t : ℕ} {V A U : Family} {lib : Library} {δ : ℝ}

theorem fee_bound (hn : 4 ≤ N) (hm : 1 ≤ M)
    (hw : w ≤ M*N^e) (hr : r ≤ N^a) (hb : B ≤ M*N^e) :
    fee w r B ≤ M*N^(e+a+2) := by
  have h₁ : 1 ≤ M*N^e := Nat.mul_pos hm (Nat.pow_pos (by omega))
  have h₂ : M*N^e ≤ M*N^e * N^a := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have h₃ : 7 ≤ N^2 := (by decide : 7 ≤ 4^2).trans (Nat.pow_le_pow_left hn 2)
  have hc : w+1+(B+2) ≤ M*N^e*5 := by omega
  have hp := Nat.mul_le_mul hr hc
  rw [show N^a*(M*N^e*5) = M*N^e*N^a*5 by ring] at hp
  calc
    fee w r B ≤ M*N^e*N^a*7 := by unfold fee; omega
    _ ≤ M*N^e*N^a*N^2 := Nat.mul_le_mul_left _ h₃
    _ = _ := by rw [pow_add N (e+a),pow_add N e]; ring

theorem lift_bound (hm : 0 < N) {k : ℕ} (h : s ≤ k) : M*N^s ≤ M*N^k :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm h)

theorem core_bound (hi : Installed V lib N M D G R δ)
    (hd : 0 < d) (hD : d ≤ D) (hm : (M:ℝ) ≤ Real.exp N)
    (hd' : (d:ℝ) ≤ Real.exp N) (hp : phaseCeiling ≤ N) (s : ℕ) :
    coreFee N M d s (M*N^s) ≤ M*N^tariff s := by
  have hN := (QueryPulseThreshold.base hi.1).1
  have hn : 0 < N := by omega
  have hM := (hi.2.2.1 d hd hD).sites
  have hk : bandSize M d ≤ N^8 := (size_eq M d).trans_le
    (band_price (A:=(1:ℝ)+4) (r:=10) hi.1 hm hd')
  have ht : ticks N ≤ N^degree := le_rfl
  have hr : N^6 ≤ N^6 := le_rfl
  have h₁ := fee_bound (w:=M*N^s) (e:=s) hN hM le_rfl hk le_rfl
  have h₂ := fee_bound hN hM (lift_bound hn (by omega : s ≤ s+8+2)) ht h₁
  have h₃ := fee_bound hN hM (lift_bound hn (by omega : s ≤ s+8+2+degree+2)) hr h₂
  exact fee_bound (a:=3) (e:=s+8+2+degree+2+6+2) hN hM
    (lift_bound hn (by omega)) (visitCount_bound hp) h₃

theorem rank_ge (s : ℕ) : s ≤ rank s := by unfold rank tariff; omega
theorem rank_min (s : ℕ) : 3 ≤ rank s := by unfold rank tariff; omega

def cap (M D N s : ℕ) := max 1 ((M:ℝ)/D)*(N:ℝ)^s

theorem cap_bound (hN : 4 ≤ N) (hs : s ≤ e) : cap M D N s ≤ cap M D N e := by
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (by exact_mod_cast (by omega : 1 ≤ N)) hs) (by positivity)

theorem mounted_bound (hi : Installed V lib N M D G R δ)
    (hd : 0 < d) (hD : d ≤ D) (hm : (M:ℝ) ≤ Real.exp N)
    (hd' : (d:ℝ) ≤ Real.exp N) (hp : phaseCeiling ≤ N)
    (ha : Trace V lib N M d D (M*N^s) (cap M D N s) (A (request N M d w D x y)) [])
    (hu : ItemTrace V U lib N M d w D x y s (M*N^s) (cap M D N s)) :
    ∃ l, Trace V lib N M d D (M*N^rank s) (cap M D N (rank s))
      (mounted A U s (request N M d w D x y)) l := by
  have hN := (QueryPulseThreshold.base hi.1).1
  have he := core_bound hi hd hD hm hd' hp s
  have hg : M*N^s ≤ M*N^tariff s :=
    lift_bound (by omega) (by unfold tariff; omega)
  obtain ⟨l,hl⟩ := mounted_trace hu ha
  refine ⟨l,hl.mono ?_ (cap_bound hN (rank_ge s))⟩
  calc
    _ ≤ M*N^tariff s * 3 := by omega
    _ ≤ M*N^tariff s * N := Nat.mul_le_mul_left _ (by omega)
    _ = M*N^rank s := by rw [rank,pow_succ,mul_assoc]

theorem pulse_item (n : ℕ → ℕ) (hi : Installed V lib N M D G R δ)
    (hd : 0 < d) (hD : d ≤ D) (hm : (M:ℝ) ≤ Real.exp N) (hg : G ≤ N^t)
    (hn : ∀ i j r c k, n (itemKey (request N M d w D x y) i j r c k) ≤ M*N^t) :
    ItemTrace V (itemPulse V t n) lib N M d w D x y (t+6) (M*N^(t+6)) (cap M D N (t+6)) := by
  intro i j r _ c _ k _
  obtain ⟨l,hl⟩ := (itemPulse_trace (n:=n) hi hd hD hm hg (hn i j r c k)).1
  exact ⟨hl.1.trans (Nat.le_succ _),l,hl⟩

end FourierSchur.CircuitPrinter

end
end

-- Register Bus Schedule TM
section

/-! The selector uses only binary indices. Computing a selected time also
uses the unary input accuracy. No mesh or pulse list is materialized. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RegisterBus.Schedule
open CircuitPrinter InteractionLayerNext
open EffectiveLibraryBits EffectiveLibraryBinary A2TM SmallEraseTM
open SmallUniform (nplus nprod npow max_fast small_of_cap)
open Numerics (natural branch)
variable {α : Type} [Data α] {N M d r c s k : α → ℕ}

theorem both {x y : α → Bool} (hx : Fast x) (hy : Fast y) :
    Fast (fun z => x z && y z) := by
  have h (z : α) : (x z && y z) = if x z then y z else false := by cases x z <;> rfl
  simp only [h]
  exact hx.branch hy (fast_const false)

variable [Timing]

theorem n_fast (hN : Fast N) : Fast (fun z => n (N z)) :=
  npow hN _

theorem fixed (hN : Small N) : Small (fun z => max least (N z)) :=
  small_of_cap (max_fast (fast_const _) hN.binary) ((Small.const least).add hN)
    (fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

theorem prec_small (hN : Small N) : Small (fun z => prec (N z)) := by
  have h (m : ℕ) : prec m = prec 1*m := by
    simp [prec,InteractionLayerLedger.digits,QuerySegmentsLayer.bits,QueryPulse.segmentBits,
      QueryPulse.angleBits,QueryPrecision.bits]
  have he : (fun z => prec (N z)) = (fun z => prec 1 * N z) := funext fun _ => h _
  rw [he]
  exact (Small.const _).mul hN

theorem target_fast (hN : Fast N) (hM : Fast M) (hd : Fast d)
    (hr : Fast r) (hc : Fast c) (hs : Fast s) :
    Fast (fun z => target (N z) (M z) (d z) (r z) (c z) (s z)) := by
  have hg := group_fast hM hd hs
  have he := stage_fast hM hd hs
  have hj := digit_fast hM hd hs
  have hv := nplus hg (fast_const 1)
  have ht := Program.direction_fast 2 hN hv hc
    (fun z => Nat.succ_pos (group (M z) (d z) (s z)))
  have ht' := nprod (nprod (fast_const 3) (n_fast hN)) (PulseTable.total_fast 2 hN hv)
  have hu := Program.direction_fast 2 hN (fast_const 3) hc (fun _ => Nat.succ_pos 2)
  have hu' := nprod (nprod (fast_const 4) (n_fast hN))
    (PulseTable.total_fast 2 hN (fast_const 3))
  have hi := cell_fast hM hd hs
  have hb := nprod (nplus hg (fast_const 2)) (bandLog_small hd).binary
  exact (isTurn_fast hM hd hs).branch
    (both (both (both (nat_lt.comp (he.pair hg))
      (nat_eq.comp (hr.pair (nplus (nprod (CircuitPrinter.arm_fast hM hd hs) hg) he))))
      (nat_lt.comp (hc.pair ht'))) (nat_eq.comp (hj.pair ht)))
    (both (both (both (nat_lt.comp (hi.pair hb))
      (nat_eq.comp (hr.pair (nplus (nprod (fast_const 2) hg) hi))))
      (nat_lt.comp (hc.pair hu'))) (nat_eq.comp ((CircuitPrinter.phase_fast hM hd hs).pair hu)))

theorem active_fast (hN : Fast N) (hM : Fast M) (hd : Fast d)
    (hr : Fast r) (hc : Fast c) (hs : Fast s) (hk : Fast k) :
    Fast (fun z => active (N z) (M z) (d z) (r z) (c z) (s z) (k z)) :=
  both (both (nat_lt.comp ((fast_const 0).pair hk))
    (nat_eq.comp ((bandLog_small hk).binary.pair (group_fast hM hd hs))))
    (target_fast hN hM hd hr hc hs)

omit [Timing] in
theorem T_natural (N : ℕ) : T N = ((38*N:ℕ):ℝ) := by
  norm_num [T,QuerySegments.horizon,A]

theorem value_printable {b : α → ℝ} (hN : Small N) (h₀ : ∀ z, least ≤ N z)
    (hM : Fast M) (hd : Fast d) (hc : Fast c) (hs : Fast s) (hb : Printable b) :
    Printable (fun z => value (N z) (M z) (d z) (c z) (s z) (b z)) := by
  have hp (z : α) : 1 ≤ N z := le_trans (by decide : 1 ≤ 4) (QueryPulseThreshold.base (h₀ z)).1
  have hm (z : α) := mesh (h₀ z)
  have hr := (Small.const 38).mul hN
  have hu (z : α) := (T_natural (N z)).le
  have ht : Printable (fun z => T (N z)) := by
    simp only [T_natural]
    intro idx hf₂
    exact printable_exact (natural hr.binary) hf₂
  have hn := n_fast hN.binary
  intro idx hf₂
  exact branch (isTurn_fast hM hd hs)
    (Program.finite_printable 2 hN hp (group_fast hM hd hs) hc hn ht hb hr hu hm)
    (Program.oscillatory_printable 2 hN hp hc hn ht hb hr hu hm) hf₂

end FourierSchur.RegisterBus.Schedule

end
end
