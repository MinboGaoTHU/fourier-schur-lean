import FourierSchur.Interactions.LedgerNarrow
import FourierSchur.Interactions.PriceChecked
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.Discretization.GridGroverInput
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.CircuitPrimitives.FockUnitaryPulseFull
import FourierSchur.Synthesis.UniformSynthesis
import FourierSchur.SchurTransform.RefinementCircuit
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.Interactions.SharedLayers
import FourierSchur.Gaussian.StatePreparation

-- Row Halving Scale Layer
section

/-! A common enlarged digital precision for every change in Algorithm 5.3.
Calls are in execution order, including the four adjoints in the last
inverse extension. Each changes the alphabet but keeps capacity M. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (Change delta changes deformation)
open InitSchedule (size)
open InitCapacity (factor)
open QueryPulseThreshold (threshold)
variable {L M r v J b N : ℕ} {A C : ℝ}

structure Call where
  change : Change
  D : ℕ
  z : ℝ

def high (M v L j : ℕ) : Call :=
  ⟨⟨M,2*j,v,false⟩,3*(2*j),HalfParams.shift (L^5) j L⟩

def low (M v L j : ℕ) : Call :=
  ⟨⟨M,j,v,true⟩,3*(2*j),HalfParams.shift (L^5) j L⟩

def undo (L r v : ℕ) (c : Change) : Call :=
  ⟨{ c with inverse := !c.inverse }, base L r + v, deformation L r⟩

def loop (L M r v : ℕ) : ℕ → List Call
  | 0 => []
  | j+1 =>
    let s := size (base L r) j
    high M v L s :: low M v L s :: loop L M r v j

def calls (L M r v J : ℕ) : List Call :=
  loop L M r v J ++ ((changes L M r (base L r) v).reverse.map (undo L r v))

theorem occurrence (L M r v J : ℕ) (c : Call) :
    c ∈ loop L M r v J ↔
      ∃ i < J, c = high M v L (size (base L r) i) ∨ c = low M v L (size (base L r) i) := by
  induction J with
  | zero => simp [loop]
  | succ n ih =>
    simp only [loop,List.mem_cons,ih]
    constructor
    · rintro (h|h|⟨i,hi,h⟩)
      · exact ⟨n,by omega,Or.inl h⟩
      · exact ⟨n,by omega,Or.inr h⟩
      · exact ⟨i,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      by_cases he : i = n
      · subst i
        exact h.imp_right Or.inl
      exact Or.inr (Or.inr ⟨i,by omega,h⟩)

theorem call_count (L M r v J : ℕ) :
    (calls L M r v J).length = 2*J + 4 := by
  have h : (loop L M r v J).length = 2*J := by
    induction J with
    | zero => rfl
    | succ i ih => simp only [loop,List.length_cons,ih]; omega
  rw [calls,List.length_append,List.length_map,List.length_reverse,h]
  rfl

/-- Conditions for every positive length k ≤ M at the interface of 6.1.
The two bounds involving r also permit aggregation over all levels. -/
def Valid (M r N : ℕ) (c : Call) : Prop :=
  c.change.cap = M ∧ 0 < M ∧ (M:ℝ) ≤ Real.exp N ∧
  r ≤ c.D ∧ M ≤ c.D^2 ∧
  0 < c.change.limit ∧ c.change.limit ≤ c.D ∧
  0 < c.change.alphabet ∧ c.change.alphabet ≤ c.D ∧
  (c.D:ℝ) ≤ Real.exp N ∧ -1 ≤ c.z ∧ c.z ≤ 0 ∧
  c.D * |c.z| ≤ (N:ℝ)^10

def dilation (A C : ℝ) :=
  threshold (A+1+4+6) 1 10 + ⌈2 * factor A C⌉₊ + ⌈C+2⌉₊ + 1

theorem enlarged (A C : ℝ) (hL : 1 ≤ L) :
    let N := dilation A C * L
    threshold (A+1+4+6) 1 10 ≤ N ∧ L ≤ N ∧
    (C+2)*L ≤ N ∧ (2*factor A C)*L ≤ N := by
  dsimp only
  have hf : 1 ≤ dilation A C := by unfold dilation; omega
  have hc : C+2 ≤ (dilation A C : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold dilation; omega))
  have hh : 2*factor A C ≤ (dilation A C : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold dilation; omega))
  rw [Nat.cast_mul]
  exact ⟨(by unfold dilation; omega : threshold (A+1+4+6) 1 10 ≤ dilation A C).trans
    (Nat.le_mul_of_pos_right _ hL),Nat.le_mul_of_pos_left _ hf,
    mul_le_mul_of_nonneg_right hc (by positivity),mul_le_mul_of_nonneg_right hh (by positivity)⟩

theorem halving (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hL : 4 ≤ L) (hN : L ≤ N) (hc : (C+2)*L ≤ N) (hh : (2*factor A C)*L ≤ N)
    (hw : (b:ℝ)+1 ≤ factor A C * L) (he : size (base L r) J + M ≤ 2^b)
    (i : ℕ) (hi : i < J) :
    let j := size (base L r) i
    Valid M r N (high M v L j) ∧ Valid M r N (low M v L j) ∧
    Real.exp (-Real.pi*(high M v L j).z) = InitDecay.parameter (L^5) j L ∧
    Real.exp (-Real.pi*(low M v L j).z) = InitDecay.parameter (L^5) j L := by
  intro j
  obtain ⟨_,_,hr,hp,hv,_⟩ := data h
  have hj : r ≤ j := (Nat.le_add_right r (delta L r)).trans (RowHalving.base_le _ _)
  have hM : (M:ℝ) ≤ Real.exp N :=
    (terminal_scale h ha).1.trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) L]))
  obtain ⟨hz,ht,h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
    RowHalving.parameters hL h.large h.narrow h.area i hi he
  have hD := (RowHalving.dimension h₆ hw).trans (Real.exp_le_exp.mpr hh)
  have hT := h₅.trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hN) _)
  refine ⟨⟨rfl,by omega,hM,hj.trans h₁,h₄,hv,h₃,?_,h₂,hD,hz.1,hz.2,hT⟩,
    ⟨rfl,by omega,hM,hj.trans h₁,h₄,hv,h₃,?_,h₁,hD,hz.1,hz.2,hT⟩,ht,ht⟩
  · change 0 < 2*j
    omega
  · change 0 < j
    omega

theorem valid (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hL : 4 ≤ L) (hw : (b:ℝ)+1 ≤ factor A C * L) (he : size (base L r) J + M ≤ 2^b)
    (c : Call) (hc : c ∈ calls L M r v J) :
    Valid M r (dilation A C * L) c := by
  obtain ⟨_,hn,hk,hh⟩ := enlarged A C (by omega : 1 ≤ L)
  rcases List.mem_append.mp hc with hu | hu
  · obtain ⟨i,hi,hi'⟩ := (occurrence ..).mp hu
    obtain ⟨h₁,h₂,_⟩ := halving h ha hL hn hk hh hw he i hi
    rcases hi' with rfl|rfl
    · exact h₁
    · exact h₂
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
    have hy' := List.mem_reverse.mp hy
    have hx : y.cap = M := by
      simp only [changes,List.mem_cons,List.not_mem_nil,or_false] at hy'
      rcases hy' with rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨_,hs,hb⟩ := terminal_scale h ha
    have he' := RowRecursionPrice.admissible (extension h) hs hn
      (by linarith : (C+1+1)*L ≤ (dilation A C * L:ℕ)) y hy'
    rw [hx] at he'
    exact ⟨hx,he'.1,he'.2.1,hb,he'.2.2⟩

end FourierSchur.RowHalvingScale

end
end

-- Row Halving Scale Rect
section

/-! In the last iteration of Algorithm 5.3 the supplied child is itself
a full rectangular encoder. The capacity equality below removes the min
before invoking the actual lemma for Rect. Both rectangles rely on width-v
Fourier calls with their respective capacities. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (delta width boundary)
open RowRecursionChild (cap Encoder)
open GateBounds (narrow)
open Model RectShift NandCompiler
variable {L M r v : ℕ} {A C : ℝ}

abbrev height (L r : ℕ) := 2*delta L r + delta L r

theorem child_fit (h : Input L M r v) :
    2 ≤ height L r ∧ height L r * width M r v = rect L M r v ∧
    cap M (height L r) (width M r v) = rect L M r v := by
  have hd := (data h).2.2.2.2.2.1
  have e : height L r = 3 * delta L r := by unfold height; omega
  rw [e]
  exact ⟨by omega,rfl,min_eq_right (areas h).2.2.2.2.2.1⟩

theorem rectangles (A C : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, ∃ e : ℕ, ∀ {L M r v : ℕ} {g g' : ℝ}, ∀ h : Input L M r v,
      ((r*v:ℕ):ℝ) ≤ Real.exp (C*L) →
      (narrow Main.data (rect L M r v) v).has g (Real.exp (-(A*L))/80) →
      (narrow Main.data (boundary L M r v) v).has g' (Real.exp (-(A*L))/80) →
      Encoder M (height L r) (width M r v) (le_trans (by decide) (child_fit h).1)
        (3*g+K*(rect L M r v)*(L:ℝ)^e) (Real.exp (-(A*L))) ∧
      Move (fun q : RectEncoder.Label (boundary L M r v) (2*delta L r) (width M r v) =>
            ket (RectEncoder.input q))
        (RectEncoder.output (by have := (data h).2.2.2.2.2.1; omega : 1 ≤ 2*delta L r))
        (3*g'+K*(boundary L M r v)*(L:ℝ)^e) (Real.exp (-(A*L))) := by
  obtain ⟨K,e,he⟩ := RectEncoder.exponential A C hA
  refine ⟨K,e,?_⟩
  intro L M r v g g' h ha hf hf'
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) h.scale
  have hm := (terminal_scale h ha).1
  obtain ⟨_,_,_,_,hb,hr,_⟩ := areas h
  obtain ⟨_,_,_,hw,hv⟩ := cut h
  obtain ⟨hd,hq,hc⟩ := child_fit h
  constructor
  · change Encoder M (height L r) (width M r v) (le_trans (by decide) hd) _ _
    rw [Encoder,hc]
    exact he hq.symm (le_trans (by decide) hd) hw hl ((Nat.cast_le.mpr hr).trans hm)
      (RowRecursionBoundary.narrow_to_boundary hv hf)
  · exact he rfl (by have := (data h).2.2.2.2.2.1; omega : 1 ≤ 2*delta L r)
      hw hl ((Nat.cast_le.mpr hb).trans hm) (RowRecursionBoundary.narrow_to_boundary hv hf')

end FourierSchur.RowHalvingScale

end
end

-- Recursion Node Calls
section

/-! The actual reserve lists from Algorithms 5.2 and 5.3. The inverse
of the latter reverses the two blocks of three Fourier calls. The root
width is clipped individually at the capacity of each recursive call. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace FourierSchur.RecursionNode
open RowRecursionPrice (delta boundary width)
variable {L m W M r v : ℕ}

def Site.requests (L m : ℕ) : Site → List (ℕ × ℕ)
  | .small | .leaf _ _ => []
  | .extend u s w =>
    (RowRecursionPrice.fourier L (min m (s*w)) u w).map fun i => (i.1,w)
  | .perm p w inv =>
    let t := RowHalvingScale.fourier L (min m (p*w)) p w
    if inv then t.reverse else t

def ValidRequests (L W M : ℕ) (xs : List (ℕ × ℕ)) : Prop :=
  (∀ i ∈ xs, 2 ≤ i.1 ∧ i.1 ≤ M ∧ 1 ≤ i.2 ∧ i.2 ≤ W) ∧
  L^5 * (xs.map Prod.fst).sum ≤ 90*M

theorem reverse_requests {xs : List (ℕ × ℕ)} (h : ValidRequests L W M xs) :
    ValidRequests L W M xs.reverse := by
  simpa only [ValidRequests,List.mem_reverse,List.map_reverse,List.sum_reverse] using h

theorem boundary_nontrivial {s : ℕ} (h : RowRecursionPrice.Input L M r s v) :
    2 ≤ boundary L M r v ∧ 2 ≤ RowHalvingScale.rect L M r v := by
  have hr := (RowRecursionPrice.cut_ok h).2.1
  have hv := (RowRecursionPrice.width_ok h).1
  have hx := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hr hv)
  have hy := Nat.mul_le_mul_left 3 (Nat.mul_le_mul hr hv)
  unfold boundary RowHalvingScale.rect
  rw [mul_assoc,mul_assoc 3]
  omega

theorem perm_requests (h : RowHalvingScale.Input L M r v) (hw : v ≤ W) :
    ValidRequests L W M (RowHalvingScale.fourier L M r v) := by
  obtain ⟨_,hb,hs⟩ := RowHalvingScale.six h
  obtain ⟨hx,hy⟩ := boundary_nontrivial (RowHalvingScale.extension h)
  refine ⟨?_,hs⟩
  intro i hi
  obtain ⟨_,hc,he⟩ := hb i hi
  have hv := (RowHalvingScale.data h).2.2.2.2.1
  refine ⟨?_,hc,hv.trans he.ge,he.le.trans hw⟩
  rcases List.mem_append.mp hi with hj|hj
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hj
    exact hy
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hj
    exact hx

theorem row_requests {s : ℕ} (h : RowRecursionPrice.Input L M r s v) (hw : v ≤ W) :
    ValidRequests L W M ((RowRecursionPrice.fourier L M r v).map fun i => (i.1,v)) := by
  obtain ⟨_,hb,hs⟩ := RowRecursionPrice.fourier_budget h
  have hx := (boundary_nontrivial h).1
  constructor
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    refine ⟨?_,(hb a ha).2.2.2,(RowRecursionPrice.scale h).2.2.1,hw⟩
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp ha
    exact hx
  · rw [List.map_map]
    exact hs.trans (Nat.mul_le_mul_right _ (by decide : 36 ≤ 90))

theorem site_requests (hL : 2 ≤ L) (q : Site) (h : q.Valid L m W) :
    ValidRequests L W (q.cap m) (q.requests L m) := by
  cases q with
  | small => simp [Site.requests,ValidRequests]
  | leaf s v => simp [Site.requests,ValidRequests]
  | extend u s v => exact row_requests h.2.2 h.1
  | perm r v b =>
    obtain ⟨_,hw,_,hs,hv,hm⟩ := h
    have hp := perm_requests ⟨hL,hs,hv,hm,min_le_right _ _⟩ hw
    cases b
    · exact hp
    · exact reverse_requests hp

/-- Every occurrence contributes separately, even across repeated sites. -/
theorem total_requests (hL : 2 ≤ L) {xs : List Site}
    (hs : ∀ q ∈ xs, Site.Valid L m W q) :
    ValidRequests L W (load m xs) (xs.flatMap (Site.requests L m)) := by
  induction xs with
  | nil => simp [ValidRequests,load]
  | cons q xs ih =>
    have hp := site_requests hL q (hs q (List.mem_cons_self ..))
    obtain ⟨hu,hv⟩ := ih (fun a ha => hs a (List.mem_cons_of_mem q ha))
    rw [List.flatMap_cons]
    have he : load m (q :: xs) = q.cap m + load m xs := rfl
    rw [he]
    constructor
    · intro a ha
      rcases List.mem_append.mp ha with hg|hg
      · obtain ⟨h₁,h₂,h₃⟩ := hp.1 a hg
        exact ⟨h₁,h₂.trans (Nat.le_add_right ..),h₃⟩
      · obtain ⟨h₁,h₂,h₃⟩ := hu a hg
        exact ⟨h₁,h₂.trans (Nat.le_add_left ..),h₃⟩
    · rw [List.map_append,List.sum_append,mul_add,mul_add]
      exact Nat.add_le_add hp.2 hv

end FourierSchur.RecursionNode

end

-- Interaction Layer Ledger Depth
section

/-! Up to L² alphabet depths per clock tick at the original slot precision.
The exponential slack in the device tolerance pays for the extra depths. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FourierSchur.InteractionLayerLedger
open QueryPhysical QueryPulse QueryPulseThreshold
variable {M r d D t g K G L : ℕ} {A δ : ℝ}

theorem depth_exp {L K : ℕ} (hL : 4 ≤ L) (hK : K ≤ L^2) {A C : ℝ}
    (hM : (M:ℝ) ≤ Real.exp (C*L)) (hr : (r:ℝ) ≤ Real.exp (C*L)) (hd : 0 < D)
    (hδ : δ ≤ Real.exp (-(A+2*C+6)*L)) :
    K * accuracy (QueryPrecision.bits (A+6*C+6) L) M r D δ ≤ Real.exp (-A*L) := by
  have hg : (1:ℝ) ≤ D := by exact_mod_cast hd
  have ha : roundoff (QueryPrecision.bits (A+6*C+6) L) M r D ≤ Real.exp (-(A+2*C+6)*L) := by
    unfold roundoff
    refine (div_le_self (by positivity) hg).trans ?_
    refine (mul_le_mul (QueryPrecision.precision _ _)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul hr hM (by positivity) (by positivity)) 2)
        (by positivity) (by positivity)).trans_eq ?_
    rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hc : (capBill M:ℝ) ≤ 16 * Real.exp (C*L)^2 := by
    have hl : Nat.clog 2 M ≤ M := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
    have h : capBill M ≤ 16 * M^2 := by
      unfold capBill
      rcases M with _|m
      · simp
      nlinarith
    exact (show (capBill M:ℝ) ≤ 16 * M^2 by exact_mod_cast h).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM 2) (by positivity))
  have h₀ : (32:ℝ) ≤ Real.exp (4*L) := by
    calc
      _ ≤ 2^6 := by norm_num
      _ ≤ (Real.exp 1)^6 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        norm_num
        linarith [show (4:ℝ) ≤ L by exact_mod_cast hL]
  have hs : (K:ℝ)*32 ≤ Real.exp (6*L) := by
    have hb : (K:ℝ) ≤ Real.exp (2*L) := by
      refine (show (K:ℝ) ≤ (L:ℝ)^2 by exact_mod_cast hK).trans ?_
      simpa only [Nat.cast_ofNat] using QueryPulse.power_cost L 2
    rw [show (6:ℝ)*L = 2*L+4*L by ring,Real.exp_add]
    exact mul_le_mul hb h₀ (by positivity) (by positivity)
  unfold accuracy
  have hu := (mul_le_mul_of_nonneg_left (add_le_add hδ ha) (Nat.cast_nonneg (α:=ℝ) (capBill M))).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg K)).trans ?_
  calc
    _ = (K:ℝ)*32 * (Real.exp (C*L)^2 * Real.exp (-(A+2*C+6)*L)) := by ring
    _ ≤ Real.exp (6*L) * (Real.exp (C*L)^2 * Real.exp (-(A+2*C+6)*L)) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by
      rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
      congr 1
      ring

theorem depth_price (hL : threshold (A+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (ht : 2 ≤ t) (hG : G ≤ L^t)
    (hg : g ≤ M*L^t) (hK : K ≤ L^2) :
    L^6*(steps L r A*(K*(g+g))) + L^6*(steps L r A*(K*capBill M))*G ≤
      priceBound M L r t A := by
  have hl := (base hL).1
  have hc : capBill M ≤ 2*(L^2*(4*M)) := Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (QueryPulseThreshold.digits hL (by simpa using hM : (M:ℝ) ≤ Real.exp (1*L))).1)
  have h₁ : 10 ≤ L^2 := (by decide : 10 ≤ 4^2).trans (Nat.pow_le_pow_left hl _)
  have hb : g ≤ M*L^t*L^2 := hg.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hp : K*((g+g)+capBill M*G) ≤ M*L^(4*t+12) := by
    calc
      _ ≤ L^2*((M*L^t*L^2+M*L^t*L^2) + 2*(L^2*(4*M))*L^t) :=
        Nat.mul_le_mul hK (Nat.add_le_add (Nat.add_le_add hb hb) (Nat.mul_le_mul hc hG))
      _ = M*L^(t+4)*10 := by rw [pow_add]; ring
      _ ≤ M*L^(t+4)*L^2 := Nat.mul_le_mul_left _ h₁
      _ = M*L^(t+4+2) := by rw [pow_add L (t+4) 2,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  calc
    _ = L^6*(steps L r A*(K*((g+g)+capBill M*G))) := by ring
    _ ≤ L^6*(steps L r A*(M*L^(4*t+12))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
    _ = priceBound M L r t A := by simp only [steps,priceBound,pow_add]; ring

theorem depth_precision (hL : threshold (A+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) (hD : 0 < D)
    (hK : K ≤ L^2) (hδ : δ ≤ Real.exp (-callExponent (A+6) 1 r * L)) :
    ((L^6:ℕ):ℝ) * (2*Real.exp (-(A+6+1)*L)) +
      ((L^6*(steps L r A*(K*capBill M)):ℕ):ℝ) *
        (δ+roundoff (callBits L (A+6) 1 r) M d D) ≤ Real.exp (-A*L) := by
  have hh := depth_exp (A:=A+6+1+pulseDegree (A+6) 1 r) (base hL).1 hK (by simpa using hM : (M:ℝ) ≤ Real.exp (1*L))
    (by simpa using hd : (d:ℝ) ≤ Real.exp (1*L)) hD hδ
  have ht : (steps L r A:ℝ)*(K*accuracy (callBits L (A+6) 1 r) M d D δ) ≤ Real.exp (-(A+6+1)*L) :=
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans
      (call_tolerance (L:=L) (d:=pulseDegree (A+6) 1 r) le_rfl (A+6+1))
  have hu : ((L^6:ℕ):ℝ) * Real.exp (-(A+6)*L) ≤ Real.exp (-A*L) := by
    simpa only [Nat.cast_ofNat] using (call_tolerance (L:=L) (d:=6) le_rfl A)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc,mul_assoc,← mul_add]
  unfold accuracy at ht
  apply le_trans _ hu
  exact mul_le_mul_of_nonneg_left (by linarith [three_errors (base hL).1 (A+6)])
    (Nat.cast_nonneg _)

end FourierSchur.InteractionLayerLedger

end
end

-- Interaction Layer Ledger Wide
section

/-! Up to L⁸ synchronized groups per clock tick at the original slot precision.
The exponential slack in the device tolerance pays for the extra depths. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FourierSchur.InteractionLayerLedger
open QueryPhysical QueryPulse QueryPulseThreshold
variable {M r d D t g K G L : ℕ} {A δ : ℝ}

theorem wide_exp {L K : ℕ} (hL : 4 ≤ L) (hK : K ≤ L^8) {A C : ℝ}
    (hM : (M:ℝ) ≤ Real.exp (C*L)) (hr : (r:ℝ) ≤ Real.exp (C*L)) (hd : 0 < D)
    (hδ : δ ≤ Real.exp (-(A+2*C+6)*L)) :
    K * accuracy (QueryPrecision.bits (A+6*C+6) L) M r D δ ≤ Real.exp (-A*L) := by
  have hg : (1:ℝ) ≤ D := by exact_mod_cast hd
  have ha : roundoff (QueryPrecision.bits (A+6*C+6) L) M r D ≤ Real.exp (-(A+2*C+6)*L) := by
    unfold roundoff
    refine (div_le_self (by positivity) hg).trans ?_
    refine (mul_le_mul (QueryPrecision.precision _ _)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul hr hM (by positivity) (by positivity)) 2)
        (by positivity) (by positivity)).trans_eq ?_
    rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hc : (capBill M:ℝ) ≤ 16 * Real.exp (C*L)^2 := by
    have hl : Nat.clog 2 M ≤ M := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
    have h : capBill M ≤ 16 * M^2 := by
      unfold capBill
      rcases M with _|m
      · simp
      nlinarith
    exact (show (capBill M:ℝ) ≤ 16 * M^2 by exact_mod_cast h).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM 2) (by positivity))
  have h₀ : (32:ℝ) ≤ Real.exp (2*L) := by
    calc
      _ ≤ 2^6 := by norm_num
      _ ≤ (Real.exp 1)^6 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        norm_num
        linarith [show (4:ℝ) ≤ L by exact_mod_cast hL]
  have hs : (K:ℝ)*32 ≤ Real.exp (6*L) := by
    have hb : (K:ℝ) ≤ Real.exp (4*L) := by
      have hx : (L:ℝ) ≤ Real.exp (L/2) := by
        rw [show (L:ℝ)/2 = L/4+L/4 by ring, Real.exp_add]
        have hy := Real.add_one_le_exp ((L:ℝ)/4)
        have hz := pow_le_pow_left₀ (show 0 ≤ (L:ℝ)/4+1 by positivity) hy 2
        nlinarith [sq_nonneg ((L:ℝ)/4 - 1)]
      refine (show (K:ℝ) ≤ (L:ℝ)^8 by exact_mod_cast hK).trans
        ((pow_le_pow_left₀ (by positivity) hx 8).trans_eq ?_)
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
      ring
    rw [show (6:ℝ)*L = 4*L+2*L by ring,Real.exp_add]
    exact mul_le_mul hb h₀ (by positivity) (by positivity)
  unfold accuracy
  have hu := (mul_le_mul_of_nonneg_left (add_le_add hδ ha) (Nat.cast_nonneg (α:=ℝ) (capBill M))).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg K)).trans ?_
  calc
    _ = (K:ℝ)*32 * (Real.exp (C*L)^2 * Real.exp (-(A+2*C+6)*L)) := by ring
    _ ≤ Real.exp (6*L) * (Real.exp (C*L)^2 * Real.exp (-(A+2*C+6)*L)) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by
      rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
      congr 1
      ring

theorem wide_price (hL : threshold (A+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (ht : 2 ≤ t) (hG : G ≤ L^t)
    (hg : g ≤ M*L^t) (hK : K ≤ L^8) :
    L^6*(steps L r A*(K*(g+g))) + L^6*(steps L r A*(K*capBill M))*G ≤
      priceBound M L r t A := by
  have hl := (base hL).1
  have hc : capBill M ≤ 2*(L^2*(4*M)) := Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (QueryPulseThreshold.digits hL (by simpa using hM : (M:ℝ) ≤ Real.exp (1*L))).1)
  have h₁ : 10 ≤ L^2 := (by decide : 10 ≤ 4^2).trans (Nat.pow_le_pow_left hl _)
  have hb : g ≤ M*L^t*L^2 := hg.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hp : K*((g+g)+capBill M*G) ≤ M*L^(4*t+12) := by
    calc
      _ ≤ L^8*((M*L^t*L^2+M*L^t*L^2) + 2*(L^2*(4*M))*L^t) :=
        Nat.mul_le_mul hK (Nat.add_le_add (Nat.add_le_add hb hb) (Nat.mul_le_mul hc hG))
      _ = M*L^(t+10)*10 := by rw [pow_add]; ring
      _ ≤ M*L^(t+10)*L^2 := Nat.mul_le_mul_left _ h₁
      _ = M*L^(t+10+2) := by rw [pow_add L (t+10) 2,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  calc
    _ = L^6*(steps L r A*(K*((g+g)+capBill M*G))) := by ring
    _ ≤ L^6*(steps L r A*(M*L^(4*t+12))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
    _ = priceBound M L r t A := by simp only [steps,priceBound,pow_add]; ring

theorem wide_precision (hL : threshold (A+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) (hD : 0 < D)
    (hK : K ≤ L^8) (hδ : δ ≤ Real.exp (-callExponent (A+6) 1 r * L)) :
    ((L^6:ℕ):ℝ) * (2*Real.exp (-(A+6+1)*L)) +
      ((L^6*(steps L r A*(K*capBill M)):ℕ):ℝ) *
        (δ+roundoff (callBits L (A+6) 1 r) M d D) ≤ Real.exp (-A*L) := by
  have hh := wide_exp (A:=A+6+1+pulseDegree (A+6) 1 r) (base hL).1 hK (by simpa using hM : (M:ℝ) ≤ Real.exp (1*L))
    (by simpa using hd : (d:ℝ) ≤ Real.exp (1*L)) hD hδ
  have ht : (steps L r A:ℝ)*(K*accuracy (callBits L (A+6) 1 r) M d D δ) ≤ Real.exp (-(A+6+1)*L) :=
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans
      (call_tolerance (L:=L) (d:=pulseDegree (A+6) 1 r) le_rfl (A+6+1))
  have hu : ((L^6:ℕ):ℝ) * Real.exp (-(A+6)*L) ≤ Real.exp (-A*L) := by
    simpa only [Nat.cast_ofNat] using (call_tolerance (L:=L) (d:=6) le_rfl A)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc,mul_assoc,← mul_add]
  unfold accuracy at ht
  apply le_trans _ hu
  exact mul_le_mul_of_nonneg_left (by linarith [three_errors (base hL).1 (A+6)])
    (Nat.cast_nonneg _)

end FourierSchur.InteractionLayerLedger

namespace FourierSchur.InteractionLayerLedger.Comb
open QueryPulseThreshold (threshold base)
variable {M d L r : ℕ} {A : ℝ}

/-- The shared control on the physical bus. A generator index is the
last coordinate in both summands. The real time register remains local
to each active length and does not enter this finite partition. -/
abbrev Band (M d : ℕ) :=
  Fin (Nat.clog 2 M + 1) ×
    ((Bool × Fin (Nat.clog 2 M + 1) × Fin (Nat.clog 2 M + 1)) ⊕
     (Fin ((Nat.clog 2 M + 2)*Nat.clog 2 d) × Fin 3))

theorem band_price (hL : threshold (A+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) :
    Fintype.card (Band M d) ≤ L^8 := by
  have hm := (QueryPulseThreshold.digits hL (by simpa using hM : (M:ℝ) ≤ Real.exp (1*L))).1
  have hu := (QueryPulseThreshold.digits hL (by simpa using hd : (d:ℝ) ≤ Real.exp (1*L))).1
  have ha : Nat.clog 2 M + 2 ≤ 2*L^2 := by omega
  have hb : Nat.clog 2 d ≤ L^2 := by omega
  have hc : 8 ≤ L^2 := (by decide : 8 ≤ 4^2).trans (Nat.pow_le_pow_left (base hL).1 _)
  simp only [Band,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
  calc
    _ ≤ L^2 * (2*(L^2*L^2) + 2*L^2*L^2*3) :=
      Nat.mul_le_mul hm (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hm))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hb)))
    _ = 8*L^6 := by ring
    _ ≤ L^2*L^6 := Nat.mul_le_mul_right _ hc
    _ = L^8 := by ring

end FourierSchur.InteractionLayerLedger.Comb

end
end

-- Interaction Layer Ledger Grid
section

/-! Retain the analytic control of each ideal stage while proving the
narrow support condition. The auxiliary stage list is used only for its
operators and support. Actual words are produced by actual_row. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.InteractionLayerLedger
open QueryNarrow
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsControl PrefixCoordinates
variable {J X I : Type} [Fintype J] [Nonempty J] {n k d w m L p r : ℕ}
  {A C : ℝ}
  (stage : I → Stage k d) (extra : I → O k d → Prop)

omit [Fintype J] in
theorem decorate {xs : List I} {ts : List (J → O k d)}
    (ht : List.Forall₂ (fun i T => ∀ j, Works w L p r (A+1) C (stage i) (T j) ∧
      extra i (T j)) xs ts) :
    ∃ ys : List (Layer J k d w (bits L p r A C)), List.Forall₂ (BuiltOn stage extra) xs ys ∧
      ys.map Layer.T = ts ∧ ∀ y ∈ ys, ∀ j, Works w L p r (A+1) C y.s (y.T j) := by
  induction ht with
  | nil => exact ⟨[],.nil,rfl,by simp⟩
  | @cons i T xs ts h _ ih =>
    obtain ⟨hi,ha,_⟩ := ((h (Classical.arbitrary J)).1).2
    let y : Layer J k d w (bits L p r A C) := ⟨stage i,T,fun j => (h j).1.1,hi,ha,fun _ => []⟩
    obtain ⟨ys,hu,hw,hg⟩ := ih
    exact ⟨y::ys,.cons ⟨rfl,fun j => (h j).2⟩ hu,by simp [y,hw],
      by simpa using And.intro (show ∀ j, Works w L p r (A+1) C y.s (y.T j) from fun j => (h j).1) hg⟩

omit [Fintype J] in
theorem controlled_rows (xs : List I) (T : J → O k d)
    (ht : ∀ j, ∃ Ws, List.Forall₂ (fun i W => Works w L p r (A+1) C (stage i) W ∧
      extra i W) xs Ws ∧ Ws.reverse.prod = T j) :
    ∃ ys : List (Layer J k d w (bits L p r A C)), List.Forall₂ (BuiltOn stage extra) xs ys ∧
      (∀ y ∈ ys, ∀ j, Works w L p r (A+1) C y.s (y.T j)) ∧ ∀ j, total ys j = T j := by
  obtain ⟨ts,hr,he⟩ := bundle xs _ T ht
  obtain ⟨ys,hy,hz,hv⟩ := decorate stage extra hr
  refine ⟨ys,hy,hv,?_⟩
  intro j
  specialize he j
  rw [← hz,List.map_map] at he
  exact he

end FourierSchur.InteractionLayerLedger

namespace FourierSchur.InteractionLayerLedger
open QueryNarrow
open Finset PrefixCoordinates QuerySegmentsFlow QuerySegmentsRows QuerySegmentsLayer
open QuerySegmentsAncestry QueryCutLevelRows
open QueryCutTemplate (Matches)
open QuerySegmentsRotation (source)
open QueryCapacity (Wire)
open TwoGroupsCoherent (family)

variable {J X : Type} [Fintype J] [Nonempty J] {n k d w L p r : ℕ} {A C D h : ℝ}

theorem narrow_prepare [Nonempty (Fin d)] (hk : 0 < k) (hd : 0 < d) (hD : 0 < D)
    (h : J → ℝ) (hh : ∀ j, Data (2*k) d w L p r C D (A+1) (h j))
    (hc : Capacity k L p) :
    ∃ ys : List (Layer J k d w (bits L p r A C)),
      ys.length ≤ rounds k d ∧ (∀ y ∈ ys, Allowed D y.s) ∧
      (∀ y ∈ ys, ∀ j, Works w L p r (A+1) C y.s (y.T j)) ∧
      (∀ j, total ys j = op k d (family k d (h j))) ∧
      ∀ v : X → J → Full k d, (∀ x j, Supported w (v x j)) → Width ys v := by
  obtain ⟨rs,rows,hn,hr,hz,hlev,hl,hf⟩ := factor_timed k d
  obtain ⟨ss,he,ha,hb⟩ := rotate hk hd hD rs hr
  have hcut : ∀ xs ∈ rows, Cuts xs := by
    obtain ⟨_,_,_,hm,hc,_⟩ := hf 0
    exact QueryCutLevelRows.cut_rows hm hc
      (QueryCapacity.plan_width (TwoGroupsCoherent.tree d).2.1 _) hlev
  choose ls zs hrot hm hy hg using (fun j => hf (h j))
  obtain ⟨ts,ht,hvt,het⟩ := controlled_rows (w:=w) (p:=p) (r:=r) (A:=A) (C:=C) id (fun _ => Keeps w) ss
    (fun j => (ls j).flatten.reverse.prod) (fun j => hb (hh j) hc (hrot j))
  obtain ⟨cs,hcs,hvc,hec⟩ := controlled_rows (w:=w) (p:=p) (r:=r) (A:=A) (C:=C) (cut D) (Protects (source k) Prod.fst w)
    rows (fun j => ((zs j).map fun z => (z.map Prod.snd).prod).reverse.prod)
    (fun j => ⟨_,cut_schedule (hm j) (hy j) (hh j) hc,rfl⟩)
  refine ⟨ts++cs,?_,?_,?_,?_,fun _ hv => QueryNarrow.chain ht (fun s h => (ha s h).2) hcs hcut hl hv⟩
  · rw [List.length_append,← ht.length_eq,← hcs.length_eq,he,hz,rounds]
    exact Nat.add_le_add_right hn _
  · intro y hy
    rcases List.mem_append.mp hy with h|h
    · exact allowed_rows _ _ ht (fun s h => (ha s h).1) _ h
    · exact allowed_rows _ _ hcs (fun xs h => .inr ⟨_,rfl,hcut xs h⟩) _ h
  · intro y hy
    exact (List.mem_append.mp hy).elim (hvt y) (hvc y)
  · intro j
    rw [total,List.map_append,List.reverse_append,List.prod_append]
    exact (congrArg₂ (· * ·) (hec j) (het j)).trans (hg j)

theorem actual_rows {ys : List (Layer Unit k d w (bits L p r A C))}
    (ha : ∀ y ∈ ys, Allowed D y.s) (hy : ∀ y ∈ ys, ∀ j, Works w L p r (A+1) C y.s (y.T j))
    (v : X → Unit → Full k d) (hw : Width ys v) :
    Path (Row D w (bits L p r A C) (L^exponent p r A C) (2*Real.exp (-(A+1)*L)))
      ys.length (fun x => v x ()) (fun x => total ys () (v x ())) := by
  induction ys generalizing v with
  | nil => simp [Path,total]
  | cons y ys ih =>
    rw [Width] at hw
    have h₁ := actual_row y.s (ha y List.mem_cons_self) (hy y List.mem_cons_self ())
      (fun x => v x ()) (fun x => hw.1 x ())
    have h₂ := ih (fun z hz => ha z (List.mem_cons_of_mem _ hz))
      (fun z hz => hy z (List.mem_cons_of_mem _ hz)) (step y v) hw.2
    have he : total (y :: ys) () = total ys () * y.T () := by simp [total]
    simp only [he,mul_apply_eq_comp,List.length_cons]
    exact ⟨_,h₁,h₂⟩

open QueryPulseThreshold (pulseDegree threshold)

def Grid (D w L r : ℕ) (A : ℝ) (x y : X → Full k d) :=
  Path (Row D w (bits L 2 r (A+6) (1+1)) (L^pulseDegree (A+6) 1 r)
    (2*Real.exp (-(A+6+1)*L))) (L^6) x y

theorem grid [Nonempty (Fin d)] {N : ℕ}
    (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hk : 0 < k) (hd : 0 < d) (hdN : d ≤ N) (hkN : k ≤ N^2) (hw : w ≤ N)
    (hk' : (k:ℝ) ≤ Real.exp L) (hN : (N:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ N * |h| ≤ (L:ℝ)^r)
    (v : X → Full k d) (hv : ∀ x, Supported w (v x)) :
    Grid N w L r A v (fun x => op k d (family k d h) (v x)) := by
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hd.trans_le hdN
  have hc := QueryPulseThreshold.data (k:=k) (d:=d) (w:=w)
    (by linarith : 1 ≤ A+6) le_rfl hL h₁ (by exact_mod_cast hkN)
    (Nat.cast_le.mpr hdN) (Nat.cast_le.mpr hw)
    (by simpa using hN) (by simpa using hk') hh.1 hh.2.1 hh.2.2
  obtain ⟨ys,hn,ha,hy,he,hr⟩ := narrow_prepare (X:=X) hk hd
    (by exact_mod_cast hd.trans_le hdN : 0 < (N:ℝ)) (fun _ : Unit => h)
    (fun _ => hc.1) hc.2
  have t := actual_rows ha hy (fun x _ => v x) (hr _ (fun x _ => hv x))
  rw [he] at t
  have hn' : ys.length ≤ L^6 := hn.trans (QuerySegmentsBudget.rounds_bound hL (by simpa using hk')
    (by rw [one_mul]; exact (Nat.cast_le.mpr hdN).trans hN))
  exact Path.pad (row_idle _ _ _ _ (by positivity)) t hn'

end FourierSchur.InteractionLayerLedger

end
end

-- Interaction Layer Length Schedule
section

/-! Coherent slices of a common program, selected before the input.
Every charged layer uses the original capacity M and denominator D. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLength
open QuerySegmentsSession QuerySegmentsBank QueryPulseThreshold
open QuerySegmentsTargets (data energy)
open QueryPhysical (TwoWay Library)
open PhaseLogCalls (Query Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)
open TwoGroupsCoherent (family)
open SmallCapacity (Approx)
variable {M d w D L r G R t n p : ℕ} {A δ h : ℝ} {lib : Library}

abbrev Schedule (M d w L r : ℕ) (A : ℝ) :=
  ∀ k : Fin (M+1), Query → Layers Unit k.val d w L r (A+4)

def Valid (D : ℕ) (l : List Query) (ys : Schedule M d w L r A) :=
  ∀ k : Fin (M+1), 0 < k.val → ∀ q ∈ l,
    WellFormed (carrier k.val d) (UnitInput M d w) D L r (A+4) (ys k q)

def Paid (D t : ℕ) (l : List Query) (ys : Schedule M d w L r A) :=
  ∀ k : Fin (M+1), 0 < k.val → ∀ q ∈ l,
    QuerySegmentsSession.Priced (carrier k.val d) (UnitInput M d w) M D L r t (A+4) (ys k q)

def part (k : Fin (M+1)) (x : UnitInput M d w) : QuerySegmentsTargets.Coeff Unit k.val d :=
  fun _ => extend x.val k

theorem part_norm (k : Fin (M+1)) (x : UnitInput M d w) : energy (part k x) ≤ 1 := by
  rw [energy,Fintype.sum_unique]
  have e := Finset.single_le_sum
    (f:=fun j => ∑ p, ‖extend x.val j p‖^2)
    (fun j _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ k)
  rw [extend_sq,x.property] at e
  exact e

theorem part_width (k : Fin (M+1)) (x : UnitInput M d w) (j : Unit)
    (a : HeckeEncoding.Labels k.val d) (ha : w < Tableaux.width a.1.val) :
    part k x j a = 0 := by
  rw [part,extend,dif_neg (not_le.mpr ha)]

theorem part_start (k : Fin (M+1)) (x : UnitInput M d w) :
    start (part k x) = small k.val (encoded 1 (extend x.val) k) := by
  refine small_carrier _ _ fun i => ?_
  rw [QuerySegmentsTargets.data_apply, PhaseLogCoherent.Wref,PhaseLogHecke.at_zero]
  rfl

variable [Nonempty (Fin d)]

theorem part_stop (k : Fin (M+1)) (hk : 0 < k.val) (l : List Query) (x : UnitInput M d w) :
    stop l (part k x) = small k.val (applied l (extend x.val) k) := by
  refine small_carrier _ _ fun i => ?_
  rw [QuerySegmentsTargets.op_data,PhaseLogCoherent.Wref,PhaseLogHecke.at_zero,
    applied,if_neg (ne_of_gt hk)]
  rfl

theorem sectors (ha : 0 ≤ A) (hl : threshold (A+4+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hb : Bank lib (callBits L (A+4+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hR : R ≤ L^t)
    (hi : Inside (-1) (program n p (-1))) :
    ∃ ys : Schedule M d w L r A, Valid D (program n p (-1)) ys ∧
    (Paid D t (program n p (-1)) ys → ∀ k : Fin (M+1), 0 < k.val →
      TwoWay (fun x : UnitInput M d w => small k.val (encoded 1 (extend x.val) k))
        (fun x => small k.val (applied ((program n p (-1)).map (scale (-h))) (extend x.val) k))
        (bill M L r t A (program n p (-1)))
        ((program n p (-1)).length * Real.exp (-(A+4)*L))) := by
  have all (k : Fin (M+1)) (hk : 0 < k.val) :=
    sector_session (X:=UnitInput M d w) ha hl hk (Nat.le_of_lt_succ k.isLt)
      hM hMD hw hD hh hb hδ ht hG hR hi
  choose! ys hy using all
  refine ⟨ys,fun k hk => (hy k hk).1,?_⟩
  intro hp k hk
  have u := (hy k hk).2 (hp k hk) (part k) (part_norm k) (part_width k)
  simp only [part_start,part_stop k hk] at u
  exact u

end FourierSchur.InteractionLayerLength

end
end

-- Interaction Layer Dynamic Copies
section

/-! Assemble a whole slot from the three lookup tables by static wire
selection, without decoding an arbitrary bit string as a valid letter. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerDynamic
open Model BitCircuit
open RectMark (addr digits)
open InteractionLayerEvolve (Copies lane)
open QueryScan (Input len)
open QueryCapacity (buckets)
open InteractionLayerRoute (fullBits)
open ElementaryFixed (quant)

variable {X A B S : Type} [Encoding A] [Encoding B] {n N p K d M w : ℕ}

def View (x : X → Bits n) (f : X → A) := Copies x (fun i => code (f i))

theorem View.refl (f : X → A) : View (fun x => code (f x)) f :=
  Copies.refl _

theorem View.left {x : X → Bits n} {f : X → A × B} (h : View x f) :
    View x (fun a => (f a).1) := by
  unfold View at *
  have he : (fun a => code (f a)) =
      (fun a => NandCompiler.join (code (f a).1) (code (f a).2)) := by
    funext a
    exact HodgeLift.code_prod _ _
  rw [he] at h
  exact h.trans (Copies.fst _ _)

theorem View.right {x : X → Bits n} {f : X → A × B} (h : View x f) :
    View x (fun a => (f a).2) := Copies.trans h (Copies.back (fun a => (f a).1) (fun a => (f a).2))

theorem View.get {x : X → Bits n} {f : X → Fin N → A} (h : View x f) (j : Fin N) :
    View x (fun a => f a j) := Copies.trans h (Copies.get f j)

theorem View.decode {x : X → Bits n} {u : X → Letter A} (h : View x u)
    (f : X → A) (he : ∀ a, u a = addr (f a)) : View x f := by
  refine Copies.trans h ?_
  intro i
  refine Or.inl ⟨Fin.cast (SortedJoin.width_word _).symm i,fun a => ?_⟩
  change code (f a) i = code (u a) (Fin.cast (SortedJoin.width_word _).symm i)
  rw [he]
  exact (congrFun ((digits (width A)).apply_symm_apply (code (f a))) i).symm

variable (v : X → Buffer N p K d) (a : Fin N)

theorem cell_view (c : Bool) (j : Fin K) :
    View (fun x => code (v x)) (fun x => cell (v x) a c j) := by
  cases c
  · exact (View.refl v).right.left.get (finProdFinEquiv (a,j))
  · exact (View.refl v).right.right.get (finProdFinEquiv (a,j))

theorem packet_view (q : X → Packet p K d) (hs : ∀ x, (q x).1.2.1 = false)
    (hv : ∀ x, sheet (v x) a = fields (q x)) :
    Copies (fun x => code (v x)) (fun x => code (q x)) := by
  have hu : ∀ x, sheet (v x) a = fields (q x) := hv
  simp only [sheet,fields,Prod.mk.injEq] at hu
  have ht := ((View.refl v).left.get a).right.decode (fun x => (q x).1.1) (fun x => (hu x).1)
  have hsign : Copies (fun x => code (v x)) (fun x => code (q x).1.2.1) := by
    simp_rw [hs]
    exact Copies.const _ _
  have hl : Copies (fun x => code (v x)) (fun x => code (q x).1.2.2.1) := by
    refine Copies.tab (fun x => (q x).1.2.2.1) ?_
    intro j
    have h : ∀ x, (q x).1.2.2.1 j = (cell (v x) a false j).1 :=
      fun x => congrFun (hu x).2.1.symm j
    simp_rw [h]
    exact (cell_view v a false j).left
  have hr : Copies (fun x => code (v x)) (fun x => code (q x).1.2.2.2) := by
    refine Copies.tab (fun x => (q x).1.2.2.2) ?_
    intro j
    have h : ∀ x, (q x).1.2.2.2 j = (cell (v x) a true j).1 :=
      fun x => congrFun (hu x).2.2.1.symm j
    simp_rw [h]
    exact (cell_view v a true j).left
  have hx : Copies (fun x => code (v x)) (fun x => code (q x).2) := by
    refine Copies.tab (fun x => (q x).2) ?_
    intro l
    exact (cell_view v a (lane K l).1 (lane K l).2).right.decode (fun x => (q x).2 l)
      (fun x => congrFun (hu x).2.2.2 l)
  exact Copies.prod (Copies.prod ht (hsign.prod (hl.prod hr))) hx

theorem slot (p : ℕ) (hd : 1 ≤ d) (e : Fin (2*M) ≃ S)
    (z : X → Input (2*M) w) (t : X → ℝ) (u : X → S → Fin d)
    (h : ∀ x i, len (z x) i ≤ M) (hk : K ∈ buckets M) (a : Fin (4*M/K)) :
    Copies (fun x => code (buffer (z x) (quant p (t x)) (u x ∘ e) K (4*M/K)))
      (fun x => fullBits p (fun _ => t x) (z x) e ⟨0,hd⟩ (fun _ => false) (u x) ⟨K,d,a.val⟩) := by
  let q (x : X) := packet hd (z x) (quant p (t x)) e (u x) K a.val
  have hq (x : X) : fullBits p (fun _ => t x) (z x) e ⟨0,hd⟩ (fun _ => false) (u x)
      ⟨K,d,a.val⟩ = code (q x) := packet_code hd (z x) e (u x) p (h x) (t x) K a.val
  simp_rw [hq]
  exact packet_view (fun x => buffer (z x) (quant p (t x)) (u x ∘ e) K (4*M/K)) a q
    (fun x => packet_sign hd (z x) (quant p (t x)) e (u x) K a.val)
    (fun x => sheet_exact hd (z x) (quant p (t x)) e (u x) (h x) hk a a.isLt)

end FourierSchur.InteractionLayerDynamic

end
end

-- Interaction Layer Route Back Cost
section

/-! The return circuit performs one sorted join per arm at a fixed
dyadic scale. The row headers are recomputed from retained key bits. -/
set_option autoImplicit false
set_option maxHeartbeats 910000
noncomputable section
namespace FourierSchur.InteractionLayerRoute
open QueryCapacity QueryCapacityPack Capacity
open QueryScan (Input marks)
open RoutingCircuit BitCircuit RoutingRecord LabelRankJoin RectMark

abbrev BackShelf (M K N b : ℕ) := Marks (2*M) × (Fin N → Head M) × Letters (N*K) b

abbrev Returning (M w K N b : ℕ) := Input (2*M) w × Letters (N*K) b

def reverseFee (M K N : ℕ) := N*K*(2+2) + 2*M*2

theorem reverseTable_from (M K N b : ℕ) (c : Bool) :
    From (fun u : BackShelf M K N b => u) (fun u => reverseTable u.1 u.2.1 K c u.2.2)
      (reverseFee M K N) := by
  let f := fun u : BackShelf M K N b => u
  let h := From.self f
  unfold reverseFee reverseTable
  apply From.pair
  · apply From.tab
    intro k
    let a := (finProdFinEquiv : Fin N × Fin K ≃ Fin (N*K)).symm k
    have hp := ((h.snd.fst.get a.1).pair ((LabelRankBits.const f (idx (2*M) a.2.val)).pair
      (LabelRankBits.const f c))).map (addr_cost _)
    exact hp.pair (h.snd.snd.get k)
  · apply From.tab
    intro k
    let t := h.fst.get k
    have a := (LabelRankBits.const f true).pair (t.fst.map (addr_cost _))
    exact (a.pair (t.snd.snd.fst.pair t.snd.fst)).map (addr_cost _)

def returnFee (M w K N b : ℕ) :=
  (2*M * QueryScan.rate (2*M) w + headFee M w N) + reverseFee M K N +
    LabelRankJoin.cost (width (Pick M)) b (N*K) (2*M)

theorem collectRows_from (M w K N b : ℕ) (c : Bool) :
    From (fun a : Returning M w K N b => a) (fun a => collectRows a.1 K N c a.2)
      (returnFee M w K N b) := by
  let f := fun a : Returning M w K N b => a
  let g := fun a : Returning M w K N b => (marks a.1,heads a.1 K N,a.2)
  let h := From.self f
  have hm := h.fst.trans ((QueryScan.compile (2*M) w).restrict Prod.fst)
  have hh := h.fst.trans ((heads_from M w K N).restrict Prod.fst)
  have ht : From f g (2*M * QueryScan.rate (2*M) w + headFee M w N) :=
    (hm.pair (hh.pair h.snd)).weaken (by omega)
  have hs := ht.trans ((reverseTable_from M K N b c).restrict g)
  exact hs.trans ((lookup_cost _ _ _ _).restrict
    (fun a : Returning M w K N b => reverseTable (marks a.1) (heads a.1 K N) K c a.2))

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Plug
section

/-! The output of the selected joins is exactly the physical request
of a cut. In particular the digit is the local alphabet digit only
inside the active subword, and every spare lane has digit zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open QueryKey RoutingCircuit BitCircuit RoutingRecord
open QueryCutLevel (Level)
open InteractionLayerEvolve (fiber decodeKey decode_site decode_owner decoded_idle signAt signBit
  lane control cutBits cutTag idleLetter slotChart assigned)
open QuerySegmentsStatic (Regular item)
open QueryCapacityPack (Letters entry)
open QueryScan (len)
open QueryCapacity (buckets)
open Model (Bits)
open ElementaryFixed (quant)
variable {n m d j M K N p : ℕ} {S : Type} [Fintype S] [DecidableEq S]

def times (p : ℕ) (s : Bool → ℝ) : ClockPair p := (quant p (s false),quant p (s true))

theorem site_enable {b w : ℕ} (z : QueryScan.Input (2*M) w) (v : Letters (2*M) b)
    (i : Fin (2*M)) (K : ℕ) (neg : Bool) :
    enable (fromSite z v i K neg).1 = true := by
  simp [enable,fromSite]

theorem site_control {b w : ℕ} (z : QueryScan.Input (2*M) w) (v : Letters (2*M) b)
    (i : Fin (2*M)) (K : ℕ) (neg : Bool) (hj : 0 < j) (p : ℕ) (s : Bool → ℝ) :
    (build hj (times p s) (fromSite z v i K neg)).1 =
      control z i K (quant p (s neg)) neg := by
  have ht : sign (fromSite z v i K neg).1 = neg := by
    simp [sign,enable,fromSite]
  unfold build InteractionLayerEvolve.control
  simp only [ht,site_enable,Bool.true_and]
  change ((if neg then (times p s).2 else (times p s).1),neg,
    (fun q : Fin K => (entry z v i false q.val).1),
    (fun q : Fin K => (entry z v i true q.val).1)) = _
  rw [entry_mask,entry_mask]
  cases neg <;> rfl

variable {e : Fin (2*M) ≃ S} {rs : Layer S d} {o : S → Bool}
  {z : Keys (2*M) d} {g : Slot} {a : Fin rs.length}
  {i : Fin (2*M)} {x : S → Fin d}
  (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m z x)

include hl hs hx in
theorem site_digit (hj : 0 < g.j) (ha : (z i).1 = key e m (rs.get a))
    (hc : g.j = (item rs a).I.card) (neg : Bool) (u : Fin (g.K+g.K)) :
    readDigit hj (fromSite z (shifts z (x ∘ e)) i g.K neg) u =
      (slotChart e z g hj i (item rs a).I hc x).take x u := by
  rw [readDigit,if_pos (site_enable _ _ _ _ _),fromSite_field]
  apply digit_eq
  by_cases hu : u ∈ InteractionLayerEvolve.active z i g.K
  · rw [entry,dif_pos (Finset.mem_filter.mp hu).2]
    let b : ↥(InteractionLayerEvolve.active z i g.K) := ⟨u,hu⟩
    change (shifts z (x ∘ e) (InteractionLayerEvolve.address z i b)).val = _
    rw [shift_value hl hs hx,(InteractionLayerEvolve.address_spec z i b).1]
    exact (InteractionLayerEvolve.slot_digit (g:=g) hl hs hx ha hj hc b).symm
  · have hn : ¬ (lane g.K u).2.val < QueryScan.freq z i (lane g.K u).1 :=
      fun v => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩)
    rw [entry,dif_neg hn]
    have h := (slotChart e z g hj i (item rs a).I hc x).take_pad x u hu
    rw [h]
    rfl

def selected (p K N : ℕ) (hj : 0 < j) (s : Bool → ℝ) (neg : Fin (2*M) → Bool)
    (z : Keys (2*M) d) (x : Fin (2*M) → Fin d) (q : Fin N) :=
  build hj (times p s) (scanned K N j neg z x q)

include hl hs hx in
theorem selected_eq (hz : ∀ i, len z i ≤ M) (hr : Regular o rs)
    (hk : K ∈ buckets M) (q : Fin N) (hq : q.val < 4*M/K)
    (hj : 0 < j) (hd : j ≤ d) (p : ℕ) (s : Bool → ℝ) :
    code (selected p K N hj s (signAt o rs ∘ e) z (x ∘ e) q) =
      cutBits p s e o rs m z x ⟨K,j,q.val⟩ := by
  unfold selected
  by_cases h : ∃ a, assigned e rs m z ⟨K,j,q.val⟩ a
  · obtain ⟨a,hc,i,hi,ha⟩ := h
    rw [scanned_hit hl hs hx hz hr hk q hq hd hi ha hc,
      InteractionLayerEvolve.cutBits_hit p s x hz hl hs hr hj hi ha hc]
    apply congrArg code
    refine Prod.ext (site_control _ _ _ _ _ _ _ _) ?_
    exact funext (site_digit (g:=⟨K,j,q.val⟩) hl hs hx hj ha hc _)
  rw [build_empty hj _ _ (scanned_empty hl hs hx hz hk q hq hd h _),
    InteractionLayerEvolve.cutBits_empty p s x e o hj h]
  rfl

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Width Priced
section

/-! Rotation subprograms at the actual session price. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.InteractionLayerAddress
open Model QuerySegmentsRotation QuerySegmentsRows QuerySegmentsSession
open QueryPulseThreshold (threshold callBits)
open InteractionLayerRoute (routing_bound)
variable {X J : Type} [Fintype J] [Subsingleton J]
  {k d w a D L r t : ℕ} {A : ℝ} {τ : J → Bits a}

theorem priced_turns (hτ : Function.Injective τ) (blank : Fin d) (hD : 0 < D) (hw : w ≤ D)
    (hL : threshold (A+6) 1 r ≤ L) (hk : 0 < k)
    (hm : (k:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : callBits L (A+6) 1 r ≤ L^t) (ht : 2 ≤ t) (ha : a ≤ k * L^t)
    (ys : Layers J k d w L r A)
    (h : ∀ y ∈ ys, ∃ c G, y.s = turn c G ∧ ∀ j, QueryRotation.Routed
      (source k) (Nat.clog 2 k) (QueryCapacity.zone k c) Prod.fst ((D:ℝ):ℂ)⁻¹ (G j)) :
    Priced (QueryCapacityPack.embed d (source k) hτ) X k D L r (t+10) A ys := by
  refine ⟨0, InteractionLayerRoute.cost (callBits L (A+6) 1 r) k d a 0,
    Nat.zero_le _,routing_bound hL hk hm hd hp ht ha,?_⟩
  exact fun y hy => wired_constant hτ _ _ blank hD hw y (h y hy)

end FourierSchur.InteractionLayerAddress

end
end

-- Interaction Layer Width Program
section

/-! A single encoding for a list of rotations. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.InteractionLayerAddress
open Model QuerySegmentsRotation QuerySegmentsRows QuerySegmentsSession
open QuerySegmentsLayer (Layer)
open BitCircuit (width code)
open QueryPulseThreshold (threshold callBits)
open InteractionLayerRoute (routing_bound)
open InteractionLayerEvolve (Copies)
open ElementaryFixed (quant val W)
variable {X J : Type} {k d w a m D L r t : ℕ} {A : ℝ} {τ : J → Bits a}

def bankTable (p l : ℕ) (ys : List (Layer J k d w m)) (j : J) (v : Fin ys.length) :=
  clocks p l (ys.get v).z j

def tag (τ : J → Bits a) (p l : ℕ) (ys : List (Layer J k d w m)) (j : J) :=
  NandCompiler.join (τ j) (code (bankTable p l ys j))

theorem tag_inj (hτ : Function.Injective τ) (p l : ℕ) (ys : List (Layer J k d w m)) :
    Function.Injective (tag τ p l ys) := by
  intro i j he
  apply hτ
  funext u
  exact (NandCompiler.join_left (τ i) (code (bankTable p l ys i)) u).symm.trans
    ((congrFun he _).trans (NandCompiler.join_left (τ j) (code (bankTable p l ys j)) u))

theorem extract_table (τ : J → Bits a) (p l : ℕ) {ys : List (Layer J k d w m)}
    {y : Layer J k d w m} (hy : y ∈ ys) :
    Copies (tag τ p l ys) (labelWithClocks τ p l y.z) := by
  obtain ⟨v,rfl⟩ := List.mem_iff_get.mp hy
  let u := fun j => code (bankTable p l ys j)
  exact (Copies.fst τ u).pair ((Copies.snd τ u).trans (Copies.get (bankTable p l ys) v))

theorem program [Fintype J] (hτ : Function.Injective τ) (blank : Fin d) (hD : 0 < D)
    (hw : w ≤ D) (hL : threshold (A+6) 1 r ≤ L) (hk : 0 < k)
    (hm : (k:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : callBits L (A+6) 1 r ≤ L^t) (ht : 2 ≤ t)
    (ys : Layers J k d w L r A) (l : ℕ) (hl : ∀ y ∈ ys, ∀ j, (y.z j).length ≤ l)
    (ha : a + width (Fin ys.length → Fin l → W (callBits L (A+6) 1 r)) ≤ k * L^t)
    (h : ∀ y ∈ ys, ∃ c G, y.s = turn c G ∧ ∀ j, QueryRotation.Routed
      (source k) (Nat.clog 2 k) (QueryCapacity.zone k c) Prod.fst ((D:ℝ):ℂ)⁻¹ (G j)) :
    Priced (QueryCapacityPack.embed d (source k)
      (tag_inj hτ (callBits L (A+6) 1 r) l ys)) X k D L r (t+10) A ys := by
  let p := callBits L (A+6) 1 r
  refine ⟨0,InteractionLayerRoute.cost p k d (a + width (Fin ys.length → Fin l → W p)) 0,
    Nat.zero_le _,routing_bound hL hk hm hd hp ht ha,?_⟩
  intro y hy
  apply wired_reads _ _ _ blank hD hw _ _ (h y hy)
  intro i u hu
  exact (extract_table τ p l hy).trans (clock_read p y.z (hl y hy) i u hu)

end FourierSchur.InteractionLayerAddress

end
end

-- Small QFT
section

/-! Quantitative form of A.7 at arbitrary real error. All columns and
all inputs at a given length share the same two-register implementation.
The inverse is the dagger of the very same gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.SmallQFT
open Model
open SmallDigits (size input precision)
open SmallLayer (Vec)
open SmallValid (bits)
open SmallCost (poly memory gates)
variable {n D : ℕ} {δ : ℝ}

def Action (n N : ℕ) (c : Circuit N) (δ : ℝ) : Prop :=
  ∃ a : size n ≤ N, ∃ b : BitCircuit.width (SmallValid.Label n) ≤ N,
    (∀ x : Vec n,
      ‖run c (ReachPad a (input x)) - ReachPad b (SmallLayer.fourier n x)‖ ≤ δ * ‖x‖) ∧
    ∀ x : Vec n,
      ‖run (dagger c) (ReachPad b (SmallLayer.fourier n x)) - ReachPad a (input x)‖ ≤ δ * ‖x‖

theorem action_of_fourier {N G : ℕ} {ε : ℝ}
    (h : SmallDigits.Fourier n N G ε) (hδ : ε ≤ δ) :
    ∃ c : Circuit N, c.length ≤ G ∧ Action n N c δ := by
  obtain ⟨a,b,c,hc,ec⟩ := h
  have e (x : Vec n) := (ec x).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))
  refine ⟨c,hc,a,b,e,fun x => ?_⟩
  rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact e x

theorem dyadic (hn : 1 ≤ n) (hδ : ((2:ℝ)^D)⁻¹ ≤ δ) :
    ∃ N, N ≤ 4000000000001 * memory n (precision n D) ∧
      ∃ c : Circuit N, (c.length : ℝ) ≤ gates n (precision n D) ∧ Action n N c δ := by
  cases n with
  | zero => omega
  | succ k =>
    have hh : bits (k+1) ≤ precision (k+1) D := by unfold precision; unfold bits; omega
    obtain ⟨hw,hg⟩ := SmallCost.total hn hh
    obtain ⟨c,hc,ec⟩ := action_of_fourier (SmallDigits.implement k D) hδ
    exact ⟨_,hw,c,(Nat.cast_le.mpr hc).trans hg,ec⟩

def logSize (n : ℕ) (δ : ℝ) := Nat.clog 2 ⌈(n:ℝ)/δ⌉₊
def accuracy (δ : ℝ) := Nat.clog 2 ⌈1/δ⌉₊

theorem digits_ok (hd : 0 < δ) : ((2:ℝ)^accuracy δ)⁻¹ ≤ δ := by
  have ha : (1:ℝ)/δ ≤ ↑⌈1/δ⌉₊ := Nat.le_ceil _
  have hb : (⌈1/δ⌉₊:ℝ) ≤ 2^accuracy δ := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈1/δ⌉₊
  rw [← one_div,div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ hd).mp (ha.trans hb)

theorem precision_le (hn : 1 ≤ n) (hd : 0 < δ) (hu : δ ≤ 1/2) :
    precision n (accuracy δ) ≤ 8+4*logSize n δ := by
  have hv : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : n ≤ ⌈(n:ℝ)/δ⌉₊ := by
    have h : (n:ℝ) ≤ (n:ℝ)/δ := (le_div_iff₀ hd).mpr (by nlinarith)
    exact_mod_cast h.trans (Nat.le_ceil _)
  have h₂ : ⌈1/δ⌉₊ ≤ ⌈(n:ℝ)/δ⌉₊ :=
    Nat.ceil_mono (div_le_div_of_nonneg_right hv hd.le)
  have h₃ := Nat.clog_mono_right 2 h₁
  have h₄ := Nat.clog_mono_right 2 h₂
  unfold precision accuracy logSize
  omega

end FourierSchur.SmallQFT

end
end

-- Row Recursion Assembly
section

/-! Algorithm 5.2 on physical ports. A common control covers the decoder,
Insert, the supplied child and the inverse split. All four parameter
changes use capacity M. The price includes every call and the child. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursion
open Model AppendInsert
open AppendPort (Change Extension)
open RowCut (Words)
open CutWidth (cutoff)
open RowRecursionBoundary (packed decoded projected_wide)
open RowRecursionChild (cap Encoder)
open RowRecursionTail (target)
open GateBounds (narrow)

def suffixPrice (M d h v : ℕ) (G₂ G₃ G₄ E g C L : ℝ) (c : ℕ) :=
  G₂ + (RowRecursionBoundary.price M (d*v) d + (3*g+C*(d*v:ℕ)*L^c)) +
    RowRecursionInsert.price M d h v +
    (E + RowRecursionBoundary.price M (cap M (d+h) v) (d+h) + G₃) +
    (↑(2*AppendRoute.fee M : ℕ)+G₄)

def totalPrice (M d h v : ℕ) (G₁ G₂ G₃ G₄ E g C L : ℝ) (c : ℕ) :=
  (RowRecursionLength.cost M:ℝ) + G₁ + splitPrice M +
    (1 + 22*suffixPrice M d h v G₂ G₃ G₄ E g C L c)

theorem eight_errors {L A : ℝ} (hL : 7 ≤ L) :
    let δ := Real.exp (-((A+1)*L))
    δ + Real.exp (-(A+1)*L) +
      ((δ+δ) + 0 + (δ+δ+Real.exp (-(A+1)*L)) + δ) ≤ Real.exp (-A*L) := by
  dsimp only
  have hp : 8 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have e := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-((A+1)*L))).le
  rw [← Real.exp_add,show L + -((A+1)*L) = -A*L by ring] at e
  rw [neg_mul (A+1)]
  linarith only [e]

theorem assembly (A B : ℝ) (ha : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {M r Δ h w : ℕ} {L g G₁ G₂ G₃ G₄ E : ℝ},
    7 ≤ L → (M:ℝ) ≤ Real.exp (B*L) → 840+5*B+(A+1) ≤ L →
    ∀ hΔ : 1 ≤ Δ, 8*Δ ≤ r+2*Δ → r+(2*Δ+h) ≤ 2*M →
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let δ := Real.exp (-((A+1)*L))
    1 ≤ v → v ≤ w → 2*Δ*v ≤ M →
    Change M (r+2*Δ) w (by omega) t G₁ δ →
    Change M (2*Δ) v (by omega) t G₂ δ →
    Change M (2*Δ+h) v (by omega) t G₃ δ →
    Change M (r+(2*Δ+h)) w (by omega) t G₄ δ →
    Encoder M (2*Δ+h) v (by omega) E δ →
    (narrow Main.data (2*Δ*v) w).has g (δ/80) →
    Extension M r (2*Δ) h w (by omega) (by omega)
      (totalPrice M (2*Δ) h v G₁ G₂ G₃ G₄ E g C L c) (Real.exp (-A*L)) := by
  obtain ⟨C,c,decode⟩ := projected_wide (A+1) B (by linarith)
  refine ⟨C,c,?_⟩
  intro M r Δ h w L g G₁ G₂ G₃ G₄ E hL hb hA hΔ hu hs t v δ hv hvw hn c₁ c₂ c₃ c₄ child hf
  have hl : 1 ≤ L := by linarith
  have hd : 2 ≤ 2*Δ := by omega
  have hr : r+2*Δ ≤ 2*M := by omega
  have ht : 1 < t := parameter_gt hl hΔ
  have ht' := zero_lt_one.trans ht
  have hδ : 0 ≤ δ := (Real.exp_pos _).le
  have he : ((2*Δ*v:ℕ):ℝ) ≤ Real.exp (B*L) := (Nat.cast_le.mpr hn).trans hb
  let wt := fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖
  have a := Step.of_reach (weight:=wt) (RowRecursionLength.extension_entry (by omega) hr h w)
  have b := shift (by omega) hd hr h hδ c₁
  have f := (a.trans b).trans (prefix_step hl hb hA hΔ hu hs w)
  rw [zero_add] at f
  have dm := decode (by omega) hv hvw hl he hδ c₂ hf (r:=r) (h:=h) (W:=w)
  have ds : Step wt (packed (M:=M) (h:=h) (w:=w) (r:=r) (by omega : 1 ≤ 2*Δ) t v) (decoded t v)
      (G₂ + (RowRecursionBoundary.price M (2*Δ*v) (2*Δ) + (3*g+C*(2*Δ*v:ℕ)*L^c))) (δ+δ) := by
    obtain ⟨N,hx,hy,u,hc,e⟩ := dm.circuit
    refine ⟨N,hx,hy,u,hc,fun ψ => ?_⟩
    have eq := e (fun _ : Unit => ψ) (fun _ => 1)
    simp only [Fintype.sum_unique,one_smul] at eq
    exact eq.trans (mul_le_mul_of_nonneg_left (packed_norm hd hr ht' v ψ) (add_nonneg hδ hδ))
  have ins := Step.of_reach (weight:=wt) (RowRecursionInsert.insert hd hs hn ht w)
  have enc := RowRecursionChild.child_step hl hb hA hΔ hu hs w (add_nonneg hδ hδ) child c₃
  have last := RowRecursionTail.tail_step (by omega) hs ht' c₄
  have tail := ((ds.trans ins).trans enc).trans last
  have controlled := guard_suffix (by omega) tail
  have q := f.trans controlled.step
  apply extension_of_step hd hs
  obtain ⟨N,hx,hy,u,hc,e⟩ := q
  exact ⟨N,hx,hy,u,hc,fun ψ =>
    (e ψ).trans (mul_le_mul_of_nonneg_right (eight_errors (A:=A) hL) (norm_nonneg _))⟩

end FourierSchur.RowRecursion

end
end

-- Recursion Node Orient
section

/-! Algorithm 5.1, lines 11–12. For an arbitrary child, the change of
orientation costs precisely the two permutation site budgets if flipped,
and zero otherwise. The error can vary independently between the sites. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open RowRecursionChild (Encoder cap)
variable {m s v : ℕ} {g e : Site → ℝ} {B E δ : ℝ}

theorem orient_by_site (hs : 1 ≤ s)
    (enc : Encoder m (max s v) (min s v) (by omega) B E)
    (h : ∀ q ∈ convertPair s v, Perm m q (g q) (e q)) :
    Encoder m s v hs (B + ((convertPair s v).map g).sum)
      (E + ((convertPair s v).map e).sum) := by
  have hall : ∀ hx : 1 ≤ max s v, Encoder m (max s v) (min s v) hx B E := fun _ => enc
  by_cases hf : s < v
  · rw [convertPair,if_pos hf] at h ⊢
    obtain ⟨hv,a,ha,ha'⟩ := h (.perm v s true) (by simp)
    obtain ⟨hd,b,hb,hb'⟩ := h (.perm s v false) (by simp)
    rw [max_eq_right hf.le,min_eq_left hf.le] at hall
    have en := hall (by omega)
    have hc : cap m v s = cap m s v := by unfold cap; rw [mul_comm v s]
    simp [hc] at ha' hb'
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    refine RectEncoder.weaken (RecursionNodeTrans.capped hd hv en ha hb) ?_ ?_
    · change B+a+b+signCost (cap m s v) ≤ _
      linarith only [ha',hb']
    · exact le_of_eq (add_assoc ..)
  · rw [max_eq_left (le_of_not_gt hf),min_eq_right (le_of_not_gt hf)] at hall
    simpa only [convertPair,if_neg hf,List.map_nil,List.sum_nil,add_zero] using hall hs

theorem orient (hs : 1 ≤ s) (enc : Encoder m (max s v) (min s v) (by omega) B E)
    (h : ∀ q ∈ convertPair s v, Perm m q (g q) δ) :
    Encoder m s v hs (B + ((convertPair s v).map g).sum)
      (E + (convertPair s v).length * δ) := by
  have he : ((convertPair s v).map (fun _ => δ)).sum =
      (convertPair s v).length * δ := by
    unfold convertPair
    split <;> simp [two_mul]
  rw [← he]
  exact orient_by_site (e:=fun _ => δ) hs enc h

end FourierSchur.RecursionNode

end
end

-- Recursion Node Orient Price
section

/-! A uniform, explicit allowance for all sign circuits at any permutation
site of Algorithm 5.1, including the unused allowance at the root. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open InitLaunch (Domain)
open RowHalving (permutation)
open RowRecursionChild (cap)
variable {L m M r v W : ℕ} {inv : Bool} {B δ : ℝ}

theorem signCost_le (hL : 100 ≤ L) (hp : 1 ≤ M) (hm : M ≤ 4^L) :
    signCost M ≤ M * (L:ℝ)^9 := by
  have hc : Nat.clog 2 (M+1)+1 ≤ 3*L := by
    have hh : Nat.clog 2 (M+1) ≤ 2*L+1 := by
      apply Nat.clog_le_of_le_pow
      rw [pow_succ,pow_mul]
      change M+1 ≤ 4^L*2
      omega
    omega
  have hk : 10800000000 ≤ L^6 :=
    (by decide : 10800000000 ≤ 100^6).trans (Nat.pow_le_pow_left hL _)
  unfold signCost
  rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le]
  calc
    _ ≤ _ := RecursionNodeTrans.charge M
    _ ≤ 200000000 * (2*M) * (3*L)^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left hc _)
    _ = M * (10800000000 * L^3) := by ring
    _ ≤ M * (L^6 * L^3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk)
    _ = _ := by ring

theorem perm_with_allowance (hL : 100 ≤ L) (hm : m ≤ 4^L)
    (hs : Site.Valid L m W (.perm r v inv))
    (hr : 2 ≤ r)
    (h : RoutedBoth (fun x : Domain (cap m r v) r v => InitWires.src x.val)
        (permutation hr) B δ) :
    Perm m (.perm r v inv) (B + (cap m r v:ℝ) * (L:ℝ)^9) δ := by
  have hp := hs.2.2.1.trans hs.2.2.2.2.2
  refine ⟨hr,B,h,add_le_add le_rfl ?_⟩
  split
  · exact signCost_le hL hp ((min_le_left _ _).trans hm)
  · positivity

end FourierSchur.RecursionNode

end
end

-- Row Halving Scale Ledger
section

/-! Algorithm 5.3. The digital pulse logs keep their own external
denominators. A digit or interval repeated in another row is charged
a second time. The zero-iteration case still has four terminal calls. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (Change Table TableOK Slots)
open QueryPhysical (Suitable work count_le)
open QueryCapacity (requests)
open InitSchedule (size)
open InitCapacity (factor)
variable {M r v L J b N H e : ℕ} {A C : ℝ}

abbrev Requests := List (ℕ × ℕ × ℕ)

def keys : List Call → List Table → Requests
  | c::cs,t::ts =>
      (t.flatMap (requests c.change.cap)).map (fun k => (c.D,k)) ++ keys cs ts
  | _,_ => []

def mass (z : Requests) := work (z.map Prod.snd)

theorem mass_append (x y : Requests) : mass (x ++ y) = mass x + mass y := by
  rw [mass,List.map_append,RowRecursionPrice.work_add]
  rfl

theorem per_call {c : Call} {t : Table} (hv : Valid M r N c) (ht : TableOK H c.change t) :
    let z := t.flatMap (requests c.change.cap)
    Suitable M c.change.alphabet z ∧ z.length ≤ work z ∧
      work z ≤ M*(8*(Nat.clog 2 M+1)*H) := by
  have hp : 1 ≤ c.change.cap := hv.1.symm ▸ hv.2.1
  obtain ⟨hs,hw⟩ := RowRecursionPrice.table_bound hp hv.1.le le_rfl t ht.2
  refine ⟨hs,count_le _ hs,?_⟩
  refine (hw.trans (Nat.mul_le_mul_right _ ht.1)).trans_eq ?_
  rw [hv.1]
  ring

theorem ledger {cs : List Call} {ts : List Table} (hv : ∀ c ∈ cs, Valid M r N c)
    (ht : List.Forall₂ (fun c t => TableOK H c.change t) cs ts) :
    let z := keys cs ts
    z.length ≤ mass z ∧ mass z ≤ cs.length * (M*(8*(Nat.clog 2 M+1)*H)) ∧
    ∀ D K j, (D,K,j) ∈ z →
      ∃ c ∈ cs, c.D = D ∧ 0 < K ∧ K ≤ M ∧ 0 < j ∧ j ≤ c.change.alphabet := by
  induction ht with
  | nil => simp [keys,mass,work]
  | @cons c t cs ts h _ ih =>
    obtain ⟨hs,hc,hm⟩ := per_call (hv c List.mem_cons_self) h
    obtain ⟨hl,ha,hb⟩ := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
    simp only [keys,List.length_append,List.length_map,mass_append,List.length_cons]
    rw [Nat.succ_mul]
    have hh : mass ((t.flatMap (requests c.change.cap)).map (fun k => (c.D,k))) =
        work (t.flatMap (requests c.change.cap)) := by simp [mass,Function.comp_def]
    rw [hh,add_comm (_ * _) (M * _)]
    refine ⟨Nat.add_le_add hc hl,Nat.add_le_add hm ha,?_⟩
    intro D K j hj
    rcases List.mem_append.mp hj with he|he
    · obtain ⟨⟨k,l⟩,hk,hk'⟩ := List.mem_map.mp he
      simp only [Prod.mk.injEq] at hk'
      obtain ⟨rfl,rfl,rfl⟩ := hk'
      exact ⟨c,List.mem_cons_self,rfl,hs k l hk⟩
    · obtain ⟨a,hx,hr⟩ := hb D K j he
      exact ⟨a,List.mem_cons_of_mem _ hx,hr⟩

theorem all_requests (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hL : 4 ≤ L) (hw : (b:ℝ)+1 ≤ factor A C * L) (he : size (base L r) J + M ≤ 2^b)
    (hj : J ≤ b) {ts : List Table}
    (ht : List.Forall₂ (fun c t => TableOK H c.change t) (calls L M r v J) ts)
    (hH : H ≤ (dilation A C * L)^e) :
    let N := dilation A C * L
    let z := keys (calls L M r v J) ts
    z.length ≤ mass z ∧ mass z ≤ M*N^(6+e) ∧
    ∀ D K j, (D,K,j) ∈ z → r ≤ D ∧ 0 < K ∧ K ≤ M ∧ 0 < j ∧ j ≤ D ∧
      (K:ℝ)/D ≤ (M:ℝ)/r := by
  intro N z
  have hv := valid h ha hL hw he
  obtain ⟨hc,hb,hq⟩ := ledger hv ht
  rw [call_count] at hb
  obtain ⟨hN,hn,hk,hh⟩ := enlarged A C (by omega : 1 ≤ L)
  have hn' : 4 ≤ N := hL.trans hn
  have hJ : J ≤ N := by
    have hj' : (J:ℝ) ≤ b := by exact_mod_cast hj
    exact_mod_cast (show (J:ℝ) ≤ (N:ℝ) by unfold N; linarith [Nat.cast_nonneg (α:=ℝ) b])
  have hm : (M:ℝ) ≤ Real.exp (1*N) := by
    rw [one_mul]
    exact (terminal_scale h ha).1.trans (Real.exp_le_exp.mpr
      (by unfold N; linarith [Nat.cast_nonneg (α:=ℝ) L]))
  have hd : Nat.clog 2 M+1 ≤ N^2 := (QueryPulseThreshold.digits hN hm).1
  have hx : 24 ≤ N^3 := le_trans (by decide : 24 ≤ 4^3) (Nat.pow_le_pow_left hn' 3)
  refine ⟨hc,hb.trans ?_,?_⟩
  · calc
      _ ≤ (3*N)*(M*(8*N^2*N^e)) := Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) hH))
      _ = M*(24*(N^3*N^e)) := by ring
      _ ≤ M*(N^3*(N^3*N^e)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hx)
      _ = _ := by rw [pow_add N 6]; ring
  · intro D K j hd'
    obtain ⟨c,hc',rfl,h₁,h₂,h₃,h₄⟩ := hq D K j hd'
    obtain ⟨_,_,_,hr,_,_,_,_,hd'',_⟩ := hv c hc'
    have hr' := (data h).2.2.1
    have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨hr,h₁,h₂,h₃,h₄.trans hd'',?_⟩
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr h₂) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) hp (Nat.cast_le.mpr hr))

end FourierSchur.RowHalvingScale

end
end

-- Recursion Node Contraction
section

/-! Proposition 3.2. For every 1 ≤ W ≤ m, the complete Fourier list
of Algorithm 5.1 contracts by a factor of two. The local call lists and
all direction changes are computed, with no local budget hypotheses. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
namespace FourierSchur.RecursionNode
variable {L m W : ℕ}

def requestList (L m W : ℕ) := (program L m W).flatMap (Site.requests L m)
def capacities (L m W : ℕ) := (requestList L m W).map Prod.fst
def fourierChildren (L m W : ℕ) := (capacities L m W).map fun c => (c,min W c)

theorem amplify (hL : 100 ≤ L) :
    2*(90*(factor L*m)) ≤ L^5*m := by
  have h : 2*90*5185 ≤ L^3 :=
    (by decide : 2*90*5185 ≤ 100^3).trans (Nat.pow_le_pow_left hL _)
  unfold factor
  calc
    _ = (2*90*5185) * (L^2*m) := by ring
    _ ≤ L^3*(L^2*m) := Nat.mul_le_mul_right _ h
    _ = _ := by ring

theorem fourier_contraction (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) :
    (∀ q ∈ requestList L m W, 2 ≤ q.1 ∧ 1 ≤ q.2 ∧ q.2 ≤ W) ∧
    2 * (capacities L m W).sum ≤ m := by
  obtain ⟨hs,ha⟩ := schedule (by omega : 4 ≤ L) hw hw' hm
  obtain ⟨he,hh⟩ := total_requests (by omega : 2 ≤ L) hs
  refine ⟨fun q hq => ⟨(he _ hq).1,(he _ hq).2.2⟩,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < L^5 from Nat.pow_pos (by omega : 0 < L))
  rw [Nat.mul_left_comm]
  exact (Nat.mul_le_mul_left _ (hh.trans (Nat.mul_le_mul_left _ ha))).trans (amplify hL)

theorem member_le (x : ℕ) (xs : List ℕ) (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with h|h
    · exact h.le.trans (Nat.le_add_right ..)
    · exact (ih h).trans (Nat.le_add_left ..)

theorem valid_children (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) :
    (∀ c ∈ capacities L m W, 2 ≤ c ∧ c < m) ∧
    (∀ x ∈ fourierChildren L m W, 2 ≤ x.1 ∧ x.1 < m ∧
      1 ≤ x.2 ∧ x.2 = min W x.1) ∧
    (fourierChildren L m W).length = (requestList L m W).length ∧
    2 * ((fourierChildren L m W).map Prod.fst).sum ≤ m := by
  obtain ⟨h₁,h₂⟩ := fourier_contraction hL hw hw' hm
  have ht (c : ℕ) (hc : c ∈ capacities L m W) : 2 ≤ c ∧ c < m := by
    have hz := member_le c _ hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    have := (h₁ _ ha).1
    omega
  refine ⟨ht,?_,by simp [fourierChildren,capacities],?_⟩
  · intro x hx
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
    obtain ⟨h₃,h₄⟩ := ht c hc
    exact ⟨h₃,h₄,le_min hw (by omega),rfl⟩
  · simpa [fourierChildren,Function.comp_def] using h₂

end FourierSchur.RecursionNode

end

-- Interaction Layer Ledger Band
section

/-! Disjoint groups of active lengths. Within a group the turn masks
have one dyadic description and the pulse uses one generator index.
For a cut both the depth in the site tree and the depth in the alphabet
tree are fixed. The time word may still differ from length to length. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLedger.Comb
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {M D w m k d n : ℕ} {X : Type}

/-- A fixed, mixed-radix traversal of the band table. -/
def enumerate (M d : ℕ) : Band M d ≃ Fin (Fintype.card (Band M d)) :=
  let a := Nat.clog 2 M + 1
  let c := (Nat.clog 2 M + 2)*Nat.clog 2 d
  let u : Bool × Fin a × Fin a ≃ Fin (2 * (a * a)) :=
    (Equiv.prodCongr finTwoEquiv.symm finProdFinEquiv).trans finProdFinEquiv
  let v : Fin c × Fin 3 ≃ Fin (c * 3) := finProdFinEquiv
  let t := (Equiv.sumCongr u v).trans finSumFinEquiv
  ((Equiv.prodCongr (Equiv.refl (Fin a)) t).trans finProdFinEquiv).trans
    (finCongr (by simp only [Band,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
      Fintype.card_bool,a,c]))

def Run (w m : ℕ) (s : Stage k d) (i : Fin s.q) (x y : X → Full k d) :=
  ∃ (hi : ∀ j, Preserves (s.T w) (s.H j)) (ha : ∀ j, TransportAdjoint.Adj (s.H j) (s.H j))
      (t : W m) (_ : |val t| ≤ 1) (u : X → Sector (s.T w)),
    x = (fun a => embed (source k) (s.T w) (u a)) ∧
    y = (fun a => embed (source k) (s.T w) ((pulses s.H hi ha).P i (val t) (u a)))

def Turn (D w m : ℕ) (b : Bool) (e j : ℕ) (x y : X → Full k d) :=
  ∃ z ∈ rotations k, ∃ hl : z.n ≤ 2^Nat.clog 2 k, z.Valid (QueryCapacity.zone k z.b) ∧
    z.b = b ∧ Dyadic z e ∧
    ∃ i : Fin (Nat.clog 2 k + 1), i.val = j ∧ Run w m (turnAt D d z hl) i x y

def Cut (D w m i : ℕ) (j : Fin 3) (x y : X → Full k d) :=
  ∃ xs, QueryCutLevelRows.Cuts xs ∧ i < (Nat.clog 2 k+2)*Nat.clog 2 d ∧
    QuerySegmentsAncestry.Timed (tree k) (Nat.clog 2 d) i xs ∧ Run w m (cut D xs) j x y

def Slot (D w m : ℕ) (b : Band M d) (x y : X → Full k d) :=
  x = y ∨ Nat.clog 2 k = b.1.val ∧
  match b.2 with
  | .inl (side,e,j) => Turn D w m side e.val j.val x y
  | .inr (i,j) => Cut D w m i.val j x y

/-- Traversing every integer address exactly once charges every band
once, including all idle bands and repeated pulse data. -/
theorem enumerate_charge (fee : Band M d → ℕ) :
    ∑ j, fee ((enumerate M d).symm j) = ∑ i, fee i :=
  Equiv.sum_comp (enumerate M d).symm fee

end FourierSchur.InteractionLayerLedger.Comb

end
end

-- Interaction Layer Length Assembly
section

/-! A concrete controlled composition of positive-length subroutines.
This direct composition charges a separate guarded block per length.
It is useful when a uniform bound on the number of lengths is available. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLength
open Model NandCompiler BitCircuit RectShift
open SmallCapacity (Approx)
open SmallCycleControl (off)
open SchurControl (store)
open PhaseLogCalls (Query)
open QueryPhysical (TwoWay)
open RectRegisters (A)
open AppendPort (column)
open CutWidthProjection (Inputs)
variable {M d w k G : ℕ} {δ ε h : ℝ} {X : Type}

theorem adapt_le (d : ℕ) (hk : k ≤ M) : adaptFee M d k ≤ adaptFee M d M := by
  have h := Nat.mul_le_mul_right (width (Fin d)) (Nat.mul_le_mul_left 2 hk)
  simp only [adaptFee,Tableaux.Word,width_function,Fintype.card_fin]
  omega

def blockPrice (M d G : ℕ) : ℝ := adaptFee M d M + (G:ℝ) + adaptFee M d M

def directPrice (M d G : ℕ) : ℝ :=
  tagFee M d + ((M:ℝ)+1)*(SmallCapacity.fee M + 22*blockPrice M d G +
    SmallCapacity.fee M) + tagFee M d

theorem controlled_boxes (hd : 1 ≤ d) (hδ : 0 ≤ δ) (x y : X → Amps M d)
    (hz : ∀ i (k : Fin (M+1)), k.val = 0 → x i k = y i k)
    (h : ∀ k : Fin (M+1), 0 < k.val →
      TwoWay (fun i => small k.val (x i k)) (fun i => small k.val (y i k)) G δ) :
    Approx (fun i => load hd (x i)) (fun i => load hd (y i))
      (directPrice M d G) (((M:ℝ)+1)*δ) := by
  have hp (k : Fin (M+1)) : Approx (fun i => box hd (x i) k) (fun i => box hd (y i) k)
      (blockPrice M d G) δ := by
    by_cases hk : 0 < k.val
    · obtain ⟨a,c,hc,he⟩ := box_action hd k x y (h k hk)
      refine ⟨a,c,le_trans hc ?_,he⟩
      have hf : (adaptFee M d k.val:ℝ) ≤ adaptFee M d M :=
        Nat.cast_le.mpr (adapt_le _ (Nat.le_of_lt_succ k.isLt))
      unfold blockPrice
      exact add_le_add (add_le_add hf le_rfl) hf
    · have e : (fun i => box hd (x i) k) = (fun i => box hd (y i) k) := by
        funext i
        rw [box,box,hz i k (Nat.eq_zero_of_not_pos hk)]
      rw [e]
      obtain ⟨a,c,hc,he⟩ := Approx.refl (fun i => box hd (y i) k)
      exact ⟨a,c,hc.trans (by unfold blockPrice; positivity),fun i => (he i).trans hδ⟩
  exact Approx.surround ((tag_all hd).reindex x) ((tag_all hd).reindex y).symm
    (SmallCapacity.all (fun i => box hd (x i)) (fun i => box hd (y i)) hp)

theorem aggregate_error {L B : ℕ} (hL : 4 ≤ L)
    (hm : (M:ℝ) ≤ Real.exp L) (hb : B ≤ L^3) (a : ℝ) :
    ((M:ℝ)+1)*((B:ℝ)*Real.exp (-(a+4)*L)) + Real.exp (-(a+1)*L) ≤ Real.exp (-a*L) := by
  have hl : 0 ≤ (L:ℝ) := Nat.cast_nonneg _
  have h1 : (M:ℝ)+1 ≤ 2*Real.exp L := by linarith [Real.add_one_le_exp (L:ℝ)]
  have hh : (L:ℝ) ≤ Real.exp ((L:ℝ)/2) := by
    rw [show (L:ℝ)/2 = L/4+L/4 by ring,Real.exp_add]
    have he := Real.add_one_le_exp ((L:ℝ)/4)
    nlinarith [sq_nonneg ((L:ℝ)/4-1)]
  have h2 : (B:ℝ) ≤ Real.exp (2*L) := by
    refine le_trans (b:=(L:ℝ)^3) (by exact_mod_cast hb) ?_
    apply le_trans (pow_le_pow_left₀ hl hh 3)
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by norm_num; linarith)
  calc
    _ ≤ 2*Real.exp L*(Real.exp (2*L)*Real.exp (-(a+4)*L)) + Real.exp (-(a+1)*L) := by
      gcongr
    _ = Real.exp (-(a+1)*L)+Real.exp (-(a+1)*L)+Real.exp (-(a+1)*L) := by
      rw [mul_assoc,← Real.exp_add,← Real.exp_add,show (L:ℝ)+(2*L + -(a+4)*L) =
        -(a+1)*L by ring,two_mul]
    _ ≤ _ := QueryPulse.three_errors hL a

theorem routed_approx {n : ℕ} {x y : X → Space n} {g : ℝ} (ha : Approx x y g δ) :
    Routed x y g δ := by
  obtain ⟨a,c,hc,e⟩ := ha
  exact ⟨n+a,Nat.le_add_right _ _,Nat.le_add_right _ _,c,hc,
    fun i => by simpa only [ReachPad_add] using e i⟩

theorem paid_of_active {D L r t z : ℕ} {a : ℝ} {l : List Query}
    {ys : Schedule M d w L r a}
    (hl : QueryPulseThreshold.threshold (a+4+6) 1 r ≤ L)
    (hm : (M:ℝ) ≤ Real.exp L) (ht : 4 < t) (hz : z < t)
    (h : ∀ k : Fin (M+1), 0 < k.val → ∀ q ∈ l, ∀ y ∈ ys k q,
      InteractionLayerPrice.Active (carrier k.val d) (UnitInput M d w)
        (QueryPulseThreshold.callBits L (a+4+6) 1 r) M D (M*L^z) y) :
    Paid D t l ys := by
  intro k hk q hq
  exact InteractionLayerPrice.session hl hm ht hz (h k hk q hq)

variable [Nonempty (Fin d)]

set_option maxHeartbeats 1800000 in
theorem direct {h' : ℝ} (hd : 2 ≤ d) (l : List Query) (hδ : 0 ≤ δ)
    (h : ∀ k : Fin (M+1), 0 < k.val →
      TwoWay (fun x : UnitInput M d w => small k.val (encoded 1 (extend x.val) k))
        (fun x => small k.val (applied l (extend x.val) k)) G δ)
    (he : Close (result (M:=M) (w:=w) (d:=d) (by omega) l)
      (basis (by omega) (Real.exp (-Real.pi*h')) ) 0 ε) :
    AppendPort.Change M d w (by omega) (Real.exp (-Real.pi*h'))
      (directPrice M d G) (((M:ℝ)+1)*δ+ε) := by
  have ha := controlled_boxes (by omega : 1 ≤ d) hδ
    (fun x : UnitInput M d w => encoded 1 (extend x.val))
    (fun x => applied l (extend x.val)) (fun x k hk => by rw [applied,if_pos hk]) h
  have r := (routed_approx ha).trans he.routed
  rw [Nat.cast_zero,add_zero] at r
  rw [AppendPort.Change,← AppendPort.column_one]
  apply RectShift.normalized (column_norm hd zero_lt_one) (column_norm hd (Real.exp_pos _))
  simp only [← column_sum] at r
  exact r

open QuerySegmentsSession QuerySegmentsBank QueryPulseThreshold
open QueryPhysical (Library)
open PhaseLogCalls (Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)

/-- A bank and the prices of the well-formed tables suffice for one
coherent Change at all lengths, with the explicit controlled-block bill. -/
theorem joint {a : ℝ} (ha : 0 ≤ a) :
    ∃ B : ℝ, 0 < B ∧ ∀ {L r : ℕ}, threshold (a+4+6) 1 r ≤ L →
      B ≤ L → ∃ n p : ℕ, Odd p ∧ (program n p (-1)).length ≤ L^3 ∧
      Inside (-1) (program n p (-1)) ∧
      ∀ {M d w D G R t : ℕ} [Nonempty (Fin d)] {δ h : ℝ} {lib : Library},
      ∀ hd : 2 ≤ d, (M:ℝ) ≤ Real.exp L → M ≤ D^2 → w ≤ D → (D:ℝ) ≤ Real.exp L →
      (-1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r) →
      Bank lib (callBits L (a+4+6) 1 r) M d D G R δ →
      δ ≤ Real.exp (-callExponent (a+4+6) 1 r * L) →
      2 ≤ t → G ≤ L^t → R ≤ L^t →
      ∃ ys : Schedule M d w L r a, Valid D (program n p (-1)) ys ∧
        (Paid D t (program n p (-1)) ys →
          AppendPort.Change M d w (by omega) (Real.exp (-Real.pi*h))
            (directPrice M d (bill M L r t a (program n p (-1)))) (Real.exp (-a*L))) := by
  obtain ⟨B,hB,hs⟩ := common_script (show 0 ≤ a+1 by linarith)
  refine ⟨B,hB,?_⟩
  intro L r hl hb
  have hL := (base hl).1
  obtain ⟨n,p,hp,hcount,hi,he⟩ := hs L (by omega) hb
  refine ⟨n,p,hp,hcount,hi,?_⟩
  intro M d w D G R t _ δ h lib hd hM hMD hw hD hh hbank hδ ht hG hR
  obtain ⟨ys,hy,hu⟩ := sectors ha hl hM hMD hw hD hh hbank hδ ht hG hR hi
  refine ⟨ys,hy,?_⟩
  intro hpay
  have hc := he (w:=w) hd hM ((Nat.cast_le.mpr hbank.scale).trans hD) h ⟨hh.1,hh.2.1⟩
  apply RectEncoder.weaken (direct hd _ (by positivity) (hu hpay) hc) le_rfl
  exact aggregate_error hL hM hcount a

end FourierSchur.InteractionLayerLength

end
end

-- Interaction Layer Share Change
section

/-! The full variable-length change at the physical AppendPort interface.
The positive-length path acts on padded words. The length register is
copied only at entry and erased at exit. The same bank witnesses the
billed circuit, the reverse action and the normalized-column change. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model QueryPhysical InteractionLayerLength
open InteractionLayerPrice (peak)
open QuerySegmentsBank (Bank)
open PhaseLogCalls (Query Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)
variable {M d w D p G R g W T : ℕ} {h δ ε η : ℝ} {lib : Library}

def charge (M d G g W : ℕ) := tagFee M d + (g+W*G) + tagFee M d

theorem row_error (hδ : 0 ≤ δ) (hW : W ≤ T*capBill M) :
    W*(δ + roundoff p M d D) ≤ T*accuracy p M d D δ := by
  rw [accuracy,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (by unfold roundoff; positivity)

theorem shared (hB : Bank lib p M d D G R δ)
    {x y : UnitInput M d w → Space (RectRegisters.A M d + RectRegisters.A M d)}
    {u v : UnitInput M d w × Positive M → Space (RectRegisters.A M d + RectRegisters.A M d)}
    (hx : Reach x (collect weight u) (tagFee M d))
    (hy : Reach (collect weight v) y (tagFee M d))
    (h : Path p D M d (UnitInput M d w) u v g W ε) (hn : ∀ i, ‖x i‖ ≤ 1) :
    InteractionLayerPrice.Paid lib x y (charge M d G g W) (W*G) (peak M D G)
      (ε + W*(δ+roundoff p M d D)) := by
  have ht := h.paid hB weight (fun i => (QuerySegmentsBank.reach_norm hx i).trans_le (hn i))
  have hc := ((InteractionLayerPrice.Paid.ordinary hx.close).trans ht).trans
    (InteractionLayerPrice.Paid.ordinary hy.close)
  simp only [zero_add,add_zero] at hc
  exact hc

variable [Nonempty (Fin d)]

theorem realize (hd : 2 ≤ d) (hB : Bank lib p M d D G R δ) (l : List Query)
    (h : Path p D M d (UnitInput M d w)
      (live (by omega) initial) (live (by omega) (finalAmp l)) g W ε) :
    InteractionLayerPrice.Paid lib (basis (M:=M) (w:=w) (by omega : 1 ≤ d) 1)
      (result (by omega) l) (charge M d G g W) (W*G) (peak M D G)
      (ε + W*(δ+roundoff p M d D)) :=
  shared hB (forward (by omega)) (backward (by omega) l) h
    (fun i => (basis_norm hd zero_lt_one i).le)

theorem change (hd : 2 ≤ d) (hB : Bank lib p M d D G R δ) (l : List Query)
    (hp : Path p D M d (UnitInput M d w)
      (live (by omega) initial) (live (by omega) (finalAmp l)) g W ε)
    (he : Close (result (M:=M) (w:=w) (d:=d) (by omega) l)
      (basis (by omega) (Real.exp (-Real.pi*h))) 0 η) :
    InteractionLayerPrice.Paid lib (basis (M:=M) (w:=w) (by omega : 1 ≤ d) 1)
      (basis (by omega) (Real.exp (-Real.pi*h))) (charge M d G g W) (W*G) (peak M D G)
      (ε + W*(δ+roundoff p M d D)+η) ∧
    AppendPort.Change M d w (by omega) (Real.exp (-Real.pi*h))
      (charge M d G g W + W*G*R : ℕ) (ε + W*(δ+roundoff p M d D)+η) := by
  have hc := (realize hd hB l hp).trans (InteractionLayerPrice.Paid.ordinary he)
  rw [Nat.add_zero,Nat.add_zero] at hc
  exact ⟨hc,lift_change hd (Real.exp_pos _) (hc.close hB.prices)⟩

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Dynamic Forward
section

/-! A common forward circuit for all branches of a rotation. The control,
scan key, word and spectator register are obtained only once and shared
by every capacity table. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerDynamic
open Model BitCircuit RoutingCircuit
open QueryCapacity (buckets)
open QueryScan (Input len)
open ElementaryFixed (quant W)
open InteractionLayerRoute (searchFee search_from readFee readRows_from rows table fullBits)
open InteractionLayerEvolve.Copies (Reg)
open InteractionLayerShare (wrap gather)
open RectMark (addr addr_cost)
variable {X S A : Type} [Encoding A] {M w K N p d n B C U T : ℕ} {input : X → A}

def charge (p M d w K N : ℕ) :=
  searchFee M w N (width (W p)) + 2 * readFee M w K N (width (Fin d))

def fee (p M d w : ℕ) := (∑ K ∈ buckets M, charge p M d w K (4*M/K)) + 2

theorem block_from (K N : ℕ) {z : X → Input (2*M) w} {t : X → W p}
    {u : X → Tableaux.Word (2*M) d} (hz : From input z 0)
    (ht : From input t 0) (hu : From input u 0) :
    From input (fun x => buffer (z x) (t x) (u x) K N) (charge p M d w K N) := by
  let f := fun x => (z x,fun _ : Fin (2*M) => addr (t x))
  let g := fun x => (z x,fun i : Fin (2*M) => addr (u x i))
  have hf : From input f 0 := hz.pair (From.wires (fun _ => ht.map (addr_cost _)))
  have hg : From input g 0 := hz.pair (From.wires (fun i => (hu.get i).map (addr_cost _)))
  have hs := hf.trans ((search_from M w K (width (W p)) N).restrict f)
  have hr (c : Bool) := hg.trans ((readRows_from M w K N (width (Fin d)) c).restrict g)
  simpa only [charge,buffer,f,g,zero_add,two_mul] using hs.pair ((hr false).pair (hr true))

theorem forward (p : ℕ) (hd : 1 ≤ d) (e : Fin (2*M) ≃ S)
    (z : X → Input (2*M) w) (t : X → ℝ) (u : X → S → Fin d) (tag : X → Bits n)
    (h : ∀ x i, len (z x) i ≤ M) (hz : From input z B)
    (ht : From input (fun x => quant p (t x)) C) (hu : From input (fun x i => u x (e i)) U)
    (hτ : From input (fun x => Reg.mk (tag x)) T) :
    From input (fun x => Reg.mk (rows p (fullBits p (fun _ => t x) (z x) e ⟨0,hd⟩
      (fun _ => false) (u x)) (tag x) (table M {d}))) ((B+(C+(U+T)))+fee p M d w) := by
  let f := fun x => (z x,quant p (t x),u x ∘ e,Reg.mk (tag x))
  let v := fun x => fullBits p (fun _ => t x) (z x) e ⟨0,hd⟩ (fun _ => false) (u x)
  have hf : From input f (B+(C+(U+T))) := hz.pair (ht.pair (hu.pair hτ))
  apply hf.trans
  have h₀ := From.self f
  have hg : From f (fun x => Reg.mk (rows p (v x) (tag x) (table M {d})))
      (0 + (∑ _j ∈ ({d} : Finset ℕ), ∑ K ∈ buckets M, charge p M d w K (4*M/K)) + 2) := by
    refine gather (B:=fun K _ => charge p M d w K (4*M/K)) (v:=v) (tag:=tag)
      h₀.snd.snd.snd ?_
    intro K hK j hj
    obtain rfl := Finset.mem_singleton.mp hj
    have hb := block_from K (4*M/K) (z:=z) (t:=fun x => quant p (t x)) (u:=fun x => u x ∘ e)
      h₀.fst h₀.snd.fst h₀.snd.snd.fst
    exact ⟨_,_,wrap hb,fun i hi => slot p hd e z t u h hK ⟨i,hi⟩⟩
  simpa only [fee,Finset.sum_singleton,zero_add] using hg

end FourierSchur.InteractionLayerDynamic

end
end

-- Interaction Layer Dynamic Budget
section

/-! Cost of the three joins at one scale, in both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.InteractionLayerDynamic
open BitCircuit
open InteractionLayerRoute (HeaderKey Pick Head searchFee rankFee directoryFee rosterFee
  headFee readFee returnFee reverseFee)
open Capacity (Index)
variable {M H a b w m n K N : ℕ}

structure Room (M w H : ℕ) : Prop where
  pos : 0 < M
  key : w ≤ H
  size : Nat.clog 2 M + 1 ≤ H

variable (r : Room M w H)
include r

theorem Room.scale : 1 ≤ H := (Nat.le_add_left _ _).trans r.size

theorem Room.one : M ≤ M*H^3 := Nat.le_mul_of_pos_right _ (pow_pos r.scale _)

theorem Room.index : Nat.clog 2 (2*(2*M)+1) ≤ 3*H := by
  have hn : Nat.clog 2 (2*(2*M)+1) ≤ Nat.clog 2 M + 3 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have := Nat.le_pow_clog (by decide : 1 < 2) M
    have := r.pos
    omega
  have := r.size
  omega

theorem Room.lookup (ha : a ≤ 8*H) (hb : b ≤ 8*H)
    (hp : 0 < m+n) (hu : m+n ≤ 6*M) :
    LabelRankJoin.cost a b m n ≤ 500000000*(M*H^3) := by
  let c := Nat.clog 2 (2*(m+n))
  have hc : c ≤ 5*H := by
    have hn : c ≤ Nat.clog 2 M + 4 := by
      apply Nat.clog_le_of_le_pow
      rw [pow_add]
      have := Nat.le_pow_clog (by decide : 1 < 2) M
      omega
    have := r.size
    omega
  have hh := r.scale
  have h₃ : H ≤ H^3 := Nat.le_self_pow (by decide) _
  have hs : SortedJoin.nodes a b (m+n) ≤ 409500000*(M*H^3) := by
    have hn : SortedJoin.nodes a b (m+n) ≤ SortedJoin.budget a b (m+n) := by
      have := SortedJoin.budget_bound a b (m+n) hp
      omega
    have hw : a+b+c ≤ 21*H := by omega
    exact hn.trans ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 130000 hu) hw)
      (Nat.pow_le_pow_left hc 2)).trans_eq (by ring))
  have h₁ : (m+n)*((a+1)*2+2) ≤ 120*(M*H^3) :=
    (Nat.mul_le_mul hu (by omega : (a+1)*2+2 ≤ 20*H^3)).trans_eq (by ring)
  have h₂ : n*(2+b*3) ≤ 156*(M*H^3) :=
    (Nat.mul_le_mul (by omega : n ≤ 6*M) (by omega : 2+b*3 ≤ 26*H^3)).trans_eq (by ring)
  unfold LabelRankJoin.cost
  omega

theorem Room.scan (hw : n ≤ H) :
    2*M*QueryScan.rate (2*M) n ≤ 2500000000000*(M*H^3) := by
  have := r.index
  have := r.scale
  have ht : n + Nat.clog 2 (2*(2*M)+1)+1 ≤ 5*H := by omega
  exact (Nat.mul_le_mul_left (2*M) (Nat.mul_le_mul_left 10000000000
    (Nat.pow_le_pow_left ht 3))).trans_eq (by ring)

theorem Room.rank : rankFee (2*M) w ≤ 6000000000000*(M*H^3) := by
  have := r.index
  have := r.scale
  have h₃ : H ≤ H^3 := Nat.le_self_pow (by decide) _
  have ht : 12*CapacityCircuit.bits (2*M)+25 ≤ 61*H^3 := by
    unfold CapacityCircuit.bits
    omega
  have hu : 2*M*(12*CapacityCircuit.bits (2*M)+25) ≤ 122*(M*H^3) :=
    (Nat.mul_le_mul_left (2*M) ht).trans_eq (by ring)
  have h₁ := r.scan r.key
  have h₂ := r.scan (Nat.zero_le _)
  unfold rankFee
  omega

theorem Room.search (hN : N ≤ 4*M) (hb : b ≤ 8*H) :
    searchFee M w N b ≤ 7000000000000*(M*H^3) := by
  have hm := r.pos
  have hv : width (HeaderKey M) ≤ 8*H := by
    change 1+Nat.clog 2 (2*(2*M)+1) ≤ 8*H
    have := r.index
    have := r.scale
    omega
  have hh := r.lookup (m:=2*M) (n:=N) hv hb (by omega) (by omega)
  have hr := r.rank
  have he := r.one
  unfold searchFee directoryFee
  omega

theorem Room.table (hN : N ≤ 4*M) (hK : N*K ≤ 4*M) (hb : b ≤ 8*H) :
    readFee M w K N b ≤ 12000000000000*(M*H^3) ∧
    returnFee M w K N b ≤ 12000000000000*(M*H^3) := by
  have hm := r.pos
  have hi := r.index
  have he := r.scale
  have hv : width (Pick M) ≤ 8*H := by
    simp only [Pick,Head,width_product,SortedJoin.width_word]
    change 1+Nat.clog 2 (2*(2*M)+1)+(Nat.clog 2 (2*(2*M)+1)+1) ≤ 8*H
    omega
  have h₁ := r.lookup (m:=2*M) (n:=N*K) hv hb (by omega) (by omega)
  have h₂ := r.lookup (m:=N*K) (n:=2*M) hv hb (by omega) (by omega)
  have h₃ := r.scan r.key
  have h₄ := r.search (b:=width (Index (2*M))) hN (hi.trans (by omega))
  have h₅ := r.one
  unfold readFee returnFee headFee rosterFee reverseFee
  omega

end FourierSchur.InteractionLayerDynamic

end
end

-- Interaction Layer Return
section

/-! Read the current letters from the entire physical row. One circuit
handles all branch-dependent keys, occupied slots, and time controls.
No padding value is assumed at a vacant slot or inactive lane. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerReturn
open Model BitCircuit RoutingCircuit InteractionLayerRoute
open QueryScan (Input len)
open QueryCapacity (buckets)
open QueryCapacityPack (Letters pos_lt)
open QueryPhysical (Controls wiresCount)
open InteractionLayerEvolve (Copies lane)
open InteractionLayerEvolve.Copies (Reg)
open RoutingRecord (Word)
open LabelRankBits (widen narrow)
variable {X S : Type} {n M w d K p b h : ℕ}

/-- The word part of each slot follows its controls in the physical encoding. -/
def wire (p K d : ℕ) (i : Fin (K+K)) (j : Fin (Nat.clog 2 d)) :
    Fin (wiresCount p K d) :=
  NandCompiler.right (width (Controls p K)) (width (Tableaux.Word (K+K) d))
    (loc (Fin (K+K)) (width (Fin d)) (i,j))

def payload (p K d : ℕ) (i : Fin (K+K)) (v : Bits (wiresCount p K d)) :
    Word (Nat.clog 2 d) :=
  (RectMark.digits _).symm (v ∘ wire p K d i)

theorem payload_code (p K d : ℕ) (i : Fin (K+K)) (a : Controls p K)
    (y : Tableaux.Word (K+K) d) :
    payload p K d i (code (a,y)) = widen (y i) := by
  apply (RectMark.digits _).injective
  rw [payload,Equiv.apply_symm_apply]
  funext j
  change code (a,y) (wire p K d i j) =
    code (widen (y i)) (Fin.cast (SortedJoin.width_word _).symm j)
  rw [wire,HodgeLift.code_prod,NandCompiler.join_right,code_loc,LabelRankBits.code_fin,
    SortedJoin.code_word]
  rfl

theorem payload_copies (p K d : ℕ) (i : Fin (K+K)) (v : X → Bits (wiresCount p K d)) :
    Copies v (fun a => code (payload p K d i (v a))) := by
  intro j
  let l := Fin.cast (SortedJoin.width_word (Nat.clog 2 d)) j
  refine .inl ⟨wire p K d i l,fun a => ?_⟩
  exact congrFun ((RectMark.digits _).apply_symm_apply (v a ∘ wire p K d i)) l

def stripe (M d K : ℕ) (c : Bool) (u : SlotBits p) : Letters (4*M/K*K) (Nat.clog 2 d) :=
  fun k =>
    let a := (finProdFinEquiv : Fin (4*M/K) × Fin K ≃ Fin (4*M/K*K)).symm k
    payload p K d ((lane K).symm (c,a.2)) (u ⟨K,d,a.1.val⟩)

theorem stripe_from (u : X → SlotBits p) (tag : X → Bits n) (d : ℕ)
    (hk : K ∈ buckets M) (c : Bool) :
    From (fun a => Reg.mk (rows p (u a) (tag a) (table M {d})))
      (fun a => stripe M d K c (u a)) 2 := by
  apply Copies.decode
  · apply Copies.tab
    intro k
    let a := (finProdFinEquiv : Fin (4*M/K) × Fin K ≃ Fin (4*M/K*K)).symm k
    let g : Slot := ⟨K,d,a.1.val⟩
    have hg : g ∈ table M {d} :=
      table_mem.mpr ⟨hk,Finset.mem_singleton_self _,a.1.isLt⟩
    exact (Copies.rows_get u tag hg).trans
      (payload_copies p K d ((lane K).symm (c,a.2)) (fun t => u t g))
  · apply code_bijective
    unfold Letters
    rw [width_function,SortedJoin.width_word,Fintype.card_fun]
    rw [show Fintype.card (Word (Nat.clog 2 d)) = 2^(Nat.clog 2 d) from Fintype.card_fin _]
    rw [← pow_mul,Nat.mul_comm (Nat.clog 2 d)]

def probe (d : ℕ) (z : Input (2*M) w) (u : SlotBits p) (a : ℕ × Bool) :=
  collectRows z a.1 (4*M/a.1) a.2 (stripe M d a.1 a.2 u)

def arm (z : Input (2*M) w) (l : Fin (2*M)) := (box z l,(z l).2)

theorem probe_hit {z : Input (2*M) w} (hz : ∀ l, len z l ≤ M)
    (p : ℕ) (s : Bool → ℝ) (e : Fin (2*M) ≃ S) (blank : Fin d)
    (neg : Fin (2*M) → Bool) (u : S → Fin d) (l : Fin (2*M)) :
    probe d z (fullBits p s z e blank neg u) (arm z l) l = (true,widen (u (e l))) := by
  let K := box z l
  let c := (z l).2
  let i := QueryScan.pair z l
  obtain ⟨hk,hk',ha⟩ := allotted hz l
  let a : Fin (4*M/K) := ⟨_,ha⟩
  let r : Fin K := ⟨_,(pos_lt z l).trans_le hk'⟩
  have hi : owner z ⟨K,d,a.val⟩ i := (get_owner hz (fun _ => d) l).1
  have hn : len z i ≤ K := (owner_size hz hi).2.1
  obtain ⟨q,hq⟩ := InteractionLayerEvolve.covered z i hn l (QueryScan.pair_mem z l).symm
  obtain ⟨_,hc,hr⟩ := InteractionLayerEvolve.address_spec z i q
  rw [hq] at hc hr
  have he : (c,r) = lane K q.val := Prod.ext hc (Fin.ext hr)
  change collectRows z K (4*M/K) c (stripe M d K c (fullBits p s z e blank neg u)) l = _
  rw [collect_hit (a:=a) (p:=r) hz hk le_rfl _ rfl rfl rfl]
  let read (v : Fin (4*M/K) × Fin K) :=
    payload p K d ((lane K).symm (c,v.2)) (fullBits p s z e blank neg u ⟨K,d,v.1.val⟩)
  have ht : stripe M d K c (fullBits p s z e blank neg u) (finProdFinEquiv (a,r)) =
      payload p K d ((lane K).symm (c,r)) (fullBits p s z e blank neg u ⟨K,d,a.val⟩) :=
    congrArg read (finProdFinEquiv.symm_apply_apply (a,r))
  rw [ht,fullBits_hit p s e blank neg u hz hi,payload_code,he,Equiv.symm_apply_apply,
    InteractionLayerEvolve.full_word,dif_pos q.property]
  exact congrArg (fun j => (true,widen (u (e j)))) hq

theorem probe_miss {z : Input (2*M) w} (hz : ∀ l, len z l ≤ M)
    (d : ℕ) (v : SlotBits p) {a : ℕ × Bool} (hk : a.1 ∈ buckets M)
    {l : Fin (2*M)} (hn : arm z l ≠ a) : probe d z v a l = (false,0) := by
  apply collect_miss hz hk le_rfl
  by_cases ht : box z l = a.1
  · exact .inr fun e => hn (Prod.ext ht e)
  · exact .inl ht

/-- The actual slot circuit gives the same response as an ideal read
followed by its inverse, including every miss at every other scale. -/
theorem probe_read {z : Input (2*M) w} (hz : ∀ l, len z l ≤ M)
    (p : ℕ) (s : Bool → ℝ) (e : Fin (2*M) ≃ S) (blank : Fin d)
    (neg : Fin (2*M) → Bool) (u : S → Fin d) (a : ℕ × Bool) (hk : a.1 ∈ buckets M) :
    probe d z (fullBits p s z e blank neg u) a =
      collectRows z a.1 (4*M/a.1) a.2 (fun i =>
        (readRows z a.1 (4*M/a.1) a.2 (fun l => widen (u (e l))) i).2) := by
  funext l
  by_cases hy : arm z l = a
  · subst a
    exact (probe_hit hz p s e blank neg u l).trans
      (restore_letters hz (fun j => widen (u (e j))) l).symm
  · refine (probe_miss hz d _ hk hy).trans (collect_miss hz hk le_rfl _ ?_).symm
    by_cases ht : box z l = a.1
    · exact .inr fun q => hy (Prod.ext ht q)
    · exact .inl ht

theorem probe_from (z : X → Input (2*M) w) (u : X → SlotBits p)
    (tag : X → Bits n) (d : ℕ) (a : ℕ × Bool) (hk : a.1 ∈ buckets M) :
    From (fun t => (z t,Reg.mk (rows p (u t) (tag t) (table M {d}))))
      (fun t => probe d (z t) (u t) a)
      (2 + returnFee M w a.1 (4*M/a.1) (Nat.clog 2 d)) := by
  let src t := (z t,Reg.mk (rows p (u t) (tag t) (table M {d})))
  have hs := From.self src
  have hv := hs.fst.pair (hs.snd.trans (stripe_from u tag d hk a.2))
  exact hv.trans ((collectRows_from M w a.1 (4*M/a.1) (Nat.clog 2 d) a.2).restrict
    (fun t => (z t,stripe M d a.1 a.2 (u t))))

/-- A single selection stage consumes all lookup results. Its cost excludes
the join, which is charged only once across the entire array. -/
abbrev Batch (m b : ℕ) := (Fin m → Bool × Word b) × Letters m b

def update {m : ℕ} (v : Batch m b) : Letters m b :=
  fun l => if (v.1 l).1 then (v.1 l).2 else v.2 l

theorem update_from (m b : ℕ) :
    From (fun v : Batch m b => v) update (m*(b*3)) := by
  apply From.tab
  intro i
  have h := From.self (fun v : Batch m b => v)
  exact ((h.fst.get i).fst.select (h.fst.get i).snd (h.snd.get i)).weaken
    (by rw [SortedJoin.width_word,Nat.zero_add])

theorem narrow_from (m : ℕ) (hd : 0 < d) :
    From (fun v : Letters m (Nat.clog 2 d) => v) (fun v i => narrow hd (v i))
      (m*(7*Nat.clog 2 d+9)) := by
  apply From.tab
  intro i
  exact (((From.self _).get i).map (LabelRankBits.narrow_cost hd)).weaken (by simp)

def stepFee (M w d K : ℕ) :=
  2 + returnFee M w K (4*M/K) (Nat.clog 2 d) + 2*M*(Nat.clog 2 d*3)

def arms (M : ℕ) := (buckets M) ×ˢ (Finset.univ : Finset Bool)

def fee (M w d : ℕ) :=
  (2 + ∑ a ∈ arms M, stepFee M w d a.1) + 2*M*(7*Nat.clog 2 d+9)

def selected (z : Input (2*M) w) (v : Fin (2*M) → Fin d) (T : Finset (ℕ × Bool)) :
    Letters (2*M) (Nat.clog 2 d) :=
  fun l => if arm z l ∈ T then widen (v l) else 0

section
variable (p : ℕ) (s : X → Bool → ℝ) (z : X → Input (2*M) w) (e : Fin (2*M) ≃ S)
  (blank : Fin d) (neg : X → Fin (2*M) → Bool) (tag : X → Bits n) (u : X → S → Fin d)

def slots (x : X) : SlotBits p := fullBits p (s x) (z x) e blank (neg x) (u x)

def source (x : X) := Reg.mk (rows p (slots p s z e blank neg u x) (tag x) (table M {d}))

theorem tag_from :
    From (source p s z e blank neg tag u) (fun x => Reg.mk (tag x)) 2 :=
  (Copies.rows_tag (slots p s z e blank neg u) tag (table M {d})).assemble

theorem selected_from (hz : ∀ x l, len (z x) l ≤ M)
    (T : Finset (ℕ × Bool)) (hT : T ⊆ arms M) :
    From (fun x => (z x,source p s z e blank neg tag u x))
      (fun x => selected (z x) (u x ∘ e) T) (2 + ∑ a ∈ T, stepFee M w d a.1) := by
  induction T using Finset.induction_on with
  | empty =>
    let empty : Letters (2*M) (Nat.clog 2 d) := fun _ => 0
    have he : (fun x => selected (z x) (u x ∘ e) ∅) = fun _ : X => empty := by
      funext x l
      simp [selected,empty]
    rw [he,Finset.sum_empty,Nat.add_zero]
    exact LabelRankBits.const _ empty
  | @insert a T ha ih =>
    have hk : a.1 ∈ buckets M := (Finset.mem_product.mp (hT (Finset.mem_insert_self _ _))).1
    let v := slots p s z e blank neg u
    let f x : Batch (2*M) (Nat.clog 2 d) :=
      (probe d (z x) (v x) a,selected (z x) (u x ∘ e) T)
    have hf := (probe_from z v tag d a hk).pair (ih (Finset.Subset.trans
      (Finset.subset_insert a T) hT))
    have hh := hf.trans ((update_from _ _).restrict f)
    have he : (fun x => update (f x)) = fun x => selected (z x) (u x ∘ e) (insert a T) := by
      funext x l
      by_cases hy : arm (z x) l = a
      · have hy' : probe d (z x) (v x) a l = (true,widen (u x (e l))) :=
          hy ▸ probe_hit (hz x) p (s x) e blank (neg x) (u x) l
        simp [update,f,selected,hy',hy]
      · have hy' := probe_miss (hz x) d (v x) hk hy
        simp [update,f,selected,hy',hy]
    rw [he] at hh
    rw [Finset.sum_insert ha]
    exact hh.weaken (by unfold stepFee; omega)

theorem reverse_keyed (hz : ∀ x l, len (z x) l ≤ M) :
    From (fun x => (z x,source p s z e blank neg tag u x)) (fun x => u x ∘ e)
      (fee M w d) := by
  have hd := Nat.zero_lt_of_lt blank.isLt
  let f x := selected (z x) (u x ∘ e) (arms M)
  have hv := selected_from p s z e blank neg tag u hz (arms M) (Finset.Subset.refl _)
  have ht := hv.trans ((narrow_from (2*M) hd).restrict f)
  have he : (fun x i => narrow hd (f x i)) = fun x => u x ∘ e := by
    funext x i
    have hm : arm (z x) i ∈ arms M :=
      Finset.mem_product.mpr ⟨(allotted (hz x) i).1,Finset.mem_univ _⟩
    simp only [f,selected,if_pos hm,LabelRankBits.narrow_widen]
  rw [he] at ht
  exact ht

theorem reverse (hz : ∀ x l, len (z x) l ≤ M)
    (hk : From (source p s z e blank neg tag u) z h) :
    From (source p s z e blank neg tag u) (fun x => u x ∘ e) (h + fee M w d) :=
  (hk.pair (From.self _)).trans (reverse_keyed p s z e blank neg tag u hz)

theorem reverse_pair (hz : ∀ x l, len (z x) l ≤ M)
    (hk : From (fun x => Reg.mk (tag x)) z h) :
    From (source p s z e blank neg tag u) (fun x => (Reg.mk (tag x),u x ∘ e))
      (h + fee M w d + 4) := by
  have ht := tag_from p s z e blank neg tag u
  exact (ht.pair (reverse p s z e blank neg tag u hz (ht.trans hk))).weaken (by omega)

theorem reverse_join (hz : ∀ x l, len (z x) l ≤ M)
    (hk : From (fun x => Reg.mk (tag x)) z h) :
    From (source p s z e blank neg tag u)
      (fun x => Reg.mk (NandCompiler.join (tag x) (code (u x ∘ e)))) (h + fee M w d + 4) := by
  have ht := InteractionLayerShare.wrap (reverse_pair p s z e blank neg tag u hz hk)
  simp only [HodgeLift.code_prod] at ht
  exact ht

end
end FourierSchur.InteractionLayerReturn

end
end

-- Interaction Layer Unpack Cells
section

/-! Reading the retained tag, the scanned keys, the idle letters and one
arm of every occupied or padded slot in a bucket. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerUnpack
open Finset Model BitCircuit RoutingCircuit QueryKey
open InteractionLayerEvolve InteractionLayerRoute
open RoutingRecord (Word)
open QueryCapacityPack (Letters)
open QueryCapacity (buckets)
open QueryScan (Input)
open PrefixCoordinates (Sites)
open LabelRankBits (widen)
open Copies (Reg)
variable {X : Type} {n m M d p K j : ℕ}
  {e : Fin (2*M) ≃ Sites M} {rs : Layer (Sites M) d} {sizes : Finset ℕ}

theorem widen_copies (a : X → Fin j) :
    Copies (fun t => code (a t)) (fun t => code (widen (a t))) := by
  intro i
  refine .inl ⟨⟨i.val,i.isLt.trans_eq (SortedJoin.width_word _)⟩,fun t => ?_⟩
  exact (SortedJoin.code_word (widen (a t)) i).trans
    (LabelRankBits.code_fin (a t) ⟨i.val,i.isLt.trans_eq (SortedJoin.width_word _)⟩).symm

theorem word_surj (w : ℕ) : Function.Surjective (code (A:=Word w)) :=
  code_bijective _ (by rw [SortedJoin.width_word]; exact Fintype.card_fin _)

def extract (p K : ℕ) (hj : 0 < j) : Bits (QueryPhysical.wiresCount p K j) → Loaded p K j :=
  Function.extend code id (fun _ => ((ElementaryFixed.quant p 0,false,NandCompiler.zeros K,
    NandCompiler.zeros K),fun _ => ⟨0,hj⟩))

theorem extract_code (p K : ℕ) (hj : 0 < j) (a : Loaded p K j) :
    extract p K hj (code a) = a :=
  (Encoding.inj (A:=Loaded p K j)).extend_apply _ _ _

theorem slot_code (g : Slot) (hj : 0 < g.j) (p : ℕ) (s : Bool → ℝ)
    (e : Fin (2*M) ≃ Sites M) (rs : Layer (Sites M) d) (m : ℕ)
    (z : Input (2*M) (keyBits (2*M) d)) (x : Sites M → Fin d) :
    code (extract p g.K hj (cutBits p s e Prod.fst rs m z x g)) =
      cutBits p s e Prod.fst rs m z x g := by
  rw [cutBits,dif_pos hj]
  split <;> rw [extract_code]

def stripe (p M K : ℕ) (hj : 0 < j) (c : Bool) (u : SlotBits p) :
    Letters (4*M/K*K) (Nat.clog 2 j) := fun k =>
  let a := (finProdFinEquiv : Fin (4*M/K) × Fin K ≃ Fin (4*M/K*K)).symm k
  widen ((extract p K hj (u ⟨K,j,a.1.val⟩)).2 ((lane K).symm (c,a.2)))

variable (p : ℕ) (s : X → Bool → ℝ) (e : Fin (2*M) ≃ Sites M) (rs : X → Layer (Sites M) d)
  (m : ℕ) (sizes : Finset ℕ) (tag : X → Bits n) (x : X → Sites M → Fin d)

def keys (a : X) := encode e (rs a) m (x a ∘ e)

def cells (a : X) := cutBits p (s a) e Prod.fst (rs a) m (keys e rs m x a) (x a)

def source (a : X) := Reg.mk (cutRow p (s a) e (rs a) m sizes (tag a) (x a))

theorem back_tag : From (source p s e rs m sizes tag x) (fun a => Reg.mk (tag a)) 2 := by
  let v a := code (keys e rs m x a,idleLetter e (keys e rs m x a) (x a))
  exact ((Copies.rows_tag (cells p s e rs m x) (fun a => NandCompiler.join (tag a) (v a))
    (table M sizes)).trans (Copies.fst tag v)).assemble

theorem data_copies :
    Copies (fun a => (source p s e rs m sizes tag x a).bits)
      (fun a => code (keys e rs m x a,idleLetter e (keys e rs m x a) (x a))) := by
  let v a := code (keys e rs m x a,idleLetter e (keys e rs m x a) (x a))
  exact (Copies.rows_tag (cells p s e rs m x) (fun a => NandCompiler.join (tag a) (v a))
    (table M sizes)).trans (Copies.snd tag v)

theorem keys_from :
    From (source p s e rs m sizes tag x) (keys e rs m x) (2*M*2) := by
  have hh := data_copies p s e rs m sizes tag x
  simp_rw [HodgeLift.code_prod] at hh
  have hv := hh.trans (Copies.fst (fun a => code (keys e rs m x a))
    (fun a => code (idleLetter e (keys e rs m x a) (x a))))
  apply From.tab
  intro i
  exact (hv.trans (Copies.get (keys e rs m x) i)).decode
    (code_bijective _ (by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
      change _ = 2^(width (Word (keyBits (2*M) d))+1)
      rw [SortedJoin.width_word,pow_succ]))

def seed (hd : 0 < d) (a : X) (i : Fin (2*M)) :=
  digit hd (widen (idleLetter e (keys e rs m x a) (x a) i))

theorem seed_from (hd : 0 < d) :
    From (source p s e rs m sizes tag x) (seed e rs m x hd) (2*M*(2+digitFee d)) := by
  let v a := idleLetter e (keys e rs m x a) (x a)
  have hv := (data_copies p s e rs m sizes tag x).trans (Copies.back (keys e rs m x) v)
  apply From.tab
  intro i
  have hw := (hv.trans (Copies.get v i)).trans (widen_copies (fun a => v a i))
  exact (hw.decode (word_surj _)).map (digit_cost hd _)

theorem stripe_from (hk : K ∈ buckets M) (hj' : j ∈ sizes) (hj : 0 < j) (c : Bool) :
    From (source p s e rs m sizes tag x)
      (fun a => stripe p M K hj c (cells p s e rs m x a)) (4*M/K*K*2) := by
  apply From.tab
  intro i
  let u := (finProdFinEquiv : Fin (4*M/K) × Fin K ≃ Fin (4*M/K*K)).symm i
  let g : Slot := ⟨K,j,u.1.val⟩
  let v a := extract p K hj (cells p s e rs m x a g)
  let q := (lane K).symm (c,u.2)
  have hg : g ∈ table M sizes := table_mem.mpr ⟨hk,hj',u.1.isLt⟩
  have hc := Copies.rows_get (cells p s e rs m x)
    (fun a => cutTag e (keys e rs m x a) (x a) (tag a)) hg
  have he : (fun a => cells p s e rs m x a g) = fun a => code (v a) :=
    funext fun a => (slot_code g hj p (s a) e (rs a) m (keys e rs m x a) (x a)).symm
  rw [he] at hc
  have hw := (hc.trans (Copies.back (fun a => (v a).1) (fun a => (v a).2))).trans
    (Copies.get (fun a => (v a).2) q)
  exact (hw.trans (widen_copies (fun a => (v a).2 q))).decode (word_surj _)

end FourierSchur.InteractionLayerUnpack

end
end

-- Interaction Layer Route Block
section

/-! Circuit for a whole capacity and alphabet block. The scan and sorted
joins are shared across all physical occurrences of that block. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open QueryKey RoutingCircuit BitCircuit RoutingRecord
open QueryCutLevel (Level)
open InteractionLayerEvolve (fiber decodeKey decode_site decode_owner decoded_idle signAt signBit
  lane control cutBits cutTag idleLetter slotChart assigned)
open QuerySegmentsStatic (Regular item)
open QueryCapacityPack (Letters entry)
open QueryScan (len)
open QueryCapacity (buckets)
open Model (Bits)
open ElementaryFixed (quant)
variable {n m d j M K N p : ℕ} {S : Type} [Fintype S] [DecidableEq S]

variable {X A : Type} [Encoding A] {f : X → A} {u v : ℕ}

def noticesFee (M d N : ℕ) :=
  (2*M)*(testCost d+2) + searchFee M (keyBits (2*M) d) N 2

def armFee (M d K N : ℕ) :=
  (2*M)*downFee d + readFee M (keyBits (2*M) d) K N (bits d)

def scanFee (M d K N : ℕ) :=
  noticesFee M d N + (armFee M d K N + armFee M d K N)

def selectedFee (p M d K N j u v : ℕ) :=
  v + (u + scanFee M d K N) + N*chipFee p K j

theorem receive_from (K N b : ℕ) :
    From (fun q : (Fin N → Cell 2) × (Fin (N*K) → Cell b) × (Fin (N*K) → Cell b) => q)
      (fun q => receive N K q.1 q.2.1 q.2.2) 0 := by
  let h := From.self (fun q : (Fin N → Cell 2) × (Fin (N*K) → Cell b) ×
    (Fin (N*K) → Cell b) => q)
  apply From.wires
  intro a
  refine (h.fst.get a).pair (From.pair (s:=0) (t:=0) ?_ ?_)
  · exact From.wires fun q => h.snd.fst.get (finProdFinEquiv (a,q))
  · exact From.wires fun q => h.snd.snd.get (finProdFinEquiv (a,q))

theorem each_from (p K N b : ℕ) (hj : 0 < j) :
    From (fun q : ClockPair p × (Fin N → Patch K b) => q)
      (fun q a => build hj q.1 (q.2 a)) (N*chipFee p K j) := by
  let h := From.self (fun q : ClockPair p × (Fin N → Patch K b) => q)
  apply From.tab
  intro a
  have r := (build_from hj p K b).restrict
    (fun q : ClockPair p × (Fin N → Patch K b) => (q.1,q.2 a))
  exact ((h.fst.pair (h.snd.get a)).trans r).weaken (by omega)

theorem pair_free {B C : Type} [Encoding B] [Encoding C] {a : X → B} {b : X → C}
    (ha : From f a 0) (hb : From f b u) : From f (fun i => (a i,b i)) u := by
  have h := ha.pair hb
  rw [Nat.zero_add] at h
  exact h

theorem after_free {B C : Type} [Encoding B] [Encoding C] {a : X → B} {b : X → C}
    (ha : From f a 0) (hb : From a b u) : From f b u := by
  have h := ha.trans hb
  rw [Nat.zero_add] at h
  exact h

variable {z : X → Keys (2*M) d} {x : X → Fin (2*M) → Fin d}
  (hv : ∀ a i, RectMark.addr (decodeKey (2*M) d (z a i).1) = (z a i).1)
include hv

theorem arm_from (K N : ℕ) (c : Bool) :
    From (fun a => (z a,x a))
      (fun a => readRows (z a) K N c (shifts (z a) (x a))) (armFee M d K N) := by
  let h := From.self (fun a => (z a,x a))
  have hp := pair_free h.fst (shifts_from hv x)
  unfold armFee
  exact hp.trans ((readRows_from M (keyBits (2*M) d) K N (bits d) c).restrict
    (fun a => (z a,shifts (z a) (x a))))

theorem scan_from (K N j : ℕ) (neg : Fin (2*M) → Bool) :
    From (fun a => (z a,x a))
      (fun a => scanned K N j neg (z a) (x a)) (scanFee M d K N) := by
  let h := From.self (fun a => (z a,x a))
  let f₁ := fun a => search (z a) K N (notices d j neg (z a))
  let f₂ := fun a => readRows (z a) K N false (shifts (z a) (x a))
  let f₃ := fun a => readRows (z a) K N true (shifts (z a) (x a))
  have he : From z f₁ (noticesFee M d N) := by
    unfold noticesFee
    exact (append_copy (notices_from hv neg j)).trans
      ((search_from M (keyBits (2*M) d) K 2 N).restrict
        (fun a => (z a,notices d j neg (z a))))
  have hp := (after_free h.fst he).pair
    ((arm_from (x:=x) hv K N false).pair (arm_from (x:=x) hv K N true))
  unfold scanFee
  exact wire_after hp ((receive_from K N (bits d)).restrict
    (fun a => (f₁ a,f₂ a,f₃ a)))

theorem selected_from (hz : From f z u) (hx : From f x 0)
    {s : X → Bool → ℝ} (ht : From f (fun a => times p (s a)) v)
    (K N : ℕ) (hj : 0 < j) (neg : Fin (2*M) → Bool) :
    From f (fun a => selected p K N hj (s a) neg (z a) (x a)) (selectedFee p M d K N j u v) := by
  have h := ht.pair ((hz.pair hx).trans (scan_from hv K N j neg))
  unfold selectedFee
  exact h.trans ((each_from p K N (bits d) hj).restrict
    (fun a => (times p (s a),scanned K N j neg (z a) (x a))))

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Link
section

/-! Reversible loading of the bisection bank. The branch index and the
whole site word index a single classical synthesis problem. Its circuit
extends linearly to arbitrary sector amplitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLink
open Model RoutingCircuit BitCircuit
open PrefixCoordinates (Sites)
open QueryCapacityPack (Sector Seq embed)
open InteractionLayerEvolve (cutFrame cutRow cutWidth clocks)
open InteractionLayerEvolve.Copies (Reg)
open InteractionLayerRoute (table span line keep duplicate tagFee)
open NandCompiler (ket join)
open SchurControl (store)
variable {J X : Type} {M d p n m a c : ℕ} {e : Fin (2*M) ≃ Sites M}
  {rs : QueryKey.Layer (Sites M) d} {sizes : Finset ℕ} {τ : J → Bits n} {s : J → Bool → ℝ}

abbrev Index (J : Type) (M d : ℕ) := J × (Sites M → Fin d)

def plain (d : ℕ) (e : Fin (2*M) ≃ Sites M) (τ : J → Bits n) (i : Index J M d) :=
  (Reg.mk (τ i.1),i.2 ∘ e)

def packed (p : ℕ) (e : Fin (2*M) ≃ Sites M) (rs : QueryKey.Layer (Sites M) d)
    (m : ℕ) (sizes : Finset ℕ) (τ : J → Bits n) (s : J → Bool → ℝ) (i : Index J M d) :=
  Reg.mk (cutRow p (s i.1) e rs m sizes (τ i.1) i.2)

def rowFee (p M d n : ℕ) (sizes : Finset ℕ) (a c : ℕ) :=
  192*(a+c)+3*(n+width (Seq (2*M) d)+span p (cutWidth n M d) (table M sizes))

def loadFee (p M d n : ℕ) (sizes : Finset ℕ) (a c : ℕ) :=
  tagFee (2*M) d n + rowFee p M d n sizes a c

theorem row
    (hf : From (plain d e τ) (packed p e rs m sizes τ s) a)
    (hb : From (packed p e rs m sizes τ s) (plain d e τ) c) :
    Reach (fun i : Index J M d => ket (join (τ i.1) (code (i.2 ∘ e))))
      (fun i => ket (cutRow p (s i.1) e rs m sizes (τ i.1) i.2))
      (rowFee p M d n sizes a c) := by
  have h := Reach.of_from hf hb
  simp only [plain,HodgeLift.code_prod] at h
  exact h

theorem frame
    (hf : From (plain d e τ) (packed p e rs m sizes τ s) a)
    (hb : From (packed p e rs m sizes τ s) (plain d e τ) c)
    (v : X → J → Sector (Sites M) d) :
    Reach (fun x : X × J => line e (τ x.2) (v x.1 x.2))
      (fun x => cutFrame p (s x.2) e rs m sizes (τ x.2) (v x.1 x.2))
      (rowFee p M d n sizes a c) := by
  let f := fun i : Σ _ : X × J, Sites M → Fin d => (i.1.2,i.2)
  exact Reach.sum (J:=fun _ : X × J => Sites M → Fin d)
    ((row hf hb).reindex f) (fun x i => v x.1 x.2 i)

theorem load [Fintype J] (hτ : Function.Injective τ)
    (hf : From (plain d e τ) (packed p e rs m sizes τ s) a)
    (hb : From (packed p e rs m sizes τ s) (plain d e τ) c)
    (v : X → J → Sector (Sites M) d) :
    Reach (fun x => embed d e hτ (WithLp.toLp 2 (v x)))
      (fun x => store τ (fun j => cutFrame p (s j) e rs m sizes (τ j) (v x j)))
      (loadFee p M d n sizes a c) :=
  (duplicate e hτ v).trans (keep (u:=fun x j => line e (τ j) (v x j))
    (v:=fun x j => cutFrame p (s j) e rs m sizes (τ j) (v x j)) τ (frame hf hb v))

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Shared
section

/-! A common slot sweep for a controlled family of cuts. The list of
rectangles, both masks, the site order and the subdivision level may
all depend on the coherent branch. Only the bank dimensions are fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLink
open Finset QueryKey QueryCutLevel QuerySegmentsStatic QuerySegmentsTemplate
open InteractionLayerRoute QueryPhysical
open InteractionLayerEvolve
open QueryCapacity (requests)
open QueryCutLevelRows (Cuts)
open InteractionLayerWire (hamiltonian field)
open Model (Bits)
open PrefixCoordinates (Sites)
open ModeDecomposition (rotation)
variable {M d D n w : ℕ} {X : Type}
  {sizes : Finset ℕ} {rs : X → Layer (Sites M) d} {m : X → ℕ}
  (p : ℕ) (e : X → Fin (2*M) ≃ Sites M)
  (hl : ∀ x, Level (m x) (rs x)) (hs : ∀ x, Static (rs x))
  (hr : ∀ x, Regular Prod.fst (rs x))
  (hsize : ∀ j ∈ sizes, 0 < j) (hj : ∀ x, ∀ r ∈ rs x, r.1.I.card ∈ sizes)
  (hw : w ≤ D) (t : X → ℝ) (ht : ∀ x, |t x| ≤ 1) (tag : X → Bits n)
  (u : ∀ x, QueryFlow.Sector (sector (e x) (rs x) w))

include hl hs hr hsize hw ht in
theorem shared_step {L : List Slot} {g : Slot} (hg : g ∈ table M sizes) (hn : g ∉ L) :
    let y (P : List Slot) (x : X) :=
      sweepFrame p D (t x) (e x) (rs x) (m x) sizes (tag x) (QueryFlow.embed (e x) _ (u x)) P
    Step p g.K g.j D (y L) (y (L ++ [g])) := by
  intro y
  obtain ⟨h,f,rest,hp,hr'⟩ := lens p (cutWidth n M d) (table_nodup M sizes) hg
  have hj : ∀ q ∈ table M sizes, 0 < q.j :=
    fun q hq => hsize _ (table_mem.mp hq).2.1
  refine ⟨h,f,?_⟩
  intro x k
  dsimp only [y]
  rw [sweep_fibers,sweep_fibers,split_sum,split_sum]
  refine Mixture.ideal (s:=clocks (t x)) (fun b => ?_) (Mixture.sum ?_)
  · cases b <;> simpa [clocks] using ht x
  intro z
  by_cases h : ∃ v, fiber (e x) (rs x) (m x) z v
  · obtain ⟨v,hv⟩ := h
    have hz : ∀ i, QueryScan.len z i ≤ M := by
      rw [← show encode (e x) (rs x) (m x) (v ∘ e x) = z from hv]
      exact cut_bound (e x) (hl x) (hs x) (hr x) v
    exact cut_mixture p (tag x) f rest hp hr' hj hz (hl x) (hs x) (hr x) (hj g hg) hn v (t x) hw (u x) k
  · let _ : IsEmpty {v // fiber (e x) (rs x) (m x) z v} := ⟨fun v => h ⟨v.val,v.property⟩⟩
    refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => i.elim,?_,?_⟩ <;>
      simp [fiberFrame,PiLp.zero_apply]

include hl hs hr hsize hj hw ht in
theorem shared_cut :
    Schedule p D (requests M sizes)
      (fun x => cutFrame p (clocks (t x)) (e x) (rs x) (m x) sizes (tag x)
        (QueryFlow.embed (e x) _ (u x)))
      (fun x => cutFrame p (clocks (t x)) (e x) (rs x) (m x) sizes (tag x)
        (QueryPrecision.evolution (hamiltonian (rs x)) D (t x)
          (QueryFlow.embed (e x) _ (u x)))) := by
  let v (L : List Slot) (x : X) :=
    sweepFrame p D (t x) (e x) (rs x) (m x) sizes (tag x) (QueryFlow.embed (e x) _ (u x)) L
  have sweep' : Schedule p D ((table M sizes).map Slot.key) (v []) (v (table M sizes)) := by
    refine sweep (table M sizes) v ?_
    intro L g R h
    have hg : g ∈ table M sizes := by rw [← h]; exact List.mem_append_right _ List.mem_cons_self
    have hn : g ∉ L := by
      intro hm
      have hd : (L ++ g :: R).Nodup := h.symm ▸ table_nodup M sizes
      exact (List.nodup_append.mp hd).2.2 g hm g List.mem_cons_self rfl
    exact shared_step p e hl hs hr hsize hw t ht tag u hg hn
  have he (x) := sweep_end p D (t x) (e x) (hl x) (hs x) (hr x) (hj x) (tag x)
    (QueryFlow.embed (e x) _ (u x))
  simp only [v,table_map,sweep_start,he] at sweep'
  exact sweep'

include hl hsize hj hw ht in
theorem shared_middle (hc : ∀ x, Cuts (rs x)) (l : X → Fin 3) :
    let v (x : X) := rotation (field (rs x)) (-QuerySegments.sample (l x))
      (QueryFlow.embed (e x) _ (u x))
    Schedule p D (requests M sizes)
      (fun x => cutFrame p (clocks (-t x)) (e x) (rs x) (m x) sizes (tag x) (v x))
      (fun x => cutFrame p (clocks (-t x)) (e x) (rs x) (m x) sizes (tag x)
        (QueryPrecision.evolution (hamiltonian (rs x)) D (-t x) (v x))) := by
  have hs' (x) : Static (rs x) := by
    obtain ⟨_,_,_,hm,hb⟩ := (hc x).2.2
    exact QueryKey.of_batch hm hb
  choose v hv using fun x => phase_stable (hc x) (-QuerySegments.sample (l x)) (u x)
  dsimp only
  simp_rw [hv]
  exact shared_cut p e hl hs' (fun x => (hc x).1) hsize hj hw (fun x => -t x)
    (fun x => by simpa using ht x) tag v

end FourierSchur.InteractionLayerLink

end
end
