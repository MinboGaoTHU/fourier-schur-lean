import FourierSchur.Interactions.LinkPlan
import FourierSchur.HarmonicAnalysis.HaarFinalTraceGroup
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.Recursion.RecursionNodeBatch
import FourierSchur.HarmonicAnalysis.HaarPolyWeight
import FourierSchur.CircuitPrimitives.ElementarySeries
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import FourierSchur.Interactions.SharePulse
import FourierSchur.Interactions.LedgerNarrow
import FourierSchur.CircuitPrimitives.SmallQFTLog
import FourierSchur.Gaussian.Sign
import FourierSchur.HarmonicAnalysis.PulseGridBoxes
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.RowOperations.RowHalvingScaleLayer
import FourierSchur.Gaussian.StatePreparation
import FourierSchur.Arithmetic.ModularOperations
import FourierSchur.Synthesis.EffectiveLibrary
import FourierSchur.HarmonicAnalysis.HermiteState
import FourierSchur.HarmonicAnalysis.PieriSpectrum

-- Digital Pulse Flag
section

/-! # Algorithm 7.2, length-test bit and its cleanup
The comparator reads the supplied group length. No promise on the
payload is required on any overflowing length.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.DigitalPulse
open Model Control BitCircuit NandCompiler GridFlagAux RoutingCircuit
open SmallCycleControl ShuffleLift
open scoped Classical Matrix.Norms.L2Operator
variable {n m K b : ℕ} {B δ : ℝ} {X : Type}

def overflowTag (i d : Digit K) : Bits (registers K) :=
  code (d,decide (i < d))

theorem test (i : Digit K) :
    Reach (fun d => ket (off d)) (fun d => ket (overflowTag i d)) (price K) := by
  let a := fun d : Digit K => (d,false)
  let b := fun d : Digit K => (d,decide (i < d))
  have f := From.self a
  have g := From.self b
  have u := fin_compare (K+1)
  unfold Compare at u
  exact Reach.of_from (f.fst.pair ((f.fst.pair (SchurFront.from_const a i)).map u))
    (g.fst.pair (SchurFront.from_const b false))

theorem zero_control (i : Digit K) (c : Circuit n) :
    ∃ d : Circuit (registers K+n), d.length ≤ 22*c.length ∧
    ∀ (j : Digit K) (v : Space n), run d (tagged (overflowTag i j) v) =
      tagged (overflowTag i j) (if j ≤ i then run c v else v) := by
  let s : Layout (registers K) 1 (bits K) := turn (flat (bits K) 1)
  let e := turn (flat (registers K) n)
  obtain ⟨d,hd,ed⟩ := controlled_circuit c false
  refine ⟨place (promote e s) d,by rw [place_length]; exact hd,?_⟩
  intro j v
  have h : overflowTag i j (s (.inl 0)) = decide (i < j) := by
    unfold overflowTag
    rw [code_pair]
    exact pack_right (flat (bits K) 1) (code (decide (i < j))) (code j) 0
  apply (Model.split e).injective
  apply PiLp.ext
  intro u
  rw [promote_control e s _ _ d ed]
  simp only [e,tagged,slot_block]
  by_cases hu : u = overflowTag i j
  · subst u
    simp [h]
  · simp [hu]

def guardedCost (K : ℕ) (B : ℝ) := (price K:ℝ) + 22*B + price K

/-- On a failed length test the payload can be arbitrary. Both length and
    flag are restored by reversing the exact comparison. -/
theorem length_test (i : Digit K) (j : X → Digit K) (v w : X → Space n)
    (hδ : 0 ≤ δ) (h : RoutedBoth (fun x : {x // j x ≤ i} => v x.val)
      (fun x => w x.val) B δ) (ho : ∀ x, i < j x → w x = v x) :
    RoutedBoth (fun x => tagged (off (j x)) (v x))
      (fun x => tagged (off (j x)) (w x)) (guardedCost K B) δ := by
  have hh : Routed (fun x => tagged (overflowTag i (j x)) (v x))
      (fun x => tagged (overflowTag i (j x)) (w x)) (22*B) δ := by
    obtain ⟨N,hn,_,c,hc,he⟩ := h
    obtain ⟨d,hd,ed⟩ := zero_control i c
    refine ⟨registers K+N,Nat.add_le_add_left hn _,Nat.add_le_add_left hn _,d,?_,?_⟩
    · refine (Nat.cast_le.mpr hd).trans ?_
      rw [Nat.cast_mul,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left hc (by norm_num)
    intro x
    unfold tagged at ed ⊢
    rw [Reach.pad_front hn,Reach.pad_front hn,ed,← map_sub,LinearIsometry.norm_map]
    split
    · next hx => exact (he ⟨x,hx⟩).1
    · next hx => rw [ho x (lt_of_not_ge hx),sub_self,norm_zero]; exact hδ
  have ht := (test i).reindex j
  have ha := (change_tag ht v).close.routed
  have hb := (change_tag ht.symm w).close.routed
  apply Routed.both
  simpa only [guardedCost,zero_add,add_zero] using (ha.trans hh).trans hb

/-- An overflow has no data promise whatsoever, and its length can be
    any retained value above capacity. -/
abbrev FlagInput (X : Type) (K b n : ℕ) :=
  X ⊕ ({j : Digit (K+b^2) // b^2 < j.val} × Space n)

def threshold (K b : ℕ) : Digit (K+b^2) := ⟨b^2,by omega⟩

def lengthCode (d : X → Digit (b^2)) : FlagInput X K b n → Digit (K+b^2)
  | .inl x => ⟨(d x).val,by have := (d x).isLt; omega⟩
  | .inr x => x.1.val

def payload (v : X → Space n) : FlagInput X K b n → Space n
  | .inl x => v x
  | .inr x => x.2

def guarded (K : ℕ) (d : X → Digit (b^2)) (v : X → Space n) (x : FlagInput X K b n) :=
  tagged (off (lengthCode d x)) (payload v x)

theorem guarded_use (K : ℕ) (d : X → Digit (b^2)) (v w : X → Space n)
    (hδ : 0 ≤ δ) (h : RoutedBoth v w B δ) :
    RoutedBoth (guarded K d v) (guarded K d w) (guardedCost (K+b^2) B) δ := by
  apply length_test (threshold K b) (lengthCode d) (payload v) (payload w) hδ
  · obtain ⟨N,hx,hy,c,hc,he⟩ := h
    refine ⟨N,hx,hy,c,hc,?_⟩
    rintro ⟨x,hx⟩
    cases x with
    | inl x => exact he x
    | inr x =>
      change x.1.val.val ≤ b^2 at hx
      exact False.elim ((not_lt_of_ge hx) x.1.property)
  · rintro (x|x) hx
    · change b^2 < (d x).val at hx
      exact False.elim (not_lt_of_ge (Nat.le_of_lt_succ (d x).isLt) hx)
    · rfl

open HaarDynamics HaarFinalParam HaarTail PulseCoordinate
attribute [local instance] axes_neZero
variable {g r L j D : ℕ} {A a c τ : ℝ}

/-- The length and coordinate cutoffs coincide with those in
    schedule_overflow and schedule_matrix_failure. -/
def Cell.of_chosen (hg : ∃ h : ℕ, g = 2^h) (dual : Bool) (y : PulseChoice)
    (γ : Fin g) (t : ℝ) (hL : 240 ≤ L) (ht : |t| ≤ duration L j)
    (z : Axis g r → ZMod (axes A c L)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) ((L:ℝ)^degree j))
    (k : ℕ) (hk : k ≤ (capacity r L j)^2) (x : V k (2*r)) (hx : ‖x‖ = 1) :
    Cell g r (capacity r L j) (degree j) A c L where
  p := chosen r hg dual y
  a := γ
  t := t
  z := z
  u := u
  k := ⟨k,Nat.lt_succ_of_le hk⟩
  x := x
  hp := (chosen_allowed r hg dual y).phase
  ht := ht.trans (duration_range hL j).2
  hu := hu
  good := le_of_not_gt (fun h => hz ⟨γ,h⟩)
  hx := hx

theorem capacity_room (r : ℕ) (hL : 240 ≤ L) (j : ℕ) : 2*r ≤ capacity r L j :=
  Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < L) _)

theorem capacity_exp (hg : g = Moments.groupCount K (HaarFinalParam.bits L j D))
    (hr : r = Moments.groupSize K (HaarFinalParam.bits L j D))
    (hL : 240 ≤ L) (ha : (power j:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L)) :
    (capacity r L j : ℝ) ≤ Real.exp ((a+degree j+2)*L) := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hgr := (chosen_regime hL ha hD hg hr).2.1
  have hn := (chosen_nonzero hg hr).out
  have hg' : 0 < g := Nat.pos_of_ne_zero fun h => hn (by rw [h,zero_mul])
  have hr' : (r:ℝ) ≤ Real.exp ((a+1)*L) :=
    (by exact_mod_cast Nat.le_mul_of_pos_left r hg' : (r:ℝ) ≤ ((g*r:ℕ):ℝ)).trans hgr
  have h2 : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp (L:ℝ)]
  have hp : (L:ℝ)^degree j ≤ Real.exp (degree j * L) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (L:ℝ)]) _
  unfold capacity
  push_cast
  refine (mul_le_mul (mul_le_mul h2 hr' (by positivity) (by positivity))
    hp (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith

theorem capacity_two [NeZero r] (hL : 240 ≤ L) (j : ℕ) : 2 ≤ capacity r L j :=
  (Nat.le_mul_of_pos_right 2 (NeZero.pos r)).trans (capacity_room r hL j)

def directCharge (F B : ℝ) (s E b : ℕ) (τ A c L : ℝ) :=
  4*(F*((b^2:ℕ):ℝ)^4 * Real.log (((b^2:ℕ):ℝ) /
    Real.exp (-(A+c+2+12)*L))^s) + B*(b:ℝ)^τ*L^E

def Stage (K g r b C : ℕ) (A c L : ℝ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (B : ℝ) :=
  ∀ (I : Type) [Fintype I] (t : ℕ) (p : I → Bits t), Function.Injective p →
    RoutedBoth (branches p (guarded K (fun x : Cell g r b C A c L => x.k)
      (fun x => x.src hr hb)))
      (branches p (guarded K (fun x : Cell g r b C A c L => x.k)
        (fun x => x.dst hr hb)))
      (guardedCost (K+b^2) B) (Real.exp (-A*L))

theorem stage_of_group {C : ℕ} {L : ℝ} (K g : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (h : RoutedBoth (fun x : Group (2*r) b (repeats L C) (cellError r (axes A c L)) =>
      x.src hb (precision A c L)) (fun x => x.dst hb (precision A c L)) B (Real.exp (-A*L))) :
    Stage K g r b C A c L hr hb B := by
  intro I hi t p hp
  obtain ⟨N,hx,hy,d,hd,hstep⟩ := h
  have hh : RoutedBoth (fun x : Cell g r b C A c L => x.src hr hb)
      (fun x => x.dst hr hb) B (Real.exp (-A*L)) :=
    ⟨N,hx,hy,d,hd,fun x => hstep (x.group hr)⟩
  exact add_reference p hp _ _ (Real.exp_pos _).le
    (guarded_use K (fun x : Cell g r b C A c L => x.k) _ _ (Real.exp_pos _).le hh)

/-- The controlled repetition stage at the actual capacity (7.2), with
    a direct implementation of the Fourier calls. The supplied length
    register is retained and the additional flag returns to zero. -/
theorem guarded_cells (hτ : Rank.omega < τ) (hA : 0 < A) (ha : (power j:ℝ) ≤ a) :
    let c := a+(degree j:ℝ)+2
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (K D L g r : ℕ) [NeZero r] (hL : 240 ≤ L),
      g = Moments.groupCount K (HaarFinalParam.bits L j D) →
      r = Moments.groupSize K (HaarFinalParam.bits L j D) →
      (D:ℝ) ≤ Real.exp (a*L) → (A+4*c+2)/Real.log 2 + 4 ≤ L →
      Stage K g r (capacity r L j) (degree j) A c L (capacity_room r hL j)
        (capacity_two hL j) (repeats L (degree j) *
        directCharge F B s E (capacity r L j) τ A c L) := by
  let c := a+(degree j:ℝ)+2
  have hc : (degree j:ℝ)+2 ≤ c := by unfold c; linarith [Nat.cast_nonneg (α:=ℝ) (power j)]
  have hc' : 2 ≤ c := by linarith
  obtain ⟨F,B,s,E,hF,hB,h⟩ := direct_accurate hτ hA hc'
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro K D L g r hr hL hg hr' hD hL'
  let b := capacity r L j
  have hb := capacity_two (r:=r) hL j
  have hu := capacity_room r hL j
  have he : (b:ℝ) ≤ Real.exp (c*L) := capacity_exp hg hr' hL ha hD
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hstep := h (2*r) b (repeats L (degree j)) L _ hb
    (repeats_pos hl _) hl hL' he (repeats_le hl hc) (cellError_nonneg _ _)
    (cellError_precision hl hc' hL' hA hu hb he)
  exact stage_of_group K g hu hb hstep

end FourierSchur.DigitalPulse

end
end

-- Pulse Coordinate Schedule
section

/-! # The coordinate promise of Algorithm 7.2 on arbitrary entangled inputs
All seed components and all reference components share one pulse sequence.
The union of failing groups is taken before estimating the norm.
-/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseCoordinate
open FockUnitary HaarLoops HaarPulse Pulse HaarDynamics HaarFinalParam
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l g r K D L c h : ℕ} {a C A : ℝ}

theorem schedule_matrix_failure {I : Type*}
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero (g*r) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (q : PulseChoice) (hA : Real.exp (A+4*(a+1)) ≤ L) :
    let op := chosen r (chosen_count hg) dual
    let v := fun i => seed (E:=W k l g r) (B:=Waves (States k l g r) g r) (I:=Fin dist.n) (failed k l (op q) ((L:ℝ)^degree c))
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h)
    (Summable fun i => ‖v i‖^2) ∧ Real.sqrt (∑' i, ‖v i‖^2) ≤ Real.exp (-(A*L)) := by
  let op := chosen r (chosen_count hg) dual
  let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h
  let Z := (family k l g r).lift.mapMatrix (HaarExpand.zMatrix k l (op q))
  let T := (Z^(2*L)).trace
  let R := (L:ℝ)^degree c
  have hp : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hR : 0 < R := pow_pos hp _
  have ht' := lemma_7_4_schedule (k:=k) (l:=l) (g:=g) (r:=r) (K:=K) (c:=c)
    (h:=h) hg hr dual dist x p t hL ha hl hD hC hd hh hk hk' hx ht q
  have hs (i : I) := seed_bound (E:=W k l g r) (B:=Waves (States k l g r) g r)
    (I:=Fin dist.n) (failed k l (op q) R) T (m:=R^(2*L)) (by positivity)
    (tail (k:=k) (l:=l) (op q) hR.le (by omega : 0 < L)) (v i)
  have hu := reference_bound
    (x:=fun i => seed (E:=W k l g r) (B:=Waves (States k l g r) g r) (I:=Fin dist.n) (failed k l (op q) R) (v i))
    (y:=fun i => diag (Fin dist.n) T (v i))
    (m:=R^(2*L)) (by positivity) hs ht'.2.1.1 ht'.2.1.2
  exact ⟨hu.1,hu.2.trans (tail_exp hL hA c)⟩

end FourierSchur.PulseCoordinate

end
end

-- Pulse Grid Physical
section

/-! # First Cartesian moments on the actual evolved state -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r h : ℕ} {T : ℝ}
open FockFields

def qPoly (k l : ℕ) (q : Bool) (m : Axis g r) : (family k l g r).poly :=
  (Q_ready (States k l g r) q m).op

def qPhysical (k l : ℕ) (q : Bool) (m : Axis g r) :=
  (family k l g r).lift (qPoly k l q m)

theorem oriented (k l : ℕ) (q b : Bool) (m : Mode g r) :
    physicalX k l (q,b,m) = normFactor r •
      (qPhysical k l q (m,false) + phase b • qPhysical k l q (m,true)) := by
  unfold physicalX qPhysical
  rw [← map_smul,← map_add,← map_smul]
  apply congrArg (family k l g r).lift
  apply Subtype.ext
  change fockMap (States k l g r) g r (entry r q b m) = normFactor r •
    (fockMap (States k l g r) g r (Q q (m,false)) +
      phase b • fockMap (States k l g r) g r (Q q (m,true)))
  rw [entry,map_smul,map_add,map_smul]

theorem component_bound [NeZero r] (q : Bool) (m : Mode g r) (x : W k l g r)
    {C : ℝ} (hb : ∀ b, ‖physicalX k l (q,b,m) x‖ ≤ C) (a : Bool) :
    ‖qPhysical k l q (m,a) x‖ ≤ √(2*(r:ℝ)) * C := by
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  have twice (w : W k l g r) : ‖w+w‖ = 2*‖w‖ := by
    rw [← two_smul ℂ w,norm_smul_inner (H:=W k l g r)]
    norm_num
  let u := qPhysical k l q (m,false) x
  let v := Complex.I • qPhysical k l q (m,true) x
  have ht (b : Bool) :
      ‖u + (if b then -v else v)‖ ≤ √(2*(r:ℝ)) * C := by
    have hx := hb b
    rw [oriented,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.smul_apply,
      norm_smul_inner (H:= W k l g r),normFactor,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      inv_mul_le_iff₀ (by positivity)] at hx
    cases b <;> simpa only [HaarQuadrature.phase, Bool.false_eq_true, if_true, if_false, neg_smul, u,v] using hx
  have h₀ : ‖u + v‖ ≤ _ := ht false
  have h₁ : ‖u + -v‖ ≤ _ := ht true
  have hv : ‖v‖ = ‖qPhysical k l q (m,true) x‖ := by
    rw [show v = _ from rfl,norm_smul_inner (H:=W k l g r),Complex.norm_I,one_mul]
  cases a
  · change ‖u‖ ≤ _
    have hi := norm_add_le (u+v) (u + -v)
    rw [show u + v + (u + -v) = u + u by abel,twice] at hi
    linarith
  · rw [← hv]
    have hi := norm_sub_le (u+v) (u + -v)
    rw [show u + v - (u + -v) = v + v by abel,twice] at hi
    linarith

def spread (g r h : ℕ) (T : ℝ) := √(2*(r:ℝ)) * (2 + h*(3*((g*r:ℕ):ℝ)*T))

theorem actual_component [NeZero g] [NeZero r]
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (ψ : States k l g r) (q : Bool) (m : Axis g r) :
    ‖qPhysical k l q m (run p t ((family k l g r).incl (initial g r ψ)) h)‖ ≤
      spread g r h T * ‖ψ‖ := by
  obtain ⟨m,a⟩ := m
  rw [spread,mul_assoc]
  refine component_bound q m _ (fun b => ?_) a
  have hi := crude_signed (N:=1) (d:=1) p t hk hl ha hT ht ψ le_rfl (fun _ => (q,b,m))
  simpa only [chain_cons,chain_zero,mul_one,Nat.cast_one,one_mul,pow_one] using hi

end FourierSchur.PulseGrid

end
end

-- Padded Round
section

/-! # Algorithm 7.1. A fixed subdivision for the whole time interval -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PaddedPhysical
open GridSymbol HaarDynamics HaarFinalParam FockUnitary HaarLoops
open FourierSchur.Pulse
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner

variable {L g r k l K d : ℕ} {A a C : ℝ}
def repetitions (L : ℕ) (A a : ℝ) := PaddedTime.rounds L countPower (smallPower (A+1) (a+1))

theorem schedule_count (hL : 240 ≤ L) (A a : ℝ) (dual : Bool) (y : ℝ) :
    repetitions L A a * (schedule L dual y).length ≤
      L^(countPower+4+smallPower (A+1) (a+1)*4+countPower) :=
  PaddedTime.pulse_count (smallPower (A+1) (a+1)) _ (schedule_budget hL dual y).1

theorem schedule_error (hL : 240 ≤ L)
    (he : (2*(countPower+4+smallPower (A+1) (a+1)*4))^2 ≤ L) :
    (repetitions L A a:ℝ) * Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) :=
  PaddedTime.rounds_error A _ (by omega) he

theorem time_recovered (hL : 240 ≤ L) (hd : 1 ≤ d)
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d)) (A a : ℝ) :
    let N := repetitions L A a
    0 < N ∧ ∀ x : ℝ, |x| ≤ 1 →
      let y := x * ((g*r:ℕ):ℝ) / d
      |PaddedTime.scale y N| ≤ ((L:ℝ)^(smallPower (A+1) (a+1)))⁻¹ ∧
      (N:ℝ) * ((if y < 0 then (-1:ℝ) else 1) * PaddedTime.scale y N ^ 4) = y := by
  have hs : g*r = 2^bits L countPower d := by rw [hg,hr,Moments.group_partition]
  have hb := PaddedTime.fixed_subdivision hL hd hs (smallPower (A+1) (a+1))
  exact ⟨hb.1,fun _ hx => hb.2 _ (PaddedTime.rescale hx _ _)⟩

theorem tests_at_time [NeZero g] [NeZero r] (A : ℝ)
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hψ : ‖ψ‖ = 1)
    (x : ℝ) (hx : |x| ≤ 1) (i : ℕ) (q : PulseChoice) :
    let op := chosen r (chosen_count hg) dual
    let y := x * ((g*r:ℕ):ℝ) / d
    let σ := PaddedTime.scale y (repetitions L A a)
    let v := Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n op) ((schedule L dual y).take i) σ
      (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ)
    let Z := (HaarPulse.Pulse.family k l g r).lift.mapMatrix (HaarExpand.zMatrix k l (op q))
    let T := (HaarPulse.Pulse.family k l g r).lift.mapMatrix (HaarExpand.tMatrix k l (op q))
    let M := Real.exp ((4*(a+1))*L) * ((L:ℝ)^(degree countPower))^L
    ‖diag (Fin D.n) (Z^(2*L)).trace v‖ ≤ M ∧ ‖diag (Fin D.n) (T^(2*L)).trace v‖ ≤ M := by
  obtain ⟨hm,hs',_⟩ := chosen_regime hL ha hs hg hr
  have hσ := ((time_recovered hL hd hg hr A a).2 x hx).1
  exact schedule_tests (k:=k) (l:=l) (g:=g) (r:=r) (A:=A+1) (a:=a+1)
    (chosen_count hg) dual (x*((g*r:ℕ):ℝ)/d) D ψ hL (by linarith) hl hm hs' hC hD hk hk' hψ hσ i q

end FourierSchur.PaddedPhysical

end
end

-- Padded Vacuum Lift
section

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 140000
noncomputable section
namespace FourierSchur.PaddedPhysical
open GridSymbol HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops FockUnitary
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner

section Transfer
variable {I E V : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    (X : I → Module.End ℂ E) (Y : I → Module.End ℂ V)
    (e : E →ₗ[ℂ] V) (he : ∀ i u, Y i (e u) = e (X i u))
include he

theorem tree_intertwine (s : FourierSchur.Pulse.Tree I) (x : E) :
    treeEval Y s (e x) = e (treeEval X s x) := by
  induction s generalizing x with
  | letter i => exact he i x
  | fork s t hs ht =>
    simp only [treeEval,FourierSchur.Pulse.bracket,LinearMap.sub_apply,
      Module.End.mul_apply,hs,ht,map_sub]

theorem quartic_intertwine (v : List (ℝ × FourierSchur.Pulse.Tree I)) (x : E) :
    quarticEval v Y (e x) = e (quarticEval v X x) := by
  induction v with
  | nil => simp [quarticEval]
  | cons a v ih =>
    simp only [quarticEval,List.map_cons,List.sum_cons,LinearMap.add_apply,
      LinearMap.smul_apply,tree_intertwine X Y e he,map_add,map_smul] at ih ⊢
    rw [ih]
end Transfer

variable {k l g r n : ℕ} {I : Type}

theorem quartic_incl (p : I → HaarPulse.Pulse g r) (v : List (ℝ × FourierSchur.Pulse.Tree I))
    (x : Pulse.D k l g r) :
    quarticEval v (fun i => (p i).physicalH k l) ((family k l g r).incl x) =
      (family k l g r).incl (quarticEval v (fun i => (-Complex.I) • (p i).H k l) x) :=
  quartic_intertwine (E:=Pulse.D k l g r) (V:=Pulse.W k l g r)
    (fun i => (-Complex.I) • (p i).H k l) (fun i => (p i).physicalH k l)
    (family k l g r).incl.toLinearMap
    (fun i u => (family k l g r).lift_incl ((p i).hOp k l) u) v x

theorem quartic_eval_at (p : I → HaarPulse.Pulse g r)
    (v : List (ℝ × FourierSchur.Pulse.Tree I)) (x : Space k l g r n) (z : Fin n) :
    quarticEval v (gen k l n p) x z = quarticEval v (fun i => (p i).physicalH k l) (x z) := by
  let e : Space k l g r n →ₗ[ℂ] Pulse.W k l g r :=
    { toFun := fun u => u z, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (quartic_intertwine (E:=Space k l g r n) (V:=Pulse.W k l g r)
    (gen k l n p) (fun i => (p i).physicalH k l) e (fun _ _ => rfl) v x).symm

theorem quartic_on_vacuum (p : I → HaarPulse.Pulse g r) (v : List (ℝ × FourierSchur.Pulse.Tree I))
    (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r) (z : Fin D.n) :
    quarticEval v (gen k l D.n p) (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) z =
      (family k l g r).incl (quarticEval v (fun i => (-Complex.I) • (p i).H k l)
        (OpenProduct.physical dual D ψ z)) := by
  exact (quartic_eval_at (k:=k) (l:=l) (g:=g) (r:=r) (n:=D.n) p
    v (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) z).trans
    (quartic_incl (k:=k) (l:=l) (g:=g) (r:=r) p v (OpenProduct.physical dual D ψ z))

theorem quartic_on_prepared (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (y : ℝ)
    (D : Haar.Design (g*r)) (ψ : States k l g r) (z : Fin D.n) :
    let p := chosen r hg dual
    let v := terms (invert dual y)
    quarticEval v (gen k l D.n p) (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) z =
      (family k l g r).incl (quarticEval v (fun i => (-Complex.I) • (p i).H k l)
        (OpenProduct.physical dual D ψ z)) := by
  exact quartic_on_vacuum (k:=k) (l:=l) (g:=g) (r:=r) (chosen r hg dual)
    (terms (invert dual y)) dual D ψ z

end FourierSchur.PaddedPhysical

end
end

-- Schedule Reindex
section

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarDynamics HaarLoops HaarPulse HaarExpand Collective
open scoped Matrix

variable {g r : ℕ}

/-- The clean alphabet is the left summand, i.e. set zero. -/
def sums (g r : ℕ) : FockBasis.Alphabet g r ≃ Alphabet g r where
  toFun := Sum.elim (fun u => (0, u)) (fun u => (1, u))
  invFun := fun u => if u.1 = 0 then Sum.inl u.2 else Sum.inr u.2
  left_inv v := by cases v <;> simp
  right_inv v := by rcases v with ⟨i,u⟩; fin_cases i <;> simp

def full (g r : ℕ) : FockBasis.Alphabet g r ≃ Letter g r :=
  (sums g r).trans (alphabet g r)

/-- The second field puts the position in the row before the letter. -/
def modes (g r : ℕ) : FockCoupling.Entry g r ≃ Mode g r where
  toFun := Sum.elim (fun u => (false,u.1.1,u.1.2,u.2)) (fun u => (true,u.2.1,u.1,u.2.2))
  invFun := fun m => if m.1 then Sum.inr (m.2.2.1,(m.2.1,m.2.2.2))
    else Sum.inl ((m.2.1,m.2.2.1),m.2.2.2)
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with ⟨b,u,x,y⟩; cases b <;> rfl

theorem chosen_blocks (hg : ∃ b : ℕ, g = 2^b) (d w a m c : Bool)
    (x y : FockBasis.Alphabet g r) :
    (chosen r hg d (w,a,m,c)).change.val (full g r x) (full g r y) =
    (if a then FockBasis.M₂ ℂ g r else FockBasis.M₁ ℂ g r) x y := by
  change (chosen r hg d (w,a,m,c)).change.val (letterIndex (sums g r x))
    (letterIndex (sums g r y)) = _
  cases a <;> cases x with
  | inl x | inr x =>
    cases y with
    | inl y | inr y =>
      simp only [chosen,scheduled,Bool.false_eq_true,if_false,if_true,HaarExpand.rotation_apply]
      rcases x with ⟨i,j⟩
      rcases y with ⟨u,v⟩
      by_cases hi : i = u <;> by_cases hj : j = v <;>
        simp [blocks,sums,Numerical.matrix,FockBasis.M₁,FockBasis.M₂,FockBasis.W,
          Matrix.one_apply,hi,hj,Matrix.star_apply,walshGroup_entry] <;>
        simp [Ne.symm hj]
end FourierSchur.PaddedPhysical

end
end

-- Recursion Node Combine
section

/-! Physical requirements at Algorithm 5.1 sites. A row site needs
four scheduled basis changes and one narrow Fourier primitive. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open RowRecursionChild (Encoder)
open RowRecursionPrice (Supply tolerance boundary rows width Input)
open RecursionNodeRows (localCost)
open GateBounds (narrow)

structure Prices where
  leaf : ℝ
  leafPower : ℕ
  row : ℝ
  rowPower : ℕ
  smallPower : ℕ

def physical (L m _W : ℕ) (A : ℝ) (k : Prices) : Site → ℝ → Prop
  | .small, g => m*(20*(L:ℝ))^k.smallPower ≤ g
  | .leaf s v, g => k.leaf * (min m (s*v) : ℕ) * (L:ℝ)^k.leafPower ≤ g
  | .extend u s v, g =>
    let M := min m (s*v)
    ∃ G : RowRecursionPrice.Change → ℝ, ∃ f : ℝ,
      Supply L M u s v G (tolerance A L) ∧
      (narrow Main.data (boundary L M u v) v).has f (tolerance A L / 80) ∧
      localCost L M u s v G f k.row k.rowPower ≤ g
  | .perm r v inv, g => Perm m (.perm r v inv) g (Real.exp (-A*L))

def action (L m W : ℕ) (δ : ℝ) : Site → ℝ → Prop
  | .small, g => (narrow Main.data m W).both g δ
  | .leaf s v, g => ∀ hs : 1 ≤ s, Encoder m s v hs g δ
  | .extend u s v, g =>
    let M := min m (s*v)
    ∀ {U E x y : ℝ}, 0 ≤ x → 0 ≤ y →
    (∀ hu : 1 ≤ u, Encoder m u v hu U x) →
    (∀ hp : 1 ≤ rows L u s, Encoder m (rows L u s) (width M u v) hp E y) →
    ∀ hs : 1 ≤ s, Encoder m s v hs (U + g + E) (x + δ + y)
  | .perm r v inv, g => Perm m (.perm r v inv) g δ

theorem realize (A : ℝ) (ha : 0 < A) : ∃ k : Prices,
    ∀ {L m W : ℕ}, 100 ≤ L → 855+(A+1) ≤ (L:ℝ) → (m:ℝ) ≤ Real.exp L →
    1 ≤ W → W ≤ m → m ≤ 4^L →
    ∀ q ∈ program L m W, ∀ g, physical L m W A k q g →
      action L m W (Real.exp (-A*L)) q g := by
  obtain ⟨C,c,t⟩ := RecursionNodeRows.node A 3 ha
  obtain ⟨K,_,b,hb⟩ := SmallCapacity.terminal ha
  obtain ⟨p,hp⟩ := small_direct ha
  refine ⟨⟨K,b,C,c,p⟩,?_⟩
  intro L m W hl hL hm hw hm' hm'' q hq g h
  have h₄ : 4 ≤ L := by omega
  have h₇ : 7 ≤ (L:ℝ) := by exact_mod_cast (by omega : 7 ≤ L)
  have valid := (schedule h₄ hw hm' hm'').1 q hq
  cases q with
  | small =>
    have e := hp h₄ hw hm' hm'' hq
    apply GateBounds.reverse
    refine GateBounds.mono e h ?_
    rw [neg_mul]
    linarith [Real.exp_pos (-(A*L))]
  | leaf s v =>
    obtain ⟨hv,_,ho,hs,harea⟩ := valid
    intro hd
    have b' := hb (min m (s*v)) s v L (min_eq_right harea) hd hv ho
      (by linarith) (by exact_mod_cast hs)
    rw [neg_mul]
    exact RectEncoder.weaken b' h le_rfl
  | perm => exact h
  | extend u s v =>
    obtain ⟨hv,_,hi⟩ := valid
    obtain ⟨G,f,hg,hf,price⟩ := h
    have hs : s ≤ 2*m :=
      hi.upper.trans (Nat.mul_le_mul_left 2 (hi.site.trans (min_le_left _ _)))
    have he : ((s*v:ℕ):ℝ) ≤ Real.exp (3*L) := by
      rw [Nat.cast_mul,show 3*(L:ℝ) = L+L+L by ring,Real.exp_add, Real.exp_add]
      have h2 : (2:ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp (L:ℝ)]
      have ht : (s:ℝ) ≤ 2*m := by exact_mod_cast hs
      exact mul_le_mul (ht.trans (mul_le_mul h2 hm (by positivity) (by positivity)))
        ((Nat.cast_le.mpr (hv.trans hm')).trans hm) (by positivity) (by positivity)
    intro U E x y hx hy i j hpos
    have n := t (m:=m) rfl hi he h₇ (by linarith) hx hy i hg j hf hpos
    exact RectEncoder.weaken n (add_le_add (add_le_add le_rfl price) le_rfl) le_rfl

end FourierSchur.RecursionNode

end
end

-- Recursion Node Orient Assembly
section

/-! Permutation sites of Algorithm 5.1, instantiated with Algorithm 5.3.
The two Fourier primitives in the final row extension are taken from
the same global child list, including individual width clipping. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open RowRecursionChild (cap)
open RowRecursionPrice (boundary)
open RowHalvingScale (base rect calls scale Valid Call Supply tolerance cost)
open InitSchedule (size fits precision)
open GateBounds (narrow)
variable {L m W r v : ℕ} {inv : Bool}

theorem perm_mem (hq : Site.perm r v inv ∈ program L m W)
    (a : ℕ) (ha : a = rect L (cap m r v) r v ∨ a = boundary L (cap m r v) r v) :
    (a,v) ∈ requestList L m W := by
  apply List.mem_flatMap.mpr
  refine ⟨_,hq,?_⟩
  cases inv <;> rcases ha with rfl | rfl <;>
    simp [Site.requests,RowHalvingScale.fourier,cap]

theorem perm_assembly (A : ℝ) (hA : 0 ≤ A) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {L m W r v : ℕ} {inv : Bool},
    100 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    16*(InitCapacity.factor A 2 + 1) ≤ (L:ℝ) → 840+5*2+(A+1+1) ≤ (L:ℝ) →
    Site.perm r v inv ∈ program L m W →
    let M := cap m r v
    let q := precision A L
    ∃ J b : ℕ, (∀ j < J, ¬ fits M q (size (base L r) j)) ∧ fits M q (size (base L r) J) ∧
      J ≤ b ∧ (b:ℝ)+1 ≤ InitCapacity.factor A 2 * L ∧ size (base L r) J + M ≤ 2^b ∧
      (calls L M r v J).length = 2*J+4 ∧
      (∀ a ∈ calls L M r v J, Valid M r (scale A 2 L) a) ∧
      ∀ (G : Call → ℝ) (F : ℕ → ℕ → ℝ),
      Supply L M r v J G (tolerance A L) →
      (∀ i ∈ fourierChildren L m W,
        (narrow Main.data i.1 i.2).has (F i.1 i.2) (tolerance A L / 80)) →
      Perm m (.perm r v inv)
        (cost L M r v J b A 2 G (F (rect L M r v) (min W (rect L M r v)))
          (F (boundary L M r v) (min W (boundary L M r v))) K C e c +
          (if inv then signCost M else 0)) (Real.exp (-A*L)) := by
  obtain ⟨K,C,e,c,h⟩ := RowHalvingScale.assembly A 2 hA (by norm_num)
  refine ⟨K,C,e,c,?_⟩
  intro L m W r v inv hL hw hw' hm he hl hl' hq M q
  obtain ⟨_,hv,_,h₁,h₂,h₃⟩ := (schedule (by omega : 4 ≤ L) hw hw' hm).1 _ hq
  have hi : RowHalvingScale.Input L M r v :=
    ⟨by omega,h₁,h₂,h₃,min_le_right _ _⟩
  have hr := h₃.trans (min_le_left _ _)
  have ha : ((r*v:ℕ):ℝ) ≤ Real.exp (2*L) := by
    rw [Nat.cast_mul,two_mul,Real.exp_add]
    exact mul_le_mul ((Nat.cast_le.mpr hr).trans he)
      ((Nat.cast_le.mpr (hv.trans hw')).trans he) (by positivity) (by positivity)
  obtain ⟨J,b,hj,hf,hb,ht,hs,hn,hv',phys⟩ := h hi ha hl hl'
  refine ⟨J,b,hj,hf,hb,ht,hs,hn,hv',?_⟩
  intro G F hg hF
  have req := request_at hL hw hw' hm F hF
  have h₄ := req _ (perm_mem hq _ (.inl rfl))
  have h₅ := req _ (perm_mem hq _ (.inr rfl))
  exact perm_of_routed (RowHalvingScale.data hi).2.2.1 (phys G _ _ hg h₄ h₅)

end FourierSchur.RecursionNode

end
end

-- Recursion Node Supply
section

/-! A common node for Algorithm 5.1 and the tensor-power recursion.
Read ordinary gate and tensor receipts in site order, route the promised
widths of the direct Fourier calls, and give every nonempty segment its
two-way implementation. Wiring these pieces into the global inverse QFT
is a separate requirement. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FourierSchur.RecursionNode
open Recursion GateBounds
open TensorCall (Input exactInput exactOutput)
variable {p A c : ℝ}

theorem split_budget {L : ℝ} (hL : 1 ≤ L) (A : ℝ) :
    Real.exp (-(A+1)*L) + Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by
  have ht : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem supply (hp : Rank.omega < 2+p) (hA : 0 < A) (hc : 1 ≤ c) :
    ∃ F : ℝ, ∃ E : ℕ, 0 < F ∧
    ∀ {L m W P : ℕ} {xs : List Chunk}, 100 ≤ L → 1 ≤ W → W ≤ m →
      (m:ℝ) ≤ Real.exp L → List.Forall₂ (Receipt m P) (program L m W) xs →
      let B := multiplier L P
      B ≤ Real.exp (c*L) → F*(L:ℝ)^E ≤ B →
      ∃ D : Node m W B,
        List.ofFn D.d = capacities L m W ∧ List.ofFn D.a = xs.flatMap Chunk.tensors ∧
        ∀ X : ℝ, ∀ g : ℕ → ℕ → ℝ,
        let ε := Real.exp (-((A+1+2*c)+12)*L)
        (∀ i, (narrow Main.data (D.d i) (min W (D.d i))).has
          (g (D.d i) (min W (D.d i))) ε) →
        (∀ l, 2 ≤ l → l ≤ segmentSize (radius m W) X →
          (narrow Main.data l l).has (g l l) ε) →
        let zs := liveRows (segmentSize (radius m W) X) (xs.flatMap Chunk.tensors)
        let δ := Real.exp (-(A+1+2*c)*L)
        (∀ i ∈ requestList L m W,
          (narrow Main.data i.1 i.2).has (g i.1 (min W i.1)) ε) ∧
        (∀ z ∈ zs, ∀ ha : 2 ≤ z.1, ∀ b d : ℕ, 1 ≤ b → (b:ℝ) ≤ (L:ℝ)^(2*c) → d ≤ b →
          RoutedBoth (fun x : Input z.2 z.1 b d => exactInput ha x) (fun x => exactOutput ha x)
            (reserve B p g z) δ) ∧
        ((xs.map Chunk.gates).sum:ℝ) + invoice g (fourierChildren L m W) +
          (zs.map (reserve B p g)).sum ≤ D.work p X + D.children X g ∧
        (program L m W).length * Real.exp (-(A+1+4)*L) + zs.length*δ ≤ Real.exp (-A*L) := by
  obtain ⟨F,E,hF,h⟩ := segment_bank hp (show 0 < A+1 by linarith) (by linarith : 0 < c)
  refine ⟨F,E,hF,?_⟩
  intro L m W P xs hL hw hw' hm hs B hb hf
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hm' : m ≤ 4^L := by
    have hh : Real.exp L ≤ (4:ℝ)^L := by
      rw [← mul_one (L:ℝ),Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    exact_mod_cast hm.trans hh
  have hn : (m:ℝ) ≤ Real.exp (c*L) := hm.trans (Real.exp_le_exp.mpr
    (le_mul_of_one_le_left (by positivity) hc))
  obtain ⟨D,hd,ha,hg⟩ := compose hL hw hw' hm' hs
  refine ⟨D,hd,ha,?_⟩
  intro X g ε hd' ha' zs δ
  obtain ⟨h₁,h₂,h₃⟩ := h (X:=X) D hd ha hw' hn hb hf hl g hd' ha'
  have ho : ((xs.map Chunk.gates).sum : ℝ) ≤ m * B := by
    rw [mul_comm]
    unfold B multiplier
    exact_mod_cast hg
  refine ⟨request_at hL hw hw' hm' g ?_,h₁,h₂ _ ho,
    (add_le_add (error_sum hL hw hw' hm' hm (A+1)) h₃).trans (split_budget hl A)⟩
  intro i hi
  rw [fourierChildren,← hd,List.mem_map] at hi
  obtain ⟨k,hk,rfl⟩ := hi
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hk
  exact hd' j

end FourierSchur.RecursionNode

end
end

-- Row Halving Print Calls
section

/-! Polynomial-time printing of the entire ordered list of Algorithm 5.3.
Only L and the accuracy exponent use unary inputs. M, r and v use their
ordinary binary encodings. No TM for generating the requests is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.RowHalvingPrint
open EffectiveLibraryBits A2TM
open SmallUniform (nplus nprod small_of_cap)
open EffectiveLibraryBinary (nat_eq nat_sub nat_lt)
variable {α : Type} [Data α] {L M r v J A i : α → ℕ}

theorem finishCode_fast (hL : Fast L) (hM : Fast M) (hr : Fast r) (hv : Fast v)
    (hi : Fast i) :
    Fast (fun q => finishCode (L q) (M q) (r q) (v q) (i q)) := by
  have hb := base_fast hL hr
  have hw := width_fast hM hr hv
  have e₀ := hM.pair (hb.pair (hv.pair (fast_const false)))
  have e₁ := hM.pair ((rows_fast hL hr hb).pair (hw.pair (fast_const true)))
  have e₂ := hM.pair ((nprod (fast_const 2) (delta_fast hL hr)).pair (hw.pair (fast_const false)))
  have e₃ := hM.pair (hr.pair (hv.pair (fast_const true)))
  exact A2TM.choose (p:=fun q => i q = 0) (nat_eq.comp (hi.pair (fast_const 0))) e₀
    (A2TM.choose (p:=fun q => i q = 1) (nat_eq.comp (hi.pair (fast_const 1))) e₁
      (A2TM.choose (p:=fun q => i q = 2) (nat_eq.comp (hi.pair (fast_const 2))) e₂ e₃))

theorem requestAt_fast (hL : Fast L) (hM : Fast M) (hr : Fast r) (hv : Fast v)
    (hJ : Small J) (hi : Fast i) :
    Fast (fun q => requestAt (L q) (M q) (r q) (v q) (J q) (i q)) := by
  have hidx : Small (fun q => J q - (i q/2+1)) :=
    small_of_cap (nat_sub.comp (hJ.binary.pair
      (nplus (TMDiv.nat_div.comp (hi.pair (fast_const 2))) (fast_const 1))))
      hJ (fun _ => Nat.sub_le _ _)
  have hb := base_fast hL hr
  have hj := nprod (A2TMSqrt.power hidx) hb
  have ht := nprod (fast_const 2) hJ.binary
  have ha := A2TM.choose (p:=fun q => i q % 2 = 0)
    (nat_eq.comp ((TMDiv.nat_mod.comp (hi.pair (fast_const 2))).pair (fast_const 0)))
    (levelToken_fast hL hM hj hv false) (levelToken_fast hL hM hj hv true)
  exact A2TM.choose (p:=fun q => i q < 2*J q) (nat_lt.comp (hi.pair ht)) ha
    (rowToken_fast hL hr hb hv (finishCode_fast hL hM hr hv (nat_sub.comp (hi.pair ht))))

theorem callCode_given (hL : Fast L) (hM : Fast M) (hr : Fast r) (hv : Fast v) (hJ : Small J) :
    Fast (fun q => TMList.Rows.mk (callCode (L q) (M q) (r q) (v q) (J q))) := by
  have h := fast_id (α:=α × Ix)
  exact (((Small.const 2).mul hJ).add (Small.const 4)).tabulate
    (f:=fun q => requestAt (L q) (M q) (r q) (v q) (J q))
    (requestAt_fast (hL.comp h.fst) (hM.comp h.fst) (hr.comp h.fst)
      (hv.comp h.fst) (hJ.comp h.fst) (Small.of_fast h.snd).binary)

theorem callCode_fast (hL : Small L) (hM : Fast M) (hr : Fast r) (hv : Fast v) (hA : Small A) :
    Fast (fun q => TMList.Rows.mk (callCode (L q) (M q) (r q) (v q)
      (explicitJ (L q) (M q) (r q) (A q)))) :=
  callCode_given hL.binary hM hr hv (explicitJ_small hL hM hr hA)

end FourierSchur.RowHalvingPrint

end
end

-- Small Uniform Conjunction
section

/-! # Two tests sharing their scratch bank, followed by one physical conjunction -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

variable {s r H : ℕ}

def fieldAt (hs : s+n ≤ N) (j : Fin n) : Fin N := ⟨s+j.val,by omega⟩
def resultOne (N H : ℕ) (h : 3 ≤ H) : Fin (N+(1+H)) := ⟨N+1,by omega⟩
def resultTwo (N H : ℕ) (h : 3 ≤ H) : Fin (N+(1+H)) := ⟨N+2,by omega⟩

theorem one_zone (N H : ℕ) (h : 3 ≤ H) :
    N ≤ (resultOne N H h).val ∧ (resultOne N H h).val < N+3 := by
  simp [resultOne]
theorem two_zone (N H : ℕ) (h : 3 ≤ H) :
    N ≤ (resultTwo N H h).val ∧ (resultTwo N H h).val < N+3 := by
  simp [resultTwo]

theorem one_two_ne (N H : ℕ) (h : 3 ≤ H) : resultOne N H h ≠ resultTwo N H h := by
  intro he
  have hh : N+1 = N+2 := congrArg Fin.val he
  omega
theorem one_out_ne (N H : ℕ) (h : 3 ≤ H) : resultOne N H h ≠ wire N H := by
  intro he
  have hh : N+1 = N := congrArg Fin.val he
  omega
theorem two_out_ne (N H : ℕ) (h : 3 ≤ H) : resultTwo N H h ≠ wire N H := by
  intro he
  have hh : N+2 = N := congrArg Fin.val he
  omega

theorem zone_space (h : 3+a ≤ H) (N : ℕ) : N+3+(1+a) ≤ N+(1+H) := by omega
theorem zone_three (h : 3+a ≤ H) : 3 ≤ H := by omega

def conjunction (hs : s+n ≤ N) (hr : r+m ≤ N) (ha : 3+a ≤ H) (hb : 3+b ≤ H)
    (T : Circuit (n+(1+a))) (U : Circuit (m+(1+b))) : Circuit (N+(1+H)) :=
  let h := zone_three ha
  probe hs (zone_space ha N) (resultOne N H h) (one_zone N H h) T ++
  probe hr (zone_space hb N) (resultTwo N H h) (two_zone N H h) U ++
  triple (resultOne N H h) (resultTwo N H h) (wire N H)
    (one_two_ne N H h) (one_out_ne N H h) (two_out_ne N H h)

theorem conjunction_length (hs : s+n ≤ N) (hr : r+m ≤ N) (ha : 3+a ≤ H) (hb : 3+b ≤ H)
    (T : Circuit (n+(1+a))) (U : Circuit (m+(1+b))) :
    (conjunction hs hr ha hb T U).length = 2*T.length+1+(2*U.length+1)+5 := by
  unfold conjunction
  dsimp only
  rw [List.length_append,List.length_append,probe_length,probe_length]
  rfl

theorem bank_zero (x : Bits N) (i : Fin (N+(1+H))) (hi : N ≤ i.val) :
    join x (zeros (1+H)) i = false := by
  have e : i = right N (1+H) ⟨i.val-N,by omega⟩ := by
    apply Fin.ext
    exact (Nat.add_sub_of_le hi).symm
  rw [e,join_right]
  rfl

theorem bank_read (hs : s+n ≤ N) (x : Bits N) (j : Fin n) (i : Fin (N+(1+H)))
    (hi : i.val = s+j.val) :
    join x (zeros (1+H)) i = (x ∘ fieldAt hs) j := by
  have e : i = left N (1+H) (fieldAt hs j) := Fin.ext hi
  rw [e,join_left]
  rfl

theorem conjunction_sets (hs : s+n ≤ N) (hr : r+m ≤ N) (ha : 3+a ≤ H) (hb : 3+b ≤ H)
    {T : Circuit (n+(1+a))} {U : Circuit (m+(1+b))}
    {f : Bits n → Bool} {g : Bits m → Bool} (ht : Sets f T) (hu : Sets g U) :
    Sets (fun x : Bits N => f (x ∘ fieldAt hs) && g (x ∘ fieldAt hr))
      (conjunction hs hr ha hb T U) := by
  intro x
  have h := zone_three ha
  let i := resultOne N H h
  let j := resultTwo N H h
  let v := join x (zeros (1+H))
  let y := Function.update v i (f (x ∘ fieldAt hs))
  let z := Function.update y j (g (x ∘ fieldAt hr))
  have ex := probe_run hs (zone_space ha N) i (one_zone N H h) ht v (x ∘ fieldAt hs)
    (bank_read hs x) (fun l hl => bank_zero x l (by omega)) (bank_zero x i (one_zone N H h).1)
  have hj : i ≠ j := one_two_ne _ _ _
  have hji : y j = false := by
    unfold y
    rw [Function.update_of_ne hj.symm]
    exact bank_zero x j (two_zone N H h).1
  have hi : i.val = N+1 := rfl
  have ey := probe_run hr (zone_space hb N) j (two_zone N H h) hu y (x ∘ fieldAt hr)
    (fun l u he => by
      have hh : u ≠ i := by intro e; subst u; omega
      unfold y
      rw [Function.update_of_ne hh]
      exact bank_read hr x l u he)
    (fun u he => by
      have hh : u ≠ i := by intro e; subst u; omega
      unfold y
      rw [Function.update_of_ne hh]
      exact bank_zero x u (by omega)) hji
  have h₀ : z (wire N H) = false := by
    unfold z y
    rw [Function.update_of_ne (two_out_ne N H h).symm,
        Function.update_of_ne (one_out_ne N H h).symm]
    exact bank_zero x _ le_rfl
  have h₁ : z i = f (x ∘ fieldAt hs) := by
    unfold z y
    rw [Function.update_of_ne hj,Function.update_self]
  have h₂ : z j = g (x ∘ fieldAt hr) := Function.update_self _ _ _
  refine ⟨Function.update z (wire N H) (z (wire N H) ^^ (z i && z j)),?_,?_⟩
  · unfold conjunction
    dsimp only
    rw [run_append,run_append,ex,ey,triple_action]
  · rw [Function.update_self,h₀,h₁,h₂,Bool.false_xor]

end FourierSchur.SmallUniform

end
end

-- Digital Pulse Table
section

/-! # Algorithm 7.2. Integer arithmetic on actual coordinate words

Input order is empty, which, dual, array, imaginary phase, signed time,
then the two possible r by r arrays of axis pairs for the routed group.
The momentum bit has already selected the coordinate representation.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.DigitalPulse.Arithmetic
open ShearGatesWords ShearGatesNumbers ShearGatesDigits
open PulseCoordinate HaarPulse HaarLoops HaarDynamics
open scoped ComplexConjugate Matrix.Norms.L2Operator Classical
variable {g r b q κ f τ : ℕ}

abbrev Params (τ : ℕ) := Bool × Bool × Bool × Bool × Bool × BitVec (τ+2)
abbrev Input (r κ τ : ℕ) := Params τ × Block r κ × Block r κ

def number (x : Input r κ τ) : ℤ := x.1.2.2.2.2.2.toInt
def time (x : Input r κ τ) : ℝ := number x / (2:ℝ)^τ
def reverse (x : Input r κ τ) : Bool := x.1.2.1 && x.1.2.2.1

def axis (x : Input r κ τ) (i j : Fin r) (im : Bool) : BitVec κ :=
  if x.1.2.2.2.1 then
    if im then x.2.2.2 i j else x.2.2.1 i j
  else if im then x.2.1.2 i j else x.2.1.1 i j

def oddAxis (x : Input r κ τ) (i j : Fin r) (im : Bool) : ℤ :=
  2 * (axis x i j im).toInt + 1

def phaseAxis (x : Input r κ τ) (i j : Fin r) (im : Bool) : ℤ :=
  if x.1.2.2.2.2.1 then
    if im then oddAxis x i j false else -oddAxis x i j true
  else oddAxis x i j im

def forwardInt (x : Input r κ τ) (i j : Fin (2*r)) (im : Bool) : ℤ :=
  let a : Fin 2 × Fin r := finProdFinEquiv.symm i
  let b : Fin 2 × Fin r := finProdFinEquiv.symm j
  if (a.1,b.1) = (1,0) then phaseAxis x a.2 b.2 im else 0

def bothInt (x : Input r κ τ) (i j : Fin (2*r)) (im : Bool) : ℤ :=
  forwardInt x i j im + if im then -forwardInt x j i im else forwardInt x j i im

def crop (x : Input r κ τ) (i j : Fin b) (im : Bool) : ℤ :=
  if hi : i.val < 2*r then
    if hj : j.val < 2*r then bothInt x ⟨i.val,hi⟩ ⟨j.val,hj⟩ im else 0
  else 0

def value (z : ℤ) (x : Input r κ τ) (i j : Fin b) (im : Bool) : ℤ :=
  if x.1.1 then 0 else
    (z * number x) * (if reverse x then crop x j i im else -(crop x i j im))

def table (b : ℕ) (z : ℤ) (x : Input r κ τ) : ZPair b :=
  (Matrix.of fun i j => value z x i j false, Matrix.of fun i j => value z x i j true)

def output (b f : ℕ) (z : ℤ) (x : Input r κ τ) : Block b (f+τ+3) :=
  ShearGatesWords.pack (f+τ+3) (table b z x)

/-- Read the two arrays of this group from the actual grid labels. -/
def axesOf (a : Fin g) (w : Axis g r → ZMod (2^κ)) (arr : Bool) : Block r κ :=
  (fun i j => (toMod κ).symm (w ((arr,a,i,j),false)),
   fun i j => (toMod κ).symm (w ((arr,a,i,j),true)))

def register (a : Fin g) (dual : Bool) (y : PulseChoice) (k : ℕ)
    (v : BitVec (τ+2)) (w : Axis g r → ZMod (2^κ)) : Input r κ τ :=
  ((decide (k=0),y.1,dual,y.2.1,y.2.2.2,v),axesOf a w false,axesOf a w true)

theorem axis_register (a : Fin g) (dual : Bool) (y : PulseChoice) (k : ℕ)
    (v : BitVec (τ+2)) (w : Axis g r → ZMod (2^κ)) (i j : Fin r) (im : Bool) :
    toMod κ (axis (register a dual y k v w) i j im) = w ((y.2.1,a,i,j),im) := by
  cases im <;> cases he : y.2.1 <;> simp [axis,register,axesOf,he]

theorem signed_register (a : Fin g) (dual : Bool) (y : PulseChoice) (k : ℕ)
    (v : BitVec (τ+2)) (w : Axis g r → ZMod (2^κ)) (hg : ∃ h, g = 2^h) :
    reverse (register a dual y k v w) =
      ((chosen r hg dual y).which && (chosen r hg dual y).dual) := rfl

theorem phase_value (x : Input r κ τ) (i j : Fin r) :
    complexInteger (phaseAxis x i j false) (phaseAxis x i j true) =
      (if x.1.2.2.2.2.1 then Complex.I else 1) *
        complexInteger (oddAxis x i j false) (oddAxis x i j true) := by
  cases ha : x.1.2.2.2.2.1 <;>
    apply Complex.ext <;> simp [complexInteger,phaseAxis,ha]

end FourierSchur.DigitalPulse.Arithmetic

end
end

-- Pulse Grid Line
section

/-! # One real variable with all other axes already on the grid

The value of the Schwartz function is the entire joint register on the
remaining axes. This construction retains correlations with the data.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
open HaarLoops Fock FockDomain FockCoordinate Finset MeasureTheory
variable {g r N : ℕ} [NeZero N] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
set_option synthInstance.maxSize 640
open HermiteState SchwartzMap

omit [NeZero N] in
theorem line_integrable (s : Finset (Axis g r)) (m : Axis g r) (x : ℝ)
    (v : Domain V g r) (z : Off m → ZMod N) :
    IntegrableOn (fun u => view s (join m x u) v) (cube z) := by
  have hu : Continuous (fun u => join m x u) := by
    apply continuous_pi
    intro i
    by_cases h : i = m
    · subst i; simp only [join_self]; exact continuous_const
    · have he : (fun u => join m x u i) = (fun u => u ⟨i,h⟩) :=
        funext fun u => join_off m x u ⟨i,h⟩
      rw [he]; exact continuous_apply _
  have hc : Continuous (fun u => view s (join m x u) v) :=
    (read_continuous false (fockMap V g r (spin s) v)).comp hu
  let l := fun i => (Grid.signed (z i):ℝ) * Grid.spacing N
  have ht : IsCompact (Set.univ.pi fun i => Set.Icc (l i) (l i + Grid.spacing N)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  exact (hc.continuousOn.integrableOn_compact (μ:=volume) ht).mono_set
    (fun _ h i hi => Set.Ioc_subset_Icc_self (h i hi))

def lineRaw (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r) (x : ℝ) :
    Domain V g r →ₗ[ℂ] SamplesOn (Off m) N V where
  toFun v := averages N (fun u => view s (join m x u) v)
  map_add' v w := by
    ext z
    simp only [averages,WithLp.ofLp_toLp,average,map_add,integral_add
      (line_integrable s m x v z) (line_integrable s m x w z),smul_add,PiLp.add_apply]
  map_smul' c v := by
    ext z
    simp only [averages,WithLp.ofLp_toLp,average,map_smul,integral_smul,
      PiLp.smul_apply,RingHom.id_apply]
    exact smul_comm _ _ _

def remainder (N : ℕ) [NeZero N] (m : Axis g r) (v : V) (n : Axis g r → ℕ) :
    SamplesOn (Off m) N V :=
  averages N (fun u => (∏ i : Off m, (wave (n i) (u i) : ℂ)) • v)

theorem lineRaw_atom (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (x : ℝ) (v : V) (n : Axis g r → ℕ) :
    lineRaw N s m x (atom v n) = wave (n m) x • (twist s n • remainder N m v n) := by
  have he (u : Off m → ℝ) :
      view s (join m x u) (atom v n) =
        wave (n m) x • (twist s n • ((∏ i : Off m, (wave (n i) (u i) : ℂ)) • v)) := by
    rw [view_atom,prod_single m,join_self,mul_smul,Complex.coe_smul,smul_comm]
    simp only [join_off]
    all_goals congr 4 <;> ext i <;> simp
  ext z
  change average (fun u => view s (join m x u) (atom v n)) z = _
  simp only [he,average,integral_smul,PiLp.smul_apply,remainder,averages]
  rw [smul_comm _ (HermiteState.wave _ _),smul_comm _ (twist _ _)]

theorem line_span (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (v : Domain V g r) : GaussianSpan (fun x => lineRaw N s m x v) := by
  induction v using core_induction with
  | hz =>
    simpa only [map_zero,smul_zero] using
      (GaussianSpan.atom (0 : SamplesOn (Off m) N V))
  | ha x y hx hy => simpa only [map_add] using hx.add hy
  | hb x n => simp only [lineRaw_atom];exact wave_span _ _

def line (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r) :
    Domain V g r →ₗ[ℂ] 𝓢(ℝ,SamplesOn (Off m) N V) where
  toFun v := (line_span N s m v).schwartz
  map_add' x y := by
    apply SchwartzMap.ext
    exact fun t => (lineRaw N s m t).map_add x y
  map_smul' c x := by
    apply SchwartzMap.ext
    exact fun t => (lineRaw N s m t).map_smul c x

theorem line_apply (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (v : Domain V g r) (x : ℝ) : line N s m v x = lineRaw N s m x v := rfl

theorem line_atom (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (v : V) (n : Axis g r → ℕ) :
    line N s m (atom v n) = level (n m) (twist s n • remainder N m v n) :=
  SchwartzMap.ext fun x => lineRaw_atom N s m x v n

theorem line_fourier [CompleteSpace V] (N : ℕ) [NeZero N]
    (s : Finset (Axis g r)) (m : Axis g r) (hm : m ∉ s) (v : Domain V g r) :
    Errors.radianFourier _ (line N s m v) = line N (insert m s) m v := by
  induction v using core_induction with
  | hz => simp
  | ha x y hx hy => simp only [map_add,hx,hy]
  | hb x n =>
    rw [line_atom,line_atom,radian_level,twist,twist,sum_insert hm,pow_add,mul_smul]
    apply SchwartzMap.ext
    intro t
    rw [smul_apply,level_apply,level_apply,smul_comm]

end FourierSchur.PulseGrid

end
end

-- Padded Covariance
section

/-! # The paired basis change commutes with the set-zero interaction

Both words are in the simultaneous width filtration.  The second
representation is contragredient in the contraction case.  We sum
the operator products in their original order, including the sign
of the dual representation, before applying the two column identities. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarPair HaarTrace Finset Collective
open scoped Matrix.Norms.L2Operator
variable {k l s : ℕ}

abbrev PairIndex (s : ℕ) := Fin s × Fin s

theorem two_columns (U : Haar.Group s) (x y : PairIndex s) :
    (∑ i : PairIndex s, Haar.weight U i.1 i.2 x * Haar.weight U i.2 i.1 y) =
      if x.swap = y then 1 else 0 := by
  have h (a b : Fin s) : (∑ j, star (U.val j a) * U.val j b) = if a = b then 1 else 0 := by
    simpa [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply] using
      congrArg (fun M : Haar.Mat s => M a b) U.property.1
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  rw [Fintype.sum_prod_type]
  calc
    _ = (∑ i, star (U.val i d) * U.val i a) * (∑ j, star (U.val j b) * U.val j c) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [Haar.weight]
      ring
    _ = _ := by rw [h,h]; simp [Prod.swap,ite_and,eq_comm]

def localEntry (k l s : ℕ) (dual which : Bool) (i : PairIndex s) :
    Op (PairSpace k l s) := single k l s dual which 0 0 i.1 i.2

def pairedSum (k l s : ℕ) (dual : Bool) : Op (PairSpace k l s) :=
  ∑ i : PairIndex s, localEntry k l s dual false i * localEntry k l s dual true i.swap

theorem entry_move (dual which : Bool) (U : Haar.Group s) (i : PairIndex s)
    (x : PairSpace k l s) :
    localEntry k l s dual which i (basisChange k l dual U x) =
      ∑ j : PairIndex s, Haar.weight U i.1 i.2 j •
        basisChange k l dual U (localEntry k l s dual which j x) := by
  rw [Fintype.sum_prod_type]
  exact single_move dual which U _ _ _ _ x

theorem paired_sum_move (dual : Bool) (U : Haar.Group s) (x : PairSpace k l s) :
    pairedSum k l s dual (basisChange k l dual U x) =
      basisChange k l dual U (pairedSum k l s dual x) := by
  let v (j m : PairIndex s) := basisChange k l dual U
      (localEntry k l s dual false j (localEntry k l s dual true m x))
  have he (i : PairIndex s) :
      localEntry k l s dual false i
        (localEntry k l s dual true i.swap (basisChange k l dual U x)) =
      ∑ j : PairIndex s, ∑ m : PairIndex s,
        (Haar.weight U i.1 i.2 j * Haar.weight U i.2 i.1 m) • v j m := by
    rw [entry_move]
    simp only [map_sum,map_smul,entry_move,smul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro m _
    rw [mul_smul,smul_comm]
    rfl
  simp only [pairedSum,_root_.sum_apply,mul_apply_eq_comp,he,map_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  simp only [← sum_smul,two_columns,ite_smul,one_smul,zero_smul,sum_ite_eq,mem_univ,if_true]
  rfl

def zeroLetter (i : Fin s) : Fin (2*s) := finProdFinEquiv ((0 : Fin 2),i)
def blockEntry (k l s : ℕ) (which : Bool) (i j : Fin s) : Op (PairSpace k l s) :=
  ops k l (2*s) s which (zeroLetter i) (zeroLetter j)

def blockHamiltonian (k l s : ℕ) (dual : Bool) : Op (PairSpace k l s) :=
  if dual then contractSum (blockEntry k l s false) (blockEntry k l s true)
  else swapSum (blockEntry k l s false) (blockEntry k l s true)

theorem block_eq (k l s : ℕ) (dual : Bool) :
    blockHamiltonian k l s dual =
      if dual then -pairedSum k l s dual else pairedSum k l s dual := by
  cases dual
  · rw [pairedSum,Fintype.sum_prod_type]
    rfl
  · rw [pairedSum,Fintype.sum_prod_type]
    simp only [blockHamiltonian,contractSum,if_true,localEntry,single,Haar.letters,
      Haar.oriented,Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false,
      Collective.dual,mul_neg,← sum_neg_distrib,neg_neg]
    rfl

theorem block_move (dual : Bool) (U : Haar.Group s) :
    Commute (blockHamiltonian k l s dual) (basisChange k l dual U) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [block_eq]
  split <;> simp only [mul_apply_eq_comp,_root_.neg_apply,paired_sum_move,map_neg]

theorem block_star (k l s : ℕ) (which : Bool) (i j : Fin s) :
    star (blockEntry k l s which i j) = blockEntry k l s which j i :=
  (sectors k l (2*s) s which).adjoint _ _

theorem paired_self {R : Type*} [Ring R] [StarRing R]
    (B : Bool → Fin s → Fin s → R) (h : ∀ w i j, star (B w i j) = B w j i)
    (hi : Independent (B false) (B true)) (d : Bool) :
    let H := if d then contractSum (B false) (B true) else swapSum (B false) (B true)
    star H = H := by
  dsimp only
  split <;> simp only [swapSum,contractSum,star_sum,star_mul,h] <;>
    rw [sum_comm] <;> refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  · exact (hi _ _ _ _).eq.symm
  · exact (hi _ _ _ _).eq.symm

theorem block_self (k l s : ℕ) (dual : Bool) :
    star (blockHamiltonian k l s dual) = blockHamiltonian k l s dual :=
  paired_self (blockEntry k l s) (block_star k l s)
    (fun i j m n => different (k:=k) (l:=l) (w:=s) false true (by decide)
      (zeroLetter i) (zeroLetter j) (zeroLetter m) (zeroLetter n)) dual

def skewBlock (k l s : ℕ) (dual : Bool) (y : ℝ) : Op (PairSpace k l s) :=
  ((-Complex.I)*polarity y*(s:ℂ)⁻¹) • blockHamiltonian k l s dual

theorem skewBlock_star (k l s : ℕ) (dual : Bool) (y : ℝ) :
    star (skewBlock k l s dual y) = -skewBlock k l s dual y := by
  rw [skewBlock,star_smul,block_self,← neg_smul]
  congr 1
  unfold polarity
  split <;> simp

def orbit (dual : Bool) (y : ℝ) (x : PairSpace k l s) (t : ℝ) : PairSpace k l s :=
  QueryFlow.pulse (skewBlock k l s dual y) t x

theorem orbit_norm (dual : Bool) (y : ℝ) (x : PairSpace k l s) (t : ℝ) :
    ‖orbit dual y x t‖ = ‖x‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary
    (QueryFlow.unitary_pulse _ (skewBlock_star k l s dual y) t) x

theorem orbit_deriv (dual : Bool) (y : ℝ) (x : PairSpace k l s) (t : ℝ) :
    HasDerivAt (orbit dual y x) (skewBlock k l s dual y (orbit dual y x t)) t :=
  QueryFlow.smooth_pulse (skewBlock k l s dual y) 1 x t

theorem pulse_commute {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A B : E →L[ℂ] E} (h : Commute A B) (x : E) (t : ℝ) :
    QueryFlow.pulse A t (B x) = B (QueryFlow.pulse A t x) := by
  have hc : Commute B (t • A) := h.symm.smul_right t
  exact (DFunLike.congr_fun hc.exp_right.eq x).symm

theorem orbit_move (dual : Bool) (y : ℝ) (U : Haar.Group s) (x : PairSpace k l s) (t : ℝ) :
    orbit dual y (basisChange k l dual U x) t = basisChange k l dual U (orbit dual y x t) := by
  exact pulse_commute ((block_move dual U).smul_left _) x t

end FourierSchur.PaddedPhysical

end
end

-- Schedule Tensor
section

set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarLoops HaarPulse Fock FockCoupling Collective
open scoped TensorProduct

abbrev Sites (k l : ℕ) := Fin k ⊕ Fin l
abbrev Coord (g r : ℕ) := FockCoupling.Entry g r × Bool
abbrev HCoord (g r : ℕ) := HaarLoops.Mode g r × Bool
abbrev Raw (k l g r : ℕ) := HaarPair.Joint k l (2*(g*r))
abbrev JointWord (k l g r : ℕ) := Tableaux.Word k (2*(g*r)) × Tableaux.Word l (2*(g*r))
abbrev DataWord (k l g r : ℕ) := FockCoupling.Data (Sites k l) g r
abbrev Archive (k l g r : ℕ) := FockCoupling.Register (Sites k l) g r

def coord (g r : ℕ) : Coord g r ≃ HCoord g r :=
  (modes g r).prodCongr (Equiv.refl _)

def occ (g r : ℕ) : HaarLoops.Joint g r ≃ Occupation g r :=
  (Equiv.uniqueProd _ _).trans ((coord g r).symm.arrowCongr (Equiv.refl _))

def joined (k l g r : ℕ) : JointWord k l g r ≃ DataWord k l g r :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    ((Equiv.refl _).arrowCongr (full g r).symm)

def flatten (k l g r : ℕ) : Raw k l g r ≃ₗ[ℂ] Vec (JointWord k l g r) :=
  (WithLp.linearEquiv 2 ℂ _).trans (Finsupp.linearEquivFunOnFinite ℂ ℂ _).symm

def package (k l g r : ℕ) : Raw k l g r ≃ₗ[ℂ] Vec (DataWord k l g r) :=
  (flatten k l g r).trans (Finsupp.domLCongr (joined k l g r))

def wordsIn (k l g r : ℕ) : States k l g r →ₗ[ℂ] Vec (DataWord k l g r) :=
  (package k l g r).toLinearMap.comp (HaarPair.space k l (2*(g*r)) (g*r)).subtype

def fockIn (g r : ℕ) : FockDomain.domain (HaarLoops.Joint g r) ≃ₗ[ℂ] Vec (Occupation g r) :=
  (FockDomain.ontoDomain _).symm.trans (Finsupp.domLCongr (occ g r))

def merge (k l g r : ℕ) : Pulse.D k l g r →ₗ[ℂ] Vec (Archive k l g r) :=
  (finsuppTensorFinsupp' ℂ _ _).toLinearMap.comp
    (TensorProduct.map (wordsIn k l g r) (fockIn g r).toLinearMap)

variable {k l g r : ℕ}

theorem merge_injective (k l g r : ℕ) : Function.Injective (merge k l g r) := by
  have hi : Function.Injective (wordsIn k l g r) :=
    (package k l g r).injective.comp (Submodule.subtype_injective _)
  obtain ⟨L,hL⟩ := (wordsIn k l g r).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hi)
  have h : Function.LeftInverse (TensorProduct.map L (fockIn g r).symm.toLinearMap)
      (TensorProduct.map (wordsIn k l g r) (fockIn g r).toLinearMap) := by
    intro u
    change ((TensorProduct.map L (fockIn g r).symm.toLinearMap).comp
      (TensorProduct.map (wordsIn k l g r) (fockIn g r).toLinearMap)) u = u
    have hF : (fockIn g r).symm.toLinearMap.comp (fockIn g r).toLinearMap = LinearMap.id := by
      exact LinearMap.ext fun x => (fockIn g r).symm_apply_apply x
    rw [← TensorProduct.map_comp,hL,hF,TensorProduct.map_id]
    rfl
  exact (finsuppTensorFinsupp' ℂ _ _).injective.comp h.injective

theorem merge_tmul (ψ : States k l g r) (v : Vec (HaarLoops.Joint g r)) :
    merge k l g r (ψ ⊗ₜ[ℂ] (FockDomain.ontoDomain _ v)) =
      finsuppTensorFinsupp' ℂ _ _ (wordsIn k l g r ψ ⊗ₜ[ℂ] Finsupp.domLCongr (R:=ℂ) (occ g r) v) := by
  simp only [merge,LinearMap.comp_apply,TensorProduct.map_tmul,LinearEquiv.coe_coe,fockIn,
    LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem merge_initial (ψ : States k l g r) :
    merge k l g r (initial g r ψ) =
      finsuppTensorFinsupp' ℂ _ _ (wordsIn k l g r ψ ⊗ₜ[ℂ] basis (0 : Occupation g r)) := by
  rw [initial,merge_tmul,basis,Finsupp.domLCongr_single]
  rfl

theorem pack_single (x : JointWord k l g r) :
    package k l g r ((flatten k l g r).symm (basis x)) = basis (joined k l g r x) := by
  simp only [package,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,basis,
    Finsupp.domLCongr_single]

end FourierSchur.PaddedPhysical

end
end

-- Recursion Node Execute
section

/-! Perform the entire recursion on an actual plan. Each occurrence
of each site contributes exactly once, including repeated conversions.
The length test variant only uses the promised input space. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open RowRecursionChild (Encoder)
open GateBounds (narrow)
variable {L m W d s v a : ℕ} {g : Site → ℝ} {δ : ℝ}

theorem convert_actions (h : ∀ q ∈ convertPair s v, action L m W δ q (g q)) :
    ∀ q ∈ convertPair s v, Perm m q (g q) δ := by
  intro q hq
  have e := h q hq
  unfold convertPair at hq
  split at hq
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl <;> exact e
  · contradiction

theorem encode (hl : 2 ≤ L) (hd : 0 ≤ δ) (plan : Encoding.Plan (L^5) m W d s v a)
    (h : ∀ q ∈ sites L m d s v, action L m W δ q (g q)) :
    ∀ hs : 1 ≤ s, Encoder m s v hs ((sites L m d s v).map g).sum
      ((sites L m d s v).length*δ) := by
  induction plan with
  | @leaf d s v hv ho hm hw hs =>
    rw [sites,if_pos hs] at h ⊢
    intro hpos
    simpa using (show ∀ hx : 1 ≤ s, Encoder m s v hx (g (.leaf s v)) δ from
      h (.leaf s v) List.mem_cons_self) hpos
  | @node d s v u p w a b hv ho hm hw hs hu hp hw' hc upper lower iha ihb =>
    rw [sites,if_neg (not_le.mpr hs)] at h ⊢
    dsimp only at h ⊢
    rw [← hu,← hp,← hw'] at h ⊢
    simp only [List.forall_mem_append,List.mem_singleton,forall_eq] at h
    obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄,h₅⟩ := h
    have hU := hc.upper_pos
    have hP := hc.lower_pos
    have i := orient hc.upper_pos (iha h₁ (by omega)) (convert_actions h₂)
    have j := orient hc.lower_pos (ihb h₄ (by omega)) (convert_actions h₅)
    have hi : RowRecursionPrice.Input L (min m (s*v)) u s v :=
      ⟨hl,hc.transposeUpper.1,hc.rowCut.2.2.1,hc.rowCut.2.2.2.1,
        hc.transposeUpper.2,hc.rowCut.2.2.2.2,min_le_right _ _⟩
    have ep : RowRecursionPrice.rows L u s = p :=
      (RowRecursionPrice.cut_ok hi).2.2.2.2.2.1.trans hp.symm
    have ew : RowRecursionPrice.width (min m (s*v)) u v = w := hw'.symm
    simp only [action,ep,ew] at h₃
    intro hs'
    have k := h₃ (by positivity) (by positivity) (fun _ => i) (fun _ => j) hs'
    refine RectEncoder.weaken k ?_ ?_
    · simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,
        List.map_nil,List.sum_nil,add_zero]
      exact le_rfl
    · simp only [List.length_append,List.length_cons,List.length_nil,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one]
      apply le_of_eq
      ring

theorem execute (hL : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (hd : 0 ≤ δ) (h : ∀ q ∈ program L m W, action L m W δ q (g q)) :
    (narrow Main.data m W).both ((program L m W).map g).sum
      ((program L m W).length*δ) := by
  unfold program at h ⊢
  by_cases hc : m ≤ (L^5)^4
  · rw [if_pos hc] at h ⊢
    simpa using (show (narrow Main.data m W).both (g .small) δ from
      h .small List.mem_cons_self)
  · rw [if_neg hc] at h ⊢
    have hb : 16 ≤ L^5 := (by decide : 16 ≤ 4^5).trans (Nat.pow_le_pow_left hL _)
    obtain ⟨a,plan⟩ := Encoding.plan_exists hb hw hw' le_rfl le_rfl
      (Encoding.logarithmic_depth (by omega) hw' hm)
    simp only [List.forall_mem_append,List.mem_singleton,forall_eq] at h
    have enc := encode (g:=g) (by omega) hd plan h.1 (hw.trans hw')
    have r := finish (g:=g) (δ:=δ) (hw.trans hw') hw enc h.2
    simpa [add_mul] using r

/-- Both directions, including the direct branch, the complete
recursive body and the final root permutation. -/
theorem compile_program (A : ℝ) (ha : 0 < A) : ∃ k : Prices,
    ∀ {L m W : ℕ}, 100 ≤ L → 855+(A+4+1) ≤ (L:ℝ) → (m:ℝ) ≤ Real.exp L →
    1 ≤ W → W ≤ m → m ≤ 4^L →
    ∀ g : Site → ℝ, (∀ q ∈ program L m W, physical L m W (A+4) k q (g q)) →
      (narrow Main.data m W).both ((program L m W).map g).sum (Real.exp (-A*L)) := by
  obtain ⟨k,t⟩ := realize (A+4) (by linarith)
  refine ⟨k,?_⟩
  intro L m W hL hb he hw hw' hm g f
  have r := execute (L:=L) (g:=g) (by omega) hw hw' hm (Real.exp_pos _).le
    (fun q hq => t hL hb he hw hw' hm q hq _ (f q hq))
  obtain ⟨a,c,hc,hr⟩ := r
  have e := error_sum hL hw hw' hm he A
  exact ⟨a,c,hc,fun x y h n => ⟨(hr x y h n).1.trans e,(hr x y h n).2.trans e⟩⟩

end FourierSchur.RecursionNode

end
end

-- Recursion Node Rows
section

/-! The large rectangular branch of Algorithm 5.1. Both recursive
encoders use the fixed cap m, but the extension's width is computed
at M. No separate extension circuit is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNodeRows
open GateBounds (narrow)
open RowRecursionChild (Encoder)
open RowRecursionPrice (Input rows width Change tolerance cost Supply dimensions boundary)

theorem large (A B : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {L m M u s w : ℕ} {U E g : ℝ} {G : Change → ℝ},
    M = min m (s*w) → Input L M u s w → ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) →
    7 ≤ (L:ℝ) → 840+5*B+(A+1+1) ≤ (L:ℝ) →
    (∀ hx : 1 ≤ u, Encoder m u w hx U (tolerance A L)) →
    Supply L M u s w G (tolerance (A+1) L) →
    (∀ hp : 1 ≤ rows L u s,
      Encoder m (rows L u s) (width M u w) hp E (tolerance (A+1) L)) →
    (narrow Main.data (boundary L M u w) w).has g (tolerance (A+1) L/80) →
    ∀ hs : 1 ≤ s, Encoder m s w hs
      (charge M u w U (cost L M u s w G E g C c)) (Real.exp (-A*L)) := by
  obtain ⟨C,c,t⟩ := RowRecursionPrice.physical (A+1) B (by linarith)
  refine ⟨C,c,?_⟩
  intro L m M u s w U E g G hm hi hb hl hL top gates next hf
  have k := t hi hb hl hL gates (fun hp => (RecursionNodeResize.supplied hm hi).mpr (next hp)) hf
  obtain ⟨e₁,_,e₃,hu,hs⟩ := dimensions hi
  obtain ⟨h₁,h₂,_⟩ := RowRecursionPrice.scale hi
  have h₃ := hi.site
  have h₄ := hi.upper
  have b : ∀ hx : 1 ≤ RowRecursionPrice.retained L u + 2*RowRecursionPrice.delta L u,
      Encoder M (RowRecursionPrice.retained L u + 2*RowRecursionPrice.delta L u)
        w hx U (tolerance A L) := by
    rw [e₁]
    exact fun hx => (RecursionNodeResize.upper hm hi).mpr (top hx)
  have y := extend (by omega) (by omega) (m:=m) (by rw [e₃]; exact hm)
    (Real.exp_pos _).le (b hu) k
  rw [e₁,e₃] at y
  intro hs'
  refine RectEncoder.weaken (y hs') le_rfl ?_
  rw [← neg_mul]
  exact RecursionNode.split_budget (L:=(L:ℝ)) (by linarith) A

end FourierSchur.RecursionNodeRows

end
end

-- Recursion Node Trace
section

/-! Check that the executable recursion never relies on fuel exhaustion.
Every internal rectangle contributes exactly one extension, both child
branches survive, and increasing the depth changes no site or direction. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
namespace FourierSchur.RecursionNode
variable {L m W s v d a : ℕ}

def isRect : Site → ℕ
  | .leaf _ _ => 1
  | _ => 0

def isRows : Site → ℕ
  | .extend _ _ _ => 1
  | _ => 0

theorem converted_counts (s v : ℕ) :
    ((convertPair s v).map isRect).sum = 0 ∧
    ((convertPair s v).map isRows).sum = 0 := by
  unfold convertPair
  split <;> simp [isRect,isRows]

theorem complete (h : Encoding.Plan (L^5) m W d s v a) (extra : ℕ) :
    sites L m (d+extra) s v = sites L m d s v ∧
    ((sites L m d s v).map isRect).sum = ((sites L m d s v).map isRows).sum + 1 := by
  induction h with
  | @leaf d s v hv ho hm hw hs =>
    rw [Nat.succ_add,sites,sites,if_pos hs,if_pos hs]
    simp [isRect,isRows]
  | @node d s v u p w a b hv ho hm hw hs hu hp hw' hc upper lower iha ihb =>
    rw [Nat.succ_add,sites,sites,if_neg (not_le.mpr hs),if_neg (not_le.mpr hs)]
    dsimp only
    rw [← hu,← hp,← hw',iha.1,ihb.1]
    refine ⟨rfl,?_⟩
    obtain ⟨h₁,h₂⟩ := converted_counts u v
    obtain ⟨h₃,h₄⟩ := converted_counts p w
    simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
      h₁,h₂,h₃,h₄,iha.2,ihb.2,isRect,isRows]
    omega

theorem no_truncation (hL : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (hbig : (L^5)^4 < m) (extra : ℕ) :
    program L m W = sites L m (12*L+extra) m W ++ [.perm m W true] ∧
    ((program L m W).map isRect).sum = ((program L m W).map isRows).sum + 1 := by
  have hb : 16 ≤ L^5 := (by decide : 16 ≤ 4^5).trans (Nat.pow_le_pow_left hL _)
  obtain ⟨_,h⟩ := Encoding.plan_exists hb hw hw' le_rfl le_rfl
    (Encoding.logarithmic_depth (by omega) hw' hm)
  obtain ⟨he,ht⟩ := complete h extra
  rw [program,if_neg (not_le.mpr hbig),he]
  simp [isRect,isRows,ht]

end FourierSchur.RecursionNode

end

-- Row Halving Paid Execute
section

/-! Algorithm 5.3 on the actual printed schedule. Use the least fitted
alphabet, perform each paid change in order, reverse the charged linear
extension, then remove the prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open RowHalvingPrint (explicitJ explicitJ_eq callCode callCode_eq decode)
open RowRecursionPrice (boundary)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open GateBounds (narrow)
open RowHalving (permutation)
open QueryPhysical (Library)

def printed (L M r v A : ℕ) := callCode L M r v (explicitJ L M r A)

theorem execute (A : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {lib : Library} {L M r v : ℕ}, ∀ h : Input L M r v,
    ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    16*(factor A B + 1) ≤ (L:ℝ) → 840+5*B+((A:ℝ)+1+1+1) ≤ (L:ℝ) →
    let J := explicitJ L M r A
    let codes := printed L M r v A
    ∃ b : ℕ, J ≤ b ∧ (b:ℝ)+1 ≤ factor A B * L ∧ size (base L r) J + M ≤ 2^b ∧
      codes.length = 2*J+4 ∧ codes.map decode = calls L M r v J ∧
      ∀ {Q F : ℕ} {H g g' : ℝ} {T : Call → List ℕ},
      Compiled lib L M r v J Q F H (allot A L) T →
      (narrow Main.data (rect L M r v) v).has g (allot A L / 80) →
      (narrow Main.data (boundary L M r v) v).has g' (allot A L / 80) →
      Certificate lib (fun x : Domain M r v => InitWires.src x.val) (permutation (data h).2.2.1)
        (budget M L J Q A B g g' K C e c) (Real.exp (-(A:ℝ)*L))
        ((2*J+4)*F) H ((codes.map decode).flatMap (emit T)) := by
  have hA : 0 ≤ (A:ℝ) := by positivity
  obtain ⟨K,C,e,c,hend⟩ := RowHalvingPaid.ending A B hA
  refine ⟨K,C,e,c,?_⟩
  intro lib L M r v h ha hl hL J codes
  obtain ⟨hpow,hbig,hr,_⟩ := data h
  have hm := (terminal_scale h ha).1
  have hl' : 7 ≤ (L:ℝ) := by linarith
  obtain ⟨j,b,hmin,hfit,hb,hw,he,_,hphys⟩ := traced_assembly lib hr h.site
    (by omega : 16 ≤ L^5) hbig hA hB hl hm v
  have hj : j = J := explicitJ_eq (by omega) hmin hfit
  subst j
  have hcodes : codes.map decode = calls L M r v J := callCode_eq ..
  have hlen : codes.length = 2*J+4 := by rw [← List.length_map (f:=decode),hcodes,call_count]
  refine ⟨b,hb,hw,he,hlen,hcodes,?_⟩
  intro Q F H g g' T hs hf hf'
  have last := hend h ha hl' hL hs hf hf'
  have hx := hphys (fun _ => Q) (fun _ => Q)
    (upper L M r v T) (lower L M r v T)
    (RowHalvingPaid.endCost L M r v Q g g' K C e c) (forward L M r v T)
    (RowHalvingPaid.pairs h hs) last
  rw [hcodes]
  exact conclude h ha hb hw he (g:=g) (g':=g') (K:=K) (C:=C) (e:=e) (c:=c) hs hx

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Print Digits
section

/-! Algorithm 5.3. Compute each deformation parameter, including its
signed register at the common precision of the whole halving procedure.
The exact rational is retained for subsequent arithmetic. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.RowHalvingPrint
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_cast magnitude)
open ElementaryFixed (quant val)
open RowHalvingScale (calls digits Call)
variable {α : Type} [Data α] {p L M r v J : α → ℕ}

theorem exact_z {a : α → Token} (ha : Fast a) :
    Exact (fun i => (decode (a i)).z) := by
  have nat {n : α → ℕ} (hn : Fast n) : Exact (fun i => (n i:ℝ)) := by
    simpa using Exact.integer (nat_cast.comp hn)
  exact ((nat ha.snd.snd.fst).div (nat ha.snd.snd.snd)).neg

def clock (p : ℕ) (a : Token) := (quant p (decode a).z).toNat

theorem clock_fast {a : α → Token} (ha : Fast a) (hp : Small p) :
    Fast (fun i => clock (p i) (a i)) := by
  unfold clock
  have hn := ((Small.const 2).mul hp).add (Small.const 4)
  have hv := ((exact_z ha).mul (Exact.two.pow hp)).floor
  have ht := TMDiv.int_mod.comp (hv.pair (nat_cast.comp (A2TMSqrt.power hn)))
  have he (x : α) :
      (quant (p x) (decode (a x)).z).toNat =
        (⌊(decode (a x)).z * 2^p x⌋ % ((2^(2*p x+4):ℕ):ℤ)).natAbs := by
    rw [quant,BitVec.toNat_ofInt]
    have := Int.emod_nonneg ⌊(decode (a x)).z * 2^p x⌋
      (by positivity : ((2^(2*p x+4):ℕ):ℤ) ≠ 0)
    omega
  simp only [he]
  exact magnitude.comp ht

abbrev Digital := Token × ℕ

def digitize (p : ℕ) (a : Token) : Digital :=
  (a,clock p a)

def printDigit (p : ℕ) (a : Call) : Call × ℕ :=
  (a,(quant p a.z).toNat)

def tape (p L M r v J : ℕ) :=
  (callCode L M r v J).map (digitize p)

theorem tape_eq (p L M r v J : ℕ) :
    (tape p L M r v J).map (fun x => (decode x.1,x.2)) =
      (calls L M r v J).map (printDigit p) := by
  rw [tape,← callCode_eq,List.map_map,List.map_map]
  simp only [Function.comp_def,digitize,printDigit,clock]

theorem mapped_fast {β γ : Type} [Data β] [Data γ] {l : α → List β} {f : α → β → γ}
    (hl : Fast (fun a => TMList.Rows.mk (l a)))
    (hf : Fast (fun x : α × β => f x.1 x.2)) :
    Fast (fun a => TMList.Rows.mk ((l a).map (f a))) :=
  (TMList.fast_map hf).comp ((fast_id (α:=α)).pair hl)

theorem digitize_fast {a : α → Token} (ha : Fast a) (hp : Small p) :
    Fast (fun i => digitize (p i) (a i)) :=
  ha.pair (clock_fast ha hp)

theorem tape_fast (hp : Small p) (hL : Fast L) (hM : Fast M) (hr : Fast r)
    (hv : Fast v) (hJ : Small J) :
    Fast (fun i => TMList.Rows.mk (tape (p i) (L i) (M i) (r i) (v i) (J i))) := by
  have h := fast_id (α:=α × Token)
  exact mapped_fast (f:=fun i => digitize (p i)) (callCode_given hL hM hr hv hJ)
    (digitize_fast h.snd (hp.comp h.fst))

theorem clock_error_of_bound (p : ℕ) {x : ℝ} (hl : -1 ≤ x) (hu : x ≤ 0) :
    |val (p:=p) (BitVec.ofNat (2*p+4) (quant p x).toNat) - x| ≤
      ((2:ℝ)^p)⁻¹ := by
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  apply ElementaryFixed.val_quant
  have hh : |x| ≤ 1 := abs_le.mpr ⟨hl,hu.trans zero_le_one⟩
  exact hh.trans (one_le_pow₀ (by norm_num))

theorem clock_error {N M r p : ℕ} {a : Token}
    (ha : RowHalvingScale.Valid M r N (decode a)) :
    |val (p:=p) (BitVec.ofNat (2*p+4) (digitize p a).2) - (decode a).z| ≤
      ((2:ℝ)^p)⁻¹ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hl,hu,_⟩ := ha
  exact clock_error_of_bound p hl hu

end FourierSchur.RowHalvingPrint

end
end

-- Small Uniform Conjunction TM
section

/-! # Definition 2.1 for two actual predicates on a shared, counted register -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open SmallLayer (isWord)
open SmallBatch (word_iff)
variable {s r N' n' m' A B H : ℕ → ℕ}
  {T : ∀ q, Circuit (n' q+(1+A q))} {U : ∀ q, Circuit (m' q+(1+B q))}

theorem uniform_conjunction
    (hT : Uniform parameters (fun q => n' q+(1+A q)) T)
    (hU : Uniform parameters (fun q => m' q+(1+B q)) U)
    (fs : Fast s) (fr : Fast r) (fn' : Fast n') (fm : Fast m') (fN : Fast N') (fH : Fast H)
    (hs : ∀ q, s q+n' q ≤ N' q) (hr : ∀ q, r q+m' q ≤ N' q)
    (ha : ∀ q, 3+A q ≤ H q) (hb : ∀ q, 3+B q ≤ H q) :
    Uniform parameters (fun q => N' q+(1+H q))
      (fun q => conjunction (hs q) (hr q) (ha q) (hb q) (T q) (U q)) := by
  have fw := nplus fN (nplus (fast_const 1) fH)
  let i := fun q => resultOne (N' q) (H q) (zone_three (ha q))
  let j := fun q => resultTwo (N' q) (H q) (zone_three (ha q))
  let z := fun q => wire (N' q) (H q)
  have fi : Fast (fun q => (i q).val) := nplus fN (fast_const 1)
  have fj : Fast (fun q => (j q).val) := nplus fN (fast_const 2)
  have fz : Fast (fun q => (z q).val) := fN
  have h₁ := uniform_probe hT fs fn' fN fw hs (fun q => zone_space (ha q) _)
    i (fun q => one_zone _ _ _) fi
  have h₂ := uniform_probe hU fr fm fN fw hr (fun q => zone_space (hb q) _)
    j (fun q => two_zone _ _ _) fj
  have h₃ := uniform_triple (i:=i) (j:=j) (k:=z) fw fi fj fz
    (fun q => one_two_ne _ _ _) (fun q => one_out_ne _ _ _) (fun q => two_out_ne _ _ _)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append h₁ h₂) h₃

theorem room_fast {α : Type} [Data α] {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => SmallBatch.room (f x) (g x)) := by
  have hm : Fast (fun x => max (f x) (g x)) := by
    simp only [max_def]
    exact A2TM.choose (EffectiveLibraryBinary.nat_le.comp (hf.pair hg)) hg hf
  exact nplus (fast_const 2) (nplus hm (fast_const 64))

theorem pair_left (n m : ℕ) : 0+n ≤ n+m := by omega

theorem output_price {G F : ℕ} {T : Circuit (n+(1+a))} {U : Circuit (m+(1+b))}
    (ht : T.length ≤ G) (hu : U.length ≤ F) (i : ℕ)
    {s r H : ℕ} (hs : s+n ≤ i) (hr : r+m ≤ i) (ha : 3+a ≤ H) (hb : 3+b ≤ H) :
    (conjunction hs hr ha hb T U).length ≤ SmallBatch.price G F := by
  rw [conjunction_length,SmallBatch.price]
  omega

theorem pair_sets {X Y : Type} {x : X → Bits n} {y : Y → Bits m}
    {T : Circuit (n+(1+a))} {U : Circuit (m+(1+b))} {h : ℕ}
    (ha : 3+a ≤ h) (hb : 3+b ≤ h)
    (hx : Sets (isWord x) T) (hy : Sets (isWord y) U) :
    Sets (isWord (fun z : X × Y => join (x z.1) (y z.2)))
      (conjunction (pair_left n m) le_rfl ha hb T U) := by
  have he : isWord (fun z : X × Y => join (x z.1) (y z.2)) =
      (fun v => isWord x (v ∘ fieldAt (pair_left n m)) &&
        isWord y (v ∘ fieldAt (show n+m ≤ n+m from le_rfl))) := by
    funext v
    obtain ⟨u,w,rfl⟩ := UniformDigitCoin.join_surj (n:=n) (a:=m) v
    have e : join u w ∘ fieldAt (pair_left n m) = u := by
      funext i
      have hi : fieldAt (pair_left n m) i = left n m i := Fin.ext (zero_add _)
      rw [Function.comp_apply,hi,join_left]
    have g : join u w ∘ fieldAt (show n+m ≤ n+m from le_rfl) = w := funext (join_right _ _)
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,e,g,word_iff,UniformDigitCoin.join_eq,Prod.exists]
    exact ⟨fun ⟨i,j,a,b⟩ => ⟨⟨i,a⟩,⟨j,b⟩⟩,
      fun ⟨⟨i,a⟩,⟨j,b⟩⟩ => ⟨i,j,a,b⟩⟩
  rw [he]
  exact conjunction_sets _ _ _ _ hx hy

end FourierSchur.SmallUniform

end
end

-- Digital Pulse Encoded
section

/-! # Identifying the integer output with the physical coordinate pulse
No rounded real comparison occurs in the implementation. The identification
with pad uses idempotence at points of the output lattice.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.DigitalPulse.Arithmetic
open ShearGatesWords ShearGatesNumbers ShearGatesDigits
open PulseCoordinate HaarPulse HaarDynamics HaarQuadrature FockFields
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator Classical Real
variable {g r b q κ f τ : ℕ}

def centerScale (r κ : ℕ) : ℝ := Grid.spacing (2^κ) / 2 / √(2*(r:ℝ))

section
variable (a : Fin g) (dual : Bool) (y : PulseChoice) (k : ℕ)
    (v : BitVec (τ+2)) (w : Axis g r → ZMod (2^κ))
    (hg : ∃ h, g = 2^h) (hk : 1 ≤ κ)

include hk in
theorem center_axis (i j : Fin r) :
    axisEntry (PulseCoordinate.midpoint w) false (mode y.2.1 false a i j) =
      (centerScale r κ : ℂ) * complexInteger
        (oddAxis (register a dual y k v w) i j false)
        (oddAxis (register a dual y k v w) i j true) := by
  let x := register a dual y k v w
  have h := center_code hk (axis x i j false) (axis x i j true)
  unfold x at h
  rw [axis_register,axis_register] at h
  have hu : axisEntry (PulseCoordinate.midpoint w) false (mode y.2.1 false a i j) =
      normFactor r * ShearDisplacement.position (w ((y.2.1,a,i,j),false),
        w ((y.2.1,a,i,j),true)) := by
    simp only [axisEntry,PulseCoordinate.midpoint,mode,phase,Bool.false_eq_true,if_false,
      ShearDisplacement.position,Complex.mk_eq_add_mul_I,mul_comm Complex.I]
  rw [hu,h,centerScale,normFactor,oddAxis,oddAxis]
  push_cast
  ring

include hk in
theorem center_forward (i j : Fin (2*r)) :
    forward (chosen r hg dual y) (PulseCoordinate.midpoint w) (letter r a i) (letter r a j) =
      (centerScale r κ : ℂ) * complexInteger
        (forwardInt (register a dual y k v w) i j false)
        (forwardInt (register a dual y k v w) i j true) := by
  rw [forward_one]
  have hl (s : Fin (2*r)) : letter r a s = ((finProdFinEquiv.symm s).1,a,(finProdFinEquiv.symm s).2) := rfl
  simp only [hl,HaarLoops.blockOK,Bool.false_eq_true,
    if_false,eq_self,and_true,forwardInt]
  split
  · rw [phase_value]
    change (if y.2.2.2 then Complex.I else 1) *
      axisEntry (PulseCoordinate.midpoint w) false (mode y.2.1 false a _ _) = _
    rw [center_axis a dual y k v w hk]
    simp only [register]
    exact mul_left_comm _ _ _
  · simp [complexInteger]

include hk in
theorem center_both (i j : Fin (2*r)) :
    block (chosen r hg dual y) a (PulseCoordinate.midpoint w) i j =
      (centerScale r κ : ℂ) * complexInteger
        (bothInt (register a dual y k v w) i j false)
        (bothInt (register a dual y k v w) i j true) := by
  rw [block,Matrix.submatrix_apply,coord_forward,center_forward a dual y k v w hg hk,
    center_forward a dual y k v w hg hk]
  simp [bothInt,complexInteger,star_mul,Complex.conj_ofReal]
  ring

end
theorem range_crop (hr : 2*r ≤ b) (i : Fin b) (h : ¬i.val < 2*r) :
    i ∉ Set.range (Fin.castLEEmb hr) := by
  rintro ⟨j,rfl⟩
  exact h j.isLt

theorem extend_crop (hr : 2*r ≤ b) (x : Input r κ τ) (M : Mat (2*r)) (α : ℂ)
    (h : ∀ i j, M i j = α * complexInteger (bothInt x i j false) (bothInt x i j true))
    (i j : Fin b) :
    extend (Fin.castLEEmb hr) M i j =
      α * complexInteger (crop x i j false) (crop x i j true) := by
  by_cases hi : i.val < 2*r
  · by_cases hj : j.val < 2*r
    · simp only [crop,dif_pos hi,dif_pos hj]
      exact (extend_at (Fin.castLEEmb hr) M ⟨i.val,hi⟩ ⟨j.val,hj⟩).trans (h _ _)
    · rw [extend_outside _ _ _ _ (Or.inr (range_crop hr j hj))]
      simp [crop,hi,hj,complexInteger]
  · rw [extend_outside _ _ _ _ (Or.inl (range_crop hr i hi))]
    simp [crop,hi,complexInteger]

theorem extend_swap {u : ℕ} (e : Fin u ↪ Fin b) (M : Mat u) :
    extend e Mᵀ = (extend e M)ᵀ := by
  have h : (inclusion e)ᴴ = (inclusion e)ᵀ := by
    ext i j
    simp [inclusion]
  rw [extend,extend,h,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.transpose_transpose,Matrix.mul_assoc]

theorem extend_signed {u : ℕ} (e : Fin u ↪ Fin b) (M : Mat u) (dual : Bool) (α : ℝ) :
    extend e (signedMatrix dual (α • M)) = α • signedMatrix dual (extend e M) := by
  cases dual
  · simp [signedMatrix,extend,Matrix.mul_smul,Matrix.smul_mul]
  · simp only [signedMatrix,if_true,Matrix.transpose_smul,← extend_swap]
    rw [extend,extend,Matrix.mul_smul,Matrix.smul_mul]

theorem scaled_formula (x : Input r κ τ) (hx : x.1.1 = false)
    (hr : 2*r ≤ b) (hr' : 0 < r) (hq : 0 < q)
    (M : Mat (2*r)) (h : ∀ i j, M i j = (centerScale r κ : ℂ) *
      complexInteger (bothInt x i j false) (bothInt x i j true))
    (f : ℕ) (z : ℤ) :
    scaled (f+τ) (table b z x) =
      pulse (Fin.castLEEmb hr) (reverse x) (time x) q (gain r q κ f z • M) := by
  have hs : (centerScale r κ : ℂ) / q * (gain r q κ f z : ℂ) = (z:ℂ)/2^f := by
    have ha := gain_exact hr' hq κ f z
    rw [coeff_grid hr' hq,← centerScale,mul_comm] at ha
    exact_mod_cast ha
  have he (u : ℂ) :
      ((2:ℂ)^(f+τ))⁻¹ * ((z:ℂ) * number x * u) =
        ((time x:ℂ)/q) * ((gain r q κ f z:ℂ) * ((centerScale r κ:ℂ) * u)) := by
    rw [time,pow_add]
    push_cast
    linear_combination ((number x:ℂ) / 2^τ * u) * -hs
  have hc (i j : Fin b) := extend_crop hr x M _ h i j
  rw [pulse,extend_signed]
  apply Matrix.ext
  intro i j
  simp only [scaled,gauss,table,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,value,hx,
    Bool.false_eq_true,if_false,← Complex.coe_smul,Complex.ofReal_div,Complex.ofReal_natCast]
  cases hv : reverse x
  · simp only [signedMatrix,Bool.false_eq_true,if_false,Matrix.neg_apply,hc]
    convert congrArg Neg.neg (he (complexInteger (crop x i j false) (crop x i j true))) using 1
    all_goals simp [complexInteger]
    all_goals ring
  · simp only [signedMatrix,if_true,Matrix.transpose_apply,hc]
    convert he (complexInteger (crop x j i false) (crop x j i true)) using 1
    all_goals simp [complexInteger]
    all_goals ring

theorem lattice_numerator (d : ℕ) (x : ℤ) :
    numerator d ((x:ℝ) / 2^d) = x := by
  unfold numerator
  split
  · rw [neg_mul,div_mul_cancel₀ _ (by positivity),← Int.cast_neg,round_intCast,neg_neg]
  · rw [div_mul_cancel₀ _ (by positivity),round_intCast]

theorem lattice_table (d : ℕ) (X : ZPair b) :
    integerTable d (scaled d X) = X := by
  have he (i j : Fin b) : scaled d X i j =
      ((((2:ℝ)^d)⁻¹:ℝ):ℂ) * complexInteger (X.1 i j) (X.2 i j) := by
    simp [scaled,gauss]
  apply Prod.ext
  · ext i j
    simp only [integerTable,Matrix.of_apply,he,Complex.re_ofReal_mul]
    rw [show (complexInteger (X.1 i j) (X.2 i j)).re = (X.1 i j:ℝ) by simp [complexInteger],
      mul_comm,← div_eq_mul_inv,lattice_numerator]
  · ext i j
    simp only [integerTable,Matrix.of_apply,he,Complex.im_ofReal_mul]
    rw [show (complexInteger (X.1 i j) (X.2 i j)).im = (X.2 i j:ℝ) by simp [complexInteger],
      mul_comm,← div_eq_mul_inv,lattice_numerator]

theorem controls_eq (hr : 2*r ≤ b) (hr' : 0 < r) (hq : 0 < q) (hk : 1 ≤ κ)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (k : ℕ) (v : BitVec (τ+2))
    (w : Axis g r → ZMod (2^κ)) (hg : ∃ h, g = 2^h) (f : ℕ) (z : ℤ) :
    let x := register a dual y k v w
    let p := chosen r hg dual y
    output b f z x = pad (Fin.castLEEmb hr) (p.which && p.dual) (time x) q (f+τ) k
      (gain r q κ f z • block p a (PulseCoordinate.midpoint w)) := by
  intro x p
  by_cases he : k = 0
  · rw [pad,if_pos he]
    apply Prod.ext <;> funext i j <;>
      simp [output,ShearGatesWords.pack,ModularProduct.bits,table,value,x,register,he]
  have hx : x.1.1 = false := by simp [x,register,he]
  rw [pad,if_neg he,digital]
  change _ = ShearGatesWords.pack _
    (integerTable _ (pulse (Fin.castLEEmb hr) (reverse x) _ _ _))
  rw [← scaled_formula x hx hr hr' hq _ (center_both a dual y k v w hg hk),lattice_table]
  rfl

end FourierSchur.DigitalPulse.Arithmetic

end
end

-- Digital Pulse Wires
section

/-! # Clean reversible synthesis of the signed integer tensor controls
Each output component uses a constant number of multiplications,
additions and bit selectors. No numerical branch is chosen by comparing
a real value against a rounding boundary.
-/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace FourierSchur.DigitalPulse.Arithmetic
open BitCircuit IntegerGates RoutingCircuit Model NandCompiler
open ShearGatesWords
variable {A B : Type} [Encoding A] [Encoding B]
variable {r κ τ b f w i j k : ℕ}

theorem from_id {v : A → B} (h : From (fun x => x) v i) : HasCost v i := by
  obtain ⟨g,hg,e⟩ := h
  rwa [← funext e]

def Enc (w : ℕ) (v : A → ℤ) (i : ℕ) := HasCost (fun x => BitVec.ofInt w (v x)) i

namespace Enc
variable {u v : A → ℤ}

theorem widen (h : Enc w u i) (hi : i ≤ j) : Enc w u j := HasCost.mono h hi

theorem const (A : Type) [Encoding A] (w : ℕ) (x : ℤ) :
    Enc w (fun _ : A => x) 2 := HasCost.const _ _

theorem word {p : ℕ} {x : A → BitVec p} (hp : 1 ≤ p) (hx : HasCost x i) :
    Enc w (fun a => (x a).toInt) i := HasCost.signExtend hp hx

theorem add (h : Enc w u i) (g : Enc w v j) :
    Enc w (fun x => u x + v x) (i+j+wordCost w) := by
  simp only [Enc,BitVec.ofInt_add]
  exact (arithmetic_gates w).add.comp (HasCost.pair h g)

theorem mul (h : Enc w u i) (g : Enc w v j) :
    Enc w (fun x => u x * v x) (i+j+wordCost w) := by
  simp only [Enc,BitVec.ofInt_mul]
  exact (arithmetic_gates w).mul.comp (HasCost.pair h g)

theorem neg (h : Enc w u i) : Enc w (fun x => -(u x)) (2+i+wordCost w) := by
  simpa only [neg_one_mul] using (const A w (-1)).mul h

theorem choose {a : A → Bool} (hc : HasCost a k) (h : Enc w u i) (g : Enc w v j) :
    Enc w (fun x => if a x then u x else v x) (k+(i+j)+w*3) := by
  simp only [Enc,apply_ite (BitVec.ofInt w)]
  exact (RoutingCircuit.select _).comp (hc.pair (HasCost.pair h g))

end Enc

theorem axis_wires (i j : Fin r) (im : Bool) :
    HasCost (fun x : Input r κ τ => axis x i j im) (κ*3) := by
  have a := From.self (fun x : Input r κ τ => x)
  cases im
  · simpa [axis] using from_id (a.fst.snd.snd.snd.fst.select ((a.snd.snd.fst.get i).get j)
      ((a.snd.fst.fst.get i).get j))
  · simpa [axis] using from_id (a.fst.snd.snd.snd.fst.select ((a.snd.snd.snd.get i).get j)
      ((a.snd.fst.snd.get i).get j))

def unit (κ w : ℕ) := 4+κ*3+w*3+wordCost w

theorem odd_wires (hk : 1 ≤ κ) (i j : Fin r) (im : Bool) :
    Enc w (fun x : Input r κ τ => oddAxis x i j im) (2*unit κ w) := by
  have h := Enc.word (w:=w) hk (axis_wires (τ:=τ) i j im)
  exact (((Enc.const _ w 2).mul h).add (Enc.const _ w 1)).widen (by unfold unit; omega)

theorem phase_wires (hk : 1 ≤ κ) (i j : Fin r) (im : Bool) :
    Enc w (fun x : Input r κ τ => phaseAxis x i j im) (6*unit κ w) := by
  have a := From.self (fun x : Input r κ τ => x)
  have hp := from_id a.fst.snd.snd.snd.snd.fst
  have h := odd_wires (w:=w) (τ:=τ) hk i j
  cases im
  · exact (Enc.choose hp (h true).neg (h false)).widen (by unfold unit; omega)
  · exact (Enc.choose hp (h false) (h true)).widen (by unfold unit; omega)

theorem forward_wires (hk : 1 ≤ κ) (i j : Fin (2*r)) (im : Bool) :
    Enc w (fun x : Input r κ τ => forwardInt x i j im) (6*unit κ w) := by
  simp only [forwardInt]
  split
  · exact phase_wires hk _ _ _
  · exact (Enc.const _ _ _).widen (by unfold unit; omega)

theorem both_wires (hk : 1 ≤ κ) (i j : Fin (2*r)) (im : Bool) :
    Enc w (fun x : Input r κ τ => bothInt x i j im) (15*unit κ w) := by
  have h := forward_wires (r:=r) (w:=w) (τ:=τ) hk
  cases im
  · exact ((h i j false).add (h j i false)).widen (by unfold unit; omega)
  · exact ((h i j true).add (h j i true).neg).widen (by unfold unit; omega)

theorem crop_wires (hk : 1 ≤ κ) (i j : Fin b) (im : Bool) :
    Enc w (fun x : Input r κ τ => crop x i j im) (15*unit κ w) := by
  simp only [crop]
  split
  · split
    · exact both_wires hk _ _ _
    · exact (Enc.const _ _ _).widen (by unfold unit; omega)
  · exact (Enc.const _ _ _).widen (by unfold unit; omega)

theorem value_wires (hk : 1 ≤ κ) (z : ℤ) (i j : Fin b) (im : Bool) :
    Enc w (fun x : Input r κ τ => value z x i j im) (40*unit κ w) := by
  have a := From.self (fun x : Input r κ τ => x)
  have hd := BitArithmetic.gate (· && ·) (from_id a.fst.snd.fst) (from_id a.fst.snd.snd.fst)
  have ht : Enc w (fun x : Input r κ τ => number x) 0 :=
    Enc.word (by omega : 1 ≤ τ+2) (from_id a.fst.snd.snd.snd.snd.snd)
  have h := crop_wires (r:=r) (b:=b) (w:=w) (τ:=τ) hk
  have ho := Enc.choose hd (h j i im) (h i j im).neg
  have hm := ((Enc.const _ w z).mul ht).mul ho
  exact (Enc.choose (from_id a.fst.fst) (Enc.const _ _ 0) hm).widen (by unfold unit; omega)

def budget (b κ τ f : ℕ) :=
  b^2 * (40*unit κ (f+τ+3)) + b^2 * (40*unit κ (f+τ+3))

theorem output_cost (r b τ f : ℕ) (z : ℤ) (hk : 1 ≤ κ) :
    HasCost (output (r:=r) (κ:=κ) (τ:=τ) b f z) (budget b κ τ f) := by
  have h (im : Bool) := MatrixCircuit.table
    (fun x : Input r κ τ => fun i j : Fin b => BitVec.ofInt (f+τ+3) (value z x i j im))
    (s:=40*unit κ (f+τ+3)) (fun i j => value_wires hk z i j im)
  exact (h false).pair (h true)

theorem reversible (r b τ f : ℕ) (z : ℤ) (hk : 1 ≤ κ) :
    ∃ F : Bits (width (Input r κ τ)) → Bits (width (Block b (f+τ+3))),
      (∀ x, F (code x) = code (output b f z (x : Input r κ τ))) ∧
      ∃ u, u ≤ 16*budget b κ τ f ∧
      ∃ c : Circuit (width (Input r κ τ)+width (Block b (f+τ+3))+u),
        c.length ≤ 192*budget b κ τ f + width (Block b (f+τ+3)) ∧
        Bennett.BothWays c (xorPerm F) ∧
        ∀ S : Submodule ℂ (Space (width (Input r κ τ)+width (Block b (f+τ+3)))),
          CleanImplements c S ((quantum (xorPerm F)).toLinearIsometry.comp S.subtypeₗᵢ) 0 :=
  (output_cost r b τ f z hk).coherent

end FourierSchur.DigitalPulse.Arithmetic

end
end

-- Pulse Grid Pack
section

/-! # Norm and exact reindexing of the partially digitized axis -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
open HaarLoops Fock FockDomain FockCoordinate Finset MeasureTheory
variable {g r N : ℕ} [NeZero N] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
set_option synthInstance.maxSize 640
open HermiteState SchwartzMap GridOperators
variable [CompleteSpace V]

theorem line_norm (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (v : Domain V g r) : ‖(line N s m v).toLp 2 volume‖ ≤ ‖v‖ := by
  have hf := view_mem s v
  have hi := (memLp_two_iff_integrable_sq_norm hf.1).mp hf
  let q := fun a : ℝ × (Off m → ℝ) => ‖view s (join m a.1 a.2) v‖^2
  have hp : Integrable q (volume.prod volume) :=
    ((join_preserving m).integrable_comp_emb (splitPoint m).symm.measurableEmbedding).mpr hi
  have he : (∫ x, ∫ u, q (x,u)) = ‖v‖^2 := by
    rw [← integral_prod q hp,← view_energy s v]
    exact (join_preserving m).integral_comp' (fun u => ‖view s u v‖^2)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← GridFourier.energy_schwartz,← he]
  have hl := (line N s m v).memLp 2 volume
  refine integral_mono_ae ((memLp_two_iff_integrable_sq_norm hl.1).mp hl) hp.integral_prod_left ?_
  filter_upwards [hp.prod_right_ae] with t ht
  have hu : Continuous (fun u => join m t u) := by
    apply continuous_pi
    intro i
    by_cases h : i = m
    · subst i; simp only [join_self];exact continuous_const
    · have e : (fun u => join m t u i) = (fun u => u ⟨i,h⟩) := funext fun u =>
        join_off m t u ⟨i,h⟩
      rw [e];exact continuous_apply _
  have hc : Continuous (fun u => view s (join m t u) v) :=
    (read_continuous false (fockMap V g r (spin s) v)).comp hu
  exact averages_bound N ((memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ht)

omit [CompleteSpace V] in
def pack {M : Type} [Fintype M] [DecidableEq M] (N : ℕ) [NeZero N]
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (m : M) :
    SamplesOn M N V ≃ₗᵢ[ℂ] Samples N (SamplesOn (Off m) N V) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ V ((Equiv.funSplitAt m (ZMod N)).trans
    (Equiv.sigmaEquivProd _ _).symm)).trans
      (LinearIsometryEquiv.piLpCurry ℂ 2 (fun _ _ => V))

omit [CompleteSpace V] in
theorem pack_apply {M : Type} [Fintype M] [DecidableEq M] (m : M) (u : SamplesOn M N V)
    (x : ZMod N) (z : Off m → ZMod N) : pack N V m u x z = u (join m x z) := rfl

theorem pack_line (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (v : Domain V g r) :
    pack N V m (averages N (fun u => view s u v)) =
      E N _ ((line N s m v).toLp 2 volume) := by
  ext x z
  rw [pack_apply,E_representative N _ ((line N s m v).coeFn_toLp 2 volume)]
  change average (fun u => view s u v) (join m x z) = _
  rw [average_split m _ (view_mem s v),join_self]
  simp only [join_off, Grid.encode,PiLp.smul_apply]
  let A := PiLp.proj 2 (𝕜:=ℂ) (fun _ : Off m → ZMod N => V) z
  have hi : IntegrableOn (line N s m v) (Grid.cell (Grid.spacing N) (Grid.signed x)) :=
    (line N s m v).integrable.integrableOn
  exact congrArg (fun w : V => (√(Grid.spacing N))⁻¹ • w) (A.integral_comp_comm hi)

end FourierSchur.PulseGrid

end
end

-- Schwartz Bounds Fourier Unitary
section

/-! Plancherel extension on the original product measure identifies the two
physical quadratures on every Hilbert-space vector. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace FourierSchur.SchwartzBounds
open MeasureTheory SchwartzMap FourierTransform WithLp
open HaarLoops HaarPulse Pulse FockUnitary PulseCoordinate HaarDynamics UniformSpace
open scoped Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l g r : ℕ}

theorem basis_angular (v : W k l g r) :
    basisMap k l g r true v =
      angular (Axis g r) (States k l g r) (basisMap k l g r false v) :=
  (basis_paired v).eq_angular

end FourierSchur.SchwartzBounds

end
end

-- Padded Clean
section

/-! # The input subspace for the vacuum identity

The simultaneous Schur filtration alone does not impose the set-zero
condition. Characterise this additional support restriction by annihilation
by all set-one matrix units. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarPair HaarTrace Collective Tableaux WordCasimir Finset
variable {k l s d : ℕ}

def oneLetter (i : Fin s) : Fin (2*s) := finProdFinEquiv ((1 : Fin 2),i)

def SetZero (x : PairSpace k l s) : Prop :=
  ∀ a b, x.val (a,b) ≠ 0 →
    (∀ i j, a i ≠ oneLetter j) ∧ (∀ i j, b i ≠ oneLetter j)

def inactive (k l s : ℕ) (w : Bool) (i j : Fin s) : Op (PairSpace k l s) :=
  ops k l (2*s) s w (oneLetter i) (oneLetter j)

theorem kills_absent (v : V k d) (i j : Fin d)
    (h : ∀ a, vec k d v a ≠ 0 → ∀ z, a z ≠ j) : E k i j v = 0 := by
  apply (vec k d).injective
  funext a
  rw [E,units,LinearMap.sum_apply,map_sum,Finset.sum_apply,map_zero,Pi.zero_apply]
  apply sum_eq_zero
  intro z _
  rw [SiteRestriction.site_coeff]
  split
  · by_contra hn
    exact h _ hn z (Function.update_self _ _ _)
  · rfl

theorem absent_of_kills (v : V k d) (j : Fin d) (h : E k j j v = 0)
    (a : Word k d) (ha : vec k d v a ≠ 0) (z : Fin k) : a z ≠ j := by
  intro hz
  have he : vec k d (E k j j v) a =
      ((univ.filter fun i => a i = j).card : ℂ) * vec k d v a := by
    rw [E,units,LinearMap.sum_apply,map_sum,Finset.sum_apply]
    conv_rhs => rw [← nsmul_eq_mul,← sum_const, sum_filter]
    apply sum_congr rfl
    intro i _
    rw [SiteRestriction.site_coeff]
    split
    · next hi => rw [← hi,Function.update_eq_self]
    · rfl
  have hc : 0 < (univ.filter fun i => a i = j).card :=
    card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  rw [h,map_zero,Pi.zero_apply] at he
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hc.ne') ha he.symm

theorem setZero_iff (x : PairSpace k l s) :
    SetZero x ↔ ∀ w i j, inactive k l s w i j x = 0 := by
  constructor
  · intro hx w i j
    apply Subtype.ext
    cases w
    · change left (oneLetter i) (oneLetter j) x.val = 0
      ext ⟨a,b⟩
      change vec _ _ (E k (oneLetter i) (oneLetter j) (first b x.val)) a = 0
      rw [kills_absent, map_zero]
      · rfl
      · intro u hu z
        rw [read_first] at hu
        exact (hx u b hu).1 z j
    · change right (oneLetter i) (oneLetter j) x.val = 0
      ext ⟨a,b⟩
      change vec _ _ (E l (oneLetter i) (oneLetter j) (second a x.val)) b = 0
      rw [kills_absent, map_zero]
      · rfl
      · intro u hu z
        rw [read_second] at hu
        exact (hx a u hu).2 z j
  · intro hx a b hab
    constructor
    · intro z j
      have h : left (oneLetter j) (oneLetter j) x.val = 0 :=
        congrArg Subtype.val (hx false j j)
      apply absent_of_kills (first b x.val) _ _ a _ z
      · rw [← first_left,h,map_zero]
      · rwa [read_first]
    · intro z j
      have h : right (oneLetter j) (oneLetter j) x.val = 0 :=
        congrArg Subtype.val (hx true j j)
      apply absent_of_kills (second a x.val) _ _ b _ z
      · rw [← second_right,h,map_zero]
      · rwa [read_second]

theorem inactive_block (k l s : ℕ) (w u : Bool) (i j a b : Fin s) :
    Commute (inactive k l s w i j) (blockEntry k l s u a b) := by
  by_cases hw : w = u
  · subst u
    have he := (sectors k l (2*s) s w).law (oneLetter i) (oneLetter j)
      (zeroLetter a) (zeroLetter b)
    apply sub_eq_zero.mp
    simpa only [bracket,inactive,blockEntry,oneLetter,zeroLetter,finProdFinEquiv.injective.eq_iff,Prod.mk.injEq,
      one_ne_zero,zero_ne_one,false_and,if_false,sub_zero] using! he
  · exact different w u hw _ _ _ _

theorem inactive_H (k l s : ℕ) (d w : Bool) (i j : Fin s) :
    Commute (inactive k l s w i j) (blockHamiltonian k l s d) := by
  unfold blockHamiltonian
  split <;> apply Commute.sum_right <;> intro a _ <;> apply Commute.sum_right <;> intro b _ <;>
    exact (inactive_block _ _ _ _ _ _ _ _ _).mul_right (inactive_block _ _ _ _ _ _ _ _ _)

theorem SetZero.orbit {x : PairSpace k l s} (hx : SetZero x) (dual : Bool) (y t : ℝ) :
    SetZero (PaddedPhysical.orbit dual y x t) := by
  rw [setZero_iff] at hx ⊢
  intro w i j
  have h : Commute (skewBlock k l s dual y) (inactive k l s w i j) :=
    (inactive_H k l s dual w i j).symm.smul_left _
  rw [PaddedPhysical.orbit,← pulse_commute h,hx,map_zero]

theorem setZero_oriented (x : PairSpace k l s) (d : Bool) :
    SetZero x ↔ ∀ w i j, single k l s d w 1 1 i j x = 0 := by
  rw [setZero_iff]
  constructor
  · intro h w i j
    cases w <;> cases d
    · exact h false j i
    · exact h false j i
    · exact h true j i
    · change -(inactive k l s true i j x) = 0
      rw [h,neg_zero]
  · intro h w i j
    cases w <;> cases d
    · exact h false j i
    · exact h false j i
    · exact h true j i
    · exact neg_eq_zero.mp (show -(inactive k l s true i j x) = 0 from h true i j)

theorem SetZero.basis {x : PairSpace k l s} (hx : SetZero x)
    (dual : Bool) (U : Haar.Group s) : SetZero (basisChange k l dual U x) := by
  rw [setZero_oriented _ dual] at hx ⊢
  intro w i j
  rw [single_move]
  simp only [hx,map_zero,smul_zero,sum_const_zero]

theorem SetZero.smul {x : PairSpace k l s} (hx : SetZero x) (c : ℂ) :
    SetZero (c • x) := by
  rw [setZero_iff] at hx ⊢
  intro w i j
  rw [map_smul,hx,smul_zero]

end FourierSchur.PaddedPhysical

end
end

-- Schedule Osc
section

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarLoops HaarPulse Fock FockCoupling Oscillator HaarQuadrature
open scoped TensorProduct

variable {k l g r : ℕ}

theorem basis_ind {X : Type} (P : Vec X → Prop) (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ c : ℂ, ∀ x, P x → P (c • x)) (hb : ∀ i, P (basis i)) (v : Vec X) : P v := by
  induction v using Finsupp.induction_linear with
  | zero => exact hz
  | add f g hf hg => exact ha _ _ hf hg
  | single i c => simpa [basis] using hs c _ (hb i)

def injectAux (v : Vec (DataWord k l g r)) (u : Vec (HaarLoops.Joint g r)) :
    Vec (Archive k l g r) :=
  finsuppTensorFinsupp' ℂ _ _ (v ⊗ₜ[ℂ] Finsupp.domLCongr (R:=ℂ) (occ g r) u)

theorem injectAux_basis (a : DataWord k l g r) (n : HCoord g r → ℕ) :
    injectAux (basis a) (basis ((),n)) = basis (a, n ∘ coord g r) := by
  simp only [injectAux,basis,Finsupp.domLCongr_single,finsuppTensorFinsupp'_single_tmul_single,
    one_mul]
  rfl

theorem rename_update (n : HCoord g r → ℕ) (i : Coord g r) (v : ℕ) :
    Function.update n (coord g r i) v ∘ coord g r = Function.update (n ∘ coord g r) i v := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [Function.update_of_ne h,Function.update_of_ne ((coord g r).injective.ne h)]

theorem injectAux_ladder (v : Vec (DataWord k l g r)) (u : Vec (HaarLoops.Joint g r))
    (i : Coord g r) :
    injectAux v (act (create (coord g r i)) u) = act (create i) (injectAux v u) ∧
    injectAux v (act (star (create (coord g r i))) u) =
      act (star (create i)) (injectAux v u) := by
  induction v using basis_ind with
  | hz => simp [injectAux]
  | ha v w hv hw =>
    simp only [injectAux,TensorProduct.add_tmul,map_add] at *
    rw [hv.1,hw.1,hv.2,hw.2]
    exact ⟨rfl,rfl⟩
  | hs c v hv =>
    simp only [injectAux,← TensorProduct.smul_tmul',map_smul] at *
    rw [hv.1,hv.2]
    exact ⟨rfl,rfl⟩
  | hb a =>
    induction u using basis_ind with
    | hz => simp [injectAux]
    | ha v w hv hw =>
      simp only [injectAux,TensorProduct.tmul_add,map_add] at *
      rw [hv.1,hw.1,hv.2,hw.2]
      exact ⟨rfl,rfl⟩
    | hs c v hv =>
      simp only [injectAux,TensorProduct.tmul_smul,map_smul] at *
      rw [hv.1,hv.2]
      exact ⟨rfl,rfl⟩
    | hb b =>
      rcases b with ⟨⟨⟩,n⟩
      have sm (c : ℂ) (x : Vec (HaarLoops.Joint g r)) :
          injectAux (basis a) (c • x) = c • injectAux (basis a) x := by
        simp [injectAux,TensorProduct.tmul_smul]
      simp only [injectAux_basis,create_basis,annihilate_basis,sm,up,down,rename_update,
        Function.comp_apply]
      exact ⟨trivial,trivial⟩

theorem merge_ladder (i : Coord g r) (x : Pulse.D k l g r) :
    merge k l g r (fockMap _ g r (create (coord g r i)) x) =
      act (create i) (merge k l g r x) ∧
    merge k l g r (fockMap _ g r (star (create (coord g r i))) x) =
      act (star (create i)) (merge k l g r x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add,hx.1,hx.2,hy.1,hy.2]
    exact ⟨trivial,trivial⟩
  | tmul v u =>
    obtain ⟨a,rfl⟩ := (FockDomain.ontoDomain _).surjective u
    have hf (A : Op (HaarLoops.Joint g r)) :
        fockMap _ g r A (v ⊗ₜ[ℂ] (FockDomain.ontoDomain _ a)) =
          v ⊗ₜ[ℂ] (FockDomain.ontoDomain _ (act A a)) := by
      rw [← HaarExpand.field_coordinate k l,applyPair,TensorProduct.map_tmul]
      simp only [FockDomain.restrict,LinearEquiv.conj_apply,LinearMap.comp_apply,
        LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
      rfl
    rw [hf,hf,merge_tmul,merge_tmul,merge_tmul]
    exact injectAux_ladder (wordsIn k l g r v) a i

theorem merge_Q (i : Coord g r) (q : Bool) (x : Pulse.D k l g r) :
    merge k l g r (fockMap _ g r (Q q (coord g r i)) x) = act (Q q i) (merge k l g r x) := by
  obtain ⟨hc,ha⟩ := merge_ladder i x
  cases q <;>
    simp only [Q,if_true,Bool.false_eq_true,if_false,FockFields.momentum,FockFields.position,
      map_smul,map_add,map_sub,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
      act_smul,act_add,act_sub,hc,ha]

theorem merge_entry (i : Entry g r) (q t : Bool) (x : Pulse.D k l g r) :
    merge k l g r (fockMap _ g r (entry r q t (modes g r i)) x) =
      act (entry r q t i) (merge k l g r x) := by
  have hf (b : Bool) : (modes g r i,b) = coord g r (i,b) := rfl
  simp only [entry,hf,map_smul,map_add,LinearMap.smul_apply,LinearMap.add_apply,act_smul,
    act_add,merge_Q]

end FourierSchur.PaddedPhysical

end
end

-- Recursion Node Rates
section

/-! An explicit request table for the recursive encoder. The table is
selected using only precision and geometry, before receiving any
basis changes or recursive Fourier circuits. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call tolerance calls base rect Valid scale)
open RowRecursionPrice (changes deformation boundary)
open GateBounds (narrow)
open RowRecursionChild (cap)
open InitSchedule (size fits precision)
variable {L m W u s v : ℕ}

def row (L u s v : ℕ) (a : RowRecursionPrice.Change) : Call :=
  ⟨a,s+v,deformation L u⟩

def batch (L m : ℕ) (J : ℕ) : Site → List Call
  | .small | .leaf _ _ => []
  | .extend u s v => (changes L (cap m s v) u s v).map (row L u s v)
  | .perm r v _ => calls L (cap m r v) r v J

def feed (L m : ℕ) (J : ℕ) (q : Site) (G : Call → ℝ) (δ : ℝ) : Prop :=
  ∀ a ∈ batch L m J q, ∀ h : 1 ≤ a.change.alphabet,
    AppendPort.Change a.change.cap a.change.alphabet a.change.limit h
      (Real.exp (-Real.pi*a.z)) (G a) δ

structure Rates where
  node : Prices
  K : ℝ
  C : ℝ
  e : ℕ
  c : ℕ

def bill (L m W : ℕ) (A : ℝ) (k : Rates) (J b : ℕ)
    (G : Call → ℝ) (F : ℕ → ℕ → ℝ) : Site → ℝ
  | .small => m*(20*(L:ℝ))^k.node.smallPower
  | .leaf s v => k.node.leaf * (cap m s v : ℕ) * (L:ℝ)^k.node.leafPower
  | .extend u s v =>
    let M := cap m s v
    let z := boundary L M u v
    RecursionNodeRows.localCost L M u s v (fun a => G (row L u s v a))
      (F z (min W z)) k.node.row k.node.rowPower
  | .perm r v inv =>
    let M := cap m r v
    let z := rect L M r v
    let y := boundary L M r v
    RowHalvingScale.cost L M r v J b A 2 G (F z (min W z)) (F y (min W y))
      k.K k.C k.e k.c + (if inv then signCost M else 0)

def timed (L m : ℕ) (A : ℝ) (J b : ℕ) : Site → Prop
  | .perm r v _ =>
    let M := cap m r v
    let q := precision A L
    (∀ j < J, ¬ fits M q (size (base L r) j)) ∧ fits M q (size (base L r) J) ∧
    J ≤ b ∧ (b:ℝ)+1 ≤ InitCapacity.factor A 2 * L ∧ size (base L r) J + M ≤ 2^b ∧
    (calls L M r v J).length = 2*J+4 ∧
    (∀ a ∈ calls L M r v J, Valid M r (scale A 2 L) a)
  | _ => J = 0 ∧ b = 0

theorem row_fourier_mem (h : Site.extend u s v ∈ program L m W) :
    (boundary L (cap m s v) u v,v) ∈ requestList L m W := by
  apply List.mem_flatMap.mpr
  exact ⟨_,h,by simp [Site.requests,RowRecursionPrice.fourier,cap,List.replicate]⟩

theorem threshold_le (A : ℝ) (L : ℕ) :
    tolerance A L ≤ RowRecursionPrice.tolerance A L := by
  unfold tolerance RowRecursionPrice.tolerance
  rw [Real.exp_le_exp]
  linarith [Nat.cast_nonneg (α:=ℝ) L]

theorem instantiate (A : ℝ) (ha : 0 ≤ A) (p : Prices) :
    ∃ k : Rates, k.node = p ∧
    ∀ {L m W : ℕ}, 100 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    16*(InitCapacity.factor A 2 + 1) ≤ (L:ℝ) → 855+(A+1) ≤ (L:ℝ) →
    ∀ q ∈ program L m W, ∃ J b : ℕ, timed L m A J b q ∧
    ∀ (G : Call → ℝ) (F : ℕ → ℕ → ℝ),
    feed L m J q G (tolerance A L) →
    (∀ i ∈ fourierChildren L m W,
      (narrow Main.data i.1 i.2).has (F i.1 i.2) (tolerance A L / 80)) →
    physical L m W A k.node q (bill L m W A k J b G F q) := by
  obtain ⟨K,C,e,c,t⟩ := perm_assembly A ha
  refine ⟨⟨p,K,C,e,c⟩,rfl,?_⟩
  intro L m W hL hw hw' hm he hl hb q hq
  cases q with
  | small => exact ⟨0,0,⟨rfl,rfl⟩,fun _ _ _ _ => le_rfl⟩
  | leaf => exact ⟨0,0,⟨rfl,rfl⟩,fun _ _ _ _ => le_rfl⟩
  | perm r v inv =>
    obtain ⟨J,b,hj,hf,hb',ht,hs,hn,hv,a⟩ := t hL hw hw' hm he hl (by linarith) hq
    exact ⟨J,b,⟨hj,hf,hb',ht,hs,hn,hv⟩,a⟩
  | extend u s v =>
    refine ⟨0,0,⟨rfl,rfl⟩,?_⟩
    intro G F hg hF
    let z := boundary L (cap m s v) u v
    refine ⟨fun a => G (row L u s v a),F z (min W z),?_,?_,le_rfl⟩
    · intro a ha' hd
      have r := hg (row L u s v a) (List.mem_map.mpr ⟨a,ha',rfl⟩) hd
      exact RectEncoder.weaken r le_rfl (threshold_le A L)
    · exact GateBounds.mono (request_at hL hw hw' hm F hF _ (row_fourier_mem hq))
        le_rfl (div_le_div_of_nonneg_right (threshold_le A L) (by norm_num))

end FourierSchur.RecursionNode

end
end
