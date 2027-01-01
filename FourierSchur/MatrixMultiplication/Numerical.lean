import FourierSchur.MatrixMultiplication.Device
import FourierSchur.Uniformity.PositiveMatrixSign
import FourierSchur.ExteriorPowers.ExteriorFlowOrbitCharge
import FourierSchur.Uniformity.PositivePrefixPrint
import FourierSchur.MatrixMultiplication.TreeBound
import FourierSchur.ExteriorPowers.ExteriorTintClock
import FourierSchur.ExteriorPowers.ExteriorTintPlace
import FourierSchur.CollectiveSwaps.Seed
import FourierSchur.MatrixMultiplication.Tables
import FourierSchur.TensorPowers.Depth
import FourierSchur.PulseGeneration.BookPulseStep
import FourierSchur.ExteriorPowers.ExteriorJoinJoint

-- Main Horner Numerical
section

/-! The binary reciprocal request gives the real-error estimate for the
middle shear, uniformly in the number of occupied letters. The same charge
bounds each direction, including all the extra wires. -/
set_option autoImplicit false
set_option maxHeartbeats 237000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner.Device

open Model Model.Generation SmallUniform
open SmallEraseTM (parameters)
open ShearGatesBudget (parameter)
open ShearEndEncoder (threshold)
open MainTensor (scale cutoff counts countSpan)
open TensorCall (Sample controlled)
open DigitalPulse.Edge.Binary (matrix result)
open scoped Classical ShearGatesPhysical

variable {a p q N L d : ℕ} {τ ε : ℝ}

def factor : ℕ := ⌈threshold 1 1⌉₊ + 3 + 1

theorem bits_bound (a p q : ℕ) :
    parameter a p (cutoff a q) ≤ p + factor * psClock a (6*q) := by
  have ha : Nat.clog 2 a ≤ SmallCycleControl.bits a :=
    Nat.clog_mono_right 2 (Nat.le_succ a)
  have hq : LabelConversion.digits q ≤ SmallCycleControl.bits (6*q) :=
    Nat.clog_mono_right 2 (show q+1 ≤ 6*q+1 by omega)
  have hs : scale a q ≤ psClock a (6*q) := by
    change Nat.clog 2 a + LabelConversion.digits q + 1 ≤ _
    unfold psClock
    omega
  have he : Nat.clog 2 a + 2 ≤ psClock a (6*q) := by unfold psClock; omega
  unfold parameter cutoff factor
  rw [add_mul _ 1 (psClock a (6*q)),one_mul]
  have := Nat.mul_le_mul_left (⌈threshold 1 1⌉₊ + 3) hs
  omega

def precisionFactor := 1 + (factor:ℝ) * psClockFactor

theorem precisionFactor_pos : 0 < precisionFactor := by
  have := psClockFactor_pos
  unfold precisionFactor
  positivity

theorem log_bound (p : ℕ) (ha : 2 ≤ a) (he : 0 < ε) (hu : ε ≤ 1/10) :
    (parameter a p (cutoff a ⌈1/ε⌉₊):ℝ) ≤ precisionFactor * (p+Real.log (a/ε)) := by
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (bits_bound a p ⌈1/ε⌉₊)
  rw [Nat.cast_add,Nat.cast_mul] at hs
  have h := mul_le_mul_of_nonneg_left (psClock_log ha he hu (q:=⌈1/ε⌉₊) rfl)
    (Nat.cast_nonneg (α:=ℝ) factor)
  have hl := (Krovi.logarithm ha he hu).1
  have hf := psClockFactor_pos
  have h₀ : 0 ≤ (factor:ℝ)*psClockFactor*p := by positivity
  unfold precisionFactor
  linarith only [hs,h,hl,h₀]

theorem fee_bound {P : ℕ → ℕ} (hP : ElementarySize.IsPolynomial P) :
    ∃ (c : ℕ) (K : ℝ), 0 < K ∧
      ∀ (a p : ℕ) (ε : ℝ), 2 ≤ a → 0 < ε → ε ≤ 1/10 →
        (P (parameter a p (cutoff a ⌈1/ε⌉₊)):ℝ) ≤ K * (p+Real.log (a/ε))^c := by
  obtain ⟨F,hF⟩ := hP
  have := precisionFactor_pos
  refine ⟨F.natDegree,(((F.eval 1:ℕ):ℝ)+1)*precisionFactor^F.natDegree,by positivity,?_⟩
  intro a p ε ha he hu
  rw [← hF]
  exact psClock_poly_eval F (L:=parameter a p (cutoff a ⌈1/ε⌉₊))
    (by unfold parameter; omega) (log_bound p ha he hu)

def Physical (τ K : ℝ) (c : ℕ) (W : ℕ → ℕ) (C : ∀ i, Circuit (W i)) : Prop :=
  Uniform parameters W C ∧ Uniform parameters W (fun i => dagger (C i)) ∧
    ∀ (L a p d : ℕ) [NeZero L] (ha : 2 ≤ a) (ε : ℝ),
      L ≤ a^2 → 0 < p → d ≤ p → 0 < ε → ε ≤ 1/10 →
        let x := key L a p d ⌈1/ε⌉₊
        let G := (a:ℝ)^τ * (K * (p + Real.log (a/ε))^c)
        ((W x + (C x).length:ℕ):ℝ) ≤ G ∧ ((W x + (dagger (C x)).length:ℕ):ℝ) ≤ G ∧
        ∃ hs : result a p + countSpan L a ≤ W x, ∀ w : Sample L a p d,
          let src := ReachPad hs (controlled matrix (counts ha ∘ w.src) w.weight)
          let dst := ReachPad hs (controlled matrix (counts ha ∘ w.dst) w.weight)
          ‖run (C x) src - dst‖ ≤ ε ∧ ‖run (dagger (C x)) dst - src‖ ≤ ε

theorem realize_print {W : ℕ → ℕ} {V : ∀ i, Circuit (W i)}
    (hc : ∃ P, ElementarySize.IsPolynomial P ∧ Uniform parameters W V ∧
      Uniform parameters W (fun x => dagger (V x)) ∧
      ∀ L a p d q, 0 < L → L ≤ a^2 → 2 ≤ a → 0 < p → d ≤ p → 0 < q →
        let C := V (key L a p d q)
        Correct L a p d q C ∧ Charged τ P a p q C) :
    ∃ (K : ℝ) (c : ℕ), 0 < K ∧ Physical τ K c W V := by
  obtain ⟨P,hP,hf,hr,h⟩ := hc
  obtain ⟨c,K,hK,hb⟩ := fee_bound hP
  refine ⟨K,c,hK,hf,hr,?_⟩
  intro L a p d hL ha ε hl hp hd he hu x G
  obtain ⟨hq,hε,_⟩ := bchRequest_control he hu
  obtain ⟨hs,h₁,h₂⟩ := h L a p d ⌈1/ε⌉₊ (NeZero.pos L) hl ha hp hd (by omega)
  have hc := mul_le_mul_of_nonneg_left (hb a p ε ha he hu)
    (Real.rpow_nonneg (Nat.cast_nonneg a) τ)
  obtain ⟨ht,hact⟩ := hs ha
  exact ⟨h₁.trans hc,h₂.trans hc,ht,fun w =>
    ⟨(hact w).1.trans hε,(hact w).2.trans hε⟩⟩

theorem real_error (F : MainShear.Family τ) (hτ : Rank.omega < τ) :
    ∃ (K : ℝ) (c : ℕ), 0 < K ∧ Physical τ K c (wires F) (gates F) := by
  exact realize_print (W:=wires F) (V:=gates F) (physical_for F hτ)

theorem arbitrary_exponent (hτ : Rank.omega < τ) :
    ∃ (K : ℝ) (c : ℕ), 0 < K ∧ Physical τ K c (wires (product hτ)) (gates (product hτ)) :=
  real_error (product hτ) hτ

open Tables (exponent exponent_gt)

def numerical (k : ℕ) (hk : 0 < k) : MainShear.Family (exponent k) :=
  Tables.rational (p:=9*k+1) (q:=4*k) (by positivity) (exponent_gt hk) le_rfl

theorem rational_shear (k : ℕ) (hk : 0 < k) :
    ∃ (K : ℝ) (c : ℕ), 0 < K ∧ Physical (exponent k) K c
      (wires (numerical k hk)) (gates (numerical k hk)) :=
  real_error (numerical k hk) (exponent_gt hk)

theorem numerical_shear {η : ℝ} (hη : 0 < η) :
    ∃ (K : ℝ) (c : ℕ) (W : ℕ → ℕ) (C : ∀ i, Circuit (W i)),
      0 < K ∧ Physical (9/4+η) K c W C := by
  obtain ⟨k,hk',ht⟩ := Tables.tight hη
  let F := Tables.rational (p:=9*k+1) (q:=4*k) (by positivity) (exponent_gt hk') ht
  obtain ⟨K,c,hK,h⟩ := real_error F ((exponent_gt hk').trans_le ht)
  exact ⟨K,c,wires F,gates F,hK,h⟩

end FourierSchur.MainHorner.Device

end
end

-- Main Horner Raw
section

/-! Uniform E.3 before changing the external register order. The same gate
list acts on every allowed occupation cutoff and every finite reference. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
noncomputable section
namespace FourierSchur.MainShearEnd.Raw

open Model Model.Generation EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
open ElementarySize (IsPolynomial)
open MainShear (Family)
open MainHorner (output_copy binary_parameters)
open MainHorner.Device (key bits frac goal product bits_pos frac_le)
open MainTensor (scale_one scale_dim scale_accuracy cutoff cutoff_large cutoff_two cutoff_small)
open ShearGatesWords (Block)
open ShearGatesNumbers (Mat)
open ShearGatesDecode (lift)
open ShearEndJoint (State operator)
open ShearGatesBudget (parameter)
open scoped Classical ShearGatesPhysical

variable {τ : ℝ} {n p d q κ l : ℕ} (F : Family τ)

theorem transfer_lower {k p n m : ℕ} {u v : Circuit n} {c d : Circuit m}
    (h : p ≤ u.length) (e : c.length = k+v.length) (hu : u=v) (hc : c=d) :
    p ≤ d.length := by
  subst d v
  exact (h.trans (Nat.le_add_left _ _)).trans_eq e.symm

attribute [local irreducible] mdDriver SmallUniform.codec
set_option maxHeartbeats 18000 in
theorem length_for (D : MainCount.Driver) (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) :
    p ≤ (circuit F D hn hp hk d).length := by
  have he := sweep_length F hn hp hk d (t:=scratch D n κ)
    (D.encode (MainShearEnd.size_pos hn) hk)
  have h : p ≤ MainShear.span n p :=
    (Nat.le_mul_of_pos_left _ hn).trans (Nat.le_mul_of_pos_left _ hn)
  have hr : p ≤ MainHorner.regWidth n p (2*κ) :=
    h.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hb := hr.trans (output_copy (MainHorner.forward F hn hp hk d) (MainHorner.backward F hn hp hk d))
  exact transfer_lower hb he rfl rfl

set_option maxHeartbeats 36000 in
theorem length_lower (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) :
    p ≤ (circuit F mdDriver hn hp hk d).length := by
  exact length_for F mdDriver hn hp hk d

def size (x : ℕ) := max 1 x.unpair.2.unpair.1
theorem size_pos (x : ℕ) : 0 < size x := le_max_left 1 _

theorem room (hn : 0 < n) (q : ℕ) :
    LinearOccupationSort.bits (modes n) ≤ cutoff n q + 1 :=
  bits_fit hn (by norm_num : (0:ℝ) ≤ 1) (scale_one n q) (scale_dim n q) (cutoff_large n q)

def width (hn : 0 < n) (hp : 0 < p) (d q : ℕ) :=
  widthAll n p (cutoff n q) (scratch mdDriver n (cutoff n q)) +
    extra F hn hp (cutoff_two n q) d

def gates (hn : 0 < n) (hp : 0 < p) (d q : ℕ) : Circuit (width F hn hp d q) :=
  circuit F mdDriver hn hp (cutoff_two n q) d

def wires (x : ℕ) := width F (size_pos x) (bits_pos x) (frac x) (goal x)
def emit (x : ℕ) : Circuit (wires F x) := gates F (size_pos x) (bits_pos x) (frac x) (goal x)

theorem generated : Uniform parameters (wires F) (emit F) := by
  have ht := TMPair.unpair.comp TMPair.unpair.snd
  have hu := TMPair.unpair.comp ht.snd
  have hv := TMPair.unpair.comp hu.snd
  have ha : Fast size := max_fast (fast_const 1) ht.fst
  have hp : Fast bits := max_fast (fast_const 1) hu.fst
  have hd : Fast frac := PositiveFixed.min_fast hv.fst hp
  have hq : Fast goal := hv.snd
  refine binary_parameters
    (w:=fun i _ h d => width F (size_pos i) h d (goal i))
    (fun i _ h d => gates F (size_pos i) h d (goal i))
    (fun i _ h d => length_lower F (size_pos i) h (cutoff_two (size i) (goal i)) d)
    ?_ hp hd bits_pos frac_le
  intro f u r hf h₁ h₂ h
  exact circuit_print F mdDriver (ha.comp hf) h₁ (cutoff_small (ha.comp hf) (hq.comp hf))
    h₂ (fun i => size_pos (f i)) h (fun i => cutoff_two (size (f i)) (goal (f i)))
    (fun i => room (size_pos (f i)) (goal (f i)))

theorem request (hn : 0 < n) (hp : 0 < p) (hd : d ≤ p) (q : ℕ) :
    let x := key 0 n p d q
    (⟨wires F x,emit F x⟩ : Σ k, Circuit k) =
      ⟨width F hn hp d q,gates F hn hp d q⟩ := by
  have eq (x : ℕ) (en : size x = n) (ep : bits x = p) (ed : frac x = d) (eq : goal x = q) :
      (⟨wires F x,emit F x⟩ : Σ k, Circuit k) =
        ⟨width F hn hp d q,gates F hn hp d q⟩ := by
    subst n p d q
    rfl
  apply eq
  all_goals simp [size,bits,frac,goal,key,max_eq_right (show 1 ≤ n from hn),
    max_eq_right (show 1 ≤ p from hp),min_eq_left hd]

def ActionWith (D : MainCount.Driver) (hn : 0 < n) (hp : 0 < p) (d q : ℕ) : Prop :=
  ∀ (R : Type) [Fintype R] (l : ℕ), l ≤ n^2 →
  ∀ (U : Block n p → Mat n) (v : State R n p l), ‖v‖ = 1 →
    (∀ r h, v r h ≠ 0 → ShearGates.Hamiltonian d h (U h)) →
    let E (w : State R n p l) := encode (cutoff n q) (scratch D n (cutoff n q))
      (extra F hn hp (cutoff_two n q) d) w
    let C : Circuit (widthAll n p (cutoff n q) (scratch D n (cutoff n q)) + extra F hn hp (cutoff_two n q) d) := circuit F D hn hp (cutoff_two n q) d
    ‖E v‖ = 1 ∧ ‖E (operator U v)‖ = 1 ∧
      ‖lift C (E v) - E (operator U v)‖ ≤ 1/(q:ℝ) ∧
      ‖lift (dagger C) (E (operator U v)) - E v‖ ≤ 1/(q:ℝ)

attribute [local irreducible] MainShearEnd.circuit MainShearEnd.encode Model.dagger ShearGatesDecode.lift Control.place SmallUniform.lowerFlat MainCount.Driver.encode
theorem action_with (D : MainCount.Driver) (hn : 0 < n) (hp : 0 < p) (d : ℕ) (hq : 0 < q) :
    ActionWith F D hn hp d q := by
  intro R inst l hl U v hv hU
  obtain ⟨h₁,h₂,h₃,h₄⟩ := coherent F D hn hp (cutoff_two n q) d hl
    (by norm_num : (0:ℝ) ≤ 1) (scale_one n q) (scale_dim n q) (cutoff_large n q) U v hv hU
  exact ⟨h₁,h₂,h₃.trans (scale_accuracy n hq),h₄.trans (scale_accuracy n hq)⟩

def Action (hn : 0 < n) (hp : 0 < p) (d q : ℕ) : Prop :=
  ∀ (R : Type) [Fintype R] (l : ℕ), l ≤ n^2 →
  ∀ (U : Block n p → Mat n) (v : State R n p l), ‖v‖ = 1 →
    (∀ r h, v r h ≠ 0 → ShearGates.Hamiltonian d h (U h)) →
    let E (w : State R n p l) := encode (cutoff n q) (scratch mdDriver n (cutoff n q))
      (extra F hn hp (cutoff_two n q) d) w
    let C : Circuit (widthAll n p (cutoff n q) (scratch mdDriver n (cutoff n q)) + extra F hn hp (cutoff_two n q) d) := gates F hn hp d q
    ‖E v‖ = 1 ∧ ‖E (operator U v)‖ = 1 ∧
      ‖lift C (E v) - E (operator U v)‖ ≤ 1/(q:ℝ) ∧
      ‖lift (dagger C) (E (operator U v)) - E v‖ ≤ 1/(q:ℝ)

theorem action (hn : 0 < n) (hp : 0 < p) (d : ℕ) (hq : 0 < q) :
    Action F hn hp d q := by
  exact action_with F mdDriver hn hp d hq

def Physical (τ : ℝ) (F : Family τ) : Prop :=
  Uniform parameters (wires F) (emit F) ∧
  Uniform parameters (wires F) (fun i => dagger (emit F i)) ∧
  ∃ P, IsPolynomial P ∧ ∀ n p d q (hn : 0 < n) (hp : 0 < p), d ≤ p → 0 < q →
    let i := key 0 n p d q
    let C := gates F hn hp d q
    let B := (n:ℝ)^τ * (P (parameter n p (cutoff n q)):ℝ)
    (⟨wires F i,emit F i⟩ : Σ k, Circuit k) = ⟨width F hn hp d q,C⟩ ∧
      ((width F hn hp d q + C.length:ℕ):ℝ) ≤ B ∧
      ((width F hn hp d q + (dagger C).length:ℕ):ℝ) ≤ B ∧ Action F hn hp d q

theorem physical (hτ : Rank.omega < τ) : Physical τ F := by
  obtain ⟨P,hP,h⟩ := circuit_cost F mdDriver hτ
  refine ⟨generated F,TMAdjoint.uniform_dagger (generated F),P,hP,?_⟩
  intro n p d q hn hp hd hq i C B
  have hc := h n p (cutoff n q) d hn hp (cutoff_two n q) hd (room hn q)
  exact ⟨request F hn hp hd q,hc,by rw [dagger_cost]; exact hc,action F hn hp d hq⟩

theorem uniform_E_3 (hτ : Rank.omega < τ) : Physical τ (product hτ) :=
  physical (product hτ) hτ

end FourierSchur.MainShearEnd.Raw

end
end

-- Main Horner Compact Numerical
section

/-! The same integer search fixes a reversible multiplier with a forward
and an uncomputation pass. Its printed shear has a quadratic workspace
bound even when the multiplication exponent is strictly above two. -/
set_option autoImplicit false
set_option maxHeartbeats 234000
set_option maxRecDepth 6900
noncomputable section
namespace FourierSchur.MainHorner.Device.Compact

open Model SmallUniform
open MainSpace (Family)
open ShearGatesBudget (parameter)
open MainTensor (cutoff)
open Tables (exponent exponent_gt)
variable {τ η : ℝ} {p q k : ℕ}

def Quadratic (F : Family τ) : Prop :=
  ∃ (K : ℝ) (c : ℕ), 0 < K ∧ Device.Physical τ K c (wires F) (gates F) ∧
    ∀ (L a p d : ℕ) (ε : ℝ), 0 < L → L ≤ a^2 → 2 ≤ a → 0 < p → d ≤ p →
      0 < ε → ε ≤ 1/10 →
      (wires F (key L a p d ⌈1/ε⌉₊):ℝ) ≤ (a:ℝ)^2 * (K * (p+Real.log (a/ε))^c)

theorem realize_quadratic {W : ℕ → ℕ} {V : ∀ i, Circuit (W i)}
    (hc :
    ∃ P Q, ElementarySize.IsPolynomial P ∧ ElementarySize.IsPolynomial Q ∧ Model.Generation.Uniform SmallEraseTM.parameters (W) (V) ∧
      Model.Generation.Uniform SmallEraseTM.parameters (W) (fun x => dagger (V x)) ∧
      ∀ L a p d q, 0 < L → L ≤ a^2 → 2 ≤ a → 0 < p → d ≤ p → 0 < q →
        let C := V (key L a p d q)
        Correct L a p d q C ∧ Charged τ P a p q C ∧
        W (key L a p d q) ≤ a^2 * Q (parameter a p (cutoff a q))) :
  ∃ (K : ℝ) (c : ℕ), 0 < K ∧ Device.Physical τ K c (W) (V) ∧
    ∀ (L a p d : ℕ) (ε : ℝ), 0 < L → L ≤ a^2 → 2 ≤ a → 0 < p → d ≤ p →
      0 < ε → ε ≤ 1/10 →
      (W (key L a p d ⌈1/ε⌉₊):ℝ) ≤ (a:ℝ)^2 * (K * (p+Real.log (a/ε))^c) := by
  obtain ⟨P,Q,hP,hQ,hf,hr,h⟩ := hc
  obtain ⟨c,K,hK,hb⟩ := fee_bound (hP.add hQ)
  refine ⟨K,c,hK,⟨hf,hr,?_⟩,?_⟩
  · intro L a p d hL ha ε hl hp hd he hu x G
    obtain ⟨hq,hε,_⟩ := bchRequest_control he hu
    obtain ⟨hs,⟨h₁,h₂⟩,_⟩ := h L a p d ⌈1/ε⌉₊ (NeZero.pos L) hl ha hp hd (by omega)
    have hv := hb a p ε ha he hu
    rw [Nat.cast_add] at hv
    have hc := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hv)
      (Real.rpow_nonneg (Nat.cast_nonneg a) τ)
    obtain ⟨ht,hact⟩ := hs ha
    exact ⟨h₁.trans hc,h₂.trans hc,ht,fun w =>
      ⟨(hact w).1.trans hε,(hact w).2.trans hε⟩⟩
  · intro L a p d ε hL hl ha hp hd he hu
    obtain ⟨hq,_,_⟩ := bchRequest_control he hu
    obtain ⟨_,_,hw⟩ := h L a p d ⌈1/ε⌉₊ hL hl ha hp hd (by omega)
    have hv := hb a p ε ha he hu
    rw [Nat.cast_add] at hv
    have hw' := Nat.cast_le (α:=ℝ) |>.mpr hw
    rw [Nat.cast_mul,Nat.cast_pow] at hw'
    exact hw'.trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hv) (by positivity))

theorem quadratic (F : Family τ) (hτ : Rank.omega < τ) : Quadratic F := by
  exact realize_quadratic (physical_for F hτ)

theorem programmed (hτ : Rank.omega < τ) :
    ∃ p q : ℕ, ∃ (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) (ht : (p:ℝ)/q ≤ τ),
      Quadratic (machine hq hp ht) := by
  obtain ⟨p,q,hq,hp,ht⟩ := Tables.margin hτ
  exact ⟨p,q,hq,hp,ht.le,quadratic _ hτ⟩

def numerical (k : ℕ) (hk : 0 < k) : Family (exponent k) :=
  machine (p:=9*k+1) (q:=4*k) (by positivity) (exponent_gt hk) le_rfl

theorem rational_shear (k : ℕ) (hk : 0 < k) : Quadratic (numerical k hk) :=
  quadratic _ (exponent_gt hk)

theorem numerical_shear (hη : 0 < η) :
    ∃ k : ℕ, ∃ (hk : 0 < k) (ht : exponent k ≤ 9/4+η),
      Quadratic (machine (p:=9*k+1) (q:=4*k) (by positivity) (exponent_gt hk) ht) := by
  obtain ⟨k,hk,ht⟩ := Tables.tight hη
  exact ⟨k,hk,ht,quadratic _ ((exponent_gt hk).trans_le ht)⟩

end FourierSchur.MainHorner.Device.Compact

end
end

-- Main Space Print Device
section

/-! Printing the actual compact tensor map with any recursive Fourier
generator. The independent random-access stream reproduces exactly
the recursive part of the forward and reverse gate counts. -/
set_option autoImplicit false
set_option maxHeartbeats 234000
set_option maxRecDepth 7400
noncomputable section
namespace FourierSchur.MainTensor.Binary.RecursivePrinter
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open InteractionLayerNext (Printed)
open SchurSlice (W)
open FourierSchur.Uniform (params)
open MainInstall.TensorStream (stream stream_printed stream_length width_fast)
open MainInstall.Sequencer (atIndex)
open ElementarySize (IsPolynomial)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
variable {τ : ℝ} (hτ : Rank.omega < τ)
variable {B : pvParameter → ℕ} (U : ∀ x : pvParameter, Circuit (W x.1+B x))

def cols (B : pvParameter → ℕ) (z : ℕ) :=
  substitution (compact hτ) countDriver (diagonalWidth B) (letters z) (word_bits z)
    (fractionAt (v z)) (target (alphabet z) (s (τ-2) z) (v z)) (s (τ-2) z)

def program (z : ℕ) : Circuit (cols hτ B z) :=
  substitute (compact hτ) countDriver (diagonal U) (letters z) (word_bits z)
    (fractionAt (v z)) (target (alphabet z) (s (τ-2) z) (v z)) (s (τ-2) z)

def device (z : ℕ) : Σ n, Circuit n := ⟨cols hτ B z,program hτ U z⟩

theorem from_print {b : ℕ → ℕ} {u : ∀ z, Circuit (b z)}
    (hf : Fast b) (hg : Uniform SmallEraseTM.parameters b u) :
    Printed (fun z => ⟨b z,u z⟩) :=
  ⟨hf,hg,TMAdjoint.uniform_dagger hg⟩

theorem printed (hb : Fast (fun j => B (pvOpen j))) (hu : Uniform params (fun x => W x.1+B x) U) :
    Printed (device hτ U) := by
  obtain ⟨ha,hs,hv,_⟩ := inputs (τ-2)
  have hk : Fast alphabet := max_fast (fast_const 2) ha
  have hd : Small (fun z => fractionAt (v z)) :=
    (((Small.const 5).mul hv).add (Small.const 1)).add
      (((Small.const 2).mul hv).add (Small.const 4))
  have hp := hd.add (Small.const 3)
  have hq := target_fast hk hs hv
  have hg := substitute_uniform (compact hτ) countDriver hk hp hd hq hs letters word_bits
    (diagonal_uniform (U:=U) hu)
  have hf := substitution_fast (compact hτ) countDriver (B:=diagonalWidth B)
    hk hp hd hq hs letters word_bits (diagonal_fast (B:=B) hb)
  unfold device cols program
  exact from_print hf hg

theorem cost (z : ℕ) :
    (program hτ U z).length =
      (body hτ z).length + ((queries (τ-2) z).map (fun x => (U x).length)).sum :=
  gate_equation (compact hτ) countDriver U (letters z) (word_bits z) (fractionAt (v z))
    (s (τ-2) z) (v z)

theorem cost_inverse (z : ℕ) :
    (dagger (program hτ U z)).length =
      (dagger (body hτ z)).length + ((queries (τ-2) z).map (fun x => (U x).length)).sum := by
  rw [Model.dagger_cost,Model.dagger_cost,cost]

theorem accuracy (z : ℕ) (h : ∀ x ∈ queries (τ-2) z,
    narrowAt x.1 (U x) (1/(x.2.2:ℝ))) :
    acts ((alphabet z)^2) (fractionAt (v z)+3) (fractionAt (v z)) (letters z)
      (program hτ U z) (1/((q z:ℝ)+1)) := by
  refine acts_mono (diagonal_acts (compact hτ) countDriver (U:=U) (letters z)
    (word_bits z) (fractionAt (v z)) (s (τ-2) z) (v z) ?_) (answer_error z)
  intro i hi
  exact h (i,i,3*target (alphabet z) (s (τ-2) z) (v z)) (List.mem_map.mpr ⟨(i,i),hi,rfl⟩)

theorem workspace (P : Polynomial ℕ) :
    ∃ G : Polynomial ℕ, ∀ {B : pvParameter → ℕ} (z : ℕ),
      (∀ x ∈ queries (τ-2) z, B x ≤ (alphabet z)^2 * P.eval (bits z)) →
      cols hτ B z ≤ (alphabet z)^2 * G.eval (bits z) := by
  obtain ⟨G,h⟩ := compact_width (compact hτ) countDriver (compact_fit hτ) P
  refine ⟨G,?_⟩
  intro B z hb
  apply h (B:=diagonalWidth B) (letters z) (s (τ-2) z) (room z).1 (room z).2
  intro i hi
  exact hb (i,i,3*target (alphabet z) (s (τ-2) z) (v z)) (List.mem_map.mpr ⟨(i,i),hi,rfl⟩)

theorem rate :
    ∃ G, IsPolynomial G ∧ ∀ z,
      ((program hτ U z).length:ℝ) ≤
        (((alphabet z ^ 2 / max 1 (s (τ-2) z):ℕ):ℝ)+2) *
          ((alphabet z:ℝ)^τ * (G (bits z):ℝ)) +
        (((queries (τ-2) z).map (fun x => (U x).length)).sum:ℝ) := by
  obtain ⟨G,hG,h⟩ := diagonal_gates (compact hτ) countDriver (dispatch_exponent hτ)
  refine ⟨G,hG,?_⟩
  intro z
  have hn : (1:ℝ) ≤ alphabet z := by
    exact_mod_cast (show 1 ≤ alphabet z from (by decide : 1 ≤ 2).trans (letters z))
  refine (h U (letters z) (s (τ-2) z) (room z).1 (room z).2).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hn (min_le_left τ 3)) (Nat.cast_nonneg (G (bits z))))
      (add_nonneg (Nat.cast_nonneg _) (by norm_num))) le_rfl

attribute [local irreducible] Nat.unpair Nat.sqrt program body
theorem table_cost {a b c d e k : ℕ} (ha : a = b+c) (hd : d = c+2*k) (he : e=k) :
    a + 2*e = b+d := by rw [ha,hd,he,add_assoc]

theorem audit (hb : Fast (fun j => B (pvOpen j))) (hu : Uniform params (fun x => W x.1+B x) U)
    {H : ℕ → ℕ} {off : ℕ → ℕ → ℕ} {rev : ℕ → ℕ → Bool}
    (hh : Fast H) (hn : ∀ z, 0<H z) (ho : Fast (atIndex off)) (hr : Fast (atIndex rev)) :
    let words := fun z => stream U (alphabet z) (s (τ-2) z) (v z) (hn z) (off z) (rev z)
    Printed (device hτ U) ∧ Printed (fun z => ⟨H z,words z⟩) ∧
    ∀ z, (∀ i<count (alphabet z) (s (τ-2) z),
      let x := lookup (alphabet z) (s (τ-2) z) (v z) i
      off z i + (W x.1 + B x) ≤ H z) →
      (program hτ U z).length + 2*(queries (τ-2) z).length =
        (body hτ z).length + (words z).length := by
  intro words
  obtain ⟨ha,hs,hv,_⟩ := inputs (τ-2)
  have hk : Fast alphabet := max_fast (fast_const 2) ha
  refine ⟨printed hτ U hb hu,?_⟩
  refine ⟨
    stream_printed (W:=fun x => W x.1+B x) (U:=U) (A:=alphabet) (S:=s (τ-2)) (E:=v) (width_fast (B:=B) hb) hu hk hs hv hh hn ho hr,?_⟩
  intro z hz
  exact table_cost (cost hτ U z)
    (stream_length U (alphabet z) (s (τ-2) z) (v z) (hn z) (off z) (rev z) hz)
    (query_count (alphabet z) (s (τ-2) z) (v z))

end FourierSchur.MainTensor.Binary.RecursivePrinter

end
end

-- Exterior Sparse View
section

/-! The sparse directory has no amplitude cost on physical prefixes,
even on the projected vectors entering the next call. As a map defined
on all states it is a contraction, as required for error accumulation. -/
set_option autoImplicit false
set_option maxHeartbeats 234000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open Model
open ExteriorHaar (Register W route routing rawGroups)
open ExteriorFlow (Choice install install_data generator phase)
open ExteriorFlow.Program (Total grid ready choice)
open HaarLoops (States)
open HaarDynamics (PulseChoice)
open PulseSparse (Requests)
open PulseSlot.Variable (Frame registerPair)
open PulseSlot.Variable.Physical.Masked (loaded total)
open PulseSlot.Variable.Physical.Masked.Link (entered entrance)
open ExteriorTint.Masked (branch_norm register_norm)
open ShuffleLift (slot)
open Control (flat)
open scoped Classical Matrix
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m p k l K n D w : ℕ}

theorem restrictRows_bound (m : ℕ) (x : W k l (2^p) 1) :
    ‖restrictRows k l p m x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro z _
  rw [restrictRows_apply]
  split
  · exact le_rfl
  simp

theorem restrictRows_supported (m : ℕ) (x : W k l (2^p) 1) :
    Supported m (restrictRows k l p m x) := by
  intro z hz
  rw [restrictRows_apply,if_neg hz]

variable (R : Bool → Requests p K) (X : Bool → Fin m → Bits w)
    (c : Frame p 0 D k) (f : Frame p 0 D l)

def idle (x : W k l (2^p) 1) : Space (viewWidth D p m K w) :=
  ∑ z : Archive p m, slot (flat _ _) (both R X z) (loaded D p 0 (registerPair c f (x z.val)))

theorem idle_norm (x : W k l (2^p) 1) (hx : Supported m x) :
    ‖idle R X c f x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  erw [idle,branch_norm _ (both_inj R X),PiLp.norm_sq_eq_of_L2]
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro z hz
    rw [hx z (fun h => hz ⟨⟨z,h⟩,rfl⟩),norm_zero]
    norm_num
  intro z
  erw [LinearIsometry.norm_map,register_norm]

theorem idle_distance (x y : W k l (2^p) 1) :
    ‖idle R X c f x - idle R X c f y‖ ≤ ‖x-y‖ := by
  have hs : idle R X c f (x-y) = idle R X c f x - idle R X c f y := by
    simp only [idle,registerPair,PiLp.sub_apply,Submodule.coe_sub,sub_smul,
      Finset.sum_sub_distrib,map_sub]
  have he : idle R X c f (restrictRows k l p m (x-y)) = idle R X c f (x-y) := by
    unfold idle
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [restrictRows_apply,if_pos z.property]
  rw [← hs,← he,idle_norm R X c f _ (restrictRows_supported _ _)]
  exact restrictRows_bound m _

theorem view_distance (x y : W k l (2^p) 1) :
    ‖view R X c f x - view R X c f y‖ ≤ ‖x-y‖ := by
  have hs : view R X c f (x-y) = view R X c f x - view R X c f y := by
    simp only [view,← PulseSlot.Variable.Physical.Masked.Link.entrance,registerPair,PiLp.sub_apply,Submodule.coe_sub,sub_smul,
      Finset.sum_sub_distrib,map_sub]
  have he : view R X c f (restrictRows k l p m (x-y)) = view R X c f (x-y) := by
    unfold view
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [restrictRows_apply,if_pos z.property]
  rw [← hs,← he,view_norm R X c f _ (restrictRows_supported _ _)]
  exact restrictRows_bound m _

theorem program_norm (hk : k ≤ K) (hl : l ≤ K) (hg : ∃ b : ℕ, 2^p = 2^b)
    (d : Bool) (A : Haar.Design (2^p*1)) (ψ : States k l (2^p) 1)
    (a : Pulse.Word PulseChoice) (ha : a.length < n) (hcap : n*K ≤ m)
    (u : ℝ) (z : Fin A.n) (q : PulseChoice) (L b : ℕ) (M t : ℝ) (G : List (Fin (2^p))) :
    let v := choice q
    let x := Duhamel.evolve (E:=Total k l (2^p) 1 A.n) (grid k l 1 A.n hg d) a u (ready d A ψ) z
    let P := (install k l 1 hg d v).bad (install_data v d) L b M
    let y := x - P x
    let r := rawGroups k l 1 d v G t (route k l (routing 1 hg d v) y)
    let y' := phase (generator k l (2^p) 1 d v) (-t) y
    ‖idle R X c f x‖ = ‖x‖ ∧ ‖idle R X c f y‖ = ‖y‖ ∧
      ‖view R X c f r‖ = ‖r‖ ∧ ‖idle R X c f y'‖ = ‖y'‖ := by
  intro v x P y r y'
  have h : a.length*K ≤ m := (Nat.mul_le_mul_right K ha.le).trans hcap
  obtain ⟨hy,_,hy',y₁,_,h₁,e⟩ := program_rows hk hl hg d A ψ a ha u z q L b M t G
  have hr : Supported m r := by
    unfold r
    rw [e]
    exact (h₁.mono hcap).route _
  exact ⟨idle_norm R X c f x ((evolve_supported hk hl hg d A ψ q a u z).mono h),
    idle_norm R X c f y (hy.mono h),view_norm R X c f r hr,idle_norm R X c f y' (hy'.mono hcap)⟩

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Local
section

/-! The r = 1 local evolution on an actual guarded prefix. The
superposition is over the compressed directory before preparation.
The row step operates inside the single shared prepared directory,
with no sorting or uncomputation cost between rows. -/
set_option autoImplicit false
set_option maxHeartbeats 256000
set_option maxRecDepth 5700
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open Model
open PulseSparse (Frame)
open ExteriorHaar (Register W route routing rawGroups standardHamilton)
open ExteriorFlow (Choice install install_data phase)
open ExteriorTint.Local (Block Clause Data good_slice good_prefix slice slice_woven woven_dataWidth)
open ExteriorDual
open ExteriorDual.Sparse (part store encodeFrame wire image anchored routine_action routine solitary
    singleSet single_middle single_woven prepare layer square_pos encoded_at)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ShuffleLift (slot slot_run)
open Control (place place_length)
open DigitalPulse.Edge.Guard (Trace unmarked inverted)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {m p K k l j t b w : ℕ}

def extract (Y : Block j 1) : ExteriorDual.Vector j 1 :=
  WithLp.toLp 2 fun z => ∑ x : Modes 1, if singleSet x = z.2 then Y (z.1,solitary x) else 0

theorem extract_supported (Y : Block j 1) : supported (extract Y) := by
  intro u r hr
  change (∑ x : Modes 1, if singleSet x = r then Y (u,solitary x) else 0) = 0
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [if_neg]
  intro e
  apply hr
  rw [← e]
  exact single_middle x

theorem extract_exact (Y : Block j 1) : woven j 1 (extract Y) = Y := by
  apply PiLp.ext
  rintro ⟨u,r⟩
  let x := r 0
  have hr : r = solitary x := by
    funext a
    exact congrArg r (show a = 0 by exact Fin.ext (by have := a.isLt; simp at this; omega))
  have hs : Function.Injective singleSet := by
    intro a b h
    have he : ({a} : Finset (Modes 1)) = {b} := congrFun h 0
    exact Finset.mem_singleton.mp (show a ∈ ({b} : Finset (Modes 1)) by rw [← he]; simp)
  rw [hr,single_woven]
  change (∑ a : Modes 1, if singleSet a = singleSet x then Y (u,solitary a) else 0) = _
  simp [hs.eq_iff]

def resident (F : Modes 1 → Frame p 1 m K) (i : Fin m) (X : Fin m → Bits (headBits t (b*b)+w))
    (hN : nativeWidth t (b*b) b ≤ w+1) (hb : 1+1 ≤ b) (y : ℝ) (Y : Block j 1) :=
  run (prepare m K p (headBits t (b*b)+w))
    (∑ u, ∑ x, Y (u,solitary x) •
      store (F x) (Function.update X i (rest hN (square_pos hb) hb y u)))

def advance (K p : ℕ) (i : Fin m) (hN : nativeWidth t (b*b) b ≤ w+1) (hb : 1+1 ≤ b)
    (dual : Bool) (U : Circuit (w+1)) :=
  let a := wire hN (square_pos hb) hb
  place (layer m K p (headBits t (b*b)+w))
    (place (part i _) (anchored a (routine t (b*b) b dual U a)))

theorem advance_trace (K p : ℕ) (i : Fin m) (hN : nativeWidth t (b*b) b ≤ w+1)
    (hb : 1+1 ≤ b) (dual : Bool) (U : Circuit (w+1)) :
    Trace U (advance K p i hN hb dual U) b :=
  Trace.atWires _ (Trace.atWires _ (Sparse.anchor_trace _ (Sparse.routine_trace _ _ _ _ _ _)))

theorem advance_count (K p : ℕ) (i : Fin m) (hN : nativeWidth t (b*b) b ≤ w+1)
    (hb : 1+1 ≤ b) (dual : Bool) (U : Circuit (w+1)) :
    ∃ g ≤ 2*b+b*b*(t+3)+6, (advance K p i hN hb dual U).length = g + b*U.length := by
  apply unmarked (advance_trace K p i hN hb dual U)
  unfold advance
  rw [place_length,place_length,Sparse.anchor_cost]
  have he := Sparse.routine_charge t (b*b) b dual U (wire hN (square_pos hb) hb)
  omega

def cycleRows (n K p : ℕ) (hN : nativeWidth t (b*b) b ≤ w+1) (hb : 1+1 ≤ b)
    (dual : Bool) (U : Circuit (w+1)) :=
  let P := prepare (n*K) K p (headBits t (b*b)+w)
  P ++ (List.finRange (n*K)).flatMap (fun i => advance K p i hN hb dual U) ++ dagger P

theorem cycle_rows (n K p : ℕ) (hN : nativeWidth t (b*b) b ≤ w+1) (hb : 1+1 ≤ b)
    (dual : Bool) (U : Circuit (w+1)) :
    cycleRows n K p hN hb dual U = Sparse.dispatch n K p t b dual U hN hb := by
  unfold cycleRows Sparse.dispatch Sparse.stage Sparse.process Sparse.sweep
    OriginalAlphabet.PulseAddress.Bank.bank OriginalAlphabet.Hot.batch
  simp only [place,List.map_flatMap,advance,Sparse.part,layer]

theorem cycle_cost {R n : ℕ} (hK : 0 < K) (hw : PulseRoute.widthN (n*K+K) ≤ R)
    (hp : p+1 ≤ R) (hN : nativeWidth t (b*b) b ≤ w+1) (hb : 1+1 ≤ b)
    (dual : Bool) (U : Circuit (w+1)) :
    let V := cycleRows n K p hN hb dual U
    Trace U V (n*K*b) ∧ Trace (dagger U) (dagger V) (n*K*b) ∧
      ∃ g ≤ K * Sparse.fee n R (2*b+b*b*(t+3)+4), V.length = g + (n*K*b)*U.length := by
  intro V
  unfold V
  rw [cycle_rows]
  have h := Sparse.dispatch_trace n K p t b dual U hN hb
  exact ⟨h,inverted h,unmarked h (Sparse.dispatch_invoice dual U hN hb hK hw hp)⟩

variable {B : Frame p 1 m K} {i : Fin m} {F : Modes 1 → Frame p 1 m K}
    {U : Circuit (w+1)} {ε y : ℝ}

theorem Focus.resident_eq (h : Focus B i F) (X : Fin m → Bits (headBits t (b*b)+w))
    (hN : nativeWidth t (b*b) b ≤ w+1) (hb : 1+1 ≤ b) (hj : j ≤ b*b)
    (y : ℝ) (f : ExteriorDual.Vector j 1) :
    resident F i X hN hb y (woven j 1 f) =
      slot (layer m K p (headBits t (b*b)+w)) (Sparse.spectator B (headBits t (b*b)+w))
        (slot (part i _) (outsideRow B X i) (image hN hj (square_pos hb) hb y f)) := by
  unfold resident
  simp only [single_woven]
  rw [← h.write_sum X hN hj (square_pos hb) hb y f,encoded_at]

theorem Focus.advance_error (h : Focus B i F) (X : Fin m → Bits (headBits t (b*b)+w))
    (hu : SwapAction U t (b*b) b ε) (hN : nativeWidth t (b*b) b ≤ w+1)
    (hb : 1+1 ≤ b) (hj : j ≤ b*b) (dual : Bool) (hy : |y| ≤ 1)
    {f : ExteriorDual.Vector j 1} (hf : supported f) (hd : dataWidth b f) :
    let S := resident (j:=j) F i X hN hb y
    let C := advance K p i hN hb dual U
    let A := S (woven j 1 f)
    let Z := S (woven j 1 (pulse j 1 dual y f))
    ‖A‖ = ‖f‖ ∧ ‖run C A - Z‖ ≤ tariff t (b*b) b ε * ‖f‖ ∧
      ‖run (dagger C) Z - A‖ ≤ tariff t (b*b) b ε * ‖f‖ := by
  intro S C A Z
  rw [reverse_distance,and_self]
  unfold A Z S C advance
  rw [h.resident_eq X hN hb hj,h.resident_eq X hN hb hj,slot_run,slot_run,← map_sub,← map_sub]
  simp only [LinearIsometry.norm_map]
  have he := (routine_action hu hN hj (square_pos hb) hb hy hf hd dual).1
  rw [Sparse.image_norm _ _ _ _ hf] at he
  exact ⟨Sparse.image_norm _ _ _ _ hf _,he⟩

variable {hg : ∃ r : ℕ, 2^p = 2^r} {L : ℕ} {M : ℝ} {d : Bool} {v : Choice}

attribute [local irreducible] ExteriorFlow.install ExteriorHaar.standardHamilton ExteriorFlow.phase ExteriorHaar.route ExteriorHaar.rawGroups
attribute [local irreducible] resident advance Model.run Sparse.opening SmallUniform.lowerFlat
theorem Focus.advance_prefix (h : Focus B i F) (X : Fin m → Bits (headBits t (b*b)+w))
    (hu : SwapAction U t (b*b) b ε) (hN : nativeWidth t (b*b) b ≤ w+1)
    (hb : 1+1 ≤ b) (hy : |y| ≤ 1) (hL : 0 < L) (hM : 0 ≤ M) (hMb : M ≤ b)
    {a : Fin (2^p)} {T : Data k l (2^p) 1 j} (ht : Clause a v.1 T)
    (z : Register (2^p) 1) {x : W k l (2^p) 1}
    (hx : (install k l 1 hg d v).bad (install_data v d) L b M x = 0)
    (G : List (Fin (2^p))) :
    let s := slice v.2.1 a z T
    let R := route k l (routing 1 hg d v)
    let Y := rawGroups k l 1 d v G y (R x)
    let Z := phase (standardHamilton k l 1 d v.1 v.2.1 a) (-y) Y
    let S := resident (j:=j) F i X hN hb y
    let C := advance K p i hN hb (v.1 && d) U
    ‖S (s Y)‖ = ‖s Y‖ ∧
      ‖run C (S (s Y)) - S (s Z)‖ ≤ tariff t (b*b) b ε * ‖s Y‖ ∧
      ‖run (dagger C) (S (s Z)) - S (s Y)‖ ≤ tariff t (b*b) b ε * ‖s Y‖ := by
  intro s R Y Z S C
  let f := extract (s Y)
  have hf : supported f := extract_supported _
  have he : woven j 1 f = s Y := extract_exact _
  have hz : s Z = woven j 1 (pulse j 1 (v.1 && d) y f) := slice_woven ht v.2.1 z d Y y f he.symm
  by_cases hh : s Y = 0
  · have hf₀ : f = 0 := by
      apply norm_eq_zero.mp
      rw [← woven_norm f hf,he,hh,norm_zero]
    rw [hh,hz,hf₀,map_zero,map_zero]
    have hs : S 0 = 0 := by simp [S,resident]
    simp [hs]
  obtain ⟨x',hx',hR⟩ := good_prefix hx G y
  have hY : Y = R x' := hR
  have hw := good_slice hL hM (by simpa using hMb : (↑(1:ℕ):ℝ) * M ≤ b) hb ht v.2.1 z hx'
  have hj : j ≤ b*b := by
    rw [← sq]
    exact hw.2 (fun h₀ => hh ((congrArg s hY).trans h₀))
  have hd : dataWidth b f := woven_dataWidth hw.1 (he.trans (congrArg s hY))
  rw [hz,← he,woven_norm f hf]
  exact h.advance_error X hu hN hb hj (v.1 && d) hy hf hd

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Boot
section

/-! Exact preparation and unpreparation of the compressed exterior
vacuum. The request fields initially contain all-zero binary strings.
The only nonzero bits are the two sets of directory sentinels. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open Model Model.Generation
open ExteriorHaar (initial)
open HaarLoops (States)
open PulseSparse (Requests codeQ)
open PulseSlot.Variable (Frame registerPair)
open PulseSlot.Variable.Physical.Masked (loaded total total_fast uniform_both)
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary
  (state_head blank_bits high_iff slot_side zero_slot)
open Control (flat place place_length)
open ExteriorDual
open OriginalAlphabet.GroupFlat (words)
open GridFlagAux (place_ket pack_turn)
open NandCompiler (ket zeros join)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters uniform_flat)
open PulseCompact (beside beside_length)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m p k l K D w : ℕ}

def emptyRequests (p K : ℕ) : Bool → Requests p K := fun _ _ => some 0

theorem empty_code (p K : ℕ) (q : Bool) :
    words (codeQ (emptyRequests p K q)) = fun _ => false := by
  funext i
  unfold words
  split
  · change (0:ℕ).testBit _ = false
    simp
  rfl

theorem empty_linear (m w : ℕ) :
    Sparse.linearize (fun _ : Fin m => zeros w) = zeros _ := by
  funext i
  obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [Sparse.linearize_read]
  rfl

def started (p K m w : ℕ) : Bits (Sparse.span m K p w) :=
  join (high (Directory.prefixSize K p) p m (Sparse.directoryBits m K p)) (zeros (m*w))

theorem empty_store (p K m w : ℕ) (q : Bool) :
    storeBits (make (emptyRequests p K) q (ground p) (groundRow p m).property)
      (fun _ => zeros w) = started p K m w := by
  let F := make (emptyRequests p K) q (ground p) (groundRow p m).property
  have hr : (PulseSparse.stored F).1 = fun _ => PulseSparse.blank p 1 := by
    have he : F.x = fun _ => 0 := rfl
    funext i
    simp [PulseSparse.stored,he,PulseSparse.support,PulseSparse.rows]
  rw [storeBits,empty_linear,started]
  apply congrArg (fun x => join x (zeros (m*w)))
  change page F = _
  funext i
  have hq : F.q = emptyRequests p K q := rfl
  apply Bool.eq_iff_iff.mpr
  erw [page,hq,empty_code,Directory.saved,hr,state_head,blank_bits,high_at,← high_iff]
  unfold Directory.size
  split_ifs <;> (try simp) <;> omega

theorem idle_initial (p K m w : ℕ) (c : Frame p 0 D k) (f : Frame p 0 D l)
    (x : States k l (2^p) 1) :
    idle (emptyRequests p K) (fun _ _ => zeros w) c f (m:=m) (initial x) =
      ShuffleLift.slot (flat (total D p 0) _)
        (join (started p K m w) (started p K m w)) (loaded D p 0 (registerPair c f x)) := by
  rw [idle,Finset.sum_eq_single_of_mem (groundRow p m) (Finset.mem_univ _)]
  · erw [initial_archive,if_pos rfl,both,empty_store] <;> rfl
  intro z _ hz
  rw [initial_archive,if_neg (Ne.symm hz)]
  simp [registerPair]

theorem page_min (m K p : ℕ) : 0 < Sparse.directoryBits m K p :=
  lt_of_lt_of_le (by decide : 0 < (3:ℕ)) (SmallUniform.flat_minimum _ _ _)

def pageBoot (m K p w : ℕ) : Circuit (Sparse.span m K p w) :=
  place (flat (Sparse.directoryBits m K p) (m*w))
    (stage (Directory.prefixSize K p) p m (page_min m K p))

theorem pageBoot_run (m K p w : ℕ) :
    run (pageBoot m K p w) (ket (zeros _)) = ket (started p K m w) := by
  have h : Directory.prefixSize K p + m*(p+1) ≤ Sparse.directoryBits m K p := by
    unfold Sparse.directoryBits Directory.room OriginalAlphabet.GroupFlat.width
      SmallUniform.flatWidth Directory.size
    omega
  have he := place_ket (flat (Sparse.directoryBits m K p) (m*w)) (zeros (m*w)) _ _ _
    (stage_run _ _ (page_min m K p) h)
  rw [← FlagFourier.join_zero (Sparse.directoryBits m K p) (m*w)]
  exact he

def boot (D p m K w : ℕ) : Circuit (viewWidth D p m K w) :=
  PulseCompact.beside (total D p 0) (PulseSlot.Variable.both (pageBoot m K p w) (pageBoot m K p w))

theorem boot_run (p K m w : ℕ) (c : Frame p 0 D k) (f : Frame p 0 D l)
    (x : States k l (2^p) 1) :
    let X := loaded D p 0 (registerPair c f x)
    let a := Sparse.span m K p w
    let y := Model.clean (total D p 0) (a+a) X
    let z := idle (emptyRequests p K) (fun _ _ => zeros w) c f (m:=m) (initial x)
    run (boot D p m K w) y = z ∧ run (dagger (boot D p m K w)) z = y := by
  intro X a y z
  have hr : run (PulseSlot.Variable.both (pageBoot m K p w) (pageBoot m K p w))
      (ket (zeros (a+a))) = ket (join (started p K m w) (started p K m w)) := by
    have hb := pageBoot_run m K p w
    have h₁ := place_ket (flat a a) (zeros a) _ _ _ hb
    have h₂ := place_ket (GridFlagAux.turn (flat a a)) (started p K m w) _ _ _ hb
    rw [pack_turn,pack_turn] at h₂
    rw [PulseSlot.Variable.both,run_append,← FlagFourier.join_zero]
    exact (congrArg (run _) h₁).trans h₂
  have he : run (boot D p m K w) y = z := by
    unfold y z
    rw [idle_initial]
    change run _ (Model.clean (total D p 0) (a+a) X) = _
    exact (congrArg (run (boot D p m K w)) (zero_slot X (a+a)).symm).trans (slot_side hr X)
  exact ⟨he,by rw [← he,run_dagger]; exact (run _).symm_apply_apply _⟩

theorem boot_cost (D p m K w : ℕ) : (boot D p m K w).length = 2*m := by
  erw [boot,PulseCompact.beside_length,PulseSlot.Variable.both,List.length_append,place_length,place_length,
    pageBoot,place_length,stage_length,two_mul] <;> erw [place_length,stage_length]

variable {M H P Y N : ℕ → ℕ}

theorem boot_uniform (hn : Fast N) (hp : Fast P) (hm : Fast M) (hh : Fast H) (hy : Fast Y) :
    let C := fun i => boot (N i) (P i) (M i) (H i) (Y i)
    Uniform parameters _ C ∧ Uniform parameters _ (fun i => dagger (C i)) := by
  have ht := Directory.room_fast hm hh hp (fast_const 1)
  have ha := fadd ht (fmul hm hy)
  have hu := stage_uniform (Directory.prefix_fast hh hp) hp hm ht (fun z => page_min _ _ _)
  have hv := uniform_flat hu (fun i => M i*Y i) ha
  have hc := OriginalAlphabet.RowMove.beside_uniform (total_fast hn hp (fast_const 0))
    (fadd ha ha) (uniform_both ha hv hv)
  exact ⟨hc,TMAdjoint.uniform_dagger hc⟩

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Enter
section

/-! The printed data rotation acts in the presence of both compressed
banks, including the adjoint. Its cost depends on the data capacity and
address size, not on the number of unoccupied modes. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 5900
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open Model Model.Generation
open ExteriorHaar (W route route_at unroute rawGroups)
open ExteriorFlow (Choice generator phase)
open PulseSparse (Requests)
open PulseSlot.Variable (Frame registerPair)
open PulseSlot.Variable.Physical.Masked (loaded total total_fast)
open PulseSlot.Variable.Physical.Masked.Link (lifted_fast)
open ExteriorTint.Masked (frame mount mount_run enter enter_action enter_bound
  mount_uniform enter_uniform)
open ShuffleLift (slot slot_run)
open Control (flat place place_length)
open ExteriorDual
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m p k l K n D w a : ℕ}

abbrev size (a D p m K w n : ℕ) := a + viewWidth D p m K w + n

def parked (n : ℕ) (z : Bits a) (R : Bool → Requests p K) (X : Bool → Fin m → Bits w)
    (c : Frame p 0 D k) (f : Frame p 0 D l) (x : W k l (2^p) 1) : Space (size a D p m K w n) :=
  frame n z (idle R X c f x)

def start (a D p m K w n : ℕ) (d : Bool) (v : Choice) : Circuit (size a D p m K w n) :=
  mount a n (place (flat (total D p 0) (Sparse.span m K p w + Sparse.span m K p w))
    (enter D p 0 d v))

def wrap (a D p m K w n : ℕ) (d : Bool) (v : Choice) (C : Circuit (size a D p m K w n)) :=
  start a D p m K w n d v ++ C ++ dagger (start a D p m K w n d v)

section
variable (R : Bool → Requests p K) (X : Bool → Fin m → Bits w)
    (c : Frame p 0 D k) (f : Frame p 0 D l)

theorem start_run (n : ℕ) (z : Bits a) (d : Bool) (v : Choice) (x : W k l (2^p) 1) :
    run (start a D p m K w n d v) (parked n z R X c f x) =
      input n z R X c f (route k l (ExteriorTint.basis p 0 d v) x) := by
  rw [start,parked,input,mount_run]
  apply congrArg (frame (b:=viewWidth D p m K w) n z)
  rw [idle,view,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [route_at]
  let e := flat (total D p 0) (Sparse.span m K p w + Sparse.span m K p w)
  exact (slot_run e (both R X i) (enter D p 0 d v)
    (loaded D p 0 (registerPair c f (x i.val)))).trans
    (congrArg (slot e (both R X i)) (enter_action d v c f (x i.val)))

theorem end_run (n : ℕ) (z : Bits a) (d : Bool) (v : Choice) (x : W k l (2^p) 1) :
    run (dagger (start a D p m K w n d v)) (input n z R X c f x) =
      parked n z R X c f (unroute k l (ExteriorTint.basis p 0 d v) x) := by
  have h := start_run R X c f n z d v (unroute k l (ExteriorTint.basis p 0 d v) x)
  rw [ExteriorHaar.route_unroute] at h
  rw [← h,run_dagger,LinearIsometryEquiv.symm_apply_apply]

theorem wrap_defect (z : Bits a) (d : Bool) (v : Choice) (C : Circuit (size a D p m K w n))
    (L : List (Fin (2^p))) (hL : L.Nodup) (hfull : ∀ i, i ∈ L) (t : ℝ)
    (x : W k l (2^p) 1) :
    let y := route k l (ExteriorTint.basis p 0 d v) x
    ‖run (wrap a D p m K w n d v C) (parked n z R X c f x) -
      parked n z R X c f (phase (generator k l (2^p) 1 d v) (-t) x)‖ =
    ‖run C (input n z R X c f y) -
      input n z R X c f (rawGroups k l 1 d v L t y)‖ := by
  intro y
  have he : unroute k l (ExteriorTint.basis p 0 d v) (rawGroups k l 1 d v L t y) =
      phase (generator k l (2^p) 1 d v) (-t) x := by
    rw [← ExteriorFlow.actual_generator k l 1 (g:=2^p) ⟨p,rfl⟩]
    exact ExteriorHaar.concrete_phase (g:=2^p) ⟨p,rfl⟩ d v L hL hfull t x
  have hb := end_run R X c f n z d v (rawGroups k l 1 d v L t y)
  rw [he] at hb
  rw [wrap,run_append,run_append,start_run,← hb,← map_sub,LinearIsometryEquiv.norm_map]

theorem wrap_reverse (z : Bits a) (d : Bool) (v : Choice) (C : Circuit (size a D p m K w n))
    (L : List (Fin (2^p))) (hL : L.Nodup) (hfull : ∀ i, i ∈ L) (t : ℝ)
    (x : W k l (2^p) 1) :
    let y := route k l (ExteriorTint.basis p 0 d v) x
    ‖run (dagger (wrap a D p m K w n d v C)) (parked n z R X c f x) -
      parked n z R X c f (phase (generator k l (2^p) 1 d v) (-t) x)‖ =
    ‖run (dagger C) (input n z R X c f y) -
      input n z R X c f (rawGroups k l 1 d v L t y)‖ := by
  have hr : run (dagger (wrap a D p m K w n d v C)) = run (wrap a D p m K w n d v (dagger C)) := by
    apply LinearIsometryEquiv.ext
    intro y
    rw [run_dagger,LinearIsometryEquiv.symm_apply_eq,wrap,wrap,run_append,run_append,
      run_append,run_append,run_dagger,run_dagger,LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.symm_apply_apply]
  rw [hr]
  exact wrap_defect R X c f z d v (dagger C) L hL hfull t x

end

theorem start_bound (a D p m K w n : ℕ) (d : Bool) (v : Choice) :
    (start a D p m K w n d v).length ≤ D*(p+41) := by
  erw [start,mount,place_length,place_length,place_length]
  exact enter_bound _ _ _ _ _

theorem wrap_bound (a D p m K w n : ℕ) (d : Bool) (v : Choice) (C : Circuit (size a D p m K w n)) :
    (wrap a D p m K w n d v C).length ≤ C.length + 2*D*(p+41) := by
  have hs := start_bound a D p m K w n d v
  rw [wrap,List.length_append,List.length_append,dagger_cost,mul_assoc]
  omega

open DigitalPulse.Edge
variable {N P M H Y U T : ℕ → ℕ} {B : ℕ → Bool} {V : ℕ → Choice}

theorem banks_fast (hm : Fast M) (hh : Fast H) (hp : Fast P) (hy : Fast Y) :
    Fast (fun z => Sparse.span (M z) (H z) (P z) (Y z) + Sparse.span (M z) (H z) (P z) (Y z)) := by
  have h := fadd (Directory.room_fast hm hh hp (fast_const 1)) (fmul hm hy)
  exact fadd h h

theorem start_uniform (ht : Fast T) (hn : ∀ z, 0 < N z) (hN : Fast N)
    (hp : Fast P) (hm : Fast M) (hh : Fast H) (hy : Fast Y) (hb : Fast U)
    (hd : Fast B) (hc : Fast (fun z => (V z).1))
    (ha : Fast (fun z => (V z).2.1)) (hu : Fast (fun z => (V z).2.2.val)) :
    Uniform parameters (fun z => size (T z) (N z) (P z) (M z) (H z) (Y z) (U z))
      (fun z => start (T z) (N z) (P z) (M z) (H z) (Y z) (U z) (B z) (V z)) := by
  have h := total_fast hN hp (fast_const 0)
  have h' := banks_fast hm hh hp hy
  exact mount_uniform ht (fadd h h') hb
    (lifted_fast h h' (enter_uniform (V:=V) hn hN hp (fast_const 0) hd hc ha hu))

theorem wrap_uniform (ht : Fast T) (hn : ∀ z, 0 < N z) (hN : Fast N)
    (hp : Fast P) (hm : Fast M) (hh : Fast H) (hy : Fast Y) (hb : Fast U)
    (hd : Fast B) (hc : Fast (fun z => (V z).1))
    (ha : Fast (fun z => (V z).2.1)) (hu : Fast (fun z => (V z).2.2.val))
    {C : ∀ z, Circuit (size (T z) (N z) (P z) (M z) (H z) (Y z) (U z))}
    (hC : Uniform parameters _ C) :
    let R := fun z => wrap (T z) (N z) (P z) (M z) (H z) (Y z) (U z) (B z) (V z) (C z)
    Uniform parameters _ R ∧ Uniform parameters _ (fun z => dagger (R z)) := by
  have hs := start_uniform (V:=V) ht hn hN hp hm hh hy hb hd hc ha hu
  have hf := TMAdjoint.uniform_append (TMAdjoint.uniform_append hs hC) (TMAdjoint.uniform_dagger hs)
  exact ⟨hf,TMAdjoint.uniform_dagger hf⟩

end FourierSchur.ExteriorJoin.Indexed

end
end
