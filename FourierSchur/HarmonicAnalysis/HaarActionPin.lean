import FourierSchur.HarmonicAnalysis.HaarPolyWeight
import FourierSchur.HarmonicAnalysis.HaarDesign
import FourierSchur.HarmonicAnalysis.Oscillator

-- Haar Action Pin
section

/-! # Pinching on the complete space of evaluated columns

The same table is used on the two sides of an arbitrary endomorphism.
No regularity or matrix representation of that endomorphism is needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.HaarAction
open HaarLoops HaarFlow Finset
open scoped Classical
variable {g r k l n : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem signs_entry (σ : Signs g) (i j : Alphabet g r) :
    (Numerical.signs σ r).matrix i j = if i = j then sign σ i.2.1 else 0 := by
  rcases i with ⟨i,x,p⟩
  rcases j with ⟨j,y,q⟩
  by_cases hi : i = j <;> by_cases hx : x = y <;> by_cases hp : p = q <;>
    simp [Numerical.signs,Numerical.matrix,Matrix.diagonal_apply,Matrix.one_apply,hi,hx,hp]

theorem projection_entry (a : Fin g) (i j : Alphabet g r) :
    (projection r a).matrix i j = if i = j ∧ i.2.1 = a then 1 else 0 := by
  rcases i with ⟨i,x,p⟩
  rcases j with ⟨j,y,q⟩
  by_cases hi : i = j <;> by_cases hx : x = y <;> by_cases hp : p = q <;>
    simp [projection,Numerical.matrix,Matrix.diagonal_apply,Matrix.one_apply,hi,hx,hp]

theorem num_signs (σ : Signs g) :
    num W (Numerical.signs σ r) = ∑ a, sign σ a • num W (projection r a) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.sum_apply]
  simp only [num,Matrix.of_apply,Matrix.smul_apply,signs_entry,projection_entry]
  by_cases hi : i = j
  · rw [sum_eq_single_of_mem i.2.1 (mem_univ _)]
    · simp [hi]
    · intro a _ ha
      simp [Ne.symm ha]
  · simp [hi]

theorem pinch_signs {R : Type*} [Ring R] [Algebra ℂ R] (P : Fin g → R) (Y : R) :
    ∑ a, P a * (Y * P a) = (Fintype.card (Signs g):ℂ)⁻¹ •
      ∑ σ : Signs g, (∑ a, sign σ a • P a) * Y * (∑ b, sign σ b • P b) := by
  have h (σ : Signs g) :
      (∑ a, sign σ a • P a) * Y * (∑ b, sign σ b • P b) =
        ∑ a, ∑ b, (sign σ a * sign σ b) • (P a * (Y * P b)) := by
    rw [mul_assoc,sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum,mul_sum]
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
    exact sum_congr rfl fun b _ => by rw [mul_comm (sign σ b)]
  simp only [h]
  symm
  rw [sum_comm,smul_sum]
  apply sum_congr rfl
  intro a _
  rw [sum_comm,smul_sum,sum_eq_single_of_mem a (mem_univ _)]
  · rw [← sum_smul,sign_identity,if_pos rfl,inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero)]
  · intro b _ hb
    rw [← sum_smul,sign_identity,if_neg (Ne.symm hb),zero_smul,smul_zero]

theorem pinch_mean (incl : Register k l g r →ₗᵢ[ℂ] W) (dual : Bool)
    (D : Haar.Design (g*r)) (ψ : States k l g r) (Y : Module.End ℂ (Space g r D.n W)) :
    let N := numerical incl dual D ψ
    N.pinch Y = (Fintype.card (Signs g):ℂ)⁻¹ •
      ∑ σ : Signs g, N.act (Numerical.signs σ r) * Y * N.act (Numerical.signs σ r) := by
  simp only [NumericalAction.pinch,numerical_act,num_signs,map_sum,map_smul]
  exact pinch_signs (fun a => act D.n (num W (projection r a))) Y

end FourierSchur.HaarAction

end
end

-- Haar Dynamics Mask
section

/-! # Equation (H.3). Group pinching under a common conjugation -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse

variable {g r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Column (g r : ℕ) (E : Type) [NormedAddCommGroup E] := Multi (Alphabet g r) E

def num (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (N : Numerical g r) : Module.End ℂ (Column g r E) := act (HaarAction.num E N)

def pinch (T : Module.End ℂ (Column g r E)) : Module.End ℂ (Column g r E) :=
  ∑ a : Fin g, num E (HaarFlow.projection r a) * (T * num E (HaarFlow.projection r a))

variable (k l : ℕ)

def numPacket (N : Numerical g r) : Packet k l g r :=
  Matrix.of fun i j => N.matrix i j • 1

def pinPacket (M : Packet k l g r) : Packet k l g r :=
  ∑ a : Fin g, numPacket k l (HaarFlow.projection r a) *
    (M * numPacket k l (HaarFlow.projection r a))

theorem down_num (N : Numerical g r) :
    down (family k l g r) (numPacket k l N) = N.lift k l := by
  apply Matrix.ext
  intro i j
  rfl

attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
set_option synthInstance.maxHeartbeats 135000

theorem run_num (N : Numerical g r) :
    run (family k l g r) (numPacket k l N) = num (family k l g r).V N := by
  change act (up (family k l g r) (numPacket k l N)) = _
  unfold num
  congr 1
  apply Matrix.ext
  intro i j
  rw [up_apply,numPacket,Matrix.of_apply,map_smul,map_one]
  rfl

theorem down_pin (M : Packet k l g r) :
    down (family k l g r) (pinPacket k l M) = pinchForm (down (family k l g r) M) := by
  rw [pinPacket,map_sum,pinch_projection]
  simp only [map_mul,down_num,HaarFlow.projection_lift,mul_assoc]

theorem run_pin (M : Packet k l g r) :
    run (family k l g r) (pinPacket k l M) = pinch (run (family k l g r) M) := by
  simp only [pinPacket,pinch,map_sum,map_mul,run_num]

variable [NormedSpace ℝ E] {A : Module.End ℂ E} (G : Flow A)

theorem evolve_num (N : Numerical g r) (t : ℝ) :
    evolve (amplify (Alphabet g r) G) (num E N) t = num E N := by
  rw [num,evolve_act]
  congr 1
  apply Matrix.ext
  intro i j
  apply LinearMap.ext
  intro x
  simp only [Matrix.of_apply,evolve_apply,HaarAction.num,LinearMap.smul_apply,
    Module.End.one_apply,map_smul,cancel]

theorem evolve_mul (M N : Module.End ℂ E) (t : ℝ) :
    evolve G (M * N) t = evolve G M t * evolve G N t := by
  ext x
  simp only [Module.End.mul_apply,evolve_apply]
  rw [← G.add,add_neg_cancel,G.zero]

theorem evolve_smul (z : ℂ) (M : Module.End ℂ E) (t : ℝ) :
    evolve G (z • M) t = z • evolve G M t := by
  rw [evolve,evolve,mul_smul_comm,smul_mul_assoc]

theorem evolve_sum {ι : Type} [Fintype ι] (M : ι → Module.End ℂ E) (t : ℝ) :
    evolve G (∑ i, M i) t = ∑ i, evolve G (M i) t := by
  simp only [evolve,Finset.mul_sum,Finset.sum_mul]

theorem evolve_pin (M : Module.End ℂ (Column g r E)) (t : ℝ) :
    evolve (amplify (Alphabet g r) G) (pinch M) t =
      pinch (evolve (amplify (Alphabet g r) G) M t) := by
  simp only [pinch,evolve_sum,evolve_mul,evolve_num]

end FourierSchur.HaarDynamics

end
end

-- Haar Flow Conjugate
section

/-! # Conjugation by the two exponentials in (H.3) -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarFlow
open HaarLoops FockUnitary Finset
open scoped Classical
variable {g r k l m : ℕ} {dual : Bool} {R t : ℝ}
  {P Q T : Poly dual k l g r}

namespace Poly

abbrev conjugate (P Q T : Poly dual k l g r) (m : ℕ) (t : ℝ) :=
  (P.series m t).times (T.times (Q.series m t))

theorem conjugate_order (hp : P.Order 1 0) (hq : Q.Order 1 0) (hT : T.Order 1 1) :
    (conjugate P Q T m t).Order 1 1 :=
  (hp.series m t).times (hT.times (hq.series m t))

theorem conjugate_mass (P Q T : Poly dual k l g r) (m : ℕ) (hR : 0 ≤ R) (ht : 0 ≤ t) :
    (conjugate P Q T m t).mass R ≤ T.mass R * Real.exp (t * (P.mass R + Q.mass R)) := by
  rw [conjugate,mass_times,mass_times,mul_add,Real.exp_add,mul_left_comm (T.mass R)]
  exact mul_le_mul (P.mass_series m hR ht)
    (mul_le_mul_of_nonneg_left (Q.mass_series m hR ht) (T.mass_nonneg R hR))
    (mul_nonneg (T.mass_nonneg R hR) ((Q.series m t).mass_nonneg R hR)) (Real.exp_pos _).le

end Poly

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] {A B C : Module.End ℂ E}
    {L : Form k l g r →ₗ[ℂ] E} {M δA δB δC : ℝ}

abbrev conjugateAct (U : Flow A) (V : Flow B) (C : Module.End ℂ E) (t : ℝ) : Module.End ℂ E :=
  (U.U t).toLinearEquiv.toLinearMap * (C * (V.U t).toLinearEquiv.toLinearMap)

def cost (g : ℕ) (v M t δ : ℝ) :=
  let e := Real.exp (t * (2*v))
  1 * (M * (t * e * (2*δ)) + e * δ) + g*v * e * (t * e * (2*δ))

variable {v δ s : ℝ}

theorem cost_nonneg (g : ℕ) (hv : 0 ≤ v) (hM : 0 ≤ M) (ht : 0 ≤ t) (hd : 0 ≤ δ) :
    0 ≤ cost g v M t δ := by unfold cost; dsimp; positivity

theorem Defect.conjugate (U : Flow A) (V : Flow B)
    (hp : P.Order 1 0) (hq : Q.Order 1 0)
    (hA : Defect L m R P A (2*δ)) (hB : Defect L m R Q B (2*δ))
    (hC : Defect L m R T C δ) (hb : Bounded M C)
    (hP : P.mass R ≤ 2*v) (hQ : Q.mass R ≤ 2*v) (hT : T.mass R ≤ g*v)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hv : 0 ≤ v) (hd : 0 ≤ δ) (hs : s ∈ Set.Icc 0 t) :
    Defect L m R (Poly.conjugate P Q T m s) (conjugateAct U V C s) (cost g v M t δ) := by
  have hd' : 0 ≤ 2*δ := by positivity
  have hp' := hA.series U hp hR hd' hs.1
  have hq' := hB.series V hq hR hd' hs.1
  refine (hp'.mul (hC.mul hq' hb hM) (flow_bound U s) zero_le_one).mono hR ?_
  rw [Poly.mass_times]
  have hs₀ := hs.1
  have hst := hs.2
  have ht := hs₀.trans hst
  have hE : (Q.series m s).mass R ≤ Real.exp (t * (2*v)) := by
    apply (Q.mass_series m hR hs₀).trans
    exact Real.exp_le_exp.mpr (mul_le_mul hst hQ (Q.mass_nonneg R hR) ht)
  have hsr := (Q.series m s).mass_nonneg R hR
  have hq₀ := Q.mass_nonneg R hR
  have hp₀ := P.mass_nonneg R hR
  have hc₀ := T.mass_nonneg R hR
  dsimp [cost]
  gcongr

end FourierSchur.HaarFlow

end
end

-- Haar Dynamics Field
section

/-! # Equation (H.3). The field change in the physical basis -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse
attribute [local instance 9000] space_complete

variable {g r : ℕ} (k l : ℕ) (p : Pulse g r)

def xPacket (k l g r : ℕ) (q b a : Bool) : Packet k l g r :=
  Matrix.of fun i j => (fieldForm_ready k l g r q b a i j).op

def field (k l g r : ℕ) (q b a : Bool) := up (family k l g r) (xPacket k l g r q b a)

theorem down_x (k l g r : ℕ) (q b a : Bool) :
    down (family k l g r) (xPacket k l g r q b a) = fieldForm k l g r q b a := by
  apply Matrix.ext
  intro i j
  rfl

theorem x_commutes (q b a : Bool) (hx : p.momentum = q ∨ a ≠ p.array) :
    xPacket k l g r q b a * hPacket k l p = hPacket k l p * xPacket k l g r q b a := by
  apply sub_eq_zero.mp
  apply down_injective (family k l g r)
  rw [response,down_x,HaarExpand.field_stationary k l p q b a hx,smul_zero,map_zero]

end FourierSchur.HaarDynamics

end
end

-- Haar Flow Integral
section

/-! # Termwise integration of the pinched conjugation, Appendix H.3

Only scalar monomials have to be integrated. No completeness of the
invariant domain is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.HaarFlow
open HaarLoops FockUnitary Finset
open scoped Classical
variable {g r k l m : ℕ} {dual : Bool} {R t : ℝ}
  {P Q T : Poly dual k l g r}

def primitive (t : ℝ) (n : ℕ) := t^(n+1) / ((n+1:ℕ):ℝ)

theorem primitive_deriv (t : ℝ) (n : ℕ) :
    HasDerivAt (fun s => primitive s n) (t^n) t := by
  have h := ((hasDerivAt_id' t).pow (n+1)).div_const ((n+1:ℕ):ℝ)
  simpa only [Nat.add_sub_cancel,mul_one,mul_div_cancel_left₀ _ (show ((n+1:ℕ):ℝ) ≠ 0 by positivity)]
    using! h

theorem primitive_norm (ht : 0 ≤ t) (n : ℕ) :
    ‖(primitive t n : ℂ)‖ ≤ t * ‖((t^n : ℝ):ℂ)‖ := by
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ht _),
    abs_of_nonneg (show 0 ≤ primitive t n by unfold primitive; positivity)]
  rw [primitive,pow_succ']
  exact div_le_self (by positivity) (by simp)

namespace Poly

abbrev reweight (P : Poly dual k l g r) (f : P.I → ℝ) :=
  {P with c := fun i => (f i:ℂ) * P.c i}

variable (hp : P.Order 1 0) (hq : Q.Order 1 0) (hT : T.Order 1 1)

abbrev diagSeries (m : ℕ) (t : ℝ) :=
  (conjugate P Q T m t).pin (conjugate_order hp hq hT)

abbrev powerIndex (m : ℕ) (i : (diagSeries hp hq hT m 1).I) : ℕ :=
  i.1.1.val + i.2.2.1.val

abbrev integral (m : ℕ) (t : ℝ) :=
  (diagSeries hp hq hT m 1).reweight (fun i => primitive t (powerIndex hp hq hT m i))

theorem integral_order : (integral hp hq hT m t).Order 1 0 :=
  (conjugate_order hp hq hT).pin

theorem reweight_diag (m : ℕ) (t : ℝ) :
    (diagSeries hp hq hT m 1).reweight (fun i => t ^ powerIndex hp hq hT m i) =
      diagSeries hp hq hT m t := by
  unfold reweight
  congr 1
  funext i
  simp only [powerIndex,times,series,collect,scale,coeff,
    one_pow,pow_add,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one]
  ring

theorem mass_integral (hR : 0 ≤ R) (ht : 0 ≤ t) :
    (integral hp hq hT m t).mass R ≤ t * (diagSeries hp hq hT m t).mass R := by
  rw [← reweight_diag hp hq hT m t]
  simp only [mass,Formula.mass,integral,reweight,mul_sum,norm_mul]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc t,← mul_assoc t]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (primitive_norm ht _) (by positivity))
    (by unfold Formula.weight; positivity)

theorem initial_integral (S : Poly dual k l g r) :
    ((integral hp hq hT m 0).times S).value m = 0 := by
  simp [value,integral,reweight,primitive,times]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E]

theorem reweight_deriv (L : Form k l g r →ₗ[ℂ] E) (P S : Poly dual k l g r)
    (n : P.I → ℕ) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s => L (((P.reweight (fun i => primitive s (n i))).times S).value m))
      (L (((P.reweight (fun i => t ^ n i)).times S).value m)) t := by
  simp only [value,reweight,times,map_sum]
  refine HasDerivAt.fun_sum (u:=univ) (A:=fun (x : P.I × S.I) (s : ℝ) =>
      L (if ((P.term x.1).times (S.term x.2)).degree ≤ m then
        ((primitive s (n x.1):ℂ) * P.c x.1 * S.c x.2) • ((P.term x.1).times (S.term x.2)).M
        else 0)) ?_
  intro i _
  by_cases hi : ((P.term i.1).times (S.term i.2)).degree ≤ m
  · simp only [if_pos hi,mul_assoc,mul_smul,map_smul]
    simp only [real_smul]
    exact (primitive_deriv _ _).smul_const _
  · simp only [if_neg hi,map_zero]
    exact hasDerivAt_const _ _

theorem integral_deriv (L : Form k l g r →ₗ[ℂ] E) (S : Poly dual k l g r)
    (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s => L (((integral hp hq hT m s).times S).value m))
      (L (((diagSeries hp hq hT m t).times S).value m)) t := by
  rw [← reweight_diag hp hq hT m t]
  exact reweight_deriv L _ S _ m t

end Poly

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] {A B C : Module.End ℂ E}
    {L : Form k l g r →ₗ[ℂ] E} {δ : ℝ}

theorem Defect.integral (N : NumericalAction L) (U : Flow A) (V : Flow B)
    (hp : P.Order 1 0) (hq : Q.Order 1 0) (hT : T.Order 1 1)
    (h : ∀ s ∈ Set.Icc 0 t,
      Defect L m R (Poly.conjugate P Q T m s) (conjugateAct U V C s) δ)
    (X : ℝ → Module.End ℂ E) (h₀ : X 0 = 0)
    (hX : ∀ x s, HasDerivAt (fun v => X v x) (N.pinch (conjugateAct U V C s) x) s)
    (ht : 0 ≤ t) :
    Defect L m R (Poly.integral hp hq hT m t) (X t) (t * (g * δ)) := by
  intro S
  let F (s : ℝ) := X s (L (S.value m)) - L (((Poly.integral hp hq hT m s).times S).value m)
  let G (s : ℝ) := N.pinch (conjugateAct U V C s) (L (S.value m)) -
    L (((Poly.diagSeries hp hq hT m s).times S).value m)
  have hd (s : ℝ) : HasDerivAt F (G s) s :=
    (hX _ s).sub (Poly.integral_deriv hp hq hT L S m s)
  have hg (s : ℝ) (hs : s ∈ Set.Ico 0 t) : ‖G s‖ ≤ g * δ * S.mass R :=
    N.pin (h s ⟨hs.1,hs.2.le⟩) (Poly.conjugate_order hp hq hT) S
  have hb := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (hd s).hasDerivWithinAt) hg t (Set.right_mem_Icc.mpr ht)
  have hz : F 0 = 0 := by simp [F,h₀,Poly.initial_integral]
  rw [hz,sub_zero,sub_zero] at hb
  exact hb.trans_eq (by ring)

end FourierSchur.HaarFlow

end
end

-- Haar Trajectory Base
section

/-! Physical Heisenberg transport on the common invariant domain.
The lifted scalar flow and the auxiliary matrix flow induce precisely
the same conjugation on the rotated data operator. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 175000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {g r : ℕ} (k l : ℕ) (p : Pulse g r)

abbrev scalarFlow := amplify (Alphabet g r) (p.groupH k l)
abbrev packetAct (k l g r : ℕ) := run (family k l g r) (I:=Alphabet g r)

theorem act_h : packetAct k l g r (hPacket k l p) =
    diag (Alphabet g r) (p.physicalH k l) :=
  run_scalar _ _

theorem act_z : packetAct k l g r (zPacket k l p) = p.physicalZ k l := by
  rfl

theorem packet_post (M : Packet k l g r) :
    Post (scalarFlow k l p) (packetAct k l g r M) := by
  apply post_act
  exact fun i j => p.groupH_post k l (M i j)

end FourierSchur.HaarDynamics

end
end

-- Haar Flow Mask
section

/-! # Numerical blocks in the quadrature update (H.3) -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.HaarFlow
open HaarLoops FockUnitary Finset
open scoped Classical
variable {g r k l m d u : ℕ} {dual : Bool} {R t : ℝ} {P Q T : Poly dual k l g r}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {L : Form k l g r →ₗ[ℂ] E} {δ : ℝ}

namespace Poly

abbrev mask (P : Poly dual k l g r) (z : ℂ) (a b : Numerical g r) :=
  ((numerical dual k l a).times (P.times (numerical dual k l b))).scale z

theorem Order.mask (hp : P.Order d u) (z : ℂ) (a b : Numerical g r) :
    (P.mask z a b).Order d u := by
  simpa only [zero_add,add_zero] using
    ((numerical_order a).times (hp.times (numerical_order b))).scale z

theorem mass_mask (P : Poly dual k l g r) (a b : Numerical g r) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hR : 0 ≤ R) : (P.mask z a b).mass R ≤ P.mass R := by
  rw [mask,mass_scale,mass_times,mass_times,numerical_mass,numerical_mass,one_mul,mul_one]
  exact mul_le_of_le_one_left (P.mass_nonneg _ hR) hz

theorem value_mask (P S : Poly dual k l g r) (z : ℂ) (a b : Numerical g r) :
    L (((P.mask z a b).times S).value m) =
    (z • (L.comp (LinearMap.mulLeft ℂ (a.lift k l))))
      ((P.times ((numerical dual k l b).times S)).value m) := by
  rw [mask,value_times_scale,value_assoc,value_left_numerical,value_assoc,map_smul]
  rfl

theorem value_mask_initial (hp : P.Order 1 0) (hq : Q.Order 1 0) (hT : T.Order 1 1)
    (S : Poly dual k l g r) (z : ℂ) (a b : Numerical g r) :
    L ((((integral hp hq hT m 0).mask z a b).times S).value m) = 0 := by
  rw [value_mask,initial_integral,map_zero]

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem mask_deriv (hp : P.Order 1 0) (hq : Q.Order 1 0) (hT : T.Order 1 1)
    (S : Poly dual k l g r) (z : ℂ) (a b : Numerical g r) :
    HasDerivAt (fun s => L ((((integral hp hq hT m s).mask z a b).times S).value m))
      (L ((((diagSeries hp hq hT m t).mask z a b).times S).value m)) t := by
  simp only [value_mask]
  exact integral_deriv hp hq hT _ _ m t

end Poly

namespace NumericalAction
variable (N : NumericalAction L)

abbrev mask (X : Module.End ℂ E) (z : ℂ) (a b : Numerical g r) :=
  z • (N.act a * (X * N.act b))

theorem apply_mask {C : Module.End ℂ E} (h : Defect L m R P C δ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (a b : Numerical g r) (hR : 0 ≤ R) (hd : 0 ≤ δ) :
    Defect L m R (P.mask z a b) (N.mask C z a b) δ :=
  ((N.left (N.right h b) a).scale z).mono hR (mul_le_of_le_one_left hd hz)

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {A B C : Module.End ℂ E}

theorem integral_mask (U : Flow A) (V : Flow B)
    (hp : P.Order 1 0) (hq : Q.Order 1 0) (hT : T.Order 1 1)
    (h : ∀ s ∈ Set.Icc 0 t,
      Defect L m R (Poly.conjugate P Q T m s) (conjugateAct U V C s) δ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (a b : Numerical g r)
    (X : ℝ → Module.End ℂ E)
    (hX : ∀ x s, HasDerivAt (fun v => X v x)
      (N.mask (N.pinch (conjugateAct U V C s)) z a b x) s)
    (ht : 0 ≤ t) (hR : 0 ≤ R) (hd : 0 ≤ δ) :
    Defect L m R ((Poly.integral hp hq hT m t).mask z a b) (X t - X 0) (t * (g * δ)) := by
  intro S
  let F (s : ℝ) := X s (L (S.value m)) -
    L ((((Poly.integral hp hq hT m s).mask z a b).times S).value m)
  let G (s : ℝ) := N.mask (N.pinch (conjugateAct U V C s)) z a b (L (S.value m)) -
    L ((((Poly.diagSeries hp hq hT m s).mask z a b).times S).value m)
  have hg (s : ℝ) (hs : s ∈ Set.Ico 0 t) : ‖G s‖ ≤ g * δ * S.mass R :=
    N.apply_mask (N.pin (h s ⟨hs.1,hs.2.le⟩) (Poly.conjugate_order hp hq hT))
      hz a b hR (by positivity) S
  have hf (s : ℝ) : HasDerivAt F (G s) s :=
    (hX _ s).sub (Poly.mask_deriv hp hq hT S z a b)
  have hb := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (hf s).hasDerivWithinAt) hg t (Set.right_mem_Icc.mpr ht)
  have hz' : F 0 = X 0 (L (S.value m)) := by unfold F; rw [Poly.value_mask_initial,sub_zero]
  rw [hz',sub_zero] at hb
  rw [LinearMap.sub_apply,sub_right_comm]
  exact hb.trans_eq (by ring)

end NumericalAction
end FourierSchur.HaarFlow

end
end

-- Haar Trajectory
section

/-! Transporting the rotated data by the auxiliary matrix flow. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 195000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {g r : ℕ} (k l : ℕ) (p : Pulse g r)

theorem commuting : p.physicalZ k l * diag (Alphabet g r) (p.physicalH k l) =
    diag (Alphabet g r) (p.physicalH k l) * p.physicalZ k l := by
  have h := congrArg (packetAct k l g r) (z_commutes k l p)
  simp only [map_mul,act_z,act_h] at h
  exact h

theorem transport_data (t : ℝ) :
    evolve (scalarFlow k l p) (packetAct k l g r (tPacket k l p)) t =
    evolve (p.groupZ k l) (packetAct k l g r (tPacket k l p)) t := by
  have hp := packet_post k l p (zPacket k l p)
  rw [act_z] at hp
  refine transport (scalarFlow k l p) (p.groupZ k l) hp (commuting k l p) _
    (data_continuous k l p) ?_ t
  have h := congrArg (packetAct k l g r) (t_commutes k l p)
  simp only [map_mul,map_sub,act_z,act_h] at h
  exact h

theorem stationary (q b a : Bool) (hx : p.momentum = q ∨ a ≠ p.array) (t : ℝ) :
    evolve (scalarFlow k l p) (packetAct k l g r (xPacket k l g r q b a)) t =
      packetAct k l g r (xPacket k l g r q b a) := by
  apply fixed _ _ (packet_post k l p _)
  have h := congrArg (packetAct k l g r) (x_commutes k l p q b a hx)
  simp only [map_mul,act_h] at h
  exact h

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Change
section

/-! Positions and data matrices under the numerical basis change. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 165000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {g r : ℕ} (k l : ℕ) (p : Pulse g r)

def dPacket (k l g r : ℕ) (dual w : Bool) : Packet k l g r :=
  Matrix.of fun i j => (dataForm_ready k l g r dual w i j).op

theorem down_d (k l g r : ℕ) (dual w : Bool) :
    down (family k l g r) (dPacket k l g r dual w) = dataForm k l g r dual w := by
  apply Matrix.ext
  intro i j
  rfl

theorem inverse_change : HaarExpand.V k l p * HaarExpand.U k l p = 1 := by
  apply Matrix.ext
  intro i j
  have ha : star p.change.val * p.change.val = 1 := p.change.property.1
  have he := congrArg (fun M : Haar.Mat (2*(g*r)) => M (HaarExpand.alphabet g r i) (HaarExpand.alphabet g r j)) ha
  change (star p.change.val * p.change.val) _ _ = (1 : Haar.Mat (2*(g*r))) _ _ at he
  rw [Matrix.mul_apply,← (HaarExpand.alphabet g r).sum_comp,Matrix.one_apply] at he
  simp only [(HaarExpand.alphabet g r).injective.eq_iff] at he
  simp only [Matrix.star_apply,HaarExpand.alphabet_apply] at he
  simp only [Matrix.mul_apply,HaarExpand.V,HaarExpand.U,Matrix.of_apply,smul_mul_assoc,
    one_mul,smul_smul,← Finset.sum_smul]
  rw [he,Matrix.one_apply]
  by_cases h : i = j <;> simp [h]

theorem undo_change :
    HaarExpand.V k l p * HaarExpand.T' k l p * HaarExpand.U k l p =
      dataForm k l g r p.dual p.which := by
  rw [HaarExpand.T'_eq,← Matrix.mul_assoc,← Matrix.mul_assoc,inverse_change,
    Matrix.one_mul,Matrix.mul_assoc,inverse_change,Matrix.mul_one]

theorem data_change {dual : Bool} (hp : HaarExpand.Allowed dual p) :
    ∃ a b : Numerical g r,
      tPacket k l p = numPacket k l a * dPacket k l g r dual p.which * numPacket k l b ∧
      dPacket k l g r dual p.which = numPacket k l b * tPacket k l p * numPacket k l a := by
  obtain ⟨N,hn⟩ := hp.numerical
  have he : HaarExpand.U k l p = N.lift k l := by
    apply Matrix.ext
    intro i j
    simp only [HaarExpand.U,Numerical.lift,Matrix.of_apply,hn]
  have hf : HaarExpand.V k l p = N.dagger.lift k l := by
    apply Matrix.ext
    intro i j
    simp only [HaarExpand.V,Numerical.lift,Matrix.of_apply,hn,Numerical.dagger_matrix,
      Matrix.conjTranspose_apply]
  refine ⟨N,N.dagger,?_,?_⟩ <;> apply down_injective (family k l g r) <;>
    simp only [map_mul,down_t,down_num,down_d,← he,← hf,← hp.common]
  · exact HaarExpand.T'_eq k l p
  · exact (undo_change k l p).symm

end FourierSchur.HaarDynamics

end
end

-- Haar Flow Propagation
section

/-! # Quantitative one-pulse estimates in Appendix H.3 -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.HaarFlow
open HaarLoops FockUnitary Finset
open scoped Classical
variable {g r k l m u : ℕ} {dual : Bool} {R v t δ M : ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {L : Form k l g r →ₗ[ℂ] E} {A B C : Module.End ℂ E}

def growth (v t : ℝ) := (1+t) * v * Real.exp (4*t*v)

def factor (g : ℕ) (M : ℝ) := 1 + g * (4*M + 2 + 8*g)

theorem cost_le (g : ℕ) (hM : 0 ≤ M) (hv : 0 ≤ v) (ht : 0 ≤ t) (hd : 0 ≤ δ)
    (hs : t * (1 + 4*v) ≤ 1/2) :
    cost g v M t δ ≤ (4*M + 2 + 8*g) * δ := by
  have ht₁ : t ≤ 1 := by nlinarith
  have ht₂ : t * v ≤ 1 := by nlinarith
  have he : Real.exp (t * (2*v)) ≤ 2 :=
    (Real.exp_le_exp.mpr (by nlinarith : t * (2*v) ≤ 1/2)).trans
      ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))

  let e := Real.exp (t * (2*v))
  calc
    cost g v M t δ = M * (t*e*2)*δ + e*δ + g*(t*v)*e*e*2*δ := by
      dsimp [cost,e]
      ring
    _ ≤ M * (1*2*2)*δ + 2*δ + g*1*2*2*2*δ := by
      have he' : e ≤ 2 := he
      have he₀ : 0 ≤ e := (Real.exp_pos _).le
      gcongr
    _ = _ := by ring

theorem cost_iterations [NeZero g] (hM : 0 ≤ M) (hv : 0 ≤ v)
    (ht : 0 ≤ t) (hd : 0 ≤ δ) (hs : t * (1 + 4*v) ≤ 1/2) :
    cost g v M t δ ≤ factor g M * δ ∧
    δ + t * (g * cost g v M t δ) ≤ factor g M * δ := by
  have hg : (1:ℝ) ≤ g := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne g))
  have hc := cost_le g hM hv ht hd hs
  have hc₀ := cost_nonneg g hv hM ht hd
  have ht₁ : t ≤ 1 := by nlinarith
  rw [factor,add_mul,one_mul,mul_assoc]
  constructor
  · exact (hc.trans (le_mul_of_one_le_left (by positivity) hg)).trans
      (le_add_of_nonneg_left hd)
  · exact add_le_add le_rfl ((mul_le_of_le_one_left (by positivity) ht₁).trans
      (mul_le_mul_of_nonneg_left hc (by positivity)))

theorem growth_lower (hv : 0 ≤ v) (ht : 0 ≤ t) :
    v ≤ growth v t := by
  have he : 1 ≤ Real.exp (4*t*v) := Real.one_le_exp_iff.mpr (by positivity)
  calc
    v ≤ (1+t)*v := le_mul_of_one_le_left hv (by simp [ht])
    _ ≤ _ := le_mul_of_one_le_right (by positivity) he

theorem poly_growth {P Q T : Poly dual k l g r}
    (hP : P.mass R ≤ 2*v) (hQ : Q.mass R ≤ 2*v) (hT : T.mass R ≤ g*v)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (ht : 0 ≤ t) (m : ℕ) :
    (Poly.conjugate P Q T m t).mass R ≤ g * (v * Real.exp (4*t*v)) := by
  apply (P.conjugate_mass Q T m hR ht).trans
  rw [← mul_assoc (g:ℝ),show 4*t*v = t*(2*v+2*v) by ring]
  exact mul_le_mul hT (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add hP hQ) ht))
    (Real.exp_pos _).le (by positivity)

theorem field_growth [NeZero g] {P Q T : Poly dual k l g r}
    (hp : P.Order 1 0) (hq : Q.Order 1 0) (hw : T.Order 1 1)
    (hP : P.mass R ≤ 2*v) (hQ : Q.mass R ≤ 2*v) (hT : T.mass R ≤ g*v)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (ht : 0 ≤ t) (m : ℕ) :
    v + (Poly.integral hp hq hw m t).mass R ≤ growth v t := by
  have hh := poly_growth hP hQ hT hR hv ht m
  rw [Poly.mass_pin _ _ (Poly.conjugate_order hp hq hw)] at hh
  have hh' := le_of_mul_le_mul_left hh (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne g)) : (0:ℝ) < g)
  have he : 1 ≤ Real.exp (4*t*v) := Real.one_le_exp_iff.mpr (by positivity)
  refine (add_le_add (le_mul_of_one_le_right hv he)
    ((Poly.mass_integral hp hq hw hR ht).trans (mul_le_mul_of_nonneg_left hh' ht))).trans_eq ?_
  unfold growth
  ring

def Approx (dual : Bool) (L : Form k l g r →ₗ[ℂ] E) (m u : ℕ) (R w δ : ℝ)
    (A : Module.End ℂ E) : Prop :=
  ∃ P : Poly dual k l g r, P.Order 1 u ∧ P.mass R ≤ w ∧ Defect L m R P A δ

namespace Approx

theorem mono {w w' δ' : ℝ} (h : Approx dual L m u R w δ A) (hR : 0 ≤ R)
    (hw : w ≤ w') (hd : δ ≤ δ') :
    Approx dual L m u R w' δ' A := by
  obtain ⟨P,hp,hP,ha⟩ := h
  exact ⟨P,hp,hP.trans hw,ha.mono hR hd⟩

theorem add {w : ℝ} (ha : Approx dual L m u R w δ A)
    (hb : Approx dual L m u R w δ B) :
    Approx dual L m u R (2*w) (2*δ) (A+B) := by
  obtain ⟨P,hp,hP,hA⟩ := ha
  obtain ⟨Q,hq,hQ,hB⟩ := hb
  rw [two_mul,two_mul]
  exact ⟨_,hp.add hq,(P.mass_add Q R).trans_le (add_le_add hP hQ),hA.add hB⟩

theorem scale {w : ℝ} (h : Approx dual L m u R w δ A) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hR : 0 ≤ R) (hd : 0 ≤ δ) :
    Approx dual L m u R w δ (z • A) := by
  obtain ⟨P,hp,hP,hA⟩ := h
  refine ⟨_,hp.scale z,?_,(hA.scale z).mono hR (mul_le_of_le_one_left hd hz)⟩
  rw [Poly.mass_scale]
  exact (mul_le_of_le_one_left (P.mass_nonneg R hR) hz).trans hP

theorem sandwich {w : ℝ} (h : Approx dual L m u R w δ A)
    (N : NumericalAction L) (a b : Numerical g r) :
    Approx dual L m u R w δ (N.act a * A * N.act b) := by
  obtain ⟨P,hp,hP,hA⟩ := h
  refine ⟨_,?_,?_,N.right (N.left hA a) b⟩
  · simpa only [zero_add,add_zero] using
      ((Poly.numerical_order a).times hp).times (Poly.numerical_order b)
  · rwa [Poly.mass_times,Poly.mass_times,Poly.numerical_mass,Poly.numerical_mass,mul_one,one_mul]

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NeZero g]

theorem conjugate (U : Flow A) (V : Flow B)
    (hA : Approx dual L m 0 R (2*v) (2*δ) A)
    (hB : Approx dual L m 0 R (2*v) (2*δ) B)
    (hC : Approx dual L m 1 R (g*v) δ C) (hb : Bounded M C)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hv : 0 ≤ v) (hd : 0 ≤ δ) (ht : 0 ≤ t)
    (hs : t * (1 + 4*v) ≤ 1/2) :
    Approx dual L m 1 R (g * growth v t) (factor g M * δ) (conjugateAct U V C t) := by
  obtain ⟨P,hp,hP,ha⟩ := hA
  obtain ⟨Q,hq,hQ,ha'⟩ := hB
  obtain ⟨T,hw,hT,hc⟩ := hC
  refine ⟨Poly.conjugate P Q T m t,Poly.conjugate_order hp hq hw,?_,?_⟩
  · apply (poly_growth hP hQ hT hR hv ht m).trans
    unfold growth
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hv (by simp [ht])) (by positivity))
      (by positivity)
  · exact (Defect.conjugate U V hp hq ha ha' hc hb hP hQ hT hR hM hv hd ⟨ht,le_rfl⟩).mono hR
      (cost_iterations hM hv ht hd hs).1

theorem integral (N : NumericalAction L) (U : Flow A) (V : Flow B)
    (hA : Approx dual L m 0 R (2*v) (2*δ) A)
    (hB : Approx dual L m 0 R (2*v) (2*δ) B)
    (hC : Approx dual L m 1 R (g*v) δ C) (hb : Bounded M C)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hv : 0 ≤ v) (hd : 0 ≤ δ) (ht : 0 ≤ t)
    (hs : t * (1 + 4*v) ≤ 1/2)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (a b : Numerical g r)
    (X : ℝ → Module.End ℂ E) (hx : Approx dual L m 0 R v δ (X 0))
    (hX : ∀ x s, HasDerivAt (fun w => X w x)
      (N.mask (N.pinch (conjugateAct U V C s)) z a b x) s) :
    Approx dual L m 0 R (growth v t) (factor g M * δ) (X t) := by
  obtain ⟨P,hp,hP,ha⟩ := hA
  obtain ⟨Q,hq,hQ,ha'⟩ := hB
  obtain ⟨T,hw,hT,hc⟩ := hC
  obtain ⟨S,hu,hS,hx⟩ := hx
  have hI := N.integral_mask U V hp hq hw
    (fun _ h => Defect.conjugate U V hp hq ha ha' hc hb hP hQ hT hR hM hv hd h)
    hz a b X hX ht hR (cost_nonneg g hv hM ht hd)
  have hf := (hx.add hI).mono hR (cost_iterations hM hv ht hd hs).2
  rw [add_sub_cancel] at hf
  refine ⟨_,hu.add ((Poly.integral_order hp hq hw).mask z a b),?_,hf⟩
  rw [Poly.mass_add]
  exact (add_le_add hS (Poly.mass_mask _ a b hz hR)).trans
    (field_growth hp hq hw hP hQ hT hR hv ht m)

end Approx
end FourierSchur.HaarFlow

end
end

-- Haar Trajectory Field
section

/-! On the physical register, an evolving field has a derivative given by
a masked pinching of the data matrix transported by the Z flow. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 195000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {g r : ℕ} (k l : ℕ) (p : Pulse g r)

theorem x_response (hp : ‖p.phase‖ ≤ 1) (q b a : Bool) :
    ∃ (z : ℂ) (i j : Numerical g r), ‖z‖ ≤ 1 ∧
      xPacket k l g r q b a * hPacket k l p - hPacket k l p * xPacket k l g r q b a =
      z • (numPacket k l i * pinPacket k l (tPacket k l p) * numPacket k l j) := by
  obtain ⟨c,i,j,hc,he⟩ := HaarExpand.field_derivative k l p hp q b a
  refine ⟨Complex.I * c,i,j,by simpa using hc,?_⟩
  apply down_injective (family k l g r)
  rw [response,down_x,he,map_smul,map_mul,map_mul,down_num,down_num,down_pin,down_t,smul_smul]

set_option maxHeartbeats 3300000 in
theorem x_derivative (hp : ‖p.phase‖ ≤ 1) (q b a : Bool) :
    ∃ (z : ℂ) (i j : Numerical g r), ‖z‖ ≤ 1 ∧
      ∀ (x : ZSpace k l g r) (t : ℝ),
        HasDerivAt (fun s => evolve (scalarFlow k l p)
          (packetAct k l g r (xPacket k l g r q b a)) s x)
          ((z • (num (W k l g r) i * pinch (evolve (p.groupZ k l)
            (packetAct k l g r (tPacket k l p)) t) * num (W k l g r) j)) x) t := by
  obtain ⟨z,i,j,hz,he⟩ := x_response k l p hp q b a
  refine ⟨z,i,j,hz,?_⟩
  intro x t
  have h := derivative (scalarFlow k l p) _ (packet_post k l p (xPacket k l g r q b a)) x t
  have hc := congrArg (packetAct k l g r) he
  simp only [map_sub,map_mul,map_smul,act_h] at hc
  simp only [hc] at h
  simp only [packetAct,run_num,run_pin,scalarFlow,evolve_smul,evolve_mul,evolve_num,evolve_pin] at h
  simp only [← transport_data k l p]
  exact h

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Data
section

/-! The rotated data and the unchanged spectator branch of a real pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 195000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {g r : ℕ} (k l : ℕ) (p : Pulse g r)

theorem unaffected (w : Bool) (hw : w ≠ p.which) (t : ℝ) :
    evolve (scalarFlow k l p) (packetAct k l g r (dPacket k l g r p.dual w)) t =
      packetAct k l g r (dPacket k l g r p.dual w) := by
  have hc : dPacket k l g r p.dual w * hPacket k l p =
      hPacket k l p * dPacket k l g r p.dual w := by
    apply sub_eq_zero.mp
    apply down_injective (family k l g r)
    rw [response,down_d,HaarExpand.data_derivative,if_neg hw,smul_zero,map_zero]
  apply fixed _ _ (packet_post k l p _)
  have h := congrArg (packetAct k l g r) hc
  simp only [map_mul,act_h] at h
  exact h

theorem z_decomposition :
    zPacket k l p =
      (Complex.I * p.phase) • xPacket k l g r p.momentum false p.array +
      (Complex.I * star p.phase) • xPacket k l g r p.momentum true p.array := by
  apply down_injective (family k l g r)
  rw [down_z,HaarExpand.Z_eq,map_add,map_smul,map_smul,down_x,down_x,smul_add,smul_smul,smul_smul]

theorem generator :
    p.physicalZ k l =
      (Complex.I * p.phase) • packetAct k l g r (xPacket k l g r p.momentum false p.array) +
      (Complex.I * star p.phase) • packetAct k l g r (xPacket k l g r p.momentum true p.array) := by
  have h := congrArg (packetAct k l g r) (z_decomposition k l p)
  simp only [map_add,map_smul,act_z] at h
  exact h

theorem changed {dual : Bool} (hp : HaarExpand.Allowed dual p) :
    ∃ a b : Numerical g r,
      packetAct k l g r (tPacket k l p) =
        num (W k l g r) a * packetAct k l g r (dPacket k l g r dual p.which) * num (W k l g r) b ∧
      ∀ t, evolve (scalarFlow k l p) (packetAct k l g r (dPacket k l g r dual p.which)) t =
        num (W k l g r) b * evolve (p.groupZ k l) (packetAct k l g r (tPacket k l p)) t *
          num (W k l g r) a := by
  obtain ⟨a,b,ha,hb⟩ := data_change k l p hp
  have ea := congrArg (packetAct k l g r) ha
  have eb := congrArg (packetAct k l g r) hb
  simp only [packetAct,map_mul,run_num] at ea eb
  refine ⟨a,b,ea,?_⟩
  intro t
  simp only [← transport_data k l p,scalarFlow,packetAct,eb,evolve_mul,evolve_num]

end FourierSchur.HaarDynamics

end
end

-- Haar Flow Step
section

/-! # One Heisenberg pulse, with the generator determined by its field blocks -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.HaarFlow
open HaarLoops FockUnitary Finset
open scoped Classical
variable {g r k l m u : ℕ} {dual : Bool} {R v t δ M : ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {L : Form k l g r →ₗ[ℂ] E}

structure Frame (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  data : Bool → Module.End ℂ E
  field : Bool → Bool → Bool → Module.End ℂ E

structure Stage (dual : Bool) (L : Form k l g r →ₗ[ℂ] E) (m : ℕ) (R v δ : ℝ)
    (F : Frame E) : Prop where
  data : ∀ w, Approx dual L m 1 R (g*v) δ (F.data w)
  field : ∀ q b a, Approx dual L m 0 R v δ (F.field q b a)

structure Start (dual : Bool) (L : Form k l g r →ₗ[ℂ] E) (F : Frame E) : Prop where
  data : ∀ w X, F.data w (L X) = L (dataForm k l g r dual w * X)
  field : ∀ q b a X, F.field q b a (L X) = L (fieldForm k l g r q b a * X)

variable {F G : Frame E} {N : NumericalAction L}

theorem Start.stage [NeZero g] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {tr : E →ₗ[ℂ] V} {ρ : ℝ}
    (h : Start dual L F) (hi : Initial dual m ρ L tr) :
    Stage dual L m (ρ^2) (ρ^2) (err m g r ρ) F := by
  constructor
  · intro w
    let p : Formula dual k l g r := ⟨1,1,_,.data w⟩
    refine ⟨_,Poly.atom_order p,?_,hi.cutoff p rfl le_rfl _ (h.data w)⟩
    simp [Poly.atom_mass,p,Formula.weight,mul_comm]
  · intro q b a
    let p : Formula dual k l g r := ⟨1,0,_,.field q b a⟩
    refine ⟨_,Poly.atom_order p,?_,hi.cutoff p rfl (by exact Nat.zero_le _) _ (h.field q b a)⟩
    simp [Poly.atom_mass,p,Formula.weight]

theorem Stage.mono {w ε : ℝ} (h : Stage dual L m R v δ F)
    (hR : 0 ≤ R) (hv : v ≤ w) (hd : δ ≤ ε) :
    Stage dual L m R w ε F :=
  ⟨fun i => (h.data i).mono hR (mul_le_mul_of_nonneg_left hv (by positivity)) hd,
   fun q b a => (h.field q b a).mono hR hv hd⟩

def Generator (F : Frame E) (A : Module.End ℂ E) : Prop :=
  ∃ (q a : Bool) (z z' : ℂ), ‖z‖ ≤ 1 ∧ ‖z'‖ ≤ 1 ∧
    A = z • F.field q false a + z' • F.field q true a

theorem Stage.gen {A : Module.End ℂ E} (h : Stage dual L m R v δ F)
    (hR : 0 ≤ R) (hd : 0 ≤ δ) (ha : Generator F A) :
    Approx dual L m 0 R (2*v) (2*δ) A := by
  obtain ⟨q,a,z,z',hz,hz',rfl⟩ := ha
  exact ((h.field q false a).scale hz hR hd).add ((h.field q true a).scale hz' hR hd)

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- A step records the data conjugation and the field derivative. The
same two exponentials are used by all coordinates. Time signs can be
absorbed in the scalar coefficients of the two generators. -/
structure Step (N : NumericalAction L) (M t : ℝ) (F G : Frame E) where
  A : Module.End ℂ E
  B : Module.End ℂ E
  C : Module.End ℂ E
  left : Flow A
  right : Flow B
  genA : Generator F A
  genB : Generator F B
  bound : Bounded M C
  source : ∃ (w : Bool) (a b : Numerical g r), C = N.act a * F.data w * N.act b
  data : ∀ w, G.data w = F.data w ∨ ∃ a b : Numerical g r,
      G.data w = N.act a * conjugateAct left right C t * N.act b
  field : ∀ q b a, ∃ (z : ℂ) (i j : Numerical g r) (X : ℝ → Module.End ℂ E),
      ‖z‖ ≤ 1 ∧ X 0 = F.field q b a ∧ X t = G.field q b a ∧
        ∀ x s, HasDerivAt (fun w => X w x)
          (N.mask (N.pinch (conjugateAct left right C s)) z i j x) s

theorem Stage.step [NeZero g] (h : Stage dual L m R v δ F)
    (s : Step N M t F G) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hv : 0 ≤ v) (hd : 0 ≤ δ) (ht : 0 ≤ t) (hs : t * (1 + 4*v) ≤ 1/2) :
    Stage dual L m R (growth v t) (factor g M * δ) G := by
  have hA := h.gen hR hd s.genA
  have hB := h.gen hR hd s.genB
  have hc : Approx dual L m 1 R (g*v) δ s.C := by
    obtain ⟨w,a,b,hc⟩ := s.source
    rw [hc]
    exact (h.data w).sandwich N a b
  constructor
  · intro w
    rcases s.data w with he | ⟨a,b,he⟩
    · rw [he]
      have hf : 1 ≤ factor g M := le_add_of_nonneg_right (by positivity)
      exact (h.data w).mono hR (mul_le_mul_of_nonneg_left (growth_lower hv ht) (by positivity))
        (le_mul_of_one_le_left hd hf)
    · rw [he]
      exact (Approx.conjugate s.left s.right hA hB hc s.bound hR hM hv hd ht hs).sandwich N a b
  · intro q b a
    obtain ⟨z,i,j,X,hz,h₀,hₜ,hx⟩ := s.field q b a
    rw [← hₜ]
    exact Approx.integral N s.left s.right hA hB hc s.bound hR hM hv hd ht hs
      hz i j X (by rw [h₀]; exact h.field q b a) hx

end FourierSchur.HaarFlow

end
end

-- Haar Final Trace
section

/-! # H.3. Simultaneously substituting the approximating polynomials

A matched product keeps all the numerical contractions and pinchings. The
degree and exposure are those of the original product. A pinching is also
allowed when nothing is exposed, and must then cost no extra factor of g.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.HaarFlow
open HaarLoops Finset
open scoped Classical InnerProductSpace
variable {k l g r d u m : ℕ} {dual : Bool} {R v δ ρ : ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {L : Form k l g r →ₗ[ℂ] E} {N : NumericalAction L} {F : Frame E}
    {A : Module.End ℂ E} {P : Poly dual k l g r}

abbrev Poly.pinLe (P : Poly dual k l g r) (ho : P.Order d u) (hu : u ≤ 1) :
    Poly dual k l g r :=
  {P with term := fun i => (P.term i).pin ((ho i).2.le.trans hu)}

inductive Matched (dual : Bool) (N : NumericalAction L) (F : Frame E)
    (m : ℕ) (R v δ : ℝ) : ℕ → ℕ → Module.End ℂ E → Poly dual k l g r → Prop where
  | numerical (B : Numerical g r) :
      Matched dual N F m R v δ 0 0 (N.act B) (Poly.numerical dual k l B)
  | data (w : Bool) {P : Poly dual k l g r} (ho : P.Order 1 1)
      (hw : P.mass R ≤ g*v) (hd : Defect L m R P (F.data w) δ) :
      Matched dual N F m R v δ 1 1 (F.data w) P
  | field (q b a : Bool) {P : Poly dual k l g r} (ho : P.Order 1 0)
      (hw : P.mass R ≤ v) (hd : Defect L m R P (F.field q b a) δ) :
      Matched dual N F m R v δ 1 0 (F.field q b a) P
  | mul {d u e w : ℕ} {A B : Module.End ℂ E} {P Q : Poly dual k l g r}
      (h : Matched dual N F m R v δ d u A P)
      (h' : Matched dual N F m R v δ e w B Q) :
      Matched dual N F m R v δ (d+e) (u+w) (A*B) (P.times Q)
  | pinch {d u : ℕ} {A : Module.End ℂ E} {P : Poly dual k l g r}
      (h : Matched dual N F m R v δ d u A P) (ho : P.Order d u) (hu : u ≤ 1) :
      Matched dual N F m R v δ d 0 (N.pinch A) (P.pinLe ho hu)

theorem Poly.Order.pinLe (ho : P.Order d u) (hu : u ≤ 1) :
    (P.pinLe ho hu).Order d 0 := fun i => ⟨(ho i).1,rfl⟩

theorem Poly.mass_pinLe (P : Poly dual k l g r) (ho : P.Order d u) (hu : u ≤ 1) (R : ℝ) :
    P.mass R = (P.pinLe ho hu).mass R * (g:ℝ)^u := by
  simp only [mass,Formula.mass,pinLe,Formula.pin,Formula.weight,pow_zero,mul_one,sum_mul]
  exact sum_congr rfl fun i _ => by rw [(ho i).2,mul_assoc]

theorem Poly.value_pinLe_mean (P S : Poly dual k l g r) (ho : P.Order d u) (hu : u ≤ 1) :
    ((P.pinLe ho hu).times S).value m = (Fintype.card (Signs g):ℂ)⁻¹ •
      ∑ σ : Signs g, (Numerical.signs σ r).lift k l *
        (P.times ((Poly.numerical dual k l (Numerical.signs σ r)).times S)).value m := by
  simp only [value,times,pinLe,numerical,atom,Formula.times,Formula.pin,Fintype.sum_prod_type,
    zero_add,one_mul,Fintype.sum_unique,mul_sum,mul_ite,mul_zero,mul_smul_comm]
  conv_rhs => rw [sum_comm,smul_sum]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm,smul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hi : (P.term i).degree + (S.term j).degree ≤ m
  · simp only [if_pos hi,pinch_average,meanForm,smul_mul_assoc,sum_mul,smul_sum,mul_assoc]
    exact sum_congr rfl fun σ _ => smul_comm _ _ _
  · simp [hi]

theorem Matched.order (h : Matched dual N F m R v δ d u A P) : P.Order d u := by
  induction h with
  | numerical B => exact Poly.numerical_order B
  | data _ ho _ _ => exact ho
  | field _ _ _ ho _ _ => exact ho
  | mul _ _ ih ih' => exact ih.times ih'
  | pinch _ ho hu _ => exact ho.pinLe hu

theorem Matched.mass [NeZero g] (h : Matched dual N F m R v δ d u A P)
    (hR : 0 ≤ R) (hv : 0 ≤ v) : P.mass R ≤ v^d * (g:ℝ)^u := by
  induction h with
  | numerical B => simp only [Poly.numerical_mass,pow_zero,mul_one,le_refl]
  | data w ho hw hd => simpa only [pow_one,mul_comm] using hw
  | field q b a ho hw hd => simpa only [pow_one,pow_zero,mul_one] using hw
  | @mul d u e w A B P Q h h' ih ih' =>
    rw [Poly.mass_times,pow_add,pow_add,mul_mul_mul_comm]
    exact mul_le_mul ih ih' (Q.mass_nonneg R hR) (by positivity)
  | @pinch d u A P h ho hu ih =>
    rw [Poly.mass_pinLe P ho hu] at ih
    rw [pow_zero,mul_one]
    have hg : (0:ℝ) < g := Nat.cast_pos.mpr (NeZero.pos g)
    exact le_of_mul_le_mul_right ih (pow_pos hg _)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {tr : E →ₗ[ℂ] V}

theorem Matched.trace [NeZero g] (h : Matched dual N F m (ρ^2) v δ d u A P)
    (hi : Initial dual m ρ L tr) (hv : 0 ≤ v) :
    ‖tr (L (P.value m))‖ ≤ 2*((g*r:ℕ):ℝ) * (v^d * (g:ℝ)^u) :=
  (hi.bound P).trans (mul_le_mul_of_nonneg_left (h.mass (sq_nonneg _) hv) (by positivity))

section WeakEstimate
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {e : ℝ}

theorem norm_of_weak_complex (x y : U) (he : 0 ≤ e)
    (hw : ‖⟪x,x-y⟫_ℂ‖ ≤ e^2) : ‖x‖ ≤ ‖y‖ + e := by
  have hr := (Complex.re_le_norm _).trans hw
  have hre : (⟪x,x⟫_ℂ).re = ‖x‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) x).symm
  rw [inner_sub_right,Complex.sub_re,hre] at hr
  have hc : (⟪x,y⟫_ℂ).re ≤ ‖x‖*‖y‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_contra! hn
  have hlarge : e < ‖x‖ := lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg _)) hn
  nlinarith [mul_lt_mul_of_pos_left hn (he.trans_lt hlarge),
    mul_le_mul_of_nonneg_left hlarge.le he]

theorem Matched.norm_of_weak [NeZero g] {T : E →ₗ[ℂ] U}
    (h : Matched dual N F m (ρ^2) v δ d u A P)
    (hi : Initial dual m ρ L T) (hv : 0 ≤ v) (he : 0 ≤ e)
    (hw : ‖⟪T (A (L 1)),T (A (L 1)) - T (L (P.value m))⟫_ℂ‖ ≤ e^2) :
    ‖T (A (L 1))‖ ≤ 2*((g*r:ℕ):ℝ) * (v^d * (g:ℝ)^u) + e :=
  (norm_of_weak_complex _ _ he hw).trans (add_le_add (h.trace hi hv) le_rfl)

theorem Matched.norm_of_weak_le [NeZero g] {T : E →ₗ[ℂ] U} {d' u' : ℕ}
    (h : Matched dual N F m (ρ^2) v δ d u A P)
    (hi : Initial dual m ρ L T) (hv : 1 ≤ v) (he : 0 ≤ e) (hd : d ≤ d') (hu : u ≤ u')
    (hw : ‖⟪T (A (L 1)),T (A (L 1)) - T (L (P.value m))⟫_ℂ‖ ≤ e^2) :
    ‖T (A (L 1))‖ ≤ 2*((g*r:ℕ):ℝ) * (v^d' * (g:ℝ)^u') + e := by
  have hg : (1:ℝ) ≤ g := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne g))
  have hv₀ := zero_le_one.trans hv
  apply (h.norm_of_weak hi hv₀ he hw).trans
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_right₀ hv hd) (pow_le_pow_right₀ hg hu)
      (by positivity) (by positivity)) (by positivity)) le_rfl

end WeakEstimate
end FourierSchur.HaarFlow

end
end

-- Haar Flow Iterate
section

/-! # Polynomial approximations throughout an arbitrary pulse sequence -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.HaarFlow
open HaarLoops FockUnitary
variable {g r k l m h : ℕ} {dual : Bool} {R v T δ M : ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {L : Form k l g r →ₗ[ℂ] E}

def weights (R T : ℝ) : ℕ → ℝ
  | 0 => R
  | i+1 => growth (weights R T i) T

theorem growth_mono (hv : 0 ≤ v) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    growth v t ≤ growth v T := by
  have ht₀ := ht.1
  have ht₁ := ht.2
  unfold growth
  gcongr
  exact mul_nonneg (add_nonneg zero_le_one (ht₀.trans ht₁)) hv

theorem small_step {i : ℕ} (hR : 0 < R) (hT : 0 ≤ T) (hv : v ≤ 2*R)
    (hs : h * (T * (1 + 8*R)) ≤ 1/2) (hi : i < h) {s : ℝ} (ht : s ∈ Set.Icc 0 T) :
    s * (1 + 4*v) ≤ 1/2 := by
  have hh : (1:ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  calc
    _ ≤ s * (1 + 8*R) := mul_le_mul_of_nonneg_left (by linarith) ht.1
    _ ≤ T * (1 + 8*R) := mul_le_mul_of_nonneg_right ht.2 (by positivity)
    _ ≤ h * (T * (1 + 8*R)) := le_mul_of_one_le_left (by positivity) hh
    _ ≤ _ := hs

theorem weights_nonneg (hR : 0 < R) (hT : 0 ≤ T) (i : ℕ) :
    0 ≤ weights R T i := by
  induction i with
  | zero => exact hR.le
  | succ i ih => exact ih.trans (growth_lower ih hT)

theorem weights_upper (hR : 0 < R) (hT : 0 ≤ T) (hs : h * (T * (1 + 8*R)) ≤ 1/2) :
    ∀ i ≤ h, weights R T i ≤ 2*R :=
  Moments.coefficient_propagation hR hT _ (by rw [weights]) (weights_nonneg hR hT)
    (fun _ _ => by rw [weights,growth]) hs

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NeZero g]

theorem Stage.iterate (N : NumericalAction L) (F : ℕ → Frame E) (t : ℕ → ℝ)
    (hR : 0 < R) (hT : 0 ≤ T) (hM : 0 ≤ M) (hd : 0 ≤ δ)
    (ht : ∀ i < h, t i ∈ Set.Icc 0 T) (hs : h * (T * (1 + 8*R)) ≤ 1/2)
    (hstart : Stage dual L m R R δ (F 0))
    (steps : ∀ i < h, Nonempty (Step N M (t i) (F i) (F (i+1)))) :
    Stage dual L m R (2*R) (factor g M ^ h * δ) (F h) := by
  have hf : 0 ≤ factor g M := by unfold factor; positivity
  have hcap := weights_upper hR hT hs
  suffices ∀ i ≤ h, Stage dual L m R (weights R T i) (factor g M ^ i * δ) (F i)
    from (this h le_rfl).mono hR.le (hcap h le_rfl) le_rfl
  intro i ih
  induction i with
  | zero => simpa only [weights,pow_zero,one_mul] using hstart
  | succ i hi =>
    obtain ⟨s⟩ := steps i ih
    have hn := weights_nonneg hR hT i
    have hsmall := small_step hR hT (hcap i (Nat.le_of_lt ih)) hs ih (ht i ih)
    have hx := (hi (Nat.le_of_lt ih)).step s hR.le hM hn (by positivity) (ht i ih).1 hsmall
    rw [weights,pow_succ',mul_assoc]
    exact hx.mono hR.le (growth_mono hn (ht i ih)) le_rfl

theorem approximation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {tr : E →ₗ[ℂ] V} {ρ : ℝ}
    (N : NumericalAction L) (F : ℕ → Frame E) (t : ℕ → ℝ)
    (hi : Initial dual m ρ L tr) (h₀ : Start dual L (F 0))
    (hT : 0 ≤ T) (hM : 0 ≤ M)
    (ht : ∀ i < h, t i ∈ Set.Icc 0 T) (hs : h * (T * (1 + 8*ρ^2)) ≤ 1/2)
    (steps : ∀ i < h, Nonempty (Step N M (t i) (F i) (F (i+1)))) :
    Stage dual L m (ρ^2) (2*ρ^2) (factor g M ^ h * err m g r ρ) (F h) := by
  have hp : 0 < ρ := zero_lt_one.trans_le hi.ge
  exact Stage.iterate N F t (by positivity) hT hM (err_nonneg m g r hi.ge) ht hs
    (h₀.stage hi) steps

end FourierSchur.HaarFlow

end
end

-- Haar Trajectory Bound
section

/-! Size of the transported data block on all columns of the invariant domain. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 170000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse Finset
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner

theorem column_bound {D I : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] (F : Family D)
    (P : Matrix I I F.poly) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ i j v, ‖(P i j).val v‖ ≤ M * ‖v‖) :
    HaarFlow.Bounded (E:=Multi I F.V) (Fintype.card I * M) (run F P) := by
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2 _ (run F P x)]
  calc
    _ ≤ ∑ _i : I, (Fintype.card I : ℝ) * (M^2 * ‖x‖^2) := by
      refine sum_le_sum (fun i _ => ?_)
      rw [run_apply]
      have hi : ‖∑ j, F.lift (P i j) (x j)‖ ≤ ∑ j, M * ‖x j‖ :=
        (norm_sum_le _ _).trans (sum_le_sum (fun j _ => bounded F (P i j) (h i j) (x j)))
      refine (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans ?_
      have hs := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun j => M * ‖x j‖)
      rw [PiLp.norm_sq_eq_of_L2 _ x]
      simpa only [card_univ,mul_pow,← mul_sum] using hs
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul];ring

def crude (g r : ℕ) : ℝ := Fintype.card (Alphabet g r) * (3 * ((g*r:ℕ):ℝ))

theorem data_bound {k l g r : ℕ} [NeZero g] [NeZero r] (p : Pulse g r)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) :
    HaarFlow.Bounded (E:=ZSpace k l g r) (crude g r) (packetAct k l g r (tPacket k l p)) := by
  apply column_bound (family k l g r) _ (by positivity : 0 ≤ 3 * ((g*r:ℕ):ℝ))
  intro i j
  exact p.entry_bound hk hl (letterIndex i) (letterIndex j)

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Identity
section

/-! A physical single-pulse identity before evaluation on a particular
seed superposition. Signed time is kept here. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarFlow
variable {g r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def compress (N : Numerical g r → Module.End ℂ E) (Y : Module.End ℂ E) :=
  ∑ a : Fin g, N (projection r a) * (Y * N (projection r a))

def masked (N : Numerical g r → Module.End ℂ E) (z : ℂ) (i j : Numerical g r)
    (Y : Module.End ℂ E) := z • (N i * (compress N Y * N j))

variable [NormedSpace ℝ E]
structure Identity (N : Numerical g r → Module.End ℂ E) (M t : ℝ) (F G : Frame E) where
  A : Module.End ℂ E
  flow : Flow A
  C : Module.End ℂ E
  gen : Generator F A
  bound : Bounded M C
  source : ∃ (w : Bool) (a b : Numerical g r), C = N a * F.data w * N b
  data : ∀ w, G.data w = F.data w ∨ ∃ a b : Numerical g r,
    G.data w = N a * evolve flow C t * N b
  field : ∀ q b a, ∃ (z : ℂ) (i j : Numerical g r) (X : ℝ → Module.End ℂ E),
    ‖z‖ ≤ 1 ∧ X 0 = F.field q b a ∧ X t = G.field q b a ∧
    ∀ x s, HasDerivAt (fun w => X w x) (masked N z i j (evolve flow C s) x) s

variable [IsScalarTower ℝ ℂ E] {A : Module.End ℂ E} (U : Flow A)

def reverseFlow : Flow (-A) where
  U t := U.U (-t)
  zero x := by rw [neg_zero,U.zero]
  add s t x := by rw [neg_add,U.add]
  deriv x t := by
    have h := (U.deriv x (-t)).scomp t (hasDerivAt_id' t).neg
    simpa only [Function.comp_def,neg_smul,one_smul,LinearMap.neg_apply,map_neg] using h
  commute t x := by rw [LinearMap.neg_apply,LinearMap.neg_apply,map_neg,U.commute]

theorem right_evolution (C : Module.End ℂ E) (t : ℝ) :
    conjugateAct (reverseFlow U) U C t = evolve U C t := by
  ext x
  rfl

theorem left_evolution (C : Module.End ℂ E) (t : ℝ) :
    conjugateAct U (reverseFlow U) C t = evolve U C (-t) := by
  ext x
  rw [evolve_apply,neg_neg]
  rfl

theorem neg_generator {F : Frame E} (h : Generator F A) : Generator F (-A) := by
  obtain ⟨q,a,z,y,hz,hy,rfl⟩ := h
  exact ⟨q,a,-z,-y,by simpa,by simpa,by rw [neg_smul,neg_smul,neg_add]⟩

end FourierSchur.HaarDynamics

end
end

-- Haar Final Hybrid
section

/-! # H.3. Replacing a ket from the right

The remaining number of letters is an index of the estimate. In particular,
a quadrature only acts on a vector for which one more moment is available.
All numerical strings and sign averages cost zero letters.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.HaarFlow
open HaarLoops Finset
open scoped Classical
variable {k l g r d u m n J : ℕ} {dual : Bool} {R v δ C M : ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {L : Form k l g r →ₗ[ℂ] E} {N : NumericalAction L} {F : Frame E}
    {A : Module.End ℂ E} {P : Poly dual k l g r}

def SignAverage (N : NumericalAction L) : Prop :=
  ∀ Y, N.pinch Y = (Fintype.card (Signs g):ℂ)⁻¹ •
    ∑ σ : Signs g, N.act (Numerical.signs σ r) * Y * N.act (Numerical.signs σ r)

structure Control (N : NumericalAction L) (F : Frame E) (J : ℕ) (C : ℝ)
    (Q : ℕ → ℝ → E → Prop) : Prop where
  scalar : ∀ {n M x}, Q n M x → ∀ B, Q n M (N.act B x)
  mean : ∀ {n M} (f : Signs g → E), (∀ σ, Q n M (f σ)) →
    Q n M ((Fintype.card (Signs g):ℂ)⁻¹ • ∑ σ, f σ)
  data : ∀ {n M x}, n < J → 0 ≤ M → Q (n+1) M x → ∀ w, Q n (C*M) (F.data w x)
  field : ∀ {n M x}, n < J → 0 ≤ M → Q (n+1) M x → ∀ q b a, Q n (C*M) (F.field q b a x)

variable {Q : ℕ → ℝ → E → Prop}

theorem Matched.propagate (h : Matched dual N F m R v δ d u A P)
    (ha : SignAverage N) (hc : Control N F J C Q) (hC : 0 ≤ C)
    {x : E} (hn : n+d ≤ J) (hM : 0 ≤ M) (hx : Q (n+d) M x) :
    Q n (C^d*M) (A x) := by
  induction h generalizing n M x with
  | numerical B =>
    rw [pow_zero,one_mul]
    exact hc.scalar hx B
  | data w _ _ _ =>
    rw [pow_one]
    exact hc.data hn hM hx w
  | field q b a _ _ _ =>
    rw [pow_one]
    exact hc.field hn hM hx q b a
  | @mul d u e w A B P S h h' ih ih' =>
    rw [Module.End.mul_apply,pow_add,mul_assoc]
    rw [← Nat.add_assoc] at hn hx
    exact ih (by omega) (by positivity) (ih' hn hM hx)
  | @pinch d u A P h ho hu ih =>
    rw [ha A,LinearMap.smul_apply,LinearMap.sum_apply]
    apply hc.mean
    intro σ
    rw [Module.End.mul_apply,Module.End.mul_apply]
    exact hc.scalar (ih hn hM (hc.scalar hx _)) _

theorem Matched.mass_crude [NeZero g] (h : Matched dual N F m R v δ d u A P)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hC : g*v ≤ C) : P.mass R ≤ C^d := by
  have hg : (1:ℝ) ≤ g := by exact_mod_cast (NeZero.one_le : 1 ≤ g)
  have hC₀ : 0 ≤ C := (mul_nonneg (by positivity) hv).trans hC
  induction h with
  | numerical B => rw [Poly.numerical_mass,pow_zero]
  | data w ho hw hd => rw [pow_one]; exact hw.trans hC
  | field q b a ho hw hd =>
    rw [pow_one]
    exact hw.trans ((le_mul_of_one_le_left hv hg).trans hC)
  | @mul d u e w A B P S h h' ih ih' =>
    rw [Poly.mass_times,pow_add]
    exact mul_le_mul ih ih' (S.mass_nonneg R hR) (by positivity)
  | @pinch d u A P h ho hu ih =>
    rw [Poly.mass_pinLe P ho hu] at ih
    exact (le_mul_of_one_le_right ((P.pinLe ho hu).mass_nonneg R hR)
      (one_le_pow₀ hg)).trans ih

structure Testing (N : NumericalAction L) (F : Frame E) (J : ℕ) (C : ℝ)
    (Q : ℕ → ℝ → E → Prop) : Prop extends Control N F J C Q where
  norm : ∀ {n M x}, ‖x‖ ≤ M → Q n M x
  add : ∀ {n M M' x y}, Q n M x → Q n M' y → Q n (M+M') (x+y)
  mono : ∀ {n M M' x}, Q n M x → M ≤ M' → Q n M' x

theorem test_atom (ht : Testing N F J C Q) (hC : 1 ≤ C)
    (hR : 0 ≤ R) (hd : 0 ≤ δ) (h : Defect L m R P A δ) (S : Poly dual k l g r) :
    Q n ((↑(1:ℕ):ℝ) * C^1 * δ * S.mass R) (A (L (S.value m)) - L ((P.times S).value m)) := by
  apply ht.norm
  rw [Nat.cast_one,one_mul,pow_one,mul_assoc]
  exact (h S).trans (le_mul_of_one_le_left (mul_nonneg hd (S.mass_nonneg R hR)) hC)

theorem Matched.hybrid [NeZero g] (h : Matched dual N F m R v δ d u A P)
    (ha : SignAverage N) (ht : Testing N F J C Q) (hC : 1 ≤ C)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hd : 0 ≤ δ) (hgv : g*v ≤ C)
    (hn : n+d ≤ J) (S : Poly dual k l g r) :
    Q n (d * C^d * δ * S.mass R) (A (L (S.value m)) - L ((P.times S).value m)) := by
  have hc : 0 ≤ C := zero_le_one.trans hC
  induction h generalizing n S with
  | numerical B =>
    rw [Poly.value_left_numerical,N.exact_action,sub_self,Nat.cast_zero,
      zero_mul,zero_mul,zero_mul]
    exact ht.norm (by rw [norm_zero])
  | data w ho hw he => exact test_atom ht hC hR hd he S
  | field q b a ho hw he => exact test_atom ht hC hR hd he S
  | @mul d u e w A B P T h h' ih ih' =>
    rw [Module.End.mul_apply,Poly.value_assoc,
      ← sub_add_sub_cancel _ (A (L ((T.times S).value m))) _,← map_sub]
    have hs := S.mass_nonneg R hR
    have hb := ih' (n:=n+d) (by omega) S
    have hx := h.propagate ha ht.toControl hc (n:=n) (by omega) (by positivity) hb
    have hy := ih (n:=n) (by omega) (T.times S)
    refine ht.mono (ht.add hx hy) ?_
    rw [Poly.mass_times,Nat.cast_add,pow_add]
    have hw' := h'.mass_crude hR hv hgv
    calc
      _ ≤ C^d * (e * C^e * δ * S.mass R) + d * C^d * δ * (C^e * S.mass R) := by gcongr
      _ = _ := by ring
  | @pinch d u A P h ho hu ih =>
    rw [ha A,LinearMap.smul_apply,LinearMap.sum_apply,Poly.value_pinLe_mean,
      map_smul,map_sum,← smul_sub,← sum_sub_distrib]
    apply ht.mean
    intro σ
    let B := Numerical.signs σ r
    have hh := ht.scalar (ih hn ((Poly.numerical dual k l B).times S)) B
    rw [Poly.mass_times,Poly.numerical_mass,one_mul,Poly.value_left_numerical,
      map_sub,N.exact_action] at hh
    rw [Module.End.mul_apply,Module.End.mul_apply,N.exact_action]
    exact hh

theorem Poly.value_right_empty (P : Poly dual k l g r) :
    (P.times (Poly.empty dual k l g r)).value m = P.value m := by
  simp [value,empty,times,Formula.times,atom,Fintype.sum_prod_type]

theorem Matched.difference [NeZero g] (h : Matched dual N F m R v δ d u A P)
    (ha : SignAverage N) (ht : Testing N F d C Q) (hC : 1 ≤ C)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hd : 0 ≤ δ) (hgv : g*v ≤ C) :
    Q 0 (d * C^d * δ) (A (L 1) - L (P.value m)) := by
  have hh := h.hybrid ha ht hC hR hv hd hgv (n:=0) (by omega) (Poly.empty dual k l g r)
  rwa [Poly.empty_mass,mul_one,Poly.value_empty,Poly.value_right_empty] at hh

end FourierSchur.HaarFlow

end
end

-- Haar Final Param Actual
section

/-! # Inserting the physical parameters into the estimates of H.3 -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.HaarFinalParam
open Haar HaarLoops

variable {L c h d g r : ℕ} {a C : ℝ}

theorem full_regime [NeZero g] [NeZero r] {D : Design (g*r)}
    (hL : 240 ≤ L) (hs₀ : 4*cut L c ≤ g*r)
    (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L)) (hC : 128*a ≤ C)
    (hD : D.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) :
    FullRegime (cut L c) D := by
  have hp : 0 < ((g*r:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos g) (NeZero.pos r))
  exact ⟨cut_pos hL c,hs₀,L,a,C,by positivity,(Real.log_le_iff_le_exp hp).mpr hs,hC,hD⟩

theorem alphabet_card (g r : ℕ) :
    (Fintype.card (Alphabet g r):ℝ) = 2*((g*r:ℕ):ℝ) := by
  simp only [Alphabet,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]

theorem loss_bounds (g r h d : ℕ) {ρ T : ℝ} (hT : 0 ≤ T) :
    1 ≤ loss g r h d ρ T ∧ (g:ℝ)*(2*ρ^2) ≤ loss g r h d ρ T ∧
    (Fintype.card (Alphabet g r):ℝ)^2 *
      (3*((g*r:ℕ):ℝ) + (2*((2*d:ℕ):ℝ) + h*(((2*d:ℕ):ℝ)*(3*((g*r:ℕ):ℝ))*T))) ≤
        loss g r h d ρ T := by
  let s := ((g*r:ℕ):ℝ)
  let N := ((2*d:ℕ):ℝ)
  let m := 2*N + h*(N*(3*s)*T)
  let x := 2*ρ^2*g
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hm : 0 ≤ m := by unfold m; positivity
  have hx : 0 ≤ x := by unfold x; positivity
  have hb : 1+3*s ≤ (1+2*s)^2 := by nlinarith
  have hb' : 1 ≤ (1+2*s)^4 := one_le_pow₀ (by linarith)
  have he : loss g r h d ρ T = (1+2*s)^4*(1+x+m) := by
    simp only [loss,s,N,x,m,add_assoc]
  rw [he,alphabet_card]
  have hbase := le_mul_of_one_le_left (by positivity : 0 ≤ 1+x+m) hb'
  refine ⟨le_trans (by linarith) hbase,?_,?_⟩
  · rw [mul_comm (g:ℝ)]
    change x ≤ _
    exact le_trans (by linarith) hbase
  · change (2*s)^2 * (3*s+m) ≤ _
    have hl : 3*s+m ≤ (1+2*s)^2 * (1+x+m) := by
      calc
        _ ≤ (1+3*s)*(1+m) := by nlinarith
        _ ≤ _ := mul_le_mul hb (by linarith) (by positivity) (by positivity)
    calc
      _ ≤ (1+2*s)^2 * ((1+2*s)^2 * (1+x+m)) :=
        mul_le_mul (by nlinarith) hl (by positivity) (by positivity)
      _ = _ := by ring

theorem actual_factor [NeZero r] {S : ℝ} (hS : 240 ≤ S)
    (hs : ((g*r:ℕ):ℝ) ≤ S) :
    HaarFlow.factor g (HaarDynamics.crude g r) ≤ S^9 := by
  rw [HaarFlow.factor,HaarDynamics.crude,alphabet_card]
  exact factor_exp hS hs

theorem weak_bound [NeZero r] (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hl : 80*a+1 ≤ L) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L)) (hh : h ≤ cap L c)
    (hd : d ≤ 2*L+2) :
    (2*((g*r:ℕ):ℝ))^2 * (loss g r h d (radius L c) (duration L c)^d)^2 * d *
      (HaarFlow.factor g (HaarDynamics.crude g r)^h *
        HaarFlow.err (cut L c) g r (radius L c)) ≤ 1 := by
  have hF : 0 ≤ HaarFlow.factor g (HaarDynamics.crude g r) := by
    unfold HaarFlow.factor HaarDynamics.crude
    positivity
  exact (weak_decay hL ha hl hs hh hd hF (actual_factor (exp_ge hL ha) hs)).trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _)))

end FourierSchur.HaarFinalParam

end
end

-- Haar Trajectory Column
section

/-! A pulse as defined by equation (7.4) on a physical alphabet column. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse HaarFlow
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l g r : ℕ} {dual : Bool} (p : Pulse g r)

def origin (k l g r : ℕ) (dual : Bool) : Frame (ZSpace k l g r) where
  data w := packetAct k l g r (dPacket k l g r dual w)
  field q b a := packetAct k l g r (xPacket k l g r q b a)

def after (k l : ℕ) (p : Pulse g r) (t : ℝ) : Frame (ZSpace k l g r) where
  data w := evolve (scalarFlow k l p) ((origin k l g r p.dual).data w) t
  field q b a := evolve (scalarFlow k l p) ((origin k l g r p.dual).field q b a) t

theorem physical_generator (hp : ‖p.phase‖ ≤ 1) (k l : ℕ) :
    Generator (origin k l g r p.dual) (p.physicalZ k l) :=
  ⟨p.momentum,p.array,Complex.I*p.phase,Complex.I*star p.phase,
    by simpa [norm_mul],by simpa [norm_mul],generator k l p⟩

theorem field_start (k l : ℕ) (q b a : Bool) :
    evolve (scalarFlow k l p) ((origin k l g r p.dual).field q b a) 0 =
      (origin k l g r p.dual).field q b a := by
  apply LinearMap.ext
  intro x
  rw [evolve_apply,neg_zero,Flow.zero,Flow.zero]

theorem column_identity [NeZero g] [NeZero r] (hp : HaarExpand.Allowed dual p)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r) (t : ℝ) :
    Nonempty (Identity (E:=ZSpace k l g r) (num (W k l g r)) (crude g r) t
      (origin k l g r dual) (after k l p t)) := by
  obtain rfl := hp.common
  obtain ⟨i,j,he,ht⟩ := changed k l p hp
  refine ⟨⟨p.physicalZ k l,p.groupZ k l,packetAct k l g r (tPacket k l p),
    physical_generator p hp.phase k l,data_bound p hk hl,⟨p.which,i,j,he⟩,?_,?_⟩⟩
  · intro w
    by_cases hw : w = p.which
    · subst w
      exact Or.inr ⟨j,i,ht t⟩
    · exact Or.inl (unaffected k l p w hw t)
  · intro q b a
    obtain ⟨z,u,v,hz,hd⟩ := x_derivative k l p hp.phase q b a
    refine ⟨z,u,v,fun s => evolve (scalarFlow k l p) ((origin k l g r p.dual).field q b a) s,
      hz,field_start p k l q b a,rfl,?_⟩
    intro x s
    have h := hd x s
    simp only [mul_assoc] at h
    exact h

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Map
section

/-! A change of frame or an amplification preserving strong derivatives
transports every part of the single-pulse identity. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarFlow
variable {g r : ℕ} {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (π : Module.End ℂ E →ₐ[ℂ] Module.End ℂ V)

def mapped (F : Frame E) : Frame V where
  data w := π (F.data w)
  field q b a := π (F.field q b a)

theorem map_masked (N : Numerical g r → Module.End ℂ E) (z : ℂ) (i j : Numerical g r)
    (Y : Module.End ℂ E) :
    π (masked N z i j Y) = masked (fun n => π (N n)) z i j (π Y) := by
  simp only [masked,compress,map_sum,map_mul,map_smul]

theorem map_generator {F : Frame E} {A : Module.End ℂ E} (h : Generator F A) :
    Generator (mapped π F) (π A) := by
  obtain ⟨q,a,z,u,hz,hu,rfl⟩ := h
  exact ⟨q,a,z,u,hz,hu,by rw [map_add,map_smul,map_smul];rfl⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ V]

structure Compatible : Prop where
  bound : ∀ {M : ℝ} (A : Module.End ℂ E), 0 ≤ M → Bounded M A → Bounded M (π A)
  deriv : ∀ (X : ℝ → Module.End ℂ E) (Y : Module.End ℂ E) (t : ℝ),
    (∀ x, HasDerivAt (fun s => X s x) (Y x) t) →
    ∀ x, HasDerivAt (fun s => π (X s) x) (π Y x) t
  flow : ∀ {A : Module.End ℂ E} (U : Flow A), ∃ V : Flow (π A),
    ∀ C t, π (evolve U C t) = evolve V (π C) t

variable {M t : ℝ} {N : Numerical g r → Module.End ℂ E} {F G : Frame E}
theorem Compatible.transport_identity (hc : Compatible π) (hM : 0 ≤ M)
    (h : Identity N M t F G) :
    Nonempty (Identity (fun n => π (N n)) M t (mapped π F) (mapped π G)) := by
  obtain ⟨U,hU⟩ := hc.flow h.flow
  refine ⟨⟨π h.A,U,π h.C,map_generator π h.gen,hc.bound _ hM h.bound,?_,?_,?_⟩⟩
  · obtain ⟨w,a,b,he⟩ := h.source
    exact ⟨w,a,b,by rw [he,map_mul,map_mul];rfl⟩
  · intro w
    rcases h.data w with he|⟨a,b,he⟩
    · exact Or.inl (congrArg π he)
    · exact Or.inr ⟨a,b,by simp only [mapped,he,map_mul,hU]⟩
  · intro q b a
    obtain ⟨z,i,j,X,hz,h₀,h₁,hd⟩ := h.field q b a
    refine ⟨z,i,j,fun s => π (X s),hz,congrArg π h₀,congrArg π h₁,?_⟩
    intro x s
    have he := hc.deriv X _ s (fun y => hd y s) x
    rw [map_masked,hU] at he
    exact he

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Step
section

/-! For a negative duration, reverse the auxiliary flow and differentiate
the reversed field path. The two generator coefficients still have norm at most one. -/
set_option autoImplicit false
set_option maxHeartbeats 590000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarFlow
variable {k l g r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {L : Form k l g r →ₗ[ℂ] E} (N : NumericalAction L)
  {F G : Frame E} {M t : ℝ}

theorem Identity.step (h : Identity N.act M t F G) :
    Nonempty (Step N M |t| F G) := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    refine ⟨⟨-h.A,h.A,h.C,reverseFlow h.flow,h.flow,neg_generator h.gen,h.gen,
      h.bound,h.source,?_,?_⟩⟩
    · intro w
      simp only [right_evolution]
      exact h.data w
    · intro q b a
      obtain ⟨z,i,j,X,hz,h₀,h₁,hD⟩ := h.field q b a
      refine ⟨z,i,j,X,hz,h₀,h₁,?_⟩
      intro x s
      rw [right_evolution]
      exact hD x s
  · rw [abs_of_nonpos ht]
    refine ⟨⟨h.A,-h.A,h.C,h.flow,reverseFlow h.flow,h.gen,neg_generator h.gen,
      h.bound,h.source,?_,?_⟩⟩
    · intro w
      simp only [left_evolution,neg_neg]
      exact h.data w
    · intro q b a
      obtain ⟨z,i,j,X,hz,h₀,h₁,hD⟩ := h.field q b a
      refine ⟨-z,i,j,fun v => X (-v),by simpa,by simpa using h₀,by simpa using h₁,?_⟩
      intro x s
      rw [left_evolution]
      have he := (hD x (-s)).scomp s (hasDerivAt_id' s).neg
      simp only [Function.comp_def,neg_smul,one_smul] at he
      simp only [NumericalAction.mask,neg_smul,LinearMap.neg_apply]
      exact he

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Amplify
section

/-! Amplification by a finite reference system. No dimension enters the
operator bound, the derivative or the pulse duration. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarFlow Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (I : Type) [Fintype I]

def replicateOp (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Module.End ℂ E →ₐ[ℂ] Module.End ℂ (Multi I E) where
  toFun := diag I
  map_zero' := by ext x i; rfl
  map_one' := by ext x i; rfl
  map_add' A B := by ext x i; rfl
  map_mul' A B := by ext x i; rfl
  commutes' z := by ext x i; rfl

theorem replicate_apply (A : Module.End ℂ E) (x : Multi I E) (i : I) :
    replicateOp I E A x i = A (x i) := rfl

theorem replicate_bound (A : Module.End ℂ E) {M : ℝ} (hm : 0 ≤ M)
    (h : Bounded M A) :
    Bounded (E:= Multi I E) M (replicateOp I E A) := by
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2 _ (replicateOp I E A x),mul_pow,
    PiLp.norm_sq_eq_of_L2 _ x,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [replicate_apply,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h _) _

variable [NormedSpace ℝ E]

theorem replicate_evolve {A : Module.End ℂ E} (U : Flow A) (C : Module.End ℂ E) (s : ℝ) :
    replicateOp I E (evolve U C s) = evolve (amplify I U) (replicateOp I E C) s := by
  ext x i
  rfl

theorem replicate_compatible (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] : Compatible (V:=Multi I E) (replicateOp I E) := by
  refine ⟨fun A hM h => replicate_bound I A hM h,?_,?_⟩
  · intro X Y t h x
    exact multi_deriv (fun i s => X s (x i)) (fun i => Y (x i)) t (fun i => h (x i))
  · intro A U
    exact ⟨amplify I U,replicate_evolve I U⟩

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Pull
section

/-! Pulling the pulse equation back through a fixed unitary prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarFlow
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (P : E ≃ₗᵢ[ℂ] E)

def pull : Module.End ℂ E →ₐ[ℂ] Module.End ℂ E where
  toFun A := P.symm.toLinearEquiv.toLinearMap.comp (A.comp P.toLinearEquiv.toLinearMap)
  map_zero' := by ext x;change P.symm 0 = 0;exact map_zero _
  map_one' := by ext x;exact P.symm_apply_apply x
  map_add' A B := by ext x;exact map_add P.symm (A (P x)) (B (P x))
  map_mul' A B := by
    ext x
    change P.symm (A (B (P x))) = P.symm (A (P (P.symm (B (P x)))))
    rw [P.apply_symm_apply]
  commutes' z := by
    ext x
    change P.symm (z • P x) = z • x
    rw [map_smul,P.symm_apply_apply]

theorem pull_apply (A : Module.End ℂ E) (x : E) : pull P A x = P.symm (A (P x)) := rfl

theorem pull_trans (Q : E ≃ₗᵢ[ℂ] E) (A : Module.End ℂ E) :
    pull (P.trans Q) A = pull P (pull Q A) := rfl

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

def pullFlow {A : Module.End ℂ E} (U : Flow A) : Flow (pull P A) where
  U t := (P.trans (U.U t)).trans P.symm
  zero x := by change P.symm (U.U 0 (P x)) = x;rw [U.zero,P.symm_apply_apply]
  add s t x := by
    change P.symm (U.U (s+t) (P x)) = P.symm (U.U s (P (P.symm (U.U t (P x)))))
    rw [U.add,P.apply_symm_apply]
  deriv x t := by
    change HasDerivAt (fun s => P.symm (U.U s (P x))) (P.symm (U.U t (P (pull P A x)))) t
    rw [pull_apply,P.apply_symm_apply]
    exact (P.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      t (U.deriv (P x) t)
  commute t x := by
    change P.symm (A (P (P.symm (U.U t (P x))))) = P.symm (U.U t (P (P.symm (A (P x)))))
    rw [P.apply_symm_apply,P.apply_symm_apply,U.commute]

theorem pull_compatible : Compatible (pull P) := by
  constructor
  · intro M A _ h x
    simpa only [pull_apply,LinearIsometryEquiv.norm_map] using h (P x)
  · intro X Y t h x
    exact (P.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      t (h (P x))
  · intro A U
    refine ⟨pullFlow P U,?_⟩
    intro C t
    ext x
    change P.symm (U.U (-t) (C (U.U t (P x)))) =
      P.symm (U.U (-t) (P (P.symm (C (P (P.symm (U.U t (P x))))))))
    rw [P.apply_symm_apply,P.apply_symm_apply]

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Seed
section

/-! The seed and external alphabet column are spectator indices.
The amplified scalar matrices agree with the numerical action used in H.1. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarFlow
variable {g r k l : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev seedLift (g r n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  replicateOp (Fin n × Alphabet g r) (Column g r E)

def seeds (n : ℕ) (F : Frame (Column g r E)) : Frame (HaarAction.Space g r n E) :=
  mapped (seedLift g r n E) F

theorem seed_act (n : ℕ) (A : Mat (Alphabet g r) E) :
    seedLift g r n E (act A) = HaarAction.act n A := rfl

theorem seed_num (n : ℕ) (N : Numerical g r) :
    seedLift g r n E (num E N) = HaarAction.act n (HaarAction.num E N) := rfl

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  (incl : Register k l g r →ₗᵢ[ℂ] E) (dual : Bool)
  (D : Haar.Design (g*r)) (ψ : States k l g r)

theorem seed_step {M t : ℝ} {F G : Frame (Column g r E)} (hm : 0 ≤ M)
    (h : Identity (E:=Column g r E) (num E) M t F G) :
    Nonempty (Step (E:=HaarAction.Space g r D.n E)
      (HaarAction.numerical incl dual D ψ) M |t| (seeds D.n F) (seeds D.n G)) := by
  have hc := replicate_compatible (Fin D.n × Alphabet g r) (Column g r E)
  obtain ⟨y⟩ := Compatible.transport_identity _ hc hm h
  exact Identity.step (HaarAction.numerical incl dual D ψ) y

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Prefix
section

/-! Passing a pulse through the previously accumulated word of unitaries. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarFlow
variable {g r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev applyAll (g r : ℕ) (P : E ≃ₗᵢ[ℂ] E) := pull (repeatU (Alphabet g r) P)

theorem apply_num (P : E ≃ₗᵢ[ℂ] E) (i : Numerical g r) :
    applyAll g r P (num E i) = num E i := by
  ext x j
  change P.symm (num E i (repeatU (Alphabet g r) P x) j) = num E i x j
  simp only [num,act_apply,HaarAction.num,Matrix.of_apply,LinearMap.smul_apply,
    Module.End.one_apply,map_sum,map_smul]
  exact Finset.sum_congr rfl fun b _ => congrArg (i.matrix j b • ·) (P.symm_apply_apply _)

theorem map_refl (F : Frame (Column g r E)) :
    mapped (applyAll g r (LinearIsometryEquiv.refl ℂ E)) F = F := by
  have he (A : Module.End ℂ (Column g r E)) :
      applyAll g r (LinearIsometryEquiv.refl ℂ E) A = A := by
    ext x i
    rfl
  simp only [mapped,he]

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem apply_flow {A : Module.End ℂ E} (U : Flow A) (t : ℝ)
    (T : Module.End ℂ (Column g r E)) :
    applyAll g r (U.U t) T = evolve (amplify (Alphabet g r) U) T t := by
  apply LinearMap.ext
  intro x
  rw [applyAll,pull_apply,evolve_apply]
  apply (repeatU (Alphabet g r) (U.U t)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change T _ = (amplify (Alphabet g r) U).U t
    ((amplify (Alphabet g r) U).U (-t) (T ((amplify (Alphabet g r) U).U t x)))
  rw [← Flow.add,add_neg_cancel,Flow.zero]
  rfl

theorem pull_identity {M t : ℝ} (hm : 0 ≤ M) (P : E ≃ₗᵢ[ℂ] E)
    {F G : Frame (Column g r E)} (h : Identity (E:=Column g r E) (num E) M t F G) :
    Nonempty (Identity (E:=Column g r E) (num E) M t
      (mapped (applyAll g r P) F) (mapped (applyAll g r P) G)) := by
  have hc := Compatible.transport_identity _ (pull_compatible (repeatU (Alphabet g r) P)) hm h
  simpa only [applyAll,show ∀ i : Numerical g r, pull (repeatU (Alphabet g r) P) (num E i) =
    num E i from apply_num P] using hc

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Start
section

/-! Initialization on the unitary design, retaining every seed amplitude. -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option synthInstance.maxHeartbeats 175000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse HaarFlow
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l g r : ℕ} (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)

abbrev evaluateOn := HaarAction.L (W:=W k l g r) (family k l g r).incl dual D ψ

theorem seed_action (M : Packet k l g r) (X : Form k l g r) :
    seedLift g r D.n (W k l g r) (packetAct k l g r M) (evaluateOn (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ X) =
      evaluateOn (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ (down (family k l g r) M * X) :=
  HaarAction.act_poly_L (family k l g r) dual D ψ M X

theorem seed_start :
    Start (k:=k) (l:=l) (g:=g) (r:=r) (E:=HaarAction.Space g r D.n (W k l g r))
      dual (evaluateOn (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) (seeds D.n (origin k l g r dual)) := by
  constructor
  · intro w X
    have h := seed_action (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ (dPacket k l g r dual w) X
    exact h.trans (congrArg (fun Y : Form k l g r =>
      evaluateOn (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ (Y * X)) (down_d k l g r dual w))
  · intro q b a X
    have h := seed_action (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ (xPacket k l g r q b a) X
    exact h.trans (congrArg (fun Y : Form k l g r =>
      evaluateOn (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ (Y * X)) (down_x k l g r q b a))

theorem seed_initial {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (incl : Register k l g r →ₗᵢ[ℂ] U) [NeZero g] [NeZero r] {m : ℕ} {ρ : ℝ}
    (hR : HaarLoops.FullRegime m D) (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (hψ : ‖ψ‖ = 1) (hρ : 1 ≤ ρ) (hr : HaarLoops.fullRadius m ≤ ρ) :
    Initial (k:=k) (l:=l) (g:=g) (r:=r) (E:=HaarAction.Space g r D.n U)
      (V:=Multi (Fin D.n) U)
      dual m ρ (HaarAction.L (k:=k) (l:=l) (g:=g) (r:=r) (W:=U) incl dual D ψ) (HaarAction.trace g r D.n U) :=
  HaarFlow.initial (k:=k) (l:=l) (g:=g) (r:=r) (E:=HaarAction.Space g r D.n U)
      (V:=Multi (Fin D.n) U)
      (L:=HaarAction.L (k:=k) (l:=l) (g:=g) (r:=r) (W:=U) incl dual D ψ) (tr:=HaarAction.trace g r D.n U)
      (dual:=dual) (D:=D) (ψ:=ψ) hR hk hl hψ hρ hr
    (HaarAction.norm_L (W:=U) incl dual D ψ)
    (HaarAction.norm_trace (W:=U) incl dual D ψ)

end FourierSchur.HaarDynamics

end
end

-- Haar Final Slice
section

/-! Appendix H.3. Extract a single row and column of the open evaluation,
without discarding the seed. Applying the common prefix on extraction
cancels the inverse prefix on the next exact Heisenberg factor. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops Finset
variable {n g r k l : ℕ} {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

def slice (P : U ≃ₗᵢ[ℂ] U) (i j : Alphabet g r) :
    HaarAction.Space g r n U →ₗ[ℂ] Multi (Fin n) U where
  toFun x := WithLp.toLp 2 fun z => P (x (z,j) i)
  map_add' x y := by
    apply PiLp.ext
    intro z
    simp only [PiLp.add_apply,map_add]
  map_smul' c x := by
    apply PiLp.ext
    intro z
    simp only [PiLp.smul_apply,RingHom.id_apply,map_smul]

theorem slice_apply (P : U ≃ₗᵢ[ℂ] U) (i j : Alphabet g r)
    (x : HaarAction.Space g r n U) (z : Fin n) :
    slice P i j x z = P (x (z,j) i) := rfl

theorem slice_bound (P : U ≃ₗᵢ[ℂ] U) (i j : Alphabet g r)
    (x : HaarAction.Space g r n U) : ‖slice P i j x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2 _ (slice P i j x),HaarAction.norm_sq,Fintype.sum_prod_type]
  refine sum_le_sum fun z _ => ?_
  rw [slice_apply,LinearIsometryEquiv.norm_map]
  refine (single_le_sum (f:=fun a => ‖x (z,j) a‖^2) (fun _ _ => sq_nonneg _)
    (mem_univ i)).trans ?_
  exact single_le_sum (f:=fun b => ∑ a, ‖x (z,b) a‖^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)

theorem slice_trace (P : U ≃ₗᵢ[ℂ] U) (x : HaarAction.Space g r n U) :
    repeatU (Fin n) P (HaarAction.trace g r n U x) = ∑ i, slice P i i x := by
  apply PiLp.ext
  intro z
  change P (HaarAction.trace g r n U x z) = _
  rw [HaarAction.trace_apply,map_sum,WithLp.ofLp_sum,Finset.sum_apply]
  rfl

theorem slice_num (P : U ≃ₗᵢ[ℂ] U) (i j : Alphabet g r) (B : Numerical g r)
    (x : HaarAction.Space g r n U) :
    slice P i j (HaarAction.act n (HaarAction.num U B) x) =
      ∑ a, B.matrix i a • slice P a j x := by
  apply PiLp.ext
  intro z
  simp only [slice_apply,HaarAction.act_entry,HaarAction.num,Matrix.of_apply,LinearMap.smul_apply,
    Module.End.one_apply,map_sum,map_smul,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply]

theorem slice_pulled (P : U ≃ₗᵢ[ℂ] U) (i j : Alphabet g r) (A : HaarAction.Mat g r U)
    (x : HaarAction.Space g r n U) :
    slice P i j (seedLift g r n U (applyAll g r P (act A)) x) =
      ∑ a, diag (Fin n) (A i a) (slice P a j x) := by
  apply PiLp.ext
  intro z
  change P (P.symm (∑ a, A i a (P (x (z,j) a)))) = _
  rw [P.apply_symm_apply,WithLp.ofLp_sum,Finset.sum_apply]
  rfl

theorem slice_start (incl : Register k l g r →ₗᵢ[ℂ] U)
    (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (P : U ≃ₗᵢ[ℂ] U) (B : Numerical g r) (i j : Alphabet g r) :
    slice P i j (HaarAction.act D.n (HaarAction.num U B) (HaarAction.L incl dual D ψ 1)) =
      B.matrix i j • (WithLp.toLp 2 fun z => P (incl (OpenProduct.physical dual D ψ z))) := by
  rw [slice_num,sum_eq_single_of_mem j (mem_univ _)]
  · apply congrArg (fun x : Multi (Fin D.n) U => B.matrix i j • x)
    apply PiLp.ext
    intro z
    rw [slice_apply,HaarAction.L_apply,Matrix.one_apply_eq,Module.End.one_apply]
  · intro a _ ha
    have hz : slice P a j (HaarAction.L incl dual D ψ 1) = 0 := by
      apply PiLp.ext
      intro z
      have hzero : incl 0 = 0 := incl.toLinearMap.map_zero
      rw [slice_apply,HaarAction.L_apply,Matrix.one_apply_ne ha,LinearMap.zero_apply,
        hzero,map_zero]
      rfl
    rw [hz,smul_zero]

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Sequence
section

/-! The initial frame pulled through the first n physical pulses.
The prefix is the very same unitary as in the crude quadrature estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 190000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse HaarFlow
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {g r k l : ℕ} {dual : Bool}

def prior (k l : ℕ) (p : ℕ → Pulse g r) (t : ℕ → ℝ) : ℕ → W k l g r ≃ₗᵢ[ℂ] W k l g r
  | 0 => LinearIsometryEquiv.refl ℂ _
  | n+1 => (prior k l p t n).trans (((p n).groupH k l).U (t n))

theorem prior_apply (p : ℕ → Pulse g r) (t : ℕ → ℝ) (x : W k l g r) (n : ℕ) :
    prior k l p t n x = Pulse.run p t x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prior,LinearIsometryEquiv.trans_apply,ih,Pulse.run_succ]

def columnFrame (k l : ℕ) (dual : Bool) (p : ℕ → Pulse g r) (t : ℕ → ℝ) (n : ℕ) :=
  mapped (applyAll g r (prior k l p t n)) (origin k l g r dual)

theorem frame_zero (k l : ℕ) (dual : Bool) (p : ℕ → Pulse g r) (t : ℕ → ℝ) :
    columnFrame k l dual p t 0 = origin k l g r dual := map_refl _

theorem after_eq (k l : ℕ) (p : Pulse g r) (t : ℝ) :
    after k l p t = mapped (applyAll g r ((p.groupH k l).U t)) (origin k l g r p.dual) := by
  simp only [after,mapped,apply_flow,scalarFlow]

theorem frame_succ (k l : ℕ) (p : ℕ → Pulse g r) (t : ℕ → ℝ) (n : ℕ)
    (hp : HaarExpand.Allowed dual (p n)) :
    columnFrame k l dual p t (n+1) =
      mapped (applyAll g r (prior k l p t n)) (after k l (p n) (t n)) := by
  rw [after_eq,hp.common,columnFrame,prior]
  rfl

theorem frame_identity [NeZero g] [NeZero r] (p : ℕ → Pulse g r) (t : ℕ → ℝ) (n : ℕ)
    (hp : HaarExpand.Allowed dual (p n)) (hk : k ≤ g*r*r) (hl : l ≤ g*r*r) :
    Nonempty (Identity (E:=ZSpace k l g r) (num (W k l g r)) (crude g r) (t n)
      (columnFrame k l dual p t n) (columnFrame k l dual p t (n+1))) := by
  rw [frame_succ k l p t n hp]
  obtain ⟨h⟩ := column_identity _ hp hk hl (t n)
  exact pull_identity (by unfold crude; positivity) (prior k l p t n) h

end FourierSchur.HaarDynamics

end
end

-- Haar Final Trace Physical
section

/-! # Applying the truncated substitution to physical observables

Packing and conjugating are algebra homomorphisms. In particular the
pinch in the physical matrix product is the same operation as the pinch
in the defect calculation on the incident columns.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse HaarFlow
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l g r m d u : ℕ} {dual : Bool} {R v δ : ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {L : Form k l g r →ₗ[ℂ] E} {F : Frame E} {X : Form k l g r}

theorem down_pack (hx : Product dual d u X) :
    down (family k l g r) hx.pack = X := by
  apply Matrix.ext
  intro i j
  rfl

theorem matched_packet (N : NumericalAction L)
    (H : Packet k l g r →ₐ[ℂ] Module.End ℂ E)
    (hn : ∀ B : Numerical g r, H (numPacket k l B) = N.act B)
    (hd : ∀ w, H (dPacket k l g r dual w) = F.data w)
    (hf : ∀ q b a, H (xPacket k l g r q b a) = F.field q b a)
    (hs : Stage dual L m R v δ F) (hx : Product dual d u X) :
    ∃ P, Matched dual N F m R v δ d u (H hx.pack) P := by
  induction hx with
  | numerical B =>
    have he : (Product.numerical (k:=k) (l:=l) (dual:=dual) B).pack = numPacket k l B := by
      apply down_injective (family k l g r)
      rw [down_pack,down_num]
    rw [he,hn]
    exact ⟨_,.numerical B⟩
  | data w =>
    have he : (Product.data (k:=k) (l:=l) (g:=g) (r:=r) (dual:=dual) w).pack =
        dPacket k l g r dual w := by
      apply down_injective (family k l g r)
      rw [down_pack,down_d]
    rw [he,hd]
    obtain ⟨P,ho,hw,hD⟩ := hs.data w
    exact ⟨P,.data w ho hw hD⟩
  | field q b a =>
    have he : (Product.field (k:=k) (l:=l) (g:=g) (r:=r) (dual:=dual) q b a).pack =
        xPacket k l g r q b a := by
      apply down_injective (family k l g r)
      rw [down_pack,down_x]
    rw [he,hf]
    obtain ⟨P,ho,hw,hD⟩ := hs.field q b a
    exact ⟨P,.field q b a ho hw hD⟩
  | mul hx hy ih ih' =>
    obtain ⟨P,hP⟩ := ih
    obtain ⟨Q,hQ⟩ := ih'
    rw [hx.pack_mul hy,map_mul]
    exact ⟨_,.mul hP hQ⟩
  | pinch hx hu ih =>
    obtain ⟨P,hP⟩ := ih
    have he : (hx.pinch hu).pack = pinPacket k l hx.pack := by
      apply down_injective (family k l g r)
      rw [down_pack,down_pin,down_pack]
    have he' : H (pinPacket k l hx.pack) = N.pinch (H hx.pack) := by
      simp only [pinPacket,NumericalAction.pinch,map_sum,map_mul,hn]
    rw [he,he']
    exact ⟨_,.pinch hP hP.order hu⟩

abbrev pulled {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (n : ℕ) (S : U ≃ₗᵢ[ℂ] U) (M : HaarAction.Mat g r U) :=
  seedLift g r n U (applyAll g r S (act M))

theorem matched_physical (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ) (h : ℕ)
    (hs : Stage (k:=k) (l:=l) (g:=g) (r:=r) (E:=HaarAction.Space g r D.n (W k l g r))
      dual (evaluateOn (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) m R v δ
      (seeds D.n (columnFrame k l dual p t h))) (Y : Formula dual k l g r) :
    ∃ P, Matched (k:=k) (l:=l) (g:=g) (r:=r) (E:=HaarAction.Space g r D.n (W k l g r))
      dual (HaarAction.numerical (W:=W k l g r) (family k l g r).incl dual D ψ)
      (seeds D.n (columnFrame k l dual p t h)) m R v δ Y.degree Y.exposed
      (pulled (g:=g) (r:=r) (U:=W k l g r) D.n (prior k l p t h) Y.lift) P := by
  let H := ((seedLift g r D.n (W k l g r)).comp (applyAll g r (prior k l p t h))).comp
    (packetAct k l g r)
  refine matched_packet (k:=k) (l:=l) (g:=g) (r:=r) (E:=HaarAction.Space g r D.n (W k l g r))
    (L:=evaluateOn (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ)
    (HaarAction.numerical (W:=W k l g r) (family k l g r).incl dual D ψ)
    H ?_ (fun _ => rfl) (fun _ _ _ => rfl) hs Y.valid
  intro B
  have hb := congrArg (applyAll g r (prior k l p t h)) (run_num k l B)
  have he := hb.trans (apply_num (E:=W k l g r) (prior k l p t h) B)
  exact congrArg (seedLift g r D.n (W k l g r)) he

end FourierSchur.HaarDynamics

namespace FourierSchur.HaarExpand
open HaarLoops Finset
open scoped Classical
variable {k l g r d u : ℕ} {dual : Bool} {A B : ℝ} {T : WEnd k l g r}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem OnDomain.sum_bound (h : OnDomain dual d u A T) (f : WEnd k l g r →ₗ[ℂ] V)
    (hb : 0 ≤ B) (ht : ∀ Y : Formula dual k l g r, Y.degree ≤ d → Y.exposed ≤ u →
      ‖f Y.lift.trace‖ ≤ B) : ‖f T‖ ≤ A * B := by
  obtain ⟨I,hI,P,z,he,hz,hp⟩ := h
  rw [he,map_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hz hb)
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [map_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (ht _ (hp i).1 (hp i).2) (norm_nonneg _)

end FourierSchur.HaarExpand

end
end

-- Haar Trajectory Actual
section

/-! Appendix H.3. The truncated Heisenberg approximation for the actual
signed pulse sequence. Each column uses the same physical prefix, including
when the input is a coherent superposition over the design seeds. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse HaarFlow
variable {k l g r m h : ℕ} {ρ T M : ℝ}
    (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)

/-- Pass the signed identities to the nonnegative-time induction before
specializing to the invariant domain. No bounds on the field operators
enter this argument. -/
theorem column_approximation {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedSpace ℝ U] [IsScalarTower ℝ ℂ U] [NeZero g] [NeZero r]
    (incl : Register k l g r →ₗᵢ[ℂ] U) (F : ℕ → Frame (Column g r U)) (t : ℕ → ℝ)
    (hR : FullRegime m D) (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (hψ : ‖ψ‖ = 1) (hρ : 1 ≤ ρ) (hr : fullRadius m ≤ ρ)
    (h₀ : Start (k:=k) (l:=l) (g:=g) (r:=r) (E:=HaarAction.Space g r D.n U)
      dual (HaarAction.L incl dual D ψ) (seeds D.n (F 0)))
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (hs : h * (T * (1 + 8*ρ^2)) ≤ 1/2)
    (steps : ∀ i < h, Nonempty (Identity (E:=Column g r U) (num U) M
      (t i) (F i) (F (i+1)))) :
    Stage (k:=k) (l:=l) (g:=g) (r:=r) (E:=HaarAction.Space g r D.n U)
      dual (HaarAction.L incl dual D ψ) m (ρ^2) (2*ρ^2)
      (factor g M ^ h * err m g r ρ) (seeds D.n (F h)) := by
  have hi := seed_initial (k:=k) (l:=l) (g:=g) (r:=r) (U:=U)
    dual D ψ incl hR hk hl hψ hρ hr
  refine HaarFlow.approximation (k:=k) (l:=l) (g:=g) (r:=r) (h:=h)
    (E:=HaarAction.Space g r D.n U) (V:=Multi (Fin D.n) U)
    (L:=HaarAction.L incl dual D ψ) (tr:=HaarAction.trace g r D.n U)
    (HaarAction.numerical incl dual D ψ) (fun i => seeds D.n (F i)) (fun i => |t i|)
    hi h₀ hT hM (fun i ih => ⟨abs_nonneg _,ht i ih⟩) hs ?_
  intro i ih
  obtain ⟨s⟩ := steps i ih
  exact seed_step (k:=k) (l:=l) (g:=g) (r:=r) (E:=U) incl dual D ψ hM s

attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed

/-- The two coefficient bounds and the defect bound of H.3 at the end
of the physical prefix. The signs of the durations remain in the frame. -/
theorem actual_approximation [NeZero g] [NeZero r] (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hR : FullRegime m D) (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (hψ : ‖ψ‖ = 1) (hρ : 1 ≤ ρ) (hr : fullRadius m ≤ ρ)
    (hp : ∀ i < h, HaarExpand.Allowed dual (p i))
    (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T) (hs : h * (T * (1 + 8*ρ^2)) ≤ 1/2) :
    Stage (k:=k) (l:=l) (g:=g) (r:=r) (E:=HaarAction.Space g r D.n (W k l g r))
      dual (evaluateOn (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) m (ρ^2) (2*ρ^2)
      (factor g (crude g r) ^ h * err m g r ρ)
      (seeds D.n (columnFrame k l dual p t h)) := by
  refine column_approximation (k:=k) (l:=l) (g:=g) (r:=r) (U:=W k l g r)
    (m:=m) (h:=h) (ρ:=ρ) (T:=T) (M:=crude g r) dual D ψ
    (family k l g r).incl (columnFrame k l dual p t) t hR hk hl hψ hρ hr
    ?_ (by unfold crude; positivity) hT ht hs ?_
  · rw [frame_zero]
    exact seed_start (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ
  · intro i ih
    exact frame_identity (k:=k) (l:=l) (g:=g) (r:=r) (dual:=dual) p t i (hp i ih) hk hl

end FourierSchur.HaarDynamics

end
end
