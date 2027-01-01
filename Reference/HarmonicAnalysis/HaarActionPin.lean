import Reference.HarmonicAnalysis.HaarPolyWeight
import Reference.HarmonicAnalysis.HaarDesign
import Reference.HarmonicAnalysis.Oscillator

-- Haar Action Pin
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (Numerical.signs σ r).matrix i j = if i = j then sign σ i.2.1 else 0 := by sorry

theorem projection_entry (a : Fin g) (i j : Alphabet g r) :
    (projection r a).matrix i j = if i = j ∧ i.2.1 = a then 1 else 0 := by sorry

theorem num_signs (σ : Signs g) :
    num W (Numerical.signs σ r) = ∑ a, sign σ a • num W (projection r a) := by sorry

theorem pinch_signs {R : Type*} [Ring R] [Algebra ℂ R] (P : Fin g → R) (Y : R) :
    ∑ a, P a * (Y * P a) = (Fintype.card (Signs g):ℂ)⁻¹ •
      ∑ σ : Signs g, (∑ a, sign σ a • P a) * Y * (∑ b, sign σ b • P b) := by sorry

theorem pinch_mean (incl : Register k l g r →ₗᵢ[ℂ] W) (dual : Bool)
    (D : Haar.Design (g*r)) (ψ : States k l g r) (Y : Module.End ℂ (Space g r D.n W)) :
    let N := numerical incl dual D ψ
    N.pinch Y = (Fintype.card (Signs g):ℂ)⁻¹ •
      ∑ σ : Signs g, N.act (Numerical.signs σ r) * Y * N.act (Numerical.signs σ r) := by sorry

end FourierSchur.HaarAction

end
end

-- Haar Dynamics Mask
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    down (family k l g r) (numPacket k l N) = N.lift k l := by sorry

attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
set_option synthInstance.maxHeartbeats 135000

theorem run_num (N : Numerical g r) :
    run (family k l g r) (numPacket k l N) = num (family k l g r).V N := by sorry

theorem down_pin (M : Packet k l g r) :
    down (family k l g r) (pinPacket k l M) = pinchForm (down (family k l g r) M) := by sorry

theorem run_pin (M : Packet k l g r) :
    run (family k l g r) (pinPacket k l M) = pinch (run (family k l g r) M) := by sorry

variable [NormedSpace ℝ E] {A : Module.End ℂ E} (G : Flow A)

theorem evolve_num (N : Numerical g r) (t : ℝ) :
    evolve (amplify (Alphabet g r) G) (num E N) t = num E N := by sorry

theorem evolve_mul (M N : Module.End ℂ E) (t : ℝ) :
    evolve G (M * N) t = evolve G M t * evolve G N t := by sorry

theorem evolve_smul (z : ℂ) (M : Module.End ℂ E) (t : ℝ) :
    evolve G (z • M) t = z • evolve G M t := by sorry

theorem evolve_sum {ι : Type} [Fintype ι] (M : ι → Module.End ℂ E) (t : ℝ) :
    evolve G (∑ i, M i) t = ∑ i, evolve G (M i) t := by sorry

theorem evolve_pin (M : Module.End ℂ (Column g r E)) (t : ℝ) :
    evolve (amplify (Alphabet g r) G) (pinch M) t =
      pinch (evolve (amplify (Alphabet g r) G) M t) := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Flow Conjugate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (conjugate P Q T m t).Order 1 1 := by sorry

theorem conjugate_mass (P Q T : Poly dual k l g r) (m : ℕ) (hR : 0 ≤ R) (ht : 0 ≤ t) :
    (conjugate P Q T m t).mass R ≤ T.mass R * Real.exp (t * (P.mass R + Q.mass R)) := by sorry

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
    0 ≤ cost g v M t δ := by sorry

theorem Defect.conjugate (U : Flow A) (V : Flow B)
    (hp : P.Order 1 0) (hq : Q.Order 1 0)
    (hA : Defect L m R P A (2*δ)) (hB : Defect L m R Q B (2*δ))
    (hC : Defect L m R T C δ) (hb : Bounded M C)
    (hP : P.mass R ≤ 2*v) (hQ : Q.mass R ≤ 2*v) (hT : T.mass R ≤ g*v)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hv : 0 ≤ v) (hd : 0 ≤ δ) (hs : s ∈ Set.Icc 0 t) :
    Defect L m R (Poly.conjugate P Q T m s) (conjugateAct U V C s) (cost g v M t δ) := by sorry

end FourierSchur.HaarFlow

end
end

-- Haar Dynamics Field
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    down (family k l g r) (xPacket k l g r q b a) = fieldForm k l g r q b a := by sorry

theorem x_commutes (q b a : Bool) (hx : p.momentum = q ∨ a ≠ p.array) :
    xPacket k l g r q b a * hPacket k l p = hPacket k l p * xPacket k l g r q b a := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Flow Integral
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    HasDerivAt (fun s => primitive s n) (t^n) t := by sorry

theorem primitive_norm (ht : 0 ≤ t) (n : ℕ) :
    ‖(primitive t n : ℂ)‖ ≤ t * ‖((t^n : ℝ):ℂ)‖ := by sorry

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

theorem integral_order : (integral hp hq hT m t).Order 1 0 := by sorry

theorem reweight_diag (m : ℕ) (t : ℝ) :
    (diagSeries hp hq hT m 1).reweight (fun i => t ^ powerIndex hp hq hT m i) =
      diagSeries hp hq hT m t := by sorry

theorem mass_integral (hR : 0 ≤ R) (ht : 0 ≤ t) :
    (integral hp hq hT m t).mass R ≤ t * (diagSeries hp hq hT m t).mass R := by sorry

theorem initial_integral (S : Poly dual k l g r) :
    ((integral hp hq hT m 0).times S).value m = 0 := by sorry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E]

theorem reweight_deriv (L : Form k l g r →ₗ[ℂ] E) (P S : Poly dual k l g r)
    (n : P.I → ℕ) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s => L (((P.reweight (fun i => primitive s (n i))).times S).value m))
      (L (((P.reweight (fun i => t ^ n i)).times S).value m)) t := by sorry

theorem integral_deriv (L : Form k l g r →ₗ[ℂ] E) (S : Poly dual k l g r)
    (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s => L (((integral hp hq hT m s).times S).value m))
      (L (((diagSeries hp hq hT m t).times S).value m)) t := by sorry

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
    Defect L m R (Poly.integral hp hq hT m t) (X t) (t * (g * δ)) := by sorry

end FourierSchur.HaarFlow

end
end

-- Haar Trajectory Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    diag (Alphabet g r) (p.physicalH k l) := by sorry

theorem act_z : packetAct k l g r (zPacket k l p) = p.physicalZ k l := by sorry

theorem packet_post (M : Packet k l g r) :
    Post (scalarFlow k l p) (packetAct k l g r M) := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Flow Mask
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (P.mask z a b).Order d u := by sorry

theorem mass_mask (P : Poly dual k l g r) (a b : Numerical g r) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hR : 0 ≤ R) : (P.mask z a b).mass R ≤ P.mass R := by sorry

theorem value_mask (P S : Poly dual k l g r) (z : ℂ) (a b : Numerical g r) :
    L (((P.mask z a b).times S).value m) =
    (z • (L.comp (LinearMap.mulLeft ℂ (a.lift k l))))
      ((P.times ((numerical dual k l b).times S)).value m) := by sorry

theorem value_mask_initial (hp : P.Order 1 0) (hq : Q.Order 1 0) (hT : T.Order 1 1)
    (S : Poly dual k l g r) (z : ℂ) (a b : Numerical g r) :
    L ((((integral hp hq hT m 0).mask z a b).times S).value m) = 0 := by sorry

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem mask_deriv (hp : P.Order 1 0) (hq : Q.Order 1 0) (hT : T.Order 1 1)
    (S : Poly dual k l g r) (z : ℂ) (a b : Numerical g r) :
    HasDerivAt (fun s => L ((((integral hp hq hT m s).mask z a b).times S).value m))
      (L ((((diagSeries hp hq hT m t).mask z a b).times S).value m)) t := by sorry

end Poly

namespace NumericalAction
variable (N : NumericalAction L)

abbrev mask (X : Module.End ℂ E) (z : ℂ) (a b : Numerical g r) :=
  z • (N.act a * (X * N.act b))

theorem apply_mask {C : Module.End ℂ E} (h : Defect L m R P C δ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (a b : Numerical g r) (hR : 0 ≤ R) (hd : 0 ≤ δ) :
    Defect L m R (P.mask z a b) (N.mask C z a b) δ := by sorry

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
    Defect L m R ((Poly.integral hp hq hT m t).mask z a b) (X t - X 0) (t * (g * δ)) := by sorry

end NumericalAction
end FourierSchur.HaarFlow

end
end

-- Haar Trajectory
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    diag (Alphabet g r) (p.physicalH k l) * p.physicalZ k l := by sorry

theorem transport_data (t : ℝ) :
    evolve (scalarFlow k l p) (packetAct k l g r (tPacket k l p)) t =
    evolve (p.groupZ k l) (packetAct k l g r (tPacket k l p)) t := by sorry

theorem stationary (q b a : Bool) (hx : p.momentum = q ∨ a ≠ p.array) (t : ℝ) :
    evolve (scalarFlow k l p) (packetAct k l g r (xPacket k l g r q b a)) t =
      packetAct k l g r (xPacket k l g r q b a) := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Change
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    down (family k l g r) (dPacket k l g r dual w) = dataForm k l g r dual w := by sorry

theorem inverse_change : HaarExpand.V k l p * HaarExpand.U k l p = 1 := by sorry

theorem undo_change :
    HaarExpand.V k l p * HaarExpand.T' k l p * HaarExpand.U k l p =
      dataForm k l g r p.dual p.which := by sorry

theorem data_change {dual : Bool} (hp : HaarExpand.Allowed dual p) :
    ∃ a b : Numerical g r,
      tPacket k l p = numPacket k l a * dPacket k l g r dual p.which * numPacket k l b ∧
      dPacket k l g r dual p.which = numPacket k l b * tPacket k l p * numPacket k l a := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Flow Propagation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    cost g v M t δ ≤ (4*M + 2 + 8*g) * δ := by sorry

theorem cost_iterations [NeZero g] (hM : 0 ≤ M) (hv : 0 ≤ v)
    (ht : 0 ≤ t) (hd : 0 ≤ δ) (hs : t * (1 + 4*v) ≤ 1/2) :
    cost g v M t δ ≤ factor g M * δ ∧
    δ + t * (g * cost g v M t δ) ≤ factor g M * δ := by sorry

theorem growth_lower (hv : 0 ≤ v) (ht : 0 ≤ t) :
    v ≤ growth v t := by sorry

theorem poly_growth {P Q T : Poly dual k l g r}
    (hP : P.mass R ≤ 2*v) (hQ : Q.mass R ≤ 2*v) (hT : T.mass R ≤ g*v)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (ht : 0 ≤ t) (m : ℕ) :
    (Poly.conjugate P Q T m t).mass R ≤ g * (v * Real.exp (4*t*v)) := by sorry

theorem field_growth [NeZero g] {P Q T : Poly dual k l g r}
    (hp : P.Order 1 0) (hq : Q.Order 1 0) (hw : T.Order 1 1)
    (hP : P.mass R ≤ 2*v) (hQ : Q.mass R ≤ 2*v) (hT : T.mass R ≤ g*v)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (ht : 0 ≤ t) (m : ℕ) :
    v + (Poly.integral hp hq hw m t).mass R ≤ growth v t := by sorry

def Approx (dual : Bool) (L : Form k l g r →ₗ[ℂ] E) (m u : ℕ) (R w δ : ℝ)
    (A : Module.End ℂ E) : Prop :=
  ∃ P : Poly dual k l g r, P.Order 1 u ∧ P.mass R ≤ w ∧ Defect L m R P A δ

namespace Approx

theorem mono {w w' δ' : ℝ} (h : Approx dual L m u R w δ A) (hR : 0 ≤ R)
    (hw : w ≤ w') (hd : δ ≤ δ') :
    Approx dual L m u R w' δ' A := by sorry

theorem add {w : ℝ} (ha : Approx dual L m u R w δ A)
    (hb : Approx dual L m u R w δ B) :
    Approx dual L m u R (2*w) (2*δ) (A+B) := by sorry

theorem scale {w : ℝ} (h : Approx dual L m u R w δ A) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hR : 0 ≤ R) (hd : 0 ≤ δ) :
    Approx dual L m u R w δ (z • A) := by sorry

theorem sandwich {w : ℝ} (h : Approx dual L m u R w δ A)
    (N : NumericalAction L) (a b : Numerical g r) :
    Approx dual L m u R w δ (N.act a * A * N.act b) := by sorry

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NeZero g]

theorem conjugate (U : Flow A) (V : Flow B)
    (hA : Approx dual L m 0 R (2*v) (2*δ) A)
    (hB : Approx dual L m 0 R (2*v) (2*δ) B)
    (hC : Approx dual L m 1 R (g*v) δ C) (hb : Bounded M C)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hv : 0 ≤ v) (hd : 0 ≤ δ) (ht : 0 ≤ t)
    (hs : t * (1 + 4*v) ≤ 1/2) :
    Approx dual L m 1 R (g * growth v t) (factor g M * δ) (conjugateAct U V C t) := by sorry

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
    Approx dual L m 0 R (growth v t) (factor g M * δ) (X t) := by sorry

end Approx
end FourierSchur.HaarFlow

end
end

-- Haar Trajectory Field
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      z • (numPacket k l i * pinPacket k l (tPacket k l p) * numPacket k l j) := by sorry

set_option maxHeartbeats 3300000 in
theorem x_derivative (hp : ‖p.phase‖ ≤ 1) (q b a : Bool) :
    ∃ (z : ℂ) (i j : Numerical g r), ‖z‖ ≤ 1 ∧
      ∀ (x : ZSpace k l g r) (t : ℝ),
        HasDerivAt (fun s => evolve (scalarFlow k l p)
          (packetAct k l g r (xPacket k l g r q b a)) s x)
          ((z • (num (W k l g r) i * pinch (evolve (p.groupZ k l)
            (packetAct k l g r (tPacket k l p)) t) * num (W k l g r) j)) x) t := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Data
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      packetAct k l g r (dPacket k l g r p.dual w) := by sorry

theorem z_decomposition :
    zPacket k l p =
      (Complex.I * p.phase) • xPacket k l g r p.momentum false p.array +
      (Complex.I * star p.phase) • xPacket k l g r p.momentum true p.array := by sorry

theorem generator :
    p.physicalZ k l =
      (Complex.I * p.phase) • packetAct k l g r (xPacket k l g r p.momentum false p.array) +
      (Complex.I * star p.phase) • packetAct k l g r (xPacket k l g r p.momentum true p.array) := by sorry

theorem changed {dual : Bool} (hp : HaarExpand.Allowed dual p) :
    ∃ a b : Numerical g r,
      packetAct k l g r (tPacket k l p) =
        num (W k l g r) a * packetAct k l g r (dPacket k l g r dual p.which) * num (W k l g r) b ∧
      ∀ t, evolve (scalarFlow k l p) (packetAct k l g r (dPacket k l g r dual p.which)) t =
        num (W k l g r) b * evolve (p.groupZ k l) (packetAct k l g r (tPacket k l p)) t *
          num (W k l g r) a := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Flow Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Stage dual L m (ρ^2) (ρ^2) (err m g r ρ) F := by sorry

theorem Stage.mono {w ε : ℝ} (h : Stage dual L m R v δ F)
    (hR : 0 ≤ R) (hv : v ≤ w) (hd : δ ≤ ε) :
    Stage dual L m R w ε F := by sorry

def Generator (F : Frame E) (A : Module.End ℂ E) : Prop :=
  ∃ (q a : Bool) (z z' : ℂ), ‖z‖ ≤ 1 ∧ ‖z'‖ ≤ 1 ∧
    A = z • F.field q false a + z' • F.field q true a

theorem Stage.gen {A : Module.End ℂ E} (h : Stage dual L m R v δ F)
    (hR : 0 ≤ R) (hd : 0 ≤ δ) (ha : Generator F A) :
    Approx dual L m 0 R (2*v) (2*δ) A := by sorry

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
    Stage dual L m R (growth v t) (factor g M * δ) G := by sorry

end FourierSchur.HaarFlow

end
end

-- Haar Final Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (P.pinLe ho hu).Order d 0 := by sorry

theorem Poly.mass_pinLe (P : Poly dual k l g r) (ho : P.Order d u) (hu : u ≤ 1) (R : ℝ) :
    P.mass R = (P.pinLe ho hu).mass R * (g:ℝ)^u := by sorry

theorem Poly.value_pinLe_mean (P S : Poly dual k l g r) (ho : P.Order d u) (hu : u ≤ 1) :
    ((P.pinLe ho hu).times S).value m = (Fintype.card (Signs g):ℂ)⁻¹ •
      ∑ σ : Signs g, (Numerical.signs σ r).lift k l *
        (P.times ((Poly.numerical dual k l (Numerical.signs σ r)).times S)).value m := by sorry

theorem Matched.order (h : Matched dual N F m R v δ d u A P) : P.Order d u := by sorry

theorem Matched.mass [NeZero g] (h : Matched dual N F m R v δ d u A P)
    (hR : 0 ≤ R) (hv : 0 ≤ v) : P.mass R ≤ v^d * (g:ℝ)^u := by sorry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {tr : E →ₗ[ℂ] V}

theorem Matched.trace [NeZero g] (h : Matched dual N F m (ρ^2) v δ d u A P)
    (hi : Initial dual m ρ L tr) (hv : 0 ≤ v) :
    ‖tr (L (P.value m))‖ ≤ 2*((g*r:ℕ):ℝ) * (v^d * (g:ℝ)^u) := by sorry

section WeakEstimate
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {e : ℝ}

theorem norm_of_weak_complex (x y : U) (he : 0 ≤ e)
    (hw : ‖⟪x,x-y⟫_ℂ‖ ≤ e^2) : ‖x‖ ≤ ‖y‖ + e := by sorry

theorem Matched.norm_of_weak [NeZero g] {T : E →ₗ[ℂ] U}
    (h : Matched dual N F m (ρ^2) v δ d u A P)
    (hi : Initial dual m ρ L T) (hv : 0 ≤ v) (he : 0 ≤ e)
    (hw : ‖⟪T (A (L 1)),T (A (L 1)) - T (L (P.value m))⟫_ℂ‖ ≤ e^2) :
    ‖T (A (L 1))‖ ≤ 2*((g*r:ℕ):ℝ) * (v^d * (g:ℝ)^u) + e := by sorry

theorem Matched.norm_of_weak_le [NeZero g] {T : E →ₗ[ℂ] U} {d' u' : ℕ}
    (h : Matched dual N F m (ρ^2) v δ d u A P)
    (hi : Initial dual m ρ L T) (hv : 1 ≤ v) (he : 0 ≤ e) (hd : d ≤ d') (hu : u ≤ u')
    (hw : ‖⟪T (A (L 1)),T (A (L 1)) - T (L (P.value m))⟫_ℂ‖ ≤ e^2) :
    ‖T (A (L 1))‖ ≤ 2*((g*r:ℕ):ℝ) * (v^d' * (g:ℝ)^u') + e := by sorry

end WeakEstimate
end FourierSchur.HaarFlow

end
end

-- Haar Flow Iterate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    growth v t ≤ growth v T := by sorry

theorem small_step {i : ℕ} (hR : 0 < R) (hT : 0 ≤ T) (hv : v ≤ 2*R)
    (hs : h * (T * (1 + 8*R)) ≤ 1/2) (hi : i < h) {s : ℝ} (ht : s ∈ Set.Icc 0 T) :
    s * (1 + 4*v) ≤ 1/2 := by sorry

theorem weights_nonneg (hR : 0 < R) (hT : 0 ≤ T) (i : ℕ) :
    0 ≤ weights R T i := by sorry

theorem weights_upper (hR : 0 < R) (hT : 0 ≤ T) (hs : h * (T * (1 + 8*R)) ≤ 1/2) :
    ∀ i ≤ h, weights R T i ≤ 2*R := by sorry

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NeZero g]

theorem Stage.iterate (N : NumericalAction L) (F : ℕ → Frame E) (t : ℕ → ℝ)
    (hR : 0 < R) (hT : 0 ≤ T) (hM : 0 ≤ M) (hd : 0 ≤ δ)
    (ht : ∀ i < h, t i ∈ Set.Icc 0 T) (hs : h * (T * (1 + 8*R)) ≤ 1/2)
    (hstart : Stage dual L m R R δ (F 0))
    (steps : ∀ i < h, Nonempty (Step N M (t i) (F i) (F (i+1)))) :
    Stage dual L m R (2*R) (factor g M ^ h * δ) (F h) := by sorry

theorem approximation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {tr : E →ₗ[ℂ] V} {ρ : ℝ}
    (N : NumericalAction L) (F : ℕ → Frame E) (t : ℕ → ℝ)
    (hi : Initial dual m ρ L tr) (h₀ : Start dual L (F 0))
    (hT : 0 ≤ T) (hM : 0 ≤ M)
    (ht : ∀ i < h, t i ∈ Set.Icc 0 T) (hs : h * (T * (1 + 8*ρ^2)) ≤ 1/2)
    (steps : ∀ i < h, Nonempty (Step N M (t i) (F i) (F (i+1)))) :
    Stage dual L m (ρ^2) (2*ρ^2) (factor g M ^ h * err m g r ρ) (F h) := by sorry

end FourierSchur.HaarFlow

end
end

-- Haar Trajectory Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    HaarFlow.Bounded (E:=Multi I F.V) (Fintype.card I * M) (run F P) := by sorry

def crude (g r : ℕ) : ℝ := Fintype.card (Alphabet g r) * (3 * ((g*r:ℕ):ℝ))

theorem data_bound {k l g r : ℕ} [NeZero g] [NeZero r] (p : Pulse g r)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) :
    HaarFlow.Bounded (E:=ZSpace k l g r) (crude g r) (packetAct k l g r (tPacket k l p)) := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Identity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    conjugateAct (reverseFlow U) U C t = evolve U C t := by sorry

theorem left_evolution (C : Module.End ℂ E) (t : ℝ) :
    conjugateAct U (reverseFlow U) C t = evolve U C (-t) := by sorry

theorem neg_generator {F : Frame E} (h : Generator F A) : Generator F (-A) := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Final Hybrid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Q n (C^d*M) (A x) := by sorry

theorem Matched.mass_crude [NeZero g] (h : Matched dual N F m R v δ d u A P)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hC : g*v ≤ C) : P.mass R ≤ C^d := by sorry

structure Testing (N : NumericalAction L) (F : Frame E) (J : ℕ) (C : ℝ)
    (Q : ℕ → ℝ → E → Prop) : Prop extends Control N F J C Q where
  norm : ∀ {n M x}, ‖x‖ ≤ M → Q n M x
  add : ∀ {n M M' x y}, Q n M x → Q n M' y → Q n (M+M') (x+y)
  mono : ∀ {n M M' x}, Q n M x → M ≤ M' → Q n M' x

theorem test_atom (ht : Testing N F J C Q) (hC : 1 ≤ C)
    (hR : 0 ≤ R) (hd : 0 ≤ δ) (h : Defect L m R P A δ) (S : Poly dual k l g r) :
    Q n ((↑(1:ℕ):ℝ) * C^1 * δ * S.mass R) (A (L (S.value m)) - L ((P.times S).value m)) := by sorry

theorem Matched.hybrid [NeZero g] (h : Matched dual N F m R v δ d u A P)
    (ha : SignAverage N) (ht : Testing N F J C Q) (hC : 1 ≤ C)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hd : 0 ≤ δ) (hgv : g*v ≤ C)
    (hn : n+d ≤ J) (S : Poly dual k l g r) :
    Q n (d * C^d * δ * S.mass R) (A (L (S.value m)) - L ((P.times S).value m)) := by sorry

theorem Poly.value_right_empty (P : Poly dual k l g r) :
    (P.times (Poly.empty dual k l g r)).value m = P.value m := by sorry

theorem Matched.difference [NeZero g] (h : Matched dual N F m R v δ d u A P)
    (ha : SignAverage N) (ht : Testing N F d C Q) (hC : 1 ≤ C)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hd : 0 ≤ δ) (hgv : g*v ≤ C) :
    Q 0 (d * C^d * δ) (A (L 1) - L (P.value m)) := by sorry

end FourierSchur.HaarFlow

end
end

-- Haar Final Param Actual
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    FullRegime (cut L c) D := by sorry

theorem alphabet_card (g r : ℕ) :
    (Fintype.card (Alphabet g r):ℝ) = 2*((g*r:ℕ):ℝ) := by sorry

theorem loss_bounds (g r h d : ℕ) {ρ T : ℝ} (hT : 0 ≤ T) :
    1 ≤ loss g r h d ρ T ∧ (g:ℝ)*(2*ρ^2) ≤ loss g r h d ρ T ∧
    (Fintype.card (Alphabet g r):ℝ)^2 *
      (3*((g*r:ℕ):ℝ) + (2*((2*d:ℕ):ℝ) + h*(((2*d:ℕ):ℝ)*(3*((g*r:ℕ):ℝ))*T))) ≤
        loss g r h d ρ T := by sorry

theorem actual_factor [NeZero r] {S : ℝ} (hS : 240 ≤ S)
    (hs : ((g*r:ℕ):ℝ) ≤ S) :
    HaarFlow.factor g (HaarDynamics.crude g r) ≤ S^9 := by sorry

theorem weak_bound [NeZero r] (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hl : 80*a+1 ≤ L) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L)) (hh : h ≤ cap L c)
    (hd : d ≤ 2*L+2) :
    (2*((g*r:ℕ):ℝ))^2 * (loss g r h d (radius L c) (duration L c)^d)^2 * d *
      (HaarFlow.factor g (HaarDynamics.crude g r)^h *
        HaarFlow.err (cut L c) g r (radius L c)) ≤ 1 := by sorry

end FourierSchur.HaarFinalParam

end
end

-- Haar Trajectory Column
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Generator (origin k l g r p.dual) (p.physicalZ k l) := by sorry

theorem field_start (k l : ℕ) (q b a : Bool) :
    evolve (scalarFlow k l p) ((origin k l g r p.dual).field q b a) 0 =
      (origin k l g r p.dual).field q b a := by sorry

theorem column_identity [NeZero g] [NeZero r] (hp : HaarExpand.Allowed dual p)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r) (t : ℝ) :
    Nonempty (Identity (E:=ZSpace k l g r) (num (W k l g r)) (crude g r) t
      (origin k l g r dual) (after k l p t)) := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Map
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    π (masked N z i j Y) = masked (fun n => π (N n)) z i j (π Y) := by sorry

theorem map_generator {F : Frame E} {A : Module.End ℂ E} (h : Generator F A) :
    Generator (mapped π F) (π A) := by sorry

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
    Nonempty (Identity (fun n => π (N n)) M t (mapped π F) (mapped π G)) := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Nonempty (Step N M |t| F G) := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Amplify
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    replicateOp I E A x i = A (x i) := by sorry

theorem replicate_bound (A : Module.End ℂ E) {M : ℝ} (hm : 0 ≤ M)
    (h : Bounded M A) :
    Bounded (E:= Multi I E) M (replicateOp I E A) := by sorry

variable [NormedSpace ℝ E]

theorem replicate_evolve {A : Module.End ℂ E} (U : Flow A) (C : Module.End ℂ E) (s : ℝ) :
    replicateOp I E (evolve U C s) = evolve (amplify I U) (replicateOp I E C) s := by sorry

theorem replicate_compatible (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] : Compatible (V:=Multi I E) (replicateOp I E) := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Pull
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem pull_apply (A : Module.End ℂ E) (x : E) : pull P A x = P.symm (A (P x)) := by sorry

theorem pull_trans (Q : E ≃ₗᵢ[ℂ] E) (A : Module.End ℂ E) :
    pull (P.trans Q) A = pull P (pull Q A) := by sorry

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

theorem pull_compatible : Compatible (pull P) := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Seed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    seedLift g r n E (act A) = HaarAction.act n A := by sorry

theorem seed_num (n : ℕ) (N : Numerical g r) :
    seedLift g r n E (num E N) = HaarAction.act n (HaarAction.num E N) := by sorry

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  (incl : Register k l g r →ₗᵢ[ℂ] E) (dual : Bool)
  (D : Haar.Design (g*r)) (ψ : States k l g r)

theorem seed_step {M t : ℝ} {F G : Frame (Column g r E)} (hm : 0 ≤ M)
    (h : Identity (E:=Column g r E) (num E) M t F G) :
    Nonempty (Step (E:=HaarAction.Space g r D.n E)
      (HaarAction.numerical incl dual D ψ) M |t| (seeds D.n F) (seeds D.n G)) := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Passing a pulse through the previously accumulated word of unitaries. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarFlow
variable {g r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev applyAll (g r : ℕ) (P : E ≃ₗᵢ[ℂ] E) := pull (repeatU (Alphabet g r) P)

theorem apply_num (P : E ≃ₗᵢ[ℂ] E) (i : Numerical g r) :
    applyAll g r P (num E i) = num E i := by sorry

theorem map_refl (F : Frame (Column g r E)) :
    mapped (applyAll g r (LinearIsometryEquiv.refl ℂ E)) F = F := by sorry

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem apply_flow {A : Module.End ℂ E} (U : Flow A) (t : ℝ)
    (T : Module.End ℂ (Column g r E)) :
    applyAll g r (U.U t) T = evolve (amplify (Alphabet g r) U) T t := by sorry

theorem pull_identity {M t : ℝ} (hm : 0 ≤ M) (P : E ≃ₗᵢ[ℂ] E)
    {F G : Frame (Column g r E)} (h : Identity (E:=Column g r E) (num E) M t F G) :
    Nonempty (Identity (E:=Column g r E) (num E) M t
      (mapped (applyAll g r P) F) (mapped (applyAll g r P) G)) := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Start
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      evaluateOn (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ (down (family k l g r) M * X) := by sorry

theorem seed_start :
    Start (k:=k) (l:=l) (g:=g) (r:=r) (E:=HaarAction.Space g r D.n (W k l g r))
      dual (evaluateOn (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) (seeds D.n (origin k l g r dual)) := by sorry

theorem seed_initial {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (incl : Register k l g r →ₗᵢ[ℂ] U) [NeZero g] [NeZero r] {m : ℕ} {ρ : ℝ}
    (hR : HaarLoops.FullRegime m D) (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (hψ : ‖ψ‖ = 1) (hρ : 1 ≤ ρ) (hr : HaarLoops.fullRadius m ≤ ρ) :
    Initial (k:=k) (l:=l) (g:=g) (r:=r) (E:=HaarAction.Space g r D.n U)
      (V:=Multi (Fin D.n) U)
      dual m ρ (HaarAction.L (k:=k) (l:=l) (g:=g) (r:=r) (W:=U) incl dual D ψ) (HaarAction.trace g r D.n U) := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Final Slice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    slice P i j x z = P (x (z,j) i) := by sorry

theorem slice_bound (P : U ≃ₗᵢ[ℂ] U) (i j : Alphabet g r)
    (x : HaarAction.Space g r n U) : ‖slice P i j x‖ ≤ ‖x‖ := by sorry

theorem slice_trace (P : U ≃ₗᵢ[ℂ] U) (x : HaarAction.Space g r n U) :
    repeatU (Fin n) P (HaarAction.trace g r n U x) = ∑ i, slice P i i x := by sorry

theorem slice_num (P : U ≃ₗᵢ[ℂ] U) (i j : Alphabet g r) (B : Numerical g r)
    (x : HaarAction.Space g r n U) :
    slice P i j (HaarAction.act n (HaarAction.num U B) x) =
      ∑ a, B.matrix i a • slice P a j x := by sorry

theorem slice_pulled (P : U ≃ₗᵢ[ℂ] U) (i j : Alphabet g r) (A : HaarAction.Mat g r U)
    (x : HaarAction.Space g r n U) :
    slice P i j (seedLift g r n U (applyAll g r P (act A)) x) =
      ∑ a, diag (Fin n) (A i a) (slice P a j x) := by sorry

theorem slice_start (incl : Register k l g r →ₗᵢ[ℂ] U)
    (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (P : U ≃ₗᵢ[ℂ] U) (B : Numerical g r) (i j : Alphabet g r) :
    slice P i j (HaarAction.act D.n (HaarAction.num U B) (HaarAction.L incl dual D ψ 1)) =
      B.matrix i j • (WithLp.toLp 2 fun z => P (incl (OpenProduct.physical dual D ψ z))) := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Trajectory Sequence
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    prior k l p t n x = Pulse.run p t x n := by sorry

def columnFrame (k l : ℕ) (dual : Bool) (p : ℕ → Pulse g r) (t : ℕ → ℝ) (n : ℕ) :=
  mapped (applyAll g r (prior k l p t n)) (origin k l g r dual)

theorem frame_zero (k l : ℕ) (dual : Bool) (p : ℕ → Pulse g r) (t : ℕ → ℝ) :
    columnFrame k l dual p t 0 = origin k l g r dual := by sorry

theorem after_eq (k l : ℕ) (p : Pulse g r) (t : ℝ) :
    after k l p t = mapped (applyAll g r ((p.groupH k l).U t)) (origin k l g r p.dual) := by sorry

theorem frame_succ (k l : ℕ) (p : ℕ → Pulse g r) (t : ℕ → ℝ) (n : ℕ)
    (hp : HaarExpand.Allowed dual (p n)) :
    columnFrame k l dual p t (n+1) =
      mapped (applyAll g r (prior k l p t n)) (after k l (p n) (t n)) := by sorry

theorem frame_identity [NeZero g] [NeZero r] (p : ℕ → Pulse g r) (t : ℕ → ℝ) (n : ℕ)
    (hp : HaarExpand.Allowed dual (p n)) (hk : k ≤ g*r*r) (hl : l ≤ g*r*r) :
    Nonempty (Identity (E:=ZSpace k l g r) (num (W k l g r)) (crude g r) (t n)
      (columnFrame k l dual p t n) (columnFrame k l dual p t (n+1))) := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Final Trace Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    down (family k l g r) hx.pack = X := by sorry

theorem matched_packet (N : NumericalAction L)
    (H : Packet k l g r →ₐ[ℂ] Module.End ℂ E)
    (hn : ∀ B : Numerical g r, H (numPacket k l B) = N.act B)
    (hd : ∀ w, H (dPacket k l g r dual w) = F.data w)
    (hf : ∀ q b a, H (xPacket k l g r q b a) = F.field q b a)
    (hs : Stage dual L m R v δ F) (hx : Product dual d u X) :
    ∃ P, Matched dual N F m R v δ d u (H hx.pack) P := by sorry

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
      (pulled (g:=g) (r:=r) (U:=W k l g r) D.n (prior k l p t h) Y.lift) P := by sorry

end FourierSchur.HaarDynamics

namespace FourierSchur.HaarExpand
open HaarLoops Finset
open scoped Classical
variable {k l g r d u : ℕ} {dual : Bool} {A B : ℝ} {T : WEnd k l g r}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem OnDomain.sum_bound (h : OnDomain dual d u A T) (f : WEnd k l g r →ₗ[ℂ] V)
    (hb : 0 ≤ B) (ht : ∀ Y : Formula dual k l g r, Y.degree ≤ d → Y.exposed ≤ u →
      ‖f Y.lift.trace‖ ≤ B) : ‖f T‖ ≤ A * B := by sorry

end FourierSchur.HaarExpand

end
end

-- Haar Trajectory Actual
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (factor g M ^ h * err m g r ρ) (seeds D.n (F h)) := by sorry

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
      (seeds D.n (columnFrame k l dual p t h)) := by sorry

end FourierSchur.HaarDynamics

end
end
