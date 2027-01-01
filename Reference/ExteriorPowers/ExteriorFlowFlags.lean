import Reference.ExteriorPowers.ExteriorFlowAdjoint
import Reference.ExteriorPowers.ExteriorFlow
import Reference.Recursion.RecursionNodeBatch
import Reference.RowOperations.RowHalvingPaidAssembly
import Reference.Recursion.RecursionNodeTreeCost
import Reference.AlphabetCircuits.HotControl

-- Exterior Flow Flags
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coherent length checks. The strict inequality and the absolute
value apply to both signs of the second representation. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.ExteriorFlow.Physical
open Collective HaarLoops Finset
open scoped Matrix InnerProductSpace
variable {g r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : Seed (HaarAction.Mat g r E) g r} (p : Physical D)

open HaarTail (Flag Sectors)
variable [FiniteDimensional ℂ E] [CompleteSpace E] (ha : AdjointUnits p.A)
include ha

def long (b : ℕ) (a : Fin g) :=
  cutFlag (p.count a) (p.count_self ha a) ((b:ℝ)^2)

theorem long_flag (b : ℕ) (a : Fin g) : Flag (p.long ha b a) := by sorry

theorem long_commute (b : ℕ) (i j : Fin g) :
    Commute (p.long ha b i) (p.long ha b j) := by sorry

theorem long_trace (b n : ℕ) (i : Fin g) :
    Commute (p.long ha b i) (p.Y^n).trace := by sorry

def overflow (b : ℕ) : Module.End ℂ E := 1-HaarTail.keep (p.long ha b) univ.toList

theorem overflow_flag (b : ℕ) : Flag (p.overflow ha b) := by sorry

theorem overflow_commute (b : ℕ) : Commute (p.overflow ha b) p.H := by sorry

open scoped Classical in
theorem overflow_counts (b : ℕ) (x : E) (z : Fin g → ℝ)
    (n : Fin g → ℕ) (hz : ∀ i, |z i| = (n i:ℝ))
    (hx : ∀ i, p.count i x = (z i:ℂ) • x) :
    p.overflow ha b x = if ∃ i, b^2 < n i then x else 0 := by sorry

omit [CompleteSpace E] in
theorem length_vector [NeZero r] (L : ℕ) (a : Fin g) (x : E) {z : ℂ}
    {M : ℝ} (hm : 0 ≤ M) (hz : 2*(r:ℝ)^2*M ≤ ‖z‖) (hx : p.count a x = z • x) :
    M^(2*L) * ‖x‖ ≤ ‖((p.Y)^(2*L)).trace x‖ := by sorry

theorem long_bound [NeZero r] (L b : ℕ) {M : ℝ}
    (hm : 0 ≤ M) (hb : 2*(r:ℝ)^2*M ≤ (b:ℝ)^2) (i : Fin g) (x : E) :
    M^(2*L) * ‖p.long ha b i x‖ ≤ ‖(p.Y^(2*L)).trace x‖ := by sorry

theorem overflow_bound [NeZero r] (L b : ℕ) {M : ℝ}
    (hm : 0 ≤ M) (hb : 2*(r:ℝ)^2*M ≤ (b:ℝ)^2) (x : E) :
    M^(2*L) * ‖p.overflow ha b x‖ ≤ ‖(p.Y^(2*L)).trace x‖ := by sorry

end FourierSchur.ExteriorFlow.Physical

end
end

-- Exterior Flow Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The upper spectral cut of the even trace detects excessive widths.
In particular its range contains each highest vector with an excessive
ordinary or dual first coordinate and is invariant under the full block
action. This test is used only for the error estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.ExteriorFlow.Physical
open Collective HaarLoops Finset
open scoped Matrix InnerProductSpace
variable {g r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : Seed (HaarAction.Mat g r E) g r} (p : Physical D)

open HaarTail (Flag Sectors)
variable [FiniteDimensional ℂ E] [CompleteSpace E]

theorem low_bound {N : Module.End ℂ E} (h : IsSelfAdjoint N) (B : ℝ) (x : E) :
    ‖N ((1-cutFlag N h B : Module.End ℂ E) x)‖ ≤ |B| * ‖(1-cutFlag N h B : Module.End ℂ E) x‖ := by sorry

variable (ha : AdjointUnits p.A)
include ha

def wide (L : ℕ) (M : ℝ) :=
  cutFlag (p.Y^(2*L)).trace (p.trace_self ha _) (M^(2*L))

theorem wide_flag (L : ℕ) (M : ℝ) : Flag (p.wide ha L M) := by sorry

theorem wide_commute (L : ℕ) (M : ℝ) (i j : Alphabet g r) (h : group i = group j) :
    Commute (p.wide ha L M) (p.A i j) := by sorry

theorem wide_bound (L : ℕ) {M : ℝ} (hm : 0 ≤ M) (x : E) :
    M^(2*L) * ‖p.wide ha L M x‖ ≤ ‖(p.Y^(2*L)).trace x‖ := by sorry

theorem highest [NeZero r] {L : ℕ} (hL : 0 < L) {M : ℝ} (hm : 0 ≤ M)
    (i : Alphabet g r) (x : E) {z : ℂ} (hz : (r:ℝ)*M < ‖z‖)
    (hx : p.A i i x = z • x) : p.wide ha L M x = x := by sorry

end FourierSchur.ExteriorFlow.Physical

end
end

-- Exterior Flow Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Joint control of width and length on the full input, with a single
loss and no factor for the number of groups. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.ExteriorFlow.Physical
open Collective HaarLoops Finset
open scoped Matrix InnerProductSpace
variable {g r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : Seed (HaarAction.Mat g r E) g r} (p : Physical D)

theorem field_power (n : ℕ) (i j u v : Alphabet g r) :
    Commute ((p.Y^n) i j) (p.B u v) := by sorry

theorem trace_H (n : ℕ) : Commute (p.Y^n).trace p.H := by sorry

open HaarTail (Flag Sectors)
variable [FiniteDimensional ℂ E] [CompleteSpace E] (ha : AdjointUnits p.A)
include ha

theorem overflow_trace (b n : ℕ) : Commute (p.overflow ha b) (p.Y^n).trace := by sorry

theorem overflow_entry (b : ℕ) (i j : Alphabet g r) (h : group i = group j) :
    Commute (p.overflow ha b) (p.A i j) := by sorry

def bad (L b : ℕ) (M : ℝ) : Module.End ℂ E :=
  1-(1-p.overflow ha b)*(1-p.wide ha L M)

theorem both (L b : ℕ) (M : ℝ) : Commute (p.wide ha L M) (p.overflow ha b) := by sorry

theorem bad_flag (L b : ℕ) (M : ℝ) : Flag (p.bad ha L b M) := by sorry

theorem bad_H (L b : ℕ) (M : ℝ) : Commute (p.bad ha L b M) p.H := by sorry

theorem bad_entry (L b : ℕ) (M : ℝ) (i j : Alphabet g r) (h : group i = group j) :
    Commute (p.bad ha L b M) (p.A i j) := by sorry

theorem bad_highest [NeZero r] {L b : ℕ} (hL : 0 < L) {M : ℝ} (hm : 0 ≤ M)
    (i : Alphabet g r) (x : E) {z : ℂ} (hz : (r:ℝ)*M < ‖z‖)
    (hx : p.A i i x = z • x) : p.bad ha L b M x = x := by sorry

theorem bad_overflow {L b : ℕ} {M : ℝ} (x : E) (ho : p.overflow ha b x = x) :
    p.bad ha L b M x = x := by sorry

theorem bad_bound [NeZero r] (L b : ℕ) {M : ℝ}
    (hm : 0 ≤ M) (hb : 2*(r:ℝ)^2*M ≤ (b:ℝ)^2) (x : E) :
    M^(2*L) * ‖p.bad ha L b M x‖ ≤ ‖(p.Y^(2*L)).trace x‖ := by sorry

end FourierSchur.ExteriorFlow.Physical

end
end

-- Exterior Flow Guard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reversibility and coherent application of the length check. The
joint spectral test is only needed for the mathematical error. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.ExteriorFlow.Physical
open Collective HaarLoops Finset
open scoped Matrix InnerProductSpace
variable {g r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : Seed (HaarAction.Mat g r E) g r} (p : Physical D)

open HaarTail (Flag Sectors)
variable [FiniteDimensional ℂ E] [CompleteSpace E] (ha : AdjointUnits p.A)
include ha
variable (hb : AdjointUnits p.B)

omit ha in
theorem phase_commute {P : Module.End ℂ E} (h : Commute P p.H) (t : ℝ) (x : E) :
    P (phase p.hamilton t x) = phase p.hamilton t (P x) := by sorry

def step (t : ℝ) := rotation p.hamilton (p.self ha hb) (-t)

theorem step_neg (t : ℝ) : p.step ha hb (-t) = (p.step ha hb t).symm := by sorry

theorem overflow_step (b : ℕ) (t : ℝ) (x : E) :
    p.overflow ha b (p.step ha hb t x) = p.step ha hb t (p.overflow ha b x) := by sorry

theorem bad_step (b L : ℕ) (M t : ℝ) (x : E) :
    p.bad ha L b M (p.step ha hb t x) = p.step ha hb t (p.bad ha L b M x) := by sorry

def checked (b : ℕ) (t : ℝ) : E ≃ₗᵢ[ℂ] E where
  toLinearMap := HaarTail.guarded (p.overflow ha b) (p.step ha hb t)
  invFun := HaarTail.guarded (p.overflow ha b) (p.step ha hb (-t))
  left_inv := (p.overflow_flag ha b).guarded_inverse (p.overflow_step ha hb b t)
    _ (fun x => by rw [step_neg,LinearIsometryEquiv.symm_apply_apply])
  right_inv := (p.overflow_flag ha b).guarded_inverse (p.overflow_step ha hb b (-t))
    _ (fun x => by rw [step_neg,LinearIsometryEquiv.apply_symm_apply])
  norm_map' := (p.overflow_flag ha b).guarded_norm (p.overflow_step ha hb b t)

theorem checked_branches (b : ℕ) (t : ℝ) (x : E) :
    (p.overflow ha b x = 0 → p.checked ha hb b t x = p.step ha hb t x) ∧
    (p.overflow ha b x = x → p.checked ha hb b t x = x) := by sorry

theorem checked_inverse (b : ℕ) (t : ℝ) : p.checked ha hb b (-t) = (p.checked ha hb b t).symm := by sorry

theorem checked_error (b : ℕ) (t : ℝ) (x : E) :
    ‖p.checked ha hb b t x - p.step ha hb t x‖ ≤ 2*‖p.overflow ha b x‖ := by sorry

end FourierSchur.ExteriorFlow.Physical

end
end

-- Exterior Flow Markov
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common tail estimate for the simultaneous spectral event as well
as the length check alone. The cutoff is HaarTail.capacity. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.ExteriorFlow.Physical
open Collective HaarLoops Finset
open scoped Matrix InnerProductSpace
variable {g r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : Seed (HaarAction.Mat g r E) g r} (p : Physical D)

open HaarFinalParam
open HaarTail (capacity capacity_sufficient compare_seed compare_reference)
open FockUnitary (Multi)
open HaarDynamics (diag)
variable {I : Type*} {n L c : ℕ} {a A : ℝ}

def NormBound (S : Module.End ℂ E) (x : I → Multi (Fin n) E) (b : ℝ) :=
  let v := fun i => diag (Fin n) S (x i)
  (Summable fun i => ‖v i‖^2) ∧ Real.sqrt (∑' i, ‖v i‖^2) ≤ b

theorem compare {Q S : Module.End ℂ E} {x : I → Multi (Fin n) E} {m b : ℝ}
    (hm : 0 < m) (ht : ∀ v, m * ‖Q v‖ ≤ ‖S v‖)
    (hy : NormBound S x b) : NormBound Q x (b/m) := by sorry

theorem markov {Q : Module.End ℂ E} {x : I → Multi (Fin n) E}
    (hL : 240 ≤ L) (hl : Real.exp (A+4*a) ≤ L)
    (ht : ∀ v, ((L:ℝ)^degree c)^(2*L) * ‖Q v‖ ≤ ‖(p.Y^(2*L)).trace v‖)
    (hy : NormBound (p.Y^(2*L)).trace x (Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^L)) :
    NormBound Q x (Real.exp (-(A*L))) := by sorry

variable [NeZero r] [FiniteDimensional ℂ E] [CompleteSpace E]
    (ha : AdjointUnits p.A) (hb : AdjointUnits p.B)

theorem errors {x : I → Multi (Fin n) E}
    (hL : 240 ≤ L) (hl : Real.exp (A+4*a) ≤ L)
    (hy : NormBound (p.Y^(2*L)).trace x (Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^L)) :
    let b := capacity r L c
    let δ := Real.exp (-(A*L))
    NormBound (p.bad ha L b ((L:ℝ)^degree c)) x δ ∧
    NormBound (p.overflow ha b) x δ ∧
    ∀ u, NormBound ((p.checked ha hb b u).toLinearEquiv.toLinearMap -
      (p.step ha hb u).toLinearEquiv.toLinearMap) x (2*δ) := by sorry

end FourierSchur.ExteriorFlow.Physical

end
end

-- Exterior Flow Guarded
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The concrete length check error and joint width and length bound.
The duration of the additional pulse may be arbitrary. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorFlow
open Collective HaarLoops ExteriorHaar Finset
open scoped Matrix InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ} {hg : ∃ b : ℕ, g = 2^b}

open HaarFinalParam
open Physical (NormBound)
variable {L c K D j h : ℕ} {a C A : ℝ}

def states (dual : Bool) (dist : Haar.Design (g*r)) (p : ℕ → Choice) (t : ℕ → ℝ)
    (h : ℕ) (ψ : States k l g r) : FockUnitary.Multi (Fin dist.n) (W k l g r) :=
  WithLp.toLp 2 (trajectory dual dist p t h ψ)

theorem schedule_errors {I : Type*}
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → Choice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero (g*r) := HaarDynamics.chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hj : j ≤ D) (hk : k ≤ K) (hm : l ≤ K) (hk' : k ≤ j*D) (hm' : l ≤ j*D)
    (hh : h ≤ cap L c) (hx : HasSum (fun i => ‖x i‖^2) 1)
    (ht : ∀ i < h, |t i| ≤ duration L c)
    (q : Choice) (hA : Real.exp (A+4*(a+1)) ≤ L) :
    let op := install k l r (HaarDynamics.chosen_count hg) dual q
    let ha' : AdjointUnits op.A := install_data q dual
    let hb' : AdjointUnits op.B := install_field q dual
    let b := HaarTail.capacity r L c
    let δ := Real.exp (-(A*L))
    let v := fun i => states dual dist p t h (x i)
    NormBound (op.bad ha' L b ((L:ℝ)^degree c)) v δ ∧
    NormBound (op.overflow ha' b) v δ ∧
    ∀ u, NormBound ((op.checked ha' hb' b u).toLinearEquiv.toLinearMap -
      (op.step ha' hb' u).toLinearEquiv.toLinearMap) v (2*δ) := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Flow Signed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Connection to the original letters and the physical forward and
inverse calls. The sign of time is explicit throughout. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorFlow
open Collective HaarLoops ExteriorHaar Finset
open scoped Matrix InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ} {hg : ∃ b : ℕ, g = 2^b}

theorem installed_step (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (v : Choice)
    (t : ℝ) (x : W k l g r) :
    (install k l r hg dual v).step (install_data v dual) (install_field v dual) t x =
      pulseOp (generator k l g r dual v) t x := by sorry

theorem checked_apply (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (v : Choice)
    (b : ℕ) (t : ℝ) (x : W k l g r) :
    let op := install k l r hg dual v
    let ha : AdjointUnits op.A := install_data v dual
    let hb : AdjointUnits op.B := install_field v dual
    op.checked ha hb b t x =
      pulseOp (generator k l g r dual v) t (x-op.overflow ha b x) + op.overflow ha b x := by sorry

theorem count_preserved (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (v : Choice)
    (a : Fin g) (t : ℝ) (x : W k l g r) :
    let N := (install k l r hg dual v).count a
    let U := pulseOp (generator k l g r dual v) t
    N (U x) = U (N x) := by sorry

open scoped Classical in
theorem checked_counts (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (v : Choice)
    (b : ℕ) (t : ℝ) (x : W k l g r) (z : Fin g → ℝ) (n : Fin g → ℕ)
    (hz : ∀ i, |z i| = (n i:ℝ))
    (hx : ∀ i, (install k l r hg dual v).count i x = (z i:ℂ) • x) :
    (install k l r hg dual v).checked (install_data v dual) (install_field v dual) b t x =
      if ∃ i, b^2 < n i then x else pulseOp (generator k l g r dual v) t x := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Flow Safe
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! On the complement of the joint event, every diagonal data unit
is bounded by r times the moment scale. All descendants of an excessive
highest vector in the within-group representation are excluded. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.ExteriorFlow.Physical
open Collective HaarLoops Finset
open scoped Matrix InnerProductSpace
variable {g r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : Seed (HaarAction.Mat g r E) g r} (p : Physical D)

open HaarTail (Flag Sectors)
variable [FiniteDimensional ℂ E] [CompleteSpace E]

theorem discard {N P : Module.End ℂ E} (hn : IsSelfAdjoint N) (hp : Flag P)
    {B : ℝ} (hb : 0 ≤ B) (he : ∀ b : ℝ, B < |b| → ∀ x : E, N x = (b:ℂ) • x → P x = x)
    (y : E) (hy : P y = 0) : ‖N y‖ ≤ B * ‖y‖ := by sorry

variable (ha : AdjointUnits p.A)
include ha

theorem safe_diagonal [NeZero r] {L b : ℕ} (hL : 0 < L) {M : ℝ} (hm : 0 ≤ M)
    (x : E) (hx : p.bad ha L b M x = 0) (i : Alphabet g r) :
    ‖p.A i i x‖ ≤ (r:ℝ)*M*‖x‖ := by sorry

theorem safe_number [NeZero r] {L b : ℕ} (hL : 0 < L) {M : ℝ} (hm : 0 ≤ M)
    (x : E) (hx : p.bad ha L b M x = 0) (a : Fin g) :
    ‖p.count a x‖ ≤ 2*(r:ℝ)^2*M*‖x‖ := by sorry

theorem safe_length {L b : ℕ} {M : ℝ} (x : E) (hx : p.bad ha L b M x = 0) :
    p.overflow ha b x = 0 := by sorry

def cyclic (p : Physical D) (v : E) : Submodule ℂ E :=
  sInf {U : Submodule ℂ E | v ∈ U ∧
    ∀ i j, group i = group j → ∀ y ∈ U, p.A i j y ∈ U}

theorem excludes_cyclic [NeZero r] {L b : ℕ} (hL : 0 < L) {M : ℝ} (hm : 0 ≤ M)
    (i : Alphabet g r) (v : E) {z : ℂ} (hz : (r:ℝ)*M < ‖z‖) (hv : p.A i i v = z • v) :
    p.cyclic v ≤ LinearMap.ker (1-p.bad ha L b M) := by sorry

end FourierSchur.ExteriorFlow.Physical

end
end

-- Exterior Flow Short
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Appendix I with the full length range of Lemma 7.4. The only width
constraint is built into States. The reference index can be arbitrary.
The hypotheses on g,r are supplied by (7.2) in moment_estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorFlow
open Collective HaarLoops ExteriorHaar Finset
open scoped Matrix InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ} {hg : ∃ b : ℕ, g = 2^b}

open HaarFinalParam
variable {L c h : ℕ} {a C : ℝ}

theorem short_moments {I : Type*} [NeZero g] [NeZero r]
    (hg : ∃ b : ℕ, g = 2^b)
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → Choice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*a+1 ≤ L)
    (hs₀ : 4*cut L c ≤ g*r) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hC : 128*a ≤ C) (hd : dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hk : k ≤ g*r*r) (hm : l ≤ g*r*r)
    (hh : h ≤ cap L c) (hx : HasSum (fun i => ‖x i‖^2) 1)
    (ht : ∀ i < h, |t i| ≤ duration L c) :
    let test := fun (A : Module.End ℂ (W k l g r)) (b : ℝ) =>
      let y := fun i => WithLp.toLp 2 (fun z => A (trajectory dual dist p t h (x i) z))
      (Summable fun i => ‖y i‖^2) ∧ Real.sqrt (∑' i, ‖y i‖^2) ≤ b
    let M := fun n : ℕ => Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^n
    (∀ (q : Choice) (ps : List Choice), ps.length+1 ≤ L+1 →
      test (bracketList k l g r dual q ps) (M (ps.length+1))) ∧
    (∀ q : Choice, test ((pinch group (T k l g r dual q))^(2*L)).trace (M L)) := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Flow Terms
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reusing the fixed 128 trees of Algorithm 7.1 with the four exterior
phases. The substitution sends the real channel to P₃-P₁ and the
imaginary channel to P₀-P₂. The relative factor 4 is exact. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open Fock FockWords Collective PaddedPhysical GridSymbol
open HaarDynamics (PulseChoice)
open ExteriorPulse (pulse ratio ratio_four turn)
open scoped Classical
variable {S : Type*} {g r : ℕ}

def choice (q : PulseChoice) : Choice :=
  (q.1,q.2.1,if q.2.2.1 then (if q.2.2.2 then 2 else 1)
    else (if q.2.2.2 then 3 else 0))

def reverse (q : PulseChoice) := q.2.2.1 && !q.2.2.2

def signed {R : Type*} [Neg R] (q : PulseChoice) (x : R) : R :=
  if reverse q then -x else x

theorem signed_abs (q : PulseChoice) (x : ℝ) : |signed q x| = |x| := by sorry

def labels (A B : ExteriorPulse.Units S g r) (q : PulseChoice) :=
  signed q (pulse (if q.1 then B else A) q.2.1 (choice q).2.2)

variable (A B : ExteriorPulse.Units S g r)
theorem real_part (i a : Bool) :
    realValue (labels A B) i a = ratio • ExteriorPulse.re (if i then B else A) a := by sorry

theorem imag_part (i a : Bool) :
    imagValue (labels A B) i a = ratio • ExteriorPulse.im (if i then B else A) a := by sorry

theorem even_part (i : Bool) :
    evenValue (labels A B) i = (ratio*ratio) • ExteriorPulse.quadratic (if i then B else A) false := by sorry

theorem odd_part (i : Bool) :
    oddValue (labels A B) i = (ratio*ratio) • ExteriorPulse.quadratic (if i then B else A) true := by sorry

theorem trees (inv : Bool) :
    quarticEval (PaddedPhysical.terms inv) (labels A B) =
      (4:ℂ) • (if inv then -ExteriorPulse.quartic A B else ExteriorPulse.quartic A B) := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Vacuum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The signed word used in the actual numerical schedule, evaluated
on the normalized alternating tensor. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open Fock FockWords Collective GridSymbol
open PaddedPhysical (invert polarity paddedTarget)
open ExteriorPulse (representation initial interaction)
open scoped Classical
variable {S : Type*} [DecidableEq S] {g r : ℕ}

def fields (g r : ℕ) (s t : Finset S) (d : Bool) :=
  labels (representation g r s false) (representation g r t d)

theorem vacuum (hr : r ≠ 0) (s t : Finset S) (hst : Disjoint s t) (d : Bool)
    (y : ℝ) (v : WordSpace S (Letters g r)) :
    act (quarticEval (PaddedPhysical.terms (invert d y)) (fields g r s t d))
      (initial g r v) =
      initial g r ((4:ℂ) • (((-Complex.I)*polarity y) • paddedTarget s t d v)) := by sorry

theorem quarter_step (t : ℝ) : 4*(t/2)^4 = t^4/4 := by sorry

theorem recovered (y : ℝ) (n : ℕ) (hn : 0 < n) :
    ((4*n:ℕ):ℝ)*(4*(PaddedTime.scale y n/2)^4) = |y| := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Dynamical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exact finite-dimensional flows for the substituted pulse grid.
All seeds share the same rotation and sign. -/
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

def rate (q : PulseChoice) : ℝ := if reverse q then 1 else -1

def slope (q : PulseChoice) := (rate q * Complex.I : ℂ)

theorem move_time (q : PulseChoice) (s : ℝ) : s * rate q = -(signed q s) := by sorry

theorem slope_norm (q : PulseChoice) : ‖slope q‖ = 1 := by sorry

theorem slope_smul {R : Type} [AddCommGroup R] [Module ℂ R] (q : PulseChoice) (Y : R) :
    slope q • Y = signed q ((-Complex.I) • Y) := by sorry

section General
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E]

def motions (n : ℕ) (X : PulseChoice → Module.End ℂ E)
    (F : ∀ i, FockUnitary.Flow (E:=E) (X i)) :
    Duhamel.Flow (E:=Multi (Fin n) E) (fun i => replicateOp (Fin n) E (X i)) :=
  PaddedPhysical.ampFlow n (AlgHom.id ℂ (Module.End ℂ E)) X F
    (fun i Q x s => by
      have he := (F i).deriv x s
      rw [← (F i).commute] at he
      exact PaddedPhysical.deriv_under_linear Q he)

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem nest_map (n : ℕ) (X : Choice → Module.End ℂ E) (w : List PulseChoice)
    (j : PulseChoice) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      Duhamel.nest (fun i => replicateOp (Fin n) E (slope i • X (choice i))) w j =
      z • replicateOp (Fin n) E (Duhamel.nest X (w.map choice) (choice j)) := by sorry

end General

abbrev Total (k l g r n : ℕ) := Multi (Fin n) (W k l g r)

def gen (k l g r : ℕ) (dual : Bool) (q : PulseChoice) : Module.End ℂ (W k l g r) :=
  slope q • H k l g r dual (choice q)

def motion (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (q : PulseChoice) :
    FockUnitary.Flow (E:=W k l g r) (gen k l g r dual q) :=
  ExteriorFlow.flow _ (actual_self k l r hg dual (choice q)) (rate q)

def multiGen (k l g r n : ℕ) (dual : Bool) (i : PulseChoice) :=
  replicateOp (Fin n) (W k l g r) (gen k l g r dual i)

def grid (k l r n : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) :
    Duhamel.Flow (E:=Total k l g r n) (multiGen k l g r n dual) :=
  motions (E:=W k l g r) n (gen k l g r dual) (motion k l r hg dual)

theorem grid_apply (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (q : PulseChoice)
    (s : ℝ) (x : Total k l g r n) (z : Fin n) :
    (grid k l r n hg dual).P q s x z =
      phase (generator k l g r dual (choice q)) (-(signed q s)) (x z) := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Pull
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every partial numerical word traverses exactly the selected signed
trajectory, including an inverse word in the Duhamel expansion. -/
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

open FourierSchur.Pulse (Word reverseWord)
variable {hg : ∃ b : ℕ, g = 2^b}

def orders (j : PulseChoice) (w : FourierSchur.Pulse.Word PulseChoice) (i : ℕ) :=
  choice (backwards j w i).1

def intervals (j : PulseChoice) (w : FourierSchur.Pulse.Word PulseChoice) (u : ℝ) (i : ℕ) :=
  signed (backwards j w i).1 (times j w u i)

theorem congr_run {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (K : Choice → Op E) (p q : ℕ → Choice) (t s : ℕ → ℝ)
    (x : E) (h : ℕ) (hp : ∀ i < h, p i = q i) (ht : ∀ i < h, t i = s i) :
    run (K ∘ p) t x h = run (K ∘ q) s x h := by sorry

theorem pull_entry (hg : ∃ b : ℕ, g = 2^b) (d : Bool) (j : PulseChoice)
    (w : FourierSchur.Pulse.Word PulseChoice) (u : ℝ) (x : Total k l g r n) (z : Fin n) :
    Duhamel.pull (E:=Total k l g r n) (grid k l r n hg d) w u x z =
      run (generator k l g r d ∘ orders j w) (intervals j w u) (x z) w.length := by sorry

theorem nest_list (k l g r : ℕ) (d : Bool) (j : Choice) (w : List Choice) :
    Duhamel.nest (H k l g r d) w j = bracketList k l g r d j w := by sorry

theorem nest_norm (d : Bool) (w : List PulseChoice) (j : PulseChoice)
    (x : Total k l g r n) :
    ‖Duhamel.nest (multiGen k l g r n d) w j x‖ =
      ‖diag (Fin n) (bracketList k l g r d (choice j) (w.map choice)) x‖ := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Tests
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The pointwise hypothesis of the degree-four Duhamel estimate, with
the exact retained seed and full exterior register. -/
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

open FourierSchur.Pulse (Word)
variable {hg : ∃ b : ℕ, g = 2^b}

def ready (dual : Bool) (D : Haar.Design (g*r)) (x : States k l g r) :
    Total k l g r D.n := WithLp.toLp 2 (seed dual D x)

theorem conditions [NeZero g] [NeZero r] (hg : ∃ b : ℕ, g = 2^b) (dual : Bool)
    (D : Haar.Design (g*r)) (ψ : States k l g r) (u : ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*a+1 ≤ L)
    (hs₀ : 4*cut L c ≤ g*r) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hC : 128*a ≤ C) (hD : D.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hψ : ‖ψ‖ = 1) :
    DuhamelRemainder.Moment (E:=Total k l g r D.n) (grid k l r D.n hg dual) L (L^c)
      (((L:ℝ)^(degree c))⁻¹) (Real.exp ((4*a)*L)) ((L:ℝ)^(degree c)) u
      (ready dual D ψ) := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Apply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual forward pulses on all seed branches. Prefix bounds involve
only the ideal intermediate vector, never the simulation error. -/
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

open FourierSchur.Pulse (reverseWord charge)
open PaddedPhysical (schedule prefix_budget)
open HaarTail (capacity capacity_sufficient compare_seed)

theorem reverse_evolution (hg : ∃ b : ℕ, g = 2^b) (d : Bool) (w : FourierSchur.Pulse.Word PulseChoice) (u : ℝ) :
    Duhamel.evolve (E:=Total k l g r n) (grid k l r n hg d) (reverseWord w) u = Duhamel.pull (E:=Total k l g r n) (grid k l r n hg d) w u := by sorry

theorem evolve_entry (hg : ∃ b : ℕ, g = 2^b) (d : Bool) (j : PulseChoice) (w : FourierSchur.Pulse.Word PulseChoice) (u : ℝ)
    (x : Total k l g r n) (z : Fin n) :
    Duhamel.evolve (E:=Total k l g r n) (grid k l r n hg d) w u x z =
      run (generator k l g r d ∘ orders j (reverseWord w)) (intervals j (reverseWord w) u)
        (x z) w.length := by sorry

theorem prefix_error [NeZero g] [NeZero r] (hg : ∃ b : ℕ, g = 2^b) (dual : Bool)
    (D : Haar.Design (g*r)) (ψ : States k l g r) (u : ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*a+1 ≤ L)
    (hs₀ : 4*cut L c ≤ g*r) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hC : 128*a ≤ C) (hD : D.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hψ : ‖ψ‖ = 1)
    (w : FourierSchur.Pulse.Word PulseChoice) (hw : w.length ≤ L^c)
    (ht : |u| * FourierSchur.Pulse.charge id w ≤ duration L c)
    (q : PulseChoice) (hA : Real.exp (A+4*a) ≤ L) :
    let op := install k l r hg dual (choice q)
    let ha' : Collective.AdjointUnits op.A := install_data (choice q) dual
    let x := Duhamel.evolve (E:=Total k l g r D.n) (grid k l r D.n hg dual)
        w u (ready dual D ψ)
    ‖diag (Fin D.n) (op.bad ha' L (capacity r L c) ((L:ℝ)^degree c)) x‖ ≤ Real.exp (-(A*L)) := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Embedding
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The finite exterior register over the width-constrained word
pair embeds in the algebraic space of words and exterior slots. -/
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

open ExteriorPulse (Bank)
open PaddedPhysical (Sites DataWord joined wordsIn site_coord join_updateL join_updateR
  sitesL sitesR sites_disjoint allSites full)
open Fock (Vec act basis act_sum act_neg)
open FockWords (wordUnits)
open Tableaux WordCasimir Collective

abbrev Register (k l g r : ℕ) := ExteriorPulse.Joint (Sites k l) g r

def merge (k l g r : ℕ) : W k l g r →ₗ[ℂ] Vec (Register k l g r) where
  toFun v := Finsupp.equivFunOnFinite.symm (fun b =>
    wordsIn k l g r (v ((),b.2)) b.1)
  map_add' x y := by
    ext b
    simp [Finsupp.equivFunOnFinite]
  map_smul' c x := by
    ext b
    simp [Finsupp.equivFunOnFinite]

theorem merge_coord (v : W k l g r) (x : DataWord k l g r) (b : Bank g r) :
    merge k l g r v (x,b) = (v ((),b)).val ((joined k l g r).symm x) := by sorry

theorem merge_injective (k l g r : ℕ) : Function.Injective (merge k l g r) := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Orbit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The target orbit is traversed four times as fast. One copy uses a
halved pulse word, repeated four times as often. -/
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

open PaddedPhysical (orbit skewBlock orbit_deriv deriv_under_linear pulse_repeat orbit_end)
open PaddedPhysical (blockHamiltonian)

def readyMap (k l : ℕ) (dual : Bool) (D : Haar.Design (g*r)) :
    States k l g r →ₗ[ℂ] Total k l g r D.n :=
  measuredAction dual D (fun _ => 0) (fun _ => 0) 0 1

theorem readyMap_apply (dual : Bool) (D : Haar.Design (g*r)) (x : States k l g r) :
    readyMap k l dual D x = ready dual D x := by sorry

def ideal (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ) (x : States k l g r) (t : ℝ) :
    Total k l g r D.n :=
  ready dual D (orbit dual y x (4*t))

theorem ideal_zero (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ) (x : States k l g r) :
    ideal dual D y x 0 = ready dual D x := by sorry

theorem ideal_deriv (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ)
    (x : States k l g r) (t : ℝ) :
    HasDerivAt (ideal dual D y x)
      (ready dual D ((4:ℂ) • (skewBlock k l (g*r) dual y (orbit dual y x (4*t))))) t := by sorry

theorem ideal_end (dual : Bool) (y : ℝ) (n : ℕ) (hn : 0 < n) (x : States k l g r) :
    (fun z => orbit dual y z (4*(PaddedTime.scale y n/2)^4))^[4*n] x =
      QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y x := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Data Words
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two collective data representations, including the negative
transpose on the second word. -/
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

open ExteriorPulse (Bank)
open PaddedPhysical (Sites DataWord joined wordsIn site_coord join_updateL join_updateR
  sitesL sitesR sites_disjoint allSites full)
open Fock (Vec act basis act_sum act_neg)
open FockWords (wordUnits)
open Tableaux WordCasimir Collective

theorem merge_left (i j : FockBasis.Alphabet g r) (v : W k l g r) :
    merge k l g r (onData _ (States k l g r) (HaarPair.leftOp (full g r i) (full g r j)) v) =
      act (wordUnits _ (sitesL k l) i j) (merge k l g r v) := by sorry

theorem merge_right (i j : FockBasis.Alphabet g r) (v : W k l g r) :
    merge k l g r (onData _ (States k l g r) (HaarPair.rightOp (full g r i) (full g r j)) v) =
      act (wordUnits _ (sitesR k l) i j) (merge k l g r v) := by sorry

theorem merge_ops (w : Bool) (i j : FockBasis.Alphabet g r) (v : W k l g r) :
    merge k l g r
      (onData _ (States k l g r)
        (HaarPair.ops k l (2*(g*r)) (g*r) w (full g r i) (full g r j)) v) =
      act (wordUnits _ (allSites k l w) i j) (merge k l g r v) := by sorry

theorem merge_collective (dual w : Bool) (i j : FockBasis.Alphabet g r) (v : W k l g r) :
    merge k l g r
      (onData _ (States k l g r)
        (HaarPulse.collective k l g r dual w (letterIndex (split.symm i))
          (letterIndex (split.symm j))) v) =
      act ((if w then ExteriorPulse.representation g r (sitesR k l) dual
        else ExteriorPulse.representation g r (sitesL k l) false) i j) (merge k l g r v) := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Field Groups Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Moving the word basis on every exterior fiber. The routing operator
is the one used for literal group counts, now with the four-phase matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarTrace Finset Collective
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ}

open HaarPulse (Pulse collective)
open HaarTail (routeBasis routeBasis_inner)
open PulseGrid (backBasis)
open ExteriorFlow (mix Choice)

def routing (r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (d : Bool) (v : Choice) : Pulse g r :=
  ⟨d,v.1,v.2.1,false,ExteriorPulse.turn v.2.2,mix r hg v⟩

def route (k l : ℕ) (p : Pulse g r) : Module.End ℂ (W k l g r) :=
  onData (Register g r) (States k l g r) (routeBasis k l p)

def unroute (k l : ℕ) (p : Pulse g r) : Module.End ℂ (W k l g r) :=
  onData (Register g r) (States k l g r) (backBasis k l p)

theorem route_at (p : Pulse g r) (x : W k l g r) (z : Register g r) :
    route k l p x z = routeBasis k l p (x z) := by sorry

theorem unroute_at (p : Pulse g r) (x : W k l g r) (z : Register g r) :
    unroute k l p x z = backBasis k l p (x z) := by sorry

theorem unroute_route (p : Pulse g r) (x : W k l g r) : unroute k l p (route k l p x) = x := by sorry

theorem route_unroute (p : Pulse g r) (x : W k l g r) : route k l p (unroute k l p x) = x := by sorry

theorem route_preserves (p : Pulse g r) (x y : W k l g r) :
    ⟪route k l p x,route k l p y⟫_ℂ = ⟪x,y⟫_ℂ := by sorry

def standardData (k l g r : ℕ) (d w : Bool) : Family k l g r :=
  fun i j => onData (Register g r) (States k l g r)
    (collective k l g r d w (letterIndex i) (letterIndex j))

theorem route_data (p : Pulse g r) (i j : Alphabet g r) (x : W k l g r) :
    standardData k l g r p.dual p.which i j (route k l p x) =
      route k l p (movedData k l p.dual p.which p.change i j x) := by sorry

theorem route_local_field (k l : ℕ) (p : Pulse g r) (q : Bool) (γ : Fin g)
    (i j : ExteriorPulse.Row r) : Commute (route k l p) (localField k l r q γ i j) := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Auxiliary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Auxiliary sites are untouched by the change of the data-word
coordinates. Both normalized C actions use the same alternating rows. -/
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

open ExteriorPulse (Bank)
open PaddedPhysical (Sites DataWord joined wordsIn site_coord join_updateL join_updateR
  sitesL sitesR sites_disjoint allSites full)
open Fock (Vec act basis act_sum act_neg)
open FockWords (wordUnits)
open Tableaux WordCasimir Collective

open ExteriorPulse (site site_star site_basis Slot Row)
open Fock (adjoint_pairing pairing act_star act_smul)

theorem aux_coord {X : Type} (s : Slot (Bool × Fin g) r) (i j : Row r)
    (x : X) (b : Bank g r) (z : Vec (X × Bank g r)) :
    act (site X s i j) z (x,b) =
      if i = b s then z (x,Function.update b s j) else 0 := by sorry

theorem aux_site (s : Slot (Bool × Fin g) r) (i j : Row r)
    (v : W k l g r) (b : Bank g r) :
    fibersAux (States k l g r) (site Unit s i j) v ((),b) =
      if i = b s then v ((),Function.update b s j) else 0 := by sorry

theorem merge_site (s : Slot (Bool × Fin g) r) (i j : Row r) (v : W k l g r) :
    merge k l g r (fibersAux (States k l g r) (site Unit s i j) v) =
      act (site (DataWord k l g r) s i j) (merge k l g r v) := by sorry

theorem merge_C (γ : Bool × Fin g) (i j : Row r) (v : W k l g r) :
    merge k l g r (pair 1 (ExteriorPulse.C Unit γ i j) v) =
      act (ExteriorPulse.C (DataWord k l g r) γ i j) (merge k l g r v) := by sorry

end FourierSchur.ExteriorFlow.Program

end
end
