import FourierSchur.ExteriorPowers.ExteriorFlowAdjoint
import FourierSchur.ExteriorPowers.ExteriorFlow
import FourierSchur.Recursion.RecursionNodeBatch
import FourierSchur.RowOperations.RowHalvingPaidAssembly
import FourierSchur.Recursion.RecursionNodeTreeCost
import FourierSchur.AlphabetCircuits.HotControl

-- Exterior Flow Flags
section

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

theorem long_flag (b : ℕ) (a : Fin g) : Flag (p.long ha b a) :=
  cut_flag _ _ _

theorem long_commute (b : ℕ) (i j : Fin g) :
    Commute (p.long ha b i) (p.long ha b j) :=
  cut_commute _ _ (cut_commute (p.count_self ha j) _ (p.count_commute j i)).symm

theorem long_trace (b n : ℕ) (i : Fin g) :
    Commute (p.long ha b i) (p.Y^n).trace :=
  cut_commute _ _ (p.count_trace i n)

def overflow (b : ℕ) : Module.End ℂ E := 1-HaarTail.keep (p.long ha b) univ.toList

theorem overflow_flag (b : ℕ) : Flag (p.overflow ha b) :=
  (HaarTail.keep_flag (p.long_flag ha b) (p.long_commute ha b) _).complement

theorem overflow_commute (b : ℕ) : Commute (p.overflow ha b) p.H := by
  apply Commute.sub_left (Commute.one_left _)
  exact (HaarTail.keep_commute (bad:=p.long ha b)
    (fun i => (cut_commute (p.count_self ha i) _ (p.count_hamiltonian i)).symm) _).symm

open scoped Classical in
theorem overflow_counts (b : ℕ) (x : E) (z : Fin g → ℝ)
    (n : Fin g → ℕ) (hz : ∀ i, |z i| = (n i:ℝ))
    (hx : ∀ i, p.count i x = (z i:ℂ) • x) :
    p.overflow ha b x = if ∃ i, b^2 < n i then x else 0 := by
  have hf (i : Fin g) : p.long ha b i x =
      if (b:ℝ)^2 < |z i| then x else 0 :=
    (sectors _ (p.count_self ha i)).high_on_eigen (symm (p.count_self ha i)) (hx i)
  rw [overflow,LinearMap.sub_apply,Module.End.one_apply,
    HaarTail.keep_eigen _ _ (fun i => (b:ℝ)^2 < |z i|) hf]
  simp only [mem_toList,mem_univ,← not_exists,hz,← Nat.cast_pow,Nat.cast_lt]
  split <;> simp_all

omit [CompleteSpace E] in
theorem length_vector [NeZero r] (L : ℕ) (a : Fin g) (x : E) {z : ℂ}
    {M : ℝ} (hm : 0 ≤ M) (hz : 2*(r:ℝ)^2*M ≤ ‖z‖) (hx : p.count a x = z • x) :
    M^(2*L) * ‖x‖ ≤ ‖((p.Y)^(2*L)).trace x‖ := by
  have hr : (0:ℝ) < r := Nat.cast_pos.mpr (NeZero.pos _)
  apply (p.paired ha).sector_norm L (HaarTail.group_nonempty a) hm (z:=(r:ℂ)⁻¹*z)
  · rw [HaarTail.group_card,Nat.cast_mul,Nat.cast_ofNat,norm_mul,norm_inv,Complex.norm_natCast,
      le_inv_mul_iff₀ hr]
    exact le_trans (le_of_eq (by ring)) hz
  · rw [p.trace_count,LinearMap.smul_apply,hx,mul_smul]

theorem long_bound [NeZero r] (L b : ℕ) {M : ℝ}
    (hm : 0 ≤ M) (hb : 2*(r:ℝ)^2*M ≤ (b:ℝ)^2) (i : Fin g) (x : E) :
    M^(2*L) * ‖p.long ha b i x‖ ≤ ‖(p.Y^(2*L)).trace x‖ := by
  apply (sectors _ (p.count_self ha i)).high_estimate (symm (p.count_self ha i))
    (p.count_trace i (2*L)) (pow_nonneg hm _) _ x
  intro z y hz hy
  apply p.length_vector ha L i y hm _ hy
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact hb.trans hz.le

theorem overflow_bound [NeZero r] (L b : ℕ) {M : ℝ}
    (hm : 0 ≤ M) (hb : 2*(r:ℝ)^2*M ≤ (b:ℝ)^2) (x : E) :
    M^(2*L) * ‖p.overflow ha b x‖ ≤ ‖(p.Y^(2*L)).trace x‖ :=
  HaarTail.keep_bound (p.long_flag ha b) (p.long_commute ha b)
    (p.long_trace ha b (2*L)) (pow_nonneg hm _) (p.long_bound ha L b hm hb) _ x

end FourierSchur.ExteriorFlow.Physical

end
end

-- Exterior Flow Width
section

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
    ‖N ((1-cutFlag N h B : Module.End ℂ E) x)‖ ≤ |B| * ‖(1-cutFlag N h B : Module.End ℂ E) x‖ := by
  let S := sectors N h
  let Z := S.levels.filter (fun b => ¬ B < |b|)
  have he : (1-cutFlag N h B : Module.End ℂ E) x = ∑ b ∈ Z, S.slice b x := by
    rw [LinearMap.sub_apply,Module.End.one_apply,sub_eq_iff_eq_add]
    change x = _ + S.high B x
    rw [Sectors.high,LinearMap.sum_apply,add_comm,sum_filter_add_sum_filter_not,S.expand]
  have he' (b : ℝ) : N (N (S.slice b x)) = (b:ℂ) • N (S.slice b x) := by
    rw [S.eigen,map_smul,S.eigen]
  apply le_of_sq_le_sq _ (by positivity)
  rw [he,map_sum,HaarTail.eigen_sum_sq (symm h) (fun b => N (S.slice b x)) he',
    mul_pow,HaarTail.eigen_sum_sq (symm h) (fun b => S.slice b x) (fun b => S.eigen b x),
    mul_sum]
  refine sum_le_sum fun b hb => ?_
  have hm := le_of_not_gt (mem_filter.mp hb).2
  rw [S.eigen,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hm.trans (le_abs_self B)) 2)
    (sq_nonneg _)

variable (ha : AdjointUnits p.A)
include ha

def wide (L : ℕ) (M : ℝ) :=
  cutFlag (p.Y^(2*L)).trace (p.trace_self ha _) (M^(2*L))

theorem wide_flag (L : ℕ) (M : ℝ) : Flag (p.wide ha L M) :=
  cut_flag _ _ _

theorem wide_commute (L : ℕ) (M : ℝ) (i j : Alphabet g r) (h : group i = group j) :
    Commute (p.wide ha L M) (p.A i j) :=
  cut_commute _ _ (p.central (2*L) i j h).symm

theorem wide_bound (L : ℕ) {M : ℝ} (hm : 0 ≤ M) (x : E) :
    M^(2*L) * ‖p.wide ha L M x‖ ≤ ‖(p.Y^(2*L)).trace x‖ := by
  apply (sectors _ (p.trace_self ha (2*L))).high_estimate (symm (p.trace_self ha (2*L)))
    (Commute.refl _) (pow_nonneg hm _) _ x
  intro b y hb hy
  rw [hy,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hb.le (norm_nonneg _)

theorem highest [NeZero r] {L : ℕ} (hL : 0 < L) {M : ℝ} (hm : 0 ≤ M)
    (i : Alphabet g r) (x : E) {z : ℂ} (hz : (r:ℝ)*M < ‖z‖)
    (hx : p.A i i x = z • x) : p.wide ha L M x = x := by
  let P := 1-p.wide ha L M
  have hc : Commute (p.A i i) P :=
    (Commute.sub_left (Commute.one_left _) (p.wide_commute ha L M i i rfl)).symm
  have he : (∑ j ∈ ({i} : Finset _), p.Y j j) (P x) = ((r:ℂ)⁻¹*z) • P x := by
    rw [sum_singleton,p.Y_entry,if_pos rfl,LinearMap.smul_apply,
      ← Module.End.mul_apply,hc.eq,Module.End.mul_apply,hx,map_smul,mul_smul]
  have hr : (0:ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  have h₁ := (p.paired ha).sector_norm L (singleton_nonempty i)
    (show 0 ≤ (r:ℝ)⁻¹*‖z‖ by positivity) (by simp) he
  have h₂ := low_bound (p.trace_self ha (2*L)) (M^(2*L)) x
  rw [abs_of_nonneg (pow_nonneg hm _)] at h₂
  have h₃ : P x = 0 := by
    by_contra hn
    have hs := pow_lt_pow_left₀ ((lt_inv_mul_iff₀ hr).mpr hz) hm (by omega : 2*L ≠ 0)
    exact (not_lt_of_ge (h₁.trans h₂)) (mul_lt_mul_of_pos_right hs (norm_pos_iff.mpr hn))
  exact (sub_eq_zero.mp h₃).symm

end FourierSchur.ExteriorFlow.Physical

end
end

-- Exterior Flow Joint
section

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
    Commute ((p.Y^n) i j) (p.B u v) := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero,Matrix.one_apply]
    split
    · exact Commute.one_left _
    · exact Commute.zero_left _
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply]
    apply Commute.sum_left
    intro x _
    refine (ih i x).mul_left ?_
    rw [p.Y_entry]
    split
    · exact (p.independent j x u v).smul_left _
    · exact Commute.zero_left _

theorem trace_H (n : ℕ) : Commute (p.Y^n).trace p.H := by
  unfold H coupling J
  apply Commute.sum_right
  intro i _
  apply Commute.sum_right
  intro j _
  by_cases hi : group i = group j
  · refine (p.central n i j hi).symm.mul_right ?_
    apply Commute.smul_right
    exact Commute.sum_left _ _ _ fun x _ => p.field_power n x x j i
  · rw [HaarPulse.T,p.blocks.outside _ _ (Ne.symm hi),smul_zero,mul_zero]
    exact Commute.zero_right _

open HaarTail (Flag Sectors)
variable [FiniteDimensional ℂ E] [CompleteSpace E] (ha : AdjointUnits p.A)
include ha

theorem overflow_trace (b n : ℕ) : Commute (p.overflow ha b) (p.Y^n).trace := by
  apply Commute.sub_left (Commute.one_left _)
  exact (HaarTail.keep_commute (bad:=p.long ha b)
    (fun i => (p.long_trace ha b n i).symm) _).symm

theorem overflow_entry (b : ℕ) (i j : Alphabet g r) (h : group i = group j) :
    Commute (p.overflow ha b) (p.A i j) := by
  apply Commute.sub_left (Commute.one_left _)
  exact (HaarTail.keep_commute (bad:=p.long ha b)
    (fun a => (cut_commute (p.count_self ha a) _ (p.count_entry a i j h)).symm) _).symm

def bad (L b : ℕ) (M : ℝ) : Module.End ℂ E :=
  1-(1-p.overflow ha b)*(1-p.wide ha L M)

theorem both (L b : ℕ) (M : ℝ) : Commute (p.wide ha L M) (p.overflow ha b) :=
  cut_commute _ _ (p.overflow_trace ha b (2*L)).symm

theorem bad_flag (L b : ℕ) (M : ℝ) : Flag (p.bad ha L b M) :=
  ((p.wide_flag ha L M).complement.product (p.overflow_flag ha b).complement
    ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (p.both ha L b M)))).complement

theorem bad_H (L b : ℕ) (M : ℝ) : Commute (p.bad ha L b M) p.H := by
  have ho := p.overflow_commute ha b
  have hw : Commute (p.wide ha L M) p.H := cut_commute _ _ (p.trace_H _)
  exact (Commute.one_left _).sub_left
    (((Commute.one_left _).sub_left ho).mul_left ((Commute.one_left _).sub_left hw))

theorem bad_entry (L b : ℕ) (M : ℝ) (i j : Alphabet g r) (h : group i = group j) :
    Commute (p.bad ha L b M) (p.A i j) :=
  (Commute.one_left _).sub_left (((Commute.one_left _).sub_left (p.overflow_entry ha b i j h)).mul_left
    ((Commute.one_left _).sub_left (p.wide_commute ha L M i j h)))

theorem bad_highest [NeZero r] {L b : ℕ} (hL : 0 < L) {M : ℝ} (hm : 0 ≤ M)
    (i : Alphabet g r) (x : E) {z : ℂ} (hz : (r:ℝ)*M < ‖z‖)
    (hx : p.A i i x = z • x) : p.bad ha L b M x = x := by
  simp [bad,Module.End.mul_apply,p.highest ha hL hm i x hz hx]

theorem bad_overflow {L b : ℕ} {M : ℝ} (x : E) (ho : p.overflow ha b x = x) :
    p.bad ha L b M x = x := by
  have he := (p.both ha L b M).symm.eq
  have hx : p.overflow ha b (p.wide ha L M x) = p.wide ha L M x := by
    rw [← Module.End.mul_apply,he,Module.End.mul_apply,ho]
  simp [bad,Module.End.mul_apply,ho,hx]

theorem bad_bound [NeZero r] (L b : ℕ) {M : ℝ}
    (hm : 0 ≤ M) (hb : 2*(r:ℝ)^2*M ≤ (b:ℝ)^2) (x : E) :
    M^(2*L) * ‖p.bad ha L b M x‖ ≤ ‖(p.Y^(2*L)).trace x‖ := by
  refine HaarTail.combine_bound (p.wide_flag ha L M)
    ((Commute.one_right _).sub_right (p.both ha L b M))
    (cut_commute _ _ (Commute.refl _)) (pow_nonneg hm _) (p.wide_bound ha L hm) ?_ x
  rw [sub_sub_cancel]
  exact p.overflow_bound ha L b hm hb

end FourierSchur.ExteriorFlow.Physical

end
end

-- Exterior Flow Guard
section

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
    P (phase p.hamilton t x) = phase p.hamilton t (P x) := by
  let +nondep : NormedAlgebra ℚ (Op E) := .restrictScalars ℚ ℂ _
  have he : Commute (LinearMap.toContinuousLinearMap P) p.hamilton := by
    apply ContinuousLinearMap.ext
    exact fun x => DFunLike.congr_fun h.eq x
  exact DFunLike.congr_fun ((he.smul_right (t * Complex.I : ℂ)).exp_right.eq) x

def step (t : ℝ) := rotation p.hamilton (p.self ha hb) (-t)

theorem step_neg (t : ℝ) : p.step ha hb (-t) = (p.step ha hb t).symm := by
  ext x
  change phase p.hamilton (- -t) x = phase p.hamilton (- -t) x
  rfl

theorem overflow_step (b : ℕ) (t : ℝ) (x : E) :
    p.overflow ha b (p.step ha hb t x) = p.step ha hb t (p.overflow ha b x) :=
  p.phase_commute (p.overflow_commute ha b) _ _

theorem bad_step (b L : ℕ) (M t : ℝ) (x : E) :
    p.bad ha L b M (p.step ha hb t x) = p.step ha hb t (p.bad ha L b M x) :=
  p.phase_commute (p.bad_H ha L b M) _ _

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
    (p.overflow ha b x = x → p.checked ha hb b t x = x) := by
  have he : p.checked ha hb b t x =
      p.step ha hb t (x-p.overflow ha b x) + p.overflow ha b x := rfl
  constructor <;> intro hx <;> simp [he,hx]

theorem checked_inverse (b : ℕ) (t : ℝ) : p.checked ha hb b (-t) = (p.checked ha hb b t).symm := by
  ext x
  rfl

theorem checked_error (b : ℕ) (t : ℝ) (x : E) :
    ‖p.checked ha hb b t x - p.step ha hb t x‖ ≤ 2*‖p.overflow ha b x‖ :=
  HaarTail.guarded_error _ _ _

end FourierSchur.ExteriorFlow.Physical

end
end

-- Exterior Flow Markov
section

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
    (hy : NormBound S x b) : NormBound Q x (b/m) :=
  compare_reference (x:=fun i => diag (Fin n) Q (x i))
    (y:=fun i => diag (Fin n) S (x i)) hm
    (fun i => compare_seed hm.le ht (x i)) hy.1 hy.2

theorem markov {Q : Module.End ℂ E} {x : I → Multi (Fin n) E}
    (hL : 240 ≤ L) (hl : Real.exp (A+4*a) ≤ L)
    (ht : ∀ v, ((L:ℝ)^degree c)^(2*L) * ‖Q v‖ ≤ ‖(p.Y^(2*L)).trace v‖)
    (hy : NormBound (p.Y^(2*L)).trace x (Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^L)) :
    NormBound Q x (Real.exp (-(A*L))) := by
  have hp : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have he := compare (by positivity : 0 < ((L:ℝ)^degree c)^(2*L)) ht hy
  exact ⟨he.1,he.2.trans (tail_exp hL hl c)⟩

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
      (p.step ha hb u).toLinearEquiv.toLinearMap) x (2*δ) := by
  intro b δ
  have hreq := capacity_sufficient hL c r
  have ho := p.markov hL hl (p.overflow_bound ha L b (by positivity) hreq) hy
  refine ⟨p.markov hL hl (p.bad_bound ha L b (by positivity) hreq) hy,ho,fun u => ?_⟩
  rw [show 2*δ = δ/((2:ℝ)⁻¹) by ring]
  apply compare (by norm_num : 0 < (2:ℝ)⁻¹) _ ho
  exact fun v => (inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (p.checked_error ha hb b u v)

end FourierSchur.ExteriorFlow.Physical

end
end

-- Exterior Flow Guarded
section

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
      (op.step ha' hb' u).toLinearEquiv.toLinearMap) v (2*δ) := by
  intro op ha' hb' b δ v
  obtain ⟨_,hr₀,_,_⟩ := grouped_sizes hg hr hL ha hD
  apply op.errors ha' hb' hL hA
  have he := (moment_estimates hg hr dual dist x p t hL ha hl hD hC hd hj hk hm hk' hm' hh hx ht).2 q
  unfold Physical.Y
  dsimp only [op]
  rw [actual_T]
  exact he

end FourierSchur.ExteriorFlow

end
end

-- Exterior Flow Signed
section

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
      pulseOp (generator k l g r dual v) t x := by
  rw [pulse_signed,← actual_generator k l r hg]
  rfl

theorem checked_apply (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (v : Choice)
    (b : ℕ) (t : ℝ) (x : W k l g r) :
    let op := install k l r hg dual v
    let ha : AdjointUnits op.A := install_data v dual
    let hb : AdjointUnits op.B := install_field v dual
    op.checked ha hb b t x =
      pulseOp (generator k l g r dual v) t (x-op.overflow ha b x) + op.overflow ha b x := by
  intro op ha hb
  rw [← installed_step k l r hg dual v]
  rfl

theorem count_preserved (k l r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (v : Choice)
    (a : Fin g) (t : ℝ) (x : W k l g r) :
    let N := (install k l r hg dual v).count a
    let U := pulseOp (generator k l g r dual v) t
    N (U x) = U (N x) := by
  intro N U
  unfold U
  rw [pulse_signed,← actual_generator k l r hg]
  exact Physical.phase_commute _ (Physical.count_hamiltonian _ a) _ _

open scoped Classical in
theorem checked_counts (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (v : Choice)
    (b : ℕ) (t : ℝ) (x : W k l g r) (z : Fin g → ℝ) (n : Fin g → ℕ)
    (hz : ∀ i, |z i| = (n i:ℝ))
    (hx : ∀ i, (install k l r hg dual v).count i x = (z i:ℂ) • x) :
    (install k l r hg dual v).checked (install_data v dual) (install_field v dual) b t x =
      if ∃ i, b^2 < n i then x else pulseOp (generator k l g r dual v) t x := by
  have he := checked_apply k l r hg dual v b t x
  dsimp only at he
  rw [he,Physical.overflow_counts _ _ b x z n hz hx]
  split <;> simp

end FourierSchur.ExteriorFlow

end
end

-- Exterior Flow Safe
section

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
    (y : E) (hy : P y = 0) : ‖N y‖ ≤ B * ‖y‖ := by
  let S := sectors N hn
  have hz : cutFlag N hn B y = 0 := by
    change S.high B y = 0
    rw [Sectors.high,LinearMap.sum_apply]
    apply sum_eq_zero
    intro b h
    obtain ⟨hm,ht⟩ := mem_filter.mp h
    apply ext_inner_right ℂ
    intro z
    rw [S.slice_self (symm hn) hm,inner_zero_left]
    have hw := hp.paired y (S.slice b z)
    rwa [hy,he b ht _ (S.eigen b z),inner_zero_left,eq_comm] at hw
  have ht := low_bound hn B y
  rwa [LinearMap.sub_apply,Module.End.one_apply,hz,sub_zero,abs_of_nonneg hb] at ht

variable (ha : AdjointUnits p.A)
include ha

theorem safe_diagonal [NeZero r] {L b : ℕ} (hL : 0 < L) {M : ℝ} (hm : 0 ≤ M)
    (x : E) (hx : p.bad ha L b M x = 0) (i : Alphabet g r) :
    ‖p.A i i x‖ ≤ (r:ℝ)*M*‖x‖ := by
  apply discard (N:=p.A i i) (ha i i) (p.bad_flag ha L b M) (by positivity) _ x hx
  intro z hz v hv
  apply p.bad_highest ha hL hm i v _ hv
  rwa [Complex.norm_real,Real.norm_eq_abs]

theorem safe_number [NeZero r] {L b : ℕ} (hL : 0 < L) {M : ℝ} (hm : 0 ≤ M)
    (x : E) (hx : p.bad ha L b M x = 0) (a : Fin g) :
    ‖p.count a x‖ ≤ 2*(r:ℝ)^2*M*‖x‖ := by
  rw [count,LinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun i _ => p.safe_diagonal ha hL hm x hx i)).trans ?_)
  rw [sum_const,HaarTail.group_card,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem safe_length {L b : ℕ} {M : ℝ} (x : E) (hx : p.bad ha L b M x = 0) :
    p.overflow ha b x = 0 := by
  let Q := p.overflow ha b
  have he : Q (p.bad ha L b M x) = Q x := by
    rw [bad,LinearMap.sub_apply,Module.End.one_apply,Module.End.mul_apply,map_sub]
    have hq (y : E) : Q ((1-p.overflow ha b) y) = 0 := by
      rw [LinearMap.sub_apply,Module.End.one_apply,map_sub]
      exact sub_eq_zero.mpr ((p.overflow_flag ha b).idem y).symm
    rw [hq,sub_zero]
  rw [hx,map_zero] at he
  exact he.symm

def cyclic (p : Physical D) (v : E) : Submodule ℂ E :=
  sInf {U : Submodule ℂ E | v ∈ U ∧
    ∀ i j, group i = group j → ∀ y ∈ U, p.A i j y ∈ U}

theorem excludes_cyclic [NeZero r] {L b : ℕ} (hL : 0 < L) {M : ℝ} (hm : 0 ≤ M)
    (i : Alphabet g r) (v : E) {z : ℂ} (hz : (r:ℝ)*M < ‖z‖) (hv : p.A i i v = z • v) :
    p.cyclic v ≤ LinearMap.ker (1-p.bad ha L b M) := by
  apply sInf_le
  constructor
  · rw [LinearMap.mem_ker,LinearMap.sub_apply,Module.End.one_apply,
      p.bad_highest ha hL hm i v hz hv,sub_self]
  · intro a d h x hx
    rw [LinearMap.mem_ker,← Module.End.mul_apply,
      ((Commute.one_left _).sub_left (p.bad_entry ha L b M a d h)).eq,Module.End.mul_apply,
      LinearMap.mem_ker.mp hx,map_zero]

end FourierSchur.ExteriorFlow.Physical

end
end

-- Exterior Flow Short
section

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
    (∀ q : Choice, test ((pinch group (T k l g r dual q))^(2*L)).trace (M L)) := by
  have hφ := physical_moments hg dual p t hL ha hl hs
    (full_regime hL hs₀ hs hC hd) hh ht hk hm
  simp only [actual_generator,actual_nested,actual_T] at hφ
  intro test M
  constructor
  · intro q ps hj
    exact measured_reference dual dist (generator k l g r dual ∘ p) t h _
      (fun ψ hψ => (hφ ψ hψ).1 q ps hj) x hx
  · intro q
    exact measured_reference dual dist (generator k l g r dual ∘ p) t h _
      (fun ψ hψ => (hφ ψ hψ).2 q) x hx

end FourierSchur.ExteriorFlow

end
end

-- Exterior Flow Terms
section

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

theorem signed_abs (q : PulseChoice) (x : ℝ) : |signed q x| = |x| := by
  unfold signed
  split <;> simp

def labels (A B : ExteriorPulse.Units S g r) (q : PulseChoice) :=
  signed q (pulse (if q.1 then B else A) q.2.1 (choice q).2.2)

variable (A B : ExteriorPulse.Units S g r)
theorem real_part (i a : Bool) :
    realValue (labels A B) i a = ratio • ExteriorPulse.re (if i then B else A) a := by
  rw [ExteriorPulse.re,smul_smul,show ratio * (4:ℂ)⁻¹ = FockLie.κ by rw [ratio]; ring,
    sub_eq_add_neg]
  rfl

theorem imag_part (i a : Bool) :
    imagValue (labels A B) i a = ratio • ExteriorPulse.im (if i then B else A) a := by
  rw [ExteriorPulse.im,smul_smul,show ratio * (4:ℂ)⁻¹ = FockLie.κ by rw [ratio]; ring]
  rfl

theorem even_part (i : Bool) :
    evenValue (labels A B) i = (ratio*ratio) • ExteriorPulse.quadratic (if i then B else A) false := by
  simp only [evenValue,real_part,imag_part,bracket_scales,← smul_sub]
  rfl

theorem odd_part (i : Bool) :
    oddValue (labels A B) i = (ratio*ratio) • ExteriorPulse.quadratic (if i then B else A) true := by
  simp only [oddValue,real_part,imag_part,bracket_scales,← smul_add]
  rfl

theorem trees (inv : Bool) :
    quarticEval (PaddedPhysical.terms inv) (labels A B) =
      (4:ℂ) • (if inv then -ExteriorPulse.quartic A B else ExteriorPulse.quartic A B) := by
  have he : ratio * ratio * (ratio * ratio) = 4 := by rw [← ratio_four]; ring
  rw [terms_eval]
  simp only [quarticValue,odd_part,even_part,bracket_scales,he,
    Bool.false_eq_true,if_true,if_false,← smul_sub,ExteriorPulse.quartic]
  split <;> simp only [smul_neg]

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Vacuum
section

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
      initial g r ((4:ℂ) • (((-Complex.I)*polarity y) • paddedTarget s t d v)) := by
  rw [fields,trees,act_smul,map_smul]
  congr 1
  by_cases hy : y < 0 <;> cases d <;>
    simp only [invert,hy,if_true,if_false,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      act_neg,ExteriorPulse.quartic_action hr s t hst] <;>
    simp only [FockInteraction.target,paddedTarget,polarity,hy,if_true,if_false,Bool.false_eq_true,
      mul_one,mul_neg,neg_neg,map_smul,map_neg,neg_smul,smul_neg]

theorem quarter_step (t : ℝ) : 4*(t/2)^4 = t^4/4 := by ring

theorem recovered (y : ℝ) (n : ℕ) (hn : 0 < n) :
    ((4*n:ℕ):ℝ)*(4*(PaddedTime.scale y n/2)^4) = |y| := by
  rw [quarter_step,PaddedTime.scale_fourth,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Dynamical
section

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

theorem move_time (q : PulseChoice) (s : ℝ) : s * rate q = -(signed q s) := by
  unfold rate signed
  split <;> ring

theorem slope_norm (q : PulseChoice) : ‖slope q‖ = 1 := by
  simp only [slope,rate]
  split <;> simp

theorem slope_smul {R : Type} [AddCommGroup R] [Module ℂ R] (q : PulseChoice) (Y : R) :
    slope q • Y = signed q ((-Complex.I) • Y) := by
  unfold slope rate signed
  split <;> simp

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
      z • replicateOp (Fin n) E (Duhamel.nest X (w.map choice) (choice j)) := by
  induction w with
  | nil => exact ⟨_,slope_norm j,map_smul _ _ _⟩
  | cons i w ih =>
    obtain ⟨z,hz,he⟩ := ih
    refine ⟨slope i*z,by rw [norm_mul,slope_norm,hz,one_mul],?_⟩
    rw [Duhamel.nest,he,map_smul,PaddedPhysical.bracket_scale]
    simp only [List.map_cons,Duhamel.nest,FourierSchur.Pulse.bracket,
      Collective.bracket,map_sub,map_mul]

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
      phase (generator k l g r dual (choice q)) (-(signed q s)) (x z) := by
  rw [← move_time]
  rfl

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Pull
section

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
    run (K ∘ p) t x h = run (K ∘ q) s x h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [run,run,Function.comp_apply,Function.comp_apply,hp h (by omega),ht h (by omega),
      ih (fun i hi => hp i (by omega)) (fun i hi => ht i (by omega))]

theorem pull_entry (hg : ∃ b : ℕ, g = 2^b) (d : Bool) (j : PulseChoice)
    (w : FourierSchur.Pulse.Word PulseChoice) (u : ℝ) (x : Total k l g r n) (z : Fin n) :
    Duhamel.pull (E:=Total k l g r n) (grid k l r n hg d) w u x z =
      run (generator k l g r d ∘ orders j w) (intervals j w u) (x z) w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    have he := congr_run (generator k l g r d)
      (orders j ((i,b)::w)) (orders j w) (intervals j ((i,b)::w) u) (intervals j w u)
      (x z) w.length
      (fun m hm => by simp only [orders,backwards,hm,if_true])
      (fun m hm => by simp only [intervals,times,backwards,hm,if_true])
    rw [Duhamel.pull,Module.End.mul_apply,grid_apply,ih,List.length_cons,run,he]
    rw [Function.comp_apply]
    simp only [orders,intervals,times,backwards,lt_self_iff_false,if_false]

theorem nest_list (k l g r : ℕ) (d : Bool) (j : Choice) (w : List Choice) :
    Duhamel.nest (H k l g r d) w j = bracketList k l g r d j w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [Duhamel.nest,ih]; rfl

theorem nest_norm (d : Bool) (w : List PulseChoice) (j : PulseChoice)
    (x : Total k l g r n) :
    ‖Duhamel.nest (multiGen k l g r n d) w j x‖ =
      ‖diag (Fin n) (bracketList k l g r d (choice j) (w.map choice)) x‖ := by
  obtain ⟨z,hz,he⟩ := nest_map (E:=W k l g r) n (H k l g r d) w j
  change Duhamel.nest (multiGen k l g r n d) w j = _ at he
  rw [he,LinearMap.smul_apply,norm_smul,hz,one_mul,nest_list]
  rfl

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Tests
section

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
      (ready dual D ψ) := by
  intro w hw ht ps j hj
  have hi (i : ℕ) (_ : i < w.length) : |intervals j w u i| ≤ duration L c := by
    rw [intervals,signed_abs]
    exact (PaddedPhysical.times_bound j w u i).trans ht
  have he := (physical_moments hg dual (orders j w) (intervals j w u) hL ha hl hs
    (full_regime hL hs₀ hs hC hD) hw hi hk hk' ψ hψ).1 (choice j) (ps.map choice)
      (by rw [List.length_map]; omega)
  simp only [actual_generator,actual_nested,List.length_map] at he
  have hz : Duhamel.pull (E:=Total k l g r D.n) (grid k l r D.n hg dual) w u (ready dual D ψ) =
      states dual D (orders j w) (intervals j w u) w.length ψ :=
    PiLp.ext (fun z => pull_entry hg dual j w u (ready dual D ψ) z)
  rw [nest_norm,hz]
  exact he

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Apply
section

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
    Duhamel.evolve (E:=Total k l g r n) (grid k l r n hg d) (reverseWord w) u = Duhamel.pull (E:=Total k l g r n) (grid k l r n hg d) w u := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    have he : reverseWord ((i,b)::w) = reverseWord w ++ [(i,-b)] := by
      simp [reverseWord]
    rw [he,DuhamelTangent.evolve_append,ih,Duhamel.evolve,Duhamel.evolve,
      one_mul,neg_mul,Duhamel.pull]

theorem evolve_entry (hg : ∃ b : ℕ, g = 2^b) (d : Bool) (j : PulseChoice) (w : FourierSchur.Pulse.Word PulseChoice) (u : ℝ)
    (x : Total k l g r n) (z : Fin n) :
    Duhamel.evolve (E:=Total k l g r n) (grid k l r n hg d) w u x z =
      run (generator k l g r d ∘ orders j (reverseWord w)) (intervals j (reverseWord w) u)
        (x z) w.length := by
  have he : reverseWord (reverseWord w) = w := by
    simp [reverseWord,List.map_reverse,Function.comp_def]
  have hs := pull_entry hg d j (reverseWord w) u x z
  rw [← reverse_evolution,he,show (reverseWord w).length = w.length by simp [reverseWord]] at hs
  exact hs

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
    ‖diag (Fin D.n) (op.bad ha' L (capacity r L c) ((L:ℝ)^degree c)) x‖ ≤ Real.exp (-(A*L)) := by
  intro op ha' x
  have hi (i : ℕ) (_ : i < w.length) : |intervals q (reverseWord w) u i| ≤ duration L c := by
    rw [intervals,signed_abs]
    apply (PaddedPhysical.times_bound q (reverseWord w) u i).trans
    rwa [FourierSchur.Pulse.charge_reverse]
  have he := (physical_moments hg dual (orders q (reverseWord w)) (intervals q (reverseWord w) u)
    hL ha hl hs (full_regime hL hs₀ hs hC hD) hw hi hk hk' ψ hψ).2 (choice q)
  simp only [actual_generator] at he
  have hz : x = states dual D (orders q (reverseWord w)) (intervals q (reverseWord w) u)
      w.length ψ := PiLp.ext (fun z => evolve_entry hg dual q w u (ready dual D ψ) z)
  have hp : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hb := compare_seed (by positivity)
    (op.bad_bound ha' L (capacity r L c) (by positivity) (capacity_sufficient hL c r)) x
  rw [hz] at hb
  rw [hz]
  refine le_trans ?_ (tail_exp hL hA c)
  rw [le_div_iff₀' (by positivity)]
  exact hb.trans he

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Embedding
section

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
    merge k l g r v (x,b) = (v ((),b)).val ((joined k l g r).symm x) := rfl

theorem merge_injective (k l g r : ℕ) : Function.Injective (merge k l g r) := by
  intro v w h
  apply PiLp.ext
  rintro ⟨⟨⟩,b⟩
  apply Subtype.ext
  apply PiLp.ext
  intro x
  have he := DFunLike.congr_fun h (joined k l g r x,b)
  rwa [merge_coord,merge_coord,Equiv.symm_apply_apply] at he

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Orbit
section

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
    readyMap k l dual D x = ready dual D x := rfl

def ideal (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ) (x : States k l g r) (t : ℝ) :
    Total k l g r D.n :=
  ready dual D (orbit dual y x (4*t))

theorem ideal_zero (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ) (x : States k l g r) :
    ideal dual D y x 0 = ready dual D x := by
  simp [ideal,orbit,QueryFlow.pulse]

theorem ideal_deriv (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ)
    (x : States k l g r) (t : ℝ) :
    HasDerivAt (ideal dual D y x)
      (ready dual D ((4:ℂ) • (skewBlock k l (g*r) dual y (orbit dual y x (4*t))))) t := by
  have he : HasDerivAt (fun s : ℝ => 4*s) 4 t := by
    simpa using ((hasDerivAt_id t).const_mul (4:ℝ))
  have hm := (orbit_deriv dual y x (4*t)).scomp t he
  rw [← Complex.coe_smul,Complex.ofReal_ofNat] at hm
  exact deriv_under_linear (E:=States k l g r) (V:=Total k l g r D.n)
    (readyMap k l dual D) hm

theorem ideal_end (dual : Bool) (y : ℝ) (n : ℕ) (hn : 0 < n) (x : States k l g r) :
    (fun z => orbit dual y z (4*(PaddedTime.scale y n/2)^4))^[4*n] x =
      QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y x := by
  rw [← orbit_end dual y n hn]
  unfold orbit
  rw [pulse_repeat,pulse_repeat,recovered y n hn,PaddedTime.scale_fourth,
    mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Data Words
section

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
      act (wordUnits _ (sitesL k l) i j) (merge k l g r v) := by
  ext ⟨x,y⟩
  rw [merge_coord,onData_apply,wordUnits,sitesL,act_sum,Finset.sum_map,Finsupp.finsetSum_apply]
  let z := (joined k l g r).symm x
  change vec k _ (E k _ _ (HaarPair.first z.2 (v ((),y)).val)) z.1 = _
  rw [E,Collective.units,LinearMap.sum_apply,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [SiteRestriction.site_coeff,HaarPair.read_first,site_coord]
  change (if full g r (x (.inl a)) = full g r i then _ else _) =
    (if i = x (.inl a) then _ else _)
  have hup : (joined k l g r).symm (Function.update x (Function.Embedding.inl a) j) = _ :=
    join_updateL x a j
  simp only [(full g r).injective.eq_iff,eq_comm,merge_coord,hup,z]

theorem merge_right (i j : FockBasis.Alphabet g r) (v : W k l g r) :
    merge k l g r (onData _ (States k l g r) (HaarPair.rightOp (full g r i) (full g r j)) v) =
      act (wordUnits _ (sitesR k l) i j) (merge k l g r v) := by
  ext ⟨x,y⟩
  rw [merge_coord,onData_apply,wordUnits,sitesR,act_sum,Finset.sum_map,Finsupp.finsetSum_apply]
  let z := (joined k l g r).symm x
  change vec l _ (E l _ _ (HaarPair.second z.1 (v ((),y)).val)) z.2 = _
  rw [E,Collective.units,LinearMap.sum_apply,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [SiteRestriction.site_coeff,HaarPair.read_second,site_coord]
  change (if full g r (x (.inr a)) = full g r i then _ else _) =
    (if i = x (.inr a) then _ else _)
  have hup : (joined k l g r).symm (Function.update x (Function.Embedding.inr a) j) = _ :=
    join_updateR x a j
  simp only [(full g r).injective.eq_iff,eq_comm,merge_coord,hup,z]

theorem merge_ops (w : Bool) (i j : FockBasis.Alphabet g r) (v : W k l g r) :
    merge k l g r
      (onData _ (States k l g r)
        (HaarPair.ops k l (2*(g*r)) (g*r) w (full g r i) (full g r j)) v) =
      act (wordUnits _ (allSites k l w) i j) (merge k l g r v) := by
  cases w
  · exact merge_left i j v
  · exact merge_right i j v

theorem merge_collective (dual w : Bool) (i j : FockBasis.Alphabet g r) (v : W k l g r) :
    merge k l g r
      (onData _ (States k l g r)
        (HaarPulse.collective k l g r dual w (letterIndex (split.symm i))
          (letterIndex (split.symm j))) v) =
      act ((if w then ExteriorPulse.representation g r (sitesR k l) dual
        else ExteriorPulse.representation g r (sitesL k l) false) i j) (merge k l g r v) := by
  cases w
  · exact merge_ops false i j v
  · cases dual
    · exact merge_ops true i j v
    · change merge k l g r (onData _ (States k l g r)
        (-HaarPair.ops k l (2*(g*r)) (g*r) true (full g r j) (full g r i)) v) =
        act (-wordUnits _ (allSites k l true) j i) (merge k l g r v)
      rw [map_neg,LinearMap.neg_apply,map_neg,act_neg,merge_ops]

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Field Groups Route
section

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
    route k l p x z = routeBasis k l p (x z) := onData_apply _ _ _

theorem unroute_at (p : Pulse g r) (x : W k l g r) (z : Register g r) :
    unroute k l p x z = backBasis k l p (x z) := onData_apply _ _ _

theorem unroute_route (p : Pulse g r) (x : W k l g r) : unroute k l p (route k l p x) = x := by
  apply PiLp.ext
  intro z
  rw [unroute_at,route_at]
  exact DFunLike.congr_fun
    ((routeBasis k l p).inner_map_map_iff_adjoint_comp_self.mp (routeBasis_inner p)) (x z)

theorem route_unroute (p : Pulse g r) (x : W k l g r) : route k l p (unroute k l p x) = x := by
  apply PiLp.ext
  intro z
  rw [route_at,unroute_at]
  exact PulseGrid.route_back _ _

theorem route_preserves (p : Pulse g r) (x y : W k l g r) :
    ⟪route k l p x,route k l p y⟫_ℂ = ⟪x,y⟫_ℂ := by
  simp only [PiLp.inner_apply,route_at,routeBasis_inner]

def standardData (k l g r : ℕ) (d w : Bool) : Family k l g r :=
  fun i j => onData (Register g r) (States k l g r)
    (collective k l g r d w (letterIndex i) (letterIndex j))

theorem route_data (p : Pulse g r) (i j : Alphabet g r) (x : W k l g r) :
    standardData k l g r p.dual p.which i j (route k l p x) =
      route k l p (movedData k l p.dual p.which p.change i j x) := by
  apply PiLp.ext
  intro z
  simp only [standardData,movedData,onData_apply,route_at]
  exact PulseCompact.route_unit p (letterIndex i) (letterIndex j) (x z)

theorem route_local_field (k l : ℕ) (p : Pulse g r) (q : Bool) (γ : Fin g)
    (i j : ExteriorPulse.Row r) : Commute (route k l p) (localField k l r q γ i j) :=
  fibersAux_commute (routeBasis k l p) _

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Auxiliary
section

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
      if i = b s then z (x,Function.update b s j) else 0 := by
  have he := adjoint_pairing (site X s j i) (basis (x,b)) z
  rw [site_star,site_basis] at he
  by_cases h : i = b s <;> simpa [h,pairing,basis] using he.symm

theorem aux_site (s : Slot (Bool × Fin g) r) (i j : Row r)
    (v : W k l g r) (b : Bank g r) :
    fibersAux (States k l g r) (site Unit s i j) v ((),b) =
      if i = b s then v ((),Function.update b s j) else 0 := by
  rw [fibersAux_apply,pair_apply]
  by_cases h : i = b s <;>
    simp [aux_coord,h,basis,Finsupp.single_apply,ite_smul]

theorem merge_site (s : Slot (Bool × Fin g) r) (i j : Row r) (v : W k l g r) :
    merge k l g r (fibersAux (States k l g r) (site Unit s i j) v) =
      act (site (DataWord k l g r) s i j) (merge k l g r v) := by
  ext ⟨x,b⟩
  rw [merge_coord,aux_site,aux_coord]
  split
  · rfl
  · rfl

theorem merge_C (γ : Bool × Fin g) (i j : Row r) (v : W k l g r) :
    merge k l g r (pair 1 (ExteriorPulse.C Unit γ i j) v) =
      act (ExteriorPulse.C (DataWord k l g r) γ i j) (merge k l g r v) := by
  rw [← fibersAux_apply]
  simp only [ExteriorPulse.C,ExteriorPulse.unit,map_smul,map_sum,
    LinearMap.smul_apply,LinearMap.sum_apply,act_smul,act_sum,merge_site]

end FourierSchur.ExteriorFlow.Program

end
end
