import FourierSchur.HarmonicAnalysis.PulseGridBoxes
import FourierSchur.HarmonicAnalysis.HaarPolyWeight
import FourierSchur.HarmonicAnalysis.HaarActionPin
import Mathlib.Analysis.InnerProductSpace.Spectrum
import FourierSchur.HarmonicAnalysis.HaarTrajectoryTest
import Mathlib.Topology.Algebra.InfiniteSum.Real
import FourierSchur.HarmonicAnalysis.HaarBound
import FourierSchur.HarmonicAnalysis.HermiteState

-- Haar Final Trace Group
section

/-! # H.1. Even powers of the two actual observables

The group-number operator below is signed on the dual word. The sign is
removed by the absolute value before taking powers. The proof keeps the
within-group dimension 2r in the length estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarPulse Pulse HaarDynamics Finset
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l g r : ℕ}

def Z (k l : ℕ) (p : Pulse g r) : Lifted k l g r :=
  (family k l g r).lift.mapMatrix (HaarExpand.zMatrix k l p)

def rotated (k l : ℕ) (p : Pulse g r) : Lifted k l g r :=
  (family k l g r).lift.mapMatrix (HaarExpand.tMatrix k l p)

theorem Z_paired (k l : ℕ) (p : Pulse g r) : Paired (Z k l p) := by
  intro i j x y
  change ⟪(family k l g r).lift (HaarExpand.zMatrix k l p i j) x,y⟫_ℂ =
    ⟪x,(family k l g r).lift (HaarExpand.zMatrix k l p j i) y⟫_ℂ
  exact Family.lift_adj _ _ _ (p.Z_adj k l (letterIndex i) (letterIndex j)) x y

theorem moved_pair (k l : ℕ) (p : Pulse g r) (i j : Letter g r) (x y : Register k l g r) :
    ⟪p.T' k l i j x,y⟫_ℂ = ⟪x,p.T' k l j i y⟫_ℂ := by
  change ⟪(r:ℂ)⁻¹ • dataMap (States k l g r) g r (p.inBasis k l j i) x,y⟫_ℂ =
    ⟪x,(r:ℂ)⁻¹ • dataMap (States k l g r) g r (p.inBasis k l i j) y⟫_ℂ
  rw [inner_smul_left (𝕜:=ℂ) (E:=Register k l g r),
    inner_smul_right (𝕜:=ℂ) (E:=Register k l g r),data_adjoint,p.inBasis_star]
  simp

theorem rotated_paired (k l : ℕ) (p : Pulse g r) : Paired (rotated k l p) := by
  intro i j x y
  change ⟪(family k l g r).lift (HaarExpand.tMatrix k l p i j) x,y⟫_ℂ =
    ⟪x,(family k l g r).lift (HaarExpand.tMatrix k l p j i) y⟫_ℂ
  rw [HaarExpand.tMatrix,Matrix.of_apply,Matrix.of_apply]
  by_cases he : i.2.1 = j.2.1
  · rw [if_pos he,if_pos he.symm]
    exact Family.lift_adj _ _ _ (moved_pair k l p (letterIndex i) (letterIndex j)) x y
  · rw [if_neg he,if_neg (Ne.symm he),map_zero]
    simp

def group (r : ℕ) (a : Fin g) : Finset (Alphabet g r) :=
  univ.filter fun i => i.2.1 = a

theorem group_card (r : ℕ) (a : Fin g) : (group r a).card = 2*r := by
  have h : group r a =
      (univ : Finset (Fin 2)) ×ˢ ({a} ×ˢ (univ : Finset (Fin r))) := by
    ext i
    simp only [group,mem_filter,mem_univ,true_and,mem_product,mem_singleton,and_true]
  rw [h]
  simp

theorem group_nonempty [NeZero r] (a : Fin g) : (group r a).Nonempty := by
  rw [← card_pos,group_card]
  exact Nat.mul_pos (by decide) (NeZero.pos _)

/-- Signed collective number in the selected group, in the moving basis.
Summing over both sets is essential for the routing by occupied letters. -/
def groupNumber (k l : ℕ) (p : Pulse g r) (a : Fin g) : Module.End ℂ (W k l g r) :=
  ∑ i ∈ group r a, (family k l g r).lift
    (data_ready g r (p.inBasis k l (letterIndex i) (letterIndex i))).op

theorem group_trace (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    (∑ i ∈ group r a, rotated k l p i i) = (r:ℂ)⁻¹ • groupNumber k l p a := by
  rw [groupNumber,smul_sum]
  apply sum_congr rfl
  intro i _
  change (family k l g r).lift (HaarExpand.tMatrix k l p i i) = _
  rw [HaarExpand.tMatrix,Matrix.of_apply,if_pos rfl,← map_smul]
  rfl

/-- A single diagonal eigenvalue suffices, including a negative one. -/
theorem width_vector [NeZero r] (L : ℕ) (p : Pulse g r) (i : Alphabet g r)
    (x : W k l g r) (z : ℂ) (w : ℕ) (hz : ‖z‖ = (w:ℝ)/r)
    (hx : rotated k l p i i x = z • x) :
    ((w:ℝ)/r)^(2*L) * ‖x‖^2 ≤ (⟪x,((rotated k l p)^(2*L)).trace x⟫_ℂ).re := by
  apply (rotated_paired k l p).sector_lower L (singleton_nonempty i) (by positivity) (z:=z)
  · simp [hz]
  · simpa using hx

/-- A group with n letters has signed number eigenvalue of modulus n.
Averaging over the 2r diagonal entries gives n/(2r²). -/
theorem length_vector [NeZero r] (L : ℕ) (p : Pulse g r) (a : Fin g)
    (x : W k l g r) {z : ℂ} {M : ℝ} (hm : 0 ≤ M) (hz : 2*(r:ℝ)^2*M ≤ ‖z‖)
    (hx : groupNumber k l p a x = z • x) :
    M^(2*L) * ‖x‖ ≤ ‖((rotated k l p)^(2*L)).trace x‖ := by
  have hr : (0:ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  apply (rotated_paired k l p).sector_norm L (group_nonempty a) hm (z:=(r:ℂ)⁻¹*z)
  · rw [group_card,Nat.cast_mul,Nat.cast_ofNat,norm_mul,norm_inv,Complex.norm_natCast,
      le_inv_mul_iff₀ hr]
    exact le_trans (le_of_eq (by ring)) hz
  · rw [group_trace,LinearMap.smul_apply,hx,mul_smul]

theorem overflow_vector [NeZero r] (L T n : ℕ) (p : Pulse g r) (a : Fin g)
    (x : W k l g r) {z : ℂ} (hz : ‖z‖ = n) (hx : groupNumber k l p a x = z • x)
    (ht : 1 ≤ T) (hn : (2*r*T)^2 < n) :
    (T:ℝ)^(2*L) * ‖x‖ ≤ ‖((rotated k l p)^(2*L)).trace x‖ := by
  apply length_vector L p a x (by positivity) _ hx
  rw [hz]
  have h : 2*r^2*T ≤ n := by
    apply le_trans _ hn.le
    calc
      _ ≤ (2*r^2*T) * (2*T) := Nat.le_mul_of_pos_right _ (by omega)
      _ = _ := by ring
  exact_mod_cast h

end FourierSchur.HaarTail

end
end

-- Haar Final Trace Preserve
section

/-! # H.1. Preservation of each group length by the pinched moment

The proof uses the moved matrix units before lifting. Even on the dual
word, the two endpoint contributions cancel in every retained block.
-/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarPulse Pulse HaarDynamics Finset Collective
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l g r : ℕ}

def movedEntry (k l : ℕ) (p : Pulse g r) (i j : Alphabet g r) :
    Module.End ℂ (W k l g r) :=
  (family k l g r).lift (data_ready g r (p.inBasis k l (letterIndex i) (letterIndex j))).op

theorem movedEntry_law (k l : ℕ) (p : Pulse g r) : UnitsLaw (movedEntry k l p) := by
  intro i j u v
  let A (i j : Alphabet g r) :=
    (data_ready g r (p.inBasis k l (letterIndex i) (letterIndex j))).op
  have hm := moved_law (E:=HaarTrace.Op (States k l g r))
    (A:=collective k l g r p.dual p.which) p.change (collective_law k l g r p.dual p.which)
    (letterIndex i) (letterIndex j) (letterIndex u) (letterIndex v)
  have he : bracket (A i j) (A u v) =
      (if j = u then A i v else 0) - (if v = i then A u j else 0) := by
    apply Subtype.ext
    change bracket (dataMap (States k l g r) g r (p.inBasis k l (letterIndex i) (letterIndex j)))
      (dataMap (States k l g r) g r (p.inBasis k l (letterIndex u) (letterIndex v))) = _
    have h := congrArg (dataMap (States k l g r) g r) hm
    have hi (x y : Alphabet g r) : letterIndex x = letterIndex y ↔ x = y :=
      (HaarExpand.alphabet g r).injective.eq_iff
    by_cases hj : j = u <;> by_cases hv : v = i <;>
      simp only [bracket,hi,hj,hv,if_true,if_false,map_mul,map_sub,map_zero] at h ⊢ <;>
      exact h
  have h := congrArg (family k l g r).lift he
  by_cases hj : j = u <;> by_cases hv : v = i <;>
    simp only [bracket,hj,hv,if_true,if_false,map_mul,map_sub,map_zero] at h ⊢ <;>
    exact h

theorem group_entry (k l : ℕ) (p : Pulse g r) (a : Fin g) (i j : Alphabet g r)
    (he : i.2.1 = j.2.1) :
    Commute (groupNumber k l p a) (movedEntry k l p i j) := by
  apply sub_eq_zero.mp
  change bracket (∑ b ∈ group r a, movedEntry k l p b b) (movedEntry k l p i j) = 0
  rw [bracket_sum_left]
  simp only [movedEntry_law k l p _ _ _ _,sum_sub_distrib,sum_ite_eq',sum_ite_eq]
  simp [group,he]

theorem rotated_entry (k l : ℕ) (p : Pulse g r) (i j : Alphabet g r) :
    rotated k l p i j =
      if i.2.1 = j.2.1 then (r:ℂ)⁻¹ • movedEntry k l p j i else 0 := by
  change (family k l g r).lift (HaarExpand.tMatrix k l p i j) = _
  rw [HaarExpand.tMatrix,Matrix.of_apply]
  split
  · rw [movedEntry,← map_smul]
    rfl
  · exact map_zero _

theorem group_rotated (k l : ℕ) (p : Pulse g r) (a : Fin g) (i j : Alphabet g r) :
    Commute (groupNumber k l p a) (rotated k l p i j) := by
  rw [rotated_entry]
  split
  · next he => exact (group_entry k l p a j i he.symm).smul_right _
  · exact Commute.zero_right _

theorem group_power (k l : ℕ) (p : Pulse g r) (a : Fin g) (n : ℕ) (i j : Alphabet g r) :
    Commute (groupNumber k l p a) (((rotated k l p)^n) i j) := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero,Matrix.one_apply]
    split
    · exact Commute.one_right _
    · exact Commute.zero_right _
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply]
    apply Commute.sum_right
    intro b _
    exact (ih i b).mul_right (group_rotated k l p a b j)

theorem group_preserved (k l : ℕ) (p : Pulse g r) (a : Fin g) (n : ℕ) :
    Commute (groupNumber k l p a) ((rotated k l p)^n).trace := by
  rw [Matrix.trace]
  apply Commute.sum_right
  intro i _
  exact group_power k l p a n i i

end FourierSchur.HaarTail

end
end

-- Haar Final Trace Sectors
section

/-! # H.1. Spectral cuts of data operators on the common pulse domain

Finite-dimensional spectral resolution is performed on the data before
lifting. The oscillator domain need not be complete or finite dimensional.
Equal eigenvalues are grouped before applying the Pythagorean identity.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.HaarTail
open Finset InnerProductSpace
open scoped Classical InnerProductSpace
variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U]

structure Sectors (N : Module.End ℂ U) where
  levels : Finset ℝ
  slice : ℝ → Module.End ℂ U
  total : ∑ b ∈ levels, slice b = 1
  eigen : ∀ b x, N (slice b x) = (b:ℂ) • slice b x

def decompose [CompleteSpace E] [FiniteDimensional ℂ E]
    (F : (E →L[ℂ] E) →ₐ[ℂ] Module.End ℂ U)
    (A : E →L[ℂ] E) (ha : IsSelfAdjoint A) : Sectors (F A) := by
  have hs : A.toLinearMap.IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ha
  let b := hs.eigenvectorBasis rfl
  let n := hs.eigenvalues rfl
  let P := fun i => rankOne ℂ (b i) (b i)
  have ht : ∑ i, P i = 1 := b.sum_rankOne_eq_id
  have he (i) : A * P i = (n i:ℂ) • P i := by
    apply ContinuousLinearMap.ext
    intro x
    change A (P i x) = (n i:ℂ) • P i x
    have hi : A (b i) = (n i:ℂ) • b i := hs.apply_eigenvectorBasis rfl i
    rw [show P i = rankOne ℂ (b i) (b i) from rfl,rankOne_apply,map_smul,hi,smul_comm]
  refine ⟨univ.image n,fun z => ∑ i ∈ univ.filter (fun j => n j = z), F (P i),?_,?_⟩
  · have hm : ∀ i ∈ univ, n i ∈ univ.image n := fun i hi => mem_image_of_mem n hi
    rw [sum_fiberwise_of_maps_to hm (fun i => F (P i)),← map_sum,ht,map_one]
  · intro z x
    rw [LinearMap.sum_apply,map_sum,smul_sum]
    apply sum_congr rfl
    intro i hi
    rw [← Module.End.mul_apply,← map_mul,he,map_smul,LinearMap.smul_apply,
      (mem_filter.mp hi).2]

variable {N A : Module.End ℂ U}

theorem eigen_orthogonal (hn : ∀ x y, ⟪N x,y⟫_ℂ = ⟪x,N y⟫_ℂ)
    {x y : U} {a b : ℝ} (hx : N x = (a:ℂ) • x) (hy : N y = (b:ℂ) • y) (hab : a ≠ b) :
    ⟪x,y⟫_ℂ = 0 := by
  have h := hn x y
  rw [hx,hy,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at h
  have h' : ((a:ℂ)-b) * ⟪x,y⟫_ℂ = 0 := by rw [sub_mul,h,sub_self]
  exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr (by exact_mod_cast hab))

theorem eigen_sum_sq (hn : ∀ x y, ⟪N x,y⟫_ℂ = ⟪x,N y⟫_ℂ)
    (f : ℝ → U) (hf : ∀ b, N (f b) = (b:ℂ) • f b) (s : Finset ℝ) :
    ‖∑ b ∈ s, f b‖^2 = ∑ b ∈ s, ‖f b‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ),sum_inner,map_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [inner_sum,sum_eq_single_of_mem b hb,inner_self_eq_norm_sq]
  intro c _ hc
  exact eigen_orthogonal hn (hf b) (hf c) hc.symm

namespace Sectors

def high (S : Sectors N) (B : ℝ) : Module.End ℂ U :=
  ∑ b ∈ S.levels.filter (fun b => B < |b|), S.slice b

theorem expand (S : Sectors N) (x : U) : ∑ b ∈ S.levels, S.slice b x = x := by
  rw [← LinearMap.sum_apply,S.total,Module.End.one_apply]

theorem high_estimate (S : Sectors N) (hn : ∀ x y, ⟪N x,y⟫_ℂ = ⟪x,N y⟫_ℂ)
    (hc : Commute N A) {B m : ℝ} (hm : 0 ≤ m)
    (h : ∀ (b : ℝ) (x : U), B < |b| → N x = (b:ℂ) • x → m * ‖x‖ ≤ ‖A x‖)
    (x : U) : m * ‖S.high B x‖ ≤ ‖A x‖ := by
  have hu (b : ℝ) : N (A (S.slice b x)) = (b:ℂ) • A (S.slice b x) := by
    rw [← Module.End.mul_apply,hc.eq,Module.End.mul_apply,S.eigen,map_smul]
  have hv : ‖A x‖^2 = ∑ b ∈ S.levels, ‖A (S.slice b x)‖^2 := by
    rw [← eigen_sum_sq hn (fun b => A (S.slice b x)) hu,← map_sum,S.expand]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [hv,mul_pow,high,LinearMap.sum_apply,
    eigen_sum_sq hn (fun b => S.slice b x) (fun b => S.eigen b x),mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun b => B < |b|) S.levels) (fun _ _ _ => sq_nonneg _))
  apply sum_le_sum
  intro b hb
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (h b _ (mem_filter.mp hb).2 (S.eigen b x)) _

theorem slice_inner (S : Sectors N) (hn : ∀ x y, ⟪N x,y⟫_ℂ = ⟪x,N y⟫_ℂ)
    {b : ℝ} (hb : b ∈ S.levels) {y : U} (hy : N y = (b:ℂ) • y) (x : U) :
    ⟪S.slice b x,y⟫_ℂ = ⟪x,y⟫_ℂ := by
  conv_rhs => rw [← S.expand x,sum_inner,sum_eq_single_of_mem b hb
    (fun c _ hc => eigen_orthogonal hn (S.eigen c x) hy hc)]

theorem slice_self (S : Sectors N) (hn : ∀ x y, ⟪N x,y⟫_ℂ = ⟪x,N y⟫_ℂ)
    {b : ℝ} (hb : b ∈ S.levels) (x y : U) :
    ⟪S.slice b x,y⟫_ℂ = ⟪x,S.slice b y⟫_ℂ := by
  rw [← S.slice_inner hn hb (S.eigen b y) x]
  exact (inner_conj_symm _ _).symm.trans ((congrArg (starRingEnd ℂ)
    (S.slice_inner hn hb (S.eigen b x) y).symm).trans (inner_conj_symm _ _))

theorem high_self (S : Sectors N) (hn : ∀ x y, ⟪N x,y⟫_ℂ = ⟪x,N y⟫_ℂ)
    (B : ℝ) (x y : U) : ⟪S.high B x,y⟫_ℂ = ⟪x,S.high B y⟫_ℂ := by
  rw [high,LinearMap.sum_apply,LinearMap.sum_apply,sum_inner,inner_sum]
  exact sum_congr rfl fun _ hb => S.slice_self hn (mem_filter.mp hb).1 x y

theorem high_on_eigen (S : Sectors N) (hn : ∀ x y, ⟪N x,y⟫_ℂ = ⟪x,N y⟫_ℂ)
    {B b : ℝ} {x : U} (hx : N x = (b:ℂ) • x) :
    S.high B x = if B < |b| then x else 0 := by
  have hz (c : ℝ) (hc : c ∈ S.levels) (hne : c ≠ b) : S.slice c x = 0 := by
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    rw [S.slice_inner hn hc (S.eigen c x)]
    exact eigen_orthogonal hn hx (S.eigen c x) hne.symm
  rw [high,LinearMap.sum_apply]
  split
  · next hb =>
      conv_rhs => rw [← S.expand x]
      exact sum_subset (filter_subset _ _) fun c hc hd => hz c hc (by
        intro he
        exact hd (mem_filter.mpr ⟨hc,he.symm ▸ hb⟩))
  · next hb =>
      exact sum_eq_zero fun c hc => hz c (mem_filter.mp hc).1 (by
        intro he
        exact hb (he ▸ (mem_filter.mp hc).2))

theorem high_idempotent (S : Sectors N) (hn : ∀ x y, ⟪N x,y⟫_ℂ = ⟪x,N y⟫_ℂ)
    (B : ℝ) (x : U) : S.high B (S.high B x) = S.high B x := by
  have h : S.high B x = ∑ b ∈ S.levels.filter (fun b => B < |b|), S.slice b x :=
    LinearMap.sum_apply _ _ _
  rw [h,map_sum]
  exact sum_congr rfl fun b hb => (S.high_on_eigen hn (S.eigen b x)).trans
    (if_pos (mem_filter.mp hb).2)

theorem high_commute (S : Sectors N) (hn : ∀ x y, ⟪N x,y⟫_ℂ = ⟪x,N y⟫_ℂ)
    (B : ℝ) (hc : Commute N A) : Commute (S.high B) A := by
  apply LinearMap.ext
  intro x
  rw [Module.End.mul_apply,Module.End.mul_apply]
  conv_lhs => rw [← S.expand x,map_sum,map_sum]
  conv_rhs => rw [← S.expand x,map_sum,map_sum]
  apply sum_congr rfl
  intro b _
  have ha : N (A (S.slice b x)) = (b:ℂ) • A (S.slice b x) := by
    rw [← Module.End.mul_apply,hc.eq,Module.End.mul_apply,S.eigen,map_smul]
  rw [S.high_on_eigen hn ha,S.high_on_eigen hn (S.eigen b x)]
  split <;> simp

end Sectors
end FourierSchur.HaarTail

end
end

-- Haar Final Trace Union
section

/-! # Algorithm 7.2. The joint length flag

The squared norms of the first failing group decompose orthogonally,
both before and after the traced power. Thus a single moment pays for
the union over every group. There is no multiplicative group count.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.HaarTail
open scoped Classical InnerProductSpace
variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  {P Q A : Module.End ℂ U} {m : ℝ}

structure Flag (P : Module.End ℂ U) : Prop where
  paired : ∀ x y, ⟪P x,y⟫_ℂ = ⟪x,P y⟫_ℂ
  idem : ∀ x, P (P x) = P x

theorem Flag.one : Flag (1 : Module.End ℂ U) := ⟨fun _ _ => rfl,fun _ => rfl⟩

theorem Flag.complement (hp : Flag P) : Flag (1-P) := by
  constructor
  · intro x y
    simp only [LinearMap.sub_apply,Module.End.one_apply,inner_sub_left,inner_sub_right,hp.paired]
  · intro x
    simp [LinearMap.sub_apply,map_sub,hp.idem]

theorem Flag.product (hp : Flag P) (hq : Flag Q) (hc : Commute P Q) : Flag (Q*P) := by
  have h (x : U) : P (Q x) = Q (P x) := DFunLike.congr_fun hc.eq x
  constructor
  · intro x y
    rw [Module.End.mul_apply,Module.End.mul_apply,hq.paired,hp.paired,h]
  · intro x
    simp only [Module.End.mul_apply,h,hp.idem,hq.idem]

theorem Flag.split_sq (hp : Flag P) (x : U) :
    ‖x‖^2 = ‖P x‖^2 + ‖(1-P) x‖^2 := by
  have h : ⟪P x,(1-P) x⟫_ℂ = 0 := by
    rw [hp.paired,LinearMap.sub_apply,Module.End.one_apply,map_sub,hp.idem,sub_self,
      inner_zero_right]
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P x) _ h
  simpa only [LinearMap.sub_apply,Module.End.one_apply,add_sub_cancel,← sq] using he

theorem Flag.contract (hp : Flag P) (x : U) : ‖P x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hp.split_sq x).symm.le

theorem combine_bound (hp : Flag P) (hc : Commute P Q) (ha : Commute P A)
    (hm : 0 ≤ m) (hb : ∀ x, m * ‖P x‖ ≤ ‖A x‖)
    (hd : ∀ x, m * ‖(1-Q) x‖ ≤ ‖A x‖) (x : U) :
    m * ‖(1-Q*(1-P)) x‖ ≤ ‖A x‖ := by
  have he : (1-Q*(1-P)) x = P x + (1-Q) ((1-P) x) := by
    simp only [LinearMap.sub_apply,Module.End.one_apply,Module.End.mul_apply]
    abel
  have hq (v : U) : P (Q v) = Q (P v) := DFunLike.congr_fun hc.eq v
  have hz : ⟪P x,(1-Q) ((1-P) x)⟫_ℂ = 0 := by
    rw [hp.paired]
    simp [LinearMap.sub_apply,map_sub,hq,hp.idem]
  have hs : ‖(1-Q*(1-P)) x‖^2 = ‖P x‖^2 + ‖(1-Q) ((1-P) x)‖^2 := by
    rw [he,sq,sq,sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hz
  have hi := hb (P x)
  rw [hp.idem] at hi
  have ht : ‖A x‖^2 = ‖A (P x)‖^2 + ‖A ((1-P) x)‖^2 := by
    rw [hp.split_sq (A x),← Module.End.mul_apply,ha.eq,Module.End.mul_apply,
      ← Module.End.mul_apply (1-P),((Commute.one_left A).sub_left ha).eq,Module.End.mul_apply]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,hs,mul_add,← mul_pow,← mul_pow,ht]
  exact add_le_add (pow_le_pow_left₀ (by positivity) hi _) (pow_le_pow_left₀ (by positivity)
    (hd ((1-P) x)) _)

def keep (bad : I → Module.End ℂ U) : List I → Module.End ℂ U
  | [] => 1
  | i::is => keep bad is * (1-bad i)

variable {bad : I → Module.End ℂ U}

theorem keep_commute (hc : ∀ i, Commute A (bad i)) (is : List I) :
    Commute A (keep bad is) := by
  induction is with
  | nil => exact Commute.one_right _
  | cons i is ih =>
    rw [keep]
    exact ih.mul_right ((Commute.one_right _).sub_right (hc i))

theorem keep_flag (hp : ∀ i, Flag (bad i)) (hc : ∀ i j, Commute (bad i) (bad j))
    (is : List I) : Flag (keep bad is) := by
  induction is with
  | nil => exact Flag.one
  | cons i is ih =>
    rw [keep]
    exact (hp i).complement.product ih ((Commute.one_left _).sub_left (keep_commute (hc i) is))

theorem keep_eigen (is : List I) (x : U) (f : I → Prop)
    (hx : ∀ i, bad i x = if f i then x else 0) :
    keep bad is x = if ∀ i ∈ is, ¬ f i then x else 0 := by
  induction is with
  | nil => simp [keep]
  | cons i is ih =>
    rw [keep,Module.End.mul_apply,LinearMap.sub_apply,Module.End.one_apply,hx]
    by_cases hf : f i <;> simp [hf,ih]

theorem keep_bound (hp : ∀ i, Flag (bad i)) (hc : ∀ i j, Commute (bad i) (bad j))
    (ha : ∀ i, Commute (bad i) A) (hm : 0 ≤ m) (hb : ∀ i x, m * ‖bad i x‖ ≤ ‖A x‖)
    (is : List I) (x : U) : m * ‖(1-keep bad is) x‖ ≤ ‖A x‖ := by
  induction is generalizing x with
  | nil => simp [keep]
  | cons i is ih =>
    rw [keep]
    exact combine_bound (hp i) (keep_commute (hc i) is) (ha i) hm (hb i) ih x

end FourierSchur.HaarTail

end
end

-- Haar Final Trace Overflow
section

/-! # Algorithm 7.2. The length test on both ordinary and dual words

The physical change of basis has already been included in the matrix
units. The flag is the absolute spectral cut of the signed group number,
at the strict threshold b², with all groups tested jointly.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarPulse Pulse HaarDynamics Finset
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l g r : ℕ}

def liftData (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (g r : ℕ) : HaarTrace.Op E →ₐ[ℂ] Module.End ℂ (filtration E g r).V :=
  (filtration E g r).lift.comp
    ((dataMap E g r).codRestrict (filtration E g r).poly (fun A => (data_ready g r A).mem))

theorem liftData_pair {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (g r : ℕ) (A : HaarTrace.Op E) (ha : IsSelfAdjoint A)
    (x y : (filtration E g r).V) :
    ⟪liftData E g r A x,y⟫_ℂ = ⟪x,liftData E g r A y⟫_ℂ := by
  have h := Family.lift_adj (filtration E g r)
    (data_ready g r A).op (data_ready g r (star A)).op (data_adjoint g r A) x y
  rw [show star A = A from ha] at h
  exact h

def groupData (k l : ℕ) (p : Pulse g r) (a : Fin g) : HaarTrace.Op (States k l g r) :=
  ∑ i ∈ group r a, p.inBasis k l (letterIndex i) (letterIndex i)

theorem groupData_self (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    IsSelfAdjoint (groupData k l p a) := by
  change star (groupData k l p a) = groupData k l p a
  exact (star_sum (R:=HaarTrace.Op (States k l g r)) (group r a)
    (fun i => p.inBasis k l (letterIndex i) (letterIndex i))).trans
    (sum_congr rfl fun i _ => p.inBasis_star k l (letterIndex i) (letterIndex i))

theorem group_lift (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    liftData (States k l g r) g r (groupData k l p a) = groupNumber k l p a := by
  rw [groupData,map_sum]
  rfl

theorem group_self (k l : ℕ) (p : Pulse g r) (a : Fin g) (x y : W k l g r) :
    ⟪groupNumber k l p a x,y⟫_ℂ = ⟪x,groupNumber k l p a y⟫_ℂ := by
  rw [← group_lift]
  exact liftData_pair g r _ (groupData_self k l p a) x y

def sectors (k l : ℕ) (p : Pulse g r) (a : Fin g) : Sectors (groupNumber k l p a) := by
  rw [← group_lift]
  exact decompose (E:=States k l g r) (U:=W k l g r)
    (liftData (States k l g r) g r) (groupData k l p a) (groupData_self k l p a)

theorem group_commute (k l : ℕ) (p : Pulse g r) (a b : Fin g) :
    Commute (groupNumber k l p a) (groupNumber k l p b) := by
  change Commute (groupNumber k l p a) (∑ i ∈ group r b, movedEntry k l p i i)
  exact Commute.sum_right _ _ _ fun i _ => group_entry k l p a i i rfl

def tooLong (k l : ℕ) (p : Pulse g r) (b : ℕ) (a : Fin g) : Module.End ℂ (W k l g r) :=
  (sectors k l p a).high ((b:ℝ)^2)

theorem tooLong_flag (k l : ℕ) (p : Pulse g r) (b : ℕ) (a : Fin g) :
    Flag (tooLong k l p b a) :=
  ⟨(sectors k l p a).high_self (group_self k l p a) _,
    (sectors k l p a).high_idempotent (group_self k l p a) _⟩

theorem tooLong_commute (k l : ℕ) (p : Pulse g r) (b : ℕ) (i j : Fin g) :
    Commute (tooLong k l p b i) (tooLong k l p b j) :=
  (sectors k l p i).high_commute (group_self k l p i) _
    ((sectors k l p j).high_commute (group_self k l p j) _
      (group_commute k l p j i)).symm

theorem tooLong_trace (k l : ℕ) (p : Pulse g r) (b n : ℕ) (i : Fin g) :
    Commute (tooLong k l p b i) ((rotated k l p)^n).trace :=
  (sectors k l p i).high_commute (group_self k l p i) _ (group_preserved k l p i n)

def lengthGood (k l : ℕ) (p : Pulse g r) (b : ℕ) : Module.End ℂ (W k l g r) :=
  keep (tooLong k l p b) univ.toList

def overflow (k l : ℕ) (p : Pulse g r) (b : ℕ) : Module.End ℂ (W k l g r) :=
  1-lengthGood k l p b

theorem lengthGood_flag (k l : ℕ) (p : Pulse g r) (b : ℕ) : Flag (lengthGood k l p b) :=
  keep_flag (tooLong_flag k l p b) (tooLong_commute k l p b) _

theorem overflow_flag (k l : ℕ) (p : Pulse g r) (b : ℕ) : Flag (overflow k l p b) :=
  (lengthGood_flag k l p b).complement

theorem overflow_eigen (p : Pulse g r) (b : ℕ) (x : W k l g r) (z : Fin g → ℝ)
    (hx : ∀ i, groupNumber k l p i x = (z i:ℂ) • x) :
    overflow k l p b x = if ∃ i, (b:ℝ)^2 < |z i| then x else 0 := by
  have hf (i : Fin g) : tooLong k l p b i x =
      if (b:ℝ)^2 < |z i| then x else 0 :=
    (sectors k l p i).high_on_eigen (group_self k l p i) (hx i)
  rw [overflow,LinearMap.sub_apply,Module.End.one_apply,lengthGood,
    keep_eigen _ _ (fun i => (b:ℝ)^2 < |z i|) hf]
  simp only [Finset.mem_toList,mem_univ,← not_exists]
  split <;> simp_all

theorem overflow_counts (p : Pulse g r) (b : ℕ) (x : W k l g r) (z : Fin g → ℝ)
    (n : Fin g → ℕ) (hz : ∀ i, |z i| = (n i:ℝ))
    (hx : ∀ i, groupNumber k l p i x = (z i:ℂ) • x) :
    overflow k l p b x = if ∃ i, b^2 < n i then x else 0 := by
  rw [overflow_eigen p b x z hx]
  simp only [hz,← Nat.cast_pow,Nat.cast_lt]

theorem tooLong_bound [NeZero r] (k l L : ℕ) (p : Pulse g r) (b : ℕ)
    {M : ℝ} (hm : 0 ≤ M) (hb : 2*(r:ℝ)^2*M ≤ (b:ℝ)^2) (i : Fin g) (x : W k l g r) :
    M^(2*L) * ‖tooLong k l p b i x‖ ≤ ‖((rotated k l p)^(2*L)).trace x‖ := by
  apply (sectors k l p i).high_estimate (group_self k l p i)
    (group_preserved k l p i (2*L)) (pow_nonneg hm _) _ x
  intro z y hz hy
  apply length_vector L p i y hm _ hy
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact hb.trans hz.le

theorem overflow_bound [NeZero r] (k l L : ℕ) (p : Pulse g r) (b : ℕ)
    {M : ℝ} (hm : 0 ≤ M) (hb : 2*(r:ℝ)^2*M ≤ (b:ℝ)^2) (x : W k l g r) :
    M^(2*L) * ‖overflow k l p b x‖ ≤ ‖((rotated k l p)^(2*L)).trace x‖ :=
  keep_bound (tooLong_flag k l p b) (tooLong_commute k l p b)
    (tooLong_trace k l p b (2*L)) (pow_nonneg hm _) (tooLong_bound k l L p b hm hb) _ x

end FourierSchur.HaarTail

end
end

-- Haar Final Reference
section

/-! Lemma 7.4 with a reference system. The same pulse word and the same
observable act on every reference coordinate. The seed is still part
of the output, so the estimate has no reference dimension factor. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse Finset
open scoped TensorProduct
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner

theorem norm_bound_on_unit {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (A : E →ₗ[ℂ] V) {C : ℝ}
    (ha : ∀ x, ‖x‖ = 1 → ‖A x‖ ≤ C) (x : E) :
    ‖A x‖ ≤ ‖x‖ * C := by
  by_cases hx : x = 0
  · simp [hx]
  have hn : (‖x‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
  let y := (‖x‖:ℂ)⁻¹ • x
  have hy : ‖y‖ = 1 := by
    unfold y
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have he : A x = (‖x‖:ℂ) • A y := by
    rw [← map_smul,show (‖x‖:ℂ) • y = x from smul_inv_smul₀ hn _]
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  exact mul_le_mul_of_nonneg_left (ha y hy) (norm_nonneg _)

theorem unit_reference_sq {I E V : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A : E →ₗ[ℂ] V) {C : ℝ} (ha : ∀ x, ‖x‖ = 1 → ‖A x‖ ≤ C)
    (x : I → E) (hx : ∑ i, ‖x i‖^2 = 1) :
    (∑ i, ‖A (x i)‖^2) ≤ C^2 := by
  calc
    _ ≤ ∑ i, (‖x i‖*C)^2 :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_bound_on_unit A ha (x i)) _
    _ = _ := by simp only [mul_pow,← sum_mul,hx,one_mul]

variable {k l g r : ℕ} {C : ℝ} (dual : Bool) (D : Haar.Design (g*r))
    (p : ℕ → Pulse g r) (t : ℕ → ℝ) (h : ℕ)

/-- Linear action on the input data, including the coherent seed and
the physical time evolution before applying the observable. -/
def pulseAction (A : HaarExpand.WEnd k l g r) :
    States k l g r →ₗ[ℂ] Multi (Fin D.n) (W k l g r) where
  toFun ψ := diag (Fin D.n) A (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h)
  map_add' ψ φ := by
    apply PiLp.ext
    intro z
    simp only [diag_apply,pulseState,PiLp.add_apply,← prior_apply,
      OpenProduct.physical,retained,smul_add,map_add,initial,TensorProduct.add_tmul]
  map_smul' c ψ := by
    apply PiLp.ext
    intro z
    have he : retained D (c • ψ) z = c • retained D ψ z := smul_comm _ _ _
    simp only [diag_apply,pulseState,PiLp.smul_apply,RingHom.id_apply,
      OpenProduct.physical,he,map_smul,initial,← TensorProduct.smul_tmul',Pulse.run_smul]

/-- Transfer pointwise and summability bounds before specializing the
reference or the non-complete invariant space. -/
theorem reference_lift {I E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (A : E →ₗ[ℂ] V) (f : E → V)
    (he : ∀ x, A x = f x) {C : ℝ} (ha : ∀ x, ‖x‖ = 1 → ‖f x‖ ≤ C) (x : I → E) :
    (∀ [Fintype I], (∑ i, ‖x i‖^2) = 1 → (∑ i, ‖f (x i)‖^2) ≤ C^2) ∧
    (0 ≤ C → HasSum (fun i => ‖x i‖^2) 1 →
      (Summable fun i => ‖f (x i)‖^2) ∧ Real.sqrt (∑' i, ‖f (x i)‖^2) ≤ C) := by
  have hf : f = A := (funext he).symm
  subst f
  refine ⟨fun hx => unit_reference_sq A ha x hx,?_⟩
  intro hc hx
  have h₂ (i : I) : ‖A (x i)‖^2 ≤ C^2 * ‖x i‖^2 := by
    rw [mul_comm (C^2) (‖x i‖^2),← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_bound_on_unit A ha (x i)) _
  have hu := hx.summable.mul_left (C^2)
  have hs := Summable.of_nonneg_of_le (fun i => sq_nonneg ‖A (x i)‖) h₂ hu
  have ht := Real.sqrt_le_sqrt (Summable.tsum_le_tsum h₂ hs hu)
  rw [tsum_mul_left,hx.tsum_eq,mul_one,Real.sqrt_sq hc] at ht
  exact ⟨hs,ht⟩

theorem pulse_lift {I : Type*} (A : HaarExpand.WEnd k l g r)
    (ha : ∀ ψ : States k l g r, ‖ψ‖ = 1 →
      ‖diag (Fin D.n) A (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h)‖ ≤ C)
    (x : I → States k l g r) :
    let y := fun i => diag (Fin D.n) A
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D (x i) p t h)
    (∀ [Fintype I], (∑ i, ‖x i‖^2) = 1 → (∑ i, ‖y i‖^2) ≤ C^2) ∧
    (0 ≤ C → HasSum (fun i => ‖x i‖^2) 1 →
      (Summable fun i => ‖y i‖^2) ∧ Real.sqrt (∑' i, ‖y i‖^2) ≤ C) := by
  exact reference_lift (I:=I) (E:=States k l g r) (V:=Multi (Fin D.n) (W k l g r)) (C:=C)
    (pulseAction (k:=k) (l:=l) (g:=g) (r:=r) dual D p t h A)
    (fun ψ => diag (Fin D.n) A
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h))
    (fun _ => rfl) ha x

theorem pulse_reference {I : Type*} [Fintype I] (A : HaarExpand.WEnd k l g r)
    (ha : ∀ ψ : States k l g r, ‖ψ‖ = 1 →
      ‖diag (Fin D.n) A (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h)‖ ≤ C)
    (x : I → States k l g r) (hx : ∑ i, ‖x i‖^2 = 1) :
    (∑ i, ‖diag (Fin D.n) A
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D (x i) p t h)‖^2) ≤ C^2 :=
  (pulse_lift (k:=k) (l:=l) (g:=g) (r:=r) dual D p t h A ha x).1 hx

theorem pulse_reference_norm {I : Type} [Fintype I] (A : HaarExpand.WEnd k l g r)
    (hc : 0 ≤ C)
    (ha : ∀ ψ : States k l g r, ‖ψ‖ = 1 →
      ‖diag (Fin D.n) A (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h)‖ ≤ C)
    (x : I → States k l g r) (hx : ∑ i, ‖x i‖^2 = 1) :
    ‖(WithLp.toLp 2 (fun i => diag (Fin D.n) A
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D (x i) p t h)) :
        Multi I (Multi (Fin D.n) (W k l g r)))‖ ≤ C := by
  apply le_of_sq_le_sq _ hc
  rw [PiLp.norm_sq_eq_of_L2]
  exact pulse_reference (k:=k) (l:=l) (g:=g) (r:=r) dual D p t h A ha x hx

/-- An arbitrary orthonormal index set for the reference. The joint
input can be entangled. Its squared norm is the sum of the squared
norms of the coordinates in that basis. -/
theorem pulse_reference_arbitrary {I : Type*} (A : HaarExpand.WEnd k l g r)
    (hc : 0 ≤ C)
    (ha : ∀ ψ : States k l g r, ‖ψ‖ = 1 →
      ‖diag (Fin D.n) A (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h)‖ ≤ C)
    (x : I → States k l g r) (hx : HasSum (fun i => ‖x i‖^2) 1) :
    let y := fun i => diag (Fin D.n) A
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D (x i) p t h)
    (Summable fun i => ‖y i‖^2) ∧ Real.sqrt (∑' i, ‖y i‖^2) ≤ C := by
  exact (pulse_lift (k:=k) (l:=l) (g:=g) (r:=r) dual D p t h A ha x).2 hc hx

end FourierSchur.HaarDynamics

end
end

-- Haar Final Trace Route
section

/-! # Algorithm 7.2, line 1. Physical basis change and routed letter counts

A word in the ordinary orientation uses the physical matrix, and a dual
word uses its complex conjugate. The unchanged word is left untouched.
In the new basis the signed number is diagonal with modulus equal to
the literal number of positions in the selected group.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.HaarTail
open HaarPulse HaarLoops HaarTrace HaarPair Collective Finset Tableaux WordCasimir
open scoped Classical InnerProductSpace Matrix ComplexConjugate
attribute [local instance 9000] space_complete
variable {k l g r d : ℕ}

abbrev PairWords (k l g r : ℕ) := Word k (2*(g*r)) × Word l (2*(g*r))

def routeBasis (k l : ℕ) (p : Pulse g r) : Op (States k l g r) :=
  paired (if p.which then 1 else p.change.val)
    (if p.which then secondUnitary p.change p.dual else 1)

theorem routeBasis_inner (p : Pulse g r) (x y : States k l g r) :
    ⟪routeBasis k l p x,routeBasis k l p y⟫_ℂ = ⟪x,y⟫_ℂ := by
  unfold routeBasis
  apply paired_inner
  · split
    · simp
    · exact p.change.property.1
  · split
    · exact (second_ok _ _).1
    · simp

theorem route_diagonal (p : Pulse g r) (i : Letter g r) (x : States k l g r) :
    collective k l g r p.dual p.which i i (routeBasis k l p x) =
      routeBasis k l p (p.inBasis k l i i x) := by
  have h : p.change.val * p.change.valᴴ = 1 := p.change.property.2
  have h' : Haar.bar p.change.val * (Haar.bar p.change.val)ᴴ = 1 :=
    (Haar.bar_unitary p.change).2
  unfold routeBasis Pulse.inBasis moved Haar.conjugateBlock collective
  cases hw : p.which with
  | false =>
    simp only [Bool.false_and,Haar.oriented,Bool.false_eq_true,if_false,ops]
    rw [left_move _ _ h,sum_comm]
    simp only [_root_.sum_apply,_root_.smul_apply,map_sum,map_smul,smul_sum,smul_smul,
      Matrix.conjTranspose_apply]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [mul_comm (star (p.change.val i b)) (p.change.val i a)]
  | true =>
    cases hd : p.dual with
    | false =>
      simp only [Bool.true_and,Haar.oriented,Bool.false_eq_true,if_false,if_true,ops,
        secondUnitary]
      rw [right_move _ _ h,sum_comm]
      simp only [_root_.sum_apply,_root_.smul_apply,map_sum,map_smul,smul_sum,smul_smul,
        Matrix.conjTranspose_apply]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [mul_comm (star (p.change.val i b)) (p.change.val i a)]
    | true =>
      simp only [Bool.true_and,Haar.oriented,if_true,ops,secondUnitary,Collective.dual,
        _root_.neg_apply]
      rw [right_move _ _ h']
      simp only [_root_.sum_apply,_root_.smul_apply,_root_.neg_apply,map_sum,map_smul,
        map_neg,smul_sum,smul_smul,Matrix.conjTranspose_apply,Haar.bar_eq,star_star,smul_neg,sum_neg_distrib]

def countLetter (i : Fin d) (x : Word k d) := (univ.filter fun j => i = x j).card

theorem diagonal_word (i : Fin d) (x : Word k d) (v : V k d) :
    vec k d (E k i i v) x = (countLetter i x:ℂ) * vec k d v x := by
  have he (z : Word k d) : HaarPair.entry i i x z =
      if z = x then (countLetter i x:ℂ) else 0 := by
    have hv (a : Fin k) :
        site a i i (ket z) = if i = z a then ket z else 0 := by
      rw [site_ket]
      split
      · next h => rw [h,Function.update_eq_self]
      · rfl
    simp only [HaarPair.entry,E,Collective.units,LinearMap.sum_apply,hv,map_sum,Finset.sum_apply,
      apply_ite (vec k d),map_zero,ite_apply,Pi.zero_apply]
    by_cases hz : z = x
    · subst z
      simp [ket,vec,countLetter,Finset.sum_boole]
    · simp [ket,vec,hz,Ne.symm hz]
  rw [via_entry]
  simp only [he,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]

def groupCountWord (a : Fin g) (x : Word k (2*(g*r))) :=
  (univ.filter fun j => ((HaarExpand.alphabet g r).symm (x j)).2.1 = a).card

theorem count_sum (a : Fin g) (x : Word k (2*(g*r))) :
    ∑ i ∈ group r a, (countLetter (letterIndex i) x : ℂ) = (groupCountWord a x:ℂ) := by
  have hi (i : Alphabet g r) (j : Fin k) :
      letterIndex i = x j ↔ i = (HaarExpand.alphabet g r).symm (x j) :=
    ((HaarExpand.alphabet g r).eq_symm_apply).symm
  simp only [countLetter,← sum_boole,hi]
  rw [sum_comm]
  simp [group,groupCountWord,sum_boole]

def routeCount (p : Pulse g r) (a : Fin g) (x : PairWords k l g r) : ℕ :=
  if p.which then groupCountWord a x.2 else groupCountWord a x.1

def signedCount (p : Pulse g r) (a : Fin g) (x : PairWords k l g r) : ℝ :=
  if p.which && p.dual then -(routeCount p a x:ℝ) else (routeCount p a x:ℝ)

theorem abs_signedCount (p : Pulse g r) (a : Fin g) (x : PairWords k l g r) :
    |signedCount p a x| = (routeCount p a x:ℝ) := by
  unfold signedCount
  split <;> simp

theorem read_left_diag (v : States k l g r) (x : PairWords k l g r) (i : Letter g r) :
    (leftOp i i v).val x = (countLetter i x.1:ℂ) * v.val x := by
  change vec k _ (E k i i (first x.2 v.val)) x.1 = _
  rw [diagonal_word,read_first]

theorem read_right_diag (v : States k l g r) (x : PairWords k l g r) (i : Letter g r) :
    (rightOp i i v).val x = (countLetter i x.2:ℂ) * v.val x := by
  change vec l _ (E l i i (second x.1 v.val)) x.2 = _
  rw [diagonal_word,read_second]

theorem routed_count (p : Pulse g r) (a : Fin g) (v : States k l g r) (x : PairWords k l g r) :
    (routeBasis k l p (groupData k l p a v)).val x =
      (signedCount p a x:ℂ) * (routeBasis k l p v).val x := by
  simp only [groupData,_root_.sum_apply,map_sum,← route_diagonal,Submodule.coe_sum,
    WithLp.ofLp_sum,Finset.sum_apply]
  unfold signedCount routeCount collective
  cases hw : p.which <;> cases hd : p.dual <;>
    simp only [Haar.oriented,Collective.dual,ops,Bool.true_and,Bool.false_and,
      Bool.false_eq_true,if_true,if_false,_root_.neg_apply,Submodule.coe_neg,
      PiLp.neg_apply,read_left_diag,read_right_diag,← sum_mul,sum_neg_distrib,
      count_sum,Complex.ofReal_natCast,Complex.ofReal_neg,neg_mul]

end FourierSchur.HaarTail

end
end

-- Haar Final Trace Uncompute
section

/-! # Algorithm 7.2, lines 3–5. Length flags survive the physical pulse

Both endpoints of every term of the moving Hamiltonian belong to the
same group. We lift this identity to the invariant domain, differentiate
the conjugated number operator, and transfer the resulting conservation
law to the joint flag. Durations can be positive or negative.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarPulse Pulse HaarDynamics Finset Collective HaarQuadrature
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r : ℕ}

theorem groupData_entry (k l : ℕ) (p : Pulse g r) (a : Fin g) (i j : Alphabet g r)
    (he : i.2.1 = j.2.1) :
    Commute (groupData k l p a) (p.inBasis k l (letterIndex i) (letterIndex j)) := by
  have hi (x y : Alphabet g r) : letterIndex x = letterIndex y ↔ x = y :=
    (HaarExpand.alphabet g r).injective.eq_iff
  have hm : UnitsLaw (fun i j : Alphabet g r => p.inBasis k l (letterIndex i) (letterIndex j)) := by
    intro x y u v
    have h := moved_law (E:=HaarTrace.Op (States k l g r))
      (A:=collective k l g r p.dual p.which) p.change (collective_law k l g r p.dual p.which)
      (letterIndex x) (letterIndex y) (letterIndex u) (letterIndex v)
    simp only [hi] at h
    exact h
  apply sub_eq_zero.mp
  change bracket (groupData k l p a) (p.inBasis k l (letterIndex i) (letterIndex j)) = 0
  rw [groupData,bracket_sum_left]
  simp only [hm _ _ _ _,sum_sub_distrib,sum_ite_eq',sum_ite_eq]
  simp [group,he]

theorem groupData_pair (k l : ℕ) (p : Pulse g r) (a : Fin g) (i j : Alphabet g r)
    (he : i.2.1 = j.2.1) (B : Fock.Op (Joint g r)) :
    Commute (dataMap (States k l g r) g r (groupData k l p a))
      (applyPair (p.inBasis k l (letterIndex i) (letterIndex j)) B) := by
  rw [← (product_map _ _).1]
  exact ((groupData_entry k l p a i j he).map (dataMap (States k l g r) g r)).mul_right
    (independent_map _ _)

theorem groupData_H (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    Commute (dataMap (States k l g r) g r (groupData k l p a)) (p.H k l) := by
  rw [p.H_expansion]
  apply Commute.sum_right
  intro m _
  let i : Alphabet g r := (1,m.2.1,m.2.2.1)
  let j : Alphabet g r := (0,m.2.1,m.2.2.2)
  exact ((groupData_pair k l p a i j rfl (entry r p.momentum false m)).smul_right _).add_right
    ((groupData_pair k l p a j i rfl (entry r p.momentum true m)).smul_right _)

theorem group_H (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    Commute (groupNumber k l p a) (p.physicalH k l) := by
  have hc : Commute (data_ready g r (groupData k l p a)).op (p.H_ready k l).op := by
    apply Subtype.ext
    exact (groupData_H k l p a).eq
  rw [← group_lift,p.physicalH_eq]
  exact (hc.map (family k l g r).lift).smul_right _

theorem conserved {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedSpace ℝ U] [IsScalarTower ℝ ℂ U] {H N : Module.End ℂ U} (G : Flow H)
    (hd : Post G N) (hc : Commute N H) (t : ℝ) : Commute N (op G t) := by
  apply LinearMap.ext
  intro x
  have h := DFunLike.congr_fun (HaarDynamics.fixed G N hd hc.eq t) x
  rw [evolve_apply] at h
  apply (G.U (-t)).injective
  change G.U (-t) (N (G.U t x)) = G.U (-t) (G.U t (N x))
  rw [cancel,h]

theorem group_pulse (k l : ℕ) (p : Pulse g r) (a : Fin g) (t : ℝ) :
    Commute (groupNumber k l p a) (op (p.groupH k l) t) := by
  apply conserved _ _ (group_H k l p a)
  rw [← group_lift]
  exact p.groupH_post k l (data_ready g r (groupData k l p a)).op

theorem tooLong_pulse (k l : ℕ) (p : Pulse g r) (b : ℕ) (a : Fin g) (t : ℝ) :
    Commute (tooLong k l p b a) (op (p.groupH k l) t) :=
  (sectors k l p a).high_commute (group_self k l p a) _ (group_pulse k l p a t)

theorem lengthGood_pulse (k l : ℕ) (p : Pulse g r) (b : ℕ) (t : ℝ) :
    Commute (lengthGood k l p b) (op (p.groupH k l) t) :=
  (keep_commute (fun i => (tooLong_pulse k l p b i t).symm) _).symm

theorem overflow_pulse (k l : ℕ) (p : Pulse g r) (b : ℕ) (t : ℝ) (x : W k l g r) :
    overflow k l p b ((p.groupH k l).U t x) = (p.groupH k l).U t (overflow k l p b x) :=
  DFunLike.congr_fun ((Commute.one_left _).sub_left (lengthGood_pulse k l p b t)).eq x

end FourierSchur.HaarTail

end
end

-- Haar Final Trace Theorem
section

/-! # Lemma 7.4. Both moment estimates after a common physical prefix

Here L is large enough for the fixed duration exponent, c bounds the
power of L in the pulse count, and exp(a L) bounds the alphabet size.
The estimates use the observable Z and the pinched rotated data matrix,
not their skew-adjoint multiples. No hypothesis on a polynomial
approximation, a weak error, or an intermediate state is required.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse HaarFinalParam
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l g r L c h : ℕ} {a C : ℝ} [NeZero g] [NeZero r]

/-- The degree allowance includes length one and all lengths through L+1.
For the last two bounds q can be chosen independently of the prefix. -/
theorem lemma_7_4 (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*a+1 ≤ L)
    (hs₀ : 4*cut L c ≤ g*r) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hC : 128*a ≤ C) (hD : D.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hψ : ‖ψ‖ = 1)
    (hp : ∀ i < h, HaarExpand.Allowed dual (p i)) (ht : ∀ i < h, |t i| ≤ duration L c)
    (q : Pulse g r) (hq : HaarExpand.Allowed dual q) :
    let x := pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h
    let Z := (family k l g r).lift.mapMatrix (HaarExpand.zMatrix k l q)
    let T := (family k l g r).lift.mapMatrix (HaarExpand.tMatrix k l q)
    let M := fun j : ℕ => Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^j
    (∀ ps : List (Pulse g r), (∀ q' ∈ ps, HaarExpand.Allowed dual q') →
      ps.length+1 ≤ L+1 →
      ‖diag (Fin D.n) (HaarExpand.bracketList k l ps q) x‖ ≤ M (ps.length+1)) ∧
    ‖diag (Fin D.n) (Z^(2*L)).trace x‖ ≤ M L ∧
    ‖diag (Fin D.n) (T^(2*L)).trace x‖ ≤ M L := by
  have hr := full_regime (g:=g) (r:=r) (D:=D) hL hs₀ hs hC hD
  have hw := actual_weak (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t
    hL ha hl hs hh hk hk' hψ hp ht
  refine ⟨fun ps hps hj => ?_,?_⟩
  · exact bracket_moment (k:=k) (l:=l) (g:=g) (r:=r) (ψ:=ψ) (D:=D) (p:=p) (t:=t)
      hL ha hs hh hr hk hk' hψ hp ht hw ps q hq hps hj
  · exact even_moment (k:=k) (l:=l) (g:=g) (r:=r) (ψ:=ψ) (D:=D) (p:=p) (t:=t)
      hL ha hs hh hr hk hk' hψ hp ht hw q hq

/-- The reference index can have arbitrary finite cardinality. The same
design and all pulses are used on all reference amplitudes. -/
theorem lemma_7_4_reference {I : Type} [Fintype I]
    (dual : Bool) (D : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*a+1 ≤ L)
    (hs₀ : 4*cut L c ≤ g*r) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hC : 128*a ≤ C) (hD : D.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hx : ∑ i, ‖x i‖^2 = 1)
    (hp : ∀ i < h, HaarExpand.Allowed dual (p i)) (ht : ∀ i < h, |t i| ≤ duration L c)
    (q : Pulse g r) (hq : HaarExpand.Allowed dual q) :
    let result := fun B : HaarExpand.WEnd k l g r =>
      (WithLp.toLp 2 fun i => diag (Fin D.n) B
        (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D (x i) p t h) :
          Multi I (Multi (Fin D.n) (W k l g r)))
    let Z := (family k l g r).lift.mapMatrix (HaarExpand.zMatrix k l q)
    let T := (family k l g r).lift.mapMatrix (HaarExpand.tMatrix k l q)
    let M := fun j : ℕ => Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^j
    (∀ ps : List (Pulse g r), (∀ q' ∈ ps, HaarExpand.Allowed dual q') →
      ps.length+1 ≤ L+1 →
      ‖result (HaarExpand.bracketList k l ps q)‖ ≤ M (ps.length+1)) ∧
    ‖result (Z^(2*L)).trace‖ ≤ M L ∧ ‖result (T^(2*L)).trace‖ ≤ M L := by
  have hb (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :=
    lemma_7_4 (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t hL ha hl hs₀ hs hC hD
      hh hk hk' hψ hp ht q hq
  have hpos (j : ℕ) : 0 ≤ Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^j :=
    mul_nonneg (Real.exp_pos _).le (pow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _)
  refine ⟨fun ps hps hj => ?_,?_,?_⟩
  · exact pulse_reference_norm (k:=k) (l:=l) (g:=g) (r:=r) dual D p t h
      (HaarExpand.bracketList k l ps q) (hpos (ps.length+1))
      (fun ψ hψ => (hb ψ hψ).1 ps hps hj) x hx
  · exact pulse_reference_norm (k:=k) (l:=l) (g:=g) (r:=r) dual D p t h
      (((family k l g r).lift.mapMatrix (HaarExpand.zMatrix k l q))^(2*L)).trace
      (hpos L) (fun ψ hψ => (hb ψ hψ).2.1) x hx
  · exact pulse_reference_norm (k:=k) (l:=l) (g:=g) (r:=r) dual D p t h
      (((family k l g r).lift.mapMatrix (HaarExpand.tMatrix k l q))^(2*L)).trace
      (hpos L) (fun ψ hψ => (hb ψ hψ).2.2) x hx

/-- Reference amplitudes indexed by any orthonormal basis, also when the
index type is infinite. Summability is proved for each output. -/
theorem lemma_7_4_arbitrary {I : Type*}
    (dual : Bool) (D : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*a+1 ≤ L)
    (hs₀ : 4*cut L c ≤ g*r) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hC : 128*a ≤ C) (hD : D.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hx : HasSum (fun i => ‖x i‖^2) 1)
    (hp : ∀ i < h, HaarExpand.Allowed dual (p i)) (ht : ∀ i < h, |t i| ≤ duration L c)
    (q : Pulse g r) (hq : HaarExpand.Allowed dual q) :
    let normBound := fun (B : HaarExpand.WEnd k l g r) (b : ℝ) =>
      let y := fun i => diag (Fin D.n) B
        (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D (x i) p t h)
      (Summable fun i => ‖y i‖^2) ∧ Real.sqrt (∑' i, ‖y i‖^2) ≤ b
    let Z := (family k l g r).lift.mapMatrix (HaarExpand.zMatrix k l q)
    let T := (family k l g r).lift.mapMatrix (HaarExpand.tMatrix k l q)
    let M := fun j : ℕ => Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^j
    (∀ ps : List (Pulse g r), (∀ q' ∈ ps, HaarExpand.Allowed dual q') →
      ps.length+1 ≤ L+1 →
      normBound (HaarExpand.bracketList k l ps q) (M (ps.length+1))) ∧
    normBound (Z^(2*L)).trace (M L) ∧ normBound (T^(2*L)).trace (M L) := by
  have hb (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :=
    lemma_7_4 (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t hL ha hl hs₀ hs hC hD
      hh hk hk' hψ hp ht q hq
  have hpos (j : ℕ) : 0 ≤ Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^j :=
    mul_nonneg (Real.exp_pos _).le (pow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _)
  refine ⟨fun ps hps hj => ?_,?_,?_⟩
  · exact pulse_reference_arbitrary (k:=k) (l:=l) (g:=g) (r:=r) dual D p t h
      (HaarExpand.bracketList k l ps q) (hpos (ps.length+1))
      (fun ψ hψ => (hb ψ hψ).1 ps hps hj) x hx
  · exact pulse_reference_arbitrary (k:=k) (l:=l) (g:=g) (r:=r) dual D p t h
      (((family k l g r).lift.mapMatrix (HaarExpand.zMatrix k l q))^(2*L)).trace
      (hpos L) (fun ψ hψ => (hb ψ hψ).2.1) x hx
  · exact pulse_reference_arbitrary (k:=k) (l:=l) (g:=g) (r:=r) dual D p t h
      (((family k l g r).lift.mapMatrix (HaarExpand.tMatrix k l q))^(2*L)).trace
      (hpos L) (fun ψ hψ => (hb ψ hψ).2.2) x hx

end FourierSchur.HaarDynamics

end
end

-- Haar Final Trace Schedule
section

/-! # Specialization of Lemma 7.4 to equations (7.2) and (7.4)

We use the Walsh coefficients from the fourfold commutator calculation.
The two array choices fix M₁ and M₂. The other bits choose a word,
a position or momentum, and the real or imaginary phase.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse HaarFinalParam
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner

variable {k l g r K D j L c h : ℕ} {a C : ℝ}

def walshGroup (g : ℕ) (hg : ∃ b : ℕ, g = 2^b) : Haar.Group g :=
  ⟨Matrix.of FockCoupling.walsh, by
    obtain ⟨b,rfl⟩ := hg
    apply Matrix.mem_unitaryGroup_iff.mpr
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [Matrix.star_apply,Matrix.of_apply,FockWalsh.walsh_real]
    exact FockWalsh.walsh_orthogonal i j⟩

theorem walshGroup_entry (hg : ∃ b : ℕ, g = 2^b) (i j : Fin g) :
    (walshGroup g hg).val i j = FockCoupling.walsh i j := rfl

abbrev PulseChoice := Bool × Bool × Bool × Bool

def chosen (r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (q : PulseChoice) : Pulse g r :=
  HaarExpand.scheduled r (walshGroup g hg) dual q.1 q.2.1 q.2.2.1 q.2.2.2

theorem chosen_allowed (r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (q : PulseChoice) :
    HaarExpand.Allowed dual (chosen r hg dual q) :=
  HaarExpand.scheduled_allowed r _ _ _ _ _ _

theorem chosen_count (hg : g = Moments.groupCount K (bits L c D)) :
    ∃ b : ℕ, g = 2^b :=
  ⟨bits L c D - Moments.groupBits K (bits L c D),hg⟩

theorem chosen_regime (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) :
    4*cut L c ≤ g*r ∧ ((g*r:ℕ):ℝ) ≤ Real.exp ((a+1)*L) ∧
    (∀ n j : ℕ, j ≤ D → n ≤ K → n ≤ j*D → n ≤ g*r*r) := by
  obtain ⟨hb,hm,hs⟩ := padded_size hL ha hD
  rw [hg,hr,Moments.group_partition]
  exact ⟨hm,hs,fun n j hj hn hs' => Moments.padded_capacity hj hb hn hs'⟩

theorem chosen_nonzero (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) : NeZero (g*r) := by
  rw [hg,hr,Moments.group_partition]
  exact ⟨by positivity⟩

/-- The actual Walsh schedule with the rounded grouping of (7.2). The
pulses in the observable and in the state can be chosen independently.
No validity witness or abstract flow is an input. -/
theorem lemma_7_4_schedule {I : Type*}
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero (g*r) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (q : PulseChoice) :
    let op := chosen r (chosen_count hg) dual
    let normBound := fun (B : HaarExpand.WEnd k l g r) (b : ℝ) =>
      let y := fun i => diag (Fin dist.n) B
        (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h)
      (Summable fun i => ‖y i‖^2) ∧ Real.sqrt (∑' i, ‖y i‖^2) ≤ b
    let Z := (family k l g r).lift.mapMatrix (HaarExpand.zMatrix k l (op q))
    let T := (family k l g r).lift.mapMatrix (HaarExpand.tMatrix k l (op q))
    let M := fun n : ℕ => Real.exp ((4*(a+1))*L) * ((L:ℝ)^(degree c))^n
    (∀ ps : List PulseChoice, ps.length+1 ≤ L+1 →
      normBound (HaarExpand.bracketList k l (ps.map op) (op q)) (M (ps.length+1))) ∧
    normBound (Z^(2*L)).trace (M L) ∧ normBound (T^(2*L)).trace (M L) := by
  obtain ⟨hm,hs,_⟩ := chosen_regime hL ha hD hg hr
  have hc := cut_pos hL c
  let _ : NeZero g := ⟨by intro hz; rw [hz,zero_mul] at hm; omega⟩
  let _ : NeZero r := ⟨by intro hz; rw [hz,mul_zero] at hm; omega⟩
  let op := chosen r (chosen_count hg) dual
  have ho (w : PulseChoice) : HaarExpand.Allowed dual (op w) :=
    chosen_allowed r (chosen_count hg) dual w
  have hb := lemma_7_4_arbitrary (k:=k) (l:=l) (g:=g) (r:=r) (a:=a+1) (c:=c)
    dual dist x (op ∘ p) t hL (by linarith) hl hm hs hC hd hh hk hk' hx
    (fun i _ => ho (p i)) ht (op q) (ho q)
  refine ⟨fun ps hj => ?_,hb.2⟩
  have hp : ∀ w ∈ ps.map op, HaarExpand.Allowed dual w := by
    intro w hw
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
    exact ho v
  simpa only [List.length_map] using hb.1 (ps.map op) hp (by rwa [List.length_map])

end FourierSchur.HaarDynamics

end
end

-- Haar Final Trace Flag
section

/-! # Algorithm 7.2. The physical overflow bound after any allowed prefix

The design seed is retained. The estimate is uniform in an arbitrary
orthonormal reference index and pays for all flags at once.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarPulse Pulse HaarDynamics HaarFinalParam Finset
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner

theorem compare_seed {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype I]
    {A B : Module.End ℂ E} {m : ℝ} (hm : 0 ≤ m) (h : ∀ x, m * ‖A x‖ ≤ ‖B x‖)
    (x : Multi I E) : m * ‖diag I A x‖ ≤ ‖diag I B x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_pow,diag_apply,diag_apply]
  exact pow_le_pow_left₀ (by positivity) (h _) _

theorem compare_reference {I E : Type*} [NormedAddCommGroup E] {x y : I → E}
    {m B : ℝ} (hm : 0 < m) (h : ∀ i, m * ‖x i‖ ≤ ‖y i‖)
    (hs : Summable fun i => ‖y i‖^2) (hb : Real.sqrt (∑' i, ‖y i‖^2) ≤ B) :
    (Summable fun i => ‖x i‖^2) ∧ Real.sqrt (∑' i, ‖x i‖^2) ≤ B/m := by
  have hi (i : I) : ‖x i‖^2 ≤ (m⁻¹)^2 * ‖y i‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((le_inv_mul_iff₀ hm).mpr (h i)) _
  have hu := hs.mul_left ((m⁻¹)^2)
  have hx := Summable.of_nonneg_of_le (fun i => sq_nonneg ‖x i‖) hi hu
  have ht := Real.sqrt_le_sqrt (Summable.tsum_le_tsum hi hx hu)
  rw [tsum_mul_left,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr hm.le)] at ht
  rw [div_eq_inv_mul]
  exact ⟨hx,ht.trans (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hm.le))⟩

def capacity (r L c : ℕ) : ℕ := 2*r*L^(degree c)

theorem capacity_sufficient {L : ℕ} (hL : 240 ≤ L) (c r : ℕ) :
    2*(r:ℝ)^2*(L:ℝ)^(degree c) ≤ (capacity r L c:ℝ)^2 := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hm : (1:ℝ) ≤ (L:ℝ)^degree c := one_le_pow₀ hl
  unfold capacity
  push_cast
  calc
    _ ≤ 2*(r:ℝ)^2*(L:ℝ)^(degree c) * (2*(L:ℝ)^degree c) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    _ = _ := by ring

variable {k l g r K D L c h : ℕ} {a C A : ℝ}

/-- The complement of the joint length-good projector satisfies the
same Markov bound independently of the group count. -/
theorem length_markov {I : Type*} [NeZero r] {n : ℕ}
    (p : Pulse g r) (x : I → Multi (Fin n) (W k l g r)) (hL : 240 ≤ L)
    (hl : Real.exp (A+4*a) ≤ L)
    (hm : let y := fun i => diag (Fin n) ((rotated k l p)^(2*L)).trace (x i)
          (Summable fun i => ‖y i‖^2) ∧
          Real.sqrt (∑' i, ‖y i‖^2) ≤ Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^L) :
    let v := fun i => diag (Fin n) (overflow k l p (capacity r L c)) (x i)
    (Summable fun i => ‖v i‖^2) ∧ Real.sqrt (∑' i, ‖v i‖^2) ≤ Real.exp (-(A*L)) := by
  have hp : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hs := overflow_bound k l L p (capacity r L c) (by positivity : 0 ≤ (L:ℝ)^degree c)
    (capacity_sufficient hL c r)
  have he (i : I) := compare_seed (I:=Fin n) (E:=W k l g r) (by positivity) hs (x i)
  have ht := compare_reference (I:=I) (E:=Multi (Fin n) (W k l g r))
    (x:=fun i => diag (Fin n) (overflow k l p (capacity r L c)) (x i))
    (y:=fun i => diag (Fin n) ((rotated k l p)^(2*L)).trace (x i))
    (m:=((L:ℝ)^degree c)^(2*L)) (by positivity) he hm.1 hm.2
  exact ⟨ht.1,ht.2.trans (tail_exp hL hl c)⟩

/-- All pulses, including the observed group test, are chosen from the
actual Walsh schedule of (7.4). The flag threshold is b² in Algorithm 7.2. -/
theorem schedule_overflow {I : Type*}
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
    let v := fun i => diag (Fin dist.n) (overflow k l (op q) (capacity r L c))
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h)
    (Summable fun i => ‖v i‖^2) ∧ Real.sqrt (∑' i, ‖v i‖^2) ≤ Real.exp (-(A*L)) := by
  let op := chosen r (chosen_count hg) dual
  let _ : NeZero r := ⟨by rw [hr,Moments.groupSize]; positivity⟩
  have ht' := lemma_7_4_schedule (k:=k) (l:=l) (g:=g) (r:=r) (K:=K) (c:=c)
    (h:=h) hg hr dual dist x p t hL ha hl hD hC hd hh hk hk' hx ht q
  exact length_markov (k:=k) (l:=l) (g:=g) (r:=r) (c:=c) (n:=dist.n)
    (op q) (fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h)
    hL hA ht'.2.2

end FourierSchur.HaarTail

end
end

-- Haar Final Trace Guard
section

/-! # Algorithm 7.2. Applying the identity on the overflow branch

This section isolates the contribution of the length test. It compares
the ideal pulse to the same pulse with the length check, acting as the
identity on flagged inputs. The comparison includes the seed and an
arbitrary reference basis, uniformly in the pulse duration.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarPulse Pulse HaarDynamics HaarFinalParam
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  {P : Module.End ℂ U} {R : U ≃ₗᵢ[ℂ] U}

def guarded (P : Module.End ℂ U) (R : U ≃ₗᵢ[ℂ] U) : Module.End ℂ U :=
  R.toLinearEquiv.toLinearMap * (1-P) + P

theorem guarded_apply (P : Module.End ℂ U) (R : U ≃ₗᵢ[ℂ] U) (x : U) :
    guarded P R x = R (x - P x) + P x := rfl

theorem Flag.guarded_norm (hp : Flag P) (hc : ∀ x, P (R x) = R (P x)) (x : U) :
    ‖guarded P R x‖ = ‖x‖ := by
  have hz : ⟪P x,R (x - P x)⟫_ℂ = 0 := by
    rw [hp.paired,hc,map_sub,hp.idem,sub_self,map_zero,inner_zero_right]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [guarded_apply,add_comm,hp.split_sq x,LinearMap.sub_apply,Module.End.one_apply,
    sq,sq,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hz,
    LinearIsometryEquiv.norm_map]

theorem Flag.guarded_inverse (hp : Flag P) (hc : ∀ x, P (R x) = R (P x))
    (S : U ≃ₗᵢ[ℂ] U) (hs : ∀ x, S (R x) = x) (x : U) :
    guarded P S (guarded P R x) = x := by
  have he : P (guarded P R x) = P x := by
    rw [guarded_apply,map_add,hc,map_sub,hp.idem,sub_self,map_zero,zero_add]
  rw [guarded_apply,he,guarded_apply,add_sub_cancel_right,hs,sub_add_cancel]

theorem guarded_error (P : Module.End ℂ U) (R : U ≃ₗᵢ[ℂ] U) (x : U) :
    ‖(guarded P R - R.toLinearEquiv.toLinearMap) x‖ ≤ 2*‖P x‖ := by
  change ‖guarded P R x - R x‖ ≤ _
  rw [guarded_apply,map_sub,show R x - R (P x) + P x - R x = P x - R (P x) by abel]
  simpa only [LinearIsometryEquiv.norm_map,two_mul] using norm_sub_le (P x) (R (P x))

variable {k l g r K D L c h : ℕ} {a C A : ℝ}

def checked (k l : ℕ) (p : Pulse g r) (b : ℕ) (t : ℝ) : W k l g r ≃ₗᵢ[ℂ] W k l g r where
  toLinearMap := guarded (overflow k l p b) ((p.groupH k l).U t)
  invFun := guarded (overflow k l p b) ((p.groupH k l).U (-t))
  left_inv := (overflow_flag k l p b).guarded_inverse (overflow_pulse k l p b t)
    _ (cancel (p.groupH k l) t)
  right_inv := (overflow_flag k l p b).guarded_inverse (overflow_pulse k l p b (-t))
    _ (fun x => by rw [← Flow.add,add_neg_cancel,Flow.zero])
  norm_map' := (overflow_flag k l p b).guarded_norm (overflow_pulse k l p b t)

theorem checked_branches (p : Pulse g r) (b : ℕ) (t : ℝ) (x : W k l g r) :
    (overflow k l p b x = 0 → checked k l p b t x = (p.groupH k l).U t x) ∧
    (overflow k l p b x = x → checked k l p b t x = x) := by
  have he : checked k l p b t x =
      (p.groupH k l).U t (x-overflow k l p b x) + overflow k l p b x := rfl
  constructor <;> intro hx <;> simp [he,hx]

theorem checked_seed {n : ℕ} (p : Pulse g r) (b : ℕ) (t : ℝ)
    (x : Multi (Fin n) (W k l g r)) :
    (2:ℝ)⁻¹ * ‖repeatU (Fin n) (checked k l p b t) x -
      repeatU (Fin n) ((p.groupH k l).U t) x‖ ≤ ‖diag (Fin n) (overflow k l p b) x‖ := by
  let U := (p.groupH k l).U t
  let P := overflow k l p b
  have h (v : W k l g r) : (2:ℝ)⁻¹ * ‖(guarded P U - U.toLinearEquiv.toLinearMap) v‖ ≤ ‖P v‖ :=
    (inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (guarded_error P U v)
  exact compare_seed (E:=W k l g r) (I:=Fin n) (A:=guarded P U - U.toLinearEquiv.toLinearMap)
    (B:=P) (by norm_num) h x

theorem schedule_length_error {I : Type*}
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero (g*r) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (q : PulseChoice) (u : ℝ) (hA : Real.exp (A+4*(a+1)) ≤ L) :
    let op := chosen r (chosen_count hg) dual
    let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h
    let e := fun i => repeatU (Fin dist.n) (checked k l (op q) (capacity r L c) u) (v i) -
      repeatU (Fin dist.n) (((op q).groupH k l).U u) (v i)
    (Summable fun i => ‖e i‖^2) ∧ Real.sqrt (∑' i, ‖e i‖^2) ≤ 2*Real.exp (-(A*L)) := by
  intro op v e
  have hb := schedule_overflow (k:=k) (l:=l) (g:=g) (r:=r) (K:=K) (c:=c) (h:=h)
    hg hr dual dist x p t hL ha hl hD hC hd hh hk hk' hx ht q hA
  have he := compare_reference (I:=I) (E:=Multi (Fin dist.n) (W k l g r))
    (x:=e) (y:=fun i => diag (Fin dist.n) (overflow k l (op q) (capacity r L c)) (v i))
    (m:=(2:ℝ)⁻¹) (by norm_num)
    (fun i => checked_seed (k:=k) (l:=l) (g:=g) (r:=r) (op q) (capacity r L c) u (v i))
    hb.1 hb.2
  rw [div_inv_eq_mul,mul_comm _ (2:ℝ)] at he
  exact he

end FourierSchur.HaarTail

end
end

-- Pulse Coordinate Tail
section

/-! # Appendix H.1. The union of all coordinate norm failures
There is one event for the whole register, independent of the seed and
the reference index. The bound uses the Z moment on the actual prefix.
-/
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseCoordinate
open FockUnitary HaarLoops HaarPulse Pulse HaarDynamics HaarFinalParam HaarTail
open MeasureTheory Finset
open scoped Classical Matrix.Norms.L2Operator
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l g r L c : ℕ}

def bad (p : Pulse g r) (R : ℝ) : Set (Point g r) :=
  {u | ∃ a : Fin g, R < ‖block p a u‖}

theorem bad_measurable (p : Pulse g r) (R : ℝ) : MeasurableSet (bad p R) := by
  rw [bad,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun a => measurableSet_lt measurable_const
    (block_continuous p a).norm.measurable

theorem bad_trace (p : Pulse g r) (u : Point g r) {R : ℝ} (hR : 0 ≤ R)
    (hb : u ∈ bad p R) (hL : 0 < L) :
    R^(2*L) ≤ ‖((coord p u)^(2*L)).trace‖ := by
  obtain ⟨a,ha⟩ := hb
  exact (pow_le_pow_left₀ hR (ha.le.trans (block_norm p a u)) _).trans
    (hermitian_even (coord_self p u) hL)

theorem good_margin (p : Pulse g r) (u : Point g r) {R t : ℝ} {q : ℕ}
    (hg : u ∉ bad p R) (ht : |t| ≤ 1) (hq : 2*R ≤ q) (hq' : 0 < q) (a : Fin g) :
    ‖((t:ℂ) / q) • block p a u‖ ≤ 1/2 := by
  have hu : ‖block p a u‖ ≤ R := le_of_not_gt fun h => hg ⟨a,h⟩
  rw [norm_smul,norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < q)).mpr
  have := mul_le_mul_of_nonneg_right ht (norm_nonneg (block p a u))
  linarith

theorem finite_tail (p : Pulse g r) {R : ℝ} (hR : 0 ≤ R) (hL : 0 < L)
    (v : D k l g r) :
    R^(2*L) * ‖cutMap (bad_measurable p R) (waves p.momentum v)‖ ≤
      ‖((HaarExpand.zMatrix k l p)^(2*L)).trace.val v‖ := by
  let w := ((HaarExpand.zMatrix k l p)^(2*L)).trace.val v
  have hn : ‖waves p.momentum w‖ = ‖w‖ := (measureBasis p.momentum).norm_map w
  refine (cut_markov (bad_measurable p R) (waves p.momentum v) (waves p.momentum w)
    (pow_nonneg hR (2*L)) ?_).trans_eq hn
  filter_upwards [waves_ae p.momentum v,waves_ae p.momentum w] with u hv hw
  intro h
  rw [hv,hw]
  unfold w
  rw [read_trace,norm_smul]
  exact mul_le_mul_of_nonneg_right (bad_trace p u hR h hL) (norm_nonneg _)

def basisMap (k l g r : ℕ) (q : Bool) :
    W k l g r →ₗᵢ[ℂ] Waves (States k l g r) g r :=
  seen (B:=Waves (States k l g r) g r) (family k l g r) (measureBasis (H:=States k l g r) (g:=g) (r:=r) q)

def failed (k l : ℕ) (p : Pulse g r) (R : ℝ) :
    W k l g r →ₗ[ℂ] Waves (States k l g r) g r :=
  sector (H:=States k l g r) (μ:=(volume : Measure (Point g r))) (family k l g r)
    (measureBasis (H:=States k l g r) (g:=g) (r:=r) p.momentum) (bad_measurable p R)

theorem failed_apply (p : Pulse g r) (R : ℝ) (v : W k l g r) :
    failed k l p R v =
      cutMap (μ:=volume) (H:=States k l g r) (bad_measurable p R)
        (basisMap k l g r p.momentum v) := rfl

theorem finite_seen (p : Pulse g r) {R : ℝ} (hR : 0 ≤ R) (hL : 0 < L)
    (v : D k l g r) :
    R^(2*L) * ‖cutMap (μ:=volume) (H:=States k l g r) (bad_measurable p R)
      (measureBasis (H:=States k l g r) (g:=g) (r:=r) p.momentum v)‖ ≤
      ‖((HaarExpand.zMatrix k l p)^(2*L)).trace.val v‖ := by
  have ht : measureBasis (H:=States k l g r) (g:=g) (r:=r) p.momentum v =
      waves p.momentum v := rfl
  rw [ht]
  exact finite_tail p hR hL v

theorem tail (p : Pulse g r) {R : ℝ} (hR : 0 ≤ R) (hL : 0 < L)
    (v : W k l g r) :
    let Z := (family k l g r).lift.mapMatrix (HaarExpand.zMatrix k l p)
    R^(2*L) * ‖failed k l p R v‖ ≤ ‖(Z^(2*L)).trace v‖ := by
  let M := HaarExpand.zMatrix k l p
  let F := family k l g r
  have he : ((F.lift.mapMatrix M)^(2*L)).trace = F.lift (M^(2*L)).trace := by
    rw [← map_pow]
    exact (map_sum F.lift (fun i => (M^(2*L)) i i) univ).symm
  dsimp only
  rw [he]
  exact sector_bound (H:=States k l g r) (μ:=(volume : Measure (Point g r))) F
    (measureBasis (H:=States k l g r) (g:=g) (r:=r) p.momentum)
    (bad_measurable p R) (M^(2*L)).trace (R^(2*L)) (finite_seen (k:=k) (l:=l) p hR hL) v

end FourierSchur.PulseCoordinate

end
end

-- Group Pulse Blocks
section

/-! # Algorithm 7.2. The physical generator of a single group

The summand for group a keeps both orientations of each oscillator
whose row and column have group index a. These skew generators act
on the same invariant domain as the full pulse in (7.4).
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarPulse Pulse HaarDynamics Finset Collective HaarQuadrature
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r : ℕ}

def blockCoeff (p : Pulse g r) (a : Fin g) (m : Mode g r) : ℂ :=
  if m.2.1 = a then select p.array p.phase m else 0

def blockH (k l : ℕ) (p : Pulse g r) (a : Fin g) : Module.End ℂ (D k l g r) :=
  ∑ m : Mode g r,
    (blockCoeff p a m • applyPair (p.inBasis k l (src m) (dst m))
      (entry r p.momentum false m) +
    star (blockCoeff p a m) • applyPair (p.inBasis k l (dst m) (src m))
      (entry r p.momentum true m))

theorem blockH_ready (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    (family k l g r).Ready (blockH k l p a) := by
  apply ready_sum
  intro m
  exact ready_add ((pair_ready _ (entry_ready _ _ false m)).smul _)
    ((pair_ready _ (entry_ready _ _ true m)).smul _)

theorem blockH_symmetric (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    LinearMap.IsSymmetric (𝕜:=ℂ) (E:=D k l g r) (blockH k l p a) := by
  intro u v
  refine symmetrized (E:=States k l g r) (blockCoeff p a)
    (fun m => applyPair (p.inBasis k l (src m) (dst m)) (entry r p.momentum false m))
    (fun m => applyPair (p.inBasis k l (dst m) (src m)) (entry r p.momentum true m)) ?_ ?_ u v
  · intro m x y
    have h := adjoint_pair (p.inBasis k l (src m) (dst m)) (entry r p.momentum false m) x y
    have e : star (entry (X:=Unit) r p.momentum false m) =
        entry r p.momentum true m := star_entry _ _ true _
    rw [p.inBasis_star,e] at h
    exact h
  · intro m x y
    have h := adjoint_pair (p.inBasis k l (dst m) (src m)) (entry r p.momentum true m) x y
    have e : star (entry (X:=Unit) r p.momentum true m) =
        entry r p.momentum false m := star_entry _ _ false _
    rw [p.inBasis_star,e] at h
    exact h

theorem blockH_sum (k l : ℕ) (p : Pulse g r) : ∑ a, blockH k l p a = p.H k l := by
  unfold blockH
  rw [sum_comm,p.H_expansion]
  apply sum_congr rfl
  intro m _
  rw [sum_eq_single_of_mem m.2.1 (mem_univ _)]
  · simp only [blockCoeff,if_true]
  · intro i _ hi
    simp only [blockCoeff,if_neg (Ne.symm hi),zero_smul,star_zero,add_zero]

def blockOp (k l : ℕ) (p : Pulse g r) (a : Fin g) : (family k l g r).poly :=
  (-Complex.I) • (blockH_ready k l p a).op

theorem blockOp_ready (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    (family k l g r).Ready (blockOp k l p a).val :=
  (blockH_ready k l p a).smul _

theorem blockOp_skew (k l : ℕ) (p : Pulse g r) (a : Fin g) (x y : D k l g r) :
    ⟪(blockOp k l p a).val x,y⟫_ℂ = -⟪x,(blockOp k l p a).val y⟫_ℂ := by
  change ⟪(-Complex.I) • blockH k l p a x,y⟫_ℂ = -⟪x,(-Complex.I) • blockH k l p a y⟫_ℂ
  rw [inner_smul_left (𝕜:=ℂ) (E:=D k l g r),inner_smul_right (𝕜:=ℂ) (E:=D k l g r),
    blockH_symmetric k l p a x y]
  simp

def blockGenerator (k l : ℕ) (p : Pulse g r) (a : Fin g) : Module.End ℂ (W k l g r) :=
  (family k l g r).lift (blockOp k l p a)

def blockFlow (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    Flow (E:=W k l g r) (blockGenerator k l p a) :=
  (family k l g r).flow (blockOp k l p a) (blockOp_ready k l p a) (blockOp_skew k l p a)

theorem blockFlow_post (k l : ℕ) (p : Pulse g r) (a : Fin g) (P : (family k l g r).poly) :
    Post (blockFlow k l p a) ((family k l g r).lift P) :=
  (family k l g r).flow_post (blockOp k l p a) (blockOp_ready k l p a) (blockOp_skew k l p a) P

theorem blockGenerator_sum (k l : ℕ) (p : Pulse g r) :
    ∑ a, blockGenerator k l p a = p.physicalH k l := by
  have he : ∑ a, (blockH_ready k l p a).op = (p.H_ready k l).op := by
    apply Subtype.ext
    exact (map_sum (family k l g r).poly.val (fun a => (blockH_ready k l p a).op) univ).trans
      (blockH_sum k l p)
  unfold blockGenerator blockOp
  rw [← map_sum,← smul_sum,he]
  rfl

end FourierSchur.HaarTail

end
end

-- Pulse Grid Mask
section

/-! # Mixed quadrature readout along a finite set of axes -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
open HaarLoops Fock FockDomain FockCoordinate Finset MeasureTheory
variable {g r N : ℕ} [NeZero N] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {M : Type} [Fintype M]

def twist (s : Finset M) (n : M → ℕ) := (-Complex.I) ^ (∑ i ∈ s, n i)

omit [Fintype M] in
theorem twist_unit (s : Finset M) (n : M → ℕ) : twist s n * star (twist s n) = 1 := by
  unfold twist
  rw [star_pow,← mul_pow]
  simp

def spin (s : Finset M) : Op (Oscillator.Joint Unit M) :=
  ⟨columns (fun z => twist s z.2 • basis z),
   columns (fun z => star (twist s z.2) • basis z), by
    intro x y
    rw [columns_basis,columns_basis]
    by_cases h : x = y
    · subst y; simp [basis]
    · simp [basis,h,Ne.symm h]⟩

theorem spin_basis (s : Finset M) (z : Oscillator.Joint Unit M) :
    act (spin s) (basis z) = twist s z.2 • basis z := columns_basis _ _

theorem spin_cancel (s : Finset M) : star (spin s) * spin s = 1 := by
  apply op_ext
  intro z
  have ha : act (star (spin s)) (basis z) = star (twist s z.2) • basis z := by
    ext x
    rw [act_star,spin_basis]
    by_cases he : x = z
    · subst x; simp [basis]
    · simp [basis,he,Ne.symm he]
  rw [act_mul,spin_basis,map_smul,ha,smul_smul,twist_unit,one_smul,act_one]

theorem spin_end (q : Bool) : spin (M:=M) (if q then univ else ∅) = turn q := by
  apply op_ext
  intro z
  rw [spin_basis,turn_basis]
  cases q <;> simp [rotor,twist]

theorem spin_empty : spin (M:=M) ∅ = 1 := by
  apply op_ext
  intro z
  simp [spin_basis,act_one,twist]

def atom (x : V) (n : Axis g r → ℕ) : Domain V g r :=
  x ⊗ₜ[ℂ] ontoDomain _ (basis ((),n))

theorem core_induction (P : Domain V g r → Prop) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y))
    (hb : ∀ (x : V) (n : Axis g r → ℕ), P (atom x n))
    (v : Domain V g r) : P v := by
  induction v using TensorProduct.induction_on with
  | zero => exact hz
  | add x y hx hy => exact ha x y hx hy
  | tmul x z =>
    obtain ⟨z,rfl⟩ := (ontoDomain _).surjective z
    induction z using Finsupp.induction_linear with
    | zero => rw [map_zero,TensorProduct.tmul_zero];exact hz
    | add u v hu hv => rw [map_add,TensorProduct.tmul_add];exact ha _ _ hu hv
    | single z c =>
      obtain ⟨⟨⟩,n⟩ := z
      rw [← Finsupp.smul_single_one,map_smul,TensorProduct.tmul_smul]
      exact hb (c • x) n

def view (s : Finset (Axis g r)) (u : Point g r) : Domain V g r →ₗ[ℂ] V :=
  (read false u).comp (fockMap V g r (spin s))

theorem view_atom (s : Finset (Axis g r)) (u : Point g r) (x : V) (n : Axis g r → ℕ) :
    view s u (atom x n) = twist s n • ((∏ i, (HermiteState.wave (n i) (u i) : ℂ)) • x) := by
  rw [view,LinearMap.comp_apply,atom,fock_tmul,read_tmul,spin_basis,map_smul]
  simp only [PulseCoordinate.eval,LinearMap.comp_apply,turn_basis,rotor,Bool.false_eq_true,if_false,one_pow,
    one_smul,readout_basis,if_true,smul_eq_mul,mul_smul]

theorem view_end (q : Bool) (u : Point g r) (v : Domain V g r) :
    view (if q then univ else ∅) u v = read q u v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x z =>
    obtain ⟨z,rfl⟩ := (ontoDomain _).surjective z
    rw [view,LinearMap.comp_apply,spin_end,fock_tmul,read_tmul,read_tmul,PulseCoordinate.eval,PulseCoordinate.eval,
      LinearMap.comp_apply,LinearMap.comp_apply,← spin_end false]
    simp only [Bool.false_eq_true,if_false,spin_empty,act_one]

theorem view_mem (s : Finset (Axis g r)) (v : Domain V g r) :
    MemLp (fun u => view s u v) 2 volume := read_mem false (fockMap V g r (spin s) v)

theorem view_energy [CompleteSpace V] (s : Finset (Axis g r)) (v : Domain V g r) :
    (∫ u, ‖view s u v‖^2) = ‖v‖^2 := by
  let y := fockMap V g r (spin s) v
  have hy : ‖y‖^2 = ‖v‖^2 := by
    unfold y
    rw [HaarPulse.square_norm,spin_cancel,map_one,Module.End.one_apply]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) v
  have he : ‖waves false y‖ = ‖y‖ := (measureBasis false).norm_map y
  rw [← hy,← he,← field_energy]
  apply integral_congr_ae
  filter_upwards [waves_ae false y] with u hu
  rw [hu]
  rfl

end FourierSchur.PulseGrid

end
end

-- Group Pulse Commute
section

/-! # Algorithm 7.2. The group Hamiltonians commute on the common domain

Different groups have disjoint data indices. All modes in a pulse use
the same quadrature, so the field entries commute. Each group evolution
preserves every signed group count and every length flag.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarPulse Pulse HaarDynamics Finset Collective HaarQuadrature
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r : ℕ}

theorem apart_pair (k l : ℕ) (p : Pulse g r) (i j u v : Alphabet g r)
    (hju : j.2.1 ≠ u.2.1) (hvi : v.2.1 ≠ i.2.1)
    (m n : Mode g r) (b c : Bool) :
    Commute (applyPair (p.inBasis k l (letterIndex i) (letterIndex j)) (entry r p.momentum b m))
      (applyPair (p.inBasis k l (letterIndex u) (letterIndex v)) (entry r p.momentum c n)) := by
  have h₁ : letterIndex j ≠ letterIndex u :=
    fun h => hju (congrArg (fun x : Alphabet g r => x.2.1) ((HaarExpand.alphabet g r).injective h))
  have h₂ : letterIndex v ≠ letterIndex i :=
    fun h => hvi (congrArg (fun x : Alphabet g r => x.2.1) ((HaarExpand.alphabet g r).injective h))
  have hd : Commute (p.inBasis k l (letterIndex i) (letterIndex j))
      (p.inBasis k l (letterIndex u) (letterIndex v)) := by
    apply sub_eq_zero.mp
    have h := moved_law (E:=HaarTrace.Op (States k l g r))
      (A:=collective k l g r p.dual p.which) p.change (collective_law k l g r p.dual p.which)
      (letterIndex i) (letterIndex j) (letterIndex u) (letterIndex v)
    rw [if_neg h₁,if_neg h₂,sub_zero] at h
    exact h
  have hf : Commute (entry (X:=Unit) r p.momentum b m) (entry r p.momentum c n) := by
    apply sub_eq_zero.mp
    have h := canonical (X:=Unit) r p.momentum p.momentum b c m n
    simp only [ne_eq,not_true_eq_false,and_false,if_false,zero_smul] at h
    exact h
  rw [← (product_map _ _).1,← (product_map _ _).1]
  exact ((hd.map (dataMap (States k l g r) g r)).mul_right (independent_map _ _)).mul_left
    ((independent_map _ _).symm.mul_right (hf.map (fockMap (States k l g r) g r)))

theorem blockH_commute (k l : ℕ) (p : Pulse g r) (a d : Fin g) :
    Commute (blockH k l p a) (blockH k l p d) := by
  by_cases had : a = d
  · subst d
    exact Commute.refl _
  apply Commute.sum_left
  intro m _
  apply Commute.sum_right
  intro n _
  by_cases hm : m.2.1 = a
  · by_cases hn : n.2.1 = d
    · have h : m.2.1 ≠ n.2.1 := by rwa [hm,hn]
      let i : Alphabet g r := (1,m.2.1,m.2.2.1)
      let j : Alphabet g r := (0,m.2.1,m.2.2.2)
      let u : Alphabet g r := (1,n.2.1,n.2.2.1)
      let v : Alphabet g r := (0,n.2.1,n.2.2.2)
      exact (((apart_pair k l p i j u v h (Ne.symm h) m n false false).smul_right _).add_right
        ((apart_pair k l p i j v u h (Ne.symm h) m n false true).smul_right _)).smul_left _ |>.add_left
        ((((apart_pair k l p j i u v h (Ne.symm h) m n true false).smul_right _).add_right
          ((apart_pair k l p j i v u h (Ne.symm h) m n true true).smul_right _)).smul_left _)
    · simp only [blockCoeff,if_neg hn,star_zero,zero_smul,add_zero]
      exact Commute.zero_right _
  · simp only [blockCoeff,if_neg hm,star_zero,zero_smul,add_zero]
    exact Commute.zero_left _

theorem blockGenerator_commute (k l : ℕ) (p : Pulse g r) (a d : Fin g) :
    Commute (blockGenerator k l p a) (blockGenerator k l p d) := by
  have h : Commute (blockH_ready k l p a).op (blockH_ready k l p d).op := by
    apply Subtype.ext
    exact (blockH_commute k l p a d).eq
  exact ((h.smul_left (-Complex.I)).smul_right (-Complex.I)).map (family k l g r).lift

theorem generator_blockFlow (k l : ℕ) (p : Pulse g r) (a d : Fin g) (t : ℝ) :
    Commute (blockGenerator k l p a) (op (blockFlow k l p d) t) :=
  conserved _ (blockFlow_post k l p d (blockOp k l p a)) (blockGenerator_commute k l p a d) t

theorem number_blockH (k l : ℕ) (p : Pulse g r) (a d : Fin g) :
    Commute (dataMap (States k l g r) g r (groupData k l p a)) (blockH k l p d) := by
  apply Commute.sum_right
  intro m _
  let i : Alphabet g r := (1,m.2.1,m.2.2.1)
  let j : Alphabet g r := (0,m.2.1,m.2.2.2)
  exact ((groupData_pair k l p a i j rfl (entry r p.momentum false m)).smul_right _).add_right
    ((groupData_pair k l p a j i rfl (entry r p.momentum true m)).smul_right _)

theorem number_blockFlow (k l : ℕ) (p : Pulse g r) (a d : Fin g) (t : ℝ) :
    Commute (groupNumber k l p a) (op (blockFlow k l p d) t) := by
  have h : Commute (data_ready g r (groupData k l p a)).op (blockH_ready k l p d).op := by
    apply Subtype.ext
    exact (number_blockH k l p a d).eq
  rw [← group_lift]
  exact conserved _ (blockFlow_post k l p d (data_ready g r (groupData k l p a)).op)
    ((h.smul_right (-Complex.I)).map (family k l g r).lift) t

theorem flag_blockFlow (k l : ℕ) (p : Pulse g r) (b : ℕ) (a d : Fin g) (t : ℝ) :
    Commute (tooLong k l p b a) (op (blockFlow k l p d) t) :=
  (sectors k l p a).high_commute (group_self k l p a) _ (number_blockFlow k l p a d t)

end FourierSchur.HaarTail

end
end

-- Group Pulse Matrix
section

/-! # Algorithm 7.2. Identifying the individual generator with the compressed field

Both orientations of each surviving complex quadrature lie in the
same block. The literal compression by the group projection equals
the field used to generate the corresponding single-group flow.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarPulse Pulse HaarDynamics Finset Collective HaarQuadrature
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r : ℕ}

def blockZ (k l : ℕ) (p : Pulse g r) (a : Fin g) :=
  HaarPulse.field r p.momentum (blockCoeff p a) src dst (fockMap (States k l g r) g r)

theorem blockH_inBasis (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    blockH k l p a = J (HaarPulse.units g r (p.inBasis k l)) (blockZ k l p a) :=
  (mode_sum _ _ _ _ _).symm

theorem blockZ_projected (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    HaarExpand.lift k l (blockZ k l p a) =
      groupProjection k l r a * HaarExpand.Z k l p * groupProjection k l r a := by
  apply Matrix.ext
  intro i j
  have hs (x : Alphabet g r) (m : Mode g r) (h : letterIndex x = src m) :
      x.2.1 = m.2.1 := by
    have he : x = (1,m.2.1,m.2.2.1) := (HaarExpand.alphabet g r).injective h
    rw [he]
  have hd (x : Alphabet g r) (m : Mode g r) (h : letterIndex x = dst m) :
      x.2.1 = m.2.1 := by
    have he : x = (0,m.2.1,m.2.2.2) := (HaarExpand.alphabet g r).injective h
    rw [he]
  simp only [groupProjection,Matrix.mul_diagonal,Matrix.diagonal_mul,HaarExpand.Z,
    HaarExpand.lift,Matrix.of_apply,blockZ,Pulse.Z,HaarPulse.field,mul_sum,sum_mul]
  apply sum_congr rfl
  intro m _
  rw [mul_add,add_mul]
  congr 1
  · by_cases h : letterIndex i = src m ∧ letterIndex j = dst m
    · rw [if_pos h,if_pos h,hs i m h.1,hd j m h.2]
      by_cases he : m.2.1 = a <;> simp [blockCoeff,he]
    · rw [if_neg h,if_neg h,mul_zero,zero_mul]
  · by_cases h : letterIndex i = dst m ∧ letterIndex j = src m
    · rw [if_pos h,if_pos h,hd i m h.1,hs j m h.2]
      by_cases he : m.2.1 = a <;> simp [blockCoeff,he]
    · rw [if_neg h,if_neg h,mul_zero,zero_mul]

theorem blockH_projected (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    blockH k l p a = J (HaarPulse.units g r (p.inBasis k l))
      (fun i j => (groupProjection k l r a * HaarExpand.Z k l p * groupProjection k l r a)
        ((HaarExpand.alphabet g r).symm i) ((HaarExpand.alphabet g r).symm j)) := by
  rw [blockH_inBasis,← blockZ_projected]
  congr 1
  funext i j
  simp only [HaarExpand.lift,Matrix.of_apply,← HaarExpand.alphabet_apply,Equiv.apply_symm_apply]

end FourierSchur.HaarTail

end
end

-- Schwartz Bounds Core
section

/-! Every finite-occupation vector has a Schwartz representative on
the whole coordinate space. This includes arbitrary data-vacuum states. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.SchwartzBounds
open FockUnitary HaarLoops HaarPulse Pulse HaarDynamics MeasureTheory PulseCoordinate
open FockDomain FockCoordinate
open scoped Classical
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {k l g r : ℕ}

def oscillator (v : V) (n : Axis g r → ℕ) : SchwartzMap (Point g r) V :=
  SchwartzMap.postcompCLM ((ContinuousLinearMap.id ℂ ℂ).smulRight v)
    (tensor fun i => PulseGrid.level (n i) (1:ℂ))

theorem oscillator_eval (v : V) (n : Axis g r → ℕ) (u : Point g r) :
    read false u (PulseGrid.atom v n) = oscillator v n u := by
  rw [PulseGrid.atom,read_tmul,oscillator,SchwartzMap.postcompCLM_apply,tensor_eval]
  simp only [PulseCoordinate.eval,LinearMap.comp_apply,turn_basis,rotor,
    Bool.false_eq_true,if_false,one_pow,one_smul,readout_basis,if_true,PulseGrid.level_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,Complex.real_smul,mul_one]

theorem core_schwartz (x : Domain V g r) :
    ∃ f : SchwartzMap (Point g r) V, ∀ u, read false u x = f u := by
  induction x using PulseGrid.core_induction with
  | hz => exact ⟨0,fun u => map_zero _⟩
  | ha x y hx hy =>
    obtain ⟨f,hf⟩ := hx
    obtain ⟨g,hg⟩ := hy
    exact ⟨f+g,fun u => (map_add _ x y).trans (congrArg₂ (· + ·) (hf u) (hg u))⟩
  | hb v n => exact ⟨_,oscillator_eval v n⟩

attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner

theorem core_read (x : D k l g r) :
    ∃ f : SchwartzMap (Point g r) (States k l g r),
      ∀ᵐ u ∂volume, basisMap k l g r false ((family k l g r).incl x) u = f u := by
  obtain ⟨f,hf⟩ := core_schwartz x
  refine ⟨f,?_⟩
  rw [basisMap,seen_incl]
  filter_upwards [waves_ae false x] with u hu
  exact hu.trans (hf u)

end FourierSchur.SchwartzBounds

end
end

-- Schwartz Bounds Fourier Basis
section

/-! The momentum representation of every vector in the graph domain is the
angular Fourier transform of its position representation. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.SchwartzBounds
open MeasureTheory PulseCoordinate HaarLoops FockDomain FockCoordinate
open FockUnitary HaarPulse Pulse HaarDynamics FourierTransform WithLp UniformSpace
open scoped Classical Real TensorProduct InnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {g r : ℕ}

theorem atom_paired (v : V) (n : Axis g r → ℕ) :
    Paired (waves false (PulseGrid.atom v n)) (waves true (PulseGrid.atom v n)) := by
  let g₀ := waves false (PulseGrid.atom v n)
  let h₀ := waves true (PulseGrid.atom v n)
  have hg : ⇑g₀ =ᵐ[volume] (fun u => shape n u • v) := by
    filter_upwards [waves_ae false (PulseGrid.atom v n)] with u hu
    unfold g₀
    rw [hu,PulseGrid.atom,read_tmul]
    simp only [PulseCoordinate.eval,LinearMap.comp_apply,turn_basis,rotor,
      Bool.false_eq_true,if_false,one_pow,one_smul,readout_basis,if_true,shape]
  have hh : ⇑h₀ =ᵐ[volume] (fun u => (rotor true n * shape n u) • v) := by
    filter_upwards [waves_ae true (PulseGrid.atom v n)] with u hu
    unfold h₀
    rw [hu,PulseGrid.atom,read_tmul]
    simp only [PulseCoordinate.eval,LinearMap.comp_apply,turn_basis,map_smul,smul_eq_mul,
      readout_basis,if_true,shape]
  have hc : ⇑(cycles (Axis g r) V g₀) =ᵐ[volume]
      𝓕 (fun u : EuclideanSpace ℝ (Axis g r) => shape n (ofLp u) • v) :=
    lp_integral (Lp.compMeasurePreserving ofLp (PiLp.volume_preserving_ofLp (Axis g r)) g₀)
      (fun u : EuclideanSpace ℝ (Axis g r) => shape n (ofLp u) • v)
      ((PiLp.volume_preserving_ofLp (Axis g r)).integrable_comp_of_integrable
        ((shape_integrable n).smul_const v))
      ((pull_ae g₀).trans ((PiLp.volume_preserving_ofLp (Axis g r)).quasiMeasurePreserving.ae hg))
  change ∀ᵐ u ∂volume, h₀ u = ((√(2*π))⁻¹ ^ Fintype.card (Axis g r) : ℝ) • cycles (Axis g r) V g₀ (frequency (Axis g r) u)
  filter_upwards [hh,(frequency_qmp _).ae hc] with u hu hcu
  rw [hu,hcu,cycles_shape]

theorem core_paired (x : Domain V g r) : Paired (waves false x) (waves true x) := by
  refine PulseGrid.core_induction (fun x => Paired (waves false x) (waves true x))
    ?_ ?_ atom_paired x
  · rw [map_zero,map_zero]
    exact paired_zero
  · intro x y hx hy
    rw [map_add,map_add]
    exact hx.add hy

theorem extend_intertwine {D B : Type}
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (T U : D →ₗᵢ[ℂ] B) (e : B ≃ₗᵢ[ℂ] B)
    (h : ∀ x, U x = e (T x)) (w : Completion D) :
    PulseCoordinate.image U w = e (PulseCoordinate.image T w) := by
  induction w using Completion.induction_on with
  | hp =>
    exact isClosed_eq (PulseCoordinate.continuous_image U)
      (e.continuous.comp (PulseCoordinate.continuous_image T))
  | ih x => rw [PulseCoordinate.image_coe,PulseCoordinate.image_coe,h]

theorem extend_paired {D A : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [Fintype A] (T U : D →ₗᵢ[ℂ] Lp V 2 (volume : Measure (A → ℝ)))
    (h : ∀ x, Paired (T x) (U x)) (w : Completion D) :
    Paired (PulseCoordinate.image T w) (PulseCoordinate.image U w) := by
  rw [extend_intertwine T U (angular A V) (fun x => (h x).eq_angular) w]
  exact angular_paired _

theorem measure_core (x : Domain V g r) :
    Paired (measureBasis false x) (measureBasis true x) := by
  have h (q : Bool) : measureBasis q x = waves q x := rfl
  rw [h,h]
  exact core_paired x

theorem paired_dense {X Y A : Type} [TopologicalSpace X] [Fintype A]
    (i : Y → X) (hi : DenseRange i)
    (T U : X → Lp V 2 (volume : Measure (A → ℝ)))
    (hT : Continuous T) (hU : Continuous U)
    (h : ∀ x, Paired (T (i x)) (U (i x))) (w : X) : Paired (T w) (U w) := by
  have he : U w = angular A V (T w) :=
    hi.induction_on (p:=fun y => U y = angular A V (T y)) w
      (isClosed_eq hU ((angular A V).continuous.comp hT))
      (fun x => (h x).eq_angular)
  rw [he]
  exact angular_paired _

theorem paired_isometries {X Y A : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [Fintype A] (i : Y → X) (hi : DenseRange i)
    (T U : X →ₗᵢ[ℂ] Lp V 2 (volume : Measure (A → ℝ)))
    (h : ∀ x, Paired (T (i x)) (U (i x))) (w : X) : Paired (T w) (U w) :=
  paired_dense (V:=V) (A:=A) i hi T U T.continuous U.continuous h w

attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l : ℕ}

theorem basis_core (q : Bool) (x : D k l g r) :
    basisMap k l g r q ((family k l g r).incl x) = measureBasis q x := by
  rw [basisMap,seen_incl]

set_option maxHeartbeats 180000 in
theorem basis_core_paired (x : D k l g r) :
    Paired (basisMap k l g r false ((family k l g r).incl x))
      (basisMap k l g r true ((family k l g r).incl x)) := by
  rw [basis_core,basis_core]
  exact measure_core (V:=States k l g r) (g:=g) (r:=r) x

set_option maxHeartbeats 180000 in
theorem basis_continuous (k l g r : ℕ) (q : Bool) :
    Continuous (fun x : W k l g r => basisMap k l g r q x) :=
  (basisMap k l g r q).continuous

set_option maxHeartbeats 300000 in
theorem basis_paired (v : W k l g r) :
    Paired (basisMap k l g r false v) (basisMap k l g r true v) :=
  paired_dense (V:=States k l g r) (A:=Axis g r) (X:=W k l g r) (Y:=D k l g r)
    (family k l g r).incl (family k l g r).dense
    (fun x => basisMap k l g r false x) (fun x => basisMap k l g r true x)
    (basis_continuous k l g r false) (basis_continuous k l g r true)
    (basis_core_paired (k:=k) (l:=l) (g:=g) (r:=r)) v

set_option maxHeartbeats 180000 in
theorem basis_transform (v : W k l g r) (f : SchwartzMap (Point g r) (States k l g r)) :
    (∀ᵐ u ∂volume, basisMap k l g r false v u = f u) ↔
    (∀ᵐ u ∂volume, basisMap k l g r true v u = transform (Axis g r) (States k l g r) f u) :=
  (basis_paired v).transform_iff f

theorem basis_iff (v : W k l g r) :
    (∃ f : SchwartzMap (Point g r) (States k l g r),
      ∀ᵐ u ∂volume, basisMap k l g r false v u = f u) ↔
    (∃ f : SchwartzMap (Point g r) (States k l g r),
      ∀ᵐ u ∂volume, basisMap k l g r true v u = f u) := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨_,(basis_transform v f).mp hf⟩
  · rintro ⟨f,hf⟩
    refine ⟨_,(basis_transform v ((transform (Axis g r) (States k l g r)).symm f)).mpr ?_⟩
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hf

end FourierSchur.SchwartzBounds

end
end
