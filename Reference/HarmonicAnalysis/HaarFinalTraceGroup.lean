import Reference.HarmonicAnalysis.PulseGridBoxes
import Reference.HarmonicAnalysis.HaarPolyWeight
import Reference.HarmonicAnalysis.HaarActionPin
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Reference.HarmonicAnalysis.HaarTrajectoryTest
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Reference.HarmonicAnalysis.HaarBound
import Reference.HarmonicAnalysis.HermiteState

-- Haar Final Trace Group
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem Z_paired (k l : ℕ) (p : Pulse g r) : Paired (Z k l p) := by sorry

theorem moved_pair (k l : ℕ) (p : Pulse g r) (i j : Letter g r) (x y : Register k l g r) :
    ⟪p.T' k l i j x,y⟫_ℂ = ⟪x,p.T' k l j i y⟫_ℂ := by sorry

theorem rotated_paired (k l : ℕ) (p : Pulse g r) : Paired (rotated k l p) := by sorry

def group (r : ℕ) (a : Fin g) : Finset (Alphabet g r) :=
  univ.filter fun i => i.2.1 = a

theorem group_card (r : ℕ) (a : Fin g) : (group r a).card = 2*r := by sorry

theorem group_nonempty [NeZero r] (a : Fin g) : (group r a).Nonempty := by sorry

/-- Signed collective number in the selected group, in the moving basis.
Summing over both sets is essential for the routing by occupied letters. -/
def groupNumber (k l : ℕ) (p : Pulse g r) (a : Fin g) : Module.End ℂ (W k l g r) :=
  ∑ i ∈ group r a, (family k l g r).lift
    (data_ready g r (p.inBasis k l (letterIndex i) (letterIndex i))).op

theorem group_trace (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    (∑ i ∈ group r a, rotated k l p i i) = (r:ℂ)⁻¹ • groupNumber k l p a := by sorry

/-- A single diagonal eigenvalue suffices, including a negative one. -/
theorem width_vector [NeZero r] (L : ℕ) (p : Pulse g r) (i : Alphabet g r)
    (x : W k l g r) (z : ℂ) (w : ℕ) (hz : ‖z‖ = (w:ℝ)/r)
    (hx : rotated k l p i i x = z • x) :
    ((w:ℝ)/r)^(2*L) * ‖x‖^2 ≤ (⟪x,((rotated k l p)^(2*L)).trace x⟫_ℂ).re := by sorry

/-- A group with n letters has signed number eigenvalue of modulus n.
Averaging over the 2r diagonal entries gives n/(2r²). -/
theorem length_vector [NeZero r] (L : ℕ) (p : Pulse g r) (a : Fin g)
    (x : W k l g r) {z : ℂ} {M : ℝ} (hm : 0 ≤ M) (hz : 2*(r:ℝ)^2*M ≤ ‖z‖)
    (hx : groupNumber k l p a x = z • x) :
    M^(2*L) * ‖x‖ ≤ ‖((rotated k l p)^(2*L)).trace x‖ := by sorry

theorem overflow_vector [NeZero r] (L T n : ℕ) (p : Pulse g r) (a : Fin g)
    (x : W k l g r) {z : ℂ} (hz : ‖z‖ = n) (hx : groupNumber k l p a x = z • x)
    (ht : 1 ≤ T) (hn : (2*r*T)^2 < n) :
    (T:ℝ)^(2*L) * ‖x‖ ≤ ‖((rotated k l p)^(2*L)).trace x‖ := by sorry

end FourierSchur.HaarTail

end
end

-- Haar Final Trace Preserve
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem movedEntry_law (k l : ℕ) (p : Pulse g r) : UnitsLaw (movedEntry k l p) := by sorry

theorem group_entry (k l : ℕ) (p : Pulse g r) (a : Fin g) (i j : Alphabet g r)
    (he : i.2.1 = j.2.1) :
    Commute (groupNumber k l p a) (movedEntry k l p i j) := by sorry

theorem rotated_entry (k l : ℕ) (p : Pulse g r) (i j : Alphabet g r) :
    rotated k l p i j =
      if i.2.1 = j.2.1 then (r:ℂ)⁻¹ • movedEntry k l p j i else 0 := by sorry

theorem group_rotated (k l : ℕ) (p : Pulse g r) (a : Fin g) (i j : Alphabet g r) :
    Commute (groupNumber k l p a) (rotated k l p i j) := by sorry

theorem group_power (k l : ℕ) (p : Pulse g r) (a : Fin g) (n : ℕ) (i j : Alphabet g r) :
    Commute (groupNumber k l p a) (((rotated k l p)^n) i j) := by sorry

theorem group_preserved (k l : ℕ) (p : Pulse g r) (a : Fin g) (n : ℕ) :
    Commute (groupNumber k l p a) ((rotated k l p)^n).trace := by sorry

end FourierSchur.HaarTail

end
end

-- Haar Final Trace Sectors
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ⟪x,y⟫_ℂ = 0 := by sorry

theorem eigen_sum_sq (hn : ∀ x y, ⟪N x,y⟫_ℂ = ⟪x,N y⟫_ℂ)
    (f : ℝ → U) (hf : ∀ b, N (f b) = (b:ℂ) • f b) (s : Finset ℝ) :
    ‖∑ b ∈ s, f b‖^2 = ∑ b ∈ s, ‖f b‖^2 := by sorry

namespace Sectors

def high (S : Sectors N) (B : ℝ) : Module.End ℂ U :=
  ∑ b ∈ S.levels.filter (fun b => B < |b|), S.slice b

theorem expand (S : Sectors N) (x : U) : ∑ b ∈ S.levels, S.slice b x = x := by sorry

theorem high_estimate (S : Sectors N) (hn : ∀ x y, ⟪N x,y⟫_ℂ = ⟪x,N y⟫_ℂ)
    (hc : Commute N A) {B m : ℝ} (hm : 0 ≤ m)
    (h : ∀ (b : ℝ) (x : U), B < |b| → N x = (b:ℂ) • x → m * ‖x‖ ≤ ‖A x‖)
    (x : U) : m * ‖S.high B x‖ ≤ ‖A x‖ := by sorry

theorem slice_inner (S : Sectors N) (hn : ∀ x y, ⟪N x,y⟫_ℂ = ⟪x,N y⟫_ℂ)
    {b : ℝ} (hb : b ∈ S.levels) {y : U} (hy : N y = (b:ℂ) • y) (x : U) :
    ⟪S.slice b x,y⟫_ℂ = ⟪x,y⟫_ℂ := by sorry

theorem slice_self (S : Sectors N) (hn : ∀ x y, ⟪N x,y⟫_ℂ = ⟪x,N y⟫_ℂ)
    {b : ℝ} (hb : b ∈ S.levels) (x y : U) :
    ⟪S.slice b x,y⟫_ℂ = ⟪x,S.slice b y⟫_ℂ := by sorry

theorem high_self (S : Sectors N) (hn : ∀ x y, ⟪N x,y⟫_ℂ = ⟪x,N y⟫_ℂ)
    (B : ℝ) (x y : U) : ⟪S.high B x,y⟫_ℂ = ⟪x,S.high B y⟫_ℂ := by sorry

theorem high_on_eigen (S : Sectors N) (hn : ∀ x y, ⟪N x,y⟫_ℂ = ⟪x,N y⟫_ℂ)
    {B b : ℝ} {x : U} (hx : N x = (b:ℂ) • x) :
    S.high B x = if B < |b| then x else 0 := by sorry

theorem high_idempotent (S : Sectors N) (hn : ∀ x y, ⟪N x,y⟫_ℂ = ⟪x,N y⟫_ℂ)
    (B : ℝ) (x : U) : S.high B (S.high B x) = S.high B x := by sorry

theorem high_commute (S : Sectors N) (hn : ∀ x y, ⟪N x,y⟫_ℂ = ⟪x,N y⟫_ℂ)
    (B : ℝ) (hc : Commute N A) : Commute (S.high B) A := by sorry

end Sectors
end FourierSchur.HaarTail

end
end

-- Haar Final Trace Union
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem Flag.one : Flag (1 : Module.End ℂ U) := by sorry

theorem Flag.complement (hp : Flag P) : Flag (1-P) := by sorry

theorem Flag.product (hp : Flag P) (hq : Flag Q) (hc : Commute P Q) : Flag (Q*P) := by sorry

theorem Flag.split_sq (hp : Flag P) (x : U) :
    ‖x‖^2 = ‖P x‖^2 + ‖(1-P) x‖^2 := by sorry

theorem Flag.contract (hp : Flag P) (x : U) : ‖P x‖ ≤ ‖x‖ := by sorry

theorem combine_bound (hp : Flag P) (hc : Commute P Q) (ha : Commute P A)
    (hm : 0 ≤ m) (hb : ∀ x, m * ‖P x‖ ≤ ‖A x‖)
    (hd : ∀ x, m * ‖(1-Q) x‖ ≤ ‖A x‖) (x : U) :
    m * ‖(1-Q*(1-P)) x‖ ≤ ‖A x‖ := by sorry

def keep (bad : I → Module.End ℂ U) : List I → Module.End ℂ U
  | [] => 1
  | i::is => keep bad is * (1-bad i)

variable {bad : I → Module.End ℂ U}

theorem keep_commute (hc : ∀ i, Commute A (bad i)) (is : List I) :
    Commute A (keep bad is) := by sorry

theorem keep_flag (hp : ∀ i, Flag (bad i)) (hc : ∀ i j, Commute (bad i) (bad j))
    (is : List I) : Flag (keep bad is) := by sorry

theorem keep_eigen (is : List I) (x : U) (f : I → Prop)
    (hx : ∀ i, bad i x = if f i then x else 0) :
    keep bad is x = if ∀ i ∈ is, ¬ f i then x else 0 := by sorry

theorem keep_bound (hp : ∀ i, Flag (bad i)) (hc : ∀ i j, Commute (bad i) (bad j))
    (ha : ∀ i, Commute (bad i) A) (hm : 0 ≤ m) (hb : ∀ i x, m * ‖bad i x‖ ≤ ‖A x‖)
    (is : List I) (x : U) : m * ‖(1-keep bad is) x‖ ≤ ‖A x‖ := by sorry

end FourierSchur.HaarTail

end
end

-- Haar Final Trace Overflow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ⟪liftData E g r A x,y⟫_ℂ = ⟪x,liftData E g r A y⟫_ℂ := by sorry

def groupData (k l : ℕ) (p : Pulse g r) (a : Fin g) : HaarTrace.Op (States k l g r) :=
  ∑ i ∈ group r a, p.inBasis k l (letterIndex i) (letterIndex i)

theorem groupData_self (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    IsSelfAdjoint (groupData k l p a) := by sorry

theorem group_lift (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    liftData (States k l g r) g r (groupData k l p a) = groupNumber k l p a := by sorry

theorem group_self (k l : ℕ) (p : Pulse g r) (a : Fin g) (x y : W k l g r) :
    ⟪groupNumber k l p a x,y⟫_ℂ = ⟪x,groupNumber k l p a y⟫_ℂ := by sorry

def sectors (k l : ℕ) (p : Pulse g r) (a : Fin g) : Sectors (groupNumber k l p a) := by
  rw [← group_lift]
  exact decompose (E:=States k l g r) (U:=W k l g r)
    (liftData (States k l g r) g r) (groupData k l p a) (groupData_self k l p a)

theorem group_commute (k l : ℕ) (p : Pulse g r) (a b : Fin g) :
    Commute (groupNumber k l p a) (groupNumber k l p b) := by sorry

def tooLong (k l : ℕ) (p : Pulse g r) (b : ℕ) (a : Fin g) : Module.End ℂ (W k l g r) :=
  (sectors k l p a).high ((b:ℝ)^2)

theorem tooLong_flag (k l : ℕ) (p : Pulse g r) (b : ℕ) (a : Fin g) :
    Flag (tooLong k l p b a) := by sorry

theorem tooLong_commute (k l : ℕ) (p : Pulse g r) (b : ℕ) (i j : Fin g) :
    Commute (tooLong k l p b i) (tooLong k l p b j) := by sorry

theorem tooLong_trace (k l : ℕ) (p : Pulse g r) (b n : ℕ) (i : Fin g) :
    Commute (tooLong k l p b i) ((rotated k l p)^n).trace := by sorry

def lengthGood (k l : ℕ) (p : Pulse g r) (b : ℕ) : Module.End ℂ (W k l g r) :=
  keep (tooLong k l p b) univ.toList

def overflow (k l : ℕ) (p : Pulse g r) (b : ℕ) : Module.End ℂ (W k l g r) :=
  1-lengthGood k l p b

theorem lengthGood_flag (k l : ℕ) (p : Pulse g r) (b : ℕ) : Flag (lengthGood k l p b) := by sorry

theorem overflow_flag (k l : ℕ) (p : Pulse g r) (b : ℕ) : Flag (overflow k l p b) := by sorry

theorem overflow_eigen (p : Pulse g r) (b : ℕ) (x : W k l g r) (z : Fin g → ℝ)
    (hx : ∀ i, groupNumber k l p i x = (z i:ℂ) • x) :
    overflow k l p b x = if ∃ i, (b:ℝ)^2 < |z i| then x else 0 := by sorry

theorem overflow_counts (p : Pulse g r) (b : ℕ) (x : W k l g r) (z : Fin g → ℝ)
    (n : Fin g → ℕ) (hz : ∀ i, |z i| = (n i:ℝ))
    (hx : ∀ i, groupNumber k l p i x = (z i:ℂ) • x) :
    overflow k l p b x = if ∃ i, b^2 < n i then x else 0 := by sorry

theorem tooLong_bound [NeZero r] (k l L : ℕ) (p : Pulse g r) (b : ℕ)
    {M : ℝ} (hm : 0 ≤ M) (hb : 2*(r:ℝ)^2*M ≤ (b:ℝ)^2) (i : Fin g) (x : W k l g r) :
    M^(2*L) * ‖tooLong k l p b i x‖ ≤ ‖((rotated k l p)^(2*L)).trace x‖ := by sorry

theorem overflow_bound [NeZero r] (k l L : ℕ) (p : Pulse g r) (b : ℕ)
    {M : ℝ} (hm : 0 ≤ M) (hb : 2*(r:ℝ)^2*M ≤ (b:ℝ)^2) (x : W k l g r) :
    M^(2*L) * ‖overflow k l p b x‖ ≤ ‖((rotated k l p)^(2*L)).trace x‖ := by sorry

end FourierSchur.HaarTail

end
end

-- Haar Final Reference
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖A x‖ ≤ ‖x‖ * C := by sorry

theorem unit_reference_sq {I E V : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A : E →ₗ[ℂ] V) {C : ℝ} (ha : ∀ x, ‖x‖ = 1 → ‖A x‖ ≤ C)
    (x : I → E) (hx : ∑ i, ‖x i‖^2 = 1) :
    (∑ i, ‖A (x i)‖^2) ≤ C^2 := by sorry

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
      (Summable fun i => ‖f (x i)‖^2) ∧ Real.sqrt (∑' i, ‖f (x i)‖^2) ≤ C) := by sorry

theorem pulse_lift {I : Type*} (A : HaarExpand.WEnd k l g r)
    (ha : ∀ ψ : States k l g r, ‖ψ‖ = 1 →
      ‖diag (Fin D.n) A (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h)‖ ≤ C)
    (x : I → States k l g r) :
    let y := fun i => diag (Fin D.n) A
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D (x i) p t h)
    (∀ [Fintype I], (∑ i, ‖x i‖^2) = 1 → (∑ i, ‖y i‖^2) ≤ C^2) ∧
    (0 ≤ C → HasSum (fun i => ‖x i‖^2) 1 →
      (Summable fun i => ‖y i‖^2) ∧ Real.sqrt (∑' i, ‖y i‖^2) ≤ C) := by sorry

theorem pulse_reference {I : Type*} [Fintype I] (A : HaarExpand.WEnd k l g r)
    (ha : ∀ ψ : States k l g r, ‖ψ‖ = 1 →
      ‖diag (Fin D.n) A (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h)‖ ≤ C)
    (x : I → States k l g r) (hx : ∑ i, ‖x i‖^2 = 1) :
    (∑ i, ‖diag (Fin D.n) A
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D (x i) p t h)‖^2) ≤ C^2 := by sorry

theorem pulse_reference_norm {I : Type} [Fintype I] (A : HaarExpand.WEnd k l g r)
    (hc : 0 ≤ C)
    (ha : ∀ ψ : States k l g r, ‖ψ‖ = 1 →
      ‖diag (Fin D.n) A (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h)‖ ≤ C)
    (x : I → States k l g r) (hx : ∑ i, ‖x i‖^2 = 1) :
    ‖(WithLp.toLp 2 (fun i => diag (Fin D.n) A
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D (x i) p t h)) :
        Multi I (Multi (Fin D.n) (W k l g r)))‖ ≤ C := by sorry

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
    (Summable fun i => ‖y i‖^2) ∧ Real.sqrt (∑' i, ‖y i‖^2) ≤ C := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Final Trace Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ⟪routeBasis k l p x,routeBasis k l p y⟫_ℂ = ⟪x,y⟫_ℂ := by sorry

theorem route_diagonal (p : Pulse g r) (i : Letter g r) (x : States k l g r) :
    collective k l g r p.dual p.which i i (routeBasis k l p x) =
      routeBasis k l p (p.inBasis k l i i x) := by sorry

def countLetter (i : Fin d) (x : Word k d) := (univ.filter fun j => i = x j).card

theorem diagonal_word (i : Fin d) (x : Word k d) (v : V k d) :
    vec k d (E k i i v) x = (countLetter i x:ℂ) * vec k d v x := by sorry

def groupCountWord (a : Fin g) (x : Word k (2*(g*r))) :=
  (univ.filter fun j => ((HaarExpand.alphabet g r).symm (x j)).2.1 = a).card

theorem count_sum (a : Fin g) (x : Word k (2*(g*r))) :
    ∑ i ∈ group r a, (countLetter (letterIndex i) x : ℂ) = (groupCountWord a x:ℂ) := by sorry

def routeCount (p : Pulse g r) (a : Fin g) (x : PairWords k l g r) : ℕ :=
  if p.which then groupCountWord a x.2 else groupCountWord a x.1

def signedCount (p : Pulse g r) (a : Fin g) (x : PairWords k l g r) : ℝ :=
  if p.which && p.dual then -(routeCount p a x:ℝ) else (routeCount p a x:ℝ)

theorem abs_signedCount (p : Pulse g r) (a : Fin g) (x : PairWords k l g r) :
    |signedCount p a x| = (routeCount p a x:ℝ) := by sorry

theorem read_left_diag (v : States k l g r) (x : PairWords k l g r) (i : Letter g r) :
    (leftOp i i v).val x = (countLetter i x.1:ℂ) * v.val x := by sorry

theorem read_right_diag (v : States k l g r) (x : PairWords k l g r) (i : Letter g r) :
    (rightOp i i v).val x = (countLetter i x.2:ℂ) * v.val x := by sorry

theorem routed_count (p : Pulse g r) (a : Fin g) (v : States k l g r) (x : PairWords k l g r) :
    (routeBasis k l p (groupData k l p a v)).val x =
      (signedCount p a x:ℂ) * (routeBasis k l p v).val x := by sorry

end FourierSchur.HaarTail

end
end

-- Haar Final Trace Uncompute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Commute (groupData k l p a) (p.inBasis k l (letterIndex i) (letterIndex j)) := by sorry

theorem groupData_pair (k l : ℕ) (p : Pulse g r) (a : Fin g) (i j : Alphabet g r)
    (he : i.2.1 = j.2.1) (B : Fock.Op (Joint g r)) :
    Commute (dataMap (States k l g r) g r (groupData k l p a))
      (applyPair (p.inBasis k l (letterIndex i) (letterIndex j)) B) := by sorry

theorem groupData_H (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    Commute (dataMap (States k l g r) g r (groupData k l p a)) (p.H k l) := by sorry

theorem group_H (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    Commute (groupNumber k l p a) (p.physicalH k l) := by sorry

theorem conserved {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedSpace ℝ U] [IsScalarTower ℝ ℂ U] {H N : Module.End ℂ U} (G : Flow H)
    (hd : Post G N) (hc : Commute N H) (t : ℝ) : Commute N (op G t) := by sorry

theorem group_pulse (k l : ℕ) (p : Pulse g r) (a : Fin g) (t : ℝ) :
    Commute (groupNumber k l p a) (op (p.groupH k l) t) := by sorry

theorem tooLong_pulse (k l : ℕ) (p : Pulse g r) (b : ℕ) (a : Fin g) (t : ℝ) :
    Commute (tooLong k l p b a) (op (p.groupH k l) t) := by sorry

theorem lengthGood_pulse (k l : ℕ) (p : Pulse g r) (b : ℕ) (t : ℝ) :
    Commute (lengthGood k l p b) (op (p.groupH k l) t) := by sorry

theorem overflow_pulse (k l : ℕ) (p : Pulse g r) (b : ℕ) (t : ℝ) (x : W k l g r) :
    overflow k l p b ((p.groupH k l).U t x) = (p.groupH k l).U t (overflow k l p b x) := by sorry

end FourierSchur.HaarTail

end
end

-- Haar Final Trace Theorem
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖diag (Fin D.n) (T^(2*L)).trace x‖ ≤ M L := by sorry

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
    ‖result (Z^(2*L)).trace‖ ≤ M L ∧ ‖result (T^(2*L)).trace‖ ≤ M L := by sorry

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
    normBound (Z^(2*L)).trace (M L) ∧ normBound (T^(2*L)).trace (M L) := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Final Trace Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (walshGroup g hg).val i j = FockCoupling.walsh i j := by sorry

abbrev PulseChoice := Bool × Bool × Bool × Bool

def chosen (r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (q : PulseChoice) : Pulse g r :=
  HaarExpand.scheduled r (walshGroup g hg) dual q.1 q.2.1 q.2.2.1 q.2.2.2

theorem chosen_allowed (r : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (q : PulseChoice) :
    HaarExpand.Allowed dual (chosen r hg dual q) := by sorry

theorem chosen_count (hg : g = Moments.groupCount K (bits L c D)) :
    ∃ b : ℕ, g = 2^b := by sorry

theorem chosen_regime (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) :
    4*cut L c ≤ g*r ∧ ((g*r:ℕ):ℝ) ≤ Real.exp ((a+1)*L) ∧
    (∀ n j : ℕ, j ≤ D → n ≤ K → n ≤ j*D → n ≤ g*r*r) := by sorry

theorem chosen_nonzero (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) : NeZero (g*r) := by sorry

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
    normBound (Z^(2*L)).trace (M L) ∧ normBound (T^(2*L)).trace (M L) := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Final Trace Flag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (x : Multi I E) : m * ‖diag I A x‖ ≤ ‖diag I B x‖ := by sorry

theorem compare_reference {I E : Type*} [NormedAddCommGroup E] {x y : I → E}
    {m B : ℝ} (hm : 0 < m) (h : ∀ i, m * ‖x i‖ ≤ ‖y i‖)
    (hs : Summable fun i => ‖y i‖^2) (hb : Real.sqrt (∑' i, ‖y i‖^2) ≤ B) :
    (Summable fun i => ‖x i‖^2) ∧ Real.sqrt (∑' i, ‖x i‖^2) ≤ B/m := by sorry

def capacity (r L c : ℕ) : ℕ := 2*r*L^(degree c)

theorem capacity_sufficient {L : ℕ} (hL : 240 ≤ L) (c r : ℕ) :
    2*(r:ℝ)^2*(L:ℝ)^(degree c) ≤ (capacity r L c:ℝ)^2 := by sorry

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
    (Summable fun i => ‖v i‖^2) ∧ Real.sqrt (∑' i, ‖v i‖^2) ≤ Real.exp (-(A*L)) := by sorry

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
    (Summable fun i => ‖v i‖^2) ∧ Real.sqrt (∑' i, ‖v i‖^2) ≤ Real.exp (-(A*L)) := by sorry

end FourierSchur.HaarTail

end
end

-- Haar Final Trace Guard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    guarded P R x = R (x - P x) + P x := by sorry

theorem Flag.guarded_norm (hp : Flag P) (hc : ∀ x, P (R x) = R (P x)) (x : U) :
    ‖guarded P R x‖ = ‖x‖ := by sorry

theorem Flag.guarded_inverse (hp : Flag P) (hc : ∀ x, P (R x) = R (P x))
    (S : U ≃ₗᵢ[ℂ] U) (hs : ∀ x, S (R x) = x) (x : U) :
    guarded P S (guarded P R x) = x := by sorry

theorem guarded_error (P : Module.End ℂ U) (R : U ≃ₗᵢ[ℂ] U) (x : U) :
    ‖(guarded P R - R.toLinearEquiv.toLinearMap) x‖ ≤ 2*‖P x‖ := by sorry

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
    (overflow k l p b x = x → checked k l p b t x = x) := by sorry

theorem checked_seed {n : ℕ} (p : Pulse g r) (b : ℕ) (t : ℝ)
    (x : Multi (Fin n) (W k l g r)) :
    (2:ℝ)⁻¹ * ‖repeatU (Fin n) (checked k l p b t) x -
      repeatU (Fin n) ((p.groupH k l).U t) x‖ ≤ ‖diag (Fin n) (overflow k l p b) x‖ := by sorry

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
    (Summable fun i => ‖e i‖^2) ∧ Real.sqrt (∑' i, ‖e i‖^2) ≤ 2*Real.exp (-(A*L)) := by sorry

end FourierSchur.HaarTail

end
end

-- Pulse Coordinate Tail
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem bad_measurable (p : Pulse g r) (R : ℝ) : MeasurableSet (bad p R) := by sorry

theorem bad_trace (p : Pulse g r) (u : Point g r) {R : ℝ} (hR : 0 ≤ R)
    (hb : u ∈ bad p R) (hL : 0 < L) :
    R^(2*L) ≤ ‖((coord p u)^(2*L)).trace‖ := by sorry

theorem good_margin (p : Pulse g r) (u : Point g r) {R t : ℝ} {q : ℕ}
    (hg : u ∉ bad p R) (ht : |t| ≤ 1) (hq : 2*R ≤ q) (hq' : 0 < q) (a : Fin g) :
    ‖((t:ℂ) / q) • block p a u‖ ≤ 1/2 := by sorry

theorem finite_tail (p : Pulse g r) {R : ℝ} (hR : 0 ≤ R) (hL : 0 < L)
    (v : D k l g r) :
    R^(2*L) * ‖cutMap (bad_measurable p R) (waves p.momentum v)‖ ≤
      ‖((HaarExpand.zMatrix k l p)^(2*L)).trace.val v‖ := by sorry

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
        (basisMap k l g r p.momentum v) := by sorry

theorem finite_seen (p : Pulse g r) {R : ℝ} (hR : 0 ≤ R) (hL : 0 < L)
    (v : D k l g r) :
    R^(2*L) * ‖cutMap (μ:=volume) (H:=States k l g r) (bad_measurable p R)
      (measureBasis (H:=States k l g r) (g:=g) (r:=r) p.momentum v)‖ ≤
      ‖((HaarExpand.zMatrix k l p)^(2*L)).trace.val v‖ := by sorry

theorem tail (p : Pulse g r) {R : ℝ} (hR : 0 ≤ R) (hL : 0 < L)
    (v : W k l g r) :
    let Z := (family k l g r).lift.mapMatrix (HaarExpand.zMatrix k l p)
    R^(2*L) * ‖failed k l p R v‖ ≤ ‖(Z^(2*L)).trace v‖ := by sorry

end FourierSchur.PulseCoordinate

end
end

-- Group Pulse Blocks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (family k l g r).Ready (blockH k l p a) := by sorry

theorem blockH_symmetric (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    LinearMap.IsSymmetric (𝕜:=ℂ) (E:=D k l g r) (blockH k l p a) := by sorry

theorem blockH_sum (k l : ℕ) (p : Pulse g r) : ∑ a, blockH k l p a = p.H k l := by sorry

def blockOp (k l : ℕ) (p : Pulse g r) (a : Fin g) : (family k l g r).poly :=
  (-Complex.I) • (blockH_ready k l p a).op

theorem blockOp_ready (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    (family k l g r).Ready (blockOp k l p a).val := by sorry

theorem blockOp_skew (k l : ℕ) (p : Pulse g r) (a : Fin g) (x y : D k l g r) :
    ⟪(blockOp k l p a).val x,y⟫_ℂ = -⟪x,(blockOp k l p a).val y⟫_ℂ := by sorry

def blockGenerator (k l : ℕ) (p : Pulse g r) (a : Fin g) : Module.End ℂ (W k l g r) :=
  (family k l g r).lift (blockOp k l p a)

def blockFlow (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    Flow (E:=W k l g r) (blockGenerator k l p a) :=
  (family k l g r).flow (blockOp k l p a) (blockOp_ready k l p a) (blockOp_skew k l p a)

theorem blockFlow_post (k l : ℕ) (p : Pulse g r) (a : Fin g) (P : (family k l g r).poly) :
    Post (blockFlow k l p a) ((family k l g r).lift P) := by sorry

theorem blockGenerator_sum (k l : ℕ) (p : Pulse g r) :
    ∑ a, blockGenerator k l p a = p.physicalH k l := by sorry

end FourierSchur.HaarTail

end
end

-- Pulse Grid Mask
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem twist_unit (s : Finset M) (n : M → ℕ) : twist s n * star (twist s n) = 1 := by sorry

def spin (s : Finset M) : Op (Oscillator.Joint Unit M) :=
  ⟨columns (fun z => twist s z.2 • basis z),
   columns (fun z => star (twist s z.2) • basis z), by
    intro x y
    rw [columns_basis,columns_basis]
    by_cases h : x = y
    · subst y; simp [basis]
    · simp [basis,h,Ne.symm h]⟩

theorem spin_basis (s : Finset M) (z : Oscillator.Joint Unit M) :
    act (spin s) (basis z) = twist s z.2 • basis z := by sorry

theorem spin_cancel (s : Finset M) : star (spin s) * spin s = 1 := by sorry

theorem spin_end (q : Bool) : spin (M:=M) (if q then univ else ∅) = turn q := by sorry

theorem spin_empty : spin (M:=M) ∅ = 1 := by sorry

def atom (x : V) (n : Axis g r → ℕ) : Domain V g r :=
  x ⊗ₜ[ℂ] ontoDomain _ (basis ((),n))

theorem core_induction (P : Domain V g r → Prop) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y))
    (hb : ∀ (x : V) (n : Axis g r → ℕ), P (atom x n))
    (v : Domain V g r) : P v := by sorry

def view (s : Finset (Axis g r)) (u : Point g r) : Domain V g r →ₗ[ℂ] V :=
  (read false u).comp (fockMap V g r (spin s))

theorem view_atom (s : Finset (Axis g r)) (u : Point g r) (x : V) (n : Axis g r → ℕ) :
    view s u (atom x n) = twist s n • ((∏ i, (HermiteState.wave (n i) (u i) : ℂ)) • x) := by sorry

theorem view_end (q : Bool) (u : Point g r) (v : Domain V g r) :
    view (if q then univ else ∅) u v = read q u v := by sorry

theorem view_mem (s : Finset (Axis g r)) (v : Domain V g r) :
    MemLp (fun u => view s u v) 2 volume := by sorry

theorem view_energy [CompleteSpace V] (s : Finset (Axis g r)) (v : Domain V g r) :
    (∫ u, ‖view s u v‖^2) = ‖v‖^2 := by sorry

end FourierSchur.PulseGrid

end
end

-- Group Pulse Commute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (applyPair (p.inBasis k l (letterIndex u) (letterIndex v)) (entry r p.momentum c n)) := by sorry

theorem blockH_commute (k l : ℕ) (p : Pulse g r) (a d : Fin g) :
    Commute (blockH k l p a) (blockH k l p d) := by sorry

theorem blockGenerator_commute (k l : ℕ) (p : Pulse g r) (a d : Fin g) :
    Commute (blockGenerator k l p a) (blockGenerator k l p d) := by sorry

theorem generator_blockFlow (k l : ℕ) (p : Pulse g r) (a d : Fin g) (t : ℝ) :
    Commute (blockGenerator k l p a) (op (blockFlow k l p d) t) := by sorry

theorem number_blockH (k l : ℕ) (p : Pulse g r) (a d : Fin g) :
    Commute (dataMap (States k l g r) g r (groupData k l p a)) (blockH k l p d) := by sorry

theorem number_blockFlow (k l : ℕ) (p : Pulse g r) (a d : Fin g) (t : ℝ) :
    Commute (groupNumber k l p a) (op (blockFlow k l p d) t) := by sorry

theorem flag_blockFlow (k l : ℕ) (p : Pulse g r) (b : ℕ) (a d : Fin g) (t : ℝ) :
    Commute (tooLong k l p b a) (op (blockFlow k l p d) t) := by sorry

end FourierSchur.HaarTail

end
end

-- Group Pulse Matrix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    blockH k l p a = J (HaarPulse.units g r (p.inBasis k l)) (blockZ k l p a) := by sorry

theorem blockZ_projected (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    HaarExpand.lift k l (blockZ k l p a) =
      groupProjection k l r a * HaarExpand.Z k l p * groupProjection k l r a := by sorry

theorem blockH_projected (k l : ℕ) (p : Pulse g r) (a : Fin g) :
    blockH k l p a = J (HaarPulse.units g r (p.inBasis k l))
      (fun i j => (groupProjection k l r a * HaarExpand.Z k l p * groupProjection k l r a)
        ((HaarExpand.alphabet g r).symm i) ((HaarExpand.alphabet g r).symm j)) := by sorry

end FourierSchur.HaarTail

end
end

-- Schwartz Bounds Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    read false u (PulseGrid.atom v n) = oscillator v n u := by sorry

theorem core_schwartz (x : Domain V g r) :
    ∃ f : SchwartzMap (Point g r) V, ∀ u, read false u x = f u := by sorry

attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner

theorem core_read (x : D k l g r) :
    ∃ f : SchwartzMap (Point g r) (States k l g r),
      ∀ᵐ u ∂volume, basisMap k l g r false ((family k l g r).incl x) u = f u := by sorry

end FourierSchur.SchwartzBounds

end
end

-- Schwartz Bounds Fourier Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Paired (waves false (PulseGrid.atom v n)) (waves true (PulseGrid.atom v n)) := by sorry

theorem core_paired (x : Domain V g r) : Paired (waves false x) (waves true x) := by sorry

theorem extend_intertwine {D B : Type}
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (T U : D →ₗᵢ[ℂ] B) (e : B ≃ₗᵢ[ℂ] B)
    (h : ∀ x, U x = e (T x)) (w : Completion D) :
    PulseCoordinate.image U w = e (PulseCoordinate.image T w) := by sorry

theorem extend_paired {D A : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [Fintype A] (T U : D →ₗᵢ[ℂ] Lp V 2 (volume : Measure (A → ℝ)))
    (h : ∀ x, Paired (T x) (U x)) (w : Completion D) :
    Paired (PulseCoordinate.image T w) (PulseCoordinate.image U w) := by sorry

theorem measure_core (x : Domain V g r) :
    Paired (measureBasis false x) (measureBasis true x) := by sorry

theorem paired_dense {X Y A : Type} [TopologicalSpace X] [Fintype A]
    (i : Y → X) (hi : DenseRange i)
    (T U : X → Lp V 2 (volume : Measure (A → ℝ)))
    (hT : Continuous T) (hU : Continuous U)
    (h : ∀ x, Paired (T (i x)) (U (i x))) (w : X) : Paired (T w) (U w) := by sorry

theorem paired_isometries {X Y A : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [Fintype A] (i : Y → X) (hi : DenseRange i)
    (T U : X →ₗᵢ[ℂ] Lp V 2 (volume : Measure (A → ℝ)))
    (h : ∀ x, Paired (T (i x)) (U (i x))) (w : X) : Paired (T w) (U w) := by sorry

attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l : ℕ}

theorem basis_core (q : Bool) (x : D k l g r) :
    basisMap k l g r q ((family k l g r).incl x) = measureBasis q x := by sorry

set_option maxHeartbeats 180000 in
theorem basis_core_paired (x : D k l g r) :
    Paired (basisMap k l g r false ((family k l g r).incl x))
      (basisMap k l g r true ((family k l g r).incl x)) := by sorry

set_option maxHeartbeats 180000 in
theorem basis_continuous (k l g r : ℕ) (q : Bool) :
    Continuous (fun x : W k l g r => basisMap k l g r q x) := by sorry

set_option maxHeartbeats 300000 in
theorem basis_paired (v : W k l g r) :
    Paired (basisMap k l g r false v) (basisMap k l g r true v) := by sorry

set_option maxHeartbeats 180000 in
theorem basis_transform (v : W k l g r) (f : SchwartzMap (Point g r) (States k l g r)) :
    (∀ᵐ u ∂volume, basisMap k l g r false v u = f u) ↔
    (∀ᵐ u ∂volume, basisMap k l g r true v u = transform (Axis g r) (States k l g r) f u) := by sorry

theorem basis_iff (v : W k l g r) :
    (∃ f : SchwartzMap (Point g r) (States k l g r),
      ∀ᵐ u ∂volume, basisMap k l g r false v u = f u) ↔
    (∃ f : SchwartzMap (Point g r) (States k l g r),
      ∀ᵐ u ∂volume, basisMap k l g r true v u = f u) := by sorry

end FourierSchur.SchwartzBounds

end
end
