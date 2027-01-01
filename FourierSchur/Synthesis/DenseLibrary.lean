import FourierSchur.Foundations.CircuitModel
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.DeriveCountable
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Set.Countable
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Analysis.InnerProductSpace.LinearMap
import FourierSchur.RepresentationTheory.CharacterIsomorphism
import Mathlib.Data.List.Forall2
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Complex.Polynomial.Basic

-- Dense Library
section

/-! # Existence of finite inverse-closed dense gate libraries (A.6)

The construction uses one-parameter subgroups in the skew-adjoint directions
of a real matrix basis. Two times per direction suffice. A local inverse
function argument proves that the closed subgroup they generate contains a
neighborhood of the identity. Compactness supplies finitely many coset
representatives, without a connectedness assumption.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.DenseLibrary

open Filter NormedSpace
open scoped Topology

section Compact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Add representatives of the finitely many open cosets and include inverses. -/
theorem complete_library (s : Finset G)
    (ho : ((Subgroup.closure (s : Set G)).topologicalClosure : Set G) ∈ 𝓝 (1 : G)) :
    ∃ t : Finset G, (∀ g ∈ t, g⁻¹ ∈ t) ∧ Dense (Subgroup.closure (t : Set G) : Set G) := by
  classical
  let H := (Subgroup.closure (s : Set G)).topologicalClosure
  let U := fun x : G => {y : G | x⁻¹ * y ∈ H}
  have hU (x : G) : U x ∈ 𝓝 x := by
    have h : Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 (1 : G)) := by
      simpa using! (continuous_const.mul continuous_id' : Continuous (fun y : G => x⁻¹ * y)).tendsto x
    exact h ho
  obtain ⟨r, hr⟩ := CompactSpace.elim_nhds_subcover U hU
  let v := s ∪ r
  let t := v ∪ v.image Inv.inv
  refine ⟨t, ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_union.mp hg with h | h
    · exact Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ h))
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_union.mpr (.inl (by simpa using ha))
  · let K := (Subgroup.closure (t : Set G)).topologicalClosure
    have hs : H ≤ K := Subgroup.topologicalClosure_mono (Subgroup.closure_mono
      (fun _ h => Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl h)))))
    intro y
    have hy : y ∈ ⋃ x ∈ r, U x := by rw [hr]; trivial
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hxr,hxy⟩ := Set.mem_iUnion.mp hx
    have hxK : x ∈ K := Subgroup.le_topologicalClosure (Subgroup.closure (t : Set G))
      (Subgroup.subset_closure (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr hxr)))))
    change y ∈ K
    have hxy' : x⁻¹ * y ∈ K := hs hxy
    simpa using K.mul_mem hxK hxy'

end Compact

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Mat (ι : Type*) := Matrix ι ι ℂ
abbrev GroupU (ι : Type*) [Fintype ι] [DecidableEq ι] := unitary (Mat ι)

theorem compact_unitaries (ι : Type*) [Fintype ι] [DecidableEq ι] :
    CompactSpace (GroupU ι) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Mat ι) 1).of_isClosed_subset isClosed_unitary
  intro X hX
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases subsingleton_or_nontrivial (Mat ι) with hs | hn
  · simp [Subsingleton.elim X 0]
  · exact (CStarRing.norm_coe_unitary (⟨X,hX⟩ : GroupU ι)).le

/-- The one-parameter subgroup in a skew-adjoint direction. -/
def flow (X : skewAdjoint (Mat ι)) (t : ℝ) : GroupU ι :=
  ⟨exp (t • (X : Mat ι)), by
    let +nondep : NormedAlgebra ℚ (Mat ι) := .restrictScalars ℚ ℂ _
    exact exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem t X.property)⟩

theorem flow_zero (X : skewAdjoint (Mat ι)) : flow X 0 = 1 := by
  apply Subtype.ext
  change exp ((0 : ℝ) • (X : Mat ι)) = 1
  rw [zero_smul, exp_zero]

theorem flow_add (X : skewAdjoint (Mat ι)) (s t : ℝ) :
    flow X (s+t) = flow X s * flow X t := by
  let +nondep : NormedAlgebra ℚ (Mat ι) := .restrictScalars ℚ ℂ _
  apply Subtype.ext
  change exp ((s+t) • (X : Mat ι)) = exp (s • (X : Mat ι)) * exp (t • (X : Mat ι))
  rw [add_smul, exp_add_of_commute (((Commute.refl (X : Mat ι)).smul_left s).smul_right t)]

theorem flow_neg (X : skewAdjoint (Mat ι)) (t : ℝ) :
    flow X (-t) = (flow X t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← flow_add, neg_add_cancel, flow_zero]

theorem flow_continuous (X : skewAdjoint (Mat ι)) : Continuous (flow X) := by
  let +nondep : NormedAlgebra ℚ (Mat ι) := .restrictScalars ℚ ℂ _
  exact (exp_continuous.comp (continuous_id'.smul continuous_const)).subtype_mk _

/-- The elements at times 1 and √2 generate the full one-parameter group
after taking the closure. -/
theorem flow_mem (H : Subgroup (GroupU ι)) (hc : IsClosed (H : Set (GroupU ι)))
    (X : skewAdjoint (Mat ι)) (h₁ : flow X 1 ∈ H) (h₂ : flow X (Real.sqrt 2) ∈ H)
    (t : ℝ) : flow X t ∈ H := by
  let T : AddSubgroup ℝ :=
    { carrier := {s | flow X s ∈ H}
      zero_mem' := by simp [flow_zero]
      add_mem' := by
        intro a b ha hb
        change flow X (a+b) ∈ H
        rw [flow_add]
        exact H.mul_mem ha hb
      neg_mem' := by
        intro a ha
        change flow X (-a) ∈ H
        rw [flow_neg]
        exact H.inv_mem ha }
  have hT : AddSubgroup.closure {Real.sqrt 2, (1 : ℝ)} ≤ T :=
    (AddSubgroup.closure_le _).mpr (Set.pair_subset_iff.mpr ⟨h₂,h₁⟩)
  have hd : Dense (AddSubgroup.closure {Real.sqrt 2, (1 : ℝ)} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using irrational_sqrt_two)
  have ht : IsClosed (T : Set ℝ) := hc.preimage (flow_continuous X)
  exact ht.closure_subset ((hd.mono (show _ ⊆ (T : Set ℝ) from hT)) t)

/-- A subgroup-valued map whose derivative at zero is the given real
linear map. We use the ambient matrix space as a coordinate chart. -/
def Attained (H : Subgroup (GroupU ι)) (D : Mat ι →L[ℝ] Mat ι) : Prop :=
  ∃ p : Mat ι → GroupU ι, p 0 = 1 ∧ (∀ X, p X ∈ H) ∧
    HasStrictFDerivAt (fun X => (p X : Mat ι)) D 0

theorem attained_zero (H : Subgroup (GroupU ι)) : Attained H 0 := by
  exact ⟨fun _ => 1, rfl, fun _ => H.one_mem, hasStrictFDerivAt_const 1 0⟩

theorem attained_add (H : Subgroup (GroupU ι)) {D E : Mat ι →L[ℝ] Mat ι}
    (hd : Attained H D) (he : Attained H E) : Attained H (D + E) := by
  obtain ⟨p,hp,hmem,hp'⟩ := hd
  obtain ⟨q,hq,hmem',hq'⟩ := he
  refine ⟨fun X => p X * q X, by simp [hp,hq], fun X => H.mul_mem (hmem X) (hmem' X), ?_⟩
  change HasStrictFDerivAt (fun X => (p X : Mat ι) * (q X : Mat ι)) _ _
  have hm := hp'.fun_mul' hq'
  rw [hp, hq] at hm
  simpa [add_comm] using hm

theorem attained_sum (H : Subgroup (GroupU ι)) {J : Type*}
    (s : Finset J) (D : J → Mat ι →L[ℝ] Mat ι) (hd : ∀ i, Attained H (D i)) :
    Attained H (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using attained_zero H
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact attained_add H (hd i) ih

theorem attained_flow (H : Subgroup (GroupU ι)) (X : skewAdjoint (Mat ι))
    (hm : ∀ t : ℝ, flow X t ∈ H) (c : Mat ι →L[ℝ] ℝ) :
    Attained H (c.smulRight (X : Mat ι)) := by
  refine ⟨fun Y => flow X (c Y), by simp [flow_zero], fun Y => hm _, ?_⟩
  let D := c.smulRight (X : Mat ι)
  have h : HasStrictFDerivAt exp (1 : Mat ι →L[ℝ] Mat ι) (D 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_exp_zero
  exact h.comp 0 D.hasStrictFDerivAt

/-- Projection onto the real skew-adjoint subspace. -/
def skewProj (ι : Type*) [Fintype ι] [DecidableEq ι] : Mat ι →L[ℝ] Mat ι :=
  ((skewAdjoint.submodule ℝ (Mat ι)).subtype.comp (skewAdjointPart ℝ)).toContinuousLinearMap

theorem complement_self (X : Mat ι) : star ((1 - skewProj ι) X) = (1 - skewProj ι) X := by
  change star (X - (skewAdjointPart ℝ X : Mat ι)) = X - (skewAdjointPart ℝ X : Mat ι)
  have h : X - (skewAdjointPart ℝ X : Mat ι) = selfAdjointPart ℝ X :=
    sub_eq_iff_eq_add.mpr (StarModule.selfAdjointPart_add_skewAdjointPart ℝ X).symm
  rw [h]
  exact (selfAdjointPart ℝ X).property

/-- If the transverse displacement is small, the only way the output can
still be unitary is for this displacement to vanish. -/
theorem transverse_zero (U : GroupU ι) (X : Mat ι) (hs : star X = X)
    (hu : IsUnit (2 + X)) (h : (U : Mat ι) * (1 + X) ∈ unitary (Mat ι)) :
    X = 0 := by
  have he : star ((U : Mat ι) * (1 + X)) * ((U : Mat ι) * (1 + X)) = 1 := h.1
  rw [star_mul, star_add, star_one, hs, mul_assoc, ← mul_assoc (star (U : Mat ι)), U.property.1,
    one_mul] at he
  apply hu.mul_right_eq_zero.mp
  calc
    _ = (1 + X) * (1 + X) - 1 := by noncomm_ring
    _ = 0 := sub_eq_zero.mpr he

theorem neighborhood_of_attained (H : Subgroup (GroupU ι)) (h : Attained H (skewProj ι)) :
    (H : Set (GroupU ι)) ∈ 𝓝 (1 : GroupU ι) := by
  obtain ⟨p,hp,hmem,hD⟩ := h
  let S : Mat ι →L[ℝ] Mat ι := 1 - skewProj ι
  let F (X : Mat ι) := (p X : Mat ι) * (1 + S X)
  have hS : HasStrictFDerivAt (fun X => 1 + S X) S 0 :=
    S.hasStrictFDerivAt.const_add 1
  have hF : HasStrictFDerivAt F (1 : Mat ι →L[ℝ] Mat ι) 0 := by
    have hh := hD.fun_mul' hS
    rw [hp, map_zero] at hh
    simpa [F, S] using hh
  have h0 : F 0 = 1 := by simp [F,hp]
  have hr : (1 : Mat ι →L[ℝ] Mat ι).range = ⊤ :=
    LinearMap.range_eq_top.mpr (fun X => ⟨X,rfl⟩)
  have ht : IsUnit (2 : Mat ι) := by
    have h' := (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℝ) ≠ 0)).map (algebraMap ℝ (Mat ι))
    rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two] at h'
    exact h'
  have hu : ∀ᶠ X in 𝓝 0, IsUnit (2 + S X) := by
    apply (Units.isOpen.preimage (continuous_const.add S.continuous)).mem_nhds
    simpa using ht
  have ha : ∀ᶠ Y in 𝓝 (1 : Mat ι), ∀ hy : Y ∈ unitary (Mat ι), (⟨Y,hy⟩ : GroupU ι) ∈ H := by
    rw [← h0, ← hF.map_nhds_eq_of_surj hr]
    refine eventually_map.mpr ?_
    filter_upwards [hu] with X hx hX
    have hz := transverse_zero (p X) (S X) (complement_self X) hx hX
    have he : (⟨F X,hX⟩ : GroupU ι) = p X := by
      apply Subtype.ext
      change (p X : Mat ι) * (1 + S X) = _
      rw [hz, add_zero, mul_one]
    rw [he]
    exact hmem X
  have he : ∀ᶠ u in 𝓝 (1 : GroupU ι), u ∈ H := by
    filter_upwards [(continuous_subtype_val.tendsto (1 : GroupU ι)).eventually ha] with u hu'
    exact hu' u.property
  exact he

/-- The real matrix basis yields a finite list of one-parameter subgroups.
Their velocities add up to the skew projection. -/
theorem basis_velocity {J : Type*} [Fintype J] (b : Module.Basis J ℝ (Mat ι)) :
    (∑ i, (b.coord i).toContinuousLinearMap.smulRight (skewProj ι (b i))) = skewProj ι := by
  apply ContinuousLinearMap.ext
  intro X
  rw [sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply, ← map_smul, ← map_sum]
  exact congrArg (skewProj ι) (b.sum_repr X)

/-- A finite family of elements whose generated closed subgroup contains
a neighborhood of the identity. -/
theorem finite_open_generators (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ s : Finset (GroupU ι),
      ((Subgroup.closure (s : Set (GroupU ι))).topologicalClosure : Set (GroupU ι)) ∈
        𝓝 (1 : GroupU ι) := by
  classical
  let b := Module.finBasis ℝ (Mat ι)
  let a := fun i => skewAdjointPart ℝ (b i)
  let s := (Finset.univ.image (fun i => flow (a i) 1)) ∪
    (Finset.univ.image (fun i => flow (a i) (Real.sqrt 2)))
  let H := (Subgroup.closure (s : Set (GroupU ι))).topologicalClosure
  have hs : ∀ g ∈ s, g ∈ H :=
    fun _ h => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure h)
  refine ⟨s, neighborhood_of_attained H ?_⟩
  rw [← basis_velocity b]
  apply attained_sum
  intro i
  apply attained_flow H (a i)
  apply flow_mem H (Subgroup.isClosed_topologicalClosure _)
  · exact hs _ (Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  · exact hs _ (Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

/-- Existence for an arbitrary finite matrix index set, including the
zero-dimensional case. This is an existence theorem with no assertion
about computability of a dense library chosen by the user. -/
theorem exists_dense (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ s : Finset (unitary (Matrix ι ι ℂ)), (∀ g ∈ s, g⁻¹ ∈ s) ∧
      Dense (Subgroup.closure (s : Set (unitary (Matrix ι ι ℂ))) : Set (unitary (Matrix ι ι ℂ))) := by
  let _ := compact_unitaries ι
  obtain ⟨s,hs⟩ := finite_open_generators ι
  exact complete_library s hs

/-! ## Local words in execution order -/

open FourierSchur.Model

def gateEquiv (k : ℕ) : GroupU (Bits k) ≃* UnitaryOn k :=
  let e := Matrix.toEuclideanCLM (n := Bits k) (𝕜 := ℂ)
  let m : Mat (Bits k) ≃⋆* (Space k →L[ℂ] Space k) :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_mul' := map_mul e
      map_star' := map_star e }
  (Unitary.mapEquiv m).toMulEquiv.trans Unitary.linearIsometryEquiv

theorem gate_error {k : ℕ} (A B : GroupU (Bits k)) (x : Space k) (hx : ‖x‖ = 1) :
    ‖gateEquiv k A x - gateEquiv k B x‖ ≤ dist A B := by
  let e := Matrix.toEuclideanCLM (n := Bits k) (𝕜 := ℂ)
  change ‖e A.val x - e B.val x‖ ≤ dist A.val B.val
  rw [← sub_apply, ← map_sub, dist_eq_norm, ← Matrix.l2_opNorm_toEuclideanCLM]
  simpa only [hx, mul_one] using (e (A.val - B.val)).le_opNorm x

open scoped Pointwise in
theorem library_words {G : Type*} [Group G] (s : Finset G) (hi : ∀ g ∈ s, g⁻¹ ∈ s)
    {g : G} (hg : g ∈ Subgroup.closure (s : Set G)) :
    ∃ l : List G, (∀ y ∈ l, y ∈ s) ∧ l.prod = g := by
  change g ∈ (Subgroup.closure (s : Set G)).toSubmonoid at hg
  rw [Subgroup.closure_toSubmonoid] at hg
  obtain ⟨l,hl,he⟩ := Submonoid.exists_list_of_mem_closure hg
  refine ⟨l, fun y hy => ?_, he⟩
  rcases hl y hy with h|h
  · exact h
  · simpa only [inv_inv] using hi y⁻¹ h

theorem order_with_tail {k : ℕ} (L : List (UnitaryOn k)) (T : UnitaryOn k) :
    L.reverse.foldr (fun (g h : UnitaryOn k) => g.trans h) T = T * L.prod := by
  induction L generalizing T with
  | nil => rw [List.reverse_nil, List.foldr_nil, List.prod_nil, mul_one]
  | cons g l ih =>
    rw [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil, List.prod_cons, ih, ← mul_assoc]
    rfl

theorem execution_order {k : ℕ} (L : List (UnitaryOn k)) :
    L.reverse.foldr (fun (g h : UnitaryOn k) => g.trans h) (LinearIsometryEquiv.refl ℂ (Space k)) = L.prod := by
  change L.reverse.foldr _ (1 : UnitaryOn k) = _
  rw [order_with_tail, one_mul]

theorem exists_local_library (k : ℕ) :
    ∃ s : Finset (UnitaryOn k), (∀ g ∈ s, g.symm ∈ s) ∧
      ∀ (U : UnitaryOn k) (ε : ℝ), 0 < ε →
        ∃ L : List (UnitaryOn k), (∀ g ∈ L, g ∈ s) ∧
        ∀ x : Space k, ‖x‖ = 1 →
          ‖(L.foldr (fun (g h : UnitaryOn k) => g.trans h) (LinearIsometryEquiv.refl ℂ (Space k))) x - U x‖ ≤ ε := by
  classical
  obtain ⟨s,hi,hd⟩ := exists_dense (Bits k)
  refine ⟨s.image (gateEquiv k), ?_, ?_⟩
  · intro g hg
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hg
    exact Finset.mem_image.mpr ⟨y⁻¹,hi y hy, map_inv (gateEquiv k) y⟩
  · intro U ε hε
    obtain ⟨V,hV⟩ := (gateEquiv k).surjective U
    obtain ⟨A,hA,ha⟩ := Metric.mem_closure_iff.mp (hd V) ε hε
    obtain ⟨l,hl,rfl⟩ := library_words s hi hA
    refine ⟨(l.map (gateEquiv k)).reverse, ?_, ?_⟩
    · intro g hg
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
      exact Finset.mem_image_of_mem _ (hl _ hy)
    · intro x hx
      rw [execution_order, ← map_list_prod, ← hV]
      exact (gate_error _ _ x hx).trans (by rw [dist_comm]; exact ha.le)

end FourierSchur.DenseLibrary

end
end

-- Library
section

/-! Fixed libraries of local gates and the small-register density condition of A.6. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Library
open Model

abbrev Alphabet := ∀ k : ℕ, Finset (UnitaryOn k)

def Allowed {n : ℕ} (G : Alphabet) (C : Circuit n) : Prop :=
  ∀ g ∈ C, g.U ∈ G g.active

def Closed (G : Alphabet) : Prop :=
  ∀ k, ∀ U ∈ G k, U.symm ∈ G k

def Universal (G : Alphabet) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∀ U : UnitaryOn n,
    LinearMap.det U.toLinearEquiv.toLinearMap = 1 →
    ∀ ε : ℝ, 0 < ε → ∃ C : Circuit n, Allowed G C ∧
      ∀ x : Space n, ‖x‖ = 1 → ‖run C x - U x‖ ≤ ε

end FourierSchur.Library

end
end

-- Machine Count
section

/-!
# Countability of generation machines up to input/output behavior

The bundled stack machines quantify over arbitrary finite types. We number
their elements, copy all primitive functions into finite tables, and prove a
step-by-step simulation. Only the syntax of the resulting programs needs to
be countable. Internal stack alphabets need not be inhabited.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Computability FourierSchur.Model.Generation
open Turing hiding Tape
namespace FourierSchur.MachineCount

abbrev Machine := TM2ComputableAux Γ' Γ'

def Runs (M : Machine) (x y : Tape) : Prop :=
  Nonempty (TM2Outputs M.tm (x.map M.inputAlphabet.invFun)
    (some (y.map M.outputAlphabet.invFun)))

def graphs : Set (Tape → Tape → Prop) :=
  {R | ∃ M : Machine, (∀ i, Finite (M.tm.Γ i)) ∧ R = Runs M}

theorem of_time {M : Machine} {x y : Tape} {t : ℕ}
    (h : Nonempty (TM2OutputsInTime M.tm (x.map M.inputAlphabet.invFun)
      (some (y.map M.outputAlphabet.invFun)) t)) : Runs M x y := by
  obtain ⟨ht⟩ := h
  exact ⟨TM2OutputsInTime.toTM2Outputs ht⟩

theorem terminal_unique_le {A : Type} (f : A → Option A) {x y z : A} {m n : ℕ}
    (h : (flip bind f)^[m] (some x) = some y)
    (g : (flip bind f)^[n] (some x) = some z)
    (hy : f y = none) (hle : m ≤ n) : y = z := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, Nat.add_comm, Function.iterate_add_apply, h] at g
  cases k with
  | zero => exact Option.some.inj g
  | succ k =>
    rw [Function.iterate_succ_apply] at g
    change (flip bind f)^[k] (f y) = some z at g
    have hn : (flip bind f)^[k] (none : Option A) = none :=
      Function.iterate_fixed (show flip bind f (none : Option A) = none from rfl) k
    rw [hy, hn] at g
    contradiction

theorem single_valued {M : Machine} {x y z : Tape}
    (h : Runs M x y) (g : Runs M x z) : y = z := by
  obtain ⟨⟨i, hi⟩⟩ := h
  obtain ⟨⟨j, hj⟩⟩ := g
  let a := initList M.tm (x.map M.inputAlphabet.invFun)
  let b := haltList M.tm (y.map M.outputAlphabet.invFun)
  let c := haltList M.tm (z.map M.outputAlphabet.invFun)
  change (flip bind M.tm.step)^[i] (some a) = some b at hi
  change (flip bind M.tm.step)^[j] (some a) = some c at hj
  have hbc : b = c := by
    rcases le_total i j with hij | hji
    · exact terminal_unique_le _ hi hj rfl hij
    · exact (terminal_unique_le _ hj hi rfl hji).symm
  have eq := congrArg
    (fun s : TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ => s.stk M.tm.k₁) hbc
  apply List.map_injective_iff.mpr M.outputAlphabet.symm.injective
  simpa [b, c, haltList] using eq

/- Finite graphs are sufficient even when the source or target alphabet is
empty. The default in lookup is used only off the image of a real input. -/
abbrev Table (A B : Type) := Finset (A × B)

def lookup {A B : Type} (t : Table A B) (a : A) (fallback : B) : B :=
  if h : ∃ b, (a,b) ∈ t then h.choose else fallback

def tab {X A B : Type} [Finite X] (e : X → A) (f : X → B) : Table A B := by
  letI := Fintype.ofFinite X
  exact Finset.univ.image fun x => (e x, f x)

theorem lookup_tab {X A B : Type} [Finite X] {e : X → A}
    (he : Function.Injective e) (f : X → B) (x : X) (b : B) :
    lookup (tab e f) (e x) b = f x := by
  let _ := Fintype.ofFinite X
  have hex : ∃ v, (e x,v) ∈ tab e f :=
    ⟨f x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
  rw [lookup, dif_pos hex]
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hex.choose_spec
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hy
  rw [← h₂, he h₁]

abbrev Cells := ℕ → List ℕ
abbrev Config := Option ℕ × ℕ × Cells
abbrev TopTable := Table (ℕ × Option ℕ) ℕ

inductive Ins where
  | push : ℕ → Table ℕ ℕ → Ins → Ins
  | peek : ℕ → TopTable → Ins → Ins
  | pop : ℕ → TopTable → Ins → Ins
  | load : Table ℕ ℕ → Ins → Ins
  | branch : Table ℕ Bool → Ins → Ins → Ins
  | goto : Table ℕ ℕ → Ins
  | halt : Ins
  deriving Countable

def exec : Ins → ℕ → Cells → Config
  | .push k t q, v, s => exec q v (Function.update s k (lookup t v 0 :: s k))
  | .peek k t q, v, s => exec q (lookup t (v, (s k).head?) 0) s
  | .pop k t q, v, s => exec q (lookup t (v, (s k).head?) 0) (Function.update s k (s k).tail)
  | .load t q, v, s => exec q (lookup t v 0) s
  | .branch t q r, v, s => cond (lookup t v false) (exec q v s) (exec r v s)
  | .goto t, v, s => (some (lookup t v 0),v,s)
  | .halt, v, s => (none,v,s)

structure Program where
  start : ℕ
  initial : ℕ
  src : ℕ
  dst : ℕ
  input : Γ' → ℕ
  output : Γ' → ℕ
  body : Table ℕ Ins
  deriving Countable

def tick (p : Program) : Option Config → Option Config
  | none => none
  | some (none,_,_) => none
  | some (some l,v,s) => some (exec (lookup p.body l .halt) v s)

def blank : Cells := fun _ => []

def accepts (p : Program) (x y : Tape) : Prop :=
  ∃ n : ℕ, (tick p)^[n] (some (some p.start, p.initial,
    Function.update blank p.src (x.map p.input))) =
    some (none, p.initial, Function.update blank p.dst (y.map p.output))

structure Names (t : FinTM2) where
  index : t.K ↪ ℕ
  letter : ∀ k, t.Γ k ↪ ℕ
  label : t.Λ ↪ ℕ
  state : t.σ ↪ ℕ

def names (t : FinTM2) (h : ∀ k, Finite (t.Γ k)) : Names t := by
  letI := t.kFin
  letI := t.ΛFin
  letI := t.σFin
  letI : ∀ k, Finite (t.Γ k) := h
  exact ⟨(nonempty_embedding_nat _).some, fun _ => (nonempty_embedding_nat _).some,
    (nonempty_embedding_nat _).some, (nonempty_embedding_nat _).some⟩

variable {t : FinTM2} (e : Names t)
abbrev Stack (t : FinTM2) := ∀ k, List (t.Γ k)

def stack (s : Stack t) : Cells := fun i =>
  if h : i ∈ Set.range e.index then (s h.choose).map (e.letter h.choose) else []

theorem stack_at (s : Stack t) (k : t.K) :
    stack e s (e.index k) = (s k).map (e.letter k) := by
  have h : e.index k ∈ Set.range e.index := ⟨k,rfl⟩
  rw [stack, dif_pos h, e.index.injective h.choose_spec]

theorem stack_update (s : Stack t) (k : t.K) (xs : List (t.Γ k)) :
    stack e (Function.update s k xs) =
      Function.update (stack e s) (e.index k) (xs.map (e.letter k)) := by
  funext i
  by_cases h : i ∈ Set.range e.index
  · obtain ⟨j,rfl⟩ := h
    rw [stack_at]
    by_cases hj : j = k
    · subst j
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne (e.index.injective.ne hj), stack_at]
  · have hi : i ≠ e.index k := fun hi => h ⟨k,hi.symm⟩
    rw [Function.update_of_ne hi]
    simp [stack,h]

theorem stack_blank : stack e (fun _ => []) = blank := by
  funext i
  unfold stack blank
  split <;> rfl

def cfg (s : TM2.Cfg t.Γ t.Λ t.σ) : Config :=
  (s.l.map e.label,e.state s.var,stack e s.stk)

theorem cfg_injective : Function.Injective (cfg e) := by
  rintro ⟨l,v,s⟩ ⟨l',v',s'⟩ h
  have hh : l.map e.label = l'.map e.label ∧
      e.state v = e.state v' ∧ stack e s = stack e s' := by
    simpa only [cfg, Prod.mk.injEq] using h
  have hl := Option.map_injective e.label.injective hh.1
  have hv := e.state.injective hh.2.1
  have hs : s = s' := by
    funext k
    apply List.map_injective_iff.mpr (e.letter k).injective
    rw [← stack_at e s k, ← stack_at e s' k, hh.2.2]
  rw [hl,hv,hs]

attribute [local instance] FinTM2.σFin FinTM2.ΛFin

def topKey (k : t.K) (x : t.σ × Option (t.Γ k)) : ℕ × Option ℕ :=
  (e.state x.1, x.2.map (e.letter k))

theorem topKey_injective (k : t.K) : Function.Injective (topKey e k) := by
  intro x y h
  exact Prod.ext (e.state.injective (congrArg Prod.fst h))
    (Option.map_injective (e.letter k).injective (congrArg Prod.snd h))

variable (h : ∀ k, Finite (t.Γ k))

def topTable (k : t.K) (f : t.σ → Option (t.Γ k) → t.σ) : TopTable := by
  letI := h k
  exact tab (topKey e k) fun x => e.state (f x.1 x.2)

theorem read_top (k : t.K) (f : t.σ → Option (t.Γ k) → t.σ) (v : t.σ) (s : Stack t) :
    lookup (topTable e h k f) (e.state v, (stack e s (e.index k)).head?) 0 =
      e.state (f v (s k).head?) := by
  let _ := h k
  rw [stack_at, List.head?_map]
  exact lookup_tab (topKey_injective e k) (fun x => e.state (f x.1 x.2)) (v,(s k).head?) 0

def compile : TM2.Stmt t.Γ t.Λ t.σ → Ins
  | .push k f q => .push (e.index k) (tab e.state fun x => e.letter k (f x)) (compile q)
  | .peek k f q => .peek (e.index k) (topTable e h k f) (compile q)
  | .pop k f q => .pop (e.index k) (topTable e h k f) (compile q)
  | .load f q => .load (tab e.state fun x => e.state (f x)) (compile q)
  | .branch f q r => .branch (tab e.state f) (compile q) (compile r)
  | .goto f => .goto (tab e.state fun x => e.label (f x))
  | .halt => .halt

theorem simulation (q : TM2.Stmt t.Γ t.Λ t.σ) (v : t.σ) (s : Stack t) :
    exec (compile e h q) (e.state v) (stack e s) = cfg e (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih =>
    rw [compile,exec,TM2.stepAux, ← ih, stack_update, stack_at, List.map_cons,
      lookup_tab e.state.injective]
  | peek k f q ih =>
    rw [compile,exec,TM2.stepAux, ← ih, read_top]
  | pop k f q ih =>
    rw [compile,exec,TM2.stepAux, ← ih, read_top, stack_update, stack_at, List.map_tail]
  | load f q ih =>
    rw [compile,exec,TM2.stepAux, ← ih, lookup_tab e.state.injective]
  | branch f q r iq ir =>
    rw [compile,exec,TM2.stepAux, lookup_tab e.state.injective, iq, ir]
    cases f v <;> rfl
  | goto f =>
    rw [compile,exec,TM2.stepAux, lookup_tab e.state.injective]
    rfl
  | halt => rfl

variable (M : Machine) (E : Names M.tm) (H : ∀ k, Finite (M.tm.Γ k))

def program : Program where
  start := E.label M.tm.main
  initial := E.state M.tm.initialState
  src := E.index M.tm.k₀
  dst := E.index M.tm.k₁
  input := fun a => E.letter M.tm.k₀ (M.inputAlphabet.invFun a)
  output := fun a => E.letter M.tm.k₁ (M.outputAlphabet.invFun a)
  body := tab E.label fun l => compile E H (M.tm.m l)

theorem one_step (x : Option M.tm.Cfg) :
    tick (program M E H) (x.map (cfg E)) = (flip bind M.tm.step x).map (cfg E) := by
  rcases x with _ | ⟨_|l,v,s⟩
  · rfl
  · rfl
  · change some (exec (lookup (tab E.label fun l => compile E H (M.tm.m l)) (E.label l)
      .halt) (E.state v) (stack E s)) = some (cfg E (TM2.stepAux (M.tm.m l) v s))
    rw [lookup_tab E.label.injective, simulation]

theorem n_steps (n : ℕ) (x : Option M.tm.Cfg) :
    (tick (program M E H))^[n] (x.map (cfg E)) =
      ((flip bind M.tm.step)^[n] x).map (cfg E) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, one_step, ih]

theorem init_encoded (x : Tape) :
    cfg E (initList M.tm (x.map M.inputAlphabet.invFun)) =
    (some (program M E H).start, (program M E H).initial,
      Function.update blank (program M E H).src (x.map (program M E H).input)) := by
  have hs : (show TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ from
      initList M.tm (x.map M.inputAlphabet.invFun)).stk =
      Function.update (fun k => ([] : List (M.tm.Γ k))) M.tm.k₀
        (x.map M.inputAlphabet.invFun) := by
    funext k
    by_cases hk : k = M.tm.k₀
    · subst k
      simp [initList]
    · simp [initList, hk]
  unfold cfg
  rw [hs, stack_update, stack_blank, List.map_map]
  rfl

theorem halt_encoded (y : Tape) :
    cfg E (haltList M.tm (y.map M.outputAlphabet.invFun)) =
    (none, (program M E H).initial,
      Function.update blank (program M E H).dst (y.map (program M E H).output)) := by
  have hs : (show TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ from
      haltList M.tm (y.map M.outputAlphabet.invFun)).stk =
      Function.update (fun k => ([] : List (M.tm.Γ k))) M.tm.k₁
        (y.map M.outputAlphabet.invFun) := by
    funext k
    by_cases hk : k = M.tm.k₁
    · subst k
      simp [haltList]
    · simp [haltList, hk]
  unfold cfg
  rw [hs, stack_update, stack_blank, List.map_map]
  rfl

theorem program_correct : accepts (program M E H) = Runs M := by
  funext x y
  apply propext
  let a := initList M.tm (x.map M.inputAlphabet.invFun)
  let b := haltList M.tm (y.map M.outputAlphabet.invFun)
  have hiff (n : ℕ) :
      (tick (program M E H))^[n] (some (cfg E a)) = some (cfg E b) ↔
      (flip bind M.tm.step)^[n] (some a) = some b := by
    change (tick (program M E H))^[n] ((some a).map (cfg E)) =
      (some b).map (cfg E) ↔ _
    rw [n_steps]
    exact (Option.map_injective (cfg_injective E)).eq_iff
  unfold accepts
  rw [← init_encoded M E H x, ← halt_encoded M E H y]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨⟨n, (hiff n).mp hn⟩⟩
  · rintro ⟨⟨n, hn⟩⟩
    exact ⟨n, (hiff n).mpr hn⟩

theorem countable_graphs : graphs.Countable := by
  apply (Set.countable_range accepts).mono
  rintro R ⟨M,H,rfl⟩
  exact ⟨program M (names M.tm H) H, program_correct M (names M.tm H) H⟩

theorem graph_functional {R : Tape → Tape → Prop} (h : R ∈ graphs) {x y z : Tape}
    (hy : R x y) (hz : R x z) : y = z := by
  obtain ⟨M,_,rfl⟩ := h
  exact single_valued hy hz

/-- Uniform families have a single graph in the countable set, common to all
instance and precision requests. This erases just the polynomial time bound. -/
theorem uniform_graph {ι : Type} {params : Computability.Encoding ι Bool}
    {width : ι → ℕ} {family : ∀ x, Model.Circuit (width x)}
    (hu : Model.Generation.Uniform params width family) :
    ∃ R ∈ graphs, ∀ x p, ∃ ts : List Tape, List.Forall₂ (Describes p) (family x) ts ∧
      R ((params.encode x).map Γ'.bit ++ [Γ'.comma] ++ unsigned p)
        (unsigned (width x) ++ ts.flatten) := by
  obtain ⟨M,_,hfin,hgen⟩ := hu
  refine ⟨Runs M, ⟨M,hfin,rfl⟩, ?_⟩
  intro x p
  obtain ⟨ts,hdesc,ht⟩ := hgen x p
  exact ⟨ts,hdesc,of_time ht⟩

end FourierSchur.MachineCount

end
end

-- Phase Twist
section

/-! Simultaneous rephasing of the one-state of every physical wire. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.PhaseTwist
open Model
variable {n k a : ℕ}

def tag (z : Circle) (b : Bool) : ℂ := if b then z else 1
def phase (z : Circle) (b : Bits n) : ℂ := ∏ i, tag z (b i)

theorem phase_inv_mul (z : Circle) (b : Bits n) : phase z⁻¹ b * phase z b = 1 := by
  unfold phase
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  cases b i <;> simp [tag]

theorem norm_phase (z : Circle) (b : Bits n) : ‖phase z b‖ = 1 := by
  rw [phase, norm_prod]
  apply Finset.prod_eq_one
  intro i _
  cases b i <;> simp [tag, Circle.norm_coe]

def rotate (z : Circle) (x : Space n) : Space n :=
  WithLp.toLp 2 (fun b => phase z b * x b)

theorem rotate_inv (z : Circle) (x : Space n) : rotate z⁻¹ (rotate z x) = x := by
  ext b
  change phase z⁻¹ b * (phase z b * x b) = _
  rw [← mul_assoc, phase_inv_mul, one_mul]

def diag (z : Circle) (n : ℕ) : UnitaryOn n where
  toFun := rotate z
  invFun := rotate z⁻¹
  left_inv := rotate_inv z
  right_inv x := by simpa using rotate_inv z⁻¹ x
  map_add' x y := by
    ext b
    exact mul_add (phase z b) (x b) (y b)
  map_smul' c x := by
    ext b
    exact mul_left_comm (phase z b) c (x b)
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl (fun b _ => by
      change ‖phase z b * x b‖ ^ 2 = _
      rw [norm_mul, norm_phase, one_mul])

theorem diag_apply (z : Circle) (x : Space n) (b : Bits n) :
    diag z n x b = phase z b * x b := by rfl

theorem diag_inv (z : Circle) (n : ℕ) : diag z⁻¹ n = (diag z n).symm := by
  ext
  rfl

def twist (z : Circle) (U : UnitaryOn n) : UnitaryOn n :=
  (diag z n).symm.trans (U.trans (diag z n))

theorem twist_apply (z : Circle) (U : UnitaryOn n) (x : Space n) :
    twist z U (diag z n x) = diag z n (U x) := by
  simp [twist]

theorem untwist (z : Circle) (U : UnitaryOn n) : twist z⁻¹ (twist z U) = U := by
  apply LinearIsometryEquiv.ext
  intro x
  simp [twist, diag_inv]

theorem det_twist (z : Circle) (U : UnitaryOn n) :
    LinearMap.det (twist z U).toLinearEquiv.toLinearMap =
    LinearMap.det U.toLinearEquiv.toLinearMap := by
  exact LinearMap.det_conj U.toLinearEquiv.toLinearMap (diag z n).toLinearEquiv

theorem phase_split (z : Circle) (e : Layout n k a) (b : Bits n) :
    phase z b = phase z (splitBits e b).1 * phase z (splitBits e b).2 := by
  unfold phase
  rw [← Equiv.prod_comp e (fun i => tag z (b i)), Fintype.prod_sum_type, mul_comm]
  rfl

theorem split_diag (z : Circle) (e : Layout n k a) (x : Space n) (r : Bits a) :
    split e (diag z n x) r = phase z r • diag z k (split e x r) := by
  ext b
  rw [split_apply, diag_apply, phase_split z e, Equiv.apply_symm_apply]
  change phase z r * phase z b * _ = phase z r * (phase z b * _)
  rw [mul_assoc]
  rfl

def onGate (z : Circle) (g : Gate n) : Gate n := { g with U := twist z g.U }

theorem act_twist (z : Circle) (g : Gate n) (x : Space n) :
    (onGate z g).act (diag z n x) = diag z n (g.act x) := by
  apply (split g.wires).injective
  ext r : 1
  change split g.wires (extend g.wires (twist z g.U) _) r = _
  rw [extend_block, split_diag, map_smul, twist_apply, split_diag, Gate.act, extend_block]

theorem onCircuit (z : Circle) (C : Circuit n) (x : Space n) :
    run (C.map (onGate z)) (diag z n x) = diag z n (run C x) := by
  induction C generalizing x with
  | nil => rfl
  | cons g C ih =>
    change run (C.map (onGate z)) ((onGate z g).act _) = diag z n (run C (g.act x))
    rw [act_twist, ih]

end FourierSchur.PhaseTwist

end
end

-- Toffoli
section

/-!
# Elementary reversible gates in the physical circuit model (A.1)

All gates below act on one or two actual wires, with a permutation of wire
addresses as the only routing primitive. The controlled square root of NOT
is built as a linear combination of the identity and a controlled bit flip.
The five-gate implementation restores both controls and has no extra phase.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Toffoli
open FourierSchur.Model
open scoped InnerProductSpace ComplexConjugate

variable {n m a : ℕ}

def basis (b : Bits n) : Space n := EuclideanSpace.single b 1

theorem basis_at (x y : Bits n) : basis x y = if y = x then 1 else 0 := by
  simp [basis]

def perm (p : Equiv.Perm (Bits n)) : UnitaryOn n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ p

theorem perm_basis (p : Equiv.Perm (Bits n)) (b : Bits n) :
    perm p (basis b) = basis (p b) := by
  apply PiLp.ext
  intro z
  change basis b (p.symm z) = _
  simp only [basis_at, Equiv.symm_apply_eq]

theorem split_basis (e : Layout n m a) (b : Bits n) (r : Bits a) :
    split e (basis b) r =
      if r = (splitBits e b).1 then basis (splitBits e b).2 else 0 := by
  apply PiLp.ext
  intro z
  simp only [split_apply, basis_at, Equiv.symm_apply_eq]
  generalize splitBits e b = p
  obtain ⟨u,v⟩ := p
  by_cases h : r = u
  · subst r
    simp [basis_at]
  · simp [h]

theorem split_update (e : Layout n m a) (b : Bits n) (i : Fin m) (v : Bool) :
    splitBits e (Function.update b (e (.inl i)) v) =
      ⟨(splitBits e b).1, Function.update (splitBits e b).2 i v⟩ := by
  have h₁ : (splitBits e (Function.update b (e (.inl i)) v)).1 = (splitBits e b).1 := by
    funext s
    rw [splitBits_inactive, splitBits_inactive, Function.update_of_ne]
    exact fun h => by cases e.injective h
  have h₂ : (splitBits e (Function.update b (e (.inl i)) v)).2 =
      Function.update (splitBits e b).2 i v := by
    funext s
    by_cases he : s = i
    · subst s
      simp [splitBits_active]
    · rw [splitBits_active, Function.update_of_ne, Function.update_of_ne he, splitBits_active]
      exact fun h => he (Sum.inl.inj (e.injective h))
  exact Sigma.ext h₁ (heq_of_eq h₂)

theorem extend_perm (e : Layout n m a) (p : Equiv.Perm (Bits m))
    (b c : Bits n) (h : splitBits e c = ⟨(splitBits e b).1,p (splitBits e b).2⟩) :
    extend e (perm p) (basis b) = basis c := by
  apply (split e).injective
  apply PiLp.ext
  intro r
  rw [extend_block, split_basis, split_basis, h]
  split <;> simp [perm_basis]

def α : ℂ := (1+Complex.I)/2
def β : ℂ := (1-Complex.I)/2

theorem coeff_add : α + β = 1 := by unfold α β; ring
theorem coeff_diag : α*α + β*β = 0 := by
  unfold α β
  ring_nf
  rw [Complex.I_sq]
  ring

theorem coeff_cross : α*β + β*α = 1 := by
  unfold α β
  ring_nf
  rw [Complex.I_sq]
  ring

theorem twice (x y : Space n) :
    α • (α • x + β • y) + β • (α • y + β • x) = y := by
  calc
    _ = (α*α + β*β) • x + (α*β + β*α) • y := by
      simp only [smul_add, add_smul, smul_smul]
      abel
    _ = y := by rw [coeff_diag, coeff_cross, zero_smul, one_smul, zero_add]

/-- For every involutory unitary P, the two-eigenvalue interpolation polynomial
α I + β P is again unitary and squares to P. -/
theorem square_root (P : UnitaryOn n) (hP : ∀ x, P (P x) = x) :
    ∃ V : UnitaryOn n, (∀ x, V x = α • x + β • P x) ∧ ∀ x, V (V x) = P x := by
  let L : Space n →ₗ[ℂ] Space n :=
    α • LinearMap.id + β • P.toLinearEquiv.toLinearMap
  have formula (x : Space n) : L x = α • x + β • P x := rfl
  have sq (x : Space n) : L (L x) = P x := by
    rw [formula, formula, map_add, map_smul, map_smul, hP]
    exact twice _ _
  have ip : ∀ x y, ⟪L x, L y⟫_ℂ = ⟪x,y⟫_ℂ := by
    intro x y
    have hc : ⟪P x,y⟫_ℂ = ⟪x,P y⟫_ℂ := by
      simpa only [hP] using P.inner_map_map x (P y)
    have ha : conj α = β := by simp [α, β, sub_eq_add_neg, map_ofNat]
    have hb : conj β = α := by simp [α, β, map_ofNat]
    simp only [formula, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      ha, hb, P.inner_map_map, hc]
    calc
      _ = (α*β + β*α) * ⟪x,y⟫_ℂ + (α*α + β*β) * ⟪x,P y⟫_ℂ := by ring
      _ = _ := by rw [coeff_cross, coeff_diag, one_mul, zero_mul, add_zero]
  let S : Space n →ₗᵢ[ℂ] Space n := L.isometryOfInner ip
  have onto : Function.Surjective S := by
    intro x
    exact ⟨L (P x), (sq (P x)).trans (hP x)⟩
  exact ⟨LinearIsometryEquiv.ofSurjective S onto, formula, sq⟩

theorem extend_root (e : Layout n m a) (V P : UnitaryOn m)
    (hV : ∀ x, V x = α • x + β • P x) (x : Space n) :
    extend e V x = α • x + β • extend e P x := by
  apply (split e).injective
  apply PiLp.ext
  intro r
  rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    extend_block, extend_block, hV]

def flipAt (k : Fin n) (b : Bits n) : Bits n := Function.update b k (!b k)

theorem flip_twice (k : Fin n) (b : Bits n) : flipAt k (flipAt k b) = b := by
  simp [flipAt]

theorem flip_other {i k : Fin n} (hik : i ≠ k) (b : Bits n) : flipAt k b i = b i :=
  Function.update_of_ne hik _ _

theorem flip_same (k : Fin n) (b : Bits n) : flipAt k b k = (!b k) :=
  Function.update_self _ _ _

theorem flip_comm {j k : Fin n} (hjk : j ≠ k) (b : Bits n) :
    flipAt k (flipAt j b) = flipAt j (flipAt k b) := by
  unfold flipAt
  rw [Function.update_of_ne hjk.symm, Function.update_of_ne hjk, Function.update_comm hjk]

def flipPerm (k : Fin n) : Equiv.Perm (Bits n) where
  toFun := flipAt k
  invFun := flipAt k
  left_inv := flip_twice k
  right_inv := flip_twice k

def controlled (i k : Fin n) (b : Bits n) : Bits n :=
  if b i then flipAt k b else b

theorem controlled_twice (i k : Fin n) (hik : i ≠ k) (b : Bits n) :
    controlled i k (controlled i k b) = b := by
  cases h : b i <;> simp [controlled, h, flip_other hik, flip_twice]

def controlPerm (i k : Fin n) (hik : i ≠ k) : Equiv.Perm (Bits n) where
  toFun := controlled i k
  invFun := controlled i k
  left_inv := controlled_twice i k hik
  right_inv := controlled_twice i k hik

theorem split_flip (e : Layout n m a) (k : Fin m) (b : Bits n) :
    splitBits e (flipAt (e (.inl k)) b) =
      ⟨(splitBits e b).1, flipAt k (splitBits e b).2⟩ := by
  unfold flipAt
  rw [split_update, splitBits_active]

/-- Single-qubit NOT at any address. -/
theorem x_gate (k : Fin n) :
    ∃ c : Circuit n, c.length ≤ 1 ∧
      ∀ b : Bits n, run c (basis b) = basis (Function.update b k (!b k)) := by
  let w : Fin 1 ↪ Fin n := ⟨fun _ => k, fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨a,e,h⟩ := layout_exists w
  have he : e (.inl 0) = k := h 0
  let G : Gate n := ⟨1,Or.inl rfl,a,e,perm (flipPerm 0)⟩
  refine ⟨[G],by simp,?_⟩
  intro b
  have ht := split_flip e 0 b
  rw [he] at ht
  exact extend_perm e (flipPerm 0) b (flipAt k b) ht

theorem layout_pair (i k : Fin n) (hik : i ≠ k) :
    ∃ (a : ℕ) (e : Layout n 2 a), e (.inl 0) = i ∧ e (.inl 1) = k := by
  let w : Fin 2 → Fin n := fun j => if j = 0 then i else k
  have hinj : Function.Injective w := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [w, hik, hik.symm]
  obtain ⟨a,e,h⟩ := layout_exists (⟨w,hinj⟩ : Fin 2 ↪ Fin n)
  exact ⟨a,e,h 0,h 1⟩

def cx : Equiv.Perm (Bits 2) := controlPerm 0 1 (by decide)

theorem lift_control (e : Layout n 2 a) (i k : Fin n)
    (hi : e (.inl 0) = i) (hk : e (.inl 1) = k) (b : Bits n) :
    extend e (perm cx) (basis b) = basis (controlled i k b) := by
  apply extend_perm
  change splitBits e (controlled i k b) =
    ⟨(splitBits e b).1, controlled 0 1 (splitBits e b).2⟩
  rw [controlled, controlled, splitBits_active, hi, ← hk]
  split
  · exact split_flip e 1 b
  · rfl

theorem control_gate (i k : Fin n) (hik : i ≠ k) :
    ∃ g : Gate n, ∀ b : Bits n,
      g.act (basis b) = if b i then basis (flipAt k b) else basis b := by
  obtain ⟨a,e,hi,hk⟩ := layout_pair i k hik
  refine ⟨⟨2, Or.inr rfl, a, e, perm cx⟩,?_⟩
  intro b
  change extend e (perm cx) (basis b) = _
  simpa only [controlled, apply_ite basis] using lift_control e i k hi hk b

/-- A single two-qubit controlled NOT with arbitrary distinct addresses. -/
theorem cnot (i k : Fin n) (hik : i ≠ k) :
    ∃ c : Circuit n, c.length ≤ 1 ∧
      ∀ b : Bits n, run c (basis b) = basis (Function.update b k (b k ^^ b i)) := by
  obtain ⟨g,hg⟩ := control_gate i k hik
  refine ⟨[g],by simp,?_⟩
  intro b
  change g.act (basis b) = _
  rw [hg]
  cases h : b i <;> simp [flipAt]

/-- One gate implements a controlled square root and one implements its
inverse. The qubit count does not depend on which two wires were chosen. -/
theorem controlled_roots (i k : Fin n) (hik : i ≠ k) :
    ∃ f r : Gate n,
      (∀ b : Bits n, f.act (basis b) =
        if b i then α • basis b + β • basis (flipAt k b) else basis b) ∧
      (∀ b : Bits n, r.act (basis b) =
        if b i then β • basis b + α • basis (flipAt k b) else basis b) := by
  obtain ⟨a,e,hi,hk⟩ := layout_pair i k hik
  have hp (x : Space 2) : perm cx (perm cx x) = x := by
    apply PiLp.ext
    intro z
    change x (controlled 0 1 (controlled 0 1 z)) = x z
    rw [controlled_twice 0 1 (by decide)]
  obtain ⟨V,hV,_⟩ := square_root (perm cx) hp
  let W := V.trans (perm cx)
  have hW (x : Space 2) : W x = β • x + α • perm cx x := by
    rw [show W x = perm cx (V x) from rfl, hV, map_add, map_smul, map_smul, hp, add_comm]
  have hext (x : Space n) : extend e W x = β • x + α • extend e (perm cx) x := by
    apply (split e).injective
    apply PiLp.ext
    intro r
    rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      extend_block, extend_block, hW]
  refine ⟨⟨2,Or.inr rfl,a,e,V⟩, ⟨2,Or.inr rfl,a,e,W⟩,?_,?_⟩
  · intro b
    change extend e V (basis b) = _
    rw [extend_root e V (perm cx) hV, lift_control e i k hi hk, controlled]
    split
    · rfl
    · rw [← add_smul, coeff_add, one_smul]
  · intro b
    change extend e W (basis b) = _
    rw [hext, lift_control e i k hi hk, controlled]
    split
    · rfl
    · rw [← add_smul, add_comm β, coeff_add, one_smul]

theorem cancel_forward (x y : Space n) :
    α • (β • x + α • y) + β • (β • y + α • x) = x := by
  rw [add_comm (β • x), add_comm (β • y)]
  exact twice y x

theorem cancel_backward (x y : Space n) :
    β • (α • x + β • y) + α • (α • y + β • x) = x := by
  rw [add_comm]
  exact twice y x

/-- The five elementary gates, in temporal order, are controlled-V from j,
CNOT from i to j, controlled-V† from j, the same CNOT, and controlled-V
from i. Both controls are returned in their original computational states. -/
theorem toffoli (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ c : Circuit n, c.length ≤ 5 ∧ ∀ b : Bits n,
      run c (basis b) = basis (Function.update b k (b k ^^ (b i && b j))) := by
  obtain ⟨f,r,hf,hr⟩ := controlled_roots j k hjk
  obtain ⟨t,_,ht,_⟩ := controlled_roots i k hik
  obtain ⟨g,hg⟩ := control_gate i j hij
  refine ⟨[f,g,r,g,t],by simp,?_⟩
  intro b
  simp only [run, LinearIsometryEquiv.trans_apply]
  cases hi : b i <;> cases hj : b j <;>
    simp [-smul_add, hf, hr, ht, hg, hi, hj, flip_other hij, flip_other hik, flip_other hjk,
      flip_same, flip_twice, flip_comm hjk, cancel_forward, cancel_backward, twice]
  rfl

end FourierSchur.Toffoli

end
end

-- Control
section

/-!
# Lemma A.3. Exact controlled gates on arbitrary physical wires

Two active wires suffice for each step. A controlled two-qubit unitary is
diagonalized on the two data wires. The four selective phases each use three
diagonal two-qubit gates and two controlled flips. No phase is discarded.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Control
open FourierSchur.Model

variable {n k a d b : ℕ}

/-- Reassemble a bit string from spectator and active bits. -/
def pack (e : Layout n k a) (t : Bits a) (x : Bits k) : Bits n :=
  (splitBits e).symm ⟨t,x⟩

theorem pack_left (e : Layout n k a) (t : Bits a) (x : Bits k) (i : Fin k) :
    pack e t x (e (.inl i)) = x i := by
  rw [← splitBits_active e (pack _ _ _) i, pack, Equiv.apply_symm_apply]

theorem pack_right (e : Layout n k a) (t : Bits a) (x : Bits k) (j : Fin a) :
    pack e t x (e (.inr j)) = t j := by
  rw [← splitBits_inactive e (pack _ _ _) j, pack, Equiv.apply_symm_apply]

theorem split_pack (e : Layout n k a) (ψ : Space n) (t : Bits a) (x : Bits k) :
    split e ψ t x = ψ (pack e t x) := by
  rfl

/-- Compose wire selections. The spectators of the inner selection come first. -/
def nest (e : Layout n k a) (f : Layout k d b) : Layout n d (b+a) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm).trans
    ((Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumCongr f (Equiv.refl _)).trans e))

def flat (k a : ℕ) : Layout (k+a) k a := finSumFinEquiv

theorem pack_nest (e : Layout n k a) (f : Layout k d b)
    (t : Bits a) (u : Bits b) (x : Bits d) :
    pack (nest e f) (pack (flat b a) t u) x = pack e t (pack f u x) := by
  funext i
  obtain ⟨v,rfl⟩ := e.surjective i
  cases v with
  | inl i =>
    rw [pack_left e]
    obtain ⟨w,rfl⟩ := f.surjective i
    cases w with
    | inl j =>
      rw [pack_left f]
      exact pack_left (nest e f) _ x j
    | inr j =>
      rw [pack_right f]
      have h : e (.inl (f (.inr j))) =
          nest e f (.inr (flat b a (.inl j))) := by
        simp [nest,flat]
      rw [h, pack_right, pack_left]
  | inr j =>
    rw [pack_right e]
    have h : e (.inr j) = nest e f (.inr (flat b a (.inr j))) := by
      simp [nest,flat]
    rw [h, pack_right, pack_right]

theorem split_nest (e : Layout n k a) (f : Layout k d b)
    (ψ : Space n) (t : Bits a) (u : Bits b) :
    split (nest e f) ψ (pack (flat b a) t u) = split f (split e ψ t) u := by
  apply PiLp.ext
  intro x
  rw [split_pack,pack_nest,split_pack,split_pack]

theorem nested_action (e : Layout n k a) (f : Layout k d b) (U : UnitaryOn d)
    (ψ : Space n) (t : Bits a) :
    split e (extend (nest e f) U ψ) t = extend f U (split e ψ t) := by
  apply (split f).injective
  apply PiLp.ext
  intro u
  rw [← split_nest, extend_block, extend_block, split_nest]

def placeGate (e : Layout n k a) (g : Gate k) : Gate n :=
  ⟨g.active, g.arity, g.inactive+a, nest e g.wires, g.U⟩

def place (e : Layout n k a) (c : Circuit k) : Circuit n := c.map (placeGate e)

theorem place_length (e : Layout n k a) (c : Circuit k) :
    (place e c).length = c.length := by
  exact List.length_map _

theorem place_run (e : Layout n k a) (c : Circuit k) (ψ : Space n) (t : Bits a) :
    split e (run (place e c) ψ) t = run c (split e ψ t) := by
  induction c generalizing ψ with
  | nil => rfl
  | cons g c ih =>
    change split e (run (place e c) ((placeGate e g).act ψ)) t =
      run c (g.act (split e ψ t))
    rw [ih]
    exact congrArg (run c) (nested_action e g.wires g.U ψ t)

theorem run_place (e : Layout n k a) (c : Circuit k) :
    run (place e c) = extend e (run c) := by
  apply LinearIsometryEquiv.ext
  intro ψ
  apply (split e).injective
  apply PiLp.ext
  intro t
  rw [place_run, extend_block]

/-- Promote a group of spectators to active wires. -/
def promote (e : Layout n k a) (s : Layout a d b) : Layout n (k+d) b :=
  (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) s).trans e))

theorem pack_promote (e : Layout n k a) (s : Layout a d b)
    (u : Bits b) (v : Bits d) (x : Bits k) :
    pack (promote e s) u (pack (flat k d) v x) = pack e (pack s u v) x := by
  funext i
  obtain ⟨t,rfl⟩ := e.surjective i
  cases t with
  | inl i =>
    rw [pack_left e]
    have h : e (.inl i) = promote e s (.inl (flat k d (.inl i))) := by
      simp [promote,flat]
    rw [h, pack_left,pack_left]
  | inr j =>
    rw [pack_right e]
    obtain ⟨w,rfl⟩ := s.surjective j
    cases w with
    | inl i =>
      rw [pack_left s]
      have h : e (.inr (s (.inl i))) = promote e s (.inl (flat k d (.inr i))) := by
        simp [promote,flat]
      rw [h, pack_left,pack_right]
    | inr i =>
      rw [pack_right s]
      exact pack_right (promote e s) u _ i

theorem split_promote (e : Layout n k a) (s : Layout a d b)
    (ψ : Space n) (u : Bits b) (v : Bits d) :
    split (flat k d) (split (promote e s) ψ u) v = split e ψ (pack s u v) := by
  apply PiLp.ext
  intro x
  rw [split_pack, split_pack, pack_promote, split_pack]

/-- Run a circuit on a data register and a single selected control wire. -/
theorem promote_control (e : Layout n k a) (s : Layout a 1 b)
    (U : UnitaryOn k) (flag : Bool) (c : Circuit (k+1))
    (h : ∀ (ψ : Space (k+1)) (v : Bits 1),
      split (flat k 1) (run c ψ) v =
        if v 0 = flag then U (split (flat k 1) ψ v) else split (flat k 1) ψ v)
    (ψ : Space n) (t : Bits a) :
    split e (run (place (promote e s) c) ψ) t =
      if t (s (.inl 0)) = flag then U (split e ψ t) else split e ψ t := by
  obtain ⟨⟨u,v⟩, ht⟩ := (splitBits s).symm.surjective t
  change pack s u v = t at ht
  subst t
  rw [pack_left, ← split_promote, place_run, h, split_promote]

/-- One exact two-qubit primitive, as a singleton physical gate list. -/
def pairGate (e : Layout n 2 a) (V : UnitaryOn 2) : Circuit n :=
  [⟨2, Or.inr rfl, a, e, V⟩]

theorem pairGate_run (e : Layout n 2 a) (V : UnitaryOn 2) :
    run (pairGate e V) = extend e V := by
  rfl

theorem pairGate_length (e : Layout n 2 a) (V : UnitaryOn 2) :
    (pairGate e V).length = 1 := by
  rfl

/-- A single phase with its exact inverse. -/
def scalar (z : ℂ) (h : ‖z‖ = 1) : ℂ ≃ₗᵢ[ℂ] ℂ where
  toFun x := z * x
  invFun x := z⁻¹ * x
  map_add' _ _ := mul_add _ _ _
  map_smul' c x := mul_left_comm z c x
  left_inv x := inv_mul_cancel_left₀ (norm_ne_zero_iff.mp (h.symm ▸ one_ne_zero)) x
  right_inv x := mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (h.symm ▸ one_ne_zero)) x
  norm_map' x := by change ‖z * x‖ = ‖x‖; rw [norm_mul,h,one_mul]

/-- Both control senses are allowed because this gate only uses two wires. -/
def phase (r : ℂ) (hr : ‖r‖ = 1) (s t : Bool) : UnitaryOn 2 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun x : Bits 2 =>
    if x 1 = t ∧ x 0 = s then scalar r hr else .refl ℂ ℂ

theorem phase_apply (r : ℂ) (hr : ‖r‖ = 1) (s t : Bool) (ψ : Space 2) (x : Bits 2) :
    phase r hr s t ψ x =
    Primitives.controlled (Primitives.phaseEntry r s (x 0)) (decide (x 1 = t)) (ψ x) := by
  change (if x 1 = t ∧ x 0 = s then scalar r hr else LinearIsometryEquiv.refl ℂ ℂ) (ψ x) = _
  by_cases h : x 1 = t <;> by_cases h' : x 0 = s <;>
    simp [Primitives.controlled, Primitives.phaseEntry, h, h', scalar]

theorem phase_gate (e : Layout n 2 a) (r : ℂ) (hr : ‖r‖ = 1) (s t : Bool)
    (ψ : Space n) (x : Bits n) :
    run (pairGate e (phase r hr s t)) ψ x =
    Primitives.controlled (Primitives.phaseEntry r s (x (e (.inl 0))))
      (decide (x (e (.inl 1)) = t)) (ψ x) := by
  rw [pairGate_run, extend_apply, phase_apply, split_apply, splitBits_active, splitBits_active]
  simp

/-- Toggle the high bit precisely on the requested control sector. -/
def toggle (flag : Bool) (x : Bits 2) : Bits 2 :=
  ![x 0, x 1 ^^ decide (x 0 = flag)]

theorem toggle_twice (flag : Bool) (x : Bits 2) : toggle flag (toggle flag x) = x := by
  funext i
  fin_cases i
  · rfl
  · change ((x 1 ^^ decide (x 0 = flag)) ^^ decide (x 0 = flag)) = x 1
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

def toggleU (flag : Bool) : UnitaryOn 2 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (⟨toggle flag, toggle flag, toggle_twice flag, toggle_twice flag⟩ : Equiv.Perm (Bits 2))

def lc : Layout 3 2 1 := (flat 2 1).trans (Equiv.swap 1 2)
def ch : Layout 3 2 1 := (flat 2 1).trans (Equiv.swap 0 2)

def triple (l h c : Bool) : Bits 3 := ![l,h,c]

theorem toggle_gate (flag : Bool) (ψ : Space 3) (l h c : Bool) :
    run (pairGate ch (toggleU flag)) ψ (triple l h c) =
      ψ (triple l (h ^^ decide (c = flag)) c) := by
  rw [pairGate_run, extend_apply]
  change ψ (overwrite ch (triple l h c) (toggle flag (splitBits ch (triple l h c)).2)) = _
  refine congrArg (fun y : Bits 3 => ψ y) ?_
  funext i
  fin_cases i
  · exact overwrite_inactive ch _ _ 0
  · exact overwrite_active ch _ _ 1
  · exact overwrite_active ch _ _ 0

/-- A pair of toggles computes and erases the parity of the two controls. -/
def selective (r : ℂ) (hr : ‖r‖ = 1) (j : Fin 4) (flag : Bool) : Circuit 3 :=
  let lo := Primitives.tagLo j
  let hi := Primitives.tagHi j
  pairGate (flat 2 1) (phase r hr lo hi) ++
    pairGate ch (toggleU flag) ++
    pairGate (flat 2 1) (phase r⁻¹ (by rw [norm_inv,hr,inv_one]) lo hi) ++
    pairGate ch (toggleU flag) ++
    pairGate lc (phase r hr lo flag)

theorem selective_length (r : ℂ) (hr : ‖r‖ = 1) (j : Fin 4) (flag : Bool) :
    (selective r hr j flag).length = 5 := by
  simp [selective,pairGate_length]

theorem eq_toggle (h t b : Bool) : decide ((h ^^ b) = t) = (decide (h = t) ^^ b) := by
  cases h <;> cases t <;> cases b <;> rfl

def address (i : Fin 4) : Bits 2 := ![Primitives.tagLo i,Primitives.tagHi i]

theorem address_injective : Function.Injective address := by
  intro i j h
  exact (Primitives.tags_exact i j).mp ⟨congrFun h 1,congrFun h 0⟩

theorem card_two : Fintype.card (Bits 2) = 4 := by
  simp [Bits]

def addressEquiv : Fin 4 ≃ Bits 2 := Equiv.ofBijective address
  ((Fintype.bijective_iff_injective_and_card address).mpr
    ⟨address_injective, by rw [Fintype.card_fin,card_two]⟩)

theorem selective_apply (r : ℂ) (hr : ‖r‖ = 1) (j : Fin 4) (flag : Bool)
    (ψ : Space 3) (i : Fin 4) (c : Bool) :
    let x := triple (Primitives.tagLo i) (Primitives.tagHi i) c
    run (selective r hr j flag) ψ x =
      Primitives.selectPhase r j (decide (c = flag)) i (ψ x) := by
  dsimp only [selective]
  rw [run_append, phase_gate, run_append, toggle_gate, run_append, phase_gate,
      run_append, toggle_gate, phase_gate]
  let l := Primitives.tagLo i
  let h := Primitives.tagHi i
  let b := decide (c = flag)
  let t := Primitives.tagHi j
  let v := Primitives.phaseEntry r (Primitives.tagLo j) l
  let w := Primitives.phaseEntry r⁻¹ (Primitives.tagLo j) l
  change Primitives.controlled v b
    (Primitives.controlled w (decide ((h ^^ b) = t))
      (Primitives.controlled v (decide (((h ^^ b) ^^ b) = t))
        (ψ (triple l ((h ^^ b) ^^ b) c)))) = _
  rw [eq_toggle h t b, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  rfl

def diagonalCircuit (r : Fin 4 → ℂ) (hr : ∀ i, ‖r i‖ = 1) (flag : Bool) : Circuit 3 :=
  selective (r 0) (hr 0) 0 flag ++ selective (r 1) (hr 1) 1 flag ++
    selective (r 2) (hr 2) 2 flag ++ selective (r 3) (hr 3) 3 flag

theorem diagonal_length (r : Fin 4 → ℂ) (hr : ∀ i, ‖r i‖ = 1) (flag : Bool) :
    (diagonalCircuit r hr flag).length = 20 := by
  simp [diagonalCircuit,selective_length]

theorem split_address (ψ : Space 3) (i : Fin 4) (v : Bits 1) :
    split (flat 2 1) ψ v (address i) =
      ψ (triple (Primitives.tagLo i) (Primitives.tagHi i) (v 0)) := by
  rw [split_pack]
  refine congrArg (fun y : Bits 3 => ψ y) ?_
  funext j
  fin_cases j
  · exact pack_left (flat 2 1) v (address i) 0
  · exact pack_left (flat 2 1) v (address i) 1
  · exact pack_right (flat 2 1) v (address i) 0

theorem diagonal_apply (r : Fin 4 → ℂ) (hr : ∀ i, ‖r i‖ = 1) (flag : Bool)
    (ψ : Space 3) (v : Bits 1) (i : Fin 4) :
    split (flat 2 1) (run (diagonalCircuit r hr flag) ψ) v (address i) =
      Primitives.phaseCircuit r (decide (v 0 = flag)) i (split (flat 2 1) ψ v (address i)) := by
  rw [split_address,split_address]
  unfold diagonalCircuit
  rw [run_append,selective_apply,run_append,selective_apply,run_append,selective_apply,selective_apply]
  rfl

/-- Binary encoding of a four-dimensional orthonormal basis. -/
def basisGate (B : OrthonormalBasis (Fin 4) ℂ (Space 2)) : UnitaryOn 2 :=
  B.repr.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ addressEquiv)

theorem basisGate_apply (B : OrthonormalBasis (Fin 4) ℂ (Space 2)) (x : Space 2) (i : Fin 4) :
    basisGate B x (address i) = B.repr x i := by
  change B.repr x (addressEquiv.symm (addressEquiv i)) = _
  rw [Equiv.symm_apply_apply]

def compileTwo (B : OrthonormalBasis (Fin 4) ℂ (Space 2))
    (r : Fin 4 → ℂ) (hr : ∀ i, ‖r i‖ = 1) (flag : Bool) : Circuit 3 :=
  pairGate (flat 2 1) (basisGate B) ++ diagonalCircuit r hr flag ++
    pairGate (flat 2 1) (basisGate B).symm

theorem compileTwo_length (B : OrthonormalBasis (Fin 4) ℂ (Space 2))
    (r : Fin 4 → ℂ) (hr : ∀ i, ‖r i‖ = 1) (flag : Bool) :
    (compileTwo B r hr flag).length = 22 := by
  simp [compileTwo,pairGate_length,diagonal_length]

theorem compileTwo_action (B : OrthonormalBasis (Fin 4) ℂ (Space 2))
    (r : Fin 4 → ℂ) (hr : ∀ i, ‖r i‖ = 1) (flag : Bool) (ψ : Space 3) (v : Bits 1) :
    split (flat 2 1) (run (compileTwo B r hr flag) ψ) v =
      B.repr.symm (WithLp.toLp 2 (fun i => Primitives.phaseCircuit r (decide (v 0 = flag))
        i (B.repr (split (flat 2 1) ψ v) i))) := by
  rw [compileTwo,run_append,pairGate_run,extend_block,run_append,pairGate_run]
  apply (basisGate B).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply PiLp.ext
  intro x
  obtain ⟨i, hi⟩ := addressEquiv.surjective x
  change address i = x at hi
  subst x
  rw [diagonal_apply,extend_block,basisGate_apply,basisGate_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- A.3 for an arbitrary two-qubit unitary, including its overall phase. -/
theorem controlled_two (U : UnitaryOn 2) (flag : Bool) :
    ∃ c : Circuit 3, c.length = 22 ∧
      ∀ (ψ : Space 3) (v : Bits 1),
        split (flat 2 1) (run c ψ) v =
          if v 0 = flag then U (split (flat 2 1) ψ v) else split (flat 2 1) ψ v := by
  have hdim : Module.finrank ℂ (Space 2) = 4 := by
    rw [finrank_euclideanSpace,card_two]
  obtain ⟨B,r,hr,h⟩ := Primitives.controlled_two_qubit U hdim
  refine ⟨compileTwo B r hr flag,compileTwo_length ..,?_⟩
  intro ψ v
  rw [compileTwo_action,h]
  simp [Primitives.controlled]

theorem controlled_local (U : UnitaryOn k) (hk : k = 1 ∨ k = 2) (flag : Bool) :
    ∃ c : Circuit (k+1), c.length ≤ 22 ∧
      ∀ (ψ : Space (k+1)) (v : Bits 1),
        split (flat k 1) (run c ψ) v =
          if v 0 = flag then U (split (flat k 1) ψ v) else split (flat k 1) ψ v := by
  rcases hk with rfl | rfl
  · obtain ⟨c,hc,h⟩ := Model.controlled_one U flag
    exact ⟨c,by omega,h⟩
  · obtain ⟨c,hc,h⟩ := controlled_two U flag
    exact ⟨c,hc.le,h⟩

/-- Append a control on one designated spectator wire. -/
theorem controlled_at (e : Layout n k a) (s : Layout a 1 b)
    (U : UnitaryOn k) (hk : k = 1 ∨ k = 2) (flag : Bool) :
    ∃ c : Circuit n, c.length ≤ 22 ∧
      ∀ (ψ : Space n) (t : Bits a),
        split e (run c ψ) t =
          if t (s (.inl 0)) = flag then U (split e ψ t) else split e ψ t := by
  obtain ⟨c,hc,h⟩ := controlled_local U hk flag
  exact ⟨place (promote e s) c,by rw [place_length]; exact hc,promote_control e s U flag c h⟩

def last (a : ℕ) : Layout (a+1) 1 a := (Equiv.sumComm _ _).trans (flat a 1)

/-- Lemma A.3 as a native Model.Gate program transformation. -/
theorem controlled_gate (g : Gate n) (flag : Bool) :
    ∃ c : Circuit (n+1), c.length ≤ 22 ∧
      ∀ (ψ : Space (n+1)) (v : Bits 1),
        split (flat n 1) (run c ψ) v =
          if v 0 = flag then g.act (split (flat n 1) ψ v) else split (flat n 1) ψ v := by
  obtain ⟨c,hc,h⟩ := controlled_at (nest (flat n 1) g.wires) (last g.inactive) g.U g.arity flag
  refine ⟨c,hc,?_⟩
  intro ψ v
  apply (split g.wires).injective
  apply PiLp.ext
  intro u
  rw [← split_nest, h]
  change (if pack (flat g.inactive 1) v u (flat g.inactive 1 (.inr 0)) = flag
          then _ else _) = _
  rw [pack_right]
  split_ifs
  · rw [split_nest]
    exact (extend_block g.wires g.U _ u).symm
  · rw [split_nest]

/-- The same control bit can be shared across an entire gate list. -/
theorem controlled_circuit (c : Circuit n) (flag : Bool) :
    ∃ d : Circuit (n+1), d.length ≤ 22*c.length ∧
      ∀ (ψ : Space (n+1)) (v : Bits 1),
        split (flat n 1) (run d ψ) v =
          if v 0 = flag then run c (split (flat n 1) ψ v) else split (flat n 1) ψ v := by
  induction c with
  | nil =>
    refine ⟨[], le_rfl, ?_⟩
    intro ψ v
    split_ifs <;> rfl
  | cons g c ih =>
    obtain ⟨d,hd,h⟩ := ih
    obtain ⟨p,hp,h'⟩ := controlled_gate g flag
    refine ⟨p ++ d, ?_, ?_⟩
    · rw [List.length_append, List.length_cons]
      omega
    · intro ψ v
      rw [run_append, h, h']
      split_ifs <;> rfl

/-- Choose the i-th angle bit by a fixed wiring permutation. -/
def bitLayout {p : ℕ} (i : Fin p) : Layout p 1 (p-1) :=
  let h : 1 + (p-1) = p := by have := i.isLt; omega
  let f := (flat 1 (p-1)).trans (finCongr h)
  f.trans (Equiv.swap (f (.inl 0)) i)

theorem bitLayout_index {p : ℕ} (i : Fin p) : bitLayout i (.inl 0) = i := by
  simp [bitLayout]

/-- A single two-qubit unitary, acting on the data wire and angle wire i. -/
def digitGate {p : ℕ} (e : Layout n 1 p) (i : Fin p) (V : UnitaryOn 1) : Circuit n :=
  pairGate (promote e (bitLayout i)) (multiplex (flat 1 1)
    (fun t => if t 0 then V else LinearIsometryEquiv.refl ℂ (Space 1)))

theorem digitGate_run {p : ℕ} (e : Layout n 1 p) (i : Fin p) (V : UnitaryOn 1)
    (ψ : Space n) (t : Bits p) :
    split e (run (digitGate e i V) ψ) t =
      if t i then V (split e ψ t) else split e ψ t := by
  let f := bitLayout i
  obtain ⟨⟨u,v⟩,ht⟩ := (splitBits f).symm.surjective t
  change pack f u v = t at ht
  subst t
  have hv : pack f u v i = v 0 := by
    have h' := pack_left f u v 0
    rw [show f (.inl 0) = i from bitLayout_index i] at h'
    exact h'
  rw [digitGate,pairGate_run,hv,← split_promote,extend_block,multiplex_block,split_promote]
  split_ifs <;> rfl

/-- The i-th bit contributes weight w i. Negative weights, e.g. a sign bit
in two's-complement notation, cost the same as positive weights. -/
def angle {p : ℕ} (w : Fin p → ℝ) (t : Bits p) (is : List (Fin p)) : ℝ :=
  (is.map (fun i => if t i then w i else 0)).sum

def compileAngle {p : ℕ} (e : Layout n 1 p) (R : ℝ → UnitaryOn 1)
    (w : Fin p → ℝ) (is : List (Fin p)) : Circuit n :=
  is.flatMap (fun i => digitGate e i (R (w i)))

theorem compileAngle_length {p : ℕ} (e : Layout n 1 p) (R : ℝ → UnitaryOn 1)
    (w : Fin p → ℝ) (is : List (Fin p)) :
    (compileAngle e R w is).length = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change (digitGate e i (R (w i)) ++ compileAngle e R w is).length = _
    rw [List.length_append, ih, digitGate, pairGate_length, List.length_cons, Nat.add_comm]

theorem compileAngle_run {p : ℕ} (e : Layout n 1 p) (R : ℝ → UnitaryOn 1)
    (h₀ : ∀ x, R 0 x = x) (hadd : ∀ s t x, R (s+t) x = R s (R t x))
    (w : Fin p → ℝ) (is : List (Fin p)) (ψ : Space n) (t : Bits p) :
    split e (run (compileAngle e R w is) ψ) t =
      R (angle w t is) (split e ψ t) := by
  induction is generalizing ψ with
  | nil =>
    change split e ψ t = R 0 (split e ψ t)
    rw [h₀]
  | cons i is ih =>
    change split e (run (digitGate e i (R (w i)) ++ compileAngle e R w is) ψ) t = _
    rw [run_append,ih,digitGate_run]
    have ha : angle w t (i :: is) = angle w t is + (if t i then w i else 0) := by
      simp only [angle,List.map_cons,List.sum_cons,add_comm]
    rw [ha,hadd]
    split_ifs <;> simp [h₀]

/-- A.3 for an angle register, with exactly one fixed-angle controlled
rotation per bit, also on entangled input. -/
theorem angle_register {p : ℕ} (e : Layout n 1 p) (R : ℝ → UnitaryOn 1)
    (h₀ : ∀ x, R 0 x = x) (hadd : ∀ s t x, R (s+t) x = R s (R t x))
    (w : Fin p → ℝ) :
    ∃ c : Circuit n, c.length = p ∧
      ∀ (ψ : Space n) (t : Bits p), split e (run c ψ) t =
        R (∑ i, if t i then w i else 0) (split e ψ t) := by
  refine ⟨compileAngle e R w (List.finRange p), ?_, ?_⟩
  · rw [compileAngle_length,List.length_finRange]
  · intro ψ t
    rw [compileAngle_run e R h₀ hadd]
    have h : angle w t (List.finRange p) = ∑ i, if t i then w i else 0 := by
      exact (Fin.sum_univ_def _).symm
    rw [h]

/-- A diagonal one-parameter group with real frequencies. -/
def wave (f : Bits 1 → ℝ) (θ : ℝ) : UnitaryOn 1 :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun x : Bits 1 =>
    scalar (Complex.exp (((f x * θ : ℝ) : ℂ) * Complex.I)) (by
      rw [Complex.norm_exp]
      simp))

theorem wave_apply (f : Bits 1 → ℝ) (θ : ℝ) (ψ : Space 1) (x : Bits 1) :
    wave f θ ψ x = Complex.exp (((f x * θ : ℝ) : ℂ) * Complex.I) * ψ x := by rfl

theorem wave_zero (f : Bits 1 → ℝ) (ψ : Space 1) : wave f 0 ψ = ψ := by
  apply PiLp.ext
  intro x
  simp [wave_apply]

theorem wave_add (f : Bits 1 → ℝ) (s t : ℝ) (ψ : Space 1) :
    wave f (s+t) ψ = wave f s (wave f t ψ) := by
  apply PiLp.ext
  intro x
  rw [wave_apply,wave_apply,wave_apply,mul_add,Complex.ofReal_add,add_mul,
    Complex.exp_add,mul_assoc]

/-- The eigenbasis can be chosen freely. Frequencies ±1/2 specify a spin
rotation, and (0,1) specifies the phase gate with its scalar phase intact. -/
def rotation (B : UnitaryOn 1) (f : Bits 1 → ℝ) (θ : ℝ) : UnitaryOn 1 :=
  B.trans ((wave f θ).trans B.symm)

theorem rotation_zero (B : UnitaryOn 1) (f : Bits 1 → ℝ) (ψ : Space 1) :
    rotation B f 0 ψ = ψ := by
  change B.symm (wave f 0 (B ψ)) = ψ
  rw [wave_zero, LinearIsometryEquiv.symm_apply_apply]

theorem rotation_add (B : UnitaryOn 1) (f : Bits 1 → ℝ) (s t : ℝ) (ψ : Space 1) :
    rotation B f (s+t) ψ = rotation B f s (rotation B f t ψ) := by
  simp only [rotation,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply,wave_add]

theorem fixed_angle_circuit {p : ℕ} (e : Layout n 1 p)
    (B : UnitaryOn 1) (f : Bits 1 → ℝ) (w : Fin p → ℝ) :
    ∃ c : Circuit n, c.length = p ∧ run c =
      multiplex e (fun t => rotation B f (∑ i, if t i then w i else 0)) := by
  obtain ⟨c,hc,h⟩ := angle_register e (rotation B f) (rotation_zero B f)
    (rotation_add B f) w
  refine ⟨c,hc,?_⟩
  apply LinearIsometryEquiv.ext
  intro ψ
  apply (split e).injective
  apply PiLp.ext
  intro t
  rw [h,multiplex_block]

/-- The physical operator equality includes every relative and global phase.
One may choose the zero or the one control. -/
theorem controlled_exact (g : Gate n) (flag : Bool) :
    ∃ c : Circuit (n+1), c.length ≤ 22 ∧ run c =
      multiplex (flat n 1) (fun t =>
        if t 0 = flag then g.act else LinearIsometryEquiv.refl ℂ (Space n)) := by
  obtain ⟨c,hc,h⟩ := controlled_gate g flag
  refine ⟨c,hc,?_⟩
  apply LinearIsometryEquiv.ext
  intro ψ
  apply (split (flat n 1)).injective
  apply PiLp.ext
  intro t
  rw [h, multiplex_block]
  split_ifs <;> rfl

end FourierSchur.Control

end
end

-- Flag Phase
section

/-!
# Embedding arbitrary local unitaries into special unitaries

For the initialized ancilla of A.6 the data undergo the prescribed
unitary, including its phase. On the other branch the adjoint exactly
cancels its contribution to the determinant.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FlagPhase
open Model Library

variable {n : ℕ}

def flipIndex : Bits 1 ≃ Bits 1 where
  toFun b i := !(b i)
  invFun b i := !(b i)
  left_inv b := by funext i; simp
  right_inv b := by funext i; simp

abbrev layout (n : ℕ) : Layout (n + 1) n 1 := finSumFinEquiv

def flip (n : ℕ) : UnitaryOn (n + 1) :=
  (split (layout n)).trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ (Space n) flipIndex).trans (split (layout n)).symm)

theorem flip_apply (x : Space (n + 1)) (r : Bits 1) :
    split (layout n) (flip n x) r = split (layout n) x (flipIndex r) := by
  simp only [flip, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem flip_twice (x : Space (n + 1)) : flip n (flip n x) = x := by
  apply (split (layout n)).injective
  apply PiLp.ext
  intro r
  rw [flip_apply, flip_apply]
  have hr : flipIndex (flipIndex r) = r := flipIndex.symm_apply_apply r
  rw [hr]

theorem flip_symm (n : ℕ) : (flip n).symm = flip n := by
  apply LinearIsometryEquiv.ext
  intro x
  apply (flip n).injective
  rw [LinearIsometryEquiv.apply_symm_apply, flip_twice]

def zeroBranch (U : UnitaryOn n) : UnitaryOn (n + 1) :=
  multiplex (layout n) (fun r => if r 0 then .refl ℂ _ else U)

theorem zeroBranch_apply (U : UnitaryOn n) (x : Space (n + 1)) (r : Bits 1) :
    split (layout n) (zeroBranch U x) r =
      if r 0 then split (layout n) x r else U (split (layout n) x r) := by
  rw [zeroBranch, multiplex_block]
  split_ifs <;> rfl

theorem zeroBranch_symm (U : UnitaryOn n) : zeroBranch U.symm = (zeroBranch U).symm := by
  apply LinearIsometryEquiv.ext
  intro x
  apply (zeroBranch U).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply (split (layout n)).injective
  apply PiLp.ext
  intro r
  rw [zeroBranch_apply, zeroBranch_apply]
  split_ifs <;> simp

def flagged (U : UnitaryOn n) : UnitaryOn (n + 1) :=
  ((flip n).symm.trans ((zeroBranch U.symm).trans (flip n))).trans (zeroBranch U)

theorem flagged_blocks (U : UnitaryOn n) (x : Space (n + 1)) (r : Bits 1) :
    split (layout n) (flagged U x) r =
      if r 0 then U.symm (split (layout n) x r) else U (split (layout n) x r) := by
  unfold flagged
  simp only [LinearIsometryEquiv.trans_apply, flip_symm, zeroBranch_apply, flip_apply]
  have hr : flipIndex (flipIndex r) = r := flipIndex.symm_apply_apply r
  rw [hr]
  cases he : r 0 <;> simp [flipIndex,he]

theorem commutator_det (V F : UnitaryOn n) :
    LinearMap.det ((F.symm.trans (V.symm.trans F)).trans V).toLinearEquiv.toLinearMap = 1 := by
  have hconj : LinearMap.det (F.symm.trans (V.symm.trans F)).toLinearEquiv.toLinearMap =
      LinearMap.det V.toLinearEquiv.symm.toLinearMap :=
    LinearMap.det_conj V.toLinearEquiv.symm.toLinearMap F.toLinearEquiv
  exact (LinearMap.det_comp V.toLinearEquiv.toLinearMap
    (F.symm.trans (V.symm.trans F)).toLinearEquiv.toLinearMap).trans
      (by rw [hconj]; exact LinearEquiv.det_mul_det_symm _)

theorem flagged_det (U : UnitaryOn n) :
    LinearMap.det (flagged U).toLinearEquiv.toLinearMap = 1 := by
  unfold flagged
  rw [zeroBranch_symm]
  exact commutator_det (zeroBranch U) (flip n)

theorem flagged_clean (U : UnitaryOn n) (x : Space n) :
    flagged U (clean n 1 x) = clean n 1 (U x) := by
  apply (split (layout n)).injective
  apply PiLp.ext
  intro r
  rw [flagged_blocks]
  unfold layout
  rw [clean_block, clean_block]
  by_cases h : r = (fun _ => false)
  · subst r
    simp
  · simp [h]

/-- Qualitative synthesis in any universal library, with one ancilla
and operator error including its return to zero. -/
theorem local_synthesis {G : Alphabet} (hG : Universal G) (hn : n = 1 ∨ n = 2)
    (U : UnitaryOn n) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Circuit (n+1), Allowed G C ∧
      Implements C (clean n 1) ((clean n 1).comp U.toLinearIsometry) ε := by
  obtain ⟨C,hC,h⟩ := hG (n+1) (by omega) (by omega) (flagged U) (flagged_det U) ε hε
  refine ⟨C,hC,?_⟩
  intro x hx
  have h' := h (clean n 1 x) (by rw [LinearIsometry.norm_map,hx])
  rw [flagged_clean] at h'
  exact h'

end FourierSchur.FlagPhase

end
end

-- Special Gates
section

/-! A.6. A local determinant is repeated once for every assignment
of the inactive wires, for any placement of the active wires. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SpecialGates
open Model

theorem det_extend {n k a : ℕ} (e : Layout n k a) (U : UnitaryOn k) :
    LinearMap.det (extend e U).toLinearEquiv.toLinearMap =
      (LinearMap.det U.toLinearEquiv.toLinearMap) ^ (2 ^ a : ℕ) := by
  let E := (split e).toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ (Bits a → Space k))
  let f := (extend e U).toLinearEquiv.toLinearMap
  have he : E.toLinearMap.comp (f.comp E.symm.toLinearMap) =
      LinearMap.pi (fun i : Bits a => U.toLinearEquiv.toLinearMap.comp (LinearMap.proj i)) := by
    apply LinearMap.ext
    intro x
    funext i
    change split e (extend e U (E.symm x)) i = U (x i)
    rw [extend_block]
    exact congrArg (fun y : Bits a → Space k => U (y i)) (E.apply_symm_apply x)
  change LinearMap.det f = _
  rw [← LinearMap.det_conj f E, he,
    LinearMap.det_pi (fun _ : Bits a => U.toLinearEquiv.toLinearMap)]
  simp [Bits]

theorem run_special {n : ℕ} {G : Library.Alphabet}
    (hs : ∀ k, ∀ U ∈ G k, LinearMap.det U.toLinearEquiv.toLinearMap = 1)
    {C : Circuit n} (h : Library.Allowed G C) :
    LinearMap.det (run C).toLinearEquiv.toLinearMap = 1 := by
  induction C with
  | nil => exact LinearMap.det_id
  | cons g C ih =>
    have hg := hs g.active g.U (h g (List.mem_cons_self ..))
    have hc := ih (fun x hx => h x (List.mem_cons_of_mem g hx))
    change LinearMap.det ((run C).toLinearEquiv.toLinearMap.comp
      (extend g.wires g.U).toLinearEquiv.toLinearMap) = 1
    rw [LinearMap.det_comp, hc, det_extend, hg, one_pow, one_mul]

end FourierSchur.SpecialGates

end
end

-- Twisted Library
section

/-! Rephasing preserves finite gate alphabets, adjoints, and physical universality. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistedLibrary
open Model PhaseTwist Library
open scoped Classical
variable {n : ℕ}

def changeBasis (z : Circle) (G : Alphabet) : Alphabet :=
  fun k => (G k).image (twist z)

theorem allowed_change (z : Circle) {G : Alphabet} {C : Circuit n} (h : Allowed G C) :
    Allowed (changeBasis z G) (C.map (onGate z)) := by
  intro g hg
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  exact Finset.mem_image.mpr ⟨u.U,h u hu,rfl⟩

theorem change_inv (z : Circle) (G : Alphabet) :
    changeBasis z⁻¹ (changeBasis z G) = G := by
  funext k
  simp [changeBasis, Finset.image_image, Function.comp_def, untwist]

theorem closed_change (z : Circle) {G : Alphabet} (h : Closed G) :
    Closed (changeBasis z G) := by
  intro k U hU
  obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
  refine Finset.mem_image.mpr ⟨V.symm, h k V hV, ?_⟩
  simp [twist, LinearIsometryEquiv.symm_trans]
  rfl

theorem universal_change (z : Circle) {G : Alphabet} (h : Universal G) :
    Universal (changeBasis z G) := by
  intro n hn hl U hU ε hε
  obtain ⟨C,hC,ha⟩ := h n hn hl (twist z⁻¹ U) ((det_twist z⁻¹ U).trans hU) ε hε
  refine ⟨_,allowed_change z hC, ?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := (diag z n).surjective x
  rw [LinearIsometryEquiv.norm_map] at hx
  have he : U (diag z n y) = diag z n (twist z⁻¹ U y) := by
    simp [twist, diag_inv]
  rw [onCircuit, he, ← map_sub, LinearIsometryEquiv.norm_map]
  exact ha y hx

theorem untwist_circuit (z : Circle) (C : Circuit n) :
    (C.map (onGate z⁻¹)).map (onGate z) = C := by
  have he : (onGate z (n := n)) ∘ onGate z⁻¹ = id := by
    funext g
    have hv : twist z (twist z⁻¹ g.U) = g.U := by simpa using untwist z⁻¹ g.U
    simp [onGate, hv]
  rw [List.map_map, he, List.map_id]

abbrev Symbol (G : Alphabet) (n : ℕ) :=
  Σ k : ℕ, Σ a : ℕ, Layout n k a × ↥(G k) × PLift (k = 1 ∨ k = 2)

def unpack (G : Alphabet) (s : Symbol G n) : Gate n :=
  ⟨s.1, s.2.2.2.2.down, s.2.1, s.2.2.1, s.2.2.2.1.val⟩

theorem words_countable (G : Alphabet) (n : ℕ) :
    {C : Circuit n | Allowed G C}.Countable := by
  apply (Set.countable_range (List.map (unpack (n := n) G))).mono
  intro C h
  change Allowed G C at h
  induction C with
  | nil => exact ⟨[],rfl⟩
  | cons g C ih =>
    obtain ⟨cs,rfl⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    let s : Symbol G n := ⟨g.active,g.inactive,g.wires,⟨g.U,h g List.mem_cons_self⟩,⟨g.arity⟩⟩
    exact ⟨s::cs,rfl⟩

end FourierSchur.TwistedLibrary

end
end

-- Flip
section

/-! # A one-gate X circuit and exact binary descriptions at all precisions -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Flip
open FourierSchur.Model FourierSchur.Model.Generation FourierSchur.Toffoli
open Computability

def bitFlip : UnitaryOn 1 := perm (flipPerm 0)

def gate : Gate 1 where
  active := 1
  arity := Or.inl rfl
  inactive := 0
  wires := Equiv.sumEmpty (Fin 1) (Fin 0)
  U := bitFlip

def circuit : Circuit 1 := [gate]

theorem circuit_length : circuit.length = 1 := rfl

theorem run_circuit : run circuit = bitFlip := by
  apply LinearIsometryEquiv.ext
  intro ψ
  change extend (Equiv.sumEmpty (Fin 1) (Fin 0)) bitFlip ψ = bitFlip ψ
  have h := extend_block (Equiv.sumEmpty (Fin 1) (Fin 0)) bitFlip ψ (fun _ => false)
  rw [whole_split, whole_split] at h
  exact h

theorem flip_basis (x : Bits 1) :
    bitFlip (basis x) = basis (fun i => !x i) := by
  rw [bitFlip, perm_basis]
  apply congrArg basis
  funext i
  rw [Subsingleton.elim i 0]
  exact flip_same 0 x

theorem flip_zero : bitFlip (basis (fun _ => false)) = basis (fun _ => true) :=
  flip_basis _

theorem flip_one : bitFlip (basis (fun _ => true)) = basis (fun _ => false) :=
  flip_basis _

theorem flip_entry (i j : Bits 1) : entry 1 bitFlip i j = if i = j then 0 else 1 := by
  change bitFlip (basis j) i = _
  rw [flip_basis, basis_at]
  by_cases he : i = j
  · subst i
    have hne : j ≠ fun k => !j k := by
      intro h
      have h' := congrFun h 0
      cases hj : j 0 <;> simp [hj] at h'
    simp [hne]
  · have hn : i = fun k => !j k := by
      funext k
      have hne : i k ≠ j k := by
        intro h
        exact he (funext (fun t => by rw [Subsingleton.elim t k]; exact h))
      cases hi : i k <;> cases hj : j k <;> simp_all
    exact (if_pos hn).trans (if_neg he).symm

/-- Real numerators are zero or 2^p and all imaginary numerators vanish. -/
def numerators (p : ℕ) : Numerators 1 :=
  fun i j => (if i = j then 0 else (2:ℤ)^p, 0)

theorem exact_description (p : ℕ) (i j : Bits 1) :
    ((numerators p i j).1 : ℂ) + ((numerators p i j).2 : ℂ)*Complex.I =
      entry 1 bitFlip i j * 2^p := by
  rw [flip_entry]
  by_cases h : i = j <;> simp [numerators, h]

theorem accurate (p : ℕ) : Accurate bitFlip (numerators p) p := by
  intro i j
  rw [flip_entry]
  by_cases h : i = j <;> simp [numerators, h, AccurateReal]

def description (p : ℕ) : Tape := Generation.record gate (numerators p)

theorem describes (p : ℕ) : Describes p gate (description p) := by
  exact ⟨numerators p, accurate p, rfl⟩

theorem circuit_description (p : ℕ) :
    List.Forall₂ (Describes p) circuit [description p] :=
  .cons (describes p) .nil

end FourierSchur.Flip

end
end

-- Record Unique
section

/-!
# Uniqueness of the physical operator specified by a generator

A tape contains no record count or record lengths. Each integer is
self-delimiting. After reading a gate's arity, the number and order
of addresses and dyadic numerators are fixed. At one precision the
entries are not unique. At all precisions the operator is unique.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RecordUnique
open Computability FourierSchur.Model FourierSchur.Model.Generation

variable {n k a b : ℕ}

/-- Prefix decoding of a comma-terminated bit string, including zero's empty string. -/
theorem bits_prefix (x y : List Bool) (s t : Tape)
    (h : x.map Γ'.bit ++ Γ'.comma :: s = y.map Γ'.bit ++ Γ'.comma :: t) :
    x = y ∧ s = t := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨rfl, (List.cons.inj h).2⟩
    | cons d ds => cases h
  | cons d ds ih =>
    cases y with
    | nil => cases h
    | cons e es =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Γ'.bit.injEq] at h
      obtain ⟨rfl,rfl⟩ := ih es h.2
      rw [h.1]
      exact ⟨rfl,rfl⟩

def PrefixUnique {V : Type} (code : V → Tape) : Prop :=
  ∀ x y s t, code x ++ s = code y ++ t → x = y ∧ s = t

theorem unsigned_prefix : PrefixUnique unsigned := by
  intro x y s t h
  simp only [unsigned, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨he,hs⟩ := bits_prefix _ _ _ _ h
  exact ⟨by simpa using congrArg decodeNat he, hs⟩

theorem signed_prefix : PrefixUnique signed := by
  intro x y s t h
  change (Γ'.bit (decide (x < 0)) :: unsigned x.natAbs) ++ s =
    (Γ'.bit (decide (y < 0)) :: unsigned y.natAbs) ++ t at h
  simp only [List.cons_append, List.cons.injEq, Γ'.bit.injEq] at h
  obtain ⟨he, hs⟩ := unsigned_prefix _ _ _ _ h.2
  have hsgn : x < 0 ↔ y < 0 := by simpa using h.1
  exact ⟨by omega, hs⟩

def pairCode (z : ℤ × ℤ) : Tape := signed z.1 ++ signed z.2

theorem pair_prefix : PrefixUnique pairCode := by
  intro x y s t h
  simp only [pairCode, List.append_assoc] at h
  obtain ⟨h₁,hr⟩ := signed_prefix _ _ _ _ h
  obtain ⟨h₂,ht⟩ := signed_prefix _ _ _ _ hr
  exact ⟨Prod.ext h₁ h₂, ht⟩

/-- Reading fields at a known list of positions recovers both the values
at all positions and the whole unconsumed suffix. -/
theorem flat_prefix {X V : Type} {code : V → Tape} (hc : PrefixUnique code)
    (l : List X) (f g : X → V) (s t : Tape)
    (h : l.flatMap (fun i => code (f i)) ++ s = l.flatMap (fun i => code (g i)) ++ t) :
    (∀ i ∈ l, f i = g i) ∧ s = t := by
  induction l with
  | nil => simpa using h
  | cons i l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at h
    obtain ⟨hi,hr⟩ := hc _ _ _ _ h
    obtain ⟨hl,ht⟩ := ih hr
    exact ⟨by simpa only [List.forall_mem_cons] using And.intro hi hl, ht⟩

def arrayCode {X V : Type} (l : List X) (code : V → Tape) (f : X → V) : Tape :=
  l.flatMap (fun i => code (f i))

theorem array_prefix {X V : Type} {code : V → Tape} (hc : PrefixUnique code)
    {l : List X} (hl : ∀ i, i ∈ l) : PrefixUnique (arrayCode l code) := by
  intro f g s t h
  obtain ⟨he,ht⟩ := flat_prefix hc l f g _ _ h
  exact ⟨funext (fun i => he i (hl i)), ht⟩

theorem matrix_prefix (k : ℕ) :
    PrefixUnique (arrayCode (bitOrder k) (arrayCode (bitOrder k) pairCode)) := by
  exact array_prefix (array_prefix pair_prefix mem_bitOrder) mem_bitOrder

def addresses (e : Layout n k a) : Fin k → ℕ := fun i => (e (.inl i)).val

theorem record_start (g : Gate n) (A : Numerators g.active) (s : Tape) :
    record g A ++ s = Γ'.bra :: (unsigned g.active ++
      (arrayCode (List.finRange g.active) unsigned (addresses g.wires) ++
       (arrayCode (bitOrder g.active) (arrayCode (bitOrder g.active) pairCode) A ++
        Γ'.ket :: s))) := by
  simp only [record, List.append_assoc, List.cons_append, List.nil_append]
  rfl

theorem record_arity (g h : Gate n) (A : Numerators g.active) (B : Numerators h.active)
    (s t : Tape) (he : record g A ++ s = record h B ++ t) : g.active = h.active := by
  rw [record_start, record_start] at he
  exact (unsigned_prefix _ _ _ _ (List.cons.inj he).2).1

theorem record_fields {hk hk' : k = 1 ∨ k = 2}
    {e : Layout n k a} {f : Layout n k b} {U V : UnitaryOn k}
    {A B : Numerators k} {s t : Tape}
    (he : record (⟨k,hk,a,e,U⟩ : Gate n) A ++ s =
      record (⟨k,hk',b,f,V⟩ : Gate n) B ++ t) :
    (∀ i, e (.inl i) = f (.inl i)) ∧ A = B ∧ s = t := by
  rw [record_start, record_start] at he
  have ht := (unsigned_prefix _ _ _ _ (List.cons.inj he).2).2
  obtain ⟨hw,hu⟩ := array_prefix unsigned_prefix List.mem_finRange _ _ _ _ ht
  obtain ⟨hA,hs⟩ := matrix_prefix k _ _ _ _ hu
  exact ⟨fun i => Fin.ext (congrFun hw i), hA, (List.cons.inj hs).2⟩

theorem record_suffix (g h : Gate n) (A : Numerators g.active) (B : Numerators h.active)
    (s t : Tape) (he : record g A ++ s = record h B ++ t) : s = t := by
  have ha := record_arity g h A B s t he
  rcases g with ⟨k,hk,a,e,U⟩
  rcases h with ⟨l,hl,b,f,V⟩
  change k = l at ha
  subst l
  exact (record_fields he).2.2

/-- Two real numbers with a common rounded numerator at every
precision coincide, even if rounding ties are resolved differently. -/
theorem accurate_unique (x y : ℝ)
    (h : ∀ p : ℕ, ∃ z, AccurateReal x z p ∧ AccurateReal y z p) : x = y := by
  by_contra hne
  have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt (2 / |x-y|) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨z,hx,hy⟩ := h p
  have h₁ := abs_sub_le (x * 2 ^ p) (z : ℝ) (y * 2 ^ p)
  rw [abs_sub_comm (z : ℝ), ← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ p)] at h₁
  have h₂ := (div_lt_iff₀ hd).mp hp
  unfold AccurateReal at hx hy
  linarith

theorem unitary_unique (U V : UnitaryOn k)
    (h : ∀ p : ℕ, ∃ A, Accurate U A p ∧ Accurate V A p) : U = V := by
  have he : ∀ i j, entry k U i j = entry k V i j := by
    intro i j
    apply Complex.ext
    · apply accurate_unique
      intro p
      obtain ⟨A,hU,hV⟩ := h p
      exact ⟨(A i j).1, (hU i j).1, (hV i j).1⟩
    · apply accurate_unique
      intro p
      obtain ⟨A,hU,hV⟩ := h p
      exact ⟨(A i j).2, (hU i j).2, (hV i j).2⟩
  have hm : U.toLinearEquiv.toLinearMap = V.toLinearEquiv.toLinearMap := by
    apply (EuclideanSpace.basisFun (Bits k) ℂ).toBasis.ext
    intro j
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    apply PiLp.ext
    exact fun i => he i j
  exact LinearIsometryEquiv.ext (fun ψ => LinearMap.congr_fun hm ψ)

/-- The inactive wire order is deliberately absent from a record. Equality
of gate actions needs no statement about those unencoded data. -/
theorem gate_unique (g h : Gate n)
    (he : ∀ p : ℕ, ∃ (A : Numerators g.active) (B : Numerators h.active) (s t : Tape),
      Accurate g.U A p ∧ Accurate h.U B p ∧ record g A ++ s = record h B ++ t) :
    g.act = h.act := by
  have ha : g.active = h.active := by
    obtain ⟨A,B,s,t,_,_,hr⟩ := he 0
    exact record_arity _ _ _ _ _ _ hr
  rcases g with ⟨k,hk,a,e,U⟩
  rcases h with ⟨l,hl,b,f,V⟩
  change k = l at ha
  subst l
  have hw : ∀ i, e (.inl i) = f (.inl i) := by
    obtain ⟨A,B,s,t,_,_,hr⟩ := he 0
    exact (record_fields hr).1
  have hu : U = V := by
    apply unitary_unique
    intro p
    obtain ⟨A,B,s,t,hA,hB,hr⟩ := he p
    have hAB := (record_fields hr).2.1
    exact ⟨A, hA, hAB.symm ▸ hB⟩
  change extend e U = extend f V
  rw [hu]
  exact extend_eq_of_active hw _

theorem split_description (p : ℕ) (g h : Gate n) (c d : Circuit n) (ts us : List Tape)
    (hc : List.Forall₂ (Describes p) (g :: c) ts)
    (hd : List.Forall₂ (Describes p) (h :: d) us) (he : ts.flatten = us.flatten) :
    ∃ (A : Numerators g.active) (B : Numerators h.active) (vs ws : List Tape),
      Accurate g.U A p ∧ Accurate h.U B p ∧
      List.Forall₂ (Describes p) c vs ∧ List.Forall₂ (Describes p) d ws ∧
      record g A ++ vs.flatten = record h B ++ ws.flatten := by
  obtain ⟨_,vs,⟨A,hA,rfl⟩,hc',rfl⟩ := List.forall₂_cons_left_iff.mp hc
  obtain ⟨_,ws,⟨B,hB,rfl⟩,hd',rfl⟩ := List.forall₂_cons_left_iff.mp hd
  exact ⟨A,B,vs,ws,hA,hB,hc',hd',he⟩

theorem nonempty_tape (p : ℕ) (g : Gate n) (c : Circuit n) (ts : List Tape)
    (hc : List.Forall₂ (Describes p) (g :: c) ts) : ts.flatten ≠ [] := by
  obtain ⟨_,vs,⟨A,_,rfl⟩,_,rfl⟩ := List.forall₂_cons_left_iff.mp hc
  rw [List.flatten_cons, record_start]
  exact List.cons_ne_nil _ _

/-- Uniqueness for the actual flattened output tape, with no external
information about the gate count or the boundaries of individual records. -/
theorem run_eq (c d : Circuit n)
    (h : ∀ p : ℕ, ∃ ts us : List Tape,
      List.Forall₂ (Describes p) c ts ∧ List.Forall₂ (Describes p) d us ∧
        ts.flatten = us.flatten) : run c = run d := by
  induction c generalizing d with
  | nil =>
    cases d with
    | nil => rfl
    | cons g gs =>
      obtain ⟨ts,us,hc,hd,he⟩ := h 0
      rw [List.forall₂_nil_left_iff.mp hc, List.flatten_nil] at he
      exact (nonempty_tape _ _ _ _ hd he.symm).elim
  | cons g gs ih =>
    cases d with
    | nil =>
      obtain ⟨ts,us,hc,hd,he⟩ := h 0
      rw [List.forall₂_nil_left_iff.mp hd, List.flatten_nil] at he
      exact (nonempty_tape _ _ _ _ hc he).elim
    | cons u us =>
      have hg : g.act = u.act := by
        apply gate_unique
        intro p
        obtain ⟨ts,ws,hc,hd,he⟩ := h p
        obtain ⟨A,B,vs,zs,hA,hB,_,_,hr⟩ := split_description _ _ _ _ _ _ _ hc hd he
        exact ⟨A,B,vs.flatten,zs.flatten,hA,hB,hr⟩
      have ht : run gs = run us := by
        apply ih
        intro p
        obtain ⟨ts,ws,hc,hd,he⟩ := h p
        obtain ⟨A,B,vs,zs,_,_,hv,hz,hr⟩ := split_description _ _ _ _ _ _ _ hc hd he
        exact ⟨vs,zs,hv,hz,record_suffix _ _ _ _ _ _ hr⟩
      rw [run, run, hg, ht]

end FourierSchur.RecordUnique

end
end

-- Commutator
section

/-! # A.6. A single commutator for each determinant-one unitary

In a spectral coordinate system the factors are a cyclic shift and a
diagonal operator with the running products of the eigenvalues. The last
coordinate uses the determinant hypothesis to close the cycle. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Commutator
open Model

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {m : ℕ}

theorem diagonal_det (U : E ≃ₗᵢ[ℂ] E) (b : OrthonormalBasis (Fin m) ℂ E)
    (z : Fin m → ℂ) (hb : ∀ x i, b.repr (U x) i = z i * b.repr x i) :
    LinearMap.det U.toLinearEquiv.toLinearMap = ∏ i, z i := by
  have h : LinearMap.toMatrix b.toBasis b.toBasis U.toLinearEquiv.toLinearMap =
      Matrix.diagonal z := by
    ext i j
    rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, Matrix.diagonal_apply]
    change b.repr (U (b j)) i = _
    rw [hb, b.repr_self]
    by_cases hi : i = j
    · subst j
      simp
    · simp [hi]
  rw [← LinearMap.det_toMatrix b.toBasis, h, Matrix.det_diagonal]

def running (z : Fin m → ℂ) (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, if h : j < m then z ⟨j,h⟩ else 1

theorem running_norm (z : Fin m → ℂ) (hz : ∀ i, ‖z i‖ = 1) (k : ℕ) :
    ‖running z k‖ = 1 := by
  rw [running, norm_prod]
  apply Finset.prod_eq_one
  intro j _
  split
  · apply hz
  · exact norm_one

theorem running_succ (z : Fin m → ℂ) (i : Fin m) :
    running z (i.val+1) = z i * running z i.val := by
  rw [running, Finset.prod_range_succ, dif_pos i.isLt, mul_comm]
  rfl

theorem running_rotate (z : Fin m → ℂ) (hdet : ∏ i, z i = 1) (i : Fin m) :
    running z (finRotate m i).val = z i * running z i.val := by
  rw [← running_succ]
  cases m with
  | zero => exact Fin.elim0 i
  | succ k =>
    by_cases h : i = Fin.last k
    · subst i
      rw [finRotate_last, Fin.val_zero, Fin.val_last]
      rw [Finset.prod_fin_eq_prod_range] at hdet
      exact (show running z 0 = 1 by simp [running]).trans hdet.symm
    · rw [coe_finRotate_of_ne_last h]

theorem spectral_commutator (U : E ≃ₗᵢ[ℂ] E) (b : OrthonormalBasis (Fin m) ℂ E)
    (z : Fin m → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (hb : ∀ x i, b.repr (U x) i = z i * b.repr x i) (hdet : ∏ i, z i = 1) :
    ∃ A B : E ≃ₗᵢ[ℂ] E, ∀ x : E, U x = A (B (A.symm (B.symm x))) := by
  let A := b.repr.trans ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (finRotate m).symm).trans b.repr.symm)
  let B := b.repr.trans ((LinearIsometryEquiv.piLpCongrRight 2
    (fun i : Fin m => Control.scalar (running z i.val)
      (running_norm z hz i.val))).trans b.repr.symm)
  have ha (x : E) (i : Fin m) : b.repr (A x) i = b.repr x (finRotate m i) := by
    simp only [A, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hd (x : E) (i : Fin m) : b.repr (B x) i = running z i.val * b.repr x i := by
    simp only [B, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
    rfl
  have h (x : E) : U (B (A x)) = A (B x) := by
    apply b.repr.injective
    apply PiLp.ext
    intro i
    rw [hb,hd,ha,ha,hd,running_rotate z hdet,mul_assoc]
  refine ⟨A,B,fun x => ?_⟩
  simpa only [LinearIsometryEquiv.apply_symm_apply] using h (A.symm (B.symm x))

/-- The factors are unitaries on the original number of wires. -/
theorem exists_commutator {n : ℕ} (U : Model.UnitaryOn n)
    (hU : LinearMap.det U.toLinearEquiv.toLinearMap = 1) :
    ∃ A B : Model.UnitaryOn n, ∀ x : Model.Space n, U x = A (B (A.symm (B.symm x))) := by
  obtain ⟨b,z,hz,hb⟩ := Primitives.unitary_coordinates U rfl
  exact spectral_commutator U b z hz hb ((diagonal_det U b z hb).symm.trans hU)

end FourierSchur.Commutator

end
end

-- Exact Three
section

/-!
# Three-qubit exact synthesis for Appendix A.6

Use controlled two-qubit gates to concentrate a vector on the all-zero
coordinate. To correct a column x to a target column y of the same norm,
concentrate x − y. A single selective phase then aligns those columns.
Conjugating the phase back fixes every already correct column.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.ExactThree
open FourierSchur.Model FourierSchur.Control

def zeroBits (n : ℕ) : Bits n := fun _ => false

def ket {n : ℕ} (i : Bits n) : Space n := EuclideanSpace.single i 1

theorem ket_norm {n : ℕ} (i : Bits n) : ‖ket i‖ = 1 := by
  simp [ket]

theorem ket_inner {n : ℕ} (i : Bits n) (ψ : Space n) :
    inner ℂ (ket i) ψ = ψ i := by
  rw [ket,EuclideanSpace.inner_single_left,map_one,one_mul]

theorem vector_unitary {n : ℕ} (x : Space n) :
    ∃ U : UnitaryOn n, ∀ i, i ≠ zeroBits n → U x i = 0 := by
  by_cases hx : x = 0
  · exact ⟨.refl ℂ _, fun i _ => by simp [hx]⟩
  let r : ℂ := (‖x‖ : ℝ)
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr h0
  let y := r⁻¹ • x
  have hy : ‖y‖ = 1 := by
    rw [show y = r⁻¹ • x from rfl,norm_smul,norm_inv]
    unfold r
    rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ h0]
  let s : Set (Bits n) := {zeroBits n}
  let v : Bits n → Space n := fun _ => y
  have ho : Orthonormal ℂ (s.domRestrict v) := by
    refine ⟨fun _ => hy, ?_⟩
    intro i j h
    exact (h (Subsingleton.elim _ _)).elim
  obtain ⟨B,hB⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    finrank_euclideanSpace
  have hB0 : B (zeroBits n) = y := hB _ (Set.mem_singleton _)
  have hyx : r • y = x := smul_inv_smul₀ hr x
  refine ⟨B.repr,?_⟩
  intro i hi
  rw [← hyx,map_smul,← hB0,B.repr_self]
  simp [hi]

def data : Layout 3 2 1 := flat 2 1
def flag : Layout 3 1 2 := last 2

def label (b : Bool) : Bits 1 := fun _ => b

theorem label_iff {v : Bits 1} {b : Bool} : v = label b ↔ v 0 = b := by
  constructor
  · intro h
    rw [h]
    rfl
  · intro h
    funext i
    rw [Subsingleton.elim i 0]
    exact h

theorem parallel_pair (U : Bits 1 → UnitaryOn 2) :
    ∃ c : Circuit 3, c.length = 44 ∧
      ∀ (ψ : Space 3) (v : Bits 1), split data (run c ψ) v = U v (split data ψ v) := by
  obtain ⟨c,hc,h⟩ := controlled_two (U (label false)) false
  obtain ⟨d,hd,h'⟩ := controlled_two (U (label true)) true
  refine ⟨c ++ d, by rw [List.length_append,hc,hd],?_⟩
  intro ψ v
  unfold data
  rw [run_append,h',h]
  cases hv : v 0
  · simp [label_iff.mpr hv]
  · simp [label_iff.mpr hv]

theorem pack_swap (u : Bits 2) (v : Bits 1) :
    pack flag u v = pack data v u := by
  funext i
  obtain ⟨j,rfl⟩ := data.surjective i
  cases j with
  | inl j =>
    rw [pack_left data]
    exact pack_right flag u v j
  | inr j =>
    rw [pack_right data]
    exact pack_left flag u v j

theorem split_swap (ψ : Space 3) (u : Bits 2) (v : Bits 1) :
    split flag ψ u v = split data ψ v u := by
  rw [split_pack,split_pack,pack_swap]

theorem pack_zero : pack flag (zeroBits 2) (zeroBits 1) = zeroBits 3 := by
  funext i
  obtain ⟨j,rfl⟩ := flag.surjective i
  cases j with
  | inl j => exact pack_left flag _ _ j
  | inr j => exact pack_right flag _ _ j

theorem concentrate (ψ : Space 3) :
    ∃ c : Circuit 3, c.length = 45 ∧
      ∀ i, i ≠ zeroBits 3 → run c ψ i = 0 := by
  choose U hU using fun v => vector_unitary (split data ψ v)
  obtain ⟨c,hc,h⟩ := parallel_pair U
  have off : ∀ u, u ≠ zeroBits 2 → split flag (run c ψ) u = 0 := by
    intro u hu
    apply PiLp.ext
    intro v
    rw [split_swap,h]
    exact hU v u hu
  obtain ⟨V,hV⟩ := vector_unitary (split flag (run c ψ) (zeroBits 2))
  let g : Gate 3 := ⟨1,.inl rfl,2,flag,V⟩
  refine ⟨c ++ [g],by rw [List.length_append,hc]; rfl,?_⟩
  intro i hi
  obtain ⟨⟨u,v⟩,huv⟩ := (splitBits flag).symm.surjective i
  change pack flag u v = i at huv
  subst i
  rw [run_append,← split_pack]
  change split flag (extend flag V (run c ψ)) u v = 0
  rw [extend_block]
  by_cases hu : u = zeroBits 2
  · subst u
    apply hV
    exact fun hv => hi (hv ▸ pack_zero)
  · rw [off u hu,map_zero]
    rfl

theorem packed_zero (v : Bits 1) (u : Bits 2) :
    pack data v u = zeroBits 3 ↔ v 0 = false ∧ u 1 = false ∧ u 0 = false := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · rw [← pack_right data v u 0,h]; rfl
    · rw [← pack_left data v u 1,h]; rfl
    · rw [← pack_left data v u 0,h]; rfl
  · rintro ⟨hv,h1,h0⟩
    have hu : u = zeroBits 2 := by
      funext i
      fin_cases i
      · exact h0
      · exact h1
    rw [hu,← pack_swap]
    exact (label_iff.mpr hv) ▸ pack_zero

theorem single_phase (r : ℂ) (hr : ‖r‖ = 1) :
    ∃ c : Circuit 3, c.length = 22 ∧
      ∀ (ψ : Space 3) (i : Bits 3),
        run c ψ i = if i = zeroBits 3 then r * ψ i else ψ i := by
  obtain ⟨c,hc,h⟩ := controlled_two (phase r hr false false) false
  refine ⟨c,hc,?_⟩
  intro ψ i
  obtain ⟨⟨v,u⟩,hi⟩ := (splitBits data).symm.surjective i
  change pack data v u = i at hi
  subst i
  simp only [packed_zero,← split_pack]
  unfold data
  rw [h]
  by_cases hv : v 0 = false
  · rw [if_pos hv,phase_apply]
    by_cases h1 : u 1 = false <;> by_cases h0 : u 0 = false <;>
      simp [Primitives.controlled,Primitives.phaseEntry,hv,h1,h0]
  · simp [hv]

theorem equal_coordinate_norm (x y : Space 3) (i : Bits 3)
    (he : ‖x‖ = ‖y‖) (h : ∀ j, j ≠ i → x j = y j) : ‖x i‖ = ‖y i‖ := by
  have ha := congrArg (fun r : ℝ => r^2) he
  change ‖x‖ ^ 2 = ‖y‖ ^ 2 at ha
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => ‖y j‖ ^ 2) (Finset.mem_univ i)] at ha
  have hb : (∑ j ∈ Finset.univ.erase i, ‖x j‖^2) =
      ∑ j ∈ Finset.univ.erase i, ‖y j‖^2 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [h j (Finset.mem_erase.mp hj).1]
  rw [hb] at ha
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (add_right_cancel ha)

theorem phase_factor {x y : ℂ} (he : ‖x‖ = ‖y‖) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ r * x = y := by
  by_cases hx : x = 0
  · subst x
    simp at he
    exact ⟨1,norm_one,by simp [norm_eq_zero.mp he.symm]⟩
  exact ⟨y / x,by rw [norm_div,← he,div_self (norm_ne_zero_iff.mpr hx)],
    div_mul_cancel₀ y hx⟩

theorem agree_orthogonal (x y z : Space 3) (i : Bits 3) (hne : x ≠ y)
    (h : ∀ j, j ≠ i → x j = y j) (hz : inner ℂ x z = inner ℂ y z) : z i = 0 := by
  have hi : x i ≠ y i := by
    intro e
    apply hne
    apply PiLp.ext
    intro j
    exact if hj : j = i then hj ▸ e else h j hj
  have hd : x - y = EuclideanSpace.single i (x i - y i) := by
    apply PiLp.ext
    intro j
    by_cases hj : j = i
    · subst j
      simp
    · simp [h j hj,hj]
  have h0 : inner ℂ (x-y) z = 0 := by rw [inner_sub_left,hz,sub_self]
  rw [hd,EuclideanSpace.inner_single_left,mul_eq_zero,map_eq_zero] at h0
  exact h0.resolve_left (sub_ne_zero.mpr hi)

/-- The corrective unitary sends x to y and is the identity on (x−y)ᗮ. -/
theorem align (x y : Space 3) (he : ‖x‖ = ‖y‖) :
    ∃ c : Circuit 3, c.length ≤ 112 ∧ run c x = y ∧
      ∀ z : Space 3, inner ℂ x z = inner ℂ y z → run c z = z := by
  by_cases hxy : x = y
  · exact ⟨[],Nat.zero_le _,hxy,fun _ _ => rfl⟩
  obtain ⟨p,hp,h⟩ := concentrate (x-y)
  have he' : ‖run p x‖ = ‖run p y‖ := by rw [LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map,he]
  have hc : ∀ j, j ≠ zeroBits 3 → run p x j = run p y j := by
    intro j hj
    have hj' := h j hj
    rw [map_sub,PiLp.sub_apply,sub_eq_zero] at hj'
    exact hj'
  obtain ⟨r,hr,hxy'⟩ := phase_factor (equal_coordinate_norm _ _ _ he' hc)
  obtain ⟨q,hq,hq'⟩ := single_phase r hr
  refine ⟨p ++ q ++ dagger p, ?_, ?_, ?_⟩
  · rw [List.length_append,List.length_append,dagger_cost,hp,hq]
  · rw [run_append,run_append,run_dagger,LinearIsometryEquiv.symm_apply_eq]
    apply PiLp.ext
    intro i
    rw [hq']
    split_ifs with hi
    · subst i
      exact hxy'
    · exact hc i hi
  · intro z hz
    have hz' : inner ℂ (run p x) (run p z) = inner ℂ (run p y) (run p z) := by
      rw [LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map,hz]
    have hi := agree_orthogonal _ _ _ _ ((run p).injective.ne hxy) hc hz'
    rw [run_append,run_append,run_dagger,LinearIsometryEquiv.symm_apply_eq]
    apply PiLp.ext
    intro i
    rw [hq']
    split_ifs with h0
    · subst i
      rw [hi,mul_zero]
    · rfl

theorem align_columns (U : UnitaryOn 3) (s : Finset (Bits 3)) :
    ∃ c : Circuit 3, c.length ≤ 112*s.card ∧
      ∀ i ∈ s, run c (U (ket i)) = ket i := by
  induction s using Finset.induction with
  | empty => exact ⟨[],Nat.zero_le _,by simp⟩
  | insert i s hi ih =>
    obtain ⟨c,hc,h⟩ := ih
    have he : ‖run c (U (ket i))‖ = ‖ket i‖ := by
      rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
    obtain ⟨p,hp,hpi,hfix⟩ := align _ _ he
    refine ⟨c ++ p, ?_, ?_⟩
    · rw [List.length_append,Finset.card_insert_of_notMem hi]
      omega
    · intro j hj
      rw [run_append]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hpi
      · rw [h j hj]
        apply hfix
        have h0 := (run c).inner_map_map (U (ket i)) (U (ket j))
        rw [h j hj,LinearIsometryEquiv.inner_map_map] at h0
        exact h0

/-- Every three-qubit unitary has an exact ancilla-free decomposition. -/
theorem exact_three (U : UnitaryOn 3) :
    ∃ c : Circuit 3, c.length ≤ 896 ∧ run c = U := by
  obtain ⟨c,hc,h⟩ := align_columns U Finset.univ
  refine ⟨dagger c,?_,?_⟩
  · rw [dagger_cost]
    simpa [Bits] using hc
  · rw [run_dagger]
    apply LinearIsometryEquiv.ext
    intro ψ
    apply (run c).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    apply PiLp.ext
    intro i
    have h0 := (run c).inner_map_map (U (ket i)) (U ψ)
    rw [h i (Finset.mem_univ _),LinearIsometryEquiv.inner_map_map,ket_inner,ket_inner] at h0
    exact h0.symm

abbrev UnitaryMatrix (n : ℕ) := unitary (Matrix (Bits n) (Bits n) ℂ)

def ofMatrix {n : ℕ} (U : UnitaryMatrix n) : UnitaryOn n :=
  let f := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n)
  let V : unitary (Space n →L[ℂ] Space n) := ⟨f U.val, Unitary.map_mem f U.property⟩
  Unitary.linearIsometryEquiv V

theorem matrix_three (U : UnitaryMatrix 3) :
    ∃ c : Circuit 3, c.length ≤ 896 ∧
      ∀ ψ : Space 3, run c ψ = Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits 3) U.val ψ := by
  obtain ⟨c,hc,h⟩ := exact_three (ofMatrix U)
  exact ⟨c,hc,fun ψ => by rw [h]; rfl⟩

end FourierSchur.ExactThree

end
end

-- Library Synthesis
section

/-! # Qualitative finite library synthesis with a single reusable flag

The existence of a precision-dependent gate bound follows by finite
covering. No effective modulus of density is required or inferred.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.LibrarySynthesis
open Model Library FlagPhase Control DenseLibrary
open scoped Matrix.Norms.L2Operator

variable {n k a : ℕ}

def Budget (G : Alphabet) (n : ℕ) (δ : ℝ) (b : ℕ) : Prop :=
  ∀ U : UnitaryOn n, LinearMap.det U.toLinearEquiv.toLinearMap = 1 →
    ∃ C : Circuit n, Allowed G C ∧ C.length ≤ b ∧
      ∀ x : Space n, ‖x‖ = 1 → ‖run C x - U x‖ ≤ δ

theorem budget_mono {G : Alphabet} {δ : ℝ} {b b' : ℕ} (h : Budget G n δ b)
    (hb : b ≤ b') : Budget G n δ b' := by
  intro U hU
  obtain ⟨C,hC,hl,ha⟩ := h U hU
  exact ⟨C,hC,hl.trans hb,ha⟩

/-- At each fixed positive error a single finite bound works for every
special unitary of the given size. -/
theorem finite_budget {G : Alphabet} (hG : Universal G) (hn : 1 ≤ n) (hn' : n ≤ 3)
    (δ : ℝ) (hδ : 0 < δ) : ∃ b, Budget G n δ b := by
  classical
  let _ := compact_unitaries (Bits n)
  let S : Set (GroupU (Bits n)) :=
    {A | LinearMap.det (gateEquiv n A).toLinearEquiv.toLinearMap = 1}
  have ht : TotallyBounded S := isCompact_univ.totallyBounded.subset (Set.subset_univ S)
  obtain ⟨t,hsub,hfin,hcover⟩ :=
    Metric.finite_approx_of_totallyBounded ht (δ / 2) (half_pos hδ)
  have hc : ∀ a : t, ∃ C : Circuit n, Allowed G C ∧
      ∀ x : Space n, ‖x‖ = 1 → ‖run C x - gateEquiv n a x‖ ≤ δ / 2 :=
    fun z => hG n hn hn' _ (hsub z.property) _ (half_pos hδ)
  choose C hC using hc
  let _ := hfin.fintype
  obtain ⟨b,hb⟩ := (Set.finite_range (fun z => (C z).length)).bddAbove
  refine ⟨b,?_⟩
  intro U hU
  obtain ⟨A,rfl⟩ := (gateEquiv n).surjective U
  have hm := hcover (show A ∈ S from hU)
  simp only [Set.mem_iUnion, Metric.mem_ball] at hm
  obtain ⟨B,hB,hAB⟩ := hm
  let y : t := ⟨B,hB⟩
  refine ⟨C y,(hC y).1,hb ⟨y,rfl⟩,?_⟩
  intro x hx
  have hBA : dist B A ≤ δ / 2 := by rw [dist_comm]; exact hAB.le
  exact (norm_sub_le_norm_sub_add_norm_sub _ (gateEquiv n B x) _).trans
    ((add_le_add ((hC y).2 x hx) ((gate_error B A x hx).trans hBA)).trans_eq (add_halves δ))

theorem common_budget {G : Alphabet} (hG : Universal G) (δ : ℝ) (hδ : 0 < δ) :
    ∃ b, ∀ k, k = 1 ∨ k = 2 → Budget G (k+1) δ b := by
  obtain ⟨b₂,h₂⟩ := finite_budget hG (n := 2) (by decide) (by decide) δ hδ
  obtain ⟨b₃,h₃⟩ := finite_budget hG (n := 3) (by decide) (by decide) δ hδ
  refine ⟨max b₂ b₃,?_⟩
  rintro k (rfl|rfl)
  · exact budget_mono h₂ (le_max_left _ _)
  · exact budget_mono h₃ (le_max_right _ _)

/-- Take the last wire as the flag, after the unselected data wires. -/
def lastFlag (a : ℕ) : Layout (a+1) 1 a :=
  (Equiv.sumComm _ _).trans (flat a 1)

theorem pack_last (u : Bits a) (v : Bits 1) :
    pack (lastFlag a) u v = pack (flat a 1) v u := by
  funext i
  obtain ⟨j,rfl⟩ := (flat a 1).surjective i
  cases j with
  | inl j =>
    rw [pack_left]
    exact pack_right (lastFlag a) u v j
  | inr j =>
    rw [pack_right]
    exact pack_left (lastFlag a) u v j

def withFlag (e : Layout n k a) : Layout (n+1) (k+1) a :=
  promote (nest (flat n 1) e) (lastFlag a)

theorem split_withFlag (e : Layout n k a) (x : Space (n+1)) (u : Bits a) (v : Bits 1) :
    split (flat k 1) (split (withFlag e) x u) v =
      split e (split (flat n 1) x v) u := by
  rw [withFlag,split_promote,pack_last,split_nest]

theorem split_clean (e : Layout n k a) (x : Space n) (u : Bits a) :
    split (withFlag e) (clean n 1 x) u = clean k 1 (split e x u) := by
  apply (split (flat k 1)).injective
  apply PiLp.ext
  intro v
  rw [split_withFlag]
  unfold flat
  rw [clean_block,clean_block]
  split_ifs <;> simp

theorem extend_flagged (e : Layout n k a) (U : UnitaryOn k) (x : Space n) :
    extend (withFlag e) (flagged U) (clean n 1 x) = clean n 1 (extend e U x) := by
  apply (split (withFlag e)).injective
  apply PiLp.ext
  intro u
  rw [extend_block,split_clean,flagged_clean,split_clean,extend_block]

theorem allowed_place {G : Alphabet} (e : Layout n k a) {c : Circuit k} (h : Allowed G c) :
    Allowed G (place e c) := by
  intro g hg
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hg
  exact h v hv

/-- A single synthesis step uses the selected physical wires plus
the last flag, on an arbitrary superposition of spectator states. -/
theorem lift_local {G : Alphabet} {δ : ℝ} {b : ℕ}
    (h : Budget G (k+1) δ b) (e : Layout n k a) (U : UnitaryOn k) :
    ∃ c : Circuit (n+1), Allowed G c ∧ c.length ≤ b ∧
      Implements c (clean n 1) ((clean n 1).comp (extend e U).toLinearIsometry) δ := by
  obtain ⟨c,hc,hl,he⟩ := h (flagged U) (flagged_det U)
  have hp : 0 ≤ δ := by
    let x : Space (k+1) := EuclideanSpace.single (fun _ => false) 1
    exact (norm_nonneg _).trans (he x (by simp [x]))
  have hh : ‖difference (run c) (flagged U)‖ ≤ δ :=
    ContinuousLinearMap.opNorm_le_of_unit_norm hp he
  refine ⟨place (withFlag e) c, allowed_place _ hc,by rw [place_length]; exact hl,?_⟩
  intro x hx
  change ‖run (place (withFlag e) c) (clean n 1 x) - clean n 1 (extend e U x)‖ ≤ δ
  rw [run_place,← extend_flagged,← difference_apply]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  rw [extend_error, LinearIsometry.norm_map, hx, mul_one]
  exact hh

/-- Resource reduction with the same flag used in all T steps.
An upper bound on the required word length in dimensions 4 and 8
gives that multiplicative overhead for every physical circuit. -/
theorem from_budget {G : Alphabet} {δ : ℝ} {b : ℕ}
    (h : ∀ k, k = 1 ∨ k = 2 → Budget G (k+1) δ b) (c : Circuit n) :
    ∃ t : Circuit (n+1), Allowed G t ∧ t.length ≤ c.length * b ∧
      Implements t (clean n 1) ((clean n 1).comp (run c).toLinearIsometry) (c.length * δ) := by
  choose s hs using fun g : Gate n => lift_local (h _ g.arity) g.wires g.U
  refine ⟨c.flatMap s, ?_, synthesize c s b δ (fun g _ => (hs g).2)⟩
  intro u hu
  obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp hu
  exact (hs g).1 u hg

theorem qualitative_bound {G : Alphabet} (hG : Universal G) (δ : ℝ) (hδ : 0 < δ) :
    ∃ b : ℕ, ∀ (m : ℕ) (c : Circuit m),
      ∃ t : Circuit (m+1), Allowed G t ∧ t.length ≤ c.length * b ∧
        Implements t (clean m 1) ((clean m 1).comp (run c).toLinearIsometry) (c.length * δ) := by
  obtain ⟨b,hb⟩ := common_budget hG δ hδ
  exact ⟨b,fun _ c => from_budget hb c⟩

theorem qualitative_target {G : Alphabet} (hG : Universal G) (T : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℕ, ∀ (m : ℕ) (c : Circuit m), c.length ≤ T →
      ∃ t : Circuit (m+1), Allowed G t ∧ t.length ≤ c.length * b ∧
        Implements t (clean m 1) ((clean m 1).comp (run c).toLinearIsometry) ε := by
  let D : ℝ := max (T : ℝ) 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨b,hb⟩ := qualitative_bound hG (ε / D) (div_pos hε hD)
  refine ⟨b,?_⟩
  intro m c hc
  obtain ⟨t,ht,hl,he⟩ := hb m c
  refine ⟨t,ht,hl,?_⟩
  intro x hx
  have hle : (c.length : ℝ) ≤ D := (Nat.cast_le.mpr hc).trans (le_max_left _ _)
  exact (he x hx).trans ((mul_le_mul_of_nonneg_right hle (div_pos hε hD).le).trans_eq
    (mul_div_cancel₀ _ hD.ne'))

end FourierSchur.LibrarySynthesis

end
end

-- Amplitude
section

/-! The zero-to-one entry with the entire workspace discharged. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Amplitude
open Model PhaseTwist Toffoli
variable {n a : ℕ}

theorem phase_zero (z : Circle) (n : ℕ) : phase z (fun _ : Fin n => false) = 1 := by
  simp [phase, tag]

theorem phase_one (z : Circle) : phase z (fun _ : Fin 1 => true) = (z : ℂ) := by
  simp [phase, tag]

def input (a : ℕ) : Space (1+a) := clean 1 a (basis (fun _ => false))
def output (a : ℕ) : Space (1+a) := clean 1 a (basis (fun _ => true))

theorem diag_input (z : Circle) (a : ℕ) : diag z (1+a) (input a) = input a := by
  apply (split finSumFinEquiv).injective
  ext r : 1
  rw [input, split_diag, clean_block]
  split_ifs with hr
  · subst r
    rw [phase_zero, one_smul]
    ext b
    rw [diag_apply, basis_at]
    split_ifs with hb
    · subst b
      rw [phase_zero, one_mul]
    · rw [mul_zero]
  · rw [map_zero, smul_zero]

def sample (x : Space (1+a)) : ℂ :=
  split finSumFinEquiv x (fun _ => false) (fun _ => true)

def amp (U : UnitaryOn (1+a)) : ℂ := sample (U (input a))

theorem sample_output (a : ℕ) : sample (output a) = 1 := by
  simp [sample, output, clean_block, basis_at]

theorem sample_bound (x : Space (1+a)) : ‖sample x‖ ≤ ‖x‖ := by
  have h := PiLp.norm_apply_le (split finSumFinEquiv x) (fun _ => false)
  rw [LinearIsometryEquiv.norm_map] at h
  exact (PiLp.norm_apply_le _ _).trans h

theorem amp_change (z : Circle) (C : Circuit (1+a)) :
    amp (run (C.map (onGate z))) = (z : ℂ) * amp (run C) := by
  unfold amp
  conv_lhs => rw [← diag_input z a, onCircuit]
  unfold sample
  rw [split_diag, phase_zero, one_smul, diag_apply, phase_one]

theorem amp_ne_zero (U : UnitaryOn (1+a)) (h : ‖U (input a) - output a‖ < 1) :
    amp U ≠ 0 := by
  intro he
  have hb := (sample_bound _).trans_lt h
  have hs : sample (U (input a) - output a) = amp U - sample (output a) := by
    unfold amp sample
    rw [map_sub]
    rfl
  rw [hs, he, sample_output, zero_sub, norm_neg, norm_one] at hb
  exact lt_irrefl _ hb

def approximates (C : Circuit (1+a)) (δ : ℝ) : Prop :=
  Implements C (clean 1 a) ((clean 1 a).comp (run Flip.circuit).toLinearIsometry) δ

theorem necessary (C : Circuit (1+a)) {δ : ℝ} (hδ : δ < 1) (h : approximates C δ) :
    amp (run C) ≠ 0 := by
  apply amp_ne_zero
  have he := h (basis (fun _ => false)) (by simp [basis])
  change ‖run C (input a) - clean 1 a (run Flip.circuit (basis (fun _ => false)))‖ ≤ δ at he
  rw [Flip.run_circuit, Flip.flip_zero] at he
  exact he.trans_lt hδ

end FourierSchur.Amplitude

end
end

-- Flip TM
section

/-! # Uniform generation of the exact X gate in the TM2 model

An input consists of any binary instance, a comma, and the requested precision p
in little-endian binary with a terminal comma. The program decrements a
fixed-length binary counter, retaining leading zeroes. Each successful
decrement emits a zero in each of two stacks. These become the two runs of
p zeroes in the signed binary numerators 2^p of the two nonzero entries.
Only fixed literal strings are built into the finite program. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.FlipTM
open FourierSchur.Model FourierSchur.Model.Generation FourierSchur.Flip
open Computability Turing StateTransition

def zeros (r : ℕ) : Tape := List.replicate r (.bit false)
def ones (r : ℕ) : Tape := List.replicate r (.bit true)

theorem zero_cons (n : ℕ) : zeros (n+1) = .bit false :: zeros n :=
  List.replicate_succ
theorem one_cons (n : ℕ) : ones (n+1) = .bit true :: ones n :=
  List.replicate_succ

theorem positive_bits (x : PosNum) : encodeNat (x:ℕ) = encodePosNum x := by
  unfold encodeNat
  rw [PosNum.of_to_nat]
  rfl

theorem pow_bits (p : ℕ) :
    encodeNat (2^p) = List.replicate p false ++ [true] := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have hp : ∃ x : PosNum, 2^p = (x:ℕ) := by
      have hx := Num.to_of_nat (2^p)
      cases h : ((2^p : ℕ) : Num) with
      | zero =>
        rw [h] at hx
        exact False.elim ((Nat.ne_of_gt (Nat.two_pow_pos p)) hx.symm)
      | pos x =>
        rw [h] at hx
        exact ⟨x,hx.symm⟩
    obtain ⟨x,hx⟩ := hp
    rw [pow_succ, hx, mul_two, ← PosNum.cast_bit0, positive_bits, encodePosNum]
    rw [hx,positive_bits] at ih
    rw [ih,List.replicate_succ,List.cons_append]

theorem signed_pow (p : ℕ) :
    signed ((2:ℤ)^p) = [.bit false] ++ zeros p ++ [.bit true,.comma] := by
  have hp : ¬ (2:ℤ)^p < 0 := not_lt.mpr (by positivity)
  have ha : ((2:ℤ)^p).natAbs = 2^p := by rw [Int.natAbs_pow]; rfl
  simp [signed,hp,ha,pow_bits,zeros]

theorem order_pair : ∃ a b : Bits 1, a ≠ b ∧ bitOrder 1 = [a,b] := by
  have hcard : Fintype.card (Bits 1) = 2 := by simp [Bits]
  have h : ∀ (c : ℕ) (g : Fin c ≃ Bits 1), c = 2 →
      ∃ a b : Bits 1, a ≠ b ∧ List.ofFn g = [a,b] := by
    rintro _ g rfl
    exact ⟨g 0,g 1,g.injective.ne (by decide),by simp [List.ofFn_succ]⟩
  exact h _ (Fintype.equivFin (Bits 1)).symm hcard

def pre : Tape := unsigned 1 ++ [.bra] ++ unsigned 1 ++ unsigned 0 ++
  signed 0 ++ signed 0 ++ [.bit false]
def mid : Tape := [.bit true,.comma] ++ signed 0 ++ [.bit false]
def post : Tape := [.bit true,.comma] ++ signed 0 ++ signed 0 ++ signed 0 ++ [.ket]

theorem description_layout (p : ℕ) :
    unsigned 1 ++ description p = pre ++ zeros p ++ mid ++ zeros p ++ post := by
  obtain ⟨a,b,hne,h⟩ := order_pair
  simp only [description,Generation.record,gate,List.finRange_succ,List.finRange_zero,
    List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,h,numerators,
    if_neg hne,if_neg hne.symm,signed_pow]
  simp [pre,mid,post, List.append_assoc]

/-- Natural value of a least-significant-first bit sequence, allowing padding. -/
def value : List Bool → ℕ
  | [] => 0
  | false :: xs => 2 * value xs
  | true :: xs => 2 * value xs + 1

theorem value_pos (x : PosNum) :
    value (encodePosNum x) = (x:ℕ) ∧ (encodePosNum x).length ≤ (x:ℕ) := by
  induction x with
  | one => exact ⟨rfl,le_rfl⟩
  | bit0 x ih =>
    simp only [encodePosNum,value,List.length_cons,PosNum.cast_bit0]
    have h := PosNum.to_nat_pos x
    omega
  | bit1 x ih =>
    simp only [encodePosNum,value,List.length_cons,PosNum.cast_bit1]
    omega

theorem value_nat (p : ℕ) :
    value (encodeNat p) = p ∧ (encodeNat p).length ≤ p := by
  have h : ∀ x : Num, value (encodeNum x) = (x:ℕ) ∧ (encodeNum x).length ≤ (x:ℕ) := by
    rintro (_|u)
    · exact ⟨rfl,le_rfl⟩
    · exact value_pos u
  simpa [encodeNat] using h (p:Num)

theorem borrow (r : ℕ) (ys : List Bool) :
    value (List.replicate r false ++ true::ys) =
    value (List.replicate r true ++ false::ys) + 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append,value,value,ih]
    omega

theorem scan_bits (xs : List Bool) :
    xs = List.replicate xs.length false ∨
      ∃ r ys, xs = List.replicate r false ++ true::ys := by
  induction xs with
  | nil => exact .inl rfl
  | cons b xs ih =>
    cases b with
    | true => exact .inr ⟨0,xs,rfl⟩
    | false =>
      rcases ih with h|⟨r,ys,h⟩
      · exact .inl (by rw [List.length_cons,List.replicate_succ,← h])
      · exact .inr ⟨r+1,ys,by rw [List.replicate_succ,List.cons_append,h]⟩

inductive Bank | input | marks | out | copy
  deriving DecidableEq

inductive Phase | start | scan | restore | clear | join
  deriving DecidableEq

instance : Fintype Bank := ⟨{.input,.marks,.out,.copy}, by intro b; cases b <;> simp⟩
instance : Fintype Phase := ⟨{.start,.scan,.restore,.clear,.join}, by intro b; cases b <;> simp⟩

abbrev Alphabet (_ : Bank) := Γ'
abbrev Command := TM2.Stmt Alphabet Phase (Option Γ')
abbrev Config := TM2.Cfg Alphabet Phase (Option Γ')

def tapes4 (x y z t : Tape) : Bank → Tape
  | .input => x
  | .marks => y
  | .out => z
  | .copy => t

theorem stack_i (x y z t a : Tape) :
    Function.update (tapes4 x y z t) .input a = tapes4 a y z t := by
  funext b
  cases b <;> rfl
theorem stack_m (x y z t a : Tape) :
    Function.update (tapes4 x y z t) .marks a = tapes4 x a z t := by
  funext b
  cases b <;> rfl
theorem stack_o (x y z t a : Tape) :
    Function.update (tapes4 x y z t) .out a = tapes4 x y a t := by
  funext b
  cases b <;> rfl
theorem stack_c (x y z t a : Tape) :
    Function.update (tapes4 x y z t) .copy a = tapes4 x y z a := by
  funext b
  cases b <;> rfl

def literal : Tape → Command → Command
  | [], c => c
  | b::s, c => literal s (.push .out (fun _ => b) c)

theorem literal_step (s : Tape) (c : Command) (v : Option Γ') (x y z t : Tape) :
    TM2.stepAux (literal s c) v (tapes4 x y z t) =
    TM2.stepAux c v (tapes4 x y (s ++ z) t) := by
  induction s generalizing c with
  | nil => rfl
  | cons b s ih =>
    rw [literal, ih, TM2.stepAux, stack_o]
    rfl

def jump (p : Phase) : Command := .load (fun _ => none) (.goto (fun _ => p))
def push0 (b : Bank) (c : Command) : Command := .push b (fun _ => .bit false) c

def program : Phase → Command
  | .start => .pop .input (fun _ x => x)
      (.branch (fun x => decide (x = some .comma)) (literal post (jump .scan)) (jump .start))
  | .scan => .pop .input (fun _ x => x)
      (.branch (fun x => decide (x = some (.bit false))) (push0 .marks (jump .scan))
        (.branch (fun x => decide (x = some (.bit true)))
          (push0 .input (push0 .out (push0 .copy (jump .restore)))) (jump .clear)))
  | .restore => .pop .marks (fun _ x => x)
      (.branch Option.isSome (.push .input (fun _ => .bit true) (jump .restore)) (jump .scan))
  | .clear => .pop .marks (fun _ x => x)
      (.branch Option.isSome (jump .clear) (literal mid (jump .join)))
  | .join => .pop .copy (fun _ x => x)
      (.branch Option.isSome (push0 .out (jump .join))
        (literal pre (.load (fun _ => none) .halt)))

def machine : FinTM2 where
  K := Bank
  k₀ := .input
  k₁ := .out
  Γ := Alphabet
  Λ := Phase
  main := .start
  σ := Option Γ'
  initialState := none
  m := program

def aux : TM2ComputableAux Γ' Γ' where
  tm := machine
  inputAlphabet := Equiv.refl Γ'
  outputAlphabet := Equiv.refl Γ'

def state (p : Phase) (x : Tape) (r : ℕ) (z : Tape) (w : ℕ) : Config :=
  ⟨some p, none, tapes4 x (zeros r) z (zeros w)⟩
def finalState (z : Tape) : Config := ⟨none,none,tapes4 [] [] z []⟩

theorem init_eq (x : Tape) :
    (initList machine x : Config) = state .start x 0 [] 0 := by
  have hs : (show Config from initList machine x).stk = tapes4 x [] [] [] := by
    funext b
    cases b <;> rfl
  exact congrArg (fun s => (⟨some .start,none,s⟩ : Config)) hs

theorem halt_eq (x : Tape) :
    (haltList machine x : Config) = finalState x := by
  have hs : (show Config from haltList machine x).stk = tapes4 [] [] x [] := by
    funext b
    cases b <;> rfl
  exact congrArg (fun s => (⟨none,none,s⟩ : Config)) hs

def Runs (b : ℕ) (x y : Config) : Prop :=
  Nonempty (EvalsToInTime (TM2.step program) x (some y) b)

theorem refl (x : Config) : Runs 0 x x := ⟨EvalsToInTime.refl _ _⟩

theorem step {x y : Config} (h : TM2.step program x = some y) : Runs 1 x y := by
  exact ⟨⟨⟨1,h⟩,le_rfl⟩⟩

theorem Runs.trans {x y z : Config} {b c : ℕ} (h : Runs b x y) (g : Runs c y z) :
    Runs (b+c) x z := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [add_comm]
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ h g⟩

theorem Runs.mono {x y : Config} {b c : ℕ} (h : Runs b x y) (hbc : b ≤ c) :
    Runs c x y := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans hbc⟩⟩

theorem start (x : Tape) :
    Runs 1 (state .start (.comma::x) 0 [] 0) (state .scan x 0 post 0) := by
  apply step
  rw [state, TM2.step, program, TM2.stepAux, stack_i]
  change some (TM2.stepAux (literal post (jump .scan)) (some .comma)
    (tapes4 x [] [] [])) = _
  rw [literal_step,List.append_nil]
  rfl

theorem scan_zero (x : Tape) (r w : ℕ) (z : Tape) :
    Runs 1 (state .scan (.bit false::x) r z w) (state .scan x (r+1) z w) := by
  apply step
  rw [state, TM2.step, program, TM2.stepAux, stack_i]
  change some (TM2.stepAux (push0 .marks (jump .scan)) (some (.bit false))
    (tapes4 x (zeros r) z (zeros w))) = _
  rw [push0, TM2.stepAux, stack_m, state, zero_cons]
  rfl

theorem scan_one (x : Tape) (r w : ℕ) (z : Tape) :
    Runs 1 (state .scan (.bit true::x) r z w)
      (state .restore (.bit false::x) r (.bit false::z) (w+1)) := by
  apply step
  rw [state, TM2.step, program, TM2.stepAux, stack_i]
  change some (TM2.stepAux (push0 .input (push0 .out (push0 .copy (jump .restore))))
    (some (.bit true)) (tapes4 x (zeros r) z (zeros w))) = _
  rw [push0, TM2.stepAux, stack_i, push0, TM2.stepAux, stack_o, push0, TM2.stepAux,
    stack_c, state, zero_cons w]
  rfl

theorem scan_done (r w : ℕ) (z : Tape) :
    Runs 1 (state .scan [.comma] r z w) (state .clear [] r z w) := by
  apply step
  rw [state, TM2.step, program, TM2.stepAux, stack_i]
  rfl

theorem restore_next (x : Tape) (r w : ℕ) (z : Tape) :
    Runs 1 (state .restore x (r+1) z w) (state .restore (.bit true::x) r z w) := by
  apply step
  rw [state,zero_cons r,TM2.step,program,TM2.stepAux,stack_m]
  change some (TM2.stepAux (.push .input (fun _ => .bit true) (jump .restore))
    (some (.bit false)) (tapes4 x (zeros r) z (zeros w))) = _
  rw [TM2.stepAux,stack_i]
  rfl

theorem restore_done (x : Tape) (w : ℕ) (z : Tape) :
    Runs 1 (state .restore x 0 z w) (state .scan x 0 z w) := by
  apply step
  rw [state,TM2.step,program,TM2.stepAux,stack_m]
  rfl

theorem clear_next (r w : ℕ) (z : Tape) :
    Runs 1 (state .clear [] (r+1) z w) (state .clear [] r z w) := by
  apply step
  rw [state,zero_cons r,TM2.step,program,TM2.stepAux,stack_m]
  rfl

theorem clear_done (w : ℕ) (z : Tape) :
    Runs 1 (state .clear [] 0 z w) (state .join [] 0 (mid ++ z) w) := by
  apply step
  rw [state,TM2.step,program,TM2.stepAux,stack_m]
  change some (TM2.stepAux (literal mid (jump .join)) none (tapes4 [] [] z (zeros w))) = _
  rw [literal_step]
  rfl

theorem join_next (w : ℕ) (z : Tape) :
    Runs 1 (state .join [] 0 z (w+1)) (state .join [] 0 (.bit false::z) w) := by
  apply step
  rw [state,zero_cons w,TM2.step,program,TM2.stepAux,stack_c]
  change some (TM2.stepAux (push0 .out (jump .join)) (some (.bit false))
    (tapes4 [] [] z (zeros w))) = _
  rw [push0,TM2.stepAux,stack_o]
  rfl

theorem join_done (z : Tape) :
    Runs 1 (state .join [] 0 z 0) (finalState (pre ++ z)) := by
  apply step
  rw [state,TM2.step,program,TM2.stepAux,stack_c]
  change some (TM2.stepAux (literal pre (.load (fun _ => none) .halt)) none
    (tapes4 [] [] z [])) = _
  rw [literal_step]
  rfl

theorem scanning (r : ℕ) (x : Tape) (q w : ℕ) (z : Tape) :
    Runs r (state .scan (zeros r ++ x) q z w) (state .scan x (q+r) z w) := by
  induction r generalizing q with
  | zero => exact refl _
  | succ r ih =>
    rw [zero_cons,List.cons_append]
    have h := (scan_zero (zeros r ++ x) q w z).trans (ih (q+1))
    rwa [show 1+r = r+1 by omega, show q+1+r = q+(r+1) by omega] at h

theorem restoring (r : ℕ) (x : Tape) (w : ℕ) (z : Tape) :
    Runs (r+1) (state .restore x r z w) (state .scan (ones r ++ x) 0 z w) := by
  induction r generalizing x with
  | zero => exact restore_done _ _ _
  | succ r ih =>
    have h := (restore_next x r w z).trans (ih (.bit true::x))
    rw [show 1+(r+1) = r+1+1 by omega] at h
    simpa [ones,List.replicate_succ',List.append_assoc] using h

theorem clearing (r w : ℕ) (z : Tape) :
    Runs (r+1) (state .clear [] r z w) (state .join [] 0 (mid ++ z) w) := by
  induction r with
  | zero => exact clear_done _ _
  | succ r ih =>
    rw [show r+1+1 = 1+(r+1) by omega]
    exact (clear_next r w z).trans ih

theorem joining (w : ℕ) (z : Tape) :
    Runs (w+1) (state .join [] 0 z w) (finalState (pre ++ zeros w ++ z)) := by
  induction w generalizing z with
  | zero => simpa [zeros] using join_done z
  | succ w ih =>
    have h := (join_next w z).trans (ih (.bit false::z))
    rw [show 1+(w+1) = w+1+1 by omega] at h
    simpa [zeros,List.replicate_succ',List.append_assoc] using h

theorem skip_bit (b : Bool) (x : Tape) :
    Runs 1 (state .start (.bit b::x) 0 [] 0) (state .start x 0 [] 0) := by
  apply step
  rw [state,TM2.step,program,TM2.stepAux,stack_i]
  rfl

theorem reading (bs : List Bool) (x : Tape) :
    Runs (bs.length+1) (state .start (bs.map Γ'.bit ++ [.comma] ++ x) 0 [] 0)
      (state .scan x 0 post 0) := by
  induction bs with
  | nil => exact start x
  | cons b bs ih =>
    rw [List.map_cons,List.cons_append,List.cons_append,List.length_cons,
      show bs.length+1+1 = 1+(bs.length+1) by omega]
    exact (skip_bit _ _).trans ih

def counter (xs : List Bool) : Tape := xs.map Γ'.bit ++ [.comma]

theorem decrement (r : ℕ) (ys : List Bool) (z : Tape) (w : ℕ) :
    Runs (2*r+2)
      (state .scan (counter (List.replicate r false ++ true::ys)) 0 z w)
      (state .scan (counter (List.replicate r true ++ false::ys)) 0 (.bit false::z) (w+1)) := by
  have h := scanning r (.bit true :: counter ys) 0 w z
  rw [zero_add] at h
  have hf := (h.trans (scan_one (counter ys) r w z)).trans
      (restoring r (.bit false :: counter ys) (w+1) (.bit false::z))
  rw [show r+1+(r+1) = 2*r+2 by omega] at hf
  simpa [counter,zeros,ones,List.append_assoc] using hf

theorem value_zeros (n : ℕ) : value (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,value,ih,mul_zero]

/-- A successful borrow costs at most twice the number of digits plus two.
The final scan consumes all digits and their delimiter. -/
theorem count (p : ℕ) (xs : List Bool) (hp : value xs = p) (z : Tape) (w : ℕ) :
    Runs (p * (2*xs.length+2)+xs.length+1)
      (state .scan (counter xs) 0 z w)
      (state .clear [] xs.length (zeros p ++ z) (w+p)) := by
  induction p generalizing xs z w with
  | zero =>
    have hzero : xs = List.replicate xs.length false := by
      rcases scan_bits xs with h|⟨r,ys,rfl⟩
      · exact h
      · rw [borrow] at hp
        omega
    have he : counter xs = zeros xs.length ++ [.comma] := by
      unfold counter
      rw [congrArg (List.map Γ'.bit) hzero,List.map_replicate]
      rfl
    have hf := scanning xs.length [.comma] 0 w z
    rw [zero_add] at hf
    rw [he,zero_mul,zero_add]
    exact hf.trans (scan_done xs.length w z)
  | succ p ih =>
    rcases scan_bits xs with h|⟨r,ys,rfl⟩
    · have h0 : value xs = 0 := (congrArg value h).trans (value_zeros _)
      omega
    · rw [borrow] at hp
      have hf := (decrement r ys z w).trans
        (ih (List.replicate r true ++ false::ys) (Nat.succ.inj hp) (.bit false::z) (w+1))
      rw [show w+1+p = w+(p+1) by omega] at hf
      have hz : zeros p ++ (.bit false::z) = zeros (p+1) ++ z := by
        simp [zeros,List.replicate_succ',List.append_assoc]
      rw [hz] at hf
      simp only [List.length_append,List.length_replicate,List.length_cons] at hf ⊢
      exact hf.mono (by nlinarith)

def time : Polynomial ℕ := 2*Polynomial.X^2 + 6*Polynomial.X + 6

theorem evaluation (p : ℕ) (bs : List Bool) :
    Runs (time.eval (1+p+bs.length))
      (state .start (bs.map Γ'.bit ++ [.comma] ++ unsigned p) 0 [] 0)
      (finalState (unsigned 1 ++ description p)) := by
  have h := count p (encodeNat p) (value_nat p).1 post 0
  rw [zero_add] at h
  have hf := (((reading bs (unsigned p)).trans h).trans
    (clearing (encodeNat p).length p (zeros p ++ post))).trans
      (joining p (mid ++ (zeros p ++ post)))
  rw [description_layout]
  simp only [List.append_assoc] at hf ⊢
  apply hf.mono
  simp [time,Polynomial.eval_add,Polynomial.eval_mul]
  nlinarith [(value_nat p).2, Nat.mul_le_mul_left p (value_nat p).2,
    Nat.zero_le (bs.length*p), Nat.zero_le (bs.length^2)]

theorem outputs (bs : List Bool) (p : ℕ) :
    Nonempty (TM2OutputsInTime machine (bs.map Γ'.bit ++ [.comma] ++ unsigned p)
      (some (unsigned 1 ++ description p)) (time.eval (1+p+bs.length))) := by
  have h := evaluation p bs
  rw [← init_eq, ← halt_eq] at h
  exact h

/-- The same finite program works for any instance encoding. The input
parameters are discarded and the requested precision determines the tape. -/
theorem uniform_for {ι : Type} (params : Computability.Encoding ι Bool) :
    Generation.Uniform params (fun _ => 1) (fun _ => circuit) := by
  refine ⟨aux,time,fun _ => inferInstanceAs (Finite Γ'),?_⟩
  intro x p
  refine ⟨[description p],circuit_description p,?_⟩
  let correct (a b : Tape) : Prop := Nonempty (TM2OutputsInTime machine a (some b)
    (time.eval (1+p+(params.encode x).length)))
  change correct (((params.encode x).map Γ'.bit ++ [Γ'.comma] ++ unsigned p).map id)
    ((unsigned 1 ++ [description p].flatten).map id)
  rw [List.map_id, List.map_id, List.flatten_cons, List.flatten_nil, List.append_nil]
  exact outputs (params.encode x) p

def unitParams : Computability.Encoding Unit Bool where
  encode _ := []
  decode _ := some ()
  decode_encode _ := rfl

theorem uniform : Generation.Uniform unitParams (fun _ => 1) (fun _ => circuit) :=
  uniform_for unitParams

theorem dagger_circuit : dagger circuit = circuit := by
  have he : bitFlip.symm = bitFlip := by
    apply LinearIsometryEquiv.ext
    intro ψ
    apply bitFlip.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    apply PiLp.ext
    intro b
    change ψ b = ψ (Toffoli.flipAt 0 (Toffoli.flipAt 0 b))
    rw [Toffoli.flip_twice]
  change [{gate with U := bitFlip.symm}] = [gate]
  rw [he]
  rfl

theorem uniform_inverse {ι : Type} (params : Computability.Encoding ι Bool) :
    Generation.Uniform params (fun _ => 1) (fun _ => dagger circuit) := by
  rw [dagger_circuit]
  exact uniform_for _

end FourierSchur.FlipTM

end
end

-- Coded
section

/-! # Countably many physical unitaries have machine descriptions

A machine and a fixed request prefix force the complete tape for each
precision. The same physical unitary results from any compatible circuit.
This need not identify a unique gate list or a unique generator.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Computability FourierSchur.Model FourierSchur.Model.Generation
namespace FourierSchur.Coded

def coded (n : ℕ) : Set (UnitaryOn n) :=
  {U | ∃ R ∈ MachineCount.graphs, ∃ t : Tape, ∃ C : Circuit n, U = run C ∧
    ∀ p, ∃ ts : List Tape, List.Forall₂ (Describes p) C ts ∧
      R (t ++ unsigned p) (unsigned n ++ ts.flatten)}

def fiber (n : ℕ) (R : Tape → Tape → Prop) (t : Tape) : Set (UnitaryOn n) :=
  {U | ∃ C : Circuit n, U = run C ∧
    ∀ p, ∃ ts : List Tape, List.Forall₂ (Describes p) C ts ∧
      R (t ++ unsigned p) (unsigned n ++ ts.flatten)}

theorem unique (n : ℕ) {R : Tape → Tape → Prop} (hR : R ∈ MachineCount.graphs)
    (t : Tape) : (fiber n R t).Subsingleton := by
  rintro U ⟨C,rfl,hC⟩ V ⟨D,rfl,hD⟩
  apply RecordUnique.run_eq
  intro p
  obtain ⟨ts, hts, hx⟩ := hC p
  obtain ⟨us, hus, hy⟩ := hD p
  exact ⟨ts,us,hts,hus,List.append_cancel_left (MachineCount.graph_functional hR hx hy)⟩

theorem countable (n : ℕ) : (coded n).Countable := by
  have h : (⋃ R ∈ MachineCount.graphs, ⋃ t : Tape, fiber n R t).Countable := by
    apply MachineCount.countable_graphs.biUnion
    intro R hR
    exact Set.countable_iUnion fun t => (unique n hR t).countable
  apply h.mono
  rintro U ⟨R,hR,t,h⟩
  exact Set.mem_iUnion.mpr ⟨R,Set.mem_iUnion.mpr ⟨hR,Set.mem_iUnion.mpr ⟨t,h⟩⟩⟩

theorem uniform_mem {ι : Type} {params : Computability.Encoding ι Bool}
    {width : ι → ℕ} {family : ∀ x, Circuit (width x)}
    (hu : Model.Generation.Uniform params width family) (x : ι) :
    run (family x) ∈ coded (width x) := by
  obtain ⟨R,hR,h⟩ := MachineCount.uniform_graph hu
  exact ⟨R,hR,(params.encode x).map Γ'.bit ++ [Γ'.comma],family x,rfl,h x⟩

end FourierSchur.Coded

end
end

-- Dense Physical
section

/-!
# Local density on physical circuits

A single finite local alphabet suffices simultaneously on all layouts, with
no ancillary qubits. The approximation is on the full complex unit sphere.
The order of composition agrees with the execution order of Model.run.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DensePhysical
open Model Library

variable {n k a : ℕ}

def compose (L : List (UnitaryOn k)) : UnitaryOn k :=
  L.foldr (fun g h => g.trans h) (.refl ℂ (Space k))

def placed (e : Layout n k a) (hk : k = 1 ∨ k = 2) (L : List (UnitaryOn k)) : Circuit n :=
  L.map (fun V => ⟨k, hk, a, e, V⟩)

/-- Placing every instruction on a fixed ordered set of wires implements the
entire local product on those wires, without touching the complement. -/
theorem run_placed (e : Layout n k a) (hk : k = 1 ∨ k = 2) (L : List (UnitaryOn k)) :
    run (placed e hk L) = extend e (compose L) := by
  induction L with
  | nil =>
    apply LinearIsometryEquiv.ext
    intro x
    apply (split e).injective
    apply PiLp.ext
    intro r
    rw [extend_block]
    rfl
  | cons U L ih =>
    change (extend e U).trans (run (placed e hk L)) = extend e (U.trans (compose L))
    rw [ih]
    apply LinearIsometryEquiv.ext
    intro x
    apply (split e).injective
    apply PiLp.ext
    intro r
    rw [LinearIsometryEquiv.trans_apply, extend_block, extend_block, extend_block]
    rfl

theorem allowed_placed {G : Alphabet} (e : Layout n k a) (hk : k = 1 ∨ k = 2)
    (L : List (UnitaryOn k)) (hL : ∀ g ∈ L, g ∈ G k) : Allowed G (placed e hk L) := by
  intro g hg
  obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hg
  exact hL V hV

def LocalDense (G : Alphabet) : Prop :=
  ∀ k : ℕ, k = 1 ∨ k = 2 → ∀ U : UnitaryOn k, ∀ ε : ℝ, 0 < ε →
    ∃ L : List (UnitaryOn k), (∀ g ∈ L, g ∈ G k) ∧
      ∀ x : Space k, ‖x‖ = 1 → ‖compose L x - U x‖ ≤ ε

theorem approximate_gate {G : Alphabet} (hG : LocalDense G) (g : Gate n)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Circuit n, Allowed G C ∧ ∀ x : Space n, ‖x‖ = 1 → ‖run C x - g.act x‖ ≤ ε := by
  obtain ⟨L,hL,he⟩ := hG g.active g.arity g.U ε hε
  refine ⟨placed g.wires g.arity L, allowed_placed _ _ _ hL, ?_⟩
  have hu : ‖difference (compose L) g.U‖ ≤ ε :=
    ContinuousLinearMap.opNorm_le_of_unit_norm hε.le he
  intro x hx
  rw [run_placed, Gate.act, ← difference_apply]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  rw [extend_error, hx, mul_one]
  exact hu

theorem allowed_append {G : Alphabet} {C D : Circuit n} (hc : Allowed G C)
    (hd : Allowed G D) : Allowed G (C ++ D) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (hc g) (hd g)

/-- A dense local library approximates every finite circuit, with the
same number of wires and without any phase ambiguity. -/
theorem approximate_circuit {G : Alphabet} (hG : LocalDense G) (d : Circuit n)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Circuit n, Allowed G C ∧ ∀ x : Space n, ‖x‖ = 1 → ‖run C x - run d x‖ ≤ ε := by
  induction d generalizing ε with
  | nil =>
    refine ⟨[], fun _ hg => (List.not_mem_nil hg).elim, ?_⟩
    intro x _
    rw [sub_self, norm_zero]
    exact hε.le
  | cons g gs ih =>
    obtain ⟨C,hC,hg⟩ := approximate_gate hG g (ε / 2) (half_pos hε)
    obtain ⟨D,hD,hs⟩ := ih (ε / 2) (half_pos hε)
    refine ⟨C ++ D, allowed_append hC hD, ?_⟩
    intro x hx
    rw [run_append, run, LinearIsometryEquiv.trans_apply]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (run D (g.act x)) _).trans ?_
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact (add_le_add (hg x hx) (hs (g.act x) (by rw [LinearIsometryEquiv.norm_map,hx]))).trans_eq
      (add_halves ε)

/-- The arity restriction is imposed on the library itself, beyond the
restriction already present in the physical gate model. -/
def restrict (s : Alphabet) : Alphabet :=
  fun k => if k = 1 ∨ k = 2 then s k else ∅

theorem restrict_closed {s : Alphabet} (hs : Closed s) : Closed (restrict s) := by
  intro k U hU
  by_cases hk : k = 1 ∨ k = 2
  · simp only [restrict, if_pos hk] at hU ⊢
    exact hs _ _ hU
  · simp [restrict, hk] at hU

theorem restrict_dense {s : Alphabet} (hs : LocalDense s) : LocalDense (restrict s) := by
  intro k hk U ε hε
  simp only [restrict, if_pos hk]
  exact hs k hk U ε hε

/-- For universality it remains to decompose only the three-qubit case. -/
theorem universal_of_three {G : Alphabet} (hG : LocalDense G)
    (h₃ : ∀ U : UnitaryOn 3, ∃ c : Circuit 3, run c = U) : Universal G := by
  intro m hm hm' U _ ε hε
  have hh : ∃ c : Circuit m, run c = U := by
    by_cases h : m = 3
    · subst m
      exact h₃ U
    · obtain ⟨c,_,hc⟩ := elementary (by omega) U
      exact ⟨c,hc⟩
  obtain ⟨c,rfl⟩ := hh
  exact approximate_circuit hG c ε hε

/-- The finite local libraries are chosen once and do not depend on
the target, the register size or the requested error. -/
theorem exists_local :
    ∃ G : Alphabet, Closed G ∧ LocalDense G ∧ ∀ k, k ≠ 1 → k ≠ 2 → G k = ∅ := by
  choose s hs using DenseLibrary.exists_local_library
  have hc : Closed s := fun k => (hs k).1
  have hd : LocalDense s := fun k _ => (hs k).2
  refine ⟨restrict s, restrict_closed hc, restrict_dense hd, ?_⟩
  intro k hk hk'
  simp [restrict, hk, hk']

/-- A single inverse-closed alphabet is dense in the circuit operators
on any number of wires, including their global phases. -/
theorem exists_circuit_library :
    ∃ G : Alphabet, Closed G ∧
      (∀ k, k ≠ 1 → k ≠ 2 → G k = ∅) ∧
      ∀ (m : ℕ) (d : Circuit m) (ε : ℝ), 0 < ε →
        ∃ C : Circuit m, Allowed G C ∧
          ∀ x : Space m, ‖x‖ = 1 → ‖run C x - run d x‖ ≤ ε := by
  obtain ⟨G,hc,hd,hs⟩ := exists_local
  exact ⟨G,hc,hs,fun _ => approximate_circuit hd⟩

/-- Stronger than the required special-unitary density. The witness is
supported only on one- and two-qubit gates. -/
theorem exists_full :
    ∃ G : Alphabet, Closed G ∧
      (∀ k, k ≠ 1 → k ≠ 2 → G k = ∅) ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ U : UnitaryOn m, ∀ ε : ℝ, 0 < ε →
        ∃ C : Circuit m, Allowed G C ∧
          ∀ x : Space m, ‖x‖ = 1 → ‖run C x - U x‖ ≤ ε := by
  obtain ⟨G,hc,hs,hd⟩ := exists_circuit_library
  refine ⟨G,hc,hs,?_⟩
  intro m hm hm' U ε hε
  have hh : ∃ c : Circuit m, run c = U := by
    by_cases h : m = 3
    · subst m
      obtain ⟨c,_,he⟩ := ExactThree.exact_three U
      exact ⟨c,he⟩
    · obtain ⟨c,_,he⟩ := elementary (by omega) U
      exact ⟨c,he⟩
  obtain ⟨c,rfl⟩ := hh
  exact hd m c ε hε

/-- The hypotheses on an inverse-closed finite universal alphabet in A.6
have a witness in the physical model. -/
theorem exists_library : ∃ G : Alphabet, Closed G ∧ Universal G := by
  obtain ⟨G,hc,_,hd⟩ := exists_full
  exact ⟨G,hc,fun m hm hm' U _ => hd m hm hm' U⟩

end FourierSchur.DensePhysical

end
end

-- Synthesis
section

/-! # Ancilla-free exact synthesis on any positive number of wires

The one-wire case is elementary. Split off the last wire, concentrate each
block conditioned on that wire, and concentrate the remaining two amplitudes.
A conjugated selective phase then sends a column to its target and fixes every
previously aligned column, as in the three-wire construction in ExactThree.
-/
set_option autoImplicit false
noncomputable section
open FourierSchur.Model FourierSchur.Control
open FourierSchur.ExactThree (zeroBits ket ket_inner vector_unitary label label_iff phase_factor)
namespace FourierSchur.Synthesis
variable {n : ℕ}

def budget (n : ℕ) : ℕ := 45 ^ (n - 1)

theorem budget_pos (n : ℕ) : 0 < budget n := by unfold budget; positivity

theorem budget_succ (hn : 0 < n) : budget (n+1) = budget n * 45 := by
  unfold budget
  rw [← pow_succ, show n+1-1 = n-1+1 by omega]

theorem pack_swap (u : Bits n) (v : Bits 1) :
    pack (last n) u v = pack (flat n 1) v u := by
  funext i
  obtain ⟨j,rfl⟩ := (flat n 1).surjective i
  cases j with
  | inl j =>
    rw [pack_left (flat n 1)]
    exact pack_right (last n) u v j
  | inr j =>
    rw [pack_right (flat n 1)]
    exact pack_left (last n) u v j

theorem split_swap (ψ : Space (n+1)) (u : Bits n) (v : Bits 1) :
    split (last n) ψ u v = split (flat n 1) ψ v u := by
  rw [split_pack,split_pack,pack_swap]

theorem pack_zero (n : ℕ) :
    pack (last n) (zeroBits n) (zeroBits 1) = zeroBits (n+1) := by
  funext i
  obtain ⟨j,rfl⟩ := (last n).surjective i
  cases j with
  | inl j => exact pack_left (last n) _ _ j
  | inr j => exact pack_right (last n) _ _ j

theorem packed_zero (v : Bits 1) (u : Bits n) :
    pack (flat n 1) v u = zeroBits (n+1) ↔ v 0 = false ∧ u = zeroBits n := by
  constructor
  · intro h
    constructor
    · rw [← pack_right (flat n 1) v u 0, h]
      rfl
    · funext j
      rw [← pack_left (flat n 1) v u j, h]
      rfl
  · rintro ⟨hv,rfl⟩
    rw [← pack_swap]
    exact (label_iff.mpr hv) ▸ pack_zero n

theorem parallel (c : Bits 1 → Circuit n) (hc : ∀ i, (c i).length ≤ budget n) :
    ∃ d : Circuit (n+1), d.length ≤ 44 * budget n ∧
      ∀ (ψ : Space (n+1)) (v : Bits 1),
        split (flat n 1) (run d ψ) v = run (c v) (split (flat n 1) ψ v) := by
  obtain ⟨u,hu,h⟩ := controlled_circuit (c (label false)) false
  obtain ⟨w,hw,h'⟩ := controlled_circuit (c (label true)) true
  refine ⟨u ++ w, ?_, ?_⟩
  · rw [List.length_append]
    have hf := hc (label false)
    have ht := hc (label true)
    omega
  · intro ψ v
    rw [run_append, h', h]
    cases hv : v 0 <;> simp [label_iff.mpr hv]

theorem concentrate (hn : 0 < n) (ψ : Space n) :
    ∃ c : Circuit n, c.length ≤ budget n ∧
      ∀ i, i ≠ zeroBits n → run c ψ i = 0 := by
  change 1 ≤ n at hn
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨U,hU⟩ := vector_unitary ψ
    obtain ⟨c,hc,hr⟩ := elementary (.inl rfl) U
    exact ⟨c, by rw [hc]; exact budget_pos 1, by rw [hr]; exact hU⟩
  | succ m hm ih =>
    choose c hc h using fun v => ih (split (flat m 1) ψ v)
    obtain ⟨d,hd,h'⟩ := parallel c hc
    have off : ∀ u, u ≠ zeroBits m → split (last m) (run d ψ) u = 0 := by
      intro u hu
      apply PiLp.ext
      intro v
      rw [split_swap, h']
      exact h v u hu
    obtain ⟨V,hV⟩ := vector_unitary (split (last m) (run d ψ) (zeroBits m))
    let g : Gate (m+1) := ⟨1,.inl rfl,m,last m,V⟩
    refine ⟨d ++ [g], ?_, ?_⟩
    · rw [List.length_append, List.length_singleton, budget_succ hm]
      have := budget_pos m
      omega
    intro i hi
    obtain ⟨⟨u,v⟩,huv⟩ := (splitBits (last m)).symm.surjective i
    change pack (last m) u v = i at huv
    subst i
    rw [run_append,← split_pack]
    change split (last m) (extend (last m) V (run d ψ)) u v = 0
    rw [extend_block]
    by_cases hu : u = zeroBits m
    · subst u
      apply hV
      exact fun hv => hi (hv ▸ pack_zero m)
    · rw [off u hu,map_zero]
      rfl

theorem single_phase (hn : 0 < n) (r : ℂ) (hr : ‖r‖ = 1) :
    ∃ c : Circuit n, c.length ≤ budget n ∧
      ∀ (ψ : Space n) (i : Bits n),
        run c ψ i = if i = zeroBits n then r * ψ i else ψ i := by
  change 1 ≤ n at hn
  induction n, hn using Nat.le_induction with
  | base =>
    let V : UnitaryOn 1 := LinearIsometryEquiv.piLpCongrRight 2 fun x : Bits 1 =>
      if x = zeroBits 1 then scalar r hr else .refl ℂ ℂ
    obtain ⟨c,hc,h⟩ := elementary (.inl rfl) V
    refine ⟨c, by rw [hc]; exact budget_pos 1, ?_⟩
    intro ψ i
    rw [h]
    change (if i = zeroBits 1 then scalar r hr else LinearIsometryEquiv.refl ℂ ℂ) (ψ i) = _
    split_ifs <;> rfl
  | succ m hm ih =>
    obtain ⟨c,hc,h⟩ := ih
    obtain ⟨d,hd,h'⟩ := controlled_circuit c false
    refine ⟨d, by rw [budget_succ hm]; omega, ?_⟩
    intro ψ i
    obtain ⟨⟨v,u⟩,hi⟩ := (splitBits (flat m 1)).symm.surjective i
    change pack (flat m 1) v u = i at hi
    subst i
    simp only [packed_zero, ← split_pack, h']
    by_cases hv : v 0 = false <;> simp [hv,h]

theorem equal_coordinate_norm (x y : Space n) (i : Bits n)
    (he : ‖x‖ = ‖y‖) (h : ∀ j, j ≠ i → x j = y j) : ‖x i‖ = ‖y i‖ := by
  have ha := congrArg (fun r : ℝ => r^2) he
  change ‖x‖ ^ 2 = ‖y‖ ^ 2 at ha
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => ‖y j‖ ^ 2) (Finset.mem_univ i)] at ha
  have hb : (∑ j ∈ Finset.univ.erase i, ‖x j‖^2) =
      ∑ j ∈ Finset.univ.erase i, ‖y j‖^2 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [h j (Finset.mem_erase.mp hj).1]
  rw [hb] at ha
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (add_right_cancel ha)

theorem agree_orthogonal (x y z : Space n) (i : Bits n) (hne : x ≠ y)
    (h : ∀ j, j ≠ i → x j = y j) (hz : inner ℂ x z = inner ℂ y z) : z i = 0 := by
  have hi : x i ≠ y i := by
    intro e
    apply hne
    apply PiLp.ext
    intro j
    exact if hj : j = i then hj ▸ e else h j hj
  have hd : x - y = EuclideanSpace.single i (x i - y i) := by
    apply PiLp.ext
    intro j
    by_cases hj : j = i
    · subst j
      simp
    · simp [h j hj,hj]
  have h0 : inner ℂ (x-y) z = 0 := by rw [inner_sub_left,hz,sub_self]
  rw [hd,EuclideanSpace.inner_single_left,mul_eq_zero,map_eq_zero] at h0
  exact h0.resolve_left (sub_ne_zero.mpr hi)

/-- The corrective unitary sends x to y and is the identity on (x−y)ᗮ. -/
theorem align (hn : 0 < n) (x y : Space n) (he : ‖x‖ = ‖y‖) :
    ∃ c : Circuit n, c.length ≤ 45^n ∧ run c x = y ∧
      ∀ z : Space n, inner ℂ x z = inner ℂ y z → run c z = z := by
  by_cases hxy : x = y
  · exact ⟨[],Nat.zero_le _,hxy,fun _ _ => rfl⟩
  obtain ⟨p,hp,h⟩ := concentrate hn (x-y)
  have he' : ‖run p x‖ = ‖run p y‖ := by rw [LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map,he]
  have hc : ∀ j, j ≠ zeroBits n → run p x j = run p y j := by
    intro j hj
    have hj' := h j hj
    rw [map_sub,PiLp.sub_apply,sub_eq_zero] at hj'
    exact hj'
  obtain ⟨r,hr,hxy'⟩ := phase_factor (equal_coordinate_norm _ _ _ he' hc)
  obtain ⟨q,hq,hq'⟩ := single_phase hn r hr
  refine ⟨p ++ q ++ dagger p, ?_, ?_, ?_⟩
  · rw [List.length_append,List.length_append,dagger_cost]
    have hB : 45^n = budget n * 45 := by
      rw [budget, ← pow_succ, Nat.sub_add_cancel hn]
    omega
  · rw [run_append,run_append,run_dagger,LinearIsometryEquiv.symm_apply_eq]
    apply PiLp.ext
    intro i
    rw [hq']
    split_ifs with hi
    · subst i
      exact hxy'
    · exact hc i hi
  · intro z hz
    have hz' : inner ℂ (run p x) (run p z) = inner ℂ (run p y) (run p z) := by
      rw [LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map,hz]
    have hi := agree_orthogonal _ _ _ _ ((run p).injective.ne hxy) hc hz'
    rw [run_append,run_append,run_dagger,LinearIsometryEquiv.symm_apply_eq]
    apply PiLp.ext
    intro i
    rw [hq']
    split_ifs with h0
    · subst i
      rw [hi,mul_zero]
    · rfl

theorem align_columns (hn : 0 < n) (U : UnitaryOn n) (s : Finset (Bits n)) :
    ∃ c : Circuit n, c.length ≤ 45^n*s.card ∧
      ∀ i ∈ s, run c (U (ket i)) = ket i := by
  induction s using Finset.induction with
  | empty => exact ⟨[],Nat.zero_le _,by simp⟩
  | insert i s hi ih =>
    obtain ⟨c,hc,h⟩ := ih
    have he : ‖run c (U (ket i))‖ = ‖ket i‖ := by
      rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
    obtain ⟨p,hp,hpi,hfix⟩ := align hn _ _ he
    refine ⟨c ++ p, ?_, ?_⟩
    · rw [List.length_append,Finset.card_insert_of_notMem hi, Nat.mul_succ]
      omega
    · intro j hj
      rw [run_append]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hpi
      · rw [h j hj]
        apply hfix
        have h0 := (run c).inner_map_map (U (ket i)) (U (ket j))
        rw [h j hj,LinearIsometryEquiv.inner_map_map] at h0
        exact h0

/-- Every unitary on at least one qubit has an exact ancilla-free decomposition. -/
theorem exact_bound (hn : 0 < n) (U : UnitaryOn n) :
    ∃ c : Circuit n, c.length ≤ 90^n ∧ run c = U := by
  obtain ⟨c,hc,h⟩ := align_columns hn U Finset.univ
  refine ⟨dagger c,?_,?_⟩
  · rw [dagger_cost]
    have he : (Finset.univ : Finset (Bits n)).card = 2^n := by simp [Bits]
    rw [he, ← mul_pow] at hc
    exact hc
  · rw [run_dagger]
    apply LinearIsometryEquiv.ext
    intro ψ
    apply (run c).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    apply PiLp.ext
    intro i
    have h0 := (run c).inner_map_map (U (ket i)) (U ψ)
    rw [h i (Finset.mem_univ _),LinearIsometryEquiv.inner_map_map,ket_inner,ket_inner] at h0
    exact h0.symm

theorem arbitrary (hn : 0 < n) (U : UnitaryOn n) :
    ∃ c : Circuit n, c.length ≤ 256^n ∧ run c = U := by
  obtain ⟨c,hc,h⟩ := exact_bound hn U
  exact ⟨c,hc.trans (Nat.pow_le_pow_left (by decide : 90 ≤ 256) n),h⟩

end FourierSchur.Synthesis

end
end

-- Obstruction
section

/-! A computability obstruction to the literal arbitrary-library reading of A.6. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Obstruction
open Model PhaseTwist Library TwistedLibrary Amplitude
open scoped Classical

/-- Exclude all ratios that would permit a machine-described word of nonzero
amplitude, allowing any finite number of clean ancillas and any finite cost. -/
def exceptional (G : Alphabet) : Set ℂ :=
  ⋃ a : ℕ, (fun p : UnitaryOn (1+a) × Circuit (1+a) => amp p.1 / amp (run p.2)) ''
    (Coded.coded (1+a) ×ˢ {C : Circuit (1+a) | Allowed G C})

theorem exceptional_countable (G : Alphabet) : (exceptional G).Countable := by
  exact Set.countable_iUnion fun a =>
    ((Coded.countable (1+a)).prod (words_countable G (1+a))).image _

theorem exists_phase (G : Alphabet) : ∃ z : Circle, (z : ℂ) ∉ exceptional G := by
  by_contra! hall
  have hc : (Set.Icc (0:ℝ) 1).Countable := by
    have hm : Set.MapsTo Circle.exp (Set.Icc (0:ℝ) 1)
        ((fun z : Circle => (z : ℂ)) ⁻¹' exceptional G) := fun x _ => hall _
    exact hm.countable_of_injOn (Circle.exp_injOn_Icc (by linarith [Real.pi_gt_three]))
      ((exceptional_countable G).preimage Subtype.val_injective)
  simp at hc
  exact (not_le_of_gt zero_lt_one) hc

theorem exceptional_of_nonzero {G : Alphabet} {z : Circle} {a : ℕ} {C : Circuit (1+a)}
    (hG : Allowed (changeBasis z G) C) (hc : run C ∈ Coded.coded (1+a))
    (hne : amp (run C) ≠ 0) : (z : ℂ) ∈ exceptional G := by
  let D := C.map (onGate z⁻¹)
  have hd : Allowed G D := by
    simpa only [change_inv] using allowed_change z⁻¹ hG
  have he : amp (run C) = (z : ℂ) * amp (run D) := by
    simpa only [D, untwist_circuit] using amp_change z D
  have hn : amp (run D) ≠ 0 := fun h => hne (by rw [he,h,mul_zero])
  exact Set.mem_iUnion.mpr ⟨a, ⟨(run C,D), ⟨hc,hd⟩, (div_eq_iff hn).mpr he⟩⟩

/-- No designated machine can print descriptions for *any* successful word. -/
def BlocksFlip (G : Alphabet) : Prop :=
  ∀ a : ℕ, ∀ C : Circuit (1+a), Allowed G C → run C ∈ Coded.coded (1+a) →
    ∀ δ : ℝ, δ < 1 → ¬ approximates C δ

theorem twist_obstruction (G : Alphabet) :
    ∃ z : Circle, BlocksFlip (changeBasis z G) := by
  obtain ⟨z,hz⟩ := exists_phase G
  exact ⟨z, fun _ C hG hc _ hδ ha =>
    hz (exceptional_of_nonzero hG hc (necessary C hδ ha))⟩

theorem bad_of_good {G : Alphabet} (hc : Closed G) (hu : Universal G) :
    ∃ H : Alphabet, Closed H ∧ Universal H ∧ BlocksFlip H := by
  obtain ⟨z,hz⟩ := twist_obstruction G
  exact ⟨changeBasis z G, closed_change z hc, universal_change z hu, hz⟩

theorem no_uniform {G : Alphabet} (hb : BlocksFlip G)
    {ι : Type} {params : Computability.Encoding ι Bool}
    {aux : ι → ℕ} {family : ∀ x, Circuit (1+aux x)}
    (hu : Generation.Uniform params (fun x => 1+aux x) family) (x : ι)
    (hg : Allowed G (family x)) {δ : ℝ} (hδ : δ < 1) :
    ¬ approximates (family x) δ := by
  exact hb _ _ hg (Coded.uniform_mem hu x) _ hδ

end FourierSchur.Obstruction

end
end

-- Synthesis Failure
section

/-! A.6, with the uniformity requirement from Definition 2.1. We test
the conclusion on a constant one-gate target, at error 1/4. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SynthesisFailure
open Model Library Amplitude Obstruction TwistedLibrary

def Supported (G : Alphabet) : Prop := ∀ k, k ≠ 1 → k ≠ 2 → G k = ∅

theorem exists_obstruction :
    ∃ G : Alphabet, Supported G ∧ Closed G ∧ Universal G ∧ BlocksFlip G := by
  obtain ⟨G,hc,hs,hd⟩ := DensePhysical.exists_full
  have hu : Universal G := fun n hn hl U _ => hd n hn hl U
  obtain ⟨z,hz⟩ := twist_obstruction G
  refine ⟨_,?_,closed_change z hc,universal_change z hu,hz⟩
  intro k h1 h2
  simp [changeBasis, hs k h1 h2]

/-- Allow arbitrary circuit length, arbitrary ancilla count, and
a fresh machine just for this input. -/
def CanSynthesizeFlip (G : Alphabet) : Prop :=
  ∃ (a : ℕ) (C : Circuit (1+a)), Allowed G C ∧
    Generation.Uniform FlipTM.unitParams (fun _ => 1+a) (fun _ => C) ∧
    approximates C (1/4)

theorem cannot_synthesize {G : Alphabet} (hb : BlocksFlip G) :
    ¬ CanSynthesizeFlip G := by
  rintro ⟨a,C,hg,hu,ha⟩
  exact hb a C hg (Coded.uniform_mem hu ()) (1/4) (by norm_num) ha

/-- All premises on the target and the alphabet hold simultaneously.
The target needs exactly one elementary gate. -/
theorem counterexample :
    Flip.circuit.length = 1 ∧
    Generation.Uniform FlipTM.unitParams (fun _ => 1) (fun _ => Flip.circuit) ∧
    (∀ p, Generation.Describes p Flip.gate (Flip.description p)) ∧
    (0 < (1/4:ℝ) ∧ (1/4:ℝ) < 1/2) ∧
    ∃ G : Alphabet, Supported G ∧ Closed G ∧ Universal G ∧ ¬ CanSynthesizeFlip G := by
  obtain ⟨G,hs,hc,hu,hb⟩ := exists_obstruction
  exact ⟨Flip.circuit_length, FlipTM.uniform, Flip.describes, by norm_num,
    G,hs,hc,hu,cannot_synthesize hb⟩

theorem not_for_every_library :
    ¬ (∀ G : Alphabet, Supported G → Closed G → Universal G → CanSynthesizeFlip G) := by
  obtain ⟨_,_,_,_,G,hs,hc,hu,h⟩ := counterexample
  exact fun hall => h (hall G hs hc hu)

end FourierSchur.SynthesisFailure

end
end

-- Labels
section

/-! For gate labels alone, a single machine working to all precisions
can succeed at only one twist of a fixed library. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Labels
open Model Model.Generation PhaseTwist Library TwistedLibrary Amplitude Obstruction
open SynthesisFailure

abbrev Word (G : Alphabet) := Σ a : ℕ, {C : Circuit (1+a) // Allowed G C}
abbrev Decoder (G : Alphabet) := Tape → Word G
variable {G : Alphabet}

def success (d : Decoder G) (R : Tape → Tape → Prop) : Set Circle :=
  {z | ∀ n : ℕ, ∃ t : Tape, R (unsigned n) t ∧
      approximates ((d t).2.val.map (onGate z)) (1 / ((n:ℝ) + 3))}

theorem unphase {z : Circle} {δ : ℝ} {a : ℕ} (C : Circuit (1+a))
    (h : approximates (C.map (onGate z)) δ) :
    ‖amp (run C) - (↑z⁻¹ : ℂ)‖ ≤ δ := by
  have he := h (Toffoli.basis (fun _ => false)) (by simp [Toffoli.basis])
  change ‖run _ (input a) -
    clean 1 a (run Flip.circuit (Toffoli.basis (fun _ => false)))‖ ≤ δ at he
  rw [Flip.run_circuit, Flip.flip_zero] at he
  let U := run (C.map (onGate z))
  have hb := (sample_bound (U (input a) - output a)).trans he
  have hs : sample (U (input a) - output a) = amp U - sample (output a) := by
    unfold amp sample
    rw [map_sub]
    rfl
  rw [hs, sample_output] at hb
  have hm : (z:ℂ) * (↑z⁻¹ : ℂ) = 1 := by simp
  rw [← one_mul ‖_‖, ← Circle.norm_coe z, ← norm_mul, mul_sub, hm, ← amp_change]
  exact hb

theorem unique (d : Decoder G) {R : Tape → Tape → Prop} (hr : R ∈ MachineCount.graphs) :
    (success d R).Subsingleton := by
  intro z hz w hw
  have he : (↑z⁻¹ : ℂ) = (↑w⁻¹ : ℂ) := by
    by_contra hne
    let D := ‖(↑z⁻¹ : ℂ) - (↑w⁻¹ : ℂ)‖
    have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n,hn⟩ := exists_nat_gt (2/D)
    obtain ⟨t,ht,ht'⟩ := hz n
    obtain ⟨s,hs,hs'⟩ := hw n
    obtain rfl := MachineCount.graph_functional hr ht hs
    have ha := unphase _ ht'
    have hb := unphase _ hs'
    rw [norm_sub_rev] at ha
    have hle : D ≤ 2 / (n+3:ℝ) := by
      rw [show (2:ℝ) = 1+1 by norm_num, add_div]
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ha hb)
    have hlt : 2 / (n+3:ℝ) < D := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [(div_lt_iff₀ hD).mp hn]
    exact (not_lt_of_ge hle) hlt
  exact inv_injective (Subtype.ext he)

theorem both_fail (hc : Closed G) (hu : Universal G) (d : Decoder G) :
    ∃ z : Circle, Closed (changeBasis z G) ∧ Universal (changeBasis z G) ∧
      BlocksFlip (changeBasis z G) ∧ ∀ R ∈ MachineCount.graphs, z ∉ success d R := by
  let S := ⋃ R ∈ MachineCount.graphs, success d R
  have hs : S.Countable :=
    MachineCount.countable_graphs.biUnion (fun _ h => (unique d h).countable)
  have ht := hs.union ((exceptional_countable G).preimage Subtype.val_injective)
  obtain ⟨z,hz⟩ : ∃ z : Circle, z ∉ S ∪ (fun z : Circle => (z : ℂ)) ⁻¹' exceptional G := by
    by_contra! hall
    have hm : Set.MapsTo Circle.exp (Set.Icc (0:ℝ) 1)
        (S ∪ (fun z : Circle => (z : ℂ)) ⁻¹' exceptional G) := fun x _ => hall _
    have hi := hm.countable_of_injOn (Circle.exp_injOn_Icc (by linarith [Real.pi_gt_three])) ht
    simp at hi
    exact (not_le_of_gt zero_lt_one) hi
  refine ⟨z, closed_change z hc, universal_change z hu, ?_, ?_⟩
  · intro a C hG hC δ hδ ha
    exact hz (.inr (exceptional_of_nonzero hG hC (necessary C hδ ha)))
  · intro R hR h
    exact hz (.inl (Set.mem_iUnion.mpr ⟨R,Set.mem_iUnion.mpr ⟨hR,h⟩⟩))

end FourierSchur.Labels

end
end

-- Normalize Det
section

/-!
# Determinant normalization for the gate library in A.6

Choose a phase independently for each local gate. The placement on an
arbitrary set of wires multiplies every inactive block by that same phase.
The product of these phases therefore works on the entire input space.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.SpecialNormalize
open Model Library
open scoped Classical

variable {n : ℕ}

theorem det_norm (U : UnitaryOn n) :
    ‖LinearMap.det U.toLinearEquiv.toLinearMap‖ = 1 := by
  rw [← LinearMap.normDet_eq_norm_det]
  exact U.toLinearIsometry.normDet_eq_one

theorem phase_exists (U : UnitaryOn n) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      z ^ Module.finrank ℂ (Space n) * LinearMap.det U.toLinearEquiv.toLinearMap = 1 := by
  have hd : 0 < Module.finrank ℂ (Space n) := by
    rw [finrank_euclideanSpace]
    exact Fintype.card_pos
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq
    (LinearMap.det U.toLinearEquiv.toLinearMap)⁻¹ hd
  refine ⟨z,?_,?_⟩
  · apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hd.ne').mp
    rw [← norm_pow,hz,norm_inv,det_norm,inv_one]
  · rw [hz,inv_mul_cancel₀]
    exact norm_ne_zero_iff.mp ((det_norm U).trans_ne one_ne_zero)

def phase (U : UnitaryOn n) : ℂ := Classical.choose (phase_exists U)

theorem phase_unit (U : UnitaryOn n) : ‖phase U‖ = 1 := by
  exact (Classical.choose_spec (phase_exists U)).1

def normalized (U : UnitaryOn n) : UnitaryOn n :=
  LinearIsometryEquiv.ofSurjective
    ({ toLinearMap := phase U • U.toLinearEquiv.toLinearMap
       norm_map' := by
         intro x
         change ‖phase U • U x‖ = ‖x‖
         rw [norm_smul, phase_unit, one_mul, LinearIsometryEquiv.norm_map] } :
       Space n →ₗᵢ[ℂ] Space n)
    (by
      intro y
      refine ⟨U.symm ((phase U)⁻¹ • y),?_⟩
      change phase U • U (U.symm ((phase U)⁻¹ • y)) = y
      rw [LinearIsometryEquiv.apply_symm_apply, smul_inv_smul₀]
      exact norm_ne_zero_iff.mp ((phase_unit U).trans_ne one_ne_zero))

theorem normalized_apply (U : UnitaryOn n) (x : Space n) :
    normalized U x = phase U • U x := by
  rfl

theorem normalized_det (U : UnitaryOn n) :
    LinearMap.det (normalized U).toLinearEquiv.toLinearMap = 1 := by
  change LinearMap.det (phase U • U.toLinearEquiv.toLinearMap) = 1
  rw [LinearMap.det_smul]
  exact (Classical.choose_spec (phase_exists U)).2

theorem normalized_symm_det (U : UnitaryOn n) :
    LinearMap.det (normalized U).symm.toLinearEquiv.toLinearMap = 1 := by
  have h := LinearEquiv.det_mul_det_symm (normalized U).toLinearEquiv
  rw [normalized_det, one_mul] at h
  exact h

def library (G : Alphabet) : Alphabet := fun k =>
  (G k).image normalized ∪ (G k).image (fun U => (normalized U).symm)

theorem supported {G : Alphabet} (hs : SynthesisFailure.Supported G) :
    SynthesisFailure.Supported (library G) := by
  intro k hk hl
  simp [library, hs k hk hl]

theorem closed (G : Alphabet) : Closed (library G) := by
  intro k U h
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨V,hV,rfl⟩)
  · obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp h
    rw [LinearIsometryEquiv.symm_symm]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨V,hV,rfl⟩)

theorem special (G : Alphabet) (k : ℕ) (U : UnitaryOn k) (h : U ∈ library G k) :
    LinearMap.det U.toLinearEquiv.toLinearMap = 1 := by
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨V,_,rfl⟩ := Finset.mem_image.mp h
    exact normalized_det V
  · obtain ⟨V,_,rfl⟩ := Finset.mem_image.mp h
    exact normalized_symm_det V

def onGate (g : Gate n) : Gate n := {g with U := normalized g.U}

theorem onGate_act (g : Gate n) (x : Space n) :
    (onGate g).act x = phase g.U • g.act x := by
  change extend g.wires (normalized g.U) x = phase g.U • extend g.wires g.U x
  apply (split g.wires).injective
  apply PiLp.ext
  intro r
  rw [map_smul, PiLp.smul_apply, extend_block, extend_block, normalized_apply]

theorem allowed {G : Alphabet} {C : Circuit n} (hc : Allowed G C) :
    Allowed (library G) (C.map onGate) := by
  intro g hg
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f.U,hc f hf,rfl⟩)

theorem same_length (C : Circuit n) : (C.map onGate).length = C.length := by
  exact List.length_map onGate

theorem run_phase (C : Circuit n) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x : Space n, run (C.map onGate) x = z • run C x := by
  induction C with
  | nil => exact ⟨1,norm_one,fun x => (one_smul ℂ (run [] x)).symm⟩
  | cons g gs ih =>
    obtain ⟨z,hz,h⟩ := ih
    refine ⟨z * phase g.U, by rw [norm_mul,hz,phase_unit,one_mul],?_⟩
    intro x
    change run (gs.map onGate) ((onGate g).act x) = (z * phase g.U) • run gs (g.act x)
    rw [h, onGate_act, map_smul, smul_smul]

theorem normalize {G : Library.Alphabet} (hs : SynthesisFailure.Supported G) :
    ∃ H : Library.Alphabet, SynthesisFailure.Supported H ∧ Library.Closed H ∧
      (∀ k, ∀ U ∈ H k, LinearMap.det U.toLinearEquiv.toLinearMap = 1) ∧
      ∀ (n : ℕ) (C : Model.Circuit n), Library.Allowed G C →
        ∃ (D : Model.Circuit n) (z : ℂ), Library.Allowed H D ∧ ‖z‖ = 1 ∧
          ∀ x : Model.Space n, Model.run D x = z • Model.run C x := by
  refine ⟨library G, supported hs, closed G, special G, ?_⟩
  intro n C hc
  obtain ⟨z,hz,h⟩ := run_phase C
  exact ⟨C.map onGate,z,allowed hc,hz,h⟩

end FourierSchur.SpecialNormalize

end
end

-- All Widths
section

/-! The obstruction holds even for dense generation of U(2^n) for every n ≥ 1. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.AllWidths
open Model Library PhaseTwist TwistedLibrary Amplitude Obstruction SynthesisFailure

def Full (G : Alphabet) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ U : UnitaryOn n, ∀ ε : ℝ, 0 < ε →
    ∃ C : Circuit n, Allowed G C ∧ ∀ x : Space n, ‖x‖ = 1 → ‖run C x - U x‖ ≤ ε

theorem base : ∃ G : Alphabet, Supported G ∧ Closed G ∧ Full G := by
  obtain ⟨G,hc,hs,hd⟩ := DensePhysical.exists_circuit_library
  refine ⟨G,hs,hc,?_⟩
  intro n hn U ε hε
  obtain ⟨C,_,rfl⟩ := Synthesis.exact_bound hn U
  exact hd n C ε hε

theorem stable {G : Alphabet} (z : Circle) (hu : Full G) : Full (changeBasis z G) := by
  intro n hn U ε hε
  obtain ⟨C,hC,ha⟩ := hu n hn (twist z⁻¹ U) ε hε
  refine ⟨_,allowed_change z hC, ?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := (diag z n).surjective x
  rw [LinearIsometryEquiv.norm_map] at hx
  have he : U (diag z n y) = diag z n (twist z⁻¹ U y) := by
    simp [twist, diag_inv]
  rw [onCircuit, he, ← map_sub, LinearIsometryEquiv.norm_map]
  exact ha y hx

theorem counterexample :
    ∃ G : Alphabet, Supported G ∧ Closed G ∧ Full G ∧ BlocksFlip G ∧ ¬ CanSynthesizeFlip G := by
  obtain ⟨G,hs,hc,hf⟩ := base
  obtain ⟨z,hz⟩ := twist_obstruction G
  refine ⟨_,?_,closed_change z hc,stable z hf,hz,cannot_synthesize hz⟩
  intro k h1 h2
  simp [changeBasis, hs k h1 h2]

theorem label_counterexample :
    ∃ G : Alphabet, Supported G ∧ Closed G ∧ Full G ∧
      ∀ d : Labels.Decoder G, ∃ z : Circle,
        Supported (changeBasis z G) ∧ Closed (changeBasis z G) ∧ Full (changeBasis z G) ∧
        BlocksFlip (changeBasis z G) ∧ ∀ R ∈ MachineCount.graphs, z ∉ Labels.success d R := by
  obtain ⟨G,hs,hc,hf⟩ := base
  refine ⟨G,hs,hc,hf,?_⟩
  intro d
  have hu : Universal G := fun n hn _ U _ => hf n hn U
  obtain ⟨z,hc',_,hb,hr⟩ := Labels.both_fail hc hu d
  refine ⟨z,?_,hc',stable z hf,hb,hr⟩
  intro k h1 h2
  simp [changeBasis, hs k h1 h2]

end FourierSchur.AllWidths

end
end

-- A6
section

/-! The fixed target in the negative instance of A.6. The conclusion
spells out both density and the obstruction on an initialized input.
No restriction on gate count, work space or output precision is used. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.A6
open Model Library

/-- Density even in U(2^n), at all positive widths. For the same library
any uniformly described implementation over its gates has error at least
one on |0⟩, with all ancillas initialized and returned to zero ideally. -/
theorem uniformity_counterexample :
    Flip.circuit.length = 1 ∧
    Generation.Uniform FlipTM.unitParams (fun _ => 1) (fun _ => Flip.circuit) ∧
    (∀ p, Generation.Describes p Flip.gate (Flip.description p)) ∧
    ∃ G : ∀ k : ℕ, Finset (UnitaryOn k),
      (∀ k, k ≠ 1 → k ≠ 2 → G k = ∅) ∧
      (∀ k, ∀ U ∈ G k, U.symm ∈ G k) ∧
      (∀ n : ℕ, 0 < n → ∀ U : UnitaryOn n, ∀ ε : ℝ, 0 < ε →
        ∃ C : Circuit n, (∀ g ∈ C, g.U ∈ G g.active) ∧
          ∀ x : Space n, ‖x‖ = 1 → ‖run C x - U x‖ ≤ ε) ∧
      ∀ (ι : Type) (params : Computability.Encoding ι Bool) (aux : ι → ℕ)
        (C : ∀ i, Circuit (1 + aux i)),
        Generation.Uniform params (fun i => 1 + aux i) C →
        ∀ i, (∀ g ∈ C i, g.U ∈ G g.active) →
        let x : Space 1 := Toffoli.basis (fun _ => false)
        1 ≤ ‖run (C i) (clean 1 (aux i) x) -
             clean 1 (aux i) (run Flip.circuit x)‖ := by
  obtain ⟨G,hs,hc,hf⟩ := AllWidths.base
  obtain ⟨z,hz⟩ := Obstruction.exists_phase G
  refine ⟨Flip.circuit_length, FlipTM.uniform, Flip.describes, _,
    ?_, TwistedLibrary.closed_change z hc, AllWidths.stable z hf, ?_⟩
  · intro k h1 h2
    simp [TwistedLibrary.changeBasis, hs k h1 h2]
  · intro ι params aux C hu i hg
    dsimp only
    rw [Flip.run_circuit, Flip.flip_zero]
    apply le_of_not_gt
    intro h
    have hn := Amplitude.amp_ne_zero (run (C i)) h
    exact hz (Obstruction.exceptional_of_nonzero hg (Coded.uniform_mem hu i) hn)

end FourierSchur.A6

end
end
