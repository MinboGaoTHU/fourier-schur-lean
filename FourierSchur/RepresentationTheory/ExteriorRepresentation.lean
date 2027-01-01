import FourierSchur.Foundations.RegisterBlocks
import Mathlib.RepresentationTheory.Character
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import FourierSchur.Hecke.Reduction
import FourierSchur.Hecke.Algebra
import FourierSchur.RepresentationTheory.CharacterIsomorphism
import Mathlib.Analysis.InnerProductSpace.Adjoint
import FourierSchur.Foundations.GateBounds
import Mathlib.Data.Matrix.Basis
import FourierSchur.RepresentationTheory.RowCut

-- Exterior Representation
section

/-! # Exterior powers of the defining unitary representation (B.7)

Use the increasing-subset basis of the exterior power of ℂᵈ. In that basis
the representing matrix is the matrix of minors. The negative step takes
the contragredient, whose matrix on a unitary input is the complex conjugate.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.ExteriorRepresentation

open scoped Classical
open Matrix FourierSchur.HighestWeight

variable {d r : ℕ}

abbrev Index (d r : ℕ) := ↥(Set.powersetCard (Fin d) r)

def entries (s : Index d r) : Fin r ↪o Fin d := Set.powersetCard.ofFinEmbEquiv.symm s

def wedgeMatrix (r : ℕ) (U : Mat d) : Matrix (Index d r) (Index d r) ℂ :=
  let b := (Pi.basisFun ℂ (Fin d)).exteriorPower r
  LinearMap.toMatrix b b (exteriorPower.map r U.toLin')

theorem wedge_one (d r : ℕ) : wedgeMatrix r (1 : Mat d) = 1 := by
  simp only [wedgeMatrix, Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id]

theorem wedge_mul (r : ℕ) (A B : Mat d) :
    wedgeMatrix r (A * B) = wedgeMatrix r A * wedgeMatrix r B := by
  let b := (Pi.basisFun ℂ (Fin d)).exteriorPower r
  simp only [wedgeMatrix, Matrix.toLin'_mul, exteriorPower.map_comp]
  exact LinearMap.toMatrix_comp b b b _ _

theorem wedge_entry (U : Mat d) (s t : Index d r) :
    wedgeMatrix r U s t = (Matrix.of fun i j => U (entries s j) (entries t i)).det := by
  simp only [wedgeMatrix, LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
    exteriorPower.ιMultiDual_apply_ιMulti, Function.comp_apply, Module.Basis.coord_apply,
    Pi.basisFun_repr, Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
  rfl

theorem wedge_adjoint (r : ℕ) (A : Mat d) :
    wedgeMatrix r Aᴴ = (wedgeMatrix r A)ᴴ := by
  ext s t
  rw [conjTranspose_apply, wedge_entry, wedge_entry, ← det_conjTranspose]
  rfl

def twist (z : ℤ) (A : Mat d) : Mat d := if z = 1 then A else Aᴴᵀ

theorem twist_mul (z : ℤ) (A B : Mat d) : twist z (A * B) = twist z A * twist z B := by
  unfold twist
  split
  · rfl
  · rw [conjTranspose_mul, transpose_mul]

theorem twist_one (d : ℕ) (z : ℤ) : twist z (1 : Mat d) = 1 := by
  simp [twist]

theorem twist_adjoint (z : ℤ) (A : Mat d) : twist z Aᴴ = (twist z A)ᴴ := by
  unfold twist
  split
  · rfl
  · rw [transpose_conjTranspose, conjTranspose_transpose]

def wedgeRep (d r : ℕ) (z : ℤ) : Representation ℂ (unitary (Mat d)) (Index d r → ℂ) where
  toFun U := (wedgeMatrix r (twist z U.val)).toLin'
  map_one' := by
    change (wedgeMatrix r (twist z (1 : Mat d))).toLin' = _
    rw [twist_one, wedge_one, Matrix.toLin'_one]
    rfl
  map_mul' U V := by
    change (wedgeMatrix r (twist z (U.val * V.val))).toLin' = _
    rw [twist_mul, wedge_mul, Matrix.toLin'_mul]
    rfl

theorem wedge_unitary (r : ℕ) (z : ℤ) (U : unitary (Mat d)) :
    Matrix.toLin'.symm (wedgeRep d r z U) ∈ unitary (Matrix (Index d r) (Index d r) ℂ) := by
  change Matrix.toLin'.symm (wedgeMatrix r (twist z U.val)).toLin' ∈ _
  rw [LinearEquiv.symm_apply_apply]
  let W := wedgeMatrix r (twist z U.val)
  change Wᴴ * W = 1 ∧ W * Wᴴ = 1
  have hu : U.valᴴ * U.val = 1 ∧ U.val * U.valᴴ = 1 := U.property
  unfold W
  rw [← wedge_adjoint, ← twist_adjoint, ← wedge_mul, ← wedge_mul,
    ← twist_mul, ← twist_mul, hu.1, hu.2, twist_one, wedge_one]
  exact ⟨rfl,rfl⟩

theorem product_entries (s : Index d r) (x : Fin d → ℂ) :
    (∏ j, x (entries s j)) = ∏ i ∈ s.val, x i := by
  apply Finset.prod_bij (fun j _ => entries s j)
  · intro j _
    exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨j, rfl⟩
  · intro a _ b _ hab
    exact (entries s).injective hab
  · intro i hi
    obtain ⟨j,hj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr hi
    exact ⟨j, Finset.mem_univ _, hj⟩
  · intro j _
    rfl

theorem diagonal_entry (s : Index d r) (x : Fin d → ℂ) :
    wedgeMatrix r (Matrix.diagonal x) s s = ∏ i ∈ s.val, x i := by
  have h : (Matrix.of fun i j => Matrix.diagonal x (entries s j) (entries s i)) =
      Matrix.diagonal (fun j => x (entries s j)) := by
    ext i j
    by_cases he : i = j
    · subst j
      simp
    · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ ((entries s).injective.ne (Ne.symm he)),
        Matrix.diagonal_apply_ne _ he]
  rw [wedge_entry, h, det_diagonal, product_entries]

theorem trace_diagonal (r : ℕ) (z : ℤ) (x : Fin d → ℂ) :
    (wedgeMatrix r (Matrix.diagonal (fun i => x i ^ z))).trace =
      Branching.exterior x z r := by
  have h : ∀ s, s ∈ Branching.subsets d r ↔ s ∈ Set.powersetCard (Fin d) r := by
    simp [Branching.subsets, Set.powersetCard]
  rw [Matrix.trace, Branching.exterior, Finset.sum_subtype _ h]
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.diag_apply, diagonal_entry]
  have hf : (Finset.univ : Finset (Fin d)).filter (fun i => i ∈ s.val) = s.val := by
    ext; simp
  rw [← hf, Finset.prod_filter, hf]
  simp [Branching.bump, apply_ite]

theorem twist_diagonal (z : ℤ) (hz : z = 1 ∨ z = -1) (x : Fin d → ℂ)
    (hx : Matrix.diagonal x ∈ unitary (Mat d)) :
    twist z (Matrix.diagonal x) = Matrix.diagonal (fun i => x i ^ z) := by
  rcases hz with rfl | rfl
  · simp [twist]
  · have hc : star x = fun i => (x i)⁻¹ := by
      have h : (Matrix.diagonal x)ᴴ * Matrix.diagonal x = 1 := hx.1
      rw [diagonal_conjTranspose, diagonal_mul_diagonal] at h
      funext i
      have hi : star x i * x i = 1 := by
        simpa only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] using congrFun (congrFun h i) i
      exact eq_inv_of_mul_eq_one_left hi
    simp [twist, diagonal_conjTranspose, hc]

theorem wedge_character (r : ℕ) (z : ℤ) (hz : z = 1 ∨ z = -1)
    (U : unitary (Mat d)) (x : Fin d → ℂ) (V : unitary (Mat d))
    (h : U.val = V.val * Matrix.diagonal x * V.valᴴ) :
    (wedgeRep d r z).character U = Branching.exterior x z r := by
  have hv : V.valᴴ * V.val = 1 := V.property.1
  have hx : Matrix.diagonal x ∈ unitary (Mat d) := by
    have he : V.valᴴ * U.val * V.val = Matrix.diagonal x := by
      rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, Matrix.one_mul, Matrix.mul_assoc,
        hv, Matrix.mul_one]
    rw [← he]
    exact (star V * U * V).property
  change LinearMap.trace ℂ _ (wedgeMatrix r (twist z U.val)).toLin' = _
  rw [Matrix.trace_toLin'_eq, h, twist_mul, twist_mul, wedge_mul, wedge_mul, trace_mul_cycle,
    ← wedge_mul, ← twist_mul, hv, twist_one, wedge_one, Matrix.one_mul,
    twist_diagonal z hz x hx, trace_diagonal]

theorem wedge_transpose (r : ℕ) (A : Mat d) :
    wedgeMatrix r Aᵀ = (wedgeMatrix r A)ᵀ := by
  ext s t
  rw [transpose_apply, wedge_entry, wedge_entry, ← det_transpose]
  rfl

theorem wedge_dual_equiv (d r : ℕ) :
    Nonempty ((wedgeRep d r (-1)).Equiv (wedgeRep d r 1).dual) := by
  let b := Pi.basisFun ℂ (Index d r)
  refine ⟨Representation.Equiv.mk b.toDualEquiv ?_⟩
  intro U
  refine b.ext fun s => b.ext fun t => ?_
  change b.toDual ((wedgeMatrix r (twist (-1) U.val)).toLin' (b s)) (b t) =
    b.toDual (b s) ((wedgeMatrix r (twist 1 U.valᴴ)).toLin' (b t))
  rw [Module.Basis.toDual_apply_left, Module.Basis.toDual_apply_right]
  simp [b, twist, Matrix.toLin'_apply, wedge_transpose]

theorem wedge_dual_character (r : ℕ) (U : unitary (Mat d)) (x : Fin d → ℂ)
    (V : unitary (Mat d)) (h : U.val = V.val * Matrix.diagonal x * V.valᴴ) :
    (wedgeRep d r 1).dual.character U = Branching.exterior x (-1) r := by
  obtain ⟨e⟩ := wedge_dual_equiv d r
  rw [← Representation.char_iso e]
  exact wedge_character r (-1) (Or.inr rfl) U x V h

end FourierSchur.ExteriorRepresentation

end
end

-- Hecke Tensor
section

/-!
# Appendix D.2. The defining tensor representation

Generators act on word amplitudes. We implement the deformation argument
by spectral projectors for an arbitrary diagonal weight, allowing repeated
and zero eigenvalues. The base point is the exact Schur basis at t = 1.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckeTensor
open Tableaux Matrix

abbrev Mat (k d : ℕ) := Matrix (Word k d) (Word k d) ℂ
variable {t : ℝ} {k d : ℕ}

def family (t : ℝ) (k d : ℕ) (u : ℕ) : Mat k d :=
  if h : u+1 < k then
    LinearMap.toMatrix' (Hecke.tensor (t:ℂ) (⟨u,by omega⟩ : Fin k) ⟨u+1,h⟩)
  else 1

theorem family_adj (t : ℝ) (d : ℕ) {i j : Fin k} (h : i.val+1 = j.val) :
    family t k d i.val = LinearMap.toMatrix' (Hecke.tensor (t:ℂ) i j) := by
  rw [family, dif_pos (show i.val+1 < k by omega)]
  have he : (⟨i.val+1,by omega⟩ : Fin k) = j := Fin.ext h
  rw [he]

theorem relations (ht : 0 < t) (k d : ℕ) :
    HeckeReduction.Relations k ((t-t⁻¹ : ℝ) : ℂ) (family t k d) := by
  have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  constructor
  · intro u hu
    apply Matrix.toLin'.injective
    simp only [family, dif_pos hu, toLin'_mul, toLin'_toMatrix', map_add, map_smul,
      toLin'_one, Complex.ofReal_sub, Complex.ofReal_inv]
    apply LinearMap.ext
    intro f
    exact Hecke.tensor_quadratic ht' _ _ f
  · intro i j hij hj
    have hi : i+1 < k := by omega
    apply Matrix.toLin'.injective
    simp only [family, dif_pos hi, dif_pos hj, toLin'_mul, toLin'_toMatrix']
    apply LinearMap.ext
    intro f
    exact Hecke.tensor_far _ _ _ _ _ f (by simp; omega) (by simp; omega)
      (by simp; omega) (by simp; omega)
  · intro i hi
    have h : i+1 < k := by omega
    apply Matrix.toLin'.injective
    simp only [family, dif_pos h, dif_pos hi, toLin'_mul, toLin'_toMatrix']
    apply LinearMap.ext
    intro f
    exact Hecke.tensor_braid ht' _ _ _ f (by simp) (by simp; omega) (by simp)
  · intro u hu
    simp [family, not_lt.mpr hu]

theorem family_cont (i : ℕ) (x y : Word k d) :
    ContinuousOn (fun t => family t k d i x y) (Set.Ioi 0) := by
  by_cases hi : i+1 < k
  · have hc : ContinuousOn (fun t : ℝ => (t:ℂ)) (Set.Ioi 0) :=
      Complex.continuous_ofReal.continuousOn
    have hv := hc.inv₀ (fun t ht => Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne')
    simp only [family, dif_pos hi, LinearMap.toMatrix'_apply, Hecke.tensor_apply, Hecke.diagonal]
    apply ContinuousOn.add continuousOn_const
    apply ContinuousOn.mul _ continuousOn_const
    split_ifs
    · exact hc.sub continuousOn_const
    · exact hc.sub hv
    · exact continuousOn_const
  · simp only [family,dif_neg hi]
    exact continuousOn_const

theorem family_one (d : ℕ) {i j : Fin k} (h : i.val+1 = j.val)
    (f : Word k d → ℂ) :
    family 1 k d i.val *ᵥ f = SlotBlocks.slots (Equiv.swap i j) f := by
  rw [family_adj 1 d h, LinearMap.toMatrix'_mulVec]
  funext w
  simp [Hecke.tensor_apply, Hecke.exchange, Hecke.diagonal, SlotBlocks.slots]

theorem family_star (t : ℝ) (k d u : ℕ) : (family t k d u)ᴴ = family t k d u := by
  by_cases hu : u+1 < k
  · let i : Fin k := ⟨u,by omega⟩
    let j : Fin k := ⟨u+1,hu⟩
    have hh : i.val+1 = j.val := rfl
    ext x y
    change star (family t k d i.val y x) = family t k d i.val x y
    rw [family_adj t d hh]
    have he : Hecke.exchange i j y = x ↔ Hecke.exchange i j x = y := by
      constructor
      · intro h; rw [← h, Hecke.exchange_twice]
      · intro h; rw [← h, Hecke.exchange_twice]
    by_cases hxy : x = y
    · subst y
      simp [Hecke.tensor_apply, Hecke.diagonal, Pi.single_apply, apply_ite star]
    · simp [Hecke.tensor_apply, Pi.single_apply, hxy, Ne.symm hxy, he, apply_ite star]
  · simp [family,hu]

def D (k : ℕ) (v : Fin d → ℂ) : Mat k d := diagonal (Hecke.weight v)

theorem D_eq (k : ℕ) (v : Fin d → ℂ) :
    D k v = HighestWeight.powerMatrix k (diagonal v) :=
  (HighestWeight.powerMatrix_diagonal k v).symm

def Cut (k : ℕ) (v : Fin d → ℂ) (z : ℂ) : Mat k d :=
  diagonal fun x => if Hecke.weight v x = z then (1:ℂ) else 0

theorem cut_idem (k : ℕ) (v : Fin d → ℂ) (z : ℂ) : IsIdempotentElem (Cut k v z) := by
  unfold IsIdempotentElem Cut
  rw [diagonal_mul_diagonal]
  congr 1
  funext x
  split <;> simp

theorem cut_comm (v : Fin d → ℂ) (z : ℂ) (t : ℝ) (k u : ℕ) :
    Commute (Cut k v z) (family t k d u) := by
  by_cases hu : u+1 < k
  · apply Matrix.toLin'.injective
    simp only [family, dif_pos hu, toLin'_mul, toLin'_toMatrix']
    apply LinearMap.ext
    intro f
    let i : Fin k := ⟨u,by omega⟩
    let j : Fin k := ⟨u+1,hu⟩
    funext x
    have hx : Hecke.weight v (Hecke.exchange i j x) = Hecke.weight v x :=
      Equiv.prod_comp (Equiv.swap i j) (fun p => v (x p))
    change (Cut k v z *ᵥ (Hecke.tensor t i j f)) x = Hecke.tensor t i j (Cut k v z *ᵥ f) x
    simp only [Cut, Matrix.mulVec_diagonal,
      Hecke.tensor_apply, hx]
    ring
  · simp [family,hu]

theorem cut_sum (k : ℕ) (v : Fin d → ℂ) :
    (∑ z ∈ Finset.univ.image (fun x : Word k d => Hecke.weight v x), z • Cut k v z) = D k v := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [Matrix.sum_apply, Matrix.smul_apply, Cut, D,
      Finset.mem_image_of_mem (fun x : Word k d => Hecke.weight v x) (Finset.mem_univ x)]
  · simp [Matrix.sum_apply, Matrix.smul_apply, Cut, D, h]

theorem trace_rigid (Q : ℝ → Mat k d)
    (hi : ∀ u, 0 < u → IsIdempotentElem (Q u))
    (hc : ∀ x y, ContinuousOn (fun t => Q t x y) (Set.Ioi 0))
    (ht : 0 < t) : (Q t).trace = (Q 1).trace := by
  have hp : ∀ u, 0 < u → IsIdempotentElem (Q u).toLin' := by
    intro u hu
    change (Q u).toLin'.comp (Q u).toLin' = _
    rw [← Matrix.toLin'_mul, (hi u hu).eq]
  have hh : ContinuousOn (fun u => LinearMap.trace ℂ _ (Q u).toLin') (Set.Ioi 0) := by
    simp only [Matrix.trace_toLin'_eq, Matrix.trace, Matrix.diag_apply]
    exact continuousOn_finsetSum _ (fun i _ => hc i i)
  simpa only [Matrix.trace_toLin'_eq] using
    Hecke.projector_trace (fun u => (Q u).toLin') hp hh ht

theorem trace_weight (P : ℝ → Mat k d)
    (hi : ∀ u, 0 < u → IsIdempotentElem (P u))
    (hc : ∀ x y, ContinuousOn (fun u => P u x y) (Set.Ioi 0))
    (v : Fin d → ℂ) (hm : ∀ u, 0 < u → ∀ z, Commute (Cut k v z) (P u))
    (ht : 0 < t) : (D k v * P t).trace = (D k v * P 1).trace := by
  rw [← cut_sum]
  simp only [Finset.sum_mul, smul_mul_assoc, Matrix.trace_sum, Matrix.trace_smul]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  apply trace_rigid (fun u => Cut k v z * P u)
  · intro u hu
    exact IsIdempotentElem.mul_of_commute (hm u hu z) (cut_idem _ _ _) (hi u hu)
  · intro x y
    simp only [Cut, Matrix.diagonal_mul]
    exact continuousOn_const.mul (hc x y)
  · exact ht

theorem D_comm (v : Fin d → ℂ) (P : Mat k d)
    (hp : ∀ z, Commute (Cut k v z) P) : Commute (D k v) P := by
  rw [← cut_sum]
  change _ * P = P * _
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, (hp _).eq]

section Blocks
abbrev Blocks (k : ℕ) := ∀ s : Shape k, Matrix (SYT s) (SYT s) ℂ

theorem cut_lift (v : Fin d → ℂ) (z : ℂ) (t : ℝ)
    (R : ℕ → Blocks k) (hg : Algebra.adjoin ℂ (Set.range R) = ⊤)
    (L : Blocks k →ₐ[ℂ] Mat k d) (hL : ∀ i, L (R i) = family t k d i)
    (A : Blocks k) : Commute (Cut k v z) (L A) := by
  have hA : A ∈ Algebra.adjoin ℂ (Set.range R) := hg ▸ Algebra.mem_top
  induction hA using Algebra.adjoin_induction with
  | mem B h =>
    obtain ⟨i,rfl⟩ := h
    rw [hL]
    exact cut_comm v z t k i
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact (Algebra.commutes r _).symm
  | add a b _ _ ha hb =>
    rw [map_add]
    exact ha.add_right hb
  | mul a b _ _ ha hb =>
    rw [map_mul]
    exact ha.mul_right hb

variable {s : Shape k}

def unit (P Q : SYT s) : Blocks k :=
  Pi.single s (Matrix.single P Q 1)

theorem unit_self (P Q : SYT s) :
    unit P Q s = Matrix.single P Q 1 := Pi.single_eq_same _ _

theorem unit_other (P Q : SYT s) {a : Shape k} (ha : a ≠ s) : unit P Q a = 0 :=
  Pi.single_eq_of_ne ha _

theorem unit_mul (P Q R : SYT s) : unit P Q * unit Q R = unit P R := by
  funext a
  by_cases ha : a = s
  · subst a
    simp [Pi.mul_apply, unit_self, Matrix.single_mul_single_same]
  · simp [Pi.mul_apply, unit_other P Q ha, unit_other P R ha]

open SlotBlocks

/-- At t = 1, the full image algebra acts on the tableau index in the
canonical Schur transform. -/
theorem intertwine_one
    (hg : Algebra.adjoin ℂ (Set.range (HeckeForm.family 1 k)) = ⊤)
    (L : Blocks k →ₐ[ℂ] Mat k d)
    (hL : ∀ i, L (HeckeForm.family 1 k i) = family 1 k d i)
    (G : SSYT s d) (A : Blocks k) (ψ : words k d) :
    readBlock G (S k d (L A *ᵥ ψ)) = A s *ᵥ readBlock G (S k d ψ) := by
  have hA : A ∈ Algebra.adjoin ℂ (Set.range (HeckeForm.family 1 k)) := hg ▸ Algebra.mem_top
  induction hA using Algebra.adjoin_induction generalizing ψ with
  | mem B h =>
    obtain ⟨u,rfl⟩ := h
    rw [hL]
    by_cases hu : u+1 < k
    · let i : Fin k := ⟨u,by omega⟩
      let j : Fin k := ⟨u+1,hu⟩
      have hij : i.val + 1 = j.val := rfl
      change readBlock G (S k d (family 1 k d i.val *ᵥ ψ)) = HeckeForm.family 1 k i.val s *ᵥ _
      rw [family_one d hij, slot_action, HeckeForm.family_adj _ _ hij, HeckeForm.gen_at_one]
      funext P
      exact YoungIrrep.adjacent_action _ hij _ P
    · simp [family, HeckeForm.family, hu]
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Pi.smul_apply, Pi.one_apply, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec,
      map_smul, map_smul]
  | add a b _ _ ha hb =>
    rw [map_add, Pi.add_apply, add_mulVec, add_mulVec, map_add, map_add, ha, hb]
  | mul a b _ _ ha hb =>
    rw [map_mul, Pi.mul_apply, ← mulVec_mulVec, ← mulVec_mulVec, ha, hb]

theorem canonical_trace (A : Mat k d) :
    A.trace = ∑ l : SchurLabel k d, Canonical.transform (A *ᵥ Canonical.basis l) l := by
  have he (l : SchurLabel k d) : (S k d).symm (Pi.single l 1) = Canonical.basis l := by
    apply (S k d).injective
    rw [LinearEquiv.apply_symm_apply]
    funext r
    change (Pi.single l 1 : SchurLabel k d → ℂ) r = Canonical.transform (Canonical.basis l) r
    rw [Pi.single_apply, Canonical.decode]
  let M := (S k d).conj A.toLin'
  have htr : (LinearMap.toMatrix' M).trace = A.trace := by
    rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_toMatrix', LinearMap.trace_conj',
      Matrix.trace_toLin'_eq]
  rw [← htr]
  apply Finset.sum_congr rfl
  intro l _
  change (S k d (A *ᵥ ((S k d).symm (Pi.single l 1)))) l = _
  rw [he]
  rfl

theorem D_on_label (v : Fin d → ℂ) (ψ : words k d) (G : SSYT s d) (P : SYT s) :
    Canonical.transform (D k v *ᵥ ψ) ⟨s,G,P⟩ =
    (∏ i, v i ^ HighestWeight.weight G i) * Canonical.transform ψ ⟨s,G,P⟩ := by
  rw [D_eq]
  change Canonical.transform (tensor k (diagonal v) ψ) ⟨s,G,P⟩ = _
  rw [LetterAction.action, HighestWeight.matrix_diagonal]
  simp [Matrix.diagonal_apply]

/-- Schur polynomial in semistandard tableau coordinates. -/
def character (s : Shape k) (v : Fin d → ℂ) : ℂ :=
  ∑ G : SSYT s d, ∏ i, v i ^ HighestWeight.weight G i

theorem character_cells (s : Shape k) (v : Fin d → ℂ) :
    character s v = ∑ G : SSYT s d, ∏ c : Cell s, v (G.val c) := by
  apply Finset.sum_congr rfl
  intro G _
  simpa [HighestWeight.weight] using Finset.prod_fiberwise' Finset.univ G.val v

theorem trace_one
    (hg : Algebra.adjoin ℂ (Set.range (HeckeForm.family 1 k)) = ⊤)
    (L : Blocks k →ₐ[ℂ] Mat k d)
    (hL : ∀ i, L (HeckeForm.family 1 k i) = family 1 k d i)
    (v : Fin d → ℂ) (A : Blocks k) :
    (D k v * L A).trace = ∑ a : Shape k, character a v * (A a).trace := by
  rw [canonical_trace, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type, character, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro G _
  rw [Matrix.trace, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P _
  rw [← mulVec_mulVec, D_on_label]
  congr 1
  change readBlock G (S k d (L A *ᵥ Canonical.basis ⟨a,G,P⟩)) P = A a P P
  rw [intertwine_one hg L hL]
  change (∑ Q, A a P Q * Canonical.transform (Canonical.basis ⟨a,G,P⟩) ⟨a,G,Q⟩) = _
  simp [Canonical.decode]

theorem trace_path_one
    (hg : Algebra.adjoin ℂ (Set.range (HeckeForm.family 1 k)) = ⊤)
    (L : Blocks k →ₐ[ℂ] Mat k d)
    (hL : ∀ i, L (HeckeForm.family 1 k i) = family 1 k d i)
    (v : Fin d → ℂ) (P : SYT s) :
    (D k v * L (unit P P)).trace = character s v := by
  rw [trace_one hg L hL, Finset.sum_eq_single s]
  · simp [unit_self, Matrix.trace]
  · intro a _ h
    rw [unit_other _ _ h, Matrix.trace_zero, mul_zero]
  · simp

/-- The hypotheses supplied by the algebraic construction of matrix units.
They contain no spectral, multiplicity or character hypotheses. -/
structure Realization (k d : ℕ) where
  L : ℝ → Blocks k →ₐ[ℂ] Mat k d
  generated : ∀ t, 0 < t → Algebra.adjoin ℂ (Set.range (HeckeForm.family t k)) = ⊤
  generator : ∀ t, 0 < t → ∀ i, L t (HeckeForm.family t k i) = family t k d i
  continuous : ∀ A x y, ContinuousOn (fun t => L t A x y) (Set.Ioi 0)

namespace Realization
variable (T : Realization k d)

theorem commute (ht : 0 < t) (v : Fin d → ℂ) (A : Blocks k) :
    Commute (D k v) (T.L t A) :=
  D_comm v _ fun z => cut_lift v z t _ (T.generated t ht) _ (T.generator t ht) A

theorem adjoint (ht : 0 < t) (A : Blocks k) :
    (T.L t A)ᴴ = T.L t (fun a => (A a)ᴴ) := by
  have hA : A ∈ Algebra.adjoin ℂ (Set.range (HeckeForm.family t k)) :=
    T.generated t ht ▸ Algebra.mem_top
  induction hA using Algebra.adjoin_induction with
  | mem B h =>
    obtain ⟨i,rfl⟩ := h
    rw [T.generator t ht, family_star]
    simp only [HeckeForm.family_star, T.generator t ht]
  | algebraMap r =>
    have he : (fun s => ((algebraMap ℂ (Blocks k) r) s)ᴴ) =
        algebraMap ℂ (Blocks k) (star r) := by
      funext s
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      simp
    rw [he, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    simp
  | add a b _ _ ha hb =>
    rw [map_add, conjTranspose_add, ha, hb, ← map_add]
    congr 1
    funext s
    rw [Pi.add_apply, Pi.add_apply, conjTranspose_add]
  | mul a b _ _ ha hb =>
    rw [map_mul, conjTranspose_mul, ha, hb, ← map_mul]
    congr 1
    funext s
    rw [Pi.mul_apply, Pi.mul_apply, conjTranspose_mul]

theorem unit_star (ht : 0 < t) (P Q : SYT s) :
    (T.L t (unit P Q))ᴴ = T.L t (unit Q P) := by
  rw [T.adjoint ht]
  congr 1
  funext a
  by_cases h : a = s
  · subst a
    rw [unit_self, unit_self, Matrix.conjTranspose_single, star_one]
  · rw [unit_other P Q h, unit_other Q P h, conjTranspose_zero]

theorem unit_idem (t : ℝ) (P : SYT s) : IsIdempotentElem (T.L t (unit P P)) := by
  rw [isIdempotentElem_iff, ← map_mul, unit_mul]

theorem trace_path (ht : 0 < t) (v : Fin d → ℂ) (P : SYT s) :
    (D k v * T.L t (unit P P)).trace = character s v := by
  exact (trace_weight (fun u => T.L u (unit P P)) (fun u _ => T.unit_idem u P)
    (T.continuous _) v
    (fun u hu z => cut_lift v z u _ (T.generated u hu) _ (T.generator u hu) _) ht).trans
      (trace_path_one (T.generated 1 one_pos) (T.L 1) (T.generator 1 one_pos) v P)

theorem ordinary_trace (ht : 0 < t) (P : SYT s) :
    (T.L t (unit P P)).trace = (Fintype.card (SSYT s d) : ℂ) := by
  have h := T.trace_path ht (fun _ => 1) P
  have h1 : D k (fun _ : Fin d => (1:ℂ)) = 1 := by
    simp [D, Hecke.weight, ← Matrix.diagonal_one]
  rw [h1, one_mul] at h
  simpa [character] using h

theorem multiplicity (ht : 0 < t) (P : SYT s) :
    Module.finrank ℂ (LinearMap.range (T.L t (unit P P)).toLin') =
      Fintype.card (SSYT s d) := by
  have hp : IsIdempotentElem (T.L t (unit P P)).toLin' := by
    change (T.L t (unit P P)).toLin'.comp (T.L t (unit P P)).toLin' = _
    rw [← Matrix.toLin'_mul, (T.unit_idem t P).eq]
  have h := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hp).trace
  rw [Matrix.trace_toLin'_eq, T.ordinary_trace ht] at h
  exact_mod_cast h.symm

theorem unit_zero (ht : 0 < t) (P Q : SYT s) (h : d < height s) :
    T.L t (unit P Q) = 0 := by
  have hem : IsEmpty (SSYT s d) := ⟨fun G => h.not_ge (height_le G)⟩
  have hp := T.multiplicity ht P
  rw [Fintype.card_eq_zero_iff.mpr hem, Submodule.finrank_eq_zero,
    LinearMap.range_eq_bot] at hp
  have hz : T.L t (unit P P) = 0 := Matrix.toLin'.injective (hp.trans (map_zero _).symm)
  rw [← unit_mul P P Q, map_mul, hz, zero_mul]

theorem unit_ne_zero (ht : 0 < t) (P Q : SYT s) (h : height s ≤ d) :
    T.L t (unit P Q) ≠ 0 := by
  intro hz
  have hp := T.ordinary_trace ht P
  rw [← unit_mul P Q P, map_mul, hz, zero_mul, Matrix.trace_zero] at hp
  have hn : Nonempty (SSYT s d) := ⟨HighestWeight.highest s h⟩
  exact (Fintype.card_pos_iff.mpr hn).ne' (by exact_mod_cast hp.symm)

end Realization
end Blocks
end FourierSchur.HeckeTensor

end
end

-- Unitary Spectral
section

/-! Matrix form of the complex unitary spectral theorem. -/
set_option autoImplicit false
noncomputable section
open FourierSchur.HighestWeight Matrix
open scoped InnerProductSpace
namespace FourierSchur.UnitarySpectral

variable {d : ℕ}

abbrev Vect (d : ℕ) := EuclideanSpace ℂ (Fin d)

theorem cancel (A B : Mat d) (h : A * B = 1) (x : Vect d) :
    A.toEuclideanLin (B.toEuclideanLin x) = x := by
  change WithLp.toLp 2 (A *ᵥ B *ᵥ x.ofLp) = _
  rw [Matrix.mulVec_mulVec, h, one_mulVec]

theorem as_isometry (U : unitary (Mat d)) :
    ∃ T : Vect d ≃ₗᵢ[ℂ] Vect d, ∀ x, T x = U.val.toEuclideanLin x := by
  have h₁ : U.valᴴ * U.val = 1 := U.property.1
  have h₂ : U.val * U.valᴴ = 1 := U.property.2
  have hip (x y : Vect d) :
      ⟪U.val.toEuclideanLin x, U.val.toEuclideanLin y⟫_ℂ = ⟪x,y⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      cancel _ _ h₁]
  let V := U.val.toEuclideanLin.isometryOfInner hip
  have hs : Function.Surjective V := fun x => ⟨U.valᴴ.toEuclideanLin x, cancel _ _ h₂ x⟩
  exact ⟨LinearIsometryEquiv.ofSurjective V hs,fun _ => rfl⟩

/-- All entries of the diagonal have modulus one. -/
theorem diagonalize_norm (U : unitary (Mat d)) :
    ∃ V : unitary (Mat d), ∃ x : Fin d → ℂ,
      (∀ i, ‖x i‖ = 1) ∧ U.val = V.val * Matrix.diagonal x * V.valᴴ := by
  obtain ⟨T,hT⟩ := as_isometry U
  obtain ⟨b,x,hx,hb⟩ := Primitives.unitary_coordinates T finrank_euclideanSpace_fin
  let V : unitary (Mat d) :=
    ⟨(EuclideanSpace.basisFun (Fin d) ℂ).toBasis.toMatrix b.toBasis,
     (EuclideanSpace.basisFun (Fin d) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  have he (j : Fin d) : U.val.toEuclideanLin (b j) = x j • b j := by
    rw [← hT]
    apply b.repr.injective
    apply PiLp.ext
    intro i
    rw [hb,map_smul,PiLp.smul_apply,b.repr_self]
    by_cases hij : i = j
    · subst i
      rfl
    · simp [hij]
  have hm : U.val * V.val = V.val * Matrix.diagonal x := by
    ext i j
    rw [Matrix.mul_diagonal,mul_comm (V.val i j)]
    exact congrArg (fun v : Vect d => v i) (he j)
  refine ⟨V,x,hx,?_⟩
  rw [← hm, Matrix.mul_assoc, show V.val * V.valᴴ = 1 from V.property.2, Matrix.mul_one]

theorem diagonalize (U : unitary (Mat d)) :
    ∃ V : unitary (Mat d), ∃ x : Fin d → ℂ, U.val = V.val * Matrix.diagonal x * V.valᴴ := by
  obtain ⟨V,x,_,h⟩ := diagonalize_norm U
  exact ⟨V,x,h⟩

end FourierSchur.UnitarySpectral

end
end

-- Young Prefix
section

/-! # Restricting a Young path to an initial interval
The prefix is a standard tableau in its own m × m bounding square.
Its coordinates, contents and padded row lengths agree with those read
from the original path. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.YoungPrefix
open Tableaux
variable {k m : ℕ} {s : Shape k}

/-- Both zero-based coordinates of a cell are bounded by its time of entry. -/
theorem bounds (T : SYT s) (c : Cell s) :
    (row c).val ≤ (T.val c).val ∧ (col c).val ≤ (T.val c).val := by
  suffices ∀ n : ℕ, ∀ a : Cell s, (T.val a).val ≤ n →
      (row a).val ≤ (T.val a).val ∧ (col a).val ≤ (T.val a).val from
    this _ c le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a ha
    constructor
    · by_cases hz : (row a).val = 0
      · omega
      let r : Fin k := ⟨(row a).val - 1, by omega⟩
      have hr : r < row a := show (row a).val - 1 < (row a).val by omega
      let b : Cell s := ⟨(r,col a),s.property.2
        (show (r,col a) ≤ a.val from ⟨hr.le,le_rfl⟩) a.property⟩
      have hb : b < a := lt_of_le_of_ne (show b ≤ a from ⟨hr.le,le_rfl⟩)
        (fun e => hr.ne (congrArg row e))
      have ht : (T.val b).val < (T.val a).val := T.property hb
      have h : (row a).val - 1 ≤ (T.val b).val := (ih _ (ht.trans_le ha) b le_rfl).1
      omega
    · by_cases hz : (col a).val = 0
      · omega
      let j : Fin k := ⟨(col a).val - 1, by omega⟩
      have hj : j < col a := show (col a).val - 1 < (col a).val by omega
      let b : Cell s := ⟨(row a,j),s.property.2
        (show (row a,j) ≤ a.val from ⟨le_rfl,hj.le⟩) a.property⟩
      have hb : b < a := lt_of_le_of_ne (show b ≤ a from ⟨le_rfl,hj.le⟩)
        (fun e => hj.ne (congrArg col e))
      have ht : (T.val b).val < (T.val a).val := T.property hb
      have h : (col a).val - 1 ≤ (T.val b).val := (ih _ (ht.trans_le ha) b le_rfl).2
      omega

def liftPos (h : m ≤ k) (p : Fin m × Fin m) : Fin k × Fin k :=
  (Fin.castLE h p.1, Fin.castLE h p.2)

theorem liftPos_injective (h : m ≤ k) : Function.Injective (liftPos h) := by
  intro a b e
  exact Prod.ext (Fin.ext (congrArg (fun p => p.1.val) e))
    (Fin.ext (congrArg (fun p => p.2.val) e))

theorem liftPos_mono (h : m ≤ k) : Monotone (liftPos h) := by
  intro a b e
  exact ⟨e.1,e.2⟩

def pos (h : m ≤ k) (T : SYT s) (i : Fin m) : Fin m × Fin m :=
  let c := T.val.symm (Fin.castLE h i)
  have ht : (T.val c).val < m := by rw [show T.val c = _ from T.val.apply_symm_apply _]; exact i.isLt
  (⟨(row c).val,lt_of_le_of_lt (bounds T c).1 ht⟩,
   ⟨(col c).val,lt_of_le_of_lt (bounds T c).2 ht⟩)

theorem lift_pos (h : m ≤ k) (T : SYT s) (i : Fin m) :
    liftPos h (pos h T i) = (T.val.symm (Fin.castLE h i)).val := rfl

theorem pos_injective (h : m ≤ k) (T : SYT s) : Function.Injective (pos h T) := by
  intro i j e
  have eq := congrArg (liftPos h) e
  rw [lift_pos,lift_pos] at eq
  exact Fin.ext (congrArg (Fin.val (n := k)) (T.val.symm.injective (Subtype.ext eq)))

/-- The shape of the first m cells, with no reference to cells outside
the m × m square in its result type. -/
def shape (h : m ≤ k) (T : SYT s) : Shape m :=
  ⟨Finset.univ.image (pos h T), by
    rw [Finset.card_image_of_injective _ (pos_injective h T),
      Finset.card_univ,Fintype.card_fin], by
    intro b a hab hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
    have he := liftPos_mono h hab
    rw [lift_pos] at he
    let c : Cell s := ⟨liftPos h a, s.property.2 he (T.val.symm _).property⟩
    have hc : c ≤ T.val.symm (Fin.castLE h i) := he
    have ht := T.property.monotone hc
    rw [Equiv.apply_symm_apply] at ht
    let j : Fin m := ⟨(T.val c).val, lt_of_le_of_lt ht i.isLt⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, liftPos_injective h ?_⟩
    rw [lift_pos,show Fin.castLE h j = T.val c from rfl,Equiv.symm_apply_apply]⟩

def place (h : m ≤ k) (T : SYT s) : Fin m ≃ Cell (shape h T) :=
  Equiv.ofBijective (fun i => ⟨pos h T i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩) (by
    constructor
    · exact fun _ _ he => pos_injective h T (congrArg Subtype.val he)
    · intro c
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp c.property
      exact ⟨i, Subtype.ext hi⟩)

theorem place_lift (h : m ≤ k) (T : SYT s) (i : Fin m) :
    liftPos h ((place h T i).val) = (T.val.symm (Fin.castLE h i)).val := rfl

def embed (h : m ≤ k) (T : SYT s) (c : Cell (shape h T)) : Cell s :=
  T.val.symm (Fin.castLE h ((place h T).symm c))

theorem embed_val (h : m ≤ k) (T : SYT s) (c : Cell (shape h T)) :
    (embed h T c).val = liftPos h c.val := by
  rw [embed,← place_lift, Equiv.apply_symm_apply]

theorem embed_injective (h : m ≤ k) (T : SYT s) :
    Function.Injective (embed h T) := by
  intro a b e
  have eq := congrArg Subtype.val e
  rw [embed_val,embed_val] at eq
  exact Subtype.ext (liftPos_injective h eq)

theorem embed_mono (h : m ≤ k) (T : SYT s) : StrictMono (embed h T) := by
  intro a b hab
  apply lt_of_le_of_ne _ ((embed_injective h T).ne hab.ne)
  change (embed h T a).val ≤ (embed h T b).val
  rw [embed_val,embed_val]
  exact liftPos_mono h hab.le

/-- Retain the first m time labels of a standard tableau. -/
def path (h : m ≤ k) (T : SYT s) : SYT (shape h T) :=
  ⟨(place h T).symm, by
    intro a b hab
    have ht := T.property (embed_mono h T hab)
    rw [embed,embed,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at ht
    exact ht⟩

theorem colVal_path (h : m ≤ k) (T : SYT s) (i : Fin m) :
    YoungIrrep.colVal (path h T) i = YoungIrrep.colVal T (Fin.castLE h i) := rfl

theorem shape_weight (h : m ≤ k) (T : SYT s) (d : ℕ) (i : Fin d) :
    HighestWeight.shapeWeight (shape h T) d i =
      ((Tableaux.path T m).filter fun c => (row c).val = i.val).card := by
  refine Finset.card_bij (fun c _ => embed h T c) ?_ ?_ ?_
  · intro c hc
    have he : (row (embed h T c)).val = (row c).val := by
      rw [row,embed_val]; rfl
    refine Finset.mem_filter.mpr ⟨?_,he.trans (Finset.mem_filter.mp hc).2⟩
    rw [Tableaux.path, Finset.mem_filter,embed, Equiv.apply_symm_apply]
    exact ⟨Finset.mem_univ _,((place h T).symm c).isLt⟩
  · exact fun _ _ _ _ e => embed_injective h T e
  · intro c hc
    obtain ⟨hp,hr⟩ := Finset.mem_filter.mp hc
    let j : Fin m := ⟨(T.val c).val,(Finset.mem_filter.mp hp).2⟩
    have he : embed h T (place h T j) = c := by
      rw [embed,Equiv.symm_apply_apply,show Fin.castLE h j = T.val c from rfl,
        Equiv.symm_apply_apply]
    refine ⟨place h T j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,he⟩
    rw [← he,row,embed_val] at hr
    exact hr

end FourierSchur.YoungPrefix

end
end

-- Hecke Encoding
section

/-! The paired-word isometry (5.2) and the weighted span of its columns. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckeEncoding
open Tableaux HeckeTensor Matrix

abbrev Labels (k d : ℕ) :=
  Σ s : {s : Shape k // height s ≤ d}, SYT s.val × SYT s.val

variable {k d : ℕ} {t : ℝ} {s : Shape k}

def Z (s : Shape k) (v : Fin d → ℝ) : ℝ :=
  ∑ G : SSYT s d, ∏ c : Cell s, v (G.val c)^2

theorem Z_pos (s : Shape k) (hs : height s ≤ d) (v : Fin d → ℝ)
    (hv : ∀ i, 0 < v i) : 0 < Z s v := by
  have hn : Nonempty (SSYT s d) := ⟨HighestWeight.highest s hs⟩
  exact Finset.sum_pos (fun G _ => Finset.prod_pos fun c _ => pow_pos (hv (G.val c)) 2)
    Finset.univ_nonempty

def half (k : ℕ) (v : Fin d → ℝ) : Mat k d := D k (fun i => (v i:ℂ))

theorem half_square (k : ℕ) (v : Fin d → ℝ) :
    half k v * (half k v)ᴴ = D k (fun i => (v i : ℂ)^2) := by
  unfold half D Hecke.weight
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1
  funext w
  simp [sq,Finset.prod_mul_distrib]

theorem trace_normalization (T : Realization k d) (ht : 0 < t)
    (P : SYT s) (v : Fin d → ℝ) :
    (T.L t (unit P P) * (half k v * (half k v)ᴴ)).trace = (Z s v : ℂ) := by
  rw [half_square, Matrix.trace_mul_comm, T.trace_path ht, character_cells, Z]
  simp

theorem unit_vanish (P Q U V : SYT s) (hne : Q ≠ U) :
    unit P Q * unit U V = 0 := by
  funext r
  by_cases e : r = s
  · subst r
    simp [Pi.mul_apply, unit_self, Matrix.single_mul_single_of_ne _ _ _ _ hne]
  · simp [Pi.mul_apply, unit_other P Q e]

theorem unit_orthogonal {r : Shape k} (P Q : SYT s) (U V : SYT r) (hne : s ≠ r) :
    unit P Q * unit U V = 0 := by
  funext z
  by_cases e : z = s
  · subst z; simp [Pi.mul_apply, unit_other U V hne]
  · simp [Pi.mul_apply, unit_other P Q e]

def block (T : Realization k d) (ht : 0 < t) (s : Shape k) :
    Hecke.PathBlock (SYT s) (Word k d) where
  E P Q := T.L t (unit P Q)
  adj := T.unit_star ht
  compose := by intro i j l; rw [← map_mul,unit_mul]
  vanish := by intro i j l r h; rw [← map_mul,unit_vanish _ _ _ _ h,map_zero]

def W (T : Realization k d) (t : ℝ) (v : Fin d → ℝ) :
    Matrix (Word k d × Word k d) (Labels k d) ℂ :=
  of fun w p => Hecke.vec (Hecke.weighted (half k v) (Z p.1.val v)
    (T.L t (unit p.2.1 p.2.2))) w

theorem W_iso (T : Realization k d) (ht : 0 < t) (v : Fin d → ℝ) (hv : ∀ i, 0 < v i) :
    (W T t v)ᴴ * W T t v = 1 := by
  ext ⟨⟨s,hs⟩,P,Q⟩ ⟨⟨r,hr⟩,U,V⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, W, Matrix.of_apply]
  by_cases e : s = r
  · subst r
    have hD : ∀ i j, (block T ht s).E i j * (half k v * (half k v)ᴴ) =
        half k v * (half k v)ᴴ * (block T ht s).E i j := by
      intro i j
      rw [half_square]
      exact (T.commute ht _ _).symm.eq
    have he := Hecke.weighted_gram (block T ht s) _ (Z_pos s hs v hv) hD
      (fun i => trace_normalization T ht i v) P Q U V
    simpa [block] using he
  · have h : (⟨⟨s,hs⟩,P,Q⟩ : Labels k d) ≠ ⟨⟨r,hr⟩,U,V⟩ :=
      fun h => e (congrArg (fun z : Labels k d => z.1.val) h)
    rw [if_neg h]
    apply Hecke.weighted_orthogonal
    rw [T.unit_star ht,← map_mul,unit_orthogonal _ _ _ _ e,map_zero]

/-- Square root of the principal diagonal, with letters numbered from zero. -/
def principal (t : ℝ) (d : ℕ) : Fin d → ℝ := fun i => (t⁻¹)^i.val

theorem principal_pos (ht : 0 < t) (d : ℕ) (i : Fin d) : 0 < principal t d i :=
  pow_pos (inv_pos.mpr ht) _

theorem principal_iso (T : Realization k d) (ht : 0 < t) :
    (W T t (principal t d))ᴴ * W T t (principal t d) = 1 :=
  W_iso T ht _ (principal_pos ht d)

end FourierSchur.HeckeEncoding

end
end

-- Hecke Span
section

/-! D.3. The operator span used in restricting to a mask agrees with
the image of the represented Hecke algebra. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckeSpan
open Tableaux HeckeTensor Matrix
variable {k d : ℕ} {t : ℝ}

theorem step_preserves (t : ℝ) (i : ℕ)
    {F : (Word k d → ℂ) → Word k d → ℂ} (h : Hecke.Span (t:ℂ) F) :
    Hecke.Span (t:ℂ) (fun f => family t k d i *ᵥ F f) := by
  by_cases hi : i + 1 < k
  · simp only [family, dif_pos hi, LinearMap.toMatrix'_mulVec]
    apply Hecke.Span.step _ _ _ h
    constructor
    · simp
    · intro a h₁ h₂; change i < a.val at h₁; change a.val < i + 1 at h₂; omega
  · simpa only [family, dif_neg hi, one_mulVec] using h

theorem lift_preserves (T : Realization k d) (ht : 0 < t) (A : Blocks k) :
    ∀ F : (Word k d → ℂ) → Word k d → ℂ, Hecke.Span (t:ℂ) F →
      Hecke.Span (t:ℂ) (fun f => T.L t A *ᵥ F f) := by
  have hA : A ∈ Algebra.adjoin ℂ (Set.range (HeckeForm.family t k)) :=
    T.generated t ht ▸ Algebra.mem_top
  induction hA using Algebra.adjoin_induction with
  | mem B h =>
    obtain ⟨i,rfl⟩ := h
    intro F hF
    rw [T.generator t ht]
    exact step_preserves _ _ hF
  | algebraMap r =>
    intro F hF
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    simp only [smul_mulVec, one_mulVec]
    exact .scale r hF
  | add a b _ _ ha hb =>
    intro F hF
    simp only [map_add, add_mulVec]
    exact .add (ha F hF) (hb F hF)
  | mul a b _ _ ha hb =>
    intro F hF
    simp only [map_mul, ← mulVec_mulVec]
    exact ha _ (hb F hF)

theorem span_of_lift (T : Realization k d) (ht : 0 < t) (A : Blocks k) :
    Hecke.Span (t:ℂ) (fun f => T.L t A *ᵥ f) :=
  lift_preserves T ht A _ .one

theorem lift_of_span (T : Realization k d) (ht : 0 < t)
    {F : (Word k d → ℂ) → Word k d → ℂ} (h : Hecke.Span (t:ℂ) F) :
    ∃ A : Blocks k, ∀ f, F f = T.L t A *ᵥ f := by
  induction h with
  | zero =>
    exact ⟨0, fun f => by simp; rfl⟩
  | one =>
    exact ⟨1, fun f => by simp⟩
  | add _ _ ha hb =>
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    exact ⟨a+b, fun f => by simp only [ha, hb, map_add, add_mulVec]; rfl⟩
  | scale c _ ha =>
    obtain ⟨a,ha⟩ := ha
    exact ⟨c • a, fun f => by simp only [ha, map_smul, smul_mulVec]; rfl⟩
  | step i j hij _ ha =>
    obtain ⟨a,ha⟩ := ha
    have h₁ := hij.1
    have he : i.val + 1 = j.val := by
      by_contra hn
      let b : Fin k := ⟨i.val + 1, by omega⟩
      exact hij.2 b (show i.val < i.val + 1 from Nat.lt_succ_self _) (show i.val + 1 < j.val by omega)
    refine ⟨HeckeForm.family t k i.val * a, fun f => ?_⟩
    simp only [ha, map_mul, T.generator t ht, family_adj _ _ he, ← mulVec_mulVec,
      LinearMap.toMatrix'_mulVec]

end FourierSchur.HeckeSpan

end
end

-- Character
section

/-! Lemma B.6 for the irreducible Schur–Weyl multiplicity representation.
The character is obtained on all diagonal matrices by summing the actual
basis weights. Diagonalization then gives the formula on the unitary group. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Character
open Tableaux HighestWeight LetterAction Partition RowTableaux Branching
open scoped Classical Matrix
variable {k d : ℕ} {s : Shape k}

theorem strict_row (G : SSYT s d) (a b : Cell s) (h : a ≤ b) (h' : row a < row b) :
    G.val a < G.val b := by
  let c : Cell s := ⟨(row a,col b),
    s.property.2 (show (row a,col b) ≤ b.val from ⟨h.1,le_rfl⟩) b.property⟩
  exact lt_of_le_of_lt (G.property.1 (show a ≤ c from ⟨le_rfl,h.2⟩))
    (G.property.2 c b rfl h')

def rows (G : SSYT s d) : Rows (shapeWeight s d) :=
  ⟨fun i j => G.val (box s d ⟨i,j⟩),by
    intro i i' j j' hi hj
    have hr : (row (box s d ⟨i,j⟩)).val ≤ (row (box s d ⟨i',j'⟩)).val := by
      rw [(box_specs _ _ _).1,(box_specs _ _ _).1]
      exact hi
    have hc : (col (box s d ⟨i,j⟩)).val ≤ (col (box s d ⟨i',j'⟩)).val := by
      rw [(box_specs _ _ _).2,(box_specs _ _ _).2]
      exact hj
    refine ⟨G.property.1 ⟨hr,hc⟩,fun hh => strict_row G _ _ ⟨hr,hc⟩ ?_⟩
    change (row (box s d ⟨i,j⟩)).val < (row (box s d ⟨i',j'⟩)).val
    rw [(box_specs _ _ _).1,(box_specs _ _ _).1]
    exact hh⟩

theorem rows_bijective (s : Shape k) (hd : height s ≤ d) :
    Function.Bijective (rows (s := s) (d := d)) := by
  constructor
  · intro F G h
    apply Subtype.ext
    funext c
    obtain ⟨⟨i,j⟩,rfl⟩ := (box_bijective s hd).2 c
    exact congrArg (fun t : Rows (shapeWeight s d) => t.val i j) h
  · intro t
    let e := Equiv.ofBijective _ (box_bijective s hd)
    let g (c : Cell s) := t.val (e.symm c).1 (e.symm c).2
    have hg (a : Addr (shapeWeight s d)) : g (box s d a) = t.val a.1 a.2 := by
      change g (e a) = _
      dsimp only [g]
      rw [e.symm_apply_apply]
    have he (a b : Cell s) (h : a ≤ b) :
        g a ≤ g b ∧ (row a < row b → g a < g b) := by
      obtain ⟨u,rfl⟩ := (box_bijective s hd).2 a
      obtain ⟨v,rfl⟩ := (box_bijective s hd).2 b
      have hr := show (row (box s d u)).val ≤ (row (box s d v)).val from h.1
      have hc := show (col (box s d u)).val ≤ (col (box s d v)).val from h.2
      rw [(box_specs s d u).1,(box_specs s d v).1] at hr
      rw [(box_specs s d u).2,(box_specs s d v).2] at hc
      rw [hg,hg,Fin.lt_def,(box_specs s d u).1,(box_specs s d v).1]
      exact t.property _ _ _ _ hr hc
    refine ⟨⟨g, fun _ _ h => (he _ _ h).1, fun a b h hh => (he a b ⟨hh.le,h.le⟩).2 hh⟩,Subtype.ext ?_⟩
    exact funext fun i => funext fun j => hg ⟨i,j⟩

theorem rows_value (G : SSYT s d) (hd : height s ≤ d) {R : Type*} [CommRing R] (x : Fin d → R) :
    value x (rows G) = ∏ j, x j ^ weight G j := by
  have he := Equiv.prod_comp (Equiv.ofBijective _ (box_bijective s hd))
    (fun c : Cell s => x (G.val c))
  rw [Fintype.prod_sigma] at he
  refine he.trans ?_
  simpa only [weight, Finset.prod_const] using
    (Finset.prod_fiberwise' Finset.univ G.val x).symm

theorem sum_weight (s : Shape k) (hd : height s ≤ d) {R : Type*} [CommRing R] (x : Fin d → R) :
    (∑ G : SSYT s d, ∏ i, x i ^ weight G i) = schur (shapeWeight s d) x := by
  rw [← sum_value _ (shapeWeight_antitone s d)]
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (rows_bijective s hd))]
  exact Finset.sum_congr rfl fun G _ => (rows_value G hd x).symm

theorem trace_diag (s : Shape k) (hd : height s ≤ d) (x : Fin d → ℂ) :
    Matrix.trace (matrix s (Matrix.diagonal x)) = schur (shapeWeight s d) x := by
  rw [matrix_diagonal,Matrix.trace_diagonal,sum_weight s hd]

theorem character_trace (s : Shape k) (U : unitary (Mat d)) :
    (unitaryRep s d).character U = Matrix.trace (matrix s U.val) :=
  Matrix.trace_toLin'_eq (matrix s U.val)

theorem character_diag (s : Shape k) (hd : height s ≤ d) (U : unitary (Mat d))
    (x : Fin d → ℂ) (V : unitary (Mat d)) (h : U.val = V.val * Matrix.diagonal x * V.valᴴ) :
    (unitaryRep s d).character U = schur (shapeWeight s d) x := by
  have hv : V.valᴴ * V.val = 1 := V.property.1
  rw [character_trace,h,matrix_mul,matrix_mul,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    ← matrix_mul,hv,matrix_one,Matrix.one_mul,trace_diag s hd]

theorem character_alternant (s : Shape k) (hd : height s ≤ d) (U : unitary (Mat d))
    (x : Fin d → ℂ) (V : unitary (Mat d)) (h : U.val = V.val * Matrix.diagonal x * V.valᴴ) :
    alternant (shapeWeight s d) x = alternant 0 x * (unitaryRep s d).character U := by
  rw [character_diag s hd U x V h, schur_alternant _ (shapeWeight_antitone s d)]

theorem character_quotient (s : Shape k) (hd : height s ≤ d) (U : unitary (Mat d))
    (x : Fin d → ℂ) (V : unitary (Mat d)) (h : U.val = V.val * Matrix.diagonal x * V.valᴴ)
    (hx : Function.Injective x) :
    (unitaryRep s d).character U = alternant (shapeWeight s d) x / alternant 0 x := by
  rw [character_diag s hd U x V h]
  exact schur_quotient _ (shapeWeight_antitone s d) _ (alternant_zero_ne_zero x hx)

/-- At coincident eigenvalues the same polynomial yields the continuous value. -/
theorem continuous_schur (l : Fin d → ℕ) (hl : Antitone l) :
    Continuous (fun x : Fin d → ℂ => schur l x) := by
  simp_rw [← sum_value l hl]
  unfold value
  exact continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun _ _ =>
    continuous_finsetProd _ fun _ _ => continuous_apply _

theorem spectral_character (s : Shape k) (hd : height s ≤ d) (U : unitary (Mat d)) :
    ∃ V : unitary (Mat d), ∃ x : Fin d → ℂ,
      (∀ i, ‖x i‖ = 1) ∧ U.val = V.val * Matrix.diagonal x * V.valᴴ ∧
        (unitaryRep s d).character U = schur (shapeWeight s d) x := by
  obtain ⟨V,x,hx,h⟩ := UnitarySpectral.diagonalize_norm U
  exact ⟨V,x,hx,h,character_diag s hd U x V h⟩

/-- Lemma B.6 for every padded partition, including the all-zero partition.
The representation is the actual multiplicity action on the Schur basis.
Its highest line, irreducibility and character are proved together. -/
theorem weyl_character (l : Fin d → ℕ) (hl : Antitone l) :
    ∃ s : Shape (∑ i, l i), shapeWeight s d = l ∧
      (unitaryRep s d).IsIrreducible ∧
      (∃ w : SSYT s d → ℂ, w ≠ 0 ∧ HasWeight s l w ∧
        ∀ U : Mat d, U.IsUpperTriangular → monoidRep s d U w = (∏ i, U i i ^ l i) • w) ∧
      (∀ U : unitary (Mat d), ∃ V : unitary (Mat d), ∃ x : Fin d → ℂ,
        U.val = V.val * Matrix.diagonal x * V.valᴴ ∧
        (unitaryRep s d).character U = schur l x ∧
        alternant l x = alternant 0 x * (unitaryRep s d).character U ∧
        (Function.Injective x → (unitaryRep s d).character U = alternant l x / alternant 0 x)) := by
  obtain ⟨s,hd,hs⟩ := shape_of_partition l hl
  refine ⟨s,hs,UnitaryIrrep.irreducible_height s hd,⟨e (highest s hd),?_,?_,?_⟩,?_⟩
  · intro he
    have hh := congrFun he (highest s hd)
    simp [e] at hh
  · simpa only [hs] using hasWeight_highest s hd
  · intro U hu
    simpa only [hs] using highest_line hu s hd
  · intro U
    obtain ⟨V,x,h⟩ := UnitarySpectral.diagonalize U
    refine ⟨V,x,h,?_,?_,?_⟩
    · simpa only [hs] using character_diag s hd U x V h
    · simpa only [hs] using character_alternant s hd U x V h
    · simpa only [hs] using character_quotient s hd U x V h

end FourierSchur.Character

end
end

-- Hecke Expansion
section

/-! Expansion of any element of the Hecke image, multiplied by the
tensor weight, in the normalized columns of (5.2). -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckeExpansion
open Tableaux HeckeTensor HeckeEncoding Matrix

variable {k d : ℕ} {t : ℝ}

theorem expand (A : Blocks k) :
    A = ∑ s : Shape k, ∑ P : SYT s, ∑ Q : SYT s,
      (A s P Q) • unit P Q := by
  funext s
  rw [Finset.sum_apply,Finset.sum_eq_single s]
  · ext i j
    simp [Finset.sum_apply,Matrix.sum_apply,unit_self,Matrix.single_apply,ite_and]
  · intro r _ hr
    simp [Finset.sum_apply,unit_other _ _ (Ne.symm hr)]
  · simp

theorem lift_expansion (T : Realization k d) (ht : 0 < t) (A : Blocks k) :
    T.L t A = ∑ p : Labels k d, A p.1.val p.2.1 p.2.2 • T.L t (unit p.2.1 p.2.2) := by
  conv_lhs => rw [expand A]
  simp only [map_sum,map_smul]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun s : Shape k => height s ≤ d)]
  have hz : (∑ s : {s : Shape k // ¬ height s ≤ d}, ∑ P : SYT s.val, ∑ Q : SYT s.val,
      (A s.val P Q) • T.L t (unit P Q)) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    simp [T.unit_zero ht _ _ (lt_of_not_ge s.property)]
  rw [hz,add_zero, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type]

theorem weighted_entry (X : Mat k d) (v : Fin d → ℝ) (x y : Word k d) :
    (X *ᵥ (Hecke.weight (fun i => (v i:ℂ)) * Pi.single y 1)) x = (X * half k v) x y := by
  have e : Hecke.weight (fun i => (v i:ℂ)) * Pi.single y 1 = half k v *ᵥ Pi.single y 1 := by
    funext z
    rw [half,D,Matrix.mulVec_diagonal]
    rfl
  rw [e, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
  rfl

theorem weighted_basis (T : Realization k d) (ht : 0 < t)
    (v : Fin d → ℝ) (hv : ∀ i, 0 < v i) (A : Blocks k) :
    ∃ c : Labels k d → ℂ, ∀ w : Word k d × Word k d,
      (T.L t A *ᵥ (Hecke.weight (fun i => (v i:ℂ)) * Pi.single w.2 1)) w.1 =
        ∑ p, W T t v w p * c p := by
  refine ⟨fun p => A p.1.val p.2.1 p.2.2 * (Real.sqrt (Z p.1.val v) : ℂ), ?_⟩
  intro w
  rw [weighted_entry,lift_expansion T ht A,Finset.sum_mul,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro p _
  have hn : (Real.sqrt (Z p.1.val v) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Z_pos _ p.1.property v hv)).ne'
  simp only [W, Matrix.of_apply,Hecke.vec,Hecke.weighted, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul]
  field_simp

end FourierSchur.HeckeExpansion

end
end

-- Hecke Character
section

/-! # Lemma D.2 for the tensor space on a finite alphabet

Every primitive tableau projection has multiplicity equal to the number of
semistandard tableaux and weighted trace equal to the Schur polynomial.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckeCharacter
open Tableaux HeckeTensor Matrix

variable {t : ℝ} {k d : ℕ} {s : Shape k}

def lift (k d : ℕ) (t : ℝ) : Blocks k →ₐ[ℂ] Mat k d :=
  HeckeUnits.lift k (fun x => family x k d) (fun _ h => relations h k d) t

theorem lift_generator (k d : ℕ) {t : ℝ} (ht : 0 < t) (i : ℕ) :
    lift k d t (HeckeForm.family t k i) = family t k d i :=
  HeckeUnits.lift_generator k (fun x => family x k d) (fun _ h => relations h k d) ht i

theorem lift_cont (k d : ℕ) (A : Blocks k) (x y : Word k d) :
    ContinuousOn (fun u => lift k d u A x y) (Set.Ioi 0) :=
  HeckeUnits.lift_cont k (fun x => family x k d) (fun _ h => relations h k d)
    family_cont A x y

def realization (k d : ℕ) : Realization k d where
  L := lift k d
  generated _ ht := HeckeUnits.generated ht k
  generator _ ht := lift_generator k d ht
  continuous := lift_cont k d

theorem D_commute (ht : 0 < t) (v : Fin d → ℂ) (A : Blocks k) :
    Commute (D k v) (lift k d t A) :=
  (realization k d).commute ht v A

theorem unit_star (d : ℕ) (ht : 0 < t) (P Q : SYT s) :
    (lift k d t (unit P Q))ᴴ = lift k d t (unit Q P) :=
  (realization k d).unit_star ht P Q

theorem trace_path (ht : 0 < t) (v : Fin d → ℂ) (P : SYT s) :
    (D k v * lift k d t (unit P P)).trace = character s v :=
  (realization k d).trace_path ht v P

theorem multiplicity (d : ℕ) (ht : 0 < t) (P : SYT s) :
    Module.finrank ℂ (LinearMap.range (lift k d t (unit P P)).toLin') =
      Fintype.card (SSYT s d) :=
  (realization k d).multiplicity ht P

theorem unit_zero (ht : 0 < t) (P Q : SYT s) (h : d < height s) :
    lift k d t (unit P Q) = 0 :=
  (realization k d).unit_zero ht P Q h

theorem unit_ne_zero (ht : 0 < t) (P Q : SYT s) (h : height s ≤ d) :
    lift k d t (unit P Q) ≠ 0 :=
  (realization k d).unit_ne_zero ht P Q h

theorem unit_occurs (d : ℕ) (ht : 0 < t) (P Q : SYT s) :
    lift k d t (unit P Q) ≠ 0 ↔ height s ≤ d :=
  ⟨fun h => le_of_not_gt fun hg => h (unit_zero ht P Q hg), unit_ne_zero ht P Q⟩

theorem unit_product (d : ℕ) (t : ℝ) (P Q V : SYT s) :
    lift k d t (unit P Q) * lift k d t (unit Q V) = lift k d t (unit P V) := by
  rw [← map_mul, unit_mul]

theorem unit_product_zero (d : ℕ) (t : ℝ) (P Q U V : SYT s) (h : Q ≠ U) :
    lift k d t (unit P Q) * lift k d t (unit U V) = 0 := by
  have he : unit P Q * unit U V = 0 := by
    funext a
    by_cases ha : a = s
    · subst a
      rw [Pi.mul_apply, unit_self, unit_self, Matrix.single_mul_single_of_ne _ _ _ _ h]
      rfl
    · simp [unit_other P Q ha]
  rw [← map_mul, he, map_zero]

theorem unit_product_other (d : ℕ) (t : ℝ) {a : Shape k} (P Q : SYT s) (U V : SYT a)
    (h : s ≠ a) : lift k d t (unit P Q) * lift k d t (unit U V) = 0 := by
  have he : unit P Q * unit U V = 0 := by
    funext b
    by_cases hb : b = s
    · subst b
      simp [unit_other U V h]
    · simp [unit_other P Q hb]
  rw [← map_mul, he, map_zero]

/-- Multiplicity of the λ module isolated by a primitive diagonal unit. -/
def multiplicitySpace (d : ℕ) (t : ℝ) (P : SYT s) :
    Submodule ℂ (Word k d → ℂ) :=
  LinearMap.range (lift k d t (unit P P)).toLin'

def restriction (t : ℝ) (P : SYT s) (v : Fin d → ℂ) :
    Module.End ℂ (multiplicitySpace d t P) :=
  (lift k d t (unit P P)).toLin'.rangeRestrict.comp
    ((D k v).toLin'.comp (multiplicitySpace d t P).subtype)

theorem restriction_apply (ht : 0 < t) (P : SYT s) (v : Fin d → ℂ)
    (x : multiplicitySpace d t P) :
    (restriction t P v x).val = D k v *ᵥ x.val := by
  change lift k d t (unit P P) *ᵥ (D k v *ᵥ x.val) = _
  obtain ⟨y,hy⟩ := x.property
  change lift k d t (unit P P) *ᵥ y = x.val at hy
  rw [mulVec_mulVec, (D_commute ht v (unit P P)).symm.eq, ← mulVec_mulVec,
    ← hy, mulVec_mulVec y, unit_product]

theorem trace_restriction (ht : 0 < t) (P : SYT s) (v : Fin d → ℂ) :
    LinearMap.trace ℂ _ (restriction t P v) = character s v := by
  let f := (lift k d t (unit P P)).toLin'.rangeRestrict
  let g := (D k v).toLin'.comp (multiplicitySpace d t P).subtype
  have he : g.comp f = (D k v * lift k d t (unit P P)).toLin' := by
    rw [Matrix.toLin'_mul]
    rfl
  change LinearMap.trace ℂ _ (f.comp g) = _
  exact (LinearMap.trace_comp_comm' f g).symm.trans ((congrArg (LinearMap.trace ℂ _) he).trans
    ((Matrix.trace_toLin'_eq _).trans (trace_path ht _ _)))

theorem character_eq_schur (s : Shape k) (hd : height s ≤ d) (v : Fin d → ℂ) :
    character s v = Branching.schur (HighestWeight.shapeWeight s d) v :=
  Character.sum_weight s hd v

/-- Lemma D.2, in particular for arbitrary positive diagonal letters.
There are no assumptions on the matrix-unit or representation theory. -/
theorem lemma_D_2 (k d : ℕ) (ht : 0 < t) :
    HeckeReduction.Relations k ((t-t⁻¹:ℝ):ℂ) (family t k d) ∧
    (∀ (s : Shape k) (P : SYT s), lift k d t (unit P P) ≠ 0 ↔ height s ≤ d) ∧
    (∀ (s : Shape k) (P : SYT s), height s ≤ d → ∀ v : Fin d → ℂ,
      LinearMap.trace ℂ _ (restriction t P v) = Branching.schur (HighestWeight.shapeWeight s d) v) := by
  refine ⟨relations ht k d, fun _ P => unit_occurs d ht P P, ?_⟩
  intro a P ha v
  rw [trace_restriction ht, character_eq_schur a ha]

end FourierSchur.HeckeCharacter

end
end

-- Pieri
section

/-!
# Exterior-power Pieri rule (B.7)

All group actions use matrices in orthonormal bases. Tensor products have
the product basis, sums have the disjoint union basis, and duals use the
transpose of the inverse. The index of an admissible summand is its
subset of altered rows.
-/
set_option autoImplicit false
open scoped Classical Matrix
open FourierSchur.Tableaux FourierSchur.HighestWeight FourierSchur.LaurentCharacter
open FourierSchur.IntegralWeight FourierSchur.UnitaryOperations
open FourierSchur.ExteriorRepresentation (wedgeRep wedge_character wedge_unitary)
open FourierSchur.Branching (bump dualWeight dualWeight_dominant)
noncomputable section
namespace FourierSchur.Pieri

variable {d : ℕ}

theorem diagonal_det (U V : UGroup d) (x : Fin d → ℂ)
    (h : U.val = V.val * Matrix.diagonal x * V.valᴴ) :
    U.val.det = ∏ i, x i := by
  rw [h,Matrix.det_mul,Matrix.det_mul,mul_comm V.val.det, mul_assoc,
    ← Matrix.det_mul V.val V.valᴴ, show V.val * V.valᴴ = 1 from V.property.2,
    Matrix.det_one, mul_one, Matrix.det_diagonal]

theorem diag_nonzero (x : Fin d → ℂ) (hx : ∀ i, ‖x i‖ = 1) : ∀ i, x i ≠ 0 := by
  intro i hi
  have he := hx i
  simp [hi] at he

theorem diagonal_inverse (U V : UGroup d) (x : Fin d → ℂ)
    (hx : ∀ i, ‖x i‖ = 1) (h : U.val = V.val * Matrix.diagonal x * V.valᴴ) :
    (U⁻¹).val = V.val * Matrix.diagonal (fun i => (x i)⁻¹) * V.valᴴ := by
  have hc : star x = fun i => (x i)⁻¹ := by
    funext i
    apply eq_inv_of_mul_eq_one_left
    change star (x i) * x i = 1
    rw [Complex.star_def,Complex.conj_mul',hx]
    simp
  change U.valᴴ = _
  rw [h, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc, Matrix.diagonal_conjTranspose, hc]

theorem rep_character (l : Fin d → ℤ) (hl : Antitone l)
    (U V : UGroup d) (x : Fin d → ℂ)
    (h : U.val = V.val * Matrix.diagonal x * V.valᴴ) :
    (rep l hl).character U = value l x := by
  rw [rep,twist_character,diagonal_det U V x h,
    Character.character_diag _ (height_bound l hl) U x V h,weight_eq]
  rfl

theorem as_unitary (l : Fin d → ℤ) (hl : Antitone l) : IsUnitary (rep l hl) :=
  rep_unitary l hl

abbrev Move (l : Fin d → ℤ) (z : ℤ) (r : ℕ) := ↥(allowed l z r)
def moved {l : Fin d → ℤ} {z : ℤ} {r : ℕ} (s : Move l z r) := l + bump s.val z

theorem admissible {l : Fin d → ℤ} {z : ℤ} {r : ℕ} (s : Move l z r) : Antitone (moved s) :=
  (Finset.mem_filter.mp s.property).2

theorem move_injective (l : Fin d → ℤ) (z : ℤ) (hz : z = 1 ∨ z = -1) (r : ℕ) :
    Function.Injective (moved (l := l) (z := z) (r := r)) := by
  intro a b h
  exact Subtype.ext (Branching.bump_injective l (show z ≠ 0 by omega) h)

abbrev SumLabel (l : Fin d → ℤ) (z : ℤ) (r : ℕ) :=
  Σ s : Move l z r, Label (moved s) (admissible s)

def constituents (l : Fin d → ℤ) (z : ℤ) (r : ℕ) : Rep (UGroup d) (SumLabel l z r) :=
  sumRep (fun s : Move l z r => rep (moved s) (admissible s))

theorem constituents_unitary (l : Fin d → ℤ) (z : ℤ) (r : ℕ) :
    IsUnitary (constituents l z r) :=
  sum_unitary fun _ => as_unitary _ _

theorem product_character_eq (l : Fin d → ℤ) (hl : Antitone l) (z : ℤ)
    (hz : z = 1 ∨ z = -1) (r : ℕ) (U : UGroup d) :
    (productRep (rep l hl) (wedgeRep d r z)).character U =
      (constituents l z r).character U := by
  obtain ⟨V,x,hx,h⟩ := UnitarySpectral.diagonalize_norm U
  rw [product_character, rep_character l hl U V x h, wedge_character r z hz U x V h,
    LaurentCharacter.pieri l hl z hz r x (diag_nonzero x hx), constituents, sum_character,
    ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun s _ =>
    (rep_character (moved s) (admissible s) U V x h).symm

theorem equivalent {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (ρ : Rep (UGroup d) I) (σ : Rep (UGroup d) J)
    (hρ : IsUnitary ρ) (hσ : IsUnitary σ)
    (h : ∀ U, ρ.character U = σ.character U) : Nonempty (ρ.Equiv σ) :=
  CharacterIso.equiv_of_character ρ σ (CharacterIso.semisimple_of_unitary ρ hρ)
    (CharacterIso.semisimple_of_unitary σ hσ) (funext h)

theorem det_equiv (l : Fin d → ℤ) (hl : Antitone l) (c : ℤ) :
    Nonempty ((rep (fun i => c + l i) (shifted_dominant l hl c)).Equiv
      (twist c (rep l hl))) := by
  apply equivalent _ _ (as_unitary _ _) (twist_unitary _ _ (rep_unitary l hl))
  intro U
  obtain ⟨V,x,hx,h⟩ := UnitarySpectral.diagonalize_norm U
  rw [twist_character,rep_character _ _ U V x h,rep_character l hl U V x h,
    diagonal_det U V x h]
  exact determinant_twist l hl c x (diag_nonzero x hx)

theorem contra_to_dual {I : Type} [Fintype I] [DecidableEq I] (ρ : Rep (UGroup d) I) :
    Nonempty ((contra ρ).Equiv ρ.dual) := by
  let b := Pi.basisFun ℂ I
  refine ⟨Representation.Equiv.mk b.toDualEquiv ?_⟩
  intro U
  refine b.ext fun i => b.ext fun j => ?_
  change b.toDual ((coeff ρ U⁻¹)ᵀ.toLin' (b i)) (b j) =
    b.toDual (b i) (ρ U⁻¹ (b j))
  rw [Module.Basis.toDual_apply_left, Module.Basis.toDual_apply_right]
  simp [b, coeff, Matrix.toLin'_apply]

theorem dual_equiv (l : Fin d → ℤ) (hl : Antitone l) :
    Nonempty ((rep (dualWeight l) (dualWeight_dominant l hl)).Equiv (rep l hl).dual) := by
  obtain ⟨e⟩ := contra_to_dual (rep l hl)
  suffices he : Nonempty ((rep (dualWeight l) (dualWeight_dominant l hl)).Equiv
      (contra (rep l hl))) from he.elim fun a => ⟨a.trans e⟩
  apply equivalent _ _ (as_unitary _ _) (contra_unitary (as_unitary _ _))
  intro U
  obtain ⟨V,x,hx,h⟩ := UnitarySpectral.diagonalize_norm U
  rw [contra_character,rep_character _ _ U V x h,
    rep_character _ _ _ _ _ (diagonal_inverse U V x hx h)]
  exact LaurentCharacter.dual l hl x (diag_nonzero x hx)

theorem exterior_pieri (l : Fin d → ℤ) (hl : Antitone l) (z : ℤ)
    (hz : z = 1 ∨ z = -1) (r : ℕ) :
    Nonempty ((productRep (rep l hl) (wedgeRep d r z)).Equiv (constituents l z r)) := by
  exact equivalent _ _ (product_unitary (as_unitary _ _) (wedge_unitary r z))
    (constituents_unitary l z r) (product_character_eq l hl z hz r)

end FourierSchur.Pieri

end
end

-- Alphabet Restriction
section

/-! # Principal specialization and exact alphabet restrictions

This module relates the scalar product calculation in Appendix D to
actual columns of the paired-word isometry, including the positive phase.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.AlphabetRestriction
open Tableaux HeckeTensor HeckeCharacter HeckeEncoding Matrix

variable {k d c : ℕ} {t : ℝ}

def lengths (s : Shape k) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun a : Cell s => (row a).val = i)).card

theorem lengths_mono (s : Shape k) : Antitone (lengths s) := by
  intro i j hij
  exact HighestWeight.shapeWeight_antitone s (j+1)
    (show (⟨i,by omega⟩ : Fin (j+1)) ≤ ⟨j,by omega⟩ from hij)

theorem lengths_zero (s : Shape k) (i : ℕ) (h : height s ≤ i) : lengths s i = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro a ha
  have hl : (row a).val < height s := Finset.le_sup
    (f := fun z : Fin k × Fin k => z.1.val+1) a.property
  exact (hl.trans_le h).ne (Finset.mem_filter.mp ha).2

theorem lengths_sum (s : Shape k) :
    ∑ i ∈ Finset.range (height s), lengths s i = k := by
  rw [← Fin.sum_univ_eq_sum_range]
  change ∑ i, HighestWeight.shapeWeight s (height s) i = k
  rw [← HighestWeight.highest_weight s le_rfl, HighestWeight.weight_sum]

theorem Z_eq (s : Shape k) (hs : height s ≤ d) (v : Fin d → ℝ) :
    Z s v = Branching.schur (HighestWeight.shapeWeight s d) (fun i => (v i)^2) := by
  rw [← Character.sum_weight s hs]
  apply Finset.sum_congr rfl
  intro G _
  simpa [HighestWeight.weight] using
    (Finset.prod_fiberwise' Finset.univ G.val (fun i => (v i)^2)).symm

theorem Z_principal (s : Shape k) (hs : height s ≤ d) (ht : 1 < t) :
    Z s (principal t d) = RowCut.Z d (t⁻¹^2) (lengths s) := by
  have hp : 0 < t⁻¹ := inv_pos.mpr (by linarith)
  have hq : t⁻¹^2 < 1 := pow_lt_one₀ hp.le (inv_lt_one_of_one_lt₀ ht) (by decide)
  rw [Z_eq s hs, ← RowCut.principal_specialization_asc d (pow_pos hp _) hq (lengths_mono s)]
  congr 1
  funext i
  exact pow_right_comm (t⁻¹) i.val 2

def includeWord (e : Fin d → Fin c) (x : Word k d) : Word k c := e ∘ x

theorem include_injective {e : Fin d → Fin c} (he : StrictMono e) :
    Function.Injective (includeWord (k:=k) e) :=
  fun _ _ h => funext fun i => he.injective (congrFun h i)

theorem generator_restrict {e : Fin d → Fin c} (he : StrictMono e) (t : ℝ) (u : ℕ)
    (f : Word k c → ℂ) :
    (family t k c u *ᵥ f) ∘ includeWord e =
      family t k d u *ᵥ (f ∘ includeWord e) := by
  by_cases hu : u+1 < k
  · simp only [family, dif_pos hu, LinearMap.toMatrix'_mulVec]
    funext x
    simp [Hecke.tensor_apply, Hecke.diagonal, Hecke.exchange, includeWord, Function.comp_def,
      he.injective.eq_iff, he.lt_iff_lt]
  · simp [family, hu]

theorem lift_restrict {e : Fin d → Fin c} (he : StrictMono e) (ht : 0 < t)
    (A : Blocks k) (f : Word k c → ℂ) :
    (lift k c t A *ᵥ f) ∘ includeWord e =
      lift k d t A *ᵥ (f ∘ includeWord e) := by
  have hA : A ∈ Algebra.adjoin ℂ (Set.range (HeckeForm.family t k)) :=
    HeckeUnits.generated ht k ▸ Algebra.mem_top
  induction hA using Algebra.adjoin_induction generalizing f with
  | mem B h =>
    obtain ⟨u,rfl⟩ := h
    rw [lift_generator k c ht, lift_generator k d ht, generator_restrict he]
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_one, map_one,
      smul_mulVec, smul_mulVec, one_mulVec, one_mulVec]
    rfl
  | add a b _ _ ha hb =>
    rw [map_add, map_add, add_mulVec, add_mulVec, ← ha, ← hb]
    rfl
  | mul a b _ _ ha hb =>
    rw [map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, ha, hb]

theorem entry_restrict {e : Fin d → Fin c} (he : StrictMono e) (ht : 0 < t)
    (A : Blocks k) (x y : Word k d) :
    lift k c t A (includeWord e x) (includeWord e y) = lift k d t A x y := by
  have hs : (Pi.single (includeWord e y) 1 : Word k c → ℂ) ∘ includeWord e =
      Pi.single y 1 := by
    funext w
    simp [Pi.single_apply, (include_injective he).eq_iff]
  have h := congrFun (lift_restrict he ht A (Pi.single (includeWord e y) 1)) x
  rw [hs, Function.comp_apply] at h
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h

variable {s : Shape k}

def column (t : ℝ) (v : Fin d → ℝ) (hs : height s ≤ d) (P Q : SYT s)
    (x y : Word k d) : ℂ :=
  W (realization k d) t v (x,y) ⟨⟨s,hs⟩,P,Q⟩

theorem column_apply (t : ℝ) (v : Fin d → ℝ) (hs : height s ≤ d) (P Q : SYT s)
    (x y : Word k d) :
    column t v hs P Q x y =
      (Real.sqrt (Z s v) : ℂ)⁻¹ *
      (lift k d t (unit P Q) x y * (∏ i, (v (y i) : ℂ))) := by
  change (((Real.sqrt (Z s v) : ℂ)⁻¹) •
    (lift k d t (unit P Q) * half k v) : Mat k d) x y = _
  rw [Matrix.smul_apply, smul_eq_mul, half, D, Matrix.mul_diagonal]
  rfl

theorem column_normalized (t : ℝ) (ht : 0 < t) (v : Fin d → ℝ) (hv : ∀ i, 0 < v i)
    (hs : height s ≤ d) (P Q : SYT s) :
    ∑ w : Word k d × Word k d, star (column t v hs P Q w.1 w.2) *
        column t v hs P Q w.1 w.2 = 1 := by
  let L : Labels k d := ⟨⟨s,hs⟩,P,Q⟩
  have h := congrArg (fun M => M L L) (W_iso (realization k d) ht v hv)
  simpa only [column, L, Prod.mk.eta, Matrix.mul_apply, Matrix.one_apply_eq, Matrix.conjTranspose_apply] using h

def coefficient (s : Shape k) (v : Fin c → ℝ) (e : Fin d → Fin c) : ℝ :=
  Real.sqrt (Z s (v ∘ e)) / Real.sqrt (Z s v)

theorem coefficient_pos (hs : height s ≤ d) (hc : height s ≤ c)
    {v : Fin c → ℝ} (hv : ∀ i, 0 < v i) (e : Fin d → Fin c) :
    0 < coefficient s v e :=
  div_pos (Real.sqrt_pos.mpr (Z_pos s hs _ (fun i => hv (e i))))
    (Real.sqrt_pos.mpr (Z_pos s hc _ hv))

theorem coefficient_sq (hs : height s ≤ d) (hc : height s ≤ c)
    {v : Fin c → ℝ} (hv : ∀ i, 0 < v i) (e : Fin d → Fin c) :
    coefficient s v e ^ 2 = Z s (v ∘ e) / Z s v := by
  rw [coefficient, div_pow, Real.sq_sqrt (Z_pos s hs (v ∘ e) (fun i => hv (e i))).le,
    Real.sq_sqrt (Z_pos s hc _ hv).le]

theorem column_restrict {e : Fin d → Fin c} (he : StrictMono e) (ht : 0 < t)
    {v : Fin c → ℝ} (hv : ∀ i, 0 < v i) (hs : height s ≤ d) (hc : height s ≤ c)
    (P Q : SYT s) (x y : Word k d) :
    column t v hc P Q (includeWord e x) (includeWord e y) =
      (coefficient s v e : ℂ) * column t (v ∘ e) hs P Q x y := by
  rw [column_apply, column_apply, entry_restrict he ht, coefficient, Complex.ofReal_div]
  have hne : (Real.sqrt (Z s (v ∘ e)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Z_pos s hs _ (fun i => hv (e i)))).ne'
  simp only [includeWord, Function.comp_apply]
  field_simp

theorem projected_mass {e : Fin d → Fin c} (he : StrictMono e) (ht : 0 < t)
    {v : Fin c → ℝ} (hv : ∀ i, 0 < v i) (hs : height s ≤ d) (hc : height s ≤ c)
    (P Q : SYT s) :
    (∑ w : Word k d × Word k d, star (column t v hc P Q
      (includeWord e w.1) (includeWord e w.2)) * column t v hc P Q
      (includeWord e w.1) (includeWord e w.2)) = ((Z s (v ∘ e) / Z s v : ℝ) : ℂ) := by
  simp_rw [column_restrict he ht hv hs hc, star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [← coefficient_sq hs hc hv, Complex.ofReal_pow]
  have h := column_normalized t ht (v ∘ e) (fun i => hv (e i)) hs P Q
  conv_rhs => rw [← mul_one ((coefficient s v e : ℂ)^2), ← h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  simp only [Complex.star_def]
  ring

theorem cast_strict (h : d ≤ c) : StrictMono (Fin.castLE h) := by
  intro a b hab
  exact hab

theorem principal_cast (h : d ≤ c) (t : ℝ) :
    principal t c ∘ Fin.castLE h = principal t d := rfl

theorem principal_sq (hs : height s ≤ d) (h : d ≤ c) (ht : 1 < t) :
    coefficient s (principal t c) (Fin.castLE h) ^ 2 =
    RowCut.Z d (t⁻¹^2) (lengths s) / RowCut.Z c (t⁻¹^2) (lengths s) := by
  rw [coefficient_sq hs (hs.trans h) (principal_pos (zero_lt_one.trans ht) c), principal_cast,
    Z_principal s hs ht, Z_principal s (hs.trans h) ht]

theorem principal_hook (hs : height s ≤ d) (h : d ≤ c) (ht : 1 < t) :
    coefficient s (principal t c) (Fin.castLE h) ^ 2 =
      RowCut.hook (t⁻¹^2) d (height s) (lengths s) /
      RowCut.hook (t⁻¹^2) c (height s) (lengths s) := by
  have hp : 0 < t⁻¹ := inv_pos.mpr (by linarith)
  have hq : t⁻¹^2 < 1 := pow_lt_one₀ hp.le (inv_lt_one_of_one_lt₀ ht) (by decide)
  rw [principal_sq hs h ht]
  exact RowCut.hook_ratio (pow_pos hp _) hq hs h (lengths_mono s) (lengths_zero s)

theorem principal_loss (hs : height s ≤ d) (h : d ≤ c) (ht : 1 < t) :
    1 - coefficient s (principal t c) (Fin.castLE h) ^ 2 ≤
        (k:ℝ) * (t⁻¹^2)^(d+1-height s) := by
  have hp : 0 < t⁻¹ := inv_pos.mpr (by linarith)
  have hq : t⁻¹^2 < 1 := pow_lt_one₀ hp.le (inv_lt_one_of_one_lt₀ ht) (by decide)
  rw [principal_sq hs h ht]
  have hb := RowCut.hook_bound (pow_pos hp _) hq hs h (lengths_mono s) (lengths_zero s)
  rwa [← Nat.cast_sum, lengths_sum] at hb

theorem principal_lower (hs : height s ≤ d) (h : d ≤ c) (ht : 1 < t) :
    (1 - (t⁻¹^2)^(d+1-height s))^k ≤ coefficient s (principal t c) (Fin.castLE h) ^ 2 := by
  have hp : 0 < t⁻¹ := inv_pos.mpr (by linarith)
  have hq : t⁻¹^2 < 1 := pow_lt_one₀ hp.le (inv_lt_one_of_one_lt₀ ht) (by decide)
  rw [principal_hook hs h ht, RowCut.hook, RowCut.hook]
  unfold RowCut.hookRow
  rw [Finset.prod_sigma', Finset.prod_sigma', ← Finset.prod_div_distrib]
  let S : Finset (Σ _ : ℕ, ℕ) := (Finset.range (height s)).sigma fun i => Finset.range (lengths s i)
  have hcard : S.card = k := by simp [S, lengths_sum]
  have he (x : ℝ) : x^k = ∏ _ ∈ S, x := by rw [Finset.prod_const, hcard]
  rw [he]
  apply Finset.prod_le_prod (fun _ _ => RowCut.factor_nonneg (pow_pos hp 2).le hq.le _)
  intro x hx
  have hi := Finset.mem_range.mp (Finset.mem_sigma.mp hx).1
  apply (le_div_iff₀ (RowCut.factor_pos (pow_pos hp _).le hq (by omega))).mpr
  exact (mul_le_of_le_one_right (RowCut.factor_nonneg (pow_pos hp 2).le hq.le _)
    (sub_le_self _ (pow_nonneg (pow_pos hp 2).le _))).trans
    (RowCut.factor_mono (pow_pos hp 2).le hq.le (by omega))

end FourierSchur.AlphabetRestriction

end
end
