import Reference.Foundations.RegisterBlocks
import Mathlib.RepresentationTheory.Character
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Reference.Hecke.Reduction
import Reference.Hecke.Algebra
import Reference.RepresentationTheory.CharacterIsomorphism
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Reference.Foundations.GateBounds
import Mathlib.Data.Matrix.Basis
import Reference.RepresentationTheory.RowCut

-- Exterior Representation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem wedge_one (d r : ℕ) : wedgeMatrix r (1 : Mat d) = 1 := by sorry

theorem wedge_mul (r : ℕ) (A B : Mat d) :
    wedgeMatrix r (A * B) = wedgeMatrix r A * wedgeMatrix r B := by sorry

theorem wedge_entry (U : Mat d) (s t : Index d r) :
    wedgeMatrix r U s t = (Matrix.of fun i j => U (entries s j) (entries t i)).det := by sorry

theorem wedge_adjoint (r : ℕ) (A : Mat d) :
    wedgeMatrix r Aᴴ = (wedgeMatrix r A)ᴴ := by sorry

def twist (z : ℤ) (A : Mat d) : Mat d := if z = 1 then A else Aᴴᵀ

theorem twist_mul (z : ℤ) (A B : Mat d) : twist z (A * B) = twist z A * twist z B := by sorry

theorem twist_one (d : ℕ) (z : ℤ) : twist z (1 : Mat d) = 1 := by sorry

theorem twist_adjoint (z : ℤ) (A : Mat d) : twist z Aᴴ = (twist z A)ᴴ := by sorry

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
    Matrix.toLin'.symm (wedgeRep d r z U) ∈ unitary (Matrix (Index d r) (Index d r) ℂ) := by sorry

theorem product_entries (s : Index d r) (x : Fin d → ℂ) :
    (∏ j, x (entries s j)) = ∏ i ∈ s.val, x i := by sorry

theorem diagonal_entry (s : Index d r) (x : Fin d → ℂ) :
    wedgeMatrix r (Matrix.diagonal x) s s = ∏ i ∈ s.val, x i := by sorry

theorem trace_diagonal (r : ℕ) (z : ℤ) (x : Fin d → ℂ) :
    (wedgeMatrix r (Matrix.diagonal (fun i => x i ^ z))).trace =
      Branching.exterior x z r := by sorry

theorem twist_diagonal (z : ℤ) (hz : z = 1 ∨ z = -1) (x : Fin d → ℂ)
    (hx : Matrix.diagonal x ∈ unitary (Mat d)) :
    twist z (Matrix.diagonal x) = Matrix.diagonal (fun i => x i ^ z) := by sorry

theorem wedge_character (r : ℕ) (z : ℤ) (hz : z = 1 ∨ z = -1)
    (U : unitary (Mat d)) (x : Fin d → ℂ) (V : unitary (Mat d))
    (h : U.val = V.val * Matrix.diagonal x * V.valᴴ) :
    (wedgeRep d r z).character U = Branching.exterior x z r := by sorry

theorem wedge_transpose (r : ℕ) (A : Mat d) :
    wedgeMatrix r Aᵀ = (wedgeMatrix r A)ᵀ := by sorry

theorem wedge_dual_equiv (d r : ℕ) :
    Nonempty ((wedgeRep d r (-1)).Equiv (wedgeRep d r 1).dual) := by sorry

theorem wedge_dual_character (r : ℕ) (U : unitary (Mat d)) (x : Fin d → ℂ)
    (V : unitary (Mat d)) (h : U.val = V.val * Matrix.diagonal x * V.valᴴ) :
    (wedgeRep d r 1).dual.character U = Branching.exterior x (-1) r := by sorry

end FourierSchur.ExteriorRepresentation

end
end

-- Hecke Tensor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    family t k d i.val = LinearMap.toMatrix' (Hecke.tensor (t:ℂ) i j) := by sorry

theorem relations (ht : 0 < t) (k d : ℕ) :
    HeckeReduction.Relations k ((t-t⁻¹ : ℝ) : ℂ) (family t k d) := by sorry

theorem family_cont (i : ℕ) (x y : Word k d) :
    ContinuousOn (fun t => family t k d i x y) (Set.Ioi 0) := by sorry

theorem family_one (d : ℕ) {i j : Fin k} (h : i.val+1 = j.val)
    (f : Word k d → ℂ) :
    family 1 k d i.val *ᵥ f = SlotBlocks.slots (Equiv.swap i j) f := by sorry

theorem family_star (t : ℝ) (k d u : ℕ) : (family t k d u)ᴴ = family t k d u := by sorry

def D (k : ℕ) (v : Fin d → ℂ) : Mat k d := diagonal (Hecke.weight v)

theorem D_eq (k : ℕ) (v : Fin d → ℂ) :
    D k v = HighestWeight.powerMatrix k (diagonal v) := by sorry

def Cut (k : ℕ) (v : Fin d → ℂ) (z : ℂ) : Mat k d :=
  diagonal fun x => if Hecke.weight v x = z then (1:ℂ) else 0

theorem cut_idem (k : ℕ) (v : Fin d → ℂ) (z : ℂ) : IsIdempotentElem (Cut k v z) := by sorry

theorem cut_comm (v : Fin d → ℂ) (z : ℂ) (t : ℝ) (k u : ℕ) :
    Commute (Cut k v z) (family t k d u) := by sorry

theorem cut_sum (k : ℕ) (v : Fin d → ℂ) :
    (∑ z ∈ Finset.univ.image (fun x : Word k d => Hecke.weight v x), z • Cut k v z) = D k v := by sorry

theorem trace_rigid (Q : ℝ → Mat k d)
    (hi : ∀ u, 0 < u → IsIdempotentElem (Q u))
    (hc : ∀ x y, ContinuousOn (fun t => Q t x y) (Set.Ioi 0))
    (ht : 0 < t) : (Q t).trace = (Q 1).trace := by sorry

theorem trace_weight (P : ℝ → Mat k d)
    (hi : ∀ u, 0 < u → IsIdempotentElem (P u))
    (hc : ∀ x y, ContinuousOn (fun u => P u x y) (Set.Ioi 0))
    (v : Fin d → ℂ) (hm : ∀ u, 0 < u → ∀ z, Commute (Cut k v z) (P u))
    (ht : 0 < t) : (D k v * P t).trace = (D k v * P 1).trace := by sorry

theorem D_comm (v : Fin d → ℂ) (P : Mat k d)
    (hp : ∀ z, Commute (Cut k v z) P) : Commute (D k v) P := by sorry

section Blocks
abbrev Blocks (k : ℕ) := ∀ s : Shape k, Matrix (SYT s) (SYT s) ℂ

theorem cut_lift (v : Fin d → ℂ) (z : ℂ) (t : ℝ)
    (R : ℕ → Blocks k) (hg : Algebra.adjoin ℂ (Set.range R) = ⊤)
    (L : Blocks k →ₐ[ℂ] Mat k d) (hL : ∀ i, L (R i) = family t k d i)
    (A : Blocks k) : Commute (Cut k v z) (L A) := by sorry

variable {s : Shape k}

def unit (P Q : SYT s) : Blocks k :=
  Pi.single s (Matrix.single P Q 1)

theorem unit_self (P Q : SYT s) :
    unit P Q s = Matrix.single P Q 1 := by sorry

theorem unit_other (P Q : SYT s) {a : Shape k} (ha : a ≠ s) : unit P Q a = 0 := by sorry

theorem unit_mul (P Q R : SYT s) : unit P Q * unit Q R = unit P R := by sorry

open SlotBlocks

/-- At t = 1, the full image algebra acts on the tableau index in the
canonical Schur transform. -/
theorem intertwine_one
    (hg : Algebra.adjoin ℂ (Set.range (HeckeForm.family 1 k)) = ⊤)
    (L : Blocks k →ₐ[ℂ] Mat k d)
    (hL : ∀ i, L (HeckeForm.family 1 k i) = family 1 k d i)
    (G : SSYT s d) (A : Blocks k) (ψ : words k d) :
    readBlock G (S k d (L A *ᵥ ψ)) = A s *ᵥ readBlock G (S k d ψ) := by sorry

theorem canonical_trace (A : Mat k d) :
    A.trace = ∑ l : SchurLabel k d, Canonical.transform (A *ᵥ Canonical.basis l) l := by sorry

theorem D_on_label (v : Fin d → ℂ) (ψ : words k d) (G : SSYT s d) (P : SYT s) :
    Canonical.transform (D k v *ᵥ ψ) ⟨s,G,P⟩ =
    (∏ i, v i ^ HighestWeight.weight G i) * Canonical.transform ψ ⟨s,G,P⟩ := by sorry

/-- Schur polynomial in semistandard tableau coordinates. -/
def character (s : Shape k) (v : Fin d → ℂ) : ℂ :=
  ∑ G : SSYT s d, ∏ i, v i ^ HighestWeight.weight G i

theorem character_cells (s : Shape k) (v : Fin d → ℂ) :
    character s v = ∑ G : SSYT s d, ∏ c : Cell s, v (G.val c) := by sorry

theorem trace_one
    (hg : Algebra.adjoin ℂ (Set.range (HeckeForm.family 1 k)) = ⊤)
    (L : Blocks k →ₐ[ℂ] Mat k d)
    (hL : ∀ i, L (HeckeForm.family 1 k i) = family 1 k d i)
    (v : Fin d → ℂ) (A : Blocks k) :
    (D k v * L A).trace = ∑ a : Shape k, character a v * (A a).trace := by sorry

theorem trace_path_one
    (hg : Algebra.adjoin ℂ (Set.range (HeckeForm.family 1 k)) = ⊤)
    (L : Blocks k →ₐ[ℂ] Mat k d)
    (hL : ∀ i, L (HeckeForm.family 1 k i) = family 1 k d i)
    (v : Fin d → ℂ) (P : SYT s) :
    (D k v * L (unit P P)).trace = character s v := by sorry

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
    Commute (D k v) (T.L t A) := by sorry

theorem adjoint (ht : 0 < t) (A : Blocks k) :
    (T.L t A)ᴴ = T.L t (fun a => (A a)ᴴ) := by sorry

theorem unit_star (ht : 0 < t) (P Q : SYT s) :
    (T.L t (unit P Q))ᴴ = T.L t (unit Q P) := by sorry

theorem unit_idem (t : ℝ) (P : SYT s) : IsIdempotentElem (T.L t (unit P P)) := by sorry

theorem trace_path (ht : 0 < t) (v : Fin d → ℂ) (P : SYT s) :
    (D k v * T.L t (unit P P)).trace = character s v := by sorry

theorem ordinary_trace (ht : 0 < t) (P : SYT s) :
    (T.L t (unit P P)).trace = (Fintype.card (SSYT s d) : ℂ) := by sorry

theorem multiplicity (ht : 0 < t) (P : SYT s) :
    Module.finrank ℂ (LinearMap.range (T.L t (unit P P)).toLin') =
      Fintype.card (SSYT s d) := by sorry

theorem unit_zero (ht : 0 < t) (P Q : SYT s) (h : d < height s) :
    T.L t (unit P Q) = 0 := by sorry

theorem unit_ne_zero (ht : 0 < t) (P Q : SYT s) (h : height s ≤ d) :
    T.L t (unit P Q) ≠ 0 := by sorry

end Realization
end Blocks
end FourierSchur.HeckeTensor

end
end

-- Unitary Spectral
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Matrix form of the complex unitary spectral theorem. -/
set_option autoImplicit false
noncomputable section
open FourierSchur.HighestWeight Matrix
open scoped InnerProductSpace
namespace FourierSchur.UnitarySpectral

variable {d : ℕ}

abbrev Vect (d : ℕ) := EuclideanSpace ℂ (Fin d)

theorem cancel (A B : Mat d) (h : A * B = 1) (x : Vect d) :
    A.toEuclideanLin (B.toEuclideanLin x) = x := by sorry

theorem as_isometry (U : unitary (Mat d)) :
    ∃ T : Vect d ≃ₗᵢ[ℂ] Vect d, ∀ x, T x = U.val.toEuclideanLin x := by sorry

/-- All entries of the diagonal have modulus one. -/
theorem diagonalize_norm (U : unitary (Mat d)) :
    ∃ V : unitary (Mat d), ∃ x : Fin d → ℂ,
      (∀ i, ‖x i‖ = 1) ∧ U.val = V.val * Matrix.diagonal x * V.valᴴ := by sorry

theorem diagonalize (U : unitary (Mat d)) :
    ∃ V : unitary (Mat d), ∃ x : Fin d → ℂ, U.val = V.val * Matrix.diagonal x * V.valᴴ := by sorry

end FourierSchur.UnitarySpectral

end
end

-- Young Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (row c).val ≤ (T.val c).val ∧ (col c).val ≤ (T.val c).val := by sorry

def liftPos (h : m ≤ k) (p : Fin m × Fin m) : Fin k × Fin k :=
  (Fin.castLE h p.1, Fin.castLE h p.2)

theorem liftPos_injective (h : m ≤ k) : Function.Injective (liftPos h) := by sorry

theorem liftPos_mono (h : m ≤ k) : Monotone (liftPos h) := by sorry

def pos (h : m ≤ k) (T : SYT s) (i : Fin m) : Fin m × Fin m :=
  let c := T.val.symm (Fin.castLE h i)
  have ht : (T.val c).val < m := by rw [show T.val c = _ from T.val.apply_symm_apply _]; exact i.isLt
  (⟨(row c).val,lt_of_le_of_lt (bounds T c).1 ht⟩,
   ⟨(col c).val,lt_of_le_of_lt (bounds T c).2 ht⟩)

theorem lift_pos (h : m ≤ k) (T : SYT s) (i : Fin m) :
    liftPos h (pos h T i) = (T.val.symm (Fin.castLE h i)).val := by sorry

theorem pos_injective (h : m ≤ k) (T : SYT s) : Function.Injective (pos h T) := by sorry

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
    liftPos h ((place h T i).val) = (T.val.symm (Fin.castLE h i)).val := by sorry

def embed (h : m ≤ k) (T : SYT s) (c : Cell (shape h T)) : Cell s :=
  T.val.symm (Fin.castLE h ((place h T).symm c))

theorem embed_val (h : m ≤ k) (T : SYT s) (c : Cell (shape h T)) :
    (embed h T c).val = liftPos h c.val := by sorry

theorem embed_injective (h : m ≤ k) (T : SYT s) :
    Function.Injective (embed h T) := by sorry

theorem embed_mono (h : m ≤ k) (T : SYT s) : StrictMono (embed h T) := by sorry

/-- Retain the first m time labels of a standard tableau. -/
def path (h : m ≤ k) (T : SYT s) : SYT (shape h T) :=
  ⟨(place h T).symm, by
    intro a b hab
    have ht := T.property (embed_mono h T hab)
    rw [embed,embed,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at ht
    exact ht⟩

theorem colVal_path (h : m ≤ k) (T : SYT s) (i : Fin m) :
    YoungIrrep.colVal (path h T) i = YoungIrrep.colVal T (Fin.castLE h i) := by sorry

theorem shape_weight (h : m ≤ k) (T : SYT s) (d : ℕ) (i : Fin d) :
    HighestWeight.shapeWeight (shape h T) d i =
      ((Tableaux.path T m).filter fun c => (row c).val = i.val).card := by sorry

end FourierSchur.YoungPrefix

end
end

-- Hecke Encoding
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (hv : ∀ i, 0 < v i) : 0 < Z s v := by sorry

def half (k : ℕ) (v : Fin d → ℝ) : Mat k d := D k (fun i => (v i:ℂ))

theorem half_square (k : ℕ) (v : Fin d → ℝ) :
    half k v * (half k v)ᴴ = D k (fun i => (v i : ℂ)^2) := by sorry

theorem trace_normalization (T : Realization k d) (ht : 0 < t)
    (P : SYT s) (v : Fin d → ℝ) :
    (T.L t (unit P P) * (half k v * (half k v)ᴴ)).trace = (Z s v : ℂ) := by sorry

theorem unit_vanish (P Q U V : SYT s) (hne : Q ≠ U) :
    unit P Q * unit U V = 0 := by sorry

theorem unit_orthogonal {r : Shape k} (P Q : SYT s) (U V : SYT r) (hne : s ≠ r) :
    unit P Q * unit U V = 0 := by sorry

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
    (W T t v)ᴴ * W T t v = 1 := by sorry

/-- Square root of the principal diagonal, with letters numbered from zero. -/
def principal (t : ℝ) (d : ℕ) : Fin d → ℝ := fun i => (t⁻¹)^i.val

theorem principal_pos (ht : 0 < t) (d : ℕ) (i : Fin d) : 0 < principal t d i := by sorry

theorem principal_iso (T : Realization k d) (ht : 0 < t) :
    (W T t (principal t d))ᴴ * W T t (principal t d) = 1 := by sorry

end FourierSchur.HeckeEncoding

end
end

-- Hecke Span
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Hecke.Span (t:ℂ) (fun f => family t k d i *ᵥ F f) := by sorry

theorem lift_preserves (T : Realization k d) (ht : 0 < t) (A : Blocks k) :
    ∀ F : (Word k d → ℂ) → Word k d → ℂ, Hecke.Span (t:ℂ) F →
      Hecke.Span (t:ℂ) (fun f => T.L t A *ᵥ F f) := by sorry

theorem span_of_lift (T : Realization k d) (ht : 0 < t) (A : Blocks k) :
    Hecke.Span (t:ℂ) (fun f => T.L t A *ᵥ f) := by sorry

theorem lift_of_span (T : Realization k d) (ht : 0 < t)
    {F : (Word k d → ℂ) → Word k d → ℂ} (h : Hecke.Span (t:ℂ) F) :
    ∃ A : Blocks k, ∀ f, F f = T.L t A *ᵥ f := by sorry

end FourierSchur.HeckeSpan

end
end

-- Character
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    G.val a < G.val b := by sorry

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
    Function.Bijective (rows (s := s) (d := d)) := by sorry

theorem rows_value (G : SSYT s d) (hd : height s ≤ d) {R : Type*} [CommRing R] (x : Fin d → R) :
    value x (rows G) = ∏ j, x j ^ weight G j := by sorry

theorem sum_weight (s : Shape k) (hd : height s ≤ d) {R : Type*} [CommRing R] (x : Fin d → R) :
    (∑ G : SSYT s d, ∏ i, x i ^ weight G i) = schur (shapeWeight s d) x := by sorry

theorem trace_diag (s : Shape k) (hd : height s ≤ d) (x : Fin d → ℂ) :
    Matrix.trace (matrix s (Matrix.diagonal x)) = schur (shapeWeight s d) x := by sorry

theorem character_trace (s : Shape k) (U : unitary (Mat d)) :
    (unitaryRep s d).character U = Matrix.trace (matrix s U.val) := by sorry

theorem character_diag (s : Shape k) (hd : height s ≤ d) (U : unitary (Mat d))
    (x : Fin d → ℂ) (V : unitary (Mat d)) (h : U.val = V.val * Matrix.diagonal x * V.valᴴ) :
    (unitaryRep s d).character U = schur (shapeWeight s d) x := by sorry

theorem character_alternant (s : Shape k) (hd : height s ≤ d) (U : unitary (Mat d))
    (x : Fin d → ℂ) (V : unitary (Mat d)) (h : U.val = V.val * Matrix.diagonal x * V.valᴴ) :
    alternant (shapeWeight s d) x = alternant 0 x * (unitaryRep s d).character U := by sorry

theorem character_quotient (s : Shape k) (hd : height s ≤ d) (U : unitary (Mat d))
    (x : Fin d → ℂ) (V : unitary (Mat d)) (h : U.val = V.val * Matrix.diagonal x * V.valᴴ)
    (hx : Function.Injective x) :
    (unitaryRep s d).character U = alternant (shapeWeight s d) x / alternant 0 x := by sorry

/-- At coincident eigenvalues the same polynomial yields the continuous value. -/
theorem continuous_schur (l : Fin d → ℕ) (hl : Antitone l) :
    Continuous (fun x : Fin d → ℂ => schur l x) := by sorry

theorem spectral_character (s : Shape k) (hd : height s ≤ d) (U : unitary (Mat d)) :
    ∃ V : unitary (Mat d), ∃ x : Fin d → ℂ,
      (∀ i, ‖x i‖ = 1) ∧ U.val = V.val * Matrix.diagonal x * V.valᴴ ∧
        (unitaryRep s d).character U = schur (shapeWeight s d) x := by sorry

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
        (Function.Injective x → (unitaryRep s d).character U = alternant l x / alternant 0 x)) := by sorry

end FourierSchur.Character

end
end

-- Hecke Expansion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (A s P Q) • unit P Q := by sorry

theorem lift_expansion (T : Realization k d) (ht : 0 < t) (A : Blocks k) :
    T.L t A = ∑ p : Labels k d, A p.1.val p.2.1 p.2.2 • T.L t (unit p.2.1 p.2.2) := by sorry

theorem weighted_entry (X : Mat k d) (v : Fin d → ℝ) (x y : Word k d) :
    (X *ᵥ (Hecke.weight (fun i => (v i:ℂ)) * Pi.single y 1)) x = (X * half k v) x y := by sorry

theorem weighted_basis (T : Realization k d) (ht : 0 < t)
    (v : Fin d → ℝ) (hv : ∀ i, 0 < v i) (A : Blocks k) :
    ∃ c : Labels k d → ℂ, ∀ w : Word k d × Word k d,
      (T.L t A *ᵥ (Hecke.weight (fun i => (v i:ℂ)) * Pi.single w.2 1)) w.1 =
        ∑ p, W T t v w p * c p := by sorry

end FourierSchur.HeckeExpansion

end
end

-- Hecke Character
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    lift k d t (HeckeForm.family t k i) = family t k d i := by sorry

theorem lift_cont (k d : ℕ) (A : Blocks k) (x y : Word k d) :
    ContinuousOn (fun u => lift k d u A x y) (Set.Ioi 0) := by sorry

def realization (k d : ℕ) : Realization k d where
  L := lift k d
  generated _ ht := HeckeUnits.generated ht k
  generator _ ht := lift_generator k d ht
  continuous := lift_cont k d

theorem D_commute (ht : 0 < t) (v : Fin d → ℂ) (A : Blocks k) :
    Commute (D k v) (lift k d t A) := by sorry

theorem unit_star (d : ℕ) (ht : 0 < t) (P Q : SYT s) :
    (lift k d t (unit P Q))ᴴ = lift k d t (unit Q P) := by sorry

theorem trace_path (ht : 0 < t) (v : Fin d → ℂ) (P : SYT s) :
    (D k v * lift k d t (unit P P)).trace = character s v := by sorry

theorem multiplicity (d : ℕ) (ht : 0 < t) (P : SYT s) :
    Module.finrank ℂ (LinearMap.range (lift k d t (unit P P)).toLin') =
      Fintype.card (SSYT s d) := by sorry

theorem unit_zero (ht : 0 < t) (P Q : SYT s) (h : d < height s) :
    lift k d t (unit P Q) = 0 := by sorry

theorem unit_ne_zero (ht : 0 < t) (P Q : SYT s) (h : height s ≤ d) :
    lift k d t (unit P Q) ≠ 0 := by sorry

theorem unit_occurs (d : ℕ) (ht : 0 < t) (P Q : SYT s) :
    lift k d t (unit P Q) ≠ 0 ↔ height s ≤ d := by sorry

theorem unit_product (d : ℕ) (t : ℝ) (P Q V : SYT s) :
    lift k d t (unit P Q) * lift k d t (unit Q V) = lift k d t (unit P V) := by sorry

theorem unit_product_zero (d : ℕ) (t : ℝ) (P Q U V : SYT s) (h : Q ≠ U) :
    lift k d t (unit P Q) * lift k d t (unit U V) = 0 := by sorry

theorem unit_product_other (d : ℕ) (t : ℝ) {a : Shape k} (P Q : SYT s) (U V : SYT a)
    (h : s ≠ a) : lift k d t (unit P Q) * lift k d t (unit U V) = 0 := by sorry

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
    (restriction t P v x).val = D k v *ᵥ x.val := by sorry

theorem trace_restriction (ht : 0 < t) (P : SYT s) (v : Fin d → ℂ) :
    LinearMap.trace ℂ _ (restriction t P v) = character s v := by sorry

theorem character_eq_schur (s : Shape k) (hd : height s ≤ d) (v : Fin d → ℂ) :
    character s v = Branching.schur (HighestWeight.shapeWeight s d) v := by sorry

/-- Lemma D.2, in particular for arbitrary positive diagonal letters.
There are no assumptions on the matrix-unit or representation theory. -/
theorem lemma_D_2 (k d : ℕ) (ht : 0 < t) :
    HeckeReduction.Relations k ((t-t⁻¹:ℝ):ℂ) (family t k d) ∧
    (∀ (s : Shape k) (P : SYT s), lift k d t (unit P P) ≠ 0 ↔ height s ≤ d) ∧
    (∀ (s : Shape k) (P : SYT s), height s ≤ d → ∀ v : Fin d → ℂ,
      LinearMap.trace ℂ _ (restriction t P v) = Branching.schur (HighestWeight.shapeWeight s d) v) := by sorry

end FourierSchur.HeckeCharacter

end
end

-- Pieri
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    U.val.det = ∏ i, x i := by sorry

theorem diag_nonzero (x : Fin d → ℂ) (hx : ∀ i, ‖x i‖ = 1) : ∀ i, x i ≠ 0 := by sorry

theorem diagonal_inverse (U V : UGroup d) (x : Fin d → ℂ)
    (hx : ∀ i, ‖x i‖ = 1) (h : U.val = V.val * Matrix.diagonal x * V.valᴴ) :
    (U⁻¹).val = V.val * Matrix.diagonal (fun i => (x i)⁻¹) * V.valᴴ := by sorry

theorem rep_character (l : Fin d → ℤ) (hl : Antitone l)
    (U V : UGroup d) (x : Fin d → ℂ)
    (h : U.val = V.val * Matrix.diagonal x * V.valᴴ) :
    (rep l hl).character U = value l x := by sorry

theorem as_unitary (l : Fin d → ℤ) (hl : Antitone l) : IsUnitary (rep l hl) := by sorry

abbrev Move (l : Fin d → ℤ) (z : ℤ) (r : ℕ) := ↥(allowed l z r)
def moved {l : Fin d → ℤ} {z : ℤ} {r : ℕ} (s : Move l z r) := l + bump s.val z

theorem admissible {l : Fin d → ℤ} {z : ℤ} {r : ℕ} (s : Move l z r) : Antitone (moved s) := by sorry

theorem move_injective (l : Fin d → ℤ) (z : ℤ) (hz : z = 1 ∨ z = -1) (r : ℕ) :
    Function.Injective (moved (l := l) (z := z) (r := r)) := by sorry

abbrev SumLabel (l : Fin d → ℤ) (z : ℤ) (r : ℕ) :=
  Σ s : Move l z r, Label (moved s) (admissible s)

def constituents (l : Fin d → ℤ) (z : ℤ) (r : ℕ) : Rep (UGroup d) (SumLabel l z r) :=
  sumRep (fun s : Move l z r => rep (moved s) (admissible s))

theorem constituents_unitary (l : Fin d → ℤ) (z : ℤ) (r : ℕ) :
    IsUnitary (constituents l z r) := by sorry

theorem product_character_eq (l : Fin d → ℤ) (hl : Antitone l) (z : ℤ)
    (hz : z = 1 ∨ z = -1) (r : ℕ) (U : UGroup d) :
    (productRep (rep l hl) (wedgeRep d r z)).character U =
      (constituents l z r).character U := by sorry

theorem equivalent {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (ρ : Rep (UGroup d) I) (σ : Rep (UGroup d) J)
    (hρ : IsUnitary ρ) (hσ : IsUnitary σ)
    (h : ∀ U, ρ.character U = σ.character U) : Nonempty (ρ.Equiv σ) := by sorry

theorem det_equiv (l : Fin d → ℤ) (hl : Antitone l) (c : ℤ) :
    Nonempty ((rep (fun i => c + l i) (shifted_dominant l hl c)).Equiv
      (twist c (rep l hl))) := by sorry

theorem contra_to_dual {I : Type} [Fintype I] [DecidableEq I] (ρ : Rep (UGroup d) I) :
    Nonempty ((contra ρ).Equiv ρ.dual) := by sorry

theorem dual_equiv (l : Fin d → ℤ) (hl : Antitone l) :
    Nonempty ((rep (dualWeight l) (dualWeight_dominant l hl)).Equiv (rep l hl).dual) := by sorry

theorem exterior_pieri (l : Fin d → ℤ) (hl : Antitone l) (z : ℤ)
    (hz : z = 1 ∨ z = -1) (r : ℕ) :
    Nonempty ((productRep (rep l hl) (wedgeRep d r z)).Equiv (constituents l z r)) := by sorry

end FourierSchur.Pieri

end
end

-- Alphabet Restriction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem lengths_mono (s : Shape k) : Antitone (lengths s) := by sorry

theorem lengths_zero (s : Shape k) (i : ℕ) (h : height s ≤ i) : lengths s i = 0 := by sorry

theorem lengths_sum (s : Shape k) :
    ∑ i ∈ Finset.range (height s), lengths s i = k := by sorry

theorem Z_eq (s : Shape k) (hs : height s ≤ d) (v : Fin d → ℝ) :
    Z s v = Branching.schur (HighestWeight.shapeWeight s d) (fun i => (v i)^2) := by sorry

theorem Z_principal (s : Shape k) (hs : height s ≤ d) (ht : 1 < t) :
    Z s (principal t d) = RowCut.Z d (t⁻¹^2) (lengths s) := by sorry

def includeWord (e : Fin d → Fin c) (x : Word k d) : Word k c := e ∘ x

theorem include_injective {e : Fin d → Fin c} (he : StrictMono e) :
    Function.Injective (includeWord (k:=k) e) := by sorry

theorem generator_restrict {e : Fin d → Fin c} (he : StrictMono e) (t : ℝ) (u : ℕ)
    (f : Word k c → ℂ) :
    (family t k c u *ᵥ f) ∘ includeWord e =
      family t k d u *ᵥ (f ∘ includeWord e) := by sorry

theorem lift_restrict {e : Fin d → Fin c} (he : StrictMono e) (ht : 0 < t)
    (A : Blocks k) (f : Word k c → ℂ) :
    (lift k c t A *ᵥ f) ∘ includeWord e =
      lift k d t A *ᵥ (f ∘ includeWord e) := by sorry

theorem entry_restrict {e : Fin d → Fin c} (he : StrictMono e) (ht : 0 < t)
    (A : Blocks k) (x y : Word k d) :
    lift k c t A (includeWord e x) (includeWord e y) = lift k d t A x y := by sorry

variable {s : Shape k}

def column (t : ℝ) (v : Fin d → ℝ) (hs : height s ≤ d) (P Q : SYT s)
    (x y : Word k d) : ℂ :=
  W (realization k d) t v (x,y) ⟨⟨s,hs⟩,P,Q⟩

theorem column_apply (t : ℝ) (v : Fin d → ℝ) (hs : height s ≤ d) (P Q : SYT s)
    (x y : Word k d) :
    column t v hs P Q x y =
      (Real.sqrt (Z s v) : ℂ)⁻¹ *
      (lift k d t (unit P Q) x y * (∏ i, (v (y i) : ℂ))) := by sorry

theorem column_normalized (t : ℝ) (ht : 0 < t) (v : Fin d → ℝ) (hv : ∀ i, 0 < v i)
    (hs : height s ≤ d) (P Q : SYT s) :
    ∑ w : Word k d × Word k d, star (column t v hs P Q w.1 w.2) *
        column t v hs P Q w.1 w.2 = 1 := by sorry

def coefficient (s : Shape k) (v : Fin c → ℝ) (e : Fin d → Fin c) : ℝ :=
  Real.sqrt (Z s (v ∘ e)) / Real.sqrt (Z s v)

theorem coefficient_pos (hs : height s ≤ d) (hc : height s ≤ c)
    {v : Fin c → ℝ} (hv : ∀ i, 0 < v i) (e : Fin d → Fin c) :
    0 < coefficient s v e := by sorry

theorem coefficient_sq (hs : height s ≤ d) (hc : height s ≤ c)
    {v : Fin c → ℝ} (hv : ∀ i, 0 < v i) (e : Fin d → Fin c) :
    coefficient s v e ^ 2 = Z s (v ∘ e) / Z s v := by sorry

theorem column_restrict {e : Fin d → Fin c} (he : StrictMono e) (ht : 0 < t)
    {v : Fin c → ℝ} (hv : ∀ i, 0 < v i) (hs : height s ≤ d) (hc : height s ≤ c)
    (P Q : SYT s) (x y : Word k d) :
    column t v hc P Q (includeWord e x) (includeWord e y) =
      (coefficient s v e : ℂ) * column t (v ∘ e) hs P Q x y := by sorry

theorem projected_mass {e : Fin d → Fin c} (he : StrictMono e) (ht : 0 < t)
    {v : Fin c → ℝ} (hv : ∀ i, 0 < v i) (hs : height s ≤ d) (hc : height s ≤ c)
    (P Q : SYT s) :
    (∑ w : Word k d × Word k d, star (column t v hc P Q
      (includeWord e w.1) (includeWord e w.2)) * column t v hc P Q
      (includeWord e w.1) (includeWord e w.2)) = ((Z s (v ∘ e) / Z s v : ℝ) : ℂ) := by sorry

theorem cast_strict (h : d ≤ c) : StrictMono (Fin.castLE h) := by sorry

theorem principal_cast (h : d ≤ c) (t : ℝ) :
    principal t c ∘ Fin.castLE h = principal t d := by sorry

theorem principal_sq (hs : height s ≤ d) (h : d ≤ c) (ht : 1 < t) :
    coefficient s (principal t c) (Fin.castLE h) ^ 2 =
    RowCut.Z d (t⁻¹^2) (lengths s) / RowCut.Z c (t⁻¹^2) (lengths s) := by sorry

theorem principal_hook (hs : height s ≤ d) (h : d ≤ c) (ht : 1 < t) :
    coefficient s (principal t c) (Fin.castLE h) ^ 2 =
      RowCut.hook (t⁻¹^2) d (height s) (lengths s) /
      RowCut.hook (t⁻¹^2) c (height s) (lengths s) := by sorry

theorem principal_loss (hs : height s ≤ d) (h : d ≤ c) (ht : 1 < t) :
    1 - coefficient s (principal t c) (Fin.castLE h) ^ 2 ≤
        (k:ℝ) * (t⁻¹^2)^(d+1-height s) := by sorry

theorem principal_lower (hs : height s ≤ d) (h : d ≤ c) (ht : 1 < t) :
    (1 - (t⁻¹^2)^(d+1-height s))^k ≤ coefficient s (principal t c) (Fin.castLE h) ^ 2 := by sorry

end FourierSchur.AlphabetRestriction

end
end
