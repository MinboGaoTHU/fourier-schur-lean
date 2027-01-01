import Reference.Hecke.Prefix
import Reference.HarmonicAnalysis.HaarDesign
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Matrix.Spectrum
import Reference.RepresentationTheory.PieriRule
import Reference.HarmonicAnalysis.Oscillator
import Mathlib.Analysis.InnerProductSpace.PiL2
import Reference.HarmonicAnalysis.FockUnitaryFlow

-- Pieri Spectrum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
The two possible cross terms in the one-letter Pieri rule. The maps
diagonalizing the joint Casimir need only be injective intertwiners.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
open Finset
namespace FourierSchur.PieriSpectrum
open Tableaux HighestWeight Casimir PieriJoint

variable {k d : ℕ} {s : Shape k}

abbrev W (s : Shape k) (d : ℕ) := Fin d → Space s d

def block (z : ℤ) (v : W s d) (u : Fin d) :=
  if z = 1 then ∑ j, Casimir.unit s j u (v j) else ∑ j, Casimir.unit s u j (v j)

def total (z : ℤ) (v : W s d) := ∑ i : Fin d, ∑ j : Fin d, joint z i j (joint z j i v)

theorem first_entry (v : W s d) (i j u : Fin d) :
    joint 1 i j (joint 1 j i v) u =
      Casimir.unit s i j (Casimir.unit s j i (v u)) +
        (if u = j then Casimir.unit s i j (v i) else 0) +
        (if u = i then Casimir.unit s j i (v j) else 0) +
        (if u = i then v u else 0) := by sorry

theorem dual_entry (v : W s d) (i j u : Fin d) :
    joint (-1) i j (joint (-1) j i v) u =
      Casimir.unit s i j (Casimir.unit s j i (v u)) -
        (if u = i then Casimir.unit s i j (v j) else 0) -
        (if u = j then Casimir.unit s j i (v i) else 0) +
        (if u = j then v u else 0) := by sorry

theorem total_eq (hd : height s ≤ d) (z : ℤ) (hz : z = 1 ∨ z = -1) (v : W s d) :
    total z v = (Branching.casimirScalar (shapeIntegral s d) + d) • v +
      (2 * (z : ℂ)) • block z v := by sorry

abbrev Target (l : Fin d → ℤ) (z : ℤ) :=
  (a : Pieri.Move l z 1) → IntegralWeight.Label (Pieri.moved a) (Pieri.admissible a) → ℂ

def Coupling (s : Shape k) (d : ℕ) (z : ℤ) : Prop :=
  ∃ f : W s d ≃ₗ[ℂ] Target (shapeIntegral s d) z,
    ∀ i j v a, f (joint z i j v) a =
      CasimirTwist.unit (IntegralWeight.shape (Pieri.moved a) (Pieri.admissible a))
        (-LaurentCharacter.shift (Pieri.moved a)) i j (f v a)

theorem spectrum (hd : height s ≤ d) (z : ℤ) (hz : z = 1 ∨ z = -1)
    (hc : Coupling s d z) (v : W s d) (hv : v ≠ 0) (x : ℂ) (hx : block z v = x • v) :
    ∃ i : Fin d, x = if z = 1 then (shapeWeight s d i : ℂ) - i.val else
      (shapeWeight s d i : ℂ) + d - (i.val + 1 : ℂ) := by sorry

end FourierSchur.PieriSpectrum

end
end

-- Site Restriction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compatibility of the word width cut with local and collective actions. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SiteRestriction
open Tableaux SlotBlocks HighestWeight Collective WordCasimir SiteWidth
open scoped Classical Matrix

variable {k d w : ℕ}

def point (y : Word k d) (a : Fin k) : Fin d → ℂ := Pi.single (y a) 1

theorem probe_point (v : V k d) (y : Word k d) : probe (point y) v = vec k d v y := by sorry

theorem site_coeff (v : V k d) (a : Fin k) (i j : Fin d) (y : Word k d) :
    vec k d (site a i j v) y =
      if y a = i then vec k d v (Function.update y a j) else 0 := by sorry

variable (s : Finset (Fin k)) (v : V k d) (x : Outside s d)

theorem selected (z : Word s.card d) (a : Fin s.card) :
    (wordEquiv s).symm (x,z) (s.orderIsoOfFin rfl a).val = z a := by sorry

theorem selected_update (z : Word s.card d) (a : Fin s.card) (i : Fin d) :
    Function.update ((wordEquiv s).symm (x,z)) (s.orderIsoOfFin rfl a).val i =
      (wordEquiv s).symm (x,Function.update z a i) := by sorry

theorem site_subword (a : Fin s.card) (i j : Fin d) :
    subword s (site (s.orderIsoOfFin rfl a).val i j v) x = site a i j (subword s v x) := by sorry

theorem units_subword (i j : Fin d) :
    subword s (units s i j v) x = E s.card i j (subword s v x) := by sorry

variable {v}

theorem slot_width (hv : Width w v) (g : Perm k) :
    Width w ((vec k d).symm (slots g (vec k d v))) := by sorry

theorem collective_width (hv : Width w v) (i j : Fin d) : Width w (E k i j v) := by sorry

end FourierSchur.SiteRestriction

end
end

-- Pieri Norm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
The Hermitian forms in (F.3). The Pieri intertwiner gives the possible
eigenvalues. The spectral theorem uses the standard orthonormal basis
on the letter and Schur block, and requires no condition on the norm of
the intertwiner.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix ComplexConjugate
open Matrix Finset
namespace FourierSchur.PieriNorm
open Tableaux HighestWeight Casimir PieriSpectrum

variable {k d : ℕ} {s : Shape k}

abbrev Idx (s : Shape k) (d : ℕ) := Fin d × SSYT s d

theorem dagger (s : Shape k) (i j : Fin d) (G H : SSYT s d) :
    conj (D s d (Matrix.single i j 1) H G) = D s d (Matrix.single j i 1) G H := by sorry

def M (s : Shape k) (d : ℕ) (z : ℤ) : Matrix (Idx s d) (Idx s d) ℂ :=
  Matrix.of fun p q =>
    if z = 1 then D s d (Matrix.single q.1 p.1 1) p.2 q.2
    else D s d (Matrix.single p.1 q.1 1) p.2 q.2

theorem hermitian (s : Shape k) (d : ℕ) (z : ℤ) : (M s d z).IsHermitian := by sorry

theorem apply_M (z : ℤ) (v : Idx s d → ℂ) (i : Fin d) (G : SSYT s d) :
    (M s d z *ᵥ v) (i,G) = block z (Function.curry v) i G := by sorry

theorem eigenvalue (hd : height s ≤ d) (z : ℤ) (hz : z = 1 ∨ z = -1)
    (hc : Coupling s d z) (p : Idx s d) :
    ∃ i : Fin d, (hermitian s d z).eigenvalues p =
      if z = 1 then (shapeWeight s d i : ℝ) - i.val else
        (shapeWeight s d i : ℝ) + d - (i.val + 1 : ℝ) := by sorry

section Forms
variable {I : Type} [Fintype I] [DecidableEq I]

theorem isometry (U : unitary (Matrix I I ℂ)) (x y : I → ℂ) :
    Coset.ip (U.val *ᵥ x) (U.val *ᵥ y) = Coset.ip x y := by sorry

theorem forms {A : Matrix I I ℂ} (hA : A.IsHermitian) (v : I → ℂ) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ (Coset.ip v v).re = ∑ i, p i ∧
      (Coset.ip v (A *ᵥ v)).re = ∑ i, hA.eigenvalues i * p i ∧
      (Coset.ip (A *ᵥ v) (A *ᵥ v)).re = ∑ i, hA.eigenvalues i ^ 2 * p i := by sorry

end Forms

theorem norm_transpose (hd : height s ≤ d) {w : ℕ} (hw : width s ≤ w)
    (hc : Coupling s d 1) (v : Idx s d → ℂ) :
    (Coset.ip (M s d 1 *ᵥ v) (M s d 1 *ᵥ v)).re ≤
      (max ((d : ℝ) - 1) (w : ℝ))^2 * (Coset.ip v v).re := by sorry

theorem positive (hd : height s ≤ d) {w : ℕ} (hw : width s ≤ w)
    (hc : Coupling s d (-1)) (v : Idx s d → ℂ) :
    0 ≤ (Coset.ip v (M s d (-1) *ᵥ v)).re ∧
    (Coset.ip v (M s d (-1) *ᵥ v)).re ≤ ((d : ℝ) + w - 1) * (Coset.ip v v).re := by sorry

end FourierSchur.PieriNorm

end
end

-- Block Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Word width with arbitrary occupied parents. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.BlockWidth
open Tableaux SlotBlocks HighestWeight Collective WordCasimir SiteWidth SiteRestriction
open scoped Classical Matrix

variable {k d w : ℕ}
variable (s : Finset (Fin k)) (v : V k d) (x : Outside s d)

theorem outside (z : Word s.card d) (a : ↥(sᶜ : Finset (Fin k))) :
    (wordEquiv s).symm (x,z) a.val = x a := by sorry

theorem outside_update (z : Word s.card d) (a : ↥(sᶜ : Finset (Fin k))) (i : Fin d) :
    Function.update ((wordEquiv s).symm (x,z)) a.val i =
      (wordEquiv s).symm (Function.update x a i,z) := by sorry

theorem outside_site_subword (a : ↥(sᶜ : Finset (Fin k))) (i j : Fin d) :
    subword s (site a.val i j v) x =
      if x a = i then subword s v (Function.update x a j) else 0 := by sorry

def slice (s : Finset (Fin k)) (x : Outside s d) : V k d →ₗ[ℂ] V s.card d where
  toFun v := subword s v x
  map_add' u v := by
    apply (vec _ _).injective
    funext z
    rw [subword_apply,map_add,map_add,Pi.add_apply,Pi.add_apply,subword_apply,subword_apply]
  map_smul' c v := by
    apply (vec _ _).injective
    funext z
    rw [subword_apply,map_smul,RingHom.id_apply,map_smul,Pi.smul_apply,Pi.smul_apply,subword_apply]

def Bound (s : Finset (Fin k)) (w : ℕ) (v : V k d) : Prop :=
  ∀ x, Width w (subword s v x)

theorem width_zero : Width w (0 : V k d) := by sorry

theorem width_mono {u : V k d} {w' : ℕ} (h : Width w u) (h' : w ≤ w') : Width w' u := by sorry

theorem width_sum {I : Type*} (A : Finset I) (p : I → ℂ) (u : I → V k d)
    (h : ∀ a ∈ A, Width w (u a)) : Width w (∑ a ∈ A, p a • u a) := by sorry

variable {s v}

theorem outside_width (hv : Bound s w v) {a : Fin k} (ha : a ∉ s) (i j : Fin d) :
    Bound s w (site a i j v) := by sorry

theorem block_site_width (hv : Bound s w v) (a : Fin k) (i j : Fin d) :
    Bound s (w+1) (site a i j v) := by sorry

theorem block_masked_width (hv : Bound s w v) (p : Fin k → ℂ) (i j : Fin d) :
    Bound s (w+1) ((∑ a, p a • site a i j) v) := by sorry

theorem block_collective_width (hv : Bound s w v) (i j : Fin d) :
    Bound s w (units s i j v) := by sorry

theorem disjoint_collective_width (hv : Bound s w v) {t : Finset (Fin k)}
    (hst : Disjoint s t) (i j : Fin d) : Bound s w (units t i j v) := by sorry

theorem count_in (s : Finset (Fin k)) (y : Word k d) (i : Fin d) :
    count (wordEquiv s y).2 i = ∑ a ∈ s, if y a = i then (1 : ℕ) else 0 := by sorry

theorem count_partition (s : Finset (Fin k)) (y : Word k d) (i : Fin d) :
    count (wordEquiv s y).2 i + count (wordEquiv sᶜ y).2 i = count y i := by sorry

theorem tensor_slice (s : Finset (Fin k)) (v : V k d) (U : Mat d) (y : Word k d) :
    tensor k U (vec k d v) y = ∑ z : Outside s d,
      (∏ b : ↥(sᶜ : Finset (Fin k)), U (y b.val) (z b)) *
        tensor s.card U (vec s.card d (subword s v z)) (wordEquiv s y).2 := by sorry

theorem slice_zero (hv : Bound s w v) (U : unitary (Mat d)) (y : Word k d) (i : Fin d)
    (hy : w < count (wordEquiv s y).2 i) : tensor k U.val (vec k d v) y = 0 := by sorry

/-- Complementary words of widths a and b have joint width at most a+b,
without a product-state hypothesis. -/
theorem combined_width {a b : ℕ} (hs : Bound s a v) (ht : Bound sᶜ b v) :
    Width (a+b) v := by sorry

end FourierSchur.BlockWidth

end
end

-- Pieri Derivative
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Derived one-letter Pieri coupling

Differentiate the polynomial intertwiner at the identity.  This yields a
single simultaneous change of basis for all Lie algebra matrix units,
including the negative-transpose action on a dual external letter.
-/
set_option autoImplicit false
open scoped Classical Matrix
open Matrix
noncomputable section
namespace FourierSchur.PieriDerivative
open Tableaux Casimir HighestWeight Pieri IntegralWeight LaurentCharacter PieriLetter
open PieriExtension PieriJoint

variable {k d m : ℕ} {s : Shape k} {t : Shape m}

def insertLetter (i j : Fin d) (v : Fin d → Space s d) (u : Fin d) :=
  if u = i then v j else 0

theorem mix_curve (i j : Fin d) (v : Fin d → Space s d) (x : ℂ) :
    mix (curve (Matrix.single i j 1) x) v = v + x • insertLetter i j v := by sorry

def tangent (i j : Fin d) (v : Fin d → Space s d) (u : Fin d) :=
  Casimir.unit s i j (v u)

def plus (z : ℤ) (i j : Fin d) (v : Fin d → Space s d) :=
  if z = 1 then insertLetter i j v else 0

def minus (z : ℤ) (i j : Fin d) (v : Fin d → Space s d) :=
  if z = 1 then 0 else insertLetter j i v

theorem joint_eq (z : ℤ) (i j : Fin d) (v : Fin d → Space s d) :
    joint z i j v = tangent i j v + plus z i j v - minus z i j v := by sorry

theorem domain_curve (z : ℤ) (i j : Fin d) (v : Fin d → Space s d) (x : ℂ) :
    domain z (curve (Matrix.single i j 1) x) v =
      rotate (curve (Matrix.single i j 1) x) v +
        x • rotate (curve (Matrix.single i j 1) x) (plus z i j v) := by sorry

theorem codomain_curve (z : ℤ) (i j : Fin d) (v : Fin d → Space s d) (x : ℂ) :
    codomain z (curve (Matrix.single i j 1) x) v = v + x • minus z i j v := by sorry

theorem variation {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f g : ℂ → V} {a b : V} (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) :
    HasDerivAt (fun x => f x + x • g x) (a + g 0) 0 := by sorry

theorem rotate_deriv (i j : Fin d) (v : Fin d → Space s d) :
    HasDerivAt (fun x => rotate (curve (Matrix.single i j 1) x) v) (tangent i j v) 0 := by sorry

theorem domain_deriv (z : ℤ) (i j : Fin d) (v : Fin d → Space s d) :
    HasDerivAt (fun x => domain z (curve (Matrix.single i j 1) x) v)
      (tangent i j v + plus z i j v) 0 := by sorry

theorem codomain_deriv (z : ℤ) (i j : Fin d) (v : Fin d → Space s d)
    (F : (Fin d → Space s d) →ₗ[ℂ] Space t d) :
    HasDerivAt (fun x => monoidRep t d (curve (Matrix.single i j 1) x)
        (F (codomain z (curve (Matrix.single i j 1) x) v)))
      (Casimir.unit t i j (F v) + F (minus z i j v)) 0 := by sorry

theorem derivative (z : ℤ) (n : ℕ) (F : (Fin d → Space s d) →ₗ[ℂ] Space t d)
    (hf : ∀ (U : UGroup d) v, F (mix (if z = 1 then U.val else U.valᴴᵀ) (rotate U.val v)) =
      U.val.det ^ (-(n : ℤ)) • monoidRep t d U.val (F v))
    (i j : Fin d) (v : Fin d → Space s d) :
    F (joint z i j v) = CasimirTwist.unit t (-(n : ℤ)) i j (F v) := by sorry

theorem coupling (s : Shape k) (hd : height s ≤ d) (z : ℤ) (hz : z = 1 ∨ z = -1) :
    ∃ f : (Fin d → Space s d) ≃ₗ[ℂ] ((a : Move (shapeIntegral s d) z 1) →
      Label (moved a) (admissible a) → ℂ),
      ∀ i j v a, f (joint z i j v) a =
        CasimirTwist.unit (shape (moved a) (admissible a)) (-shift (moved a)) i j (f v a) := by sorry

end FourierSchur.PieriDerivative

end
end

-- Word Norm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Collective matrix inequalities on occupied words with the width promise. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix ComplexConjugate
open Matrix Finset
namespace FourierSchur.WordNorm
open Tableaux WordCasimir PieriNorm PieriSpectrum

variable {k d : ℕ} {s : Shape k}

abbrev X (k d : ℕ) := Fin d → V k d

def op (z : ℤ) (v : X k d) (i : Fin d) : V k d :=
  if z = 1 then ∑ j, E k j i (v j) else ∑ j, E k i j (v j)

def inner (v w : X k d) : ℂ := ∑ i, Coset.ip (vec k d (v i)) (vec k d (w i))

def packed (P : SYT s) (v : X k d) (x : Idx s d) : ℂ :=
  component d P (vec k d (v x.1)) x.2

def Width (v : X k d) (w : ℕ) : Prop :=
  ∀ i (l : SchurLabel k d), w < width l.1 → Canonical.transform (vec k d (v i)) l = 0

theorem packed_op (P : SYT s) (z : ℤ) (v : X k d) :
    packed P (op z v) = M s d z *ᵥ packed P v := by sorry

theorem packed_zero (P : SYT s) {w : ℕ} {v : X k d} (hv : Width v w)
    (h : w < width s) : packed P v = 0 := by sorry

theorem parseval_full (v w : X k d) :
    inner v w = ∑ a : Shape k, ∑ P : SYT a, Coset.ip (packed P v) (packed P w) := by sorry

theorem parseval (v w : X k d) :
    (inner v w).re =
      ∑ a : Shape k, ∑ P : SYT a, (Coset.ip (packed P v) (packed P w)).re := by sorry

theorem self_adjoint (z : ℤ) (v w : X k d) :
    inner (op z v) w = inner v (op z w) := by sorry

theorem width_preserved (z : ℤ) {v : X k d} {w : ℕ} (hw : Width v w) : Width (op z v) w := by sorry

def Both (k d : ℕ) : Prop :=
  ∀ s : Shape k, height s ≤ d → Coupling s d 1 ∧ Coupling s d (-1)

theorem norm_transpose (hc : Both k d) (v : X k d) (w : ℕ) (hv : Width v w) :
    (inner (op 1 v) (op 1 v)).re ≤
      (max ((d : ℝ) - 1) (w : ℝ)) ^ 2 * (inner v v).re := by sorry

theorem positive (hc : Both k d) (v : X k d) (w : ℕ) (hv : Width v w) :
    0 ≤ (inner v (op (-1) v)).re ∧
      (inner v (op (-1) v)).re ≤ ((d : ℝ) + w - 1) * (inner v v).re := by sorry

end FourierSchur.WordNorm

end
end

-- Collective Norm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
Lemma F.5. Eᵀ uses op 1 and E uses op (−1), where the sign records the
defining or dual letter in the derivation of the spectrum. The letters of
the word representation are all occupied.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
namespace FourierSchur.CollectiveNorm
open Tableaux WordCasimir WordNorm

variable {k d : ℕ}

theorem both (k d : ℕ) : Both k d := by sorry

def length (v : X k d) : ℝ := Real.sqrt (WordNorm.inner v v).re

theorem norm_transpose (v : X k d) (w : ℕ) (hv : Width v w) :
    length (op 1 v) ≤ max ((d : ℝ) - 1) (w : ℝ) * length v := by sorry

def WordWidth (v : V k d) (w : ℕ) : Prop :=
  ∀ l : SchurLabel k d, w < width l.1 → Canonical.transform (vec k d v) l = 0

theorem trace_preserves_width {v : V k d} {w : ℕ} (h : WordWidth v w) :
    WordWidth (trSq k d v) w := by sorry

theorem trace_self_adjoint (v u : V k d) :
    Coset.ip (vec k d (trSq k d v)) (vec k d u) =
    Coset.ip (vec k d v) (vec k d (trSq k d u)) := by sorry

/-- All three estimates of (F.3), with no spectral or decomposition premises. -/
theorem lemma_F_5 (k d w : ℕ) :
    (∀ v : X k d, Width v w →
      length (op 1 v) ≤ max ((d : ℝ) - 1) (w : ℝ) * length v) ∧
    (∀ v : X k d, Width v w →
      0 ≤ (WordNorm.inner v (op (-1) v)).re ∧
      (WordNorm.inner v (op (-1) v)).re ≤ ((d : ℝ) + w - 1) * (WordNorm.inner v v).re) ∧
    (∀ v : V k d,
      (∀ l : SchurLabel k d, w < width l.1 → Canonical.transform (vec k d v) l = 0) →
      (Coset.ip (vec k d v) (vec k d (trSq k d v))).re ≤
        ((d : ℝ) + w) * k * (Coset.ip (vec k d v) (vec k d v)).re) := by sorry

open scoped Matrix
open Finset PieriNorm

theorem direct_block {s : Shape k} (hd : height s ≤ d) {w : ℕ} (hw : width s ≤ w)
    (v : Idx s d → ℂ) :
    (Coset.ip (M s d (-1) *ᵥ v) (M s d (-1) *ᵥ v)).re ≤
      ((d : ℝ) + w)^2 * (Coset.ip v v).re := by sorry

theorem norm_direct_sq (v : X k d) (w : ℕ) (hv : Width v w) :
    (WordNorm.inner (op (-1) v) (op (-1) v)).re ≤
      ((d : ℝ) + w)^2 * (WordNorm.inner v v).re := by sorry

theorem norm_direct (v : X k d) (w : ℕ) (hv : Width v w) :
    length (op (-1) v) ≤ ((d : ℝ) + w) * length v := by sorry

end FourierSchur.CollectiveNorm

end
end

-- Site Norm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The three collective matrix bounds for an arbitrary subset of the occupied sites. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.SiteNorm
open Tableaux WordCasimir WordNorm SiteRestriction Finset
open SiteWidth (Outside subword subword_apply wordEquiv)
open CollectiveNorm (length)

variable {k d w : ℕ}

def op (s : Finset (Fin k)) (z : ℤ) (v : X k d) (i : Fin d) : V k d :=
  if z = 1 then ∑ j, Collective.units s j i (v j) else ∑ j, Collective.units s i j (v j)

def slice (s : Finset (Fin k)) (v : X k d) (x : Outside s d) : X s.card d :=
  fun i => subword s (v i) x

theorem subword_sum {I : Type} [Fintype I] (s : Finset (Fin k)) (v : I → V k d)
    (x : Outside s d) :
    subword s (∑ i, v i) x = ∑ i, subword s (v i) x := by sorry

theorem action (s : Finset (Fin k)) (z : ℤ) (v : X k d) (x : Outside s d) :
    slice s (op s z v) x = WordNorm.op z (slice s v x) := by sorry

theorem slice_width (s : Finset (Fin k)) {v : X k d} (hv : Width v w) (x : Outside s d) :
    Width (slice s v x) w := by sorry

theorem subword_inner (s : Finset (Fin k)) (v u : V k d) :
    Coset.ip (vec k d v) (vec k d u) =
      ∑ x : Outside s d, Coset.ip (vec _ _ (subword s v x)) (vec _ _ (subword s u x)) := by sorry

theorem slice_inner (s : Finset (Fin k)) (v u : X k d) :
    (WordNorm.inner v u).re =
      ∑ x : Outside s d, (WordNorm.inner (slice s v x) (slice s u x)).re := by sorry

theorem local_width (s : Finset (Fin k)) {v : X k d}
    (hv : ∀ i, BlockWidth.Bound s w (v i)) (x : Outside s d) : Width (slice s v x) w := by sorry

theorem local_direct_sq (s : Finset (Fin k)) (v : X k d) (w : ℕ) (hv : ∀ i, BlockWidth.Bound s w (v i)) :
    (WordNorm.inner (op s (-1) v) (op s (-1) v)).re ≤
      ((d : ℝ) + w)^2 * (WordNorm.inner v v).re := by sorry

theorem local_direct (s : Finset (Fin k)) (v : X k d) (w : ℕ) (hv : ∀ i, BlockWidth.Bound s w (v i)) :
    length (op s (-1) v) ≤ ((d : ℝ) + w) * length v := by sorry

theorem local_transpose_sq (s : Finset (Fin k)) (v : X k d) (w : ℕ) (hv : ∀ i, BlockWidth.Bound s w (v i)) :
    (WordNorm.inner (op s 1 v) (op s 1 v)).re ≤
      (max ((d : ℝ) - 1) (w : ℝ))^2 * (WordNorm.inner v v).re := by sorry

theorem local_transpose (s : Finset (Fin k)) (v : X k d) (w : ℕ) (hv : ∀ i, BlockWidth.Bound s w (v i)) :
    length (op s 1 v) ≤ max ((d : ℝ) - 1) (w : ℝ) * length v := by sorry

theorem norm_direct_sq (s : Finset (Fin k)) (v : X k d) (w : ℕ) (hv : Width v w) :
    (WordNorm.inner (op s (-1) v) (op s (-1) v)).re ≤
      ((d : ℝ) + w)^2 * (WordNorm.inner v v).re := by sorry

theorem norm_direct (s : Finset (Fin k)) (v : X k d) (w : ℕ) (hv : Width v w) :
    length (op s (-1) v) ≤ ((d : ℝ) + w) * length v := by sorry

theorem norm_transpose_sq (s : Finset (Fin k)) (v : X k d) (w : ℕ) (hv : Width v w) :
    (WordNorm.inner (op s 1 v) (op s 1 v)).re ≤
      (max ((d : ℝ) - 1) (w : ℝ))^2 * (WordNorm.inner v v).re := by sorry

theorem norm_transpose (s : Finset (Fin k)) (v : X k d) (w : ℕ) (hv : Width v w) :
    length (op s 1 v) ≤ max ((d : ℝ) - 1) (w : ℝ) * length v := by sorry

theorem positive (s : Finset (Fin k)) (v : X k d) (w : ℕ) (hv : Width v w) :
    0 ≤ (WordNorm.inner v (op s (-1) v)).re ∧
      (WordNorm.inner v (op s (-1) v)).re ≤ ((d : ℝ) + w - 1) * (WordNorm.inner v v).re := by sorry

def traceSq (s : Finset (Fin k)) (d : ℕ) : Module.End ℂ (V k d) :=
  ∑ i : Fin d, ∑ j : Fin d, Collective.units s i j * Collective.units s j i

theorem trace_action (s : Finset (Fin k)) (v : V k d) (x : Outside s d) :
    subword s (traceSq s d v) x = trSq s.card d (subword s v x) := by sorry

theorem trace_bound (s : Finset (Fin k)) (v : V k d) (w : ℕ) (hv : SiteWidth.Width w v) :
    (Coset.ip (vec k d v) (vec k d (traceSq s d v))).re ≤
      ((d : ℝ) + w) * s.card * (Coset.ip (vec k d v) (vec k d v)).re := by sorry

end FourierSchur.SiteNorm

end
end

-- Transport Words
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Concrete occupied word model for transport. Each site is either
defining or dual. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TransportWords
open Tableaux WordCasimir WordNorm Collective TransportBracket TransportNorm
open scoped ComplexConjugate Classical
variable {k d : ℕ}

def wordMap (k d : ℕ) : V k d →ₗ[ℂ] EuclideanSpace ℂ (Word k d) where
  toFun v := WithLp.toLp 2 (vec k d v)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def blockMap (k d : ℕ) : X k d →ₗ[ℂ] EuclideanSpace ℂ (Fin d × Word k d) where
  toFun v := WithLp.toLp 2 fun x => vec k d (v x.1) x.2
  map_add' v w := by ext x; simp
  map_smul' a v := by ext x; simp

def word (k d : ℕ) : Seminorm ℂ (V k d) := (normSeminorm ℂ _).comp (wordMap k d)

def block (k d : ℕ) : Seminorm ℂ (X k d) := (normSeminorm ℂ _).comp (blockMap k d)

theorem word_sq (v : V k d) :
    word k d v ^ 2 = ∑ x, ‖vec k d v x‖ ^ 2 := by sorry

theorem block_sq (v : X k d) :
    block k d v ^ 2 = ∑ i, word k d (v i) ^ 2 := by sorry

theorem block_eq (v : X k d) : block k d v = CollectiveNorm.length v := by sorry

theorem coordinates (k d : ℕ) : Coordinates (block k d) (word k d) := by sorry

theorem phase_bound (a : Fin d → ℂ) (ha : Small a) (v : X k d) :
    block k d (phase a v) ≤ block k d v := by sorry

def filtration (k d w n : ℕ) : Submodule ℂ (V k d) where
  carrier := {v | SiteWidth.Width (w+n) v}
  zero_mem' := by
    intro l _
    change SlotBlocks.S k d (vec k d 0) l = 0
    simp
  add_mem' := by
    intro u v hu hv l h
    change SlotBlocks.S k d (vec k d (u+v)) l = 0
    rw [map_add,map_add,Pi.add_apply]
    exact (congrArg₂ (· + ·) (hu l h) (hv l h)).trans (add_zero _)
  smul_mem' := by
    intro a u hu l h
    change SlotBlocks.S k d (vec k d (a • u)) l = 0
    rw [map_smul,map_smul,Pi.smul_apply]
    exact (congrArg (a • ·) (hu l h)).trans (smul_zero _)

def letters (b : Fin k → Bool) (a : Fin k) (i j : Fin d) : Op (V k d) :=
  if b a then -site a j i else site a i j

theorem opposite_left {R : Type} [Ring R] {x y : R} (h : Commute x y) : Commute (-x) y := by sorry

theorem opposite_right {R : Type} [Ring R] {x y : R} (h : Commute x y) : Commute x (-y) := by sorry

theorem laws (d : ℕ) (b : Fin k → Bool) : Laws (letters (d := d) b) := by sorry

theorem grows (b : Fin k → Bool) (p : Fin k → ℂ) (δ : ℂ) (w n : ℕ) (v : X k d)
    (hv : InWidth (filtration k d w) n v) :
    InWidth (filtration k d w) (n+1) (act (factor (letters b) δ p) v) := by sorry

end FourierSchur.TransportWords

end
end

-- Haar Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Two occupied words with the width promise
The joint subspace includes entangled states, described by all one-word slices.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPair

open Tableaux WordCasimir Collective Finset
open TransportWords (filtration)
variable {d k l w : ℕ}

abbrev Joint (k l d : ℕ) := EuclideanSpace ℂ (Word k d × Word l d)

def first (y : Word l d) : Joint k l d →ₗ[ℂ] V k d where
  toFun v := (vec k d).symm (fun x => v (x,y))
  map_add' u v := map_add (vec k d).symm (fun x => u (x,y)) (fun x => v (x,y))
  map_smul' c v := map_smul (vec k d).symm c (fun x => v (x,y))

def second (x : Word k d) : Joint k l d →ₗ[ℂ] V l d where
  toFun v := (vec l d).symm (fun y => v (x,y))
  map_add' u v := map_add (vec l d).symm (fun y => u (x,y)) (fun y => v (x,y))
  map_smul' c v := map_smul (vec l d).symm c (fun y => v (x,y))

theorem read_first (v : Joint k l d) (y : Word l d) :
    vec k d (first y v) = (fun x => v (x,y)) := by sorry

theorem read_second (v : Joint k l d) (x : Word k d) :
    vec l d (second x v) = (fun y => v (x,y)) := by sorry

def space (k l d w : ℕ) : Submodule ℂ (Joint k l d) where
  carrier := {v | (∀ y, first y v ∈ filtration k d w 0) ∧
    (∀ x, second x v ∈ filtration l d w 0)}
  zero_mem' := by
    constructor <;> intro i <;> rw [map_zero] <;> exact Submodule.zero_mem _
  add_mem' := by
    rintro u v ⟨h,g⟩ ⟨h',g'⟩
    constructor
    · intro y; rw [map_add]; exact Submodule.add_mem _ (h y) (h' y)
    · intro x; rw [map_add]; exact Submodule.add_mem _ (g x) (g' x)
  smul_mem' := by
    rintro c u ⟨h,g⟩
    constructor
    · intro y; rw [map_smul]; exact Submodule.smul_mem _ c (h y)
    · intro x; rw [map_smul]; exact Submodule.smul_mem _ c (g x)

theorem preserve (i j : Fin d) {v : V k d} (hv : v ∈ filtration k d w 0) :
    E k i j v ∈ filtration k d w 0 := by sorry

def entry (i j : Fin d) (x z : Word k d) := vec k d (E k i j (ket z)) x

theorem via_entry (i j : Fin d) (v : V k d) (x : Word k d) :
    vec k d (E k i j v) x = ∑ z, entry i j x z * vec k d v z := by sorry

def left (i j : Fin d) : Module.End ℂ (Joint k l d) where
  toFun v := WithLp.toLp 2 (fun p => vec k d (E k i j (first p.2 v)) p.1)
  map_add' u v := by ext p; simp
  map_smul' c v := by ext p; simp

def right (i j : Fin d) : Module.End ℂ (Joint k l d) where
  toFun v := WithLp.toLp 2 (fun p => vec l d (E l i j (second p.1 v)) p.2)
  map_add' u v := by ext p; simp
  map_smul' c v := by ext p; simp

theorem first_left (i j : Fin d) (v : Joint k l d) (y : Word l d) :
    first y (left i j v) = E k i j (first y v) := by sorry

theorem second_right (i j : Fin d) (v : Joint k l d) (x : Word k d) :
    second x (right i j v) = E l i j (second x v) := by sorry

theorem second_left (i j : Fin d) (v : Joint k l d) (x : Word k d) :
    second x (left i j v) = ∑ z, entry i j x z • second z v := by sorry

theorem first_right (i j : Fin d) (v : Joint k l d) (y : Word l d) :
    first y (right i j v) = ∑ z, entry i j y z • first z v := by sorry

theorem left_closed (i j : Fin d) {v : Joint k l d} (hv : v ∈ space k l d w) :
    left i j v ∈ space k l d w := by sorry

theorem right_closed (i j : Fin d) {v : Joint k l d} (hv : v ∈ space k l d w) :
    right i j v ∈ space k l d w := by sorry

theorem commute (i j p q : Fin d) (v : Joint k l d) :
    left i j (right p q v) = right p q (left i j v) := by sorry

abbrev Space (k l d w : ℕ) := ↥(space k l d w)

def leftOp (i j : Fin d) : Space k l d w →L[ℂ] Space k l d w :=
  ((left i j).restrict (p := space k l d w) fun _ h => left_closed i j h).toContinuousLinearMap

def rightOp (i j : Fin d) : Space k l d w →L[ℂ] Space k l d w :=
  ((right i j).restrict (p := space k l d w) fun _ h => right_closed i j h).toContinuousLinearMap

theorem independent : Independent (leftOp (d:=d) (k:=k) (l:=l) (w:=w)) rightOp := by sorry

end FourierSchur.HaarPair

end
end

-- Transport Blocks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Local alphabet rectangles. A parent can be split into a defining and
a dual part. Two parents therefore require at most four disjoint parts. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TransportBlocks
open WordCasimir WordNorm Collective TransportBracket TransportNorm TransportWords BlockWidth
open scoped Classical
variable {k d w : ℕ} {A : Type}

def localSpace (s : Finset (Fin k)) (d w : ℕ) : Submodule ℂ (V k d) where
  carrier := {v | Bound s w v}
  zero_mem' := by
    intro x
    change SiteWidth.Width w (slice s x (0 : V k d))
    rw [map_zero]
    exact width_zero
  add_mem' := by
    intro u v hu hv x
    change SiteWidth.Width w (slice s x (u+v))
    rw [map_add]
    exact (filtration s.card d w 0).add_mem (hu x) (hv x)
  smul_mem' := by
    intro a u hu x
    change SiteWidth.Width w (slice s x (a • u))
    rw [map_smul]
    exact (filtration s.card d w 0).smul_mem _ (hu x)

def familySpace (T : A → Finset (Fin k)) (d w : ℕ) : Submodule ℂ (V k d) :=
  ⨅ a, localSpace (T a) d w

theorem mem_family {T : A → Finset (Fin k)} {v : V k d} :
    v ∈ familySpace T d w ↔ ∀ a, Bound (T a) w v := by sorry

def unit (s : Finset (Fin k)) (b : Bool) (i j : Fin d) : Op (V k d) :=
  if b then -units s j i else units s i j

def parts (T : A → Finset (Fin k)) (b : A → Bool) (a : A) (i j : Fin d) :=
  unit (T a) (b a) i j

def Separate (T : A → Finset (Fin k)) : Prop :=
  ∀ a c, a ≠ c → Disjoint (T a) (T c)

theorem independent {s t : Finset (Fin k)} (hst : Disjoint s t) (i j u v : Fin d) :
    Commute (units s i j) (units t u v) := by sorry

theorem laws (d : ℕ) {T : A → Finset (Fin k)} (hT : Separate T) (b : A → Bool) :
    Laws (parts (d := d) T b) := by sorry

variable {T : A → Finset (Fin k)} {b : A → Bool}

theorem preserve (hT : Separate T) {v : V k d} (hv : v ∈ familySpace T d w)
    (a : A) (i j : Fin d) : parts T b a i j v ∈ familySpace T d w := by sorry

theorem local_bound (s : Finset (Fin k)) (b : Bool) {v : X k d}
    (hv : ∀ i, Bound s w (v i)) :
    block k d (fun i => ∑ j, unit s b j i (v j)) ≤ ((d : ℝ)+w) * block k d v := by sorry

variable [Fintype A]

theorem factor_sum (T : A → Finset (Fin k)) (b : A → Bool) (p : A → ℂ)
    (δ : ℂ) (v : X k d) :
    act (factor (parts T b) δ p) v =
      δ • ∑ a, p a • (fun i => ∑ j, unit (T a) (b a) j i (v j)) := by sorry

theorem preserve_factor (hT : Separate T) (p : A → ℂ)
    (δ : ℂ) {v : X k d} (hv : ∀ i, v i ∈ familySpace T d w) (i : Fin d) :
    act (factor (parts T b) δ p) v i ∈ familySpace T d w := by sorry

theorem norm_factor (P : Finset A) (hP : P.card ≤ 4) (hT : ∀ a ∉ P, T a = ∅)
    {p : A → ℂ} (hp : Signed p) (δ : ℂ) {v : X k d}
    (hv : ∀ i, v i ∈ familySpace T d w) :
    block k d (act (factor (parts T b) δ p) v) ≤
      ‖δ‖ * (4 * ((d : ℝ)+w)) * block k d v := by sorry

theorem controls (b : A → Bool) (hT : Separate T) (P : Finset A) (hP : P.card ≤ 4)
    (hs : ∀ a ∉ P, T a = ∅) (δ : ℂ) (d w K : ℕ) :
    Controls (parts T b) δ (fun _ => familySpace T d w) (block k d)
      (‖δ‖ * (4 * ((d : ℝ) + w))) K := by sorry

end FourierSchur.TransportBlocks

end
end

-- Transport Adjoint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Adjoint identities on the physical word space, Lemma F.6

The adjoint relation is stated in coordinates, so no star structure on
a type of algebraic endomorphisms has to be chosen.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TransportAdjoint
open WordCasimir Collective TransportBracket TransportWords TransportBlocks Finset
open Tableaux (Word)
open scoped ComplexConjugate Classical

variable {k d : ℕ} {A J : Type}

def form (v u : V k d) := Coset.ip (vec k d v) (vec k d u)

def Adj (X Y : Module.End ℂ (V k d)) : Prop :=
  ∀ v u, form (X v) u = form v (Y u)

theorem form_add_left (v u t : V k d) : form (v + u) t = form v t + form u t := by sorry

theorem form_add_right (v u t : V k d) : form t (v + u) = form t v + form t u := by sorry

theorem form_smul_left (z : ℂ) (v u : V k d) : form (z • v) u = star z * form v u := by sorry

theorem form_smul_right (z : ℂ) (v u : V k d) : form v (z • u) = z * form v u := by sorry

theorem form_ket_left (x : Word k d) (u : V k d) : form (ket x) u = vec k d u x := by sorry

theorem form_ket_right (x : Word k d) (u : V k d) : form u (ket x) = conj (vec k d u x) := by sorry

theorem adj_of_ket (X Y : Module.End ℂ (V k d))
    (h : ∀ x y, conj (vec k d (X (ket x)) y) = vec k d (Y (ket y)) x) : Adj X Y := by sorry

theorem site_adj (s : Fin k) (i j : Fin d) : Adj (site s i j) (site s j i) := by sorry

variable {X Y U W : Module.End ℂ (V k d)}

theorem Adj.neg (h : Adj X Y) : Adj (-X) (-Y) := by sorry

theorem Adj.scale (h : Adj X Y) (z : ℂ) : Adj (z • X) (star z • Y) := by sorry

theorem Adj.mul (h : Adj X Y) (g : Adj U W) : Adj (X * U) (W * Y) := by sorry

theorem adj_sum (s : Finset J) {P Q : J → Module.End ℂ (V k d)}
    (h : ∀ j ∈ s, Adj (P j) (Q j)) : Adj (∑ j ∈ s, P j) (∑ j ∈ s, Q j) := by sorry

theorem letters_adj (b : Fin k → Bool) (s : Fin k) (i j : Fin d) :
    Adj (letters b s i j) (letters b s j i) := by sorry

theorem units_adj (s : Finset (Fin k)) (i j : Fin d) :
    Adj (units s i j) (units s j i) := by sorry

theorem parts_adj (T : A → Finset (Fin k)) (b : A → Bool) (s : A) (i j : Fin d) :
    Adj (parts T b s i j) (parts T b s j i) := by sorry

variable [Fintype A] {E : A → Fin d → Fin d → Module.End ℂ (V k d)}

theorem mask_adj (he : ∀ s i j, Adj (E s i j) (E s j i)) {p : A → ℂ}
    (hp : Signed p) (i j : Fin d) : Adj (mask E univ p i j) (mask E univ p j i) := by sorry

theorem ham_adj (he : ∀ s i j, Adj (E s i j) (E s j i))
    (hi : ∀ s t, s ≠ t → Independent (E s) (E t)) {δ : ℂ} (hδ : star δ = δ)
    {p q : A → ℂ} (hp : Signed p) (hq : Signed q) (hd : ∀ s, p s * q s = 0)
    (a : Fin d → ℂ) :
    Adj (ham E δ p q a (star a)) (ham E δ p q a (star a)) := by sorry

theorem parts_hermitian {T : A → Finset (Fin k)} (ht : Separate T) (b : A → Bool)
    {δ : ℂ} (hδ : star δ = δ) {p q : A → ℂ} (hp : Signed p) (hq : Signed q)
    (hd : ∀ s, p s * q s = 0) (a : Fin d → ℂ) :
    Adj (ham (parts T b) δ p q a (star a)) (ham (parts T b) δ p q a (star a)) := by sorry

theorem letters_hermitian (b : Fin k → Bool) {δ : ℂ} (hδ : star δ = δ)
    {p q : Fin k → ℂ} (hp : Signed p) (hq : Signed q) (hd : ∀ s, p s * q s = 0)
    (a : Fin d → ℂ) :
    Adj (ham (letters b) δ p q a (star a)) (ham (letters b) δ p q a (star a)) := by sorry

theorem hermitian_sum [Fintype J] {P : J → Module.End ℂ (V k d)} (h : ∀ j, Adj (P j) (P j)) :
    Adj (∑ j, P j) (∑ j, P j) := by sorry

theorem skew (h : Adj X X) : Adj (Complex.I • X) (-(Complex.I • X)) := by sorry

end FourierSchur.TransportAdjoint

end
end

-- Haar Sector
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Restriction of the collective entries to a promised word sector
The finite spectator coordinate includes any other words.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Haar
open FourierSchur.Collective FourierSchur.HaarTrace FourierSchur.WordCasimir Finset
open scoped Matrix ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {k d n w : ℕ}

def ip (x y : V k d) := Coset.ip (vec k d x) (vec k d y)

theorem site_ip (a : Fin k) (i j : Fin d) (x y : V k d) :
    ip x (site a i j y) = ip (site a j i x) y := by sorry

theorem E_ip (i j : Fin d) (x y : V k d) :
    ip x (E k i j y) = ip (E k j i x) y := by sorry

/-- An isometric coordinate map into finitely many copies of a width-bounded
word representation, intertwining all collective matrix units. -/
structure Sector (k d n w : ℕ) (A : Fin d → Fin d → Op H) where
  embed : Fin n → H →ₗ[ℂ] V k d
  inner_eq : ∀ x y, inner ℂ x y = ∑ p, ip (embed p x) (embed p y)
  support : ∀ p x, CollectiveNorm.WordWidth (embed p x) w
  action : ∀ p i j x, embed p (A i j x) = E k i j (embed p x)

namespace Sector

variable {A : Fin d → Fin d → Op H} (S : Sector k d n w A)

theorem norm_sq (x : H) : ‖x‖ ^ 2 = ∑ p, (ip (S.embed p x) (S.embed p x)).re := by sorry

include S in
theorem faithful {x y : H} (h : ∀ p, S.embed p x = S.embed p y) : x = y := by sorry

include S in
theorem law : UnitsLaw A := by sorry

include S in
theorem adjoint [CompleteSpace H] (i j : Fin d) : star (A i j) = A j i := by sorry

def bundle (p : Fin n) (v : Fin d → H) : WordNorm.X k d := fun i => S.embed p (v i)

theorem energy_eq (v : Fin d → H) :
    energy v = ∑ p, (WordNorm.inner (S.bundle p v) (S.bundle p v)).re := by sorry

include S in
theorem direct : BlockBound (Matrix.of A) (d + (w:ℝ)) := by sorry

include S in
theorem transposed : BlockBound (Matrix.of A)ᵀ (d + (w:ℝ)) := by sorry

include S in
theorem endpoint [CompleteSpace H] : EndBound (Matrix.of A) ((d + (w:ℝ))*k) := by sorry

end Sector
end FourierSchur.Haar

end
end

-- Haar Singleton
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The singleton cost is at most the word length. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Haar
open FourierSchur.Collective FourierSchur.HaarTrace FourierSchur.WordCasimir Finset
open scoped Matrix ComplexConjugate

variable {s k d n w : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem IsContraction.conjugate {B : Mat s} (h : IsContraction B) :
    IsContraction (B.map star) := by sorry

theorem TestBound.star [CompleteSpace H] {A : Matrix (Fin s) (Fin s) (Op H)} {R : ℝ}
    (h : TestBound A R) : TestBound (A.map star) R := by sorry

theorem TestBound.neg {A : Matrix (Fin s) (Fin s) (Op H)} {R : ℝ}
    (h : TestBound A R) : TestBound (-A) R := by sorry

namespace Sector
variable {A : Fin d → Fin d → Op H} (S : Sector k d n w A)

abbrev At (k d n : ℕ) := Fin n × Fin k × (Fin k → Fin d)

/-- Move a specified letter to slot value z and retain the site coordinate. -/
def slot (z i : Fin d) (v : H) (x : At k d n) :=
  vec k d (site x.2.1 z i (S.embed x.1 v)) x.2.2

theorem gram (z i j : Fin d) (v u : H) :
    inner ℂ v (A i j u) =
      ∑ x, inner ℂ (S.slot z i v x) (S.slot z j u x) := by sorry

theorem slot_energy (z : Fin d) (v : H) :
    (∑ i, energy (S.slot z i v)) = (k:ℝ) * ‖v‖^2 := by sorry

def family (z : Fin d) (e : Fin s ↪ Fin d) (v : H) (x : At k d n × Fin s) : ℂ :=
  S.slot z (e x.2) v x.1

theorem family_energy (z : Fin d) (e : Fin s ↪ Fin d) (v : H) :
    energy (S.family z e v) ≤ (k:ℝ) * ‖v‖^2 := by sorry

def mixedFamily (z : Fin d) (e : Fin s ↪ Fin d) (v : H) (B : Mat s)
    (x : At k d n × Fin s) : ℂ := mix B (fun j => S.slot z (e j) v x.1) x.2

theorem mixed_energy (z : Fin d) (e : Fin s ↪ Fin d) (v : H) {B : Mat s}
    (hb : IsContraction B) :
    energy (S.mixedFamily z e v B) ≤ (k:ℝ) * ‖v‖^2 := by sorry

theorem test_inner (z : Fin d) (e f : Fin s ↪ Fin d) (u v : H) (B : Mat s) :
    inner ℂ u ((∑ i, ∑ j, B i j • A (e i) (f j)) v) =
      ∑ x, inner ℂ (S.family z e u x) (S.mixedFamily z f v B x) := by sorry

include S in
theorem test (e f : Fin s ↪ Fin d) [NeZero d] :
    TestBound ((Matrix.of A).submatrix e f) k := by sorry

end Sector
end FourierSchur.Haar

namespace FourierSchur.Haar
open FourierSchur.Collective FourierSchur.HaarTrace FourierSchur.HaarOrder Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {s b k n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable [NeZero s] {r : ℝ} {A : Fin (2*s) → Fin (2*s) → Op H}

def wordMatrix (a : Bool) (A : Fin (2*s) → Fin (2*s) → Op H) :=
  (Matrix.of (oriented a A))ᵀ

theorem Sector.full (S : Sector k (2*s) n s A) (hr : 1 ≤ r) (hk : (k:ℝ) ≤ s*r)
    (a : Bool) :
    let M := wordMatrix a A
    Mᴴ = M ∧ BlockBound M (3*s) ∧ EndBound M (r*(3*s)^2) ∧
    ∀ (e f : Fin s ↪ Fin (2*s)), TestBound (M.submatrix e f) (3*s*r) := by sorry

variable {W D : Type*} [DecidableEq W] [DecidableEq D]

def setEmbedding (ι : D × Fin s ↪ Fin (2*s)) (a : D) : Fin s ↪ Fin (2*s) :=
  ⟨fun i => ι (a,i), fun _ _ h => congrArg Prod.snd (ι.injective h)⟩

omit [DecidableEq W] [DecidableEq D] in
theorem sector_inputs (ι : D × Fin s ↪ Fin (2*s)) (t : W → Bool)
    {A : W → Fin (2*s) → Fin (2*s) → Op H} {K N : W → ℕ}
    (S : ∀ w, Sector (K w) (2*s) (N w) s (A w))
    (hr : 1 ≤ r) (hk : ∀ w, (K w:ℝ) ≤ s*r) :
    InputBounds (letters ι t A) r := by sorry

/-- The data estimate of Appendix H.2 for collective units on isometric
width-bounded word sectors. The independent words carry the defining or
dual orientation, with any fixed set transitions. -/
theorem word_moment [Nontrivial H] (ι : D × Fin s ↪ Fin (2*s)) (t : W → Bool)
    {A : W → Fin (2*s) → Fin (2*s) → Op H} {K N : W → ℕ}
    (S : ∀ w, Sector (K w) (2*s) (N w) s (A w))
    (hc : ∀ u v, u ≠ v → Independent (A u) (A v))
    (hr : 1 ≤ r) (hk : ∀ w, (K w:ℝ) ≤ s*r) (hb : 0 < b) (hbs : b ≤ s)
    (w : Fin b → W) (l h : Fin b → D) :
    ∃ c : Perm b → Op H,
      (∀ i j, moment (fun a x y => (r:ℂ)⁻¹ •
          letters ι t A (w a) (l a) (h a) x y) i j = Moments.permutationExpansion c i j) ∧
      ∀ π, ‖c π‖ * r^(distance π) ≤ (6*b*(1+2*(b:ℝ)^2))^b := by sorry

end FourierSchur.Haar

end
end

-- Haar Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix H.2 for the actual pair of occupied words. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPair
open Tableaux WordCasimir Collective Finset HaarTrace
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {d k l w s b : ℕ}

def firstMap (p : Fin (Fintype.card (Word l d))) : Space k l d w →ₗ[ℂ] V k d :=
  (first ((Fintype.equivFin _).symm p)).comp (space k l d w).subtype

def secondMap (p : Fin (Fintype.card (Word k d))) : Space k l d w →ₗ[ℂ] V l d :=
  (second ((Fintype.equivFin _).symm p)).comp (space k l d w).subtype

theorem first_ip (u v : Space k l d w) :
    inner ℂ u v = ∑ p, Haar.ip (firstMap p u) (firstMap p v) := by sorry

theorem second_ip (u v : Space k l d w) :
    inner ℂ u v = ∑ p, Haar.ip (secondMap p u) (secondMap p v) := by sorry

def firstSector (k l d w : ℕ) : Haar.Sector (H:=Space k l d w) k d (Fintype.card (Word l d)) w
    (leftOp (k:=k) (l:=l) (d:=d) (w:=w)) where
  embed := firstMap
  inner_eq := first_ip
  support p v := v.property.1 ((Fintype.equivFin _).symm p)
  action p i j v := first_left i j v.val ((Fintype.equivFin _).symm p)

def secondSector (k l d w : ℕ) : Haar.Sector (H:=Space k l d w) l d (Fintype.card (Word k d)) w
    (rightOp (k:=k) (l:=l) (d:=d) (w:=w)) where
  embed := secondMap
  inner_eq := second_ip
  support p v := v.property.2 ((Fintype.equivFin _).symm p)
  action p i j v := second_right i j v.val ((Fintype.equivFin _).symm p)

def ops (k l d w : ℕ) : Bool → Fin d → Fin d → Op (Space k l d w)
  | false => leftOp
  | true => rightOp

def length (k l : ℕ) : Bool → ℕ
  | false => k
  | true => l

def sectors (k l d w : ℕ) : ∀ a : Bool,
    Haar.Sector (length k l a) d (Fintype.card (Word (length l k a) d)) w (ops k l d w a)
  | false => firstSector k l d w
  | true => secondSector k l d w

theorem different (a c : Bool) (h : a ≠ c) :
    Independent (ops k l d w a) (ops k l d w c) := by sorry

/-- False is the first word and true the second. The second may
have the contragredient orientation for a contraction interaction. -/
def scaled (k l s : ℕ) (r : ℝ) (dualSecond : Bool)
    (which : Fin b → Bool) (lo hi : Fin b → Fin 2) :
    Haar.Factors b s (Op (Space k l (2*s) s)) :=
  fun a x y => (r:ℂ)⁻¹ • Haar.letters finProdFinEquiv.toEmbedding
    (fun z => z && dualSecond) (ops k l (2*s) s) (which a) (lo a) (hi a) x y

/-- The complete Haar data estimate. The sole size restrictions are
1 ≤ b ≤ s, r ≥ 1 and both occupied lengths ≤ sr. Both word widths
are restricted in the definition of the Hilbert space. -/
theorem collective_moment [NeZero s] (r : ℝ) (hr : 1 ≤ r) (hk : (k:ℝ) ≤ s*r)
    (hl : (l:ℝ) ≤ s*r) (hb : 0 < b) (hbs : b ≤ s)
    (dualSecond : Bool) (which : Fin b → Bool) (lo hi : Fin b → Fin 2) :
    ∃ c : Haar.Perm b → Op (Space k l (2*s) s),
      (∀ i j, Haar.moment (scaled k l s r dualSecond which lo hi) i j =
        Moments.permutationExpansion c i j) ∧
      ∀ π, ‖c π‖ * r^(HaarOrder.distance π) ≤ (6*b*(1+2*(b:ℝ)^2))^b := by sorry

attribute [local instance] Haar.compact_group Haar.groupMeasurable Haar.groupBorel Haar.probability

theorem empty_moment [NeZero s] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : Haar.Factors 0 s (Op H))
    (i j : Haar.Word 0 s) :
    Haar.moment T i j = Moments.permutationExpansion (fun _ => (1 : Op H)) i j := by sorry

theorem prefactor (b : ℕ) (hb : 0 < b) :
    (6*b*(1+2*(b:ℝ)^2))^b ≤ (3*b:ℝ)^(3*b) := by sorry

/-- Both equations in (H.2) with the same coefficients, including the
zero-factor convention, and C = 3 for the bound before adding auxiliaries. -/
theorem data_estimate [NeZero s] (r : ℝ) (hr : 1 ≤ r) (hk : (k:ℝ) ≤ s*r)
    (hl : (l:ℝ) ≤ s*r) (hbs : b ≤ s)
    (dualSecond : Bool) (which : Fin b → Bool) (lo hi : Fin b → Fin 2) :
    let M := Haar.moment (scaled k l s r dualSecond which lo hi)
    let u := Haar.testWord (Haar.testSets b s)
    ∃ c : Haar.Perm b → Op (Space k l (2*s) s),
      (∀ i j, M i j = Moments.permutationExpansion c i j) ∧
      (∀ π : Haar.Perm b, (∑ z, M (u z) (u z ∘ π.symm)) = ((s/b)^b) • c π) ∧
      ∀ π, ‖c π‖ * r^(HaarOrder.distance π) ≤ (3*b:ℝ)^(3*b) := by sorry

end FourierSchur.HaarPair

end
end

-- Haar Inputs
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The two concrete moment kernels in the initial trace estimate. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarOrder HaarQuadrature HaarPair Finset
open scoped Classical Matrix.Norms.L2Operator
variable {b c g r k l : ℕ}

abbrev States (k l g r : ℕ) := Space k l (2*(g*r)) (g*r)

def lettersOf (z : Labels b c g r) : Word b (g*r) :=
  fun i => finProdFinEquiv (z.1 (.inl i),z.2 (.inl i))

variable [NeZero g] [NeZero r]

def dataKernel (k l : ℕ) (dual : Bool) (which : Fin b → Bool)
    (lo hi : Fin b → Fin 2) (i o : Labels b c g r) : HaarTrace.Op (States k l g r) :=
  moment (scaled k l (g*r) r dual which lo hi) (lettersOf i) (lettersOf o)

/-- The disjoint alphabet coordinates of the data moment are exactly the
two scalar pairings of group and position. -/
theorem data_kernel (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (hb : b ≤ g*r)
    (dual : Bool) (which : Fin b → Bool) (lo hi : Fin b → Fin 2) :
    ∃ C : Perm b → HaarTrace.Op (States k l g r),
      (∀ π, ‖C π‖ * (r:ℝ)^(distance π) ≤ (3*b:ℝ)^(3*b)) ∧
      ∀ i o : Labels b c g r,
        dataKernel k l dual which lo hi i o = ∑ π, dataTerm π (C π) i o := by sorry

abbrev Mode (g r : ℕ) := Bool × Fin g × (Fin r × Fin r)
abbrev Joint (g r : ℕ) := FockFields.States Unit (Mode g r)

def ground (g r : ℕ) : Joint g r := ((),0)

def vacuum (g r : ℕ) : Fock.Op (Joint g r) :=
  Oscillator.vacuum (Mode g r × Bool) (fun _ => True)

def extract (U : Fock.Op (Joint g r)) : ℂ :=
  Fock.act U (Fock.basis (ground g r)) (ground g r)

omit [NeZero g] [NeZero r] in
theorem extract_vacuum (a : ℂ) : extract (a • vacuum g r) = a := by sorry

def auxKernel (q t a idle : Fin c → Bool) (i o : Labels b c g r) : ℂ :=
  extract (vacuum g r * HaarQuadrature.padded r q t a idle
    (fun u => o.1 (.inr u)) (fun u => i.2 (.inr u)) (fun u => o.2 (.inr u)) * vacuum g r)

def select (t a idle : Fin c → Bool) (ν : Perm c) (w : ℂ) : ℂ :=
  if ∀ i, idle i = false → a i = a (ν i) ∧ t i ≠ t (ν i) then w else 0

omit [NeZero g] [NeZero r] in
theorem select_entry (t a idle : Fin c → Bool) (ν : Perm c) (w : ℂ) (i o : Labels b c g r) :
    (if ∀ j, o.1 (.inr j) = o.1 (.inr (ν j)) ∧ i.2 (.inr j) = o.2 (.inr (ν j)) then
      if ∀ j, idle j = false → a j = a (ν j) ∧ t j ≠ t (ν j) then w else 0 else 0) =
    auxTerm ν (select t a idle ν w) i o := by sorry

omit [NeZero g] in
theorem aux_kernel (q t a idle : Fin c → Bool) :
    ∃ j, j ≤ c.factorial ∧ ∃ ν : Fin j → Perm c, ∃ w : Fin j → ℂ,
      (∀ z, ‖w z‖ * (r:ℝ)^(distance (ν z)) ≤ 1) ∧
      ∀ i o : Labels b c g r, auxKernel q t a idle i o = ∑ z, auxTerm (ν z) (w z) i o := by sorry

end FourierSchur.HaarLoops

end
end

-- Haar Moving
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Changing alphabet basis at each pulse without changing the generator -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse
open Haar HaarTrace Collective Finset
open scoped Matrix

variable {s : ℕ} {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]

def moved (U : Group s) (A : Fin s → Fin s → E) (i j : Fin s) : E :=
  conjugateBlock U (fun x y => A y x) j i

theorem moved_law (U : Group s) {A : Fin s → Fin s → E} (h : UnitsLaw A) :
    UnitsLaw (moved U A) := by sorry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {R : Type*} [Ring R] [Algebra ℂ R]

def pullback (U : Group s) (Z : Fin s → Fin s → R) (i j : Fin s) : R :=
  ∑ x, ∑ y, (star (U.val x i) * U.val y j) • Z x y

theorem moving_generator (U : Group s) (A : Fin s → Fin s → Op H)
    (φ : Op H →ₐ[ℂ] R) (Z : Fin s → Fin s → R) :
    J (fun i j => φ (moved U A i j)) Z = J (fun i j => φ (A i j)) (pullback U Z) := by sorry

end FourierSchur.HaarPulse

end
end

-- Haar Word Change
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The physical letter-basis change and the collective generators -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPair
open Tableaux WordCasimir SlotBlocks HighestWeight Finset Matrix
open scoped ComplexConjugate
variable {d k l w : ℕ}

def changeWord (k : ℕ) (U : Mat d) : Module.End ℂ (V k d) :=
  (vec k d).symm.toLinearMap.comp ((tensor k U).comp (vec k d).toLinearMap)

theorem read_change (U : Mat d) (v : V k d) :
    vec k d (changeWord k U v) = tensor k U (vec k d v) := by sorry

theorem change_preserve (U : Mat d) {v : V k d} (h : v ∈ TransportWords.filtration k d w 0) :
    changeWord k U v ∈ TransportWords.filtration k d w 0 := by sorry

theorem change_inner (U : Mat d) (u v : V k d) :
    Haar.ip (changeWord k U u) v = Haar.ip u (changeWord k Uᴴ v) := by sorry

theorem change_unitary (U : Mat d) (h : Uᴴ * U = 1) (u v : V k d) :
    Haar.ip (changeWord k U u) (changeWord k U v) = Haar.ip u v := by sorry

theorem change_collective (U : Mat d) (h : U * Uᴴ = 1) (i j : Fin d) (v : V k d) :
    E k i j (changeWord k U v) =
      ∑ a, ∑ b, (Uᴴ a i * U j b) • changeWord k U (E k a b v) := by sorry

def changeLeft (U : Mat d) : Module.End ℂ (Joint k l d) where
  toFun v := WithLp.toLp 2 (fun p => vec k d (changeWord k U (first p.2 v)) p.1)
  map_add' u v := by ext p; simp
  map_smul' a v := by ext p; simp

def changeRight (U : Mat d) : Module.End ℂ (Joint k l d) where
  toFun v := WithLp.toLp 2 (fun p => vec l d (changeWord l U (second p.1 v)) p.2)
  map_add' u v := by ext p; simp
  map_smul' a v := by ext p; simp

theorem first_changeLeft (U : Mat d) (v : Joint k l d) (y : Word l d) :
    first y (changeLeft U v) = changeWord k U (first y v) := by sorry

theorem second_changeRight (U : Mat d) (v : Joint k l d) (x : Word k d) :
    second x (changeRight U v) = changeWord l U (second x v) := by sorry

theorem first_changeRight (U : Mat d) (v : Joint k l d) (y : Word l d) :
    first y (changeRight U v) = ∑ z, powerMatrix l U y z • first z v := by sorry

theorem second_changeLeft (U : Mat d) (v : Joint k l d) (x : Word k d) :
    second x (changeLeft U v) = ∑ z, powerMatrix k U x z • second z v := by sorry

theorem changeLeft_closed (U : Mat d) {v : Joint k l d} (hv : v ∈ space k l d w) :
    changeLeft U v ∈ space k l d w := by sorry

theorem changeRight_closed (U : Mat d) {v : Joint k l d} (hv : v ∈ space k l d w) :
    changeRight U v ∈ space k l d w := by sorry

end FourierSchur.HaarPair

end
end
