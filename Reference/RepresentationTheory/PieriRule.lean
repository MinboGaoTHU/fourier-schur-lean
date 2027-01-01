import Reference.Hecke.Prefix

-- Pieri Extension
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Extension of the one-letter intertwining equation to the matrix monoid.
For the dual letter we move the transpose to the input, avoiding inverses.
Both sides become polynomial after clearing the determinant twist. -/
set_option autoImplicit false
open scoped Classical Matrix Matrix.Norms.L2Operator
open Matrix
noncomputable section
namespace FourierSchur.PieriExtension
open Tableaux Casimir HighestWeight IntegralWeight PieriLetter LetterAction
variable {d k m : ℕ} {s : Shape k} {t : Shape m}

theorem analytic_entry (G H : SSYT s d) (M : Mat d) :
    AnalyticAt ℂ (fun U : Mat d => matrix s U H G) M := by sorry

theorem analytic_det (n : ℕ) (M : Mat d) :
    AnalyticAt ℂ (fun U : Mat d => U.det ^ n) M := by sorry

theorem analytic_action {v : Mat d → Space s d} {M : Mat d} (hv : AnalyticAt ℂ v M) :
    AnalyticAt ℂ (fun U => monoidRep s d U (v U)) M := by sorry

theorem analytic_rotate {v : Mat d → Fin d → Space s d} {M : Mat d} (hv : AnalyticAt ℂ v M) :
    AnalyticAt ℂ (fun U => rotate U (v U)) M := by sorry

theorem analytic_mix {A : Mat d → Mat d} (M : Mat d)
    (h : ∀ i j, AnalyticAt ℂ (fun U => A U i j) M) (v : Fin d → Space s d) :
    AnalyticAt ℂ (fun U => mix (A U) v) M := by sorry

def domain (z : ℤ) (M : Mat d) (v : Fin d → Space s d) :=
  rotate M (if z = 1 then mix M v else v)

def codomain (z : ℤ) (M : Mat d) (v : Fin d → Space s d) :=
  if z = 1 then v else mix Mᵀ v

theorem domain_unitary (z : ℤ) (U : UGroup d) (v : Fin d → Space s d) :
    mix (if z = 1 then U.val else U.valᴴᵀ) (rotate U.val (codomain z U.val v)) =
      domain z U.val v := by sorry

theorem analytic_domain (z : ℤ) (M : Mat d) (v : Fin d → Space s d) :
    AnalyticAt ℂ (fun U => domain z U v) M := by sorry

theorem analytic_codomain (z : ℤ) (M : Mat d) (v : Fin d → Space s d) :
    AnalyticAt ℂ (fun U => codomain z U v) M := by sorry

theorem extension (z : ℤ) (n : ℕ) (F : (Fin d → Space s d) →ₗ[ℂ] Space t d)
    (hf : ∀ (U : UGroup d) v, F (mix (if z = 1 then U.val else U.valᴴᵀ) (rotate U.val v)) =
      U.val.det ^ (-(n : ℤ)) • monoidRep t d U.val (F v))
    (M : Mat d) (v : Fin d → Space s d) :
    M.det ^ n • F (domain z M v) = monoidRep t d M (F (codomain z M v)) := by sorry

end FourierSchur.PieriExtension

end
end

-- Path Marginals
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Both prefix marginals of the paired-word encoding

The matrix entries of the pullback are computed as traces of cross
densities of encoded columns. The suffix is traced out before the
projection. The chosen word is specified by a Boolean.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.PathMarginals
open Tableaux HeckeTensor HeckeCharacter HeckeEncoding HeckePrefix PrefixContents Matrix
open ResidualTrace (select)
open ResidualLaw (Supported weights)
open HighestWeight (shapeWeight)

variable {k d n : ℕ} {t : ℝ} {s : Shape k}

theorem transpose_tensor (t : ℝ) (k d u : ℕ) :
    (family t k d u)ᵀ = family t k d u := by sorry

theorem transpose_blocks (t : ℝ) (k u : ℕ) :
    (fun r => (HeckeForm.family t k u r)ᵀ) = HeckeForm.family t k u := by sorry

theorem transpose_lift (d : ℕ) (ht : 0 < t) (A : Blocks k) :
    (lift k d t A)ᵀ = lift k d t (fun r => (A r)ᵀ) := by sorry

theorem transpose_unit (d : ℕ) (ht : 0 < t) (P Q : SYT s) :
    (lift k d t (unit P Q))ᵀ = lift k d t (unit Q P) := by sorry

/-- Reshape the actual isometry column as a matrix with one word per index. -/
def amplitude (t : ℝ) (p : Labels k d) : Mat k d :=
  Matrix.of fun x y => W (realization k d) t (principal t d) (x,y) p

def scale (t : ℝ) (p : Labels k d) : ℂ :=
  (Real.sqrt (Z p.1.val (principal t d)) : ℂ)⁻¹

theorem amplitude_eq (t : ℝ) (p : Labels k d) :
    amplitude t p = scale t p •
      (lift k d t (unit p.2.1 p.2.2) * half k (principal t d)) := by sorry

def turn (b : Bool) (p : Labels k d) : Labels k d :=
  if b then ⟨p.1,p.2.2,p.2.1⟩ else p

theorem turn_injective (b : Bool) : Function.Injective (turn (k:=k) (d:=d) b) := by sorry

theorem transpose_amplitude (ht : 0 < t) (p : Labels k d) :
    (amplitude t p)ᵀ = amplitude t (turn true p) := by sorry

def side (b : Bool) (M : Mat k d) : Mat k d := if b then Mᵀ else M

theorem side_amplitude (ht : 0 < t) (b : Bool) (p : Labels k d) :
    side b (amplitude t p) = amplitude t (turn b p) := by sorry

def cross (t : ℝ) (p r : Labels k d) : Mat k d := amplitude t p * (amplitude t r)ᴴ

theorem cross_trace (ht : 0 < t) (p r : Labels k d) :
    (cross t p r).trace = if p = r then 1 else 0 := by sorry

theorem cross_mem (ht : 0 < t) (p r : Labels k d) :
    ∃ A : Blocks k, cross t p r = D k (powers t) * lift k d t A := by sorry

def chosen (p : Labels k d) : HeckeUnits.Path k := ⟨p.1.val,p.2.1⟩

theorem cross_owns (_ht : 0 < t) (p r : Labels k d) :
    Owns t (chosen p) (cross t p r) := by sorry

def prefixPath (k n : ℕ) (b : Bool) (p : Labels (k+n) d) :=
  initial k n (chosen (turn b p))

theorem prefix_height (k n : ℕ) (b : Bool) (p : Labels (k+n) d) :
    height (prefixPath k n b p).1 ≤ d := by sorry

def marginal (k n : ℕ) (t : ℝ) (b : Bool) (p r : Labels (k+n) d) : Mat k d :=
  traceSuffix k n (side b (amplitude t p) * (side b (amplitude t r))ᴴ)

theorem marginal_trace (ht : 0 < t) (k n : ℕ) (b : Bool) (p r : Labels (k+n) d) :
    (marginal k n t b p r).trace = if p = r then 1 else 0 := by sorry

theorem marginal_supported (ht : 0 < t) (k n : ℕ) (b : Bool) (p r : Labels (k+n) d) :
    Supported t (shapeWeight (prefixPath k n b p).1 d) (weights (t⁻¹^2) d)
      (marginal k n t b p r) := by sorry

end FourierSchur.PathMarginals

end
end
