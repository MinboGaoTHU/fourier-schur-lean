import Reference.Foundations.CircuitModel
import Reference.Foundations.MatrixMultiplication
import Mathlib.Tactic.LinearCombination

-- Transpose
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
The sign twist and tableau transposition, Lemma 5.4 and Appendix D.3.
Shape and cell coordinates start at zero. The row sign uses entries ordered
by the lexicographic order of their cells.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.Transpose
open Tableaux
variable {k : ℕ} {s : Shape k}

def shape (s : Shape k) : Shape k :=
  ⟨s.val.map (Equiv.prodComm _ _).toEmbedding, by
    refine ⟨(Finset.card_map _).trans s.property.1, ?_⟩
    intro a b h
    simp only [Finset.mem_coe, Finset.mem_map_equiv]
    intro ha
    exact s.property.2 (show b.swap ≤ a.swap from ⟨h.2,h.1⟩) ha⟩

theorem mem (s : Shape k) (x : Fin k × Fin k) :
    x ∈ (shape s).val ↔ x.swap ∈ s.val := by sorry

theorem involution (s : Shape k) : shape (shape s) = s := by sorry

theorem width_eq (s : Shape k) : width (shape s) = height s := by sorry

theorem height_eq (s : Shape k) : height (shape s) = width s := by sorry

theorem rectangle (s : Shape k) (r w : ℕ) :
    height s ≤ r ∧ width s ≤ w ↔ height (shape s) ≤ w ∧ width (shape s) ≤ r := by sorry

def cells (s : Shape k) : Cell s ≃ Cell (shape s) where
  toFun c := ⟨c.val.swap, (mem _ _).mpr (by rw [Prod.swap_swap]; exact c.property)⟩
  invFun c := ⟨c.val.swap, (mem _ _).mp c.property⟩
  left_inv c := Subtype.ext (Prod.swap_swap _)
  right_inv c := Subtype.ext (Prod.swap_swap _)

theorem cells_mono (s : Shape k) : StrictMono (cells s) := by sorry

theorem cells_symm_mono (s : Shape k) : StrictMono (cells s).symm := by sorry

def tableau (s : Shape k) : SYT s ≃ SYT (shape s) where
  toFun T := ⟨(cells s).symm.trans T.val, T.property.comp (cells_symm_mono s)⟩
  invFun T := ⟨(cells s).trans T.val, T.property.comp (cells_mono s)⟩
  left_inv T := by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    simp
  right_inv T := by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    simp

theorem dimension (s : Shape k) :
    Fintype.card (SYT s) = Fintype.card (SYT (shape s)) := by sorry

theorem entries (T : SYT s) (i : Fin k) :
    (tableau s T).val.symm i = cells s (T.val.symm i) := by sorry

theorem content_neg (c : Cell s) : content (cells s c) = -content c := by sorry

theorem axial_neg (T : SYT s) (i j : Fin k) :
    axial (tableau s T) i j = -axial T i j := by sorry

theorem exchange_iff (U T : SYT s) (i j : Fin k) :
    (tableau s U).val = (tableau s T).val.trans (Equiv.swap i j) ↔
    U.val = T.val.trans (Equiv.swap i j) := by sorry

/-- The entry order of the row-reading tableau, obtained by sorting cell
coordinates rather than the entries of the given tableau. -/
def rowOrder (s : Shape k) : Fin k ≃ Cell s :=
  (Tuple.sort (fun i => toLex ((enumerate s).symm i).val)).trans (enumerate s).symm

theorem rowOrder_spec (s : Shape k) :
    Monotone (fun i => toLex (rowOrder s i).val) := by sorry

def sign (g : Perm k) : ℝ := ((Equiv.Perm.sign g : ℤ) : ℝ)

def sigma (T : SYT s) : ℝ := sign ((rowOrder s).trans T.val)

theorem sign_mul (g h : Perm k) : sign (g * h) = sign g * sign h := by sorry

theorem sign_one (k : ℕ) : sign (1 : Perm k) = 1 := by sorry

theorem sign_swap {i j : Fin k} (h : i ≠ j) : sign (Equiv.swap i j) = -1 := by sorry

theorem sign_sq (g : Perm k) : sign g ^ 2 = 1 := by sorry

theorem sigma_sq (T : SYT s) : sigma T ^ 2 = 1 := by sorry

theorem sigma_exchange (U T : SYT s) {i j : Fin k} (h : i ≠ j)
    (hs : U.val = T.val.trans (Equiv.swap i j)) : sigma U = -sigma T := by sorry

/-- The local B.1 matrix relation, diagonal and admissible exchange cases. -/
theorem signed_generator (U T : SYT s) (i j : Fin k) (hn : i ≠ j) :
    generator s i j U T = sigma U * sigma T * (-1) *
      generator (shape s) i j (tableau s U) (tableau s T) := by sorry

/-- Sign twist for every permutation. The middle sign in each product
cancels on reindexing the sum by transposed tableaux. -/
theorem signed_rep (R : YoungSystem k) (g : Perm k) (U T : SYT s) :
    R.rho s g U T = sigma U * sigma T * sign g *
      R.rho (shape s) g (tableau s U) (tableau s T) := by sorry

/-- Lemma 5.4, the coefficient of the inverse transform at g. All
matrix entries are real, so the adjoint has the same coefficients. -/
theorem lemma_5_4 (R : YoungSystem k) (P Q : SYT s) (g : Perm k) :
    (fourier R)ᵀ g ⟨s,P,Q⟩ = sigma P * sigma Q * sign g *
      (fourier R)ᵀ g ⟨shape s,tableau s P,tableau s Q⟩ := by sorry

/-- Direct forward Fourier form, with both labels retained. -/
theorem fourier_entry (R : YoungSystem k) (P Q : SYT s) (g : Perm k) :
    fourier R ⟨s,P,Q⟩ g = sigma P * sigma Q * sign g *
      fourier R ⟨shape s,tableau s P,tableau s Q⟩ g := by sorry

/-- A precomputed input parity phase turns the height restriction into a
width restriction on the transposed output. -/
theorem signed_fourier (R : YoungSystem k) (P Q : SYT s) (x : Perm k → ℝ) :
    (fourier R *ᵥ x) ⟨s,P,Q⟩ = sigma P * sigma Q *
      (fourier R *ᵥ (fun g => sign g * x g)) ⟨shape s,tableau s P,tableau s Q⟩ := by sorry

def phase (x : Perm k → ℝ) (g : Perm k) : ℝ := sign g * x g

theorem phase_involution (x : Perm k → ℝ) : phase (phase x) = x := by sorry

theorem height_iff_width (R : YoungSystem k) (w : ℕ) (x : Perm k → ℝ) :
    HeightSupport w (fourier R *ᵥ x) ↔
    WidthSupport w (fourier R *ᵥ phase x) := by sorry

/-- Column-vector version of the displayed identity in Lemma 5.4,
including the sign operator on the permutation register. -/
theorem inverse_basis (R : YoungSystem k) (P Q : SYT s) :
    (fun g => (fourier R)ᵀ g ⟨s,P,Q⟩) =
    (sigma P * sigma Q) • phase
      (fun g => (fourier R)ᵀ g ⟨shape s, tableau s P, tableau s Q⟩) := by sorry

end FourierSchur.Transpose

end
end
