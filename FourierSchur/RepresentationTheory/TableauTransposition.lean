import FourierSchur.Foundations.CircuitModel
import FourierSchur.Foundations.MatrixMultiplication
import Mathlib.Tactic.LinearCombination

-- Transpose
section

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
    x ∈ (shape s).val ↔ x.swap ∈ s.val := by
  simp [shape]

theorem involution (s : Shape k) : shape (shape s) = s := by
  apply Subtype.ext
  ext x
  rw [mem, mem, Prod.swap_swap]

theorem width_eq (s : Shape k) : width (shape s) = height s := by
  unfold width height shape
  rw [Finset.sup_map]
  rfl

theorem height_eq (s : Shape k) : height (shape s) = width s := by
  rw [← width_eq (shape s), involution]

theorem rectangle (s : Shape k) (r w : ℕ) :
    height s ≤ r ∧ width s ≤ w ↔ height (shape s) ≤ w ∧ width (shape s) ≤ r := by
  rw [height_eq, width_eq, and_comm]

def cells (s : Shape k) : Cell s ≃ Cell (shape s) where
  toFun c := ⟨c.val.swap, (mem _ _).mpr (by rw [Prod.swap_swap]; exact c.property)⟩
  invFun c := ⟨c.val.swap, (mem _ _).mp c.property⟩
  left_inv c := Subtype.ext (Prod.swap_swap _)
  right_inv c := Subtype.ext (Prod.swap_swap _)

theorem cells_mono (s : Shape k) : StrictMono (cells s) := by
  intro a b h
  exact lt_of_le_not_ge ⟨h.le.2, h.le.1⟩ (fun he => h.not_ge ⟨he.2,he.1⟩)

theorem cells_symm_mono (s : Shape k) : StrictMono (cells s).symm := by
  intro a b h
  exact lt_of_le_not_ge ⟨h.le.2, h.le.1⟩ (fun he => h.not_ge ⟨he.2,he.1⟩)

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
    Fintype.card (SYT s) = Fintype.card (SYT (shape s)) :=
  Fintype.card_congr (tableau s)

theorem entries (T : SYT s) (i : Fin k) :
    (tableau s T).val.symm i = cells s (T.val.symm i) := rfl

theorem content_neg (c : Cell s) : content (cells s c) = -content c := by
  change (row c).val - ((col c).val : ℤ) = -((col c).val - ((row c).val : ℤ))
  ring

theorem axial_neg (T : SYT s) (i j : Fin k) :
    axial (tableau s T) i j = -axial T i j := by
  unfold axial
  rw [entries, entries, content_neg, content_neg]
  ring

theorem exchange_iff (U T : SYT s) (i j : Fin k) :
    (tableau s U).val = (tableau s T).val.trans (Equiv.swap i j) ↔
    U.val = T.val.trans (Equiv.swap i j) := by
  constructor
  · intro h
    apply Equiv.ext
    intro c
    have e := DFunLike.congr_fun h (cells s c)
    simpa [tableau] using e
  · intro h
    simp [tableau,h,Equiv.trans_assoc]

/-- The entry order of the row-reading tableau, obtained by sorting cell
coordinates rather than the entries of the given tableau. -/
def rowOrder (s : Shape k) : Fin k ≃ Cell s :=
  (Tuple.sort (fun i => toLex ((enumerate s).symm i).val)).trans (enumerate s).symm

theorem rowOrder_spec (s : Shape k) :
    Monotone (fun i => toLex (rowOrder s i).val) := by
  exact Tuple.monotone_sort (fun i => toLex ((enumerate s).symm i).val)

def sign (g : Perm k) : ℝ := ((Equiv.Perm.sign g : ℤ) : ℝ)

def sigma (T : SYT s) : ℝ := sign ((rowOrder s).trans T.val)

theorem sign_mul (g h : Perm k) : sign (g * h) = sign g * sign h := by
  simp [sign]

theorem sign_one (k : ℕ) : sign (1 : Perm k) = 1 := by
  simp [sign]

theorem sign_swap {i j : Fin k} (h : i ≠ j) : sign (Equiv.swap i j) = -1 := by
  simp [sign,Equiv.Perm.sign_swap h]

theorem sign_sq (g : Perm k) : sign g ^ 2 = 1 := by
  have hi : sign g⁻¹ = sign g := by simp [sign]
  have h := sign_mul g⁻¹ g
  rw [hi, inv_mul_cancel, sign_one] at h
  exact (sq _).trans h.symm

theorem sigma_sq (T : SYT s) : sigma T ^ 2 = 1 := sign_sq _

theorem sigma_exchange (U T : SYT s) {i j : Fin k} (h : i ≠ j)
    (hs : U.val = T.val.trans (Equiv.swap i j)) : sigma U = -sigma T := by
  have e : (rowOrder s).trans U.val = Equiv.swap i j * ((rowOrder s).trans T.val) := by
    rw [hs]
    rfl
  rw [sigma, e, sign_mul, sign_swap h, neg_one_mul, sigma]

/-- The local B.1 matrix relation, diagonal and admissible exchange cases. -/
theorem signed_generator (U T : SYT s) (i j : Fin k) (hn : i ≠ j) :
    generator s i j U T = sigma U * sigma T * (-1) *
      generator (shape s) i j (tableau s U) (tableau s T) := by
  simp only [generator, Matrix.of_apply, (tableau s).injective.eq_iff,
    exchange_iff, axial_neg, Int.cast_neg, inv_neg, neg_sq, mul_add]
  congr 1
  · split
    · subst U
      rw [← sq, sigma_sq]
      ring
    · ring
  · split
    · rename_i he
      rw [sigma_exchange U T hn he, neg_mul, ← sq, sigma_sq]
      ring
    · ring

/-- Sign twist for every permutation. The middle sign in each product
cancels on reindexing the sum by transposed tableaux. -/
theorem signed_rep (R : YoungSystem k) (g : Perm k) (U T : SYT s) :
    R.rho s g U T = sigma U * sigma T * sign g *
      R.rho (shape s) g (tableau s U) (tableau s T) := by
  revert U T
  refine Orthogonality.TypeA.adjacent_induction (fun a : Perm k =>
    ∀ U T : SYT s, R.rho s a U T = sigma U * sigma T * sign a *
      R.rho (shape s) a (tableau s U) (tableau s T)) ?_ ?_ g
  · intro U T
    simp only [map_one, sign_one, Matrix.one_apply, (tableau s).injective.eq_iff]
    split
    · subst U
      rw [← sq, sigma_sq]
      ring
    · ring
  · intro i j h a ih U T
    have hn : i ≠ j := by omega
    rw [map_mul, map_mul, R.adjacent s i j h, R.adjacent (shape s) i j h,
      Matrix.mul_apply, Matrix.mul_apply, sign_mul, sign_swap hn, Finset.mul_sum]
    refine Fintype.sum_equiv (tableau s) _ _ ?_
    intro V
    rw [signed_generator U V i j hn, ih V T]
    linear_combination
      -sigma U * sigma T * sign a * generator (shape s) i j (tableau s U) (tableau s V) *
        R.rho (shape s) a (tableau s V) (tableau s T) * sigma_sq V

/-- Lemma 5.4, the coefficient of the inverse transform at g. All
matrix entries are real, so the adjoint has the same coefficients. -/
theorem lemma_5_4 (R : YoungSystem k) (P Q : SYT s) (g : Perm k) :
    (fourier R)ᵀ g ⟨s,P,Q⟩ = sigma P * sigma Q * sign g *
      (fourier R)ᵀ g ⟨shape s,tableau s P,tableau s Q⟩ := by
  simp only [Matrix.transpose_apply, fourier, Matrix.of_apply]
  rw [dimension s, signed_rep R g P Q]
  ring

/-- Direct forward Fourier form, with both labels retained. -/
theorem fourier_entry (R : YoungSystem k) (P Q : SYT s) (g : Perm k) :
    fourier R ⟨s,P,Q⟩ g = sigma P * sigma Q * sign g *
      fourier R ⟨shape s,tableau s P,tableau s Q⟩ g :=
  lemma_5_4 R P Q g

/-- A precomputed input parity phase turns the height restriction into a
width restriction on the transposed output. -/
theorem signed_fourier (R : YoungSystem k) (P Q : SYT s) (x : Perm k → ℝ) :
    (fourier R *ᵥ x) ⟨s,P,Q⟩ = sigma P * sigma Q *
      (fourier R *ᵥ (fun g => sign g * x g)) ⟨shape s,tableau s P,tableau s Q⟩ := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [fourier_entry R P Q g]
  ring

def phase (x : Perm k → ℝ) (g : Perm k) : ℝ := sign g * x g

theorem phase_involution (x : Perm k → ℝ) : phase (phase x) = x := by
  funext g
  rw [phase, phase, ← mul_assoc, ← sq, sign_sq, one_mul]

theorem height_iff_width (R : YoungSystem k) (w : ℕ) (x : Perm k → ℝ) :
    HeightSupport w (fourier R *ᵥ x) ↔
    WidthSupport w (fourier R *ᵥ phase x) := by
  constructor
  · rintro h ⟨a,P,Q⟩ hw
    have e := signed_fourier R P Q (phase x)
    change _ = _ * (fourier R *ᵥ phase (phase x)) _ at e
    rw [phase_involution, h ⟨shape a,tableau a P,tableau a Q⟩
      (show w < height (shape a) by rw [height_eq]; exact hw), mul_zero] at e
    exact e
  · rintro h ⟨a,P,Q⟩ hw
    have e := signed_fourier R P Q x
    change _ = _ * (fourier R *ᵥ phase x) _ at e
    rw [h ⟨shape a,tableau a P,tableau a Q⟩
      (show w < width (shape a) by rw [width_eq]; exact hw), mul_zero] at e
    exact e

/-- Column-vector version of the displayed identity in Lemma 5.4,
including the sign operator on the permutation register. -/
theorem inverse_basis (R : YoungSystem k) (P Q : SYT s) :
    (fun g => (fourier R)ᵀ g ⟨s,P,Q⟩) =
    (sigma P * sigma Q) • phase
      (fun g => (fourier R)ᵀ g ⟨shape s, tableau s P, tableau s Q⟩) := by
  funext g
  rw [lemma_5_4 R P Q g, Pi.smul_apply, smul_eq_mul, phase, mul_assoc (sigma P * sigma Q)]

end FourierSchur.Transpose

end
end
