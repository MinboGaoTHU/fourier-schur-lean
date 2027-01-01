import FourierSchur.Foundations.GateBounds
import Mathlib.Logic.Equiv.Fin.Basic

-- Schur Code
section

/-!
# Binary labels of the full Schur transform (§§2.1, 4)

All coordinates, entries and letters are zero-based. The input begins with the
n letters in their original order, followed by zeros. The output begins with n
(row, column, letter) records in strict row-major order. These are followed by
n (row, column) records in the order of the standard tableau entries.
The set of cell addresses is exactly the shape.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Model FourierSchur.Tableaux FourierSchur.GateBounds
namespace FourierSchur.SchurCode

variable {n d m b : ℕ}

def binary (x : Fin d) : Bits (bits d) := fun j => x.val.testBit j.val

theorem binary_injective : Function.Injective (binary (d := d)) := by
  intro x y h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < bits d
  · exact congrFun h ⟨i, hi⟩
  · have hd : d ≤ 2 ^ i :=
      (Nat.le_pow_clog (by decide : 1 < 2) d).trans
        (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi))
    rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hd),
      Nat.testBit_lt_two_pow (y.isLt.trans_le hd)]

/-- Concatenate two contiguous fields, preserving the order of each. -/
def join (x : Bits m) (y : Bits b) : Bits (m+b) :=
  fun i => Sum.elim x y (finSumFinEquiv.symm i)

theorem join_left (x : Bits m) (y : Bits b) (i : Fin m) :
    join x y (Fin.castAdd b i) = x i := by
  simp [join]

theorem join_right (x : Bits m) (y : Bits b) (i : Fin b) :
    join x y (Fin.natAdd m i) = y i := by
  simp [join]

theorem join_eq {x x' : Bits m} {y y' : Bits b} (h : join x y = join x' y') :
    x = x' ∧ y = y' := by
  constructor
  · funext i
    simpa only [join_left] using congrFun h (Fin.castAdd b i)
  · funext i
    simpa only [join_right] using congrFun h (Fin.natAdd m i)

def pack (x : Fin n → Bits m) : Bits (n*m) :=
  fun i => x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

theorem pack_bit (x : Fin n → Bits m) (i : Fin n) (j : Fin m) :
    pack x (finProdFinEquiv (i,j)) = x i j := by
  simp only [pack, Equiv.symm_apply_apply]

theorem pack_injective : Function.Injective (pack (n := n) (m := m)) := by
  intro x y h
  funext i j
  simpa only [pack_bit] using congrFun h (finProdFinEquiv (i,j))

def address (p : Fin n × Fin n) : Bits (bits n + bits n) :=
  join (binary p.1) (binary p.2)

theorem address_injective : Function.Injective (address (n := n)) := by
  intro x y h
  obtain ⟨hx, hy⟩ := join_eq h
  exact Prod.ext (binary_injective hx) (binary_injective hy)

/-- Row-major enumeration independent of the displayed letters. -/
def rowMajor (s : Shape n) : Fin n ≃ Cell s :=
  (Tuple.sort (fun i => toLex ((enumerate s).symm i).val)).trans (enumerate s).symm

theorem rowMajor_order (s : Shape n) :
    StrictMono (fun i => toLex (rowMajor s i).val) := by
  have hm : Monotone (fun i => toLex (rowMajor s i).val) :=
    Tuple.monotone_sort (fun i => toLex ((enumerate s).symm i).val)
  exact hm.strictMono_of_injective fun _ _ he =>
    (rowMajor s).injective (Subtype.ext (toLex.injective he))

def position (l : SchurLabel n d) (i : Fin n) : Fin n × Fin n :=
  (l.2.2.val.symm i).val

/-- No second copy of the shape is needed to identify the dependent label. -/
theorem recover_shape (l : SchurLabel n d) :
    Finset.univ.image (position l) = l.1.val := by
  ext a
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact (l.2.2.val.symm i).property
  · intro ha
    let c : Cell l.1 := ⟨a,ha⟩
    exact ⟨l.2.2.val c, Finset.mem_univ _, congrArg Subtype.val (l.2.2.val.symm_apply_apply c)⟩

def record (l : SchurLabel n d) (i : Fin n) : Bits (bits n + bits n + bits d) :=
  let c := rowMajor l.1 i
  join (address c.val) (binary (l.2.1.val c))

def wires (n d : ℕ) : ℕ := n * (bits n + bits n + bits d) + n * (bits n + bits n)

def output (l : SchurLabel n d) : Bits (wires n d) :=
  join (pack (record l)) (pack (fun i => address (position l i)))

theorem output_record (l : SchurLabel n d) (i : Fin n) (j : Fin (bits n + bits n + bits d)) :
    output l (Fin.castAdd (n * (bits n + bits n)) (finProdFinEquiv (i,j))) = record l i j := by
  rw [output, join_left, pack_bit]

theorem output_letter (l : SchurLabel n d) (i : Fin n) (j : Fin (bits d)) :
    output l (Fin.castAdd (n * (bits n + bits n))
      (finProdFinEquiv (i, Fin.natAdd (bits n + bits n) j))) =
    (l.2.1.val (rowMajor l.1 i)).val.testBit j.val := by
  simp only [output_record, record, join_right, binary]

theorem output_cell (l : SchurLabel n d) (i : Fin n) (j : Fin (bits n + bits n)) :
    output l (Fin.castAdd (n * (bits n + bits n))
      (finProdFinEquiv (i, Fin.castAdd (bits d) j))) =
    address (rowMajor l.1 i).val j := by
  simp only [output_record, record, join_left]

theorem output_entry (l : SchurLabel n d) (i : Fin n) (j : Fin (bits n + bits n)) :
    output l (Fin.natAdd (n * (bits n + bits n + bits d)) (finProdFinEquiv (i,j))) =
    address (l.2.2.val.symm i).val j := by
  simp only [output, join_right, pack_bit, position]

theorem output_positions {l r : SchurLabel n d} (h : output l = output r) :
    position l = position r := by
  funext i
  exact address_injective (congrFun (pack_injective (join_eq h).2) i)

theorem output_injective : Function.Injective (output (n := n) (d := d)) := by
  rintro ⟨s, G, P⟩ ⟨t, H, Q⟩ h
  have hpos := output_positions h
  have he : s = t := by
    apply Subtype.ext
    calc
      _ = Finset.univ.image (position (d := d) ⟨s, G, P⟩) :=
        (recover_shape (d := d) ⟨s, G, P⟩).symm
      _ = Finset.univ.image (position (d := d) ⟨t, H, Q⟩) := by rw [hpos]
      _ = _ := recover_shape (d := d) ⟨t, H, Q⟩
  subst t
  have hp : P = Q := by
    apply Subtype.ext
    apply Equiv.ext
    intro c
    have hx : P.val.symm (P.val c) = Q.val.symm (P.val c) :=
      Subtype.ext (congrFun hpos (P.val c))
    apply Q.val.symm.injective
    rw [← hx, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hg : G = H := by
    apply Subtype.ext
    funext c
    obtain ⟨i,rfl⟩ := (rowMajor s).surjective c
    have hrec := congrFun (pack_injective (join_eq h).1) i
    exact binary_injective (join_eq hrec).2
  rw [hp, hg]

theorem word_fits (n d : ℕ) : n * bits d ≤ wires n d := by
  exact le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) (Nat.le_add_right _ _)

def input (x : Word n d) : Bits (wires n d) :=
  fun i => if h : i.val < n * bits d then pack (fun j => binary (x j)) ⟨i.val,h⟩ else false

theorem input_bit (x : Word n d) (i : Fin n) (j : Fin (bits d)) :
    input x (Fin.castLE (word_fits n d) (finProdFinEquiv (i,j))) = (x i).val.testBit j.val := by
  have hj := (finProdFinEquiv (i,j)).isLt
  simp only [input, Fin.val_castLE, dif_pos hj, Fin.eta, pack_bit, binary]

theorem input_padding (x : Word n d) (i : Fin (wires n d)) (h : n * bits d ≤ i.val) :
    input x i = false := by
  simp [input, not_lt.mpr h]

theorem input_injective : Function.Injective (input (n := n) (d := d)) := by
  intro x y h
  funext i
  apply binary_injective
  funext j
  exact (input_bit x i j).symm.trans ((congrFun h _).trans (input_bit y i j))

def code (n d : ℕ) : GateBounds.Code (Word n d) (SchurLabel n d) where
  wires := wires n d
  input := ⟨input, input_injective⟩
  output := ⟨output, output_injective⟩

theorem wire_count (n d : ℕ) :
    (code n d).wires = n * (4 * Nat.clog 2 n + Nat.clog 2 d) := by
  change wires n d = _
  unfold wires bits
  ring

section Coherent

/- The two embeddings in code preserve arbitrary superpositions.
These facts hold for every binary register embedding. -/
variable {A : Type} [Fintype A] (enc : A ↪ Bits b) (ψ : A → ℂ)

theorem load_coordinate (x : Bits b) :
    load enc ψ x = ∑ i, if x = enc i then ψ i else 0 := by
  change (PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : Bits b => ℂ) x) (load enc ψ) = _
  rw [load, map_sum]
  simp only [PiLp.projₗ_apply, PiLp.single_apply]

theorem load_on_code (i : A) : load enc ψ (enc i) = ψ i := by
  classical
  simp [load_coordinate, enc.injective.eq_iff]

theorem load_off_code {x : Bits b} (hx : x ∉ Set.range enc) : load enc ψ x = 0 := by
  rw [load_coordinate]
  exact Finset.sum_eq_zero fun i _ => if_neg (fun h => hx ⟨i, h.symm⟩)

theorem load_norm_sq : ‖load enc ψ‖ ^ 2 = ∑ i, ‖ψ i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ = ∑ x ∈ Finset.univ.image enc, ‖load enc ψ x‖ ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      have hn : x ∉ Set.range enc := by
        rintro ⟨i, rfl⟩
        exact hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      rw [load_off_code enc ψ hn, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    _ = _ := by
      rw [Finset.sum_image enc.injective.injOn]
      exact Finset.sum_congr rfl fun i _ => by rw [load_on_code]

end Coherent
end FourierSchur.SchurCode

end
end

-- Coherent
section

/-! # Fourier transform on all lengths at once (§2, equation (2.3))

The inverse acts on arbitrary output amplitudes, including those supported on
a width or height cut. All lengths use a single map on a dependent sum. -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.Coherent
open Tableaux GateBounds YoungForm WithLp

variable {n w : ℕ}

def block (i : Fin (n+1)) : Matrix (FourierLabel i.val) (Perm i.val) ℂ :=
  Orthogonality.qft (Orthogonality.complexify (young i.val).rho)

def transform (n : ℕ) : Matrix (Pairs n) (Images n) ℂ :=
  Matrix.blockDiagonal' (block (n := n))

theorem block_entry (i : Fin (n+1)) (l : FourierLabel i.val) (g : Perm i.val) :
    block i l g = (fourier (young i.val) l g : ℂ) := by
  unfold block
  rw [← Orthogonality.realQft_map]
  simp [Orthogonality.realQft, fourier, Perm, Fintype.card_perm]

theorem unitary (n : ℕ) :
    (transform n)ᴴ * transform n = 1 ∧ transform n * (transform n)ᴴ = 1 := by
  unfold transform
  refine Orthogonality.coherent_unitary _ ?_ ?_
  · intro i
    exact (YoungComplete.young_gram (young i.val)).2
  · intro i
    exact (YoungComplete.young_gram (young i.val)).1

theorem block_action {I : Type} [Fintype I] [DecidableEq I] {A B : I → Type}
    [∀ i, Fintype (A i)] (M : ∀ i, Matrix (B i) (A i) ℂ)
    (x : (Σ i, A i) → ℂ) (i : I) (b : B i) :
    (Matrix.blockDiagonal' M *ᵥ x) ⟨i,b⟩ = ∑ a, M i b a * x ⟨i,a⟩ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Matrix.blockDiagonal'_apply_ne M _ _ hj.symm]
  · simp

theorem transform_apply (x : Images n → ℂ) :
    transform n *ᵥ x = qft young x := by
  funext ⟨i,l⟩
  rw [transform, block_action]
  simp only [block_entry,qft]

def inverse (y : Pairs n → ℂ) (g : Images n) : ℂ :=
  ∑ l : FourierLabel g.1.val, (fourier (young g.1.val) l g.2 : ℂ) * y ⟨g.1,l⟩

theorem adjoint_apply (y : Pairs n → ℂ) :
    (transform n)ᴴ *ᵥ y = inverse y := by
  funext ⟨i,g⟩
  rw [transform, Matrix.blockDiagonal'_conjTranspose, block_action]
  simp only [Matrix.conjTranspose_apply, block_entry, Complex.star_def,
    Complex.conj_ofReal, inverse]

theorem inverse_qft (x : Images n → ℂ) : inverse (qft young x) = x := by
  rw [← adjoint_apply, ← transform_apply, Matrix.mulVec_mulVec, (unitary n).1,
    Matrix.one_mulVec]

theorem qft_inverse (y : Pairs n → ℂ) : qft young (inverse y) = y := by
  rw [← transform_apply, ← adjoint_apply, Matrix.mulVec_mulVec, (unitary n).2,
    Matrix.one_mulVec]

theorem qft_bijective (n : ℕ) : Function.Bijective (qft (n := n) young) := by
  exact ⟨Function.LeftInverse.injective inverse_qft, Function.RightInverse.surjective qft_inverse⟩

theorem qft_inner (x z : Images n → ℂ) :
    inner ℂ (toLp 2 (qft young x)) (toLp 2 (qft young z)) =
      inner ℂ (toLp 2 x) (toLp 2 z) := by
  rw [← transform_apply, ← transform_apply]
  exact Orthogonality.inner_mulVec _ (unitary n).1 x z

theorem qft_norm (x : Images n → ℂ) : ‖toLp 2 (qft young x)‖ = ‖toLp 2 x‖ := by
  rw [← transform_apply]
  exact Orthogonality.norm_mulVec _ (unitary n).1 x

def equivalence (n : ℕ) : EuclideanSpace ℂ (Images n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Pairs n) :=
  Orthogonality.asIsometry (transform n) (unitary n).1 (unitary n).2

theorem equivalence_apply (x : Images n → ℂ) :
    equivalence n (toLp 2 x) = toLp 2 (qft young x) := by
  rw [← transform_apply]
  rfl

theorem load_norm {A : Type} [Fintype A] {b : ℕ} (enc : A ↪ Model.Bits b) (x : A → ℂ) :
    ‖load enc x‖ = ‖toLp 2 x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [SchurCode.load_norm_sq, EuclideanSpace.norm_sq_eq]

theorem cut_surjective (E : Code (Images n) (Pairs n)) (cut : Pairs n → Prop)
    (y : Pairs n → ℂ) (hy : ∀ l, ¬ cut l → y l = 0) :
    ∃ x : Images n → ℂ, qft young x = y ∧
      (fourierTask young E cut).valid (load E.input x) (load E.output y) ∧
      ‖load E.input x‖ = ‖load E.output y‖ := by
  refine ⟨inverse y, qft_inverse y, ⟨inverse y, ?_, rfl, ?_⟩, ?_⟩
  · rw [qft_inverse]
    exact hy
  · exact congrArg (load E.output) (qft_inverse y).symm
  · rw [load_norm, load_norm, ← qft_norm (inverse y), qft_inverse]

theorem narrow_surjective (D : Data) (hD : D.R = young) (y : Pairs n → ℂ)
    (hy : ∀ l, w < width l.2.1 → y l = 0) :
    ∃ x : Images n → ℂ, qft young x = y ∧
      (narrow D n w).valid (load (D.F n).input x) (load (D.F n).output y) ∧
      ‖load (D.F n).input x‖ = ‖load (D.F n).output y‖ := by
  unfold narrow
  rw [hD]
  exact cut_surjective _ _ y (fun l hl => hy l (lt_of_not_ge hl))

theorem short_surjective (D : Data) (hD : D.R = young) (y : Pairs n → ℂ)
    (hy : ∀ l, w < height l.2.1 → y l = 0) :
    ∃ x : Images n → ℂ, qft young x = y ∧
      (short D n w).valid (load (D.F n).input x) (load (D.F n).output y) ∧
      ‖load (D.F n).input x‖ = ‖load (D.F n).output y‖ := by
  unfold short
  rw [hD]
  exact cut_surjective _ _ y (fun l hl => hy l (lt_of_not_ge hl))

end FourierSchur.Coherent

end
end
