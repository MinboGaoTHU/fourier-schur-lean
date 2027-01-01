import Reference.Foundations.GateBounds
import Mathlib.Logic.Equiv.Fin.Basic

-- Schur Code
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem binary_injective : Function.Injective (binary (d := d)) := by sorry

/-- Concatenate two contiguous fields, preserving the order of each. -/
def join (x : Bits m) (y : Bits b) : Bits (m+b) :=
  fun i => Sum.elim x y (finSumFinEquiv.symm i)

theorem join_left (x : Bits m) (y : Bits b) (i : Fin m) :
    join x y (Fin.castAdd b i) = x i := by sorry

theorem join_right (x : Bits m) (y : Bits b) (i : Fin b) :
    join x y (Fin.natAdd m i) = y i := by sorry

theorem join_eq {x x' : Bits m} {y y' : Bits b} (h : join x y = join x' y') :
    x = x' ∧ y = y' := by sorry

def pack (x : Fin n → Bits m) : Bits (n*m) :=
  fun i => x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

theorem pack_bit (x : Fin n → Bits m) (i : Fin n) (j : Fin m) :
    pack x (finProdFinEquiv (i,j)) = x i j := by sorry

theorem pack_injective : Function.Injective (pack (n := n) (m := m)) := by sorry

def address (p : Fin n × Fin n) : Bits (bits n + bits n) :=
  join (binary p.1) (binary p.2)

theorem address_injective : Function.Injective (address (n := n)) := by sorry

/-- Row-major enumeration independent of the displayed letters. -/
def rowMajor (s : Shape n) : Fin n ≃ Cell s :=
  (Tuple.sort (fun i => toLex ((enumerate s).symm i).val)).trans (enumerate s).symm

theorem rowMajor_order (s : Shape n) :
    StrictMono (fun i => toLex (rowMajor s i).val) := by sorry

def position (l : SchurLabel n d) (i : Fin n) : Fin n × Fin n :=
  (l.2.2.val.symm i).val

/-- No second copy of the shape is needed to identify the dependent label. -/
theorem recover_shape (l : SchurLabel n d) :
    Finset.univ.image (position l) = l.1.val := by sorry

def record (l : SchurLabel n d) (i : Fin n) : Bits (bits n + bits n + bits d) :=
  let c := rowMajor l.1 i
  join (address c.val) (binary (l.2.1.val c))

def wires (n d : ℕ) : ℕ := n * (bits n + bits n + bits d) + n * (bits n + bits n)

def output (l : SchurLabel n d) : Bits (wires n d) :=
  join (pack (record l)) (pack (fun i => address (position l i)))

theorem output_record (l : SchurLabel n d) (i : Fin n) (j : Fin (bits n + bits n + bits d)) :
    output l (Fin.castAdd (n * (bits n + bits n)) (finProdFinEquiv (i,j))) = record l i j := by sorry

theorem output_letter (l : SchurLabel n d) (i : Fin n) (j : Fin (bits d)) :
    output l (Fin.castAdd (n * (bits n + bits n))
      (finProdFinEquiv (i, Fin.natAdd (bits n + bits n) j))) =
    (l.2.1.val (rowMajor l.1 i)).val.testBit j.val := by sorry

theorem output_cell (l : SchurLabel n d) (i : Fin n) (j : Fin (bits n + bits n)) :
    output l (Fin.castAdd (n * (bits n + bits n))
      (finProdFinEquiv (i, Fin.castAdd (bits d) j))) =
    address (rowMajor l.1 i).val j := by sorry

theorem output_entry (l : SchurLabel n d) (i : Fin n) (j : Fin (bits n + bits n)) :
    output l (Fin.natAdd (n * (bits n + bits n + bits d)) (finProdFinEquiv (i,j))) =
    address (l.2.2.val.symm i).val j := by sorry

theorem output_positions {l r : SchurLabel n d} (h : output l = output r) :
    position l = position r := by sorry

theorem output_injective : Function.Injective (output (n := n) (d := d)) := by sorry

theorem word_fits (n d : ℕ) : n * bits d ≤ wires n d := by sorry

def input (x : Word n d) : Bits (wires n d) :=
  fun i => if h : i.val < n * bits d then pack (fun j => binary (x j)) ⟨i.val,h⟩ else false

theorem input_bit (x : Word n d) (i : Fin n) (j : Fin (bits d)) :
    input x (Fin.castLE (word_fits n d) (finProdFinEquiv (i,j))) = (x i).val.testBit j.val := by sorry

theorem input_padding (x : Word n d) (i : Fin (wires n d)) (h : n * bits d ≤ i.val) :
    input x i = false := by sorry

theorem input_injective : Function.Injective (input (n := n) (d := d)) := by sorry

def code (n d : ℕ) : GateBounds.Code (Word n d) (SchurLabel n d) where
  wires := wires n d
  input := ⟨input, input_injective⟩
  output := ⟨output, output_injective⟩

theorem wire_count (n d : ℕ) :
    (code n d).wires = n * (4 * Nat.clog 2 n + Nat.clog 2 d) := by sorry

section Coherent

/- The two embeddings in code preserve arbitrary superpositions.
These facts hold for every binary register embedding. -/
variable {A : Type} [Fintype A] (enc : A ↪ Bits b) (ψ : A → ℂ)

theorem load_coordinate (x : Bits b) :
    load enc ψ x = ∑ i, if x = enc i then ψ i else 0 := by sorry

theorem load_on_code (i : A) : load enc ψ (enc i) = ψ i := by sorry

theorem load_off_code {x : Bits b} (hx : x ∉ Set.range enc) : load enc ψ x = 0 := by sorry

theorem load_norm_sq : ‖load enc ψ‖ ^ 2 = ∑ i, ‖ψ i‖ ^ 2 := by sorry

end Coherent
end FourierSchur.SchurCode

end
end

-- Coherent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    block i l g = (fourier (young i.val) l g : ℂ) := by sorry

theorem unitary (n : ℕ) :
    (transform n)ᴴ * transform n = 1 ∧ transform n * (transform n)ᴴ = 1 := by sorry

theorem block_action {I : Type} [Fintype I] [DecidableEq I] {A B : I → Type}
    [∀ i, Fintype (A i)] (M : ∀ i, Matrix (B i) (A i) ℂ)
    (x : (Σ i, A i) → ℂ) (i : I) (b : B i) :
    (Matrix.blockDiagonal' M *ᵥ x) ⟨i,b⟩ = ∑ a, M i b a * x ⟨i,a⟩ := by sorry

theorem transform_apply (x : Images n → ℂ) :
    transform n *ᵥ x = qft young x := by sorry

def inverse (y : Pairs n → ℂ) (g : Images n) : ℂ :=
  ∑ l : FourierLabel g.1.val, (fourier (young g.1.val) l g.2 : ℂ) * y ⟨g.1,l⟩

theorem adjoint_apply (y : Pairs n → ℂ) :
    (transform n)ᴴ *ᵥ y = inverse y := by sorry

theorem inverse_qft (x : Images n → ℂ) : inverse (qft young x) = x := by sorry

theorem qft_inverse (y : Pairs n → ℂ) : qft young (inverse y) = y := by sorry

theorem qft_bijective (n : ℕ) : Function.Bijective (qft (n := n) young) := by sorry

theorem qft_inner (x z : Images n → ℂ) :
    inner ℂ (toLp 2 (qft young x)) (toLp 2 (qft young z)) =
      inner ℂ (toLp 2 x) (toLp 2 z) := by sorry

theorem qft_norm (x : Images n → ℂ) : ‖toLp 2 (qft young x)‖ = ‖toLp 2 x‖ := by sorry

def equivalence (n : ℕ) : EuclideanSpace ℂ (Images n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Pairs n) :=
  Orthogonality.asIsometry (transform n) (unitary n).1 (unitary n).2

theorem equivalence_apply (x : Images n → ℂ) :
    equivalence n (toLp 2 x) = toLp 2 (qft young x) := by sorry

theorem load_norm {A : Type} [Fintype A] {b : ℕ} (enc : A ↪ Model.Bits b) (x : A → ℂ) :
    ‖load enc x‖ = ‖toLp 2 x‖ := by sorry

theorem cut_surjective (E : Code (Images n) (Pairs n)) (cut : Pairs n → Prop)
    (y : Pairs n → ℂ) (hy : ∀ l, ¬ cut l → y l = 0) :
    ∃ x : Images n → ℂ, qft young x = y ∧
      (fourierTask young E cut).valid (load E.input x) (load E.output y) ∧
      ‖load E.input x‖ = ‖load E.output y‖ := by sorry

theorem narrow_surjective (D : Data) (hD : D.R = young) (y : Pairs n → ℂ)
    (hy : ∀ l, w < width l.2.1 → y l = 0) :
    ∃ x : Images n → ℂ, qft young x = y ∧
      (narrow D n w).valid (load (D.F n).input x) (load (D.F n).output y) ∧
      ‖load (D.F n).input x‖ = ‖load (D.F n).output y‖ := by sorry

theorem short_surjective (D : Data) (hD : D.R = young) (y : Pairs n → ℂ)
    (hy : ∀ l, w < height l.2.1 → y l = 0) :
    ∃ x : Images n → ℂ, qft young x = y ∧
      (short D n w).valid (load (D.F n).input x) (load (D.F n).output y) ∧
      ‖load (D.F n).input x‖ = ‖load (D.F n).output y‖ := by sorry

end FourierSchur.Coherent

end
end
