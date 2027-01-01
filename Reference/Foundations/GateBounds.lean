import Reference.Foundations.CircuitModel
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Reference.Foundations.MatrixMultiplication
import Mathlib.Tactic.Choose
import Mathlib.Order.PiLex
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Fin.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.Fin

-- Strip
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Existence of positive refinement vectors. We use the product (4.2) over
all equal-letter pairs and omit the factorials, which depend only on G.
This argument needs just the explicit adjacent matrices (B.1). -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset
namespace FourierSchur.Strip
open FourierSchur.Tableaux

variable {k d : ℕ} {s : Shape k}

def pairs (G : SSYT s d) : Finset (Fin k × Fin k) :=
  univ.filter fun p => p.1 < p.2 ∧ letters G p.1 = letters G p.2

def factor (T : SYT s) (p : Fin k × Fin k) : ℝ := 1 + (axial T p.1 p.2 : ℝ)⁻¹

def mass (G : SSYT s d) (T : SYT s) : ℝ := ∏ p ∈ pairs G, factor T p

def raw (G : SSYT s d) (T : SYT s) : ℝ := if Refines G T then Real.sqrt (mass G T) else 0

/-- If the second column is farther right in the same strip, its row
cannot be strictly lower. The intervening cell would force a strict
letter increase. -/
theorem same_strip_rows (G : SSYT s d) (a b : Cell s) (he : G.val a = G.val b)
    (hc : col a < col b) : row b ≤ row a := by sorry

theorem strip_separation (G : SSYT s d) (T : SYT s) (ht : Refines G T)
    (i j : Fin k) (hij : i < j) (hs : letters G i = letters G j) :
    1 ≤ axial T i j ∨ axial T i j ≤ -2 := by sorry

theorem mass_positive (G : SSYT s d) (T : SYT s) (ht : Refines G T) :
    0 < mass G T := by sorry

theorem raw_positive (G : SSYT s d) (T : SYT s) (ht : Refines G T) : 0 < raw G T := by sorry

theorem raw_support (G : SSYT s d) (T : SYT s) (ht : ¬Refines G T) : raw G T = 0 := by sorry

theorem mass_balance (G : SSYT s d) (T U : SYT s) (i j : Fin k)
    (h : i.val + 1 = j.val) (hs : letters G i = letters G j)
    (he : U.val = T.val.trans (Equiv.swap i j)) :
    (1 - (axial T i j : ℝ)⁻¹) * mass G T = (1 + (axial T i j : ℝ)⁻¹) * mass G U := by sorry

theorem fixed_pair (G : SSYT s d) (T U : SYT s) (i j : Fin k)
    (h : i.val + 1 = j.val) (hs : letters G i = letters G j)
    (he : U.val = T.val.trans (Equiv.swap i j)) :
    raw G T * (axial T i j : ℝ)⁻¹ +
    raw G U * Real.sqrt (1 - ((axial T i j : ℝ)⁻¹)^2) = raw G T := by sorry

theorem raw_fixed (G : SSYT s d) (i j : Fin k) (h : i.val + 1 = j.val)
    (hs : letters G i = letters G j) (T : SYT s) :
    (∑ U, generator s i j T U * raw G U) = raw G T := by sorry

theorem raw_exists (G : SSYT s d) :
    ∃ x : SYT s → ℝ, (∀ T, Refines G T → 0 < x T) ∧ (∀ T, ¬Refines G T → x T = 0) ∧
      ∀ i j : Fin k, i.val + 1 = j.val → letters G i = letters G j →
        ∀ T, (∑ U, generator s i j T U * x U) = x T := by sorry

end FourierSchur.Strip

end
end

-- Vertical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# A vertical obstruction inside a sorted-word block (Lemma 4.1)

Reorder a marked tableau by letter, then column, then row. Each fixed
letter and column occupies an interval in this order. In particular a
repeated letter in a column gives consecutive entries in the same column.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Tableaux
namespace FourierSchur.Vertical

variable {k d : ℕ} {s : Shape k} {μ : Word k d}

def stamp (μ : Word k d) (T : SYT s) (a : Cell s) : Fin d ×ₗ (Fin k ×ₗ Fin k) :=
  toLex (μ (T.val a), toLex (col a, row a))

theorem stamp_strict (T : SYT s) (hμ : Monotone μ) : StrictMono (stamp μ T) := by sorry

/-- Existence of a standard tableau in the marked fiber ordered by columns
inside every equal-letter block. -/
theorem column_order (T : SYT s) (hμ : Monotone μ) :
    ∃ U : SYT s, μ ∘ U.val = μ ∘ T.val ∧
      Monotone (stamp μ T ∘ U.val.symm) := by sorry

theorem same_column_between (T U : SYT s) (hm : Monotone (stamp μ T ∘ U.val.symm))
    (a b c : Cell s) (hac : U.val a ≤ U.val c) (hcb : U.val c ≤ U.val b)
    (hc : col a = col b) (he : μ (T.val a) = μ (T.val b)) :
    col a = col c ∧ μ (T.val a) = μ (T.val c) := by sorry

/-- A column collision can be brought onto two successive ranks, without
changing the marking of any cell. The first cell can be kept fixed. -/
theorem adjacent_vertical (T : SYT s) (hμ : Monotone μ)
    (a b : Cell s) (hc : col a = col b) (hr : row a < row b)
    (he : μ (T.val a) = μ (T.val b)) :
    ∃ (U : SYT s) (c : Cell s), μ ∘ U.val = μ ∘ T.val ∧
      (U.val a).val + 1 = (U.val c).val ∧ μ (U.val a) = μ (U.val c) ∧
      col a = col c ∧ (row a).val + 1 = (row c).val := by sorry

/-- An equal-letter generator acting by -1 in the marked fiber. -/
theorem collision (T : SYT s) (hμ : Monotone μ) (a b : Cell s)
    (hc : col a = col b) (hr : row a < row b) (he : μ (T.val a) = μ (T.val b)) :
    ∃ (U : SYT s) (i j : Fin k), μ ∘ U.val = μ ∘ T.val ∧ i.val + 1 = j.val ∧
      μ i = μ j ∧ ¬ CanSwap U i j ∧ axial U i j = -1 := by sorry

end FourierSchur.Vertical

end
end

-- Young Relations
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coxeter relations for Young's explicit matrices. The unrestricted
labeling operator allows expansion of a product without making any
case assumptions on intermediate tableaux. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.YoungRelations
open Tableaux Matrix
variable {k : ℕ} {s : Shape k} {i j l p : Fin k}

abbrev Filling (s : Shape k) := Cell s ≃ Fin k

def gap (T : Filling s) (i j : Fin k) : ℤ :=
  content (T.symm j) - content (T.symm i)

def swap (T : Filling s) (i j : Fin k) : Filling s :=
  T.trans (Equiv.swap i j)

def diagC (a : ℤ) : ℝ := (a : ℝ)⁻¹

def offC (a : ℤ) : ℝ := Real.sqrt (1 - (diagC a)^2)

def op (i j : Fin k) (f : Filling s → ℝ) (T : Filling s) : ℝ :=
  diagC (gap T i j) * f T + offC (gap T i j) * f (swap T i j)

def restrict (f : Filling s → ℝ) (T : SYT s) : ℝ := f T.val

theorem restricted (h : i.val + 1 = j.val) (f : Filling s → ℝ) :
    generator s i j *ᵥ restrict f = restrict (op i j f) := by sorry

theorem far_swap (T : Filling s) (hi : i.val + 1 = j.val) (hl : l.val + 1 = p.val)
    (hf : j < l) : swap (swap T i j) l p = swap (swap T l p) i j := by sorry

theorem far_gap (T : Filling s) (hil : i ≠ l) (hip : i ≠ p)
    (hjl : j ≠ l) (hjp : j ≠ p) : gap (swap T l p) i j = gap T i j := by sorry

theorem op_far (f : Filling s → ℝ) (hi : i.val + 1 = j.val) (hl : l.val + 1 = p.val)
    (hf : j < l) : op l p (op i j f) = op i j (op l p f) := by sorry

theorem ext_restrict {A B : Matrix (SYT s) (SYT s) ℝ}
    (he : ∀ f : Filling s → ℝ, A *ᵥ restrict f = B *ᵥ restrict f) : A = B := by sorry

theorem generator_far (s : Shape k) (hi : i.val + 1 = j.val) (hl : l.val + 1 = p.val)
    (hf : j < l) :
    generator s l p * generator s i j = generator s i j * generator s l p := by sorry

/-- Equal contents force two intervening entries, because both opposite
corners of the rectangle occur strictly between its diagonal corners. -/
theorem same_diagonal (T : SYT s) (a b : Cell s)
    (h : (T.val a).val + 2 = (T.val b).val) : content a ≠ content b := by sorry

theorem braid_gap (T : SYT s) (h : i.val + 1 = j.val) (h' : j.val + 1 = l.val) :
    gap T.val i l ≠ 0 := by sorry

theorem double_swap (T : Filling s) (i j : Fin k) :
    swap (swap T i j) i j = T := by sorry

theorem triple_swap (T : Filling s) (h : i.val + 1 = j.val) (h' : j.val + 1 = l.val) :
    swap (swap (swap T i j) j l) i j = swap (swap (swap T j l) i j) j l := by sorry

theorem swap_gap (T : Filling s) (i j : Fin k) :
    gap (swap T i j) i j = -gap T i j := by sorry

theorem swap_left (T : Filling s) (h : i.val + 1 = j.val) (h' : j.val + 1 = l.val) :
    gap (swap T i j) j l = gap T i l := by sorry

theorem swap_right (T : Filling s) (h : i.val + 1 = j.val) (h' : j.val + 1 = l.val) :
    gap (swap T j l) i j = gap T i l := by sorry

theorem swap_left_left (T : Filling s) (h : i.val + 1 = j.val) (h' : j.val + 1 = l.val) :
    gap (swap T i j) i l = gap T j l := by sorry

theorem swap_right_right (T : Filling s) (h : i.val + 1 = j.val) (h' : j.val + 1 = l.val) :
    gap (swap T j l) i l = gap T i j := by sorry

theorem diag_add (T : SYT s) (h : i.val + 1 = j.val) (h' : j.val + 1 = l.val) :
    diagC (gap T.val i j) * diagC (gap T.val j l) =
    (diagC (gap T.val i j) + diagC (gap T.val j l)) * diagC (gap T.val i l) := by sorry

theorem diag_neg (x : ℤ) : diagC (-x) = -diagC x := by sorry

theorem off_neg (x : ℤ) : offC (-x) = offC x := by sorry

/-- Coefficients of the six permutations of three successive letters. -/
theorem braid_six (x y z A B C f u v w t m : ℝ) (h : x * y = (x + y) * z)
    (hA : x ^ 2 + A ^ 2 = 1) (hB : y ^ 2 + B ^ 2 = 1) :
    x * (y * (x * f + A * u) + B * (z * v + C * w)) +
      A * (z * (-x * u + A * f) + C * (y * t + B * m)) =
    y * (x * (y * f + B * v) + A * (z * u + C * t)) +
      B * (z * (-y * v + B * f) + C * (x * w + A * m)) := by sorry

theorem op_braid (f : Filling s → ℝ) (T : SYT s)
    (h : i.val + 1 = j.val) (h' : j.val + 1 = l.val) :
    op i j (op j l (op i j f)) T.val = op j l (op i j (op j l f)) T.val := by sorry

theorem generator_braid (s : Shape k) (h : i.val + 1 = j.val) (h' : j.val + 1 = l.val) :
    generator s i j * generator s j l * generator s i j =
    generator s j l * generator s i j * generator s j l := by sorry

end FourierSchur.YoungRelations

end
end

-- Gate Bounds
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The gate bounds, conditional on the local circuit reductions

These interfaces quantify over physical lists of gates and arbitrary
superpositions, including coherent lengths. The classical uniformity issue
is separate from per-instance existence. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Model FourierSchur.Tableaux FourierSchur.Recursion
namespace FourierSchur.GateBounds

abbrev Images (n : ℕ) := Σ l : Fin (n+1), Perm l.val
abbrev Pairs (n : ℕ) := Σ l : Fin (n+1), FourierLabel l.val

structure Code (I O : Type) where
  wires : ℕ
  input : I ↪ Bits wires
  output : O ↪ Bits wires

def load {I : Type} [Fintype I] {b : ℕ} (enc : I ↪ Bits b) (x : I → ℂ) : Space b :=
  ∑ i, PiLp.single 2 (enc i) (x i)

structure Task where
  wires : ℕ
  valid : Space wires → Space wires → Prop

def Task.has (T : Task) (g e : ℝ) : Prop :=
  ∃ a : ℕ, ∃ C : Circuit (T.wires + a), (C.length : ℝ) ≤ g ∧
    ∀ x y, T.valid x y → ‖x‖ = 1 →
      ‖run C (clean T.wires a x) - clean T.wires a y‖ ≤ e

def Task.both (T : Task) (g e : ℝ) : Prop :=
  ∃ a : ℕ, ∃ C : Circuit (T.wires + a), (C.length : ℝ) ≤ g ∧
    ∀ x y, T.valid x y → ‖x‖ = 1 →
      ‖run C (clean T.wires a x) - clean T.wires a y‖ ≤ e ∧
      ‖run (dagger C) (clean T.wires a y) - clean T.wires a x‖ ≤ e

theorem mono {T : Task} {g e g' e' : ℝ} (h : T.has g e) (hg : g ≤ g') (he : e ≤ e') :
    T.has g' e' := by sorry

theorem reverse {T : Task} {g e : ℝ} (h : T.has g e) : T.both g e := by sorry

def qft {n : ℕ} (R : ∀ k, YoungSystem k) (x : Images n → ℂ) (l : Pairs n) : ℂ :=
  ∑ g : Perm l.1.val, (fourier (R l.1.val) l.2 g : ℂ) * x ⟨l.1,g⟩

def fourierTask {n : ℕ} (R : ∀ k, YoungSystem k) (E : Code (Images n) (Pairs n))
    (cut : Pairs n → Prop) : Task where
  wires := E.wires
  valid u v := ∃ x : Images n → ℂ, (∀ l, ¬cut l → qft R x l = 0) ∧
    u = load E.input x ∧ v = load E.output (qft R x)

def schurEntry {n d : ℕ} (R : YoungSystem n)
    (V : ∀ {s : Shape n}, ∀ G : SSYT s d, Positive R G)
    (l : SchurLabel n d) (x : Word n d) : ℝ :=
  ∑ T : SYT l.1, (V l.2.1).coeff T *
    ∑ g : Perm n, fourier R ⟨l.1,T,l.2.2⟩ g * coset n d (letters l.2.1,g) x

structure Data where
  R : ∀ k, YoungSystem k
  V : ∀ {n d : ℕ} {s : Shape n}, ∀ G : SSYT s d, Positive (R n) G
  F : ∀ n, Code (Images n) (Pairs n)
  S : ∀ n d, Code (Word n d) (SchurLabel n d)

def full (D : Data) (n : ℕ) : Task := fourierTask D.R (D.F n) (fun _ => True)

def narrow (D : Data) (n w : ℕ) : Task :=
  fourierTask D.R (D.F n) (fun l => width l.2.1 ≤ w)

def short (D : Data) (n w : ℕ) : Task :=
  fourierTask D.R (D.F n) (fun l => height l.2.1 ≤ w)

def schur (D : Data) (n d : ℕ) : Task where
  wires := (D.S n d).wires
  valid u v := ∃ x : Word n d → ℂ, u = load (D.S n d).input x ∧
    v = load (D.S n d).output (fun l =>
      ∑ i, (schurEntry (D.R n) D.V l i : ℂ) * x i)

variable {D : Data} {n w d : ℕ} {p g e B ε : ℝ}

theorem all_width (l : Pairs n) : width l.2.1 ≤ n := by sorry

theorem cap (h : (narrow D n (min w n)).has g e) :
    (narrow D n w).has g e := by sorry

theorem unrestrict (h : (narrow D n n).has g e) :
    (full D n).has g e := by sorry

theorem min_weight (p : ℝ) (n w : ℕ) :
    weight p n (min w n) = weight p n w := by sorry

def bits (d : ℕ) : ℕ := Nat.clog 2 d
def localError (n : ℕ) (ε p : ℝ) := tolerance p (Real.log (2*n/ε))

/-- These are the unresolved physical construction obligations. The segmentation
and induction themselves have already been proved for arbitrary reduction data. -/
structure Local (D : Data) (n : ℕ) (p ε B : ℝ) : Prop where
  nodes : Reduces (fun m v => (narrow D m v).has) n p B (localError n ε p)
  transpose : ∀ v g, 1 ≤ v → (narrow D n v).has g (ε/3) →
    (short D n v).has (g + n*B) (ε/3)
  decode : ∀ d g, 2 ≤ d → (short D n d).has g (ε/3) →
    (schur D n d).has (g + n*(bits d:ℝ)*B) ε

def Bounds (D : Data) (n d w : ℕ) (p ε K : ℝ) : Prop :=
  (full D n).both ((n:ℝ)^((2+p)/2)*K) ε ∧
  (narrow D n w).both (weight p n w * K) ε ∧
  (short D n w).both (weight p n w * K) ε ∧
  (schur D n d).both (((n:ℝ)*bits d + weight p n d) * K) ε

theorem width_bound (H : Local D n p ε B) (hp : 0 < p) (hb : 2 ≤ B)
    (hn : 2 ≤ n) (hw : 1 ≤ w) (he : 0 < ε) (he' : ε ≤ 1/10) :
    (narrow D n w).has (weight p n w * (16 * B ^ exponent p)) (ε/3) := by sorry

theorem paper_bounds (H : Local D n p ε B) (hp : 0 < p) (hb : 2 ≤ B)
    (hn : 2 ≤ n) (hd : 2 ≤ d) (hw : 1 ≤ w) (he : 0 < ε) (he' : ε ≤ 1/10) :
    Bounds D n d w p ε (17 * B ^ exponent p) := by sorry

/-- A precise per-instance target for the exponents in Theorem 1.1.
The statement of classical uniform generation is a further obligation. -/
def GateTheorem (D : Data) (τ : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n d w : ℕ, ∀ ε : ℝ,
    2 ≤ n → 2 ≤ d → 1 ≤ w → 0 < ε → ε ≤ 1/10 →
      Bounds D n d w (τ-2) ε (C * Real.log (2*n/ε) ^ c)

def LocalConstruction (D : Data) (τ : ℝ) : Prop :=
  ∀ v r : ℕ, 2 ≤ v → Rank.HasAlgorithm v r → (r:ℝ) < (v:ℝ)^τ →
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ ε : ℝ, 2 ≤ n → 0 < ε → ε ≤ 1/10 →
      2 ≤ Real.log (2*n/ε) ^ c ∧ Local D n (τ-2) ε (Real.log (2*n/ε) ^ c)

theorem theorem_1_1_of_local {τ : ℝ} (hτ : Rank.omega < τ)
    (H : LocalConstruction D τ) : GateTheorem D τ := by sorry

end FourierSchur.GateBounds

end
end

-- Schur Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
Young orthogonal Fourier and Schur transforms in concrete tableau coordinates.
The two representation hypotheses concern the simple modules of the symmetric
group. The refinement hypothesis supplies the positive fixed vectors. There
is no Fourier inversion or Schur phase identity in these hypotheses.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
namespace FourierSchur.SchurBasis
open Tableaux Matrix

variable {k d : ℕ} {s : Shape k} (R : YoungSystem k)

/-- Young orthogonal representations interpreted on complex amplitudes. -/
def action : Coset.Orthogonal k (SYT (k := k)) where
  ρ s g i j := R.rho s g i j
  mul := by
    intro s g h i j
    simp [map_mul, Matrix.mul_apply]
  transpose := by
    intro s g i j
    rw [R.inverse]
  real := by
    intro s g i j
    exact Complex.conj_ofReal _

def Irreps : Prop :=
  (∀ a, (Orthogonality.rep (Orthogonality.complexify R.rho a)).IsIrreducible) ∧
  ∀ a b, a ≠ b →
    ¬ Nonempty ((Orthogonality.rep (Orthogonality.complexify R.rho a)).Equiv
      (Orthogonality.rep (Orthogonality.complexify R.rho b)))

/-- Either the classification by simple modules or the degree-sum identity
suffices for inversion. The second route only uses a finite dimension count. -/
def Complete : Prop :=
  Orthogonality.Exhaustive (Orthogonality.complexify R.rho) ∨
    Fintype.card (FourierLabel k) = Fintype.card (Perm k)

theorem complete_of_degrees
    (h : (∑ a : Shape k, Fintype.card (SYT a) ^ 2) = Fintype.card (Perm k)) :
    Complete R := by sorry

theorem orthogonal_family (h : Irreps R) :
    Orthogonality.OrthogonalFamily (Orthogonality.complexify R.rho) := by sorry

theorem qft_matrix : fourier R = Orthogonality.realQft R.rho := by sorry

theorem qft_orthogonal (h : Irreps R) (hc : Complete R) :
    fourier R * (fourier R)ᵀ = 1 ∧ (fourier R)ᵀ * fourier R = 1 := by sorry

theorem inversion (h : Irreps R) (hc : Complete R) (x : Perm k → ℂ) :
    (Orthogonality.qft (Orthogonality.complexify R.rho))ᴴ *ᵥ
      (Orthogonality.qft (Orthogonality.complexify R.rho) *ᵥ x) = x := by sorry

def pack (w : Coset.Spectrum (SYT (k := k))) (l : FourierLabel k) : ℂ :=
  w l.1 l.2.1 l.2.2

theorem pack_injective : Function.Injective (pack (k := k)) := by sorry

theorem qft_action (f : Perm k → ℂ) :
    pack (Coset.fourier (action R) f) =
      Orthogonality.qft (Orthogonality.complexify R.rho) *ᵥ f := by sorry

theorem qft_bijective (h : Irreps R) (hc : Complete R) :
    Function.Bijective (Coset.fourier (action R)) := by sorry

def μ (G : SSYT s d) : Coset.Sorted k (Fin d) :=
  ⟨letters G, Tuple.monotone_sort _⟩

def coeff {G : SSYT s d} (v : Positive R G) (T : SYT s) : ℂ := v.coeff T

theorem fixed {G : SSYT s d} (v : Positive R G) :
    Coset.Fixed (action R) (μ G) s (coeff R v) := by sorry

/-- For each G,P the identity (2.6) determines one word vector on its orbit.
The Schur phase convention includes all signs and both tableau indices. -/
theorem phase (h : Irreps R) (hc : Complete R) {G : SSYT s d} (v : Positive R G)
    (P : SYT s) :
    ∃! ψ, Coset.fourier (action R) (Coset.J (μ G) ψ) =
      Coset.column s (coeff R v) P := by sorry

/-! ### Algorithm 4.1 as a transform on complex amplitudes -/

variable (V : ∀ (s : Shape k) (G : SSYT s d), Positive R G)

/-- Keep both indices, and unprepare only the refinement index. -/
def decodeColumn (φ : Coset.Spectrum (SYT (k := k))) (l : SchurLabel k d) : ℂ :=
  ∑ T, coeff R (V l.1 l.2.1) T * φ l.1 T l.2.2

/-- Full transform in the normalized, positive refinement convention. -/
def schur (ψ : Word k d → ℂ) (l : SchurLabel k d) : ℂ :=
  decodeColumn R V (Coset.fourier (action R) (Coset.fullJ ψ (μ l.2.1))) l

theorem coeff_inner {G H : SSYT s d} (e : μ G = μ H) :
    (∑ T, coeff R (V s H) T * coeff R (V s G) T) = if H = G then 1 else 0 := by sorry

def extend (m : Coset.Sorted k (Fin d)) (ψ : Coset.Orbit m → ℂ) (x : Word k d) : ℂ :=
  if hx : Coset.sort x = m then ψ ⟨x,hx⟩ else 0

theorem extend_block (m : Coset.Sorted k (Fin d)) (ψ : Coset.Orbit m → ℂ) :
    Coset.fullJ (extend m ψ) m = Coset.J m ψ := by sorry

theorem extend_other {m n : Coset.Sorted k (Fin d)} (h : n ≠ m)
    (ψ : Coset.Orbit m → ℂ) : Coset.fullJ (extend m ψ) n = 0 := by sorry

theorem schur_other {m : Coset.Sorted k (Fin d)} (ψ : Coset.Orbit m → ℂ)
    (l : SchurLabel k d) (hn : μ l.2.1 ≠ m) : schur R V (extend m ψ) l = 0 := by sorry

theorem decode_column (G : SSYT s d) (P : SYT s) (l : SchurLabel k d)
    (he : μ l.2.1 = μ G) :
    decodeColumn R V (Coset.column s (coeff R (V s G)) P) l =
      if l = ⟨s,G,P⟩ then 1 else 0 := by sorry

/-- Equation (2.6) and both output indices of (4.1), including every other
content block. No assumption of a decoding map is needed. -/
theorem algorithm41 (h : Irreps R) (hc : Complete R) (G : SSYT s d) (P : SYT s) :
    ∃ ψ : Word k d → ℂ,
      Coset.fourier (action R) (Coset.fullJ ψ (μ G)) =
        Coset.column s (coeff R (V s G)) P ∧
      ∀ l : SchurLabel k d, schur R V ψ l = if l = ⟨s,G,P⟩ then 1 else 0 := by sorry

/-- Completeness of the refinement vectors inside the equal-letter fixed space. -/
def Separates : Prop :=
  ∀ (m : Coset.Sorted k (Fin d)) (a : Shape k) (v w : SYT a → ℂ),
    Coset.Fixed (action R) m a v → Coset.Fixed (action R) m a w →
    (∀ G : SSYT a d, μ G = m →
      ∑ T, coeff R (V a G) T * v T = ∑ T, coeff R (V a G) T * w T) → v = w

theorem height_support (hs : Separates R V) (ψ : Word k d → ℂ)
    (m : Coset.Sorted k (Fin d)) (a : Shape k) (ha : d < height a)
    (T P : SYT a) : Coset.fourier (action R) (Coset.fullJ ψ m) a T P = 0 := by sorry

theorem injective (h : Irreps R) (hc : Complete R) (hs : Separates R V) :
    Function.Injective (schur R V) := by sorry

def schurLinear : (Word k d → ℂ) →ₗ[ℂ] (SchurLabel k d → ℂ) where
  toFun := schur R V
  map_add' := by
    intro x y
    funext l
    simp only [schur, decodeColumn, Coset.fourier, Coset.fullJ, Coset.J, Pi.add_apply,
      mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a x
    funext l
    simp only [schur, decodeColumn, Coset.fourier, Coset.fullJ, Coset.J, Pi.smul_apply,
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun g _ => ?_
    ac_rfl

theorem surjective (h : Irreps R) (hc : Complete R) :
    Function.Surjective (schur R V) := by sorry

/-- Exact inverse on arbitrary superpositions once the branching space
is known to be spanned by the refinement vectors. -/
def schurEquiv (h : Irreps R) (hc : Complete R) (hs : Separates R V) :
    (Word k d → ℂ) ≃ₗ[ℂ] (SchurLabel k d → ℂ) :=
  LinearEquiv.ofBijective (schurLinear R V) ⟨injective R V h hc hs, surjective R V h hc⟩

theorem fourier_ip (h : Irreps R) (hc : Complete R) (x y : Perm k → ℂ) :
    Coset.ip (pack (Coset.fourier (action R) x)) (pack (Coset.fourier (action R) y)) =
    Coset.ip x y := by sorry

theorem column_ip (G : SSYT s d) (P : SYT s) (w : Coset.Spectrum (SYT (k := k))) :
    Coset.ip (pack (Coset.column s (coeff R (V s G)) P)) (pack w) =
      decodeColumn R V w ⟨s,G,P⟩ := by sorry

def schurBasis (h : Irreps R) (hc : Complete R) (l : SchurLabel k d) : Word k d → ℂ :=
  extend (μ l.2.1) (phase R h hc (V l.1 l.2.1) l.2.2).exists.choose

theorem schurBasis_formula (h : Irreps R) (hc : Complete R) (l : SchurLabel k d) :
    Coset.fourier (action R) (Coset.fullJ (schurBasis R V h hc l) (μ l.2.1)) =
      Coset.column l.1 (coeff R (V l.1 l.2.1)) l.2.2 := by sorry

theorem schur_entry (h : Irreps R) (hc : Complete R) (l : SchurLabel k d) (x : Word k d → ℂ) :
    Coset.ip (schurBasis R V h hc l) x = schur R V x l := by sorry

theorem schur_orthonormal (h : Irreps R) (hc : Complete R) (l r : SchurLabel k d) :
    Coset.ip (schurBasis R V h hc l) (schurBasis R V h hc r) = if l = r then 1 else 0 := by sorry

theorem schur_inverse (h : Irreps R) (hc : Complete R) (hs : Separates R V)
    (x : Word k d → ℂ) :
    ∑ l, schur R V x l • schurBasis R V h hc l = x := by sorry

/-- Preservation of the full complex inner product, without measurement. -/
theorem schur_ip (h : Irreps R) (hc : Complete R) (hs : Separates R V)
    (x y : Word k d → ℂ) :
    Coset.ip (schur R V x) (schur R V y) = Coset.ip x y := by sorry

end FourierSchur.SchurBasis

end
end

-- Young Irrep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Irreducibility of the Young orthogonal representation by diagonal
content operators and connectivity under adjacent standard exchanges. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.YoungIrrep

open Tableaux Orthogonality
open scoped Matrix
variable {k : ℕ} {s t : Shape k} {i j : Fin k}

def colVal (T : SYT s) (i : Fin k) : ℤ := content (T.val.symm i)

theorem nonempty_syt (s : Shape k) : Nonempty (SYT s) := by sorry

theorem equal_cell (T : SYT s) (U : SYT t) (he : ∀ i, colVal T i = colVal U i)
    (i : Fin k) : (T.val.symm i).val = (U.val.symm i).val := by sorry

theorem shape_unique (T : SYT s) (U : SYT t) (he : ∀ i, colVal T i = colVal U i) :
    s = t := by sorry

theorem tableau_unique (T U : SYT s) (he : ∀ i, colVal T i = colVal U i) : T = U := by sorry

theorem first_color (T : SYT s) (hi : i.val = 0) : colVal T i = 0 := by sorry

/-- The graph on standard tableaux given by admissible adjacent swaps is connected. -/
theorem connected (p : SYT s → Prop) (hn : ∃ T, p T)
    (hc : ∀ T U : SYT s, ∀ i j : Fin k, i.val + 1 = j.val →
      U.val = T.val.trans (Equiv.swap i j) → p T → p U) (V : SYT s) : p V := by sorry

variable (R : YoungSystem k)

abbrev Y (s : Shape k) := rep (complexify R.rho s)

def D (i : Fin k) (v : SYT s → ℂ) (T : SYT s) := (colVal T i : ℂ) * v T

def e (T : SYT s) : SYT s → ℂ := fun U => if U = T then 1 else 0

theorem D_zero (hi : i.val = 0) (v : SYT s → ℂ) : D i v = 0 := by sorry

theorem D_e (i : Fin k) (T : SYT s) : D i (e T) = (colVal T i : ℂ) • e T := by sorry

theorem adjacent_action (h : i.val + 1 = j.val) (v : SYT s → ℂ) (U : SYT s) :
    Y R s (Equiv.swap i j) v U = ∑ T, (generator s i j U T : ℂ) * v T := by sorry

theorem jucys_entry (h : i.val + 1 = j.val) (U T : SYT s) :
    ((colVal U j : ℂ) - colVal T i) * (generator s i j U T : ℂ) = if U = T then 1 else 0 := by sorry

theorem jucys (h : i.val + 1 = j.val) (v : SYT s → ℂ) :
    D j (Y R s (Equiv.swap i j) v) = Y R s (Equiv.swap i j) (D i v) + v := by sorry

theorem jucys_step (h : i.val + 1 = j.val) (v : SYT s → ℂ) :
    D j v = Y R s (Equiv.swap i j) (D i (Y R s (Equiv.swap i j) v)) +
      Y R s (Equiv.swap i j) v := by sorry

theorem D_induction (P : Fin k → Prop) (h0 : ∀ i, i.val = 0 → P i)
    (h1 : ∀ i j : Fin k, i.val + 1 = j.val → P i → P j) (i : Fin k) : P i := by sorry

theorem D_mem (W : Subrepresentation (Y R s)) (i : Fin k) :
    ∀ v, v ∈ W.toSubmodule → D i v ∈ W.toSubmodule := by sorry

theorem D_intertwine (f : (Y R s).Equiv (Y R t)) (i : Fin k) :
    ∀ v, f (D i v) = D i (f v) := by sorry

theorem inequivalent (hne : s ≠ t) : ¬ Nonempty ((Y R s).Equiv (Y R t)) := by sorry

theorem extract (W : Subrepresentation (Y R s)) (T : SYT s) (v : SYT s → ℂ)
    (hv : v ∈ W.toSubmodule) (hT : v T ≠ 0) : e T ∈ W.toSubmodule := by sorry

theorem propagate (W : Subrepresentation (Y R s)) (T U : SYT s) (i j : Fin k)
    (h : i.val + 1 = j.val) (he : U.val = T.val.trans (Equiv.swap i j))
    (hT : e T ∈ W.toSubmodule) : e U ∈ W.toSubmodule := by sorry

theorem irreducible (s : Shape k) : (Y R s).IsIrreducible := by sorry

theorem young_family : OrthogonalFamily (complexify R.rho) := by sorry

theorem young_qft_rows : fourier R * (fourier R)ᵀ = 1 := by sorry

theorem young_qft_columns_of_card
    (h : Fintype.card (FourierLabel k) = Fintype.card (Perm k)) :
    (fourier R)ᵀ * fourier R = 1 := by sorry

end FourierSchur.YoungIrrep

end
end

-- Stabilizer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # From adjacent exchanges to the entire word stabilizer

A descent of the inverse permutation must occur within a constant-letter
block of the sorted word. Multiplication on the left by the corresponding
adjacent swap strictly decreases the inversion count. This gives an induction
principle for the stabilizer and proves the full fixed-vector equation. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Stabilizer
open FourierSchur.Tableaux
open scoped Classical

variable {k d : ℕ} {s : Shape k}

def inversions (g : Perm k) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun p => g p.1 < g p.2 ∧ p.2 < p.1

theorem mem_inversions {g : Perm k} {x y : Fin k} :
    (x,y) ∈ inversions g ↔ g x < g y ∧ y < x := by sorry

theorem decrease (g : Perm k) (i j : Fin k) (h : i.val + 1 = j.val)
    (hd : g⁻¹ j < g⁻¹ i) :
    inversions (Equiv.swap i j * g) ⊂ inversions g := by sorry

/-- Induction on the generators of the sorted-word stabilizer. -/
theorem generated (m : Word k d) (hm : Monotone m) (P : Perm k → Prop)
    (one : P 1) (step : ∀ i j : Fin k, i.val + 1 = j.val → m i = m j →
      ∀ a : Perm k, P a → P (Equiv.swap i j * a))
    (g : Perm k) (hg : m ∘ (g⁻¹ : Perm k) = m) : P g := by sorry

/-- The adjacent (B.1) generator equations imply invariance under every
permutation fixing the sorted word, including the empty word. -/
theorem promote (R : YoungSystem k) (m : Word k d) (hm : Monotone m)
    (x : SYT s → ℝ)
    (hx : ∀ i j : Fin k, i.val + 1 = j.val → m i = m j →
      ∀ T, (∑ U, generator s i j T U * x U) = x T)
    (g : Perm k) (hg : m ∘ (g⁻¹ : Perm k) = m) (T : SYT s) :
    (∑ U, R.rho s g T U * x U) = x T := by sorry

end FourierSchur.Stabilizer

end
end

-- Fixed Space
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The equal-letter fixed space, including the vanishing of columns
supported on non-semistandard markings. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Tableaux
namespace FourierSchur.FixedSpace

variable {k d : ℕ} {s : Shape k} {m : Word k d} {x y : SYT s → ℂ}

def Invariant (m : Word k d) (x : SYT s → ℂ) : Prop :=
  ∀ i j : Fin k, i.val + 1 = j.val → m i = m j → ∀ U : SYT s,
    (∑ T, x T * (generator s i j T U : ℂ)) = x U

theorem linear (hx : Invariant m x) (hy : Invariant m y) (a : ℂ) :
    Invariant m (fun T => x T - a * y T) := by sorry

theorem of_representation (R : YoungSystem k)
    (hx : ∀ h : Perm k, m ∘ (h⁻¹ : Perm k) = m →
      ∀ T, (∑ U, (R.rho s h T U : ℂ) * x U) = x T) : Invariant m x := by sorry

theorem from_positive {R : YoungSystem k} {G : SSYT s d} (v : Positive R G) :
    Invariant (letters G) (fun T => (v.coeff T : ℂ)) := by sorry

theorem vertical_zero (hx : Invariant m x) (T : SYT s) {i j : Fin k}
    (h : i.val + 1 = j.val) (hm : m i = m j) (hb : ¬CanSwap T i j)
    (ha : axial T i j = -1) : x T = 0 := by sorry

theorem exchange_zero (hx : Invariant m x) (U T : SYT s) {i j : Fin k}
    (h : i.val + 1 = j.val) (hm : m i = m j)
    (hs : U.val = T.val.trans (Equiv.swap i j)) (hu : x U = 0) : x T = 0 := by sorry

theorem letters_eq (hm : Monotone m) (G : SSYT s d) (T : SYT s)
    (he : m ∘ T.val = G.val) : letters G = m := by sorry

theorem propagate (hx : Invariant m x) (hm : Monotone m) (U T : SYT s)
    (h : m ∘ U.val = m ∘ T.val) : x U = 0 ↔ x T = 0 := by sorry

theorem detected (hx : Invariant m x) (hm : Monotone m) (T : SYT s)
    (ht : x T ≠ 0) : ∃ G : SSYT s d, letters G = m ∧ Refines G T := by sorry

/-- The component on a refinement fibre is forced by one coefficient. -/
theorem fibre_zero {R : YoungSystem k} (hm : Monotone m) (hx : Invariant m x)
    (G : SSYT s d) (v : Positive R G) (he : letters G = m)
    (horth : (∑ T, (v.coeff T : ℂ) * x T) = 0)
    (T : SYT s) (ht : Refines G T) : x T = 0 := by sorry

theorem separates (R : YoungSystem k) (V : ∀ G : SSYT s d, Positive R G)
    (hm : Monotone m) (hx : Invariant m x) (hy : Invariant m y)
    (hh : ∀ G : SSYT s d, letters G = m →
      ∑ U, ((V G).coeff U : ℂ) * x U = ∑ U, ((V G).coeff U : ℂ) * y U) :
    x = y := by sorry

end FourierSchur.FixedSpace

end
end

-- Young Form
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma B.1 via the adjacent-transposition presentation. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.YoungForm
open Tableaux Matrix Orthogonality
variable {k : ℕ}

def simple (s : Shape k) (i : ℕ) : Matrix (SYT s) (SYT s) ℝ :=
  if h : i + 1 < k then generator s ⟨i,by omega⟩ ⟨i+1,h⟩ else 1

theorem simple_eq (s : Shape k) {i j : Fin k} (h : i.val + 1 = j.val) :
    simple s i.val = generator s i j := by sorry

theorem relations (s : Shape k) : TypeA.Relations k (simple s) := by sorry

theorem exists_rep (s : Shape k) :
    ∃ ρ : Perm k →* Matrix (SYT s) (SYT s) ℝ,
      ∀ i j : Fin k, i.val + 1 = j.val → ρ (Equiv.swap i j) = generator s i j := by sorry

theorem rep_inverse {s : Shape k} (ρ : Perm k →* Matrix (SYT s) (SYT s) ℝ)
    (hρ : ∀ i j : Fin k, i.val + 1 = j.val → ρ (Equiv.swap i j) = generator s i j)
    (g : Perm k) : ρ g⁻¹ = (ρ g)ᵀ := by sorry

/-- A simultaneous choice for every shape, including k = 0. -/
def young (k : ℕ) : YoungSystem k where
  rho s := (exists_rep s).choose
  inverse s g T U := congrArg (fun M : Matrix (SYT s) (SYT s) ℝ => M T U)
    (rep_inverse _ (exists_rep s).choose_spec g)
  adjacent s := (exists_rep s).choose_spec

theorem lemma_B_1 (k : ℕ) :
    ∃ ρ : ∀ a : Shape k, Perm k →* Matrix (SYT a) (SYT a) ℝ,
      (∀ a g, ρ a g⁻¹ = (ρ a g)ᵀ) ∧
      (∀ a (i j : Fin k), i.val + 1 = j.val → ρ a (Equiv.swap i j) = generator a i j) := by sorry

end FourierSchur.YoungForm

end
end

-- Identification
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! From the local Young equations to the full coset decoder and its
physical input/output coefficient convention. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Tableaux FourierSchur.SchurBasis
namespace FourierSchur.Identification

variable {k d : ℕ} (R : YoungSystem k)
    (V : ∀ (s : Shape k) (G : SSYT s d), Positive R G)

theorem separation : Separates R V := by sorry

theorem coset_coeff (m : Coset.Sorted k (Fin d)) (g : Perm k)
    (x : Word k d → ℂ) :
    (∑ i, (coset k d (m.val,g) i : ℂ) * x i) = Coset.fullJ x m g := by sorry

theorem action_formula (x : Word k d → ℂ) (l : SchurLabel k d) :
    (∑ i, (GateBounds.schurEntry R (fun {_} => V _) l i : ℂ) * x i) =
      schur R V x l := by sorry

theorem schur_isometry (h : Irreps R) (hc : Complete R) (x y : Word k d → ℂ) :
    Coset.ip (schur R V x) (schur R V y) = Coset.ip x y := by sorry

theorem schur_inversion (h : Irreps R) (hc : Complete R) (x : Word k d → ℂ) :
    ∑ l, schur R V x l • schurBasis R V h hc l = x := by sorry

end FourierSchur.Identification

end
end

-- Positive
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Existence and uniqueness in the positive phase convention in (2.6). -/
set_option autoImplicit false
open scoped Classical
open FourierSchur.Tableaux
noncomputable section
namespace FourierSchur.PositiveRefinement

variable {k d : ℕ} {s : Shape k} (R : YoungSystem k) (G : SSYT s d)

theorem positive_exists : Nonempty (Positive R G) := by sorry

def canonical : Positive R G := Classical.choice (positive_exists R G)

theorem unique_coeff (u v : Positive R G) : u.coeff = v.coeff := by sorry

end FourierSchur.PositiveRefinement

end
end

-- Schur Assembly
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Assemble the exact label-level statements from the independent Coxeter,
irreducibility, Fourier, coset and fixed-space arguments. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SchurAssembly
open scoped Classical Matrix
open Tableaux SchurBasis
variable {k d : ℕ} (R : YoungSystem k)

theorem irreps : Irreps R := by sorry

/-- The height-d promise for Algorithm 4.1 follows from local invariance
and column strictness alone. No positive vector or completeness assumption
occurs in the result. -/
theorem support (ψ : Word k d → ℂ) (m : Coset.Sorted k (Fin d)) (a : Shape k)
    (ha : d < height a) (T P : SYT a) :
    Coset.fourier (action R) (Coset.fullJ ψ m) a T P = 0 := by sorry

/-- The actual Young matrices satisfy row orthonormality without a
classification or dimension assumption. -/
theorem young_rows (k : ℕ) :
    fourier (YoungForm.young k) * (fourier (YoungForm.young k))ᵀ = 1 := by sorry

end FourierSchur.SchurAssembly

end
end

-- Young Complete
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A dimension proof for Young's family. Partition diagrams separate
conjugacy classes. Pushing the character orthogonality identity through
that indexing gives the degree sum without invoking classification. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.YoungComplete
open Tableaux Orthogonality

section Partitions

variable {k : ℕ}
def heightAt (m : Multiset ℕ) (i : ℕ) := m.countP (i < ·)

theorem ht_le (m : Multiset ℕ) (i : ℕ) : heightAt m i ≤ m.sum := by sorry

theorem ht_anti (m : Multiset ℕ) {i j : ℕ} (h : i ≤ j) : heightAt m j ≤ heightAt m i := by sorry

theorem sum_ht (m : Multiset ℕ) (h : m.sum ≤ k) :
    (∑ i : Fin k, heightAt m i.val) = m.sum := by sorry

theorem ht_count (m : Multiset ℕ) (i : ℕ) :
    heightAt m i = heightAt m (i+1) + m.count (i+1) := by sorry

def cells (p : Nat.Partition k) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun c => c.2.val < heightAt p.parts c.1.val

theorem cells_card (p : Nat.Partition k) : (cells p).card = k := by sorry

def diagram (p : Nat.Partition k) : Shape k :=
  ⟨cells p,cells_card p,by
    intro b a hab hb
    change b ∈ cells p at hb
    change a ∈ cells p
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hab.2
      (lt_of_lt_of_le (Finset.mem_filter.mp hb).2 (ht_anti p.parts hab.1))⟩⟩

theorem diagram_injective : Function.Injective (diagram (k := k)) := by sorry

def classIdx (g : Perm k) : Shape k :=
  diagram ⟨g.partition.parts, g.partition.parts_pos,
    g.partition.parts_sum.trans (Fintype.card_fin k)⟩

theorem classIdx_inj {g h : Perm k} (he : classIdx g = classIdx h) : IsConj g h := by sorry

end Partitions

section Table

variable {k : ℕ}
    (ρ : ∀ s : Shape k, Perm k →* Matrix (SYT s) (SYT s) ℂ)

def A : Matrix (Shape k) (Perm k) ℂ := Matrix.of fun s g =>
  (Fintype.card (Perm k) : ℂ)⁻¹ * Matrix.trace (ρ s g)

def B : Matrix (Perm k) (Shape k) ℂ := Matrix.of fun g s =>
  star (Matrix.trace (ρ s g))

theorem trace_sum (a b : Shape k) :
    (A ρ * B ρ) a b =
      ∑ i : SYT a, ∑ j : SYT b, (Fintype.card (Perm k) : ℂ)⁻¹ *
        ∑ g, ρ a g i i * star (ρ b g j j) := by sorry

theorem trace_right (h : OrthogonalFamily ρ) (hn : ∀ a : Shape k, Nonempty (SYT a)) :
    A ρ * B ρ = 1 := by sorry

def D (k : ℕ) : Matrix (Perm k) (Shape k) ℂ :=
  Matrix.of fun g a => if classIdx g = a then 1 else 0

def C : Matrix (Shape k) (Shape k) ℂ :=
  Matrix.of fun a b => B ρ (Function.invFun classIdx a) b

theorem trace_factors : B ρ = D k * C ρ := by sorry

theorem trace_projection (h : OrthogonalFamily ρ) (hn : ∀ a : Shape k, Nonempty (SYT a)) :
    B ρ * A ρ * D k = D k := by sorry

theorem class_one (g : Perm k) : classIdx g = classIdx 1 ↔ g = 1 := by sorry

theorem degree_sum (h : OrthogonalFamily ρ) (hn : ∀ a : Shape k, Nonempty (SYT a)) :
    (∑ a : Shape k, Fintype.card (SYT a) ^ 2) = Fintype.card (Perm k) := by sorry

end Table

section Young
variable {k : ℕ} (R : YoungSystem k)

theorem label_count (k : ℕ) :
    Fintype.card (FourierLabel k) = Fintype.card (Perm k) := by sorry

theorem young_unitary : fourier R * (fourier R)ᵀ = 1 ∧ (fourier R)ᵀ * fourier R = 1 := by sorry

theorem young_gram :
    qft (complexify R.rho) * (qft (complexify R.rho))ᴴ = 1 ∧
    (qft (complexify R.rho))ᴴ * qft (complexify R.rho) = 1 := by sorry

theorem young_inverse (x : Perm k → ℂ) :
    (qft (complexify R.rho))ᴴ *ᵥ (qft (complexify R.rho) *ᵥ x) = x := by sorry

theorem coherent_gram {m : ℕ} (S : ∀ i : Fin (m+1), YoungSystem i.val) :
    let Q := Matrix.blockDiagonal' (fun i => qft (complexify (S i).rho))
    Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 := by sorry

theorem concrete_gram (k : ℕ) :
    let Q := qft (complexify (YoungForm.young k).rho)
    Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 := by sorry

end Young
end FourierSchur.YoungComplete

end
end

-- Canonical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact realization of (2.3)–(2.6). All representations and
positive refinements in this file are constructed. -/
set_option autoImplicit false
open scoped Classical
open FourierSchur.Tableaux FourierSchur.SchurBasis
noncomputable section
namespace FourierSchur.Canonical
variable {k d : ℕ}

def vectors (s : Shape k) (G : SSYT s d) : Positive (YoungForm.young k) G :=
  PositiveRefinement.canonical _ G

theorem complete (k : ℕ) : Complete (YoungForm.young k) := by sorry

def transform (x : Word k d → ℂ) : SchurLabel k d → ℂ :=
  schur (YoungForm.young k) vectors x

def basis (l : SchurLabel k d) : Word k d → ℂ :=
  schurBasis (YoungForm.young k) vectors (SchurAssembly.irreps _) (complete k) l

theorem phase_convention (l : SchurLabel k d) :
    Coset.fourier (action (YoungForm.young k)) (Coset.fullJ (basis l) (μ l.2.1)) =
      Coset.column l.1 (coeff _ (vectors l.1 l.2.1)) l.2.2 := by sorry

theorem orthonormal (l r : SchurLabel k d) :
    Coset.ip (basis l) (basis r) = if l = r then 1 else 0 := by sorry

theorem decode (l r : SchurLabel k d) :
    transform (basis l) r = if r = l then 1 else 0 := by sorry

theorem inversion (x : Word k d → ℂ) : ∑ l, transform x l • basis l = x := by sorry

theorem inner (x y : Word k d → ℂ) :
    Coset.ip (transform x) (transform y) = Coset.ip x y := by sorry

theorem coefficients (x : Word k d → ℂ) (l : SchurLabel k d) :
    (∑ i, (GateBounds.schurEntry (YoungForm.young k) (fun {_} => vectors _) l i : ℂ) * x i) =
      transform x l := by sorry

theorem schur_bijective :
    Function.Bijective (transform (k := k) (d := d)) := by sorry

end FourierSchur.Canonical

end
end
