import Reference.Foundations.GateBounds
import Reference.Foundations.CircuitModel
import Reference.Foundations.MatrixMultiplication
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RepresentationTheory.Character
import Mathlib.Analysis.Calculus.Deriv.ZPow

-- Slot Blocks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The symmetric-group decomposition in (B.2). Arbitrary letter matrices
act on the semistandard index and leave the standard index untouched. -/
set_option autoImplicit false
open scoped Classical
noncomputable section
open FourierSchur.Tableaux FourierSchur.SchurBasis
namespace FourierSchur.SlotBlocks

variable {k d : ℕ} {s t : Shape k}
abbrev words (k d : ℕ) := Word k d → ℂ
abbrev labels (k d : ℕ) := SchurLabel k d → ℂ
abbrev Y (s : Shape k) := YoungIrrep.Y (YoungForm.young k) s

def S (k d : ℕ) : words k d ≃ₗ[ℂ] labels k d :=
  schurEquiv (YoungForm.young k) Canonical.vectors (SchurAssembly.irreps _)
    (Canonical.complete k) (Identification.separation _ _)

def slots (g : Perm k) (x : words k d) : words k d := fun w => x (w ∘ g)

def readBlock (G : SSYT s d) : labels k d →ₗ[ℂ] (SYT s → ℂ) where
  toFun x P := x ⟨s,G,P⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem slot_action (g : Perm k) (x : words k d) (G : SSYT s d) :
    readBlock G (S k d (slots g x)) = Y s g (readBlock G (S k d x)) := by sorry

def oneBlock (G : SSYT s d) (v : SYT s → ℂ) (l : SchurLabel k d) : ℂ :=
  if h : l.1 = s then
    if (h ▸ l.2.1 : SSYT s d) = G then v (h ▸ l.2.2) else 0
  else 0

def injectBlock (G : SSYT s d) : (SYT s → ℂ) →ₗ[ℂ] labels k d where
  toFun := oneBlock G
  map_add' v w := by
    funext l
    rcases l with ⟨a,H,P⟩
    by_cases h : a = s
    · subst a
      by_cases h' : H = G <;> simp [oneBlock,h']
    · simp [oneBlock,h]
  map_smul' c v := by
    funext l
    rcases l with ⟨a,H,P⟩
    by_cases h : a = s
    · subst a
      by_cases h' : H = G <;> simp [oneBlock,h']
    · simp [oneBlock,h]

theorem read_self (G : SSYT s d) (v : SYT s → ℂ) :
    readBlock G (injectBlock G v) = v := by sorry

theorem read_distinct (G H : SSYT s d) (hne : H ≠ G) (v : SYT s → ℂ) :
    readBlock H (injectBlock G v) = 0 := by sorry

theorem read_other (G : SSYT s d) (H : SSYT t d) (hne : t ≠ s) (v : SYT s → ℂ) :
    readBlock H (injectBlock G v) = 0 := by sorry

def liftBlock (G : SSYT s d) : (SYT s → ℂ) →ₗ[ℂ] words k d :=
  (S k d).symm.toLinearMap.comp (injectBlock G)

theorem apply_lift (G : SSYT s d) (v : SYT s → ℂ) :
    S k d (liftBlock G v) = injectBlock G v := by sorry

theorem lift_slots (G : SSYT s d) (g : Perm k) (v : SYT s → ℂ) :
    liftBlock G (Y s g v) = slots g (liftBlock G v) := by sorry

def tensor (k : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) : words k d →ₗ[ℂ] words k d :=
  (Matrix.of (fun x y : Word k d => Branching.tensorPower U x y)).toLin'

theorem tensor_slots (U : Matrix (Fin d) (Fin d) ℂ) (g : Perm k) (x : words k d) :
    tensor k U (slots g x) = slots g (tensor k U x) := by sorry

def component (U : Matrix (Fin d) (Fin d) ℂ) (G : SSYT s d) (H : SSYT t d) :
    (Y s).IntertwiningMap (Y t) where
  toLinearMap := (readBlock H).comp ((S k d).toLinearMap.comp
      ((tensor k U).comp (liftBlock G)))
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    change readBlock H (S k d (tensor k U (liftBlock G (Y s g v)))) =
      Y t g (readBlock H (S k d (tensor k U (liftBlock G v))))
    rw [lift_slots, tensor_slots, slot_action]

theorem no_mixing (U : Matrix (Fin d) (Fin d) ℂ) (G : SSYT s d) (H : SSYT t d)
    (hne : s ≠ t) (v : SYT s → ℂ) :
    readBlock H (S k d (tensor k U (liftBlock G v))) = 0 := by sorry

theorem multiplicity_action (U : Matrix (Fin d) (Fin d) ℂ) (G H : SSYT s d) :
    ∃ c : ℂ, ∀ v : SYT s → ℂ,
      readBlock H (S k d (tensor k U (liftBlock G v))) = c • v := by sorry

end FourierSchur.SlotBlocks

end
end

-- Letter Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Letter action on arbitrary Schur superpositions. The coefficients are
independent of the standard tableau. -/
set_option autoImplicit false
open scoped Classical
open FourierSchur.Tableaux FourierSchur.SlotBlocks
noncomputable section
namespace FourierSchur.LetterAction

variable {k d : ℕ} {s t : Shape k}

theorem decomposition (x : words k d) :
    ∑ a : Shape k, ∑ G : SSYT a d, liftBlock G (readBlock G (S k d x)) = x := by sorry

def matrix (s : Shape k) (U : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (SSYT s d) (SSYT s d) ℂ :=
  Matrix.of fun H G => Classical.choose (multiplicity_action U G H)

theorem action (U : Matrix (Fin d) (Fin d) ℂ) (x : words k d) (H : SSYT s d) (P : SYT s) :
    Canonical.transform (tensor k U x) ⟨s,H,P⟩ =
      ∑ G : SSYT s d, matrix s U H G * Canonical.transform x ⟨s,G,P⟩ := by sorry

theorem width_preserved (U : Matrix (Fin d) (Fin d) ℂ) (x : words k d) (w : ℕ)
    (h : ∀ l : SchurLabel k d, w < width l.1 → Canonical.transform x l = 0) :
    ∀ l : SchurLabel k d, w < width l.1 → Canonical.transform (tensor k U x) l = 0 := by sorry

end FourierSchur.LetterAction

end
end

-- Double Centralizer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The commutant of the slot action, Lemma B.3

The matrix coefficients of tensor powers, considered as functions on
pairs of words, contain the constant one and are closed under pointwise
products. Their common fibers are exactly the simultaneous slot orbits.
Finite interpolation therefore gives every matrix commuting with slots.
-/
set_option autoImplicit false
open scoped Classical
open FourierSchur.Tableaux FourierSchur.SlotBlocks
noncomputable section
namespace FourierSchur.DoubleCentralizer

section Interpolate
variable {A I : Type*} (F : A → I → ℂ)

theorem shifted_sum (s : Finset I) (c f g : I → ℂ) (z : ℂ) :
    ∑ i ∈ s, (c i * (f i - z)) * g i =
      (∑ i ∈ s, c i * (f i * g i)) - z * ∑ i ∈ s, c i * g i := by sorry

/-- Finite interpolation in dual form. Each induction step kills one
sample by subtracting its value times the constant function. -/
theorem interpolate (hone : ∃ a, ∀ i, F a i = 1)
    (hmul : ∀ a b, ∃ e, ∀ i, F e i = F a i * F b i)
    (f : I → ℂ) (hsep : ∀ i j, (∀ a, F a i = F a j) → f i = f j)
    (s : Finset I) (c : I → ℂ) (hc : ∀ a, ∑ i ∈ s, c i * F a i = 0) :
    ∑ i ∈ s, c i * f i = 0 := by sorry

end Interpolate

variable {k d : ℕ}

abbrev LetterMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Operator (k d : ℕ) := Module.End ℂ (words k d)
abbrev Pair (k d : ℕ) := Word k d × Word k d

def probe (M : LetterMatrix d) (p : Pair k d) : ℂ :=
  Branching.tensorPower M p.1 p.2

theorem probe_one (k d : ℕ) : ∃ M : LetterMatrix d, ∀ p : Pair k d, probe M p = 1 := by sorry

theorem probe_product (k : ℕ) (A B : LetterMatrix d) :
    ∃ M : LetterMatrix d, ∀ p : Pair k d, probe M p = probe A p * probe B p := by sorry

def pairWord (p : Pair k d) : Fin k → Fin d × Fin d := fun i => (p.1 i, p.2 i)

def countProbe (z : Fin d × Fin d) : LetterMatrix d :=
  Matrix.of fun i j => if (i,j) = z then 2 else 1

theorem probe_count (p : Pair k d) (z : Fin d × Fin d) :
    probe (countProbe z) p = (2 : ℂ) ^ Fintype.card {i // pairWord p i = z} := by sorry

/-- Equality of all monomials forces equality of each letter-pair
multiplicity. Permuting within fibers then gives one common slot permutation. -/
theorem orbit_of_monomials (p q : Pair k d)
    (h : ∀ M : LetterMatrix d, probe M p = probe M q) :
    ∃ g : Perm k, p.1 ∘ g = q.1 ∧ p.2 ∘ g = q.2 := by sorry

def SlotCommutant (T : Operator k d) : Prop :=
  ∀ (g : Perm k) (x : words k d), T (slots g x) = slots g (T x)

theorem slot_single (g : Perm k) (y : Word k d) :
    slots g (Pi.single (y ∘ g) (1 : ℂ)) = Pi.single y 1 := by sorry

theorem entry_invariant {T : Operator k d} (hT : SlotCommutant T) (g : Perm k)
    (x y : Word k d) :
    LinearMap.toMatrix' T (x ∘ g) (y ∘ g) = LinearMap.toMatrix' T x y := by sorry

def dualEntry (f : Operator k d →ₗ[ℂ] ℂ) (x y : Word k d) : ℂ :=
  f (Matrix.single x y (1 : ℂ)).toLin'

theorem dual_expansion (f : Operator k d →ₗ[ℂ] ℂ) (T : Operator k d) :
    f T = ∑ x, ∑ y, dualEntry f x y * LinearMap.toMatrix' T x y := by sorry

theorem tensor_expansion (k : ℕ) (f : Operator k d →ₗ[ℂ] ℂ) (M : LetterMatrix d) :
    f (tensor k M) = ∑ x, ∑ y, dualEntry f x y * ∏ i : Fin k, M (x i) (y i) := by sorry

theorem annihilator_commutant {T : Operator k d} (hT : SlotCommutant T)
    (f : Operator k d →ₗ[ℂ] ℂ) (hf : ∀ M : LetterMatrix d, f (tensor k M) = 0) : f T = 0 := by sorry

def unitarySpan (k d : ℕ) : Submodule ℂ (Operator k d) :=
  Submodule.span ℂ (Set.range fun U : unitary (LetterMatrix d) => tensor k U.val)

theorem commutant_unitary_span {T : Operator k d} (hT : SlotCommutant T) :
    T ∈ unitarySpan k d := by sorry

end FourierSchur.DoubleCentralizer

end
end

-- Highest Weight
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The multiplicity action in (B.2) extends to the full matrix monoid.
We use the upper-triangular Borel with rows and letters numbered from zero. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Tableaux FourierSchur.SlotBlocks FourierSchur.LetterAction
open Matrix ComplexConjugate
namespace FourierSchur.HighestWeight

variable {k d : ℕ} {s : Shape k}
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def powerMatrix (k : ℕ) (U : Mat d) : Matrix (Word k d) (Word k d) ℂ :=
  Matrix.of (Branching.tensorPower U)

theorem powerMatrix_diagonal (k : ℕ) (v : Fin d → ℂ) :
    powerMatrix k (diagonal v) = diagonal (fun w => ∏ i, v (w i)) := by sorry

theorem powerMatrix_one (k d : ℕ) : powerMatrix k (1 : Mat d) = 1 := by sorry

theorem powerMatrix_mul (k : ℕ) (U V : Mat d) :
    powerMatrix k (U * V) = powerMatrix k U * powerMatrix k V := by sorry

theorem powerMatrix_adjoint (k : ℕ) (U : Mat d) :
    powerMatrix k Uᴴ = (powerMatrix k U)ᴴ := by sorry

theorem tensor_eq (k : ℕ) (U : Mat d) :
    tensor k U = (powerMatrix k U).toLin' := by sorry

theorem tensor_one (k d : ℕ) (x : words k d) : tensor k (1 : Mat d) x = x := by sorry

theorem tensor_mul (k : ℕ) (U V : Mat d) (x : words k d) :
    tensor k (U*V) x = tensor k U (tensor k V x) := by sorry

theorem entry (U : Mat d) (G H : SSYT s d) (P : SYT s) :
    Canonical.transform (tensor k U (Canonical.basis ⟨s,G,P⟩)) ⟨s,H,P⟩ =
      matrix s U H G := by sorry

theorem inner_entry (U : Mat d) (G H : SSYT s d) (P : SYT s) :
    Coset.ip (Canonical.basis ⟨s,H,P⟩) (tensor k U (Canonical.basis ⟨s,G,P⟩)) =
      matrix s U H G := by sorry

theorem matrix_one (s : Shape k) (d : ℕ) : matrix s (1 : Mat d) = 1 := by sorry

theorem matrix_mul (s : Shape k) (U V : Mat d) :
    matrix s (U * V) = matrix s U * matrix s V := by sorry

theorem matrix_adjoint (s : Shape k) (U : Mat d) :
    matrix s Uᴴ = (matrix s U)ᴴ := by sorry

def monoidRep (s : Shape k) (d : ℕ) : Representation ℂ (Mat d) (SSYT s d → ℂ) where
  toFun U := (matrix s U).toLin'
  map_one' := by rw [matrix_one, toLin'_one]; rfl
  map_mul' U V := by rw [matrix_mul, toLin'_mul]; rfl

def unitaryRep (s : Shape k) (d : ℕ) :
    Representation ℂ (unitary (Mat d)) (SSYT s d → ℂ) where
  toFun U := (matrix s U.val).toLin'
  map_one' := (monoidRep s d).map_one
  map_mul' U V := (monoidRep s d).map_mul U.val V.val

theorem matrix_unitary (s : Shape k) (U : unitary (Mat d)) :
    matrix s U.val ∈ unitary (Matrix (SSYT s d) (SSYT s d) ℂ) := by sorry

/-- Multiplicities of the individual letters. -/
def weight (G : SSYT s d) (j : Fin d) : ℕ :=
  (Finset.univ.filter (fun c => G.val c = j)).card

/-- Row lengths padded with zeros up to the ambient alphabet size. -/
def shapeWeight (s : Shape k) (d : ℕ) (i : Fin d) : ℕ :=
  (Finset.univ.filter (fun c : Cell s => (row c).val = i.val)).card

/-- The row-filled semistandard tableau. -/
def highest (s : Shape k) (hd : height s ≤ d) : SSYT s d :=
  ⟨fun c => ⟨(row c).val, lt_of_lt_of_le
    (show (row c).val < height s from Finset.le_sup
      (f := fun z : Fin k × Fin k => z.1.val + 1) c.property) hd⟩,
    fun _ _ h => h.1, fun _ _ _ h => h⟩

theorem highest_weight (s : Shape k) (hd : height s ≤ d) :
    weight (highest s hd) = shapeWeight s d := by sorry

theorem weight_sum (G : SSYT s d) : ∑ i, weight G i = k := by sorry

theorem weight_first (G : SSYT s d) (j : Fin d) :
    ∑ i ∈ Finset.Iic j, weight G i =
      (Finset.univ.filter (fun c => G.val c ≤ j)).card := by sorry

/-- Every other weight is below the shape in dominance order. -/
theorem weight_dominance (G : SSYT s d) (j : Fin d) :
    ∑ i ∈ Finset.Iic j, weight G i ≤ ∑ i ∈ Finset.Iic j, shapeWeight s d i := by sorry

theorem shapeWeight_antitone (s : Shape k) (d : ℕ) : Antitone (shapeWeight s d) := by sorry

theorem label_degree (G : SSYT s d) :
    ∑ c, (G.val c).val = ∑ i, weight G i * i.val := by sorry

theorem degree_min (G : SSYT s d) :
    ∑ c : Cell s, (row c).val ≤ ∑ c, (G.val c).val := by sorry

theorem degree_strict (G : SSYT s d) (hd : height s ≤ d) (h : G ≠ highest s hd) :
    ∑ c : Cell s, (row c).val < ∑ c, (G.val c).val := by sorry

theorem unique_highest (G : SSYT s d) (hd : height s ≤ d)
    (h : weight G = shapeWeight s d) : G = highest s hd := by sorry

theorem basis_support (G : SSYT s d) (P : SYT s) (x : Word k d)
    (hx : Canonical.basis ⟨s,G,P⟩ x ≠ 0) : Coset.sort x = SchurBasis.μ G := by sorry

theorem word_reindex (G : SSYT s d) (x : Word k d)
    (h : Coset.sort x = SchurBasis.μ G) :
    ∃ e : Cell s ≃ Fin k, ∀ c, x (e c) = G.val c := by sorry

theorem basis_degree (G : SSYT s d) (P : SYT s) (x : Word k d)
    (hx : Canonical.basis ⟨s,G,P⟩ x ≠ 0) :
    ∑ i, (x i).val = ∑ c, (G.val c).val := by sorry

theorem basis_monomial (G : SSYT s d) (P : SYT s) (x : Word k d)
    (hx : Canonical.basis ⟨s,G,P⟩ x ≠ 0) (v : Fin d → ℂ) :
    ∏ i, v (x i) = ∏ j, v j ^ weight G j := by sorry

theorem diagonal_basis (G : SSYT s d) (P : SYT s) (v : Fin d → ℂ) :
    tensor k (diagonal v) (Canonical.basis ⟨s,G,P⟩) =
      (∏ j, v j ^ weight G j) • Canonical.basis ⟨s,G,P⟩ := by sorry

theorem matrix_diagonal (s : Shape k) (v : Fin d → ℂ) :
    matrix s (diagonal v) = diagonal (fun G => ∏ j, v j ^ weight G j) := by sorry

/-- A nonconstant upper-triangular transition strictly lowers the sum of
the zero-based letters. -/
theorem upper_power {U : Mat d} (hu : U.IsUpperTriangular) (x y : Word k d)
    (h : ∑ i, (y i).val ≤ ∑ i, (x i).val) :
    powerMatrix k U x y = powerMatrix k (diagonal U.diag) x y := by sorry

theorem upper_entry {U : Mat d} (hu : U.IsUpperTriangular) (G H : SSYT s d)
    (h : ∑ i, weight G i * i.val ≤ ∑ i, weight H i * i.val) :
    matrix s U H G = matrix s (diagonal U.diag) H G := by sorry

def e (G : SSYT s d) : SSYT s d → ℂ := Pi.single G 1

theorem e_ne_zero (G : SSYT s d) : e G ≠ 0 := by sorry

theorem diagonal_action (G : SSYT s d) (v : Fin d → ℂ) :
    monoidRep s d (diagonal v) (e G) = (∏ i, v i ^ weight G i) • e G := by sorry

theorem rep_e (s : Shape k) (U : Mat d) (G H : SSYT s d) :
    monoidRep s d U (e G) H = matrix s U H G := by sorry

theorem upper_top {U : Mat d} (hu : U.IsUpperTriangular) (G : SSYT s d)
    (hmin : ∀ H : SSYT s d, ∑ c, (G.val c).val ≤ ∑ c, (H.val c).val) :
    monoidRep s d U (e G) = monoidRep s d (diagonal U.diag) (e G) := by sorry

/-- The row-filled line is a Borel eigenline, including singular upper-triangular matrices. -/
theorem highest_line {U : Mat d} (hu : U.IsUpperTriangular) (s : Shape k)
    (hd : height s ≤ d) :
    monoidRep s d U (e (highest s hd)) =
      (∏ i, U i i ^ shapeWeight s d i) • e (highest s hd) := by sorry

theorem highest_unipotent {U : Mat d} (hu : U.IsUpperTriangular)
    (hdiag : ∀ i, U i i = 1) (s : Shape k) (hd : height s ≤ d) :
    monoidRep s d U (e (highest s hd)) = e (highest s hd) := by sorry

/-- Every raising root subgroup fixes the vector, for arbitrary complex parameter. -/
theorem no_raising (s : Shape k) (hd : height s ≤ d) {i j : Fin d} (hij : i < j)
    (t : ℂ) :
    monoidRep s d (transvection i j t) (e (highest s hd)) = e (highest s hd) := by sorry

theorem diagonal_unitary (v : Fin d → ℂ) (hv : ∀ i, ‖v i‖ = 1) :
    diagonal v ∈ unitary (Mat d) := by sorry

def HasWeight (s : Shape k) (a : Fin d → ℕ) (w : SSYT s d → ℂ) : Prop :=
  ∀ (v : Fin d → ℂ) (hv : ∀ i, ‖v i‖ = 1),
    unitaryRep s d ⟨diagonal v,diagonal_unitary v hv⟩ w = (∏ i, v i ^ a i) • w

theorem hasWeight_e (G : SSYT s d) : HasWeight s (weight G) (e G) := by sorry

theorem hasWeight_highest (s : Shape k) (hd : height s ≤ d) :
    HasWeight s (shapeWeight s d) (e (highest s hd)) := by sorry

theorem character_separation (a b : Fin d → ℕ)
    (he : ∀ (v : Fin d → ℂ), (∀ i, ‖v i‖ = 1) →
      ∏ i, v i ^ a i = ∏ i, v i ^ b i) : a = b := by sorry

theorem weight_support {a : Fin d → ℕ} {w : SSYT s d → ℂ} (hw : HasWeight s a w)
    (G : SSYT s d) (hg : w G ≠ 0) : weight G = a := by sorry

theorem highest_eigenspace (s : Shape k) (hd : height s ≤ d) (w : SSYT s d → ℂ)
    (hw : HasWeight s (shapeWeight s d) w) :
    w = w (highest s hd) • e (highest s hd) := by sorry

theorem dominant_weight {a : Fin d → ℕ} {w : SSYT s d → ℂ} (hw : HasWeight s a w)
    (hne : w ≠ 0) (j : Fin d) :
    ∑ i ∈ Finset.Iic j, a i ≤ ∑ i ∈ Finset.Iic j, shapeWeight s d i := by sorry

end FourierSchur.HighestWeight

end
end

-- Partition
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Padded partitions and lower-set shapes, including the empty diagram. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Partition
open Tableaux HighestWeight
open scoped Classical
variable {d k : ℕ}

abbrev Addr (l : Fin d → ℕ) := Σ i, Fin (l i)

theorem in_row (s : Shape k) (i : Fin d) (j : ℕ) :
    j < shapeWeight s d i ↔ ∃ c : Cell s, (row c).val = i.val ∧ (col c).val = j := by sorry

def box (s : Shape k) (d : ℕ) (a : Addr (shapeWeight s d)) : Cell s :=
  Classical.choose ((in_row s a.1 a.2.val).mp a.2.isLt)

theorem box_specs (s : Shape k) (d : ℕ) (a : Addr (shapeWeight s d)) :
    (row (box s d a)).val = a.1.val ∧ (col (box s d a)).val = a.2.val := by sorry

theorem addr_ext {l : Fin d → ℕ} {a b : Addr l} (hi : a.1.val = b.1.val)
    (hj : a.2.val = b.2.val) : a = b := by sorry

theorem box_bijective (s : Shape k) (hd : height s ≤ d) :
    Function.Bijective (box s d) := by sorry

theorem row_bound (l : Fin d → ℕ) (hl : Antitone l) (a : Addr l) :
    a.1.val < ∑ i, l i := by sorry

def location (l : Fin d → ℕ) (hl : Antitone l) (a : Addr l) :
    Fin (∑ i, l i) × Fin (∑ i, l i) :=
  (⟨a.1.val,row_bound l hl a⟩,⟨a.2.val,a.2.isLt.trans_le
    (Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))⟩)

theorem location_injective (l : Fin d → ℕ) (hl : Antitone l) :
    Function.Injective (location l hl) := by sorry

def diagram (l : Fin d → ℕ) (hl : Antitone l) : Shape (∑ i, l i) :=
  ⟨Finset.univ.image (location l hl), by
    rw [Finset.card_image_of_injective _ (location_injective l hl), Finset.card_univ,
      Fintype.card_sigma]; simp, by
    intro b a hab hb
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hb
    have h₁ : a.1.val ≤ c.1.val := hab.1
    have h₂ : a.2.val ≤ c.2.val := hab.2
    let i : Fin d := ⟨a.1.val,h₁.trans_lt c.1.isLt⟩
    let j : Fin (l i) := ⟨a.2.val,(h₂.trans_lt c.2.isLt).trans_le (hl (show i ≤ c.1 from h₁))⟩
    exact Finset.mem_image.mpr ⟨⟨i,j⟩,Finset.mem_univ _,rfl⟩⟩

theorem diagram_height (l : Fin d → ℕ) (hl : Antitone l) : height (diagram l hl) ≤ d := by sorry

theorem diagram_weight (l : Fin d → ℕ) (hl : Antitone l) :
    shapeWeight (diagram l hl) d = l := by sorry

theorem shape_of_partition (l : Fin d → ℕ) (hl : Antitone l) :
    ∃ s : Shape (∑ i, l i), height s ≤ d ∧ shapeWeight s d = l := by sorry

end FourierSchur.Partition

end
end

-- Unitary Irrep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Irreducibility and separation of the letter action, Lemma B.3

The slot commutant contains matrix units between the tableau multiplicity
copies. Its equality with the linear span of the unitary tensor powers
therefore supplies the full endomorphism algebra on each multiplicity
space, with independent actions on distinct shapes.
-/
set_option autoImplicit false
open scoped Classical
open FourierSchur.Tableaux FourierSchur.SlotBlocks FourierSchur.DoubleCentralizer
open FourierSchur.LetterAction FourierSchur.HighestWeight
noncomputable section
namespace FourierSchur.UnitaryIrrep

variable {k d : ℕ} {s t : Shape k}

/-- Carries the entire standard-tableau copy G to the copy H. -/
def copyUnit (H G : SSYT s d) : Operator k d :=
  (liftBlock H).comp ((readBlock G).comp (S k d).toLinearMap)

theorem copyUnit_commutes (H G : SSYT s d) : SlotCommutant (copyUnit H G) := by sorry

theorem copyUnit_mem (H G : SSYT s d) : copyUnit H G ∈ unitarySpan k d := by sorry

/-- Compression to the multiplicity matrix at one fixed standard tableau. -/
def compress (P : SYT s) (d : ℕ) :
    Operator k d →ₗ[ℂ] Matrix (SSYT s d) (SSYT s d) ℂ where
  toFun T := Matrix.of fun H G => readBlock H (S k d (T (liftBlock G (fun _ => 1)))) P
  map_add' T T' := by ext; simp
  map_smul' c T := by ext; simp

theorem compress_apply (P : SYT s) (T : Operator k d) (H G : SSYT s d) :
    compress P d T H G = readBlock H (S k d (T (liftBlock G (fun _ => 1)))) P := by sorry

theorem compress_tensor (P : SYT s) (M : Mat d) :
    compress P d (tensor k M) = matrix s M := by sorry

theorem compress_copy (P : SYT s) (H G : SSYT s d) :
    compress P d (copyUnit H G) = Matrix.single H G 1 := by sorry

theorem compress_other (P : SYT t) (H G : SSYT s d) (h : s ≠ t) :
    compress P d (copyUnit H G) = 0 := by sorry

def matrixSpan (s : Shape k) (d : ℕ) : Submodule ℂ (Matrix (SSYT s d) (SSYT s d) ℂ) :=
  Submodule.span ℂ (Set.range fun U : unitary (Mat d) => matrix s U.val)

theorem matrix_unit_mem (H G : SSYT s d) : Matrix.single H G 1 ∈ matrixSpan s d := by sorry

theorem matrix_span_top (s : Shape k) (d : ℕ) : matrixSpan s d = ⊤ := by sorry

/-- The invariant subspace is stable under all complex endomorphisms. -/
theorem invariant (W : Subrepresentation (unitaryRep s d))
    {x : SSYT s d → ℂ} (hx : x ∈ W.toSubmodule)
    (M : Matrix (SSYT s d) (SSYT s d) ℂ) : M.toLin' x ∈ W.toSubmodule := by sorry

theorem irreducible (s : Shape k) (d : ℕ) [Nonempty (SSYT s d)] :
    (unitaryRep s d).IsIrreducible := by sorry

theorem irreducible_height (s : Shape k) (hd : height s ≤ d) :
    (unitaryRep s d).IsIrreducible := by sorry

/-- The isotypic projector lies in the same span, acting independently
of all other shapes. -/
def shapeProjection (s : Shape k) (d : ℕ) : Operator k d :=
  ∑ G : SSYT s d, copyUnit G G

theorem shapeProjection_mem (s : Shape k) (d : ℕ) :
    shapeProjection s d ∈ unitarySpan k d := by sorry

theorem compress_identity (P : SYT s) (d : ℕ) :
    compress P d (shapeProjection s d) = 1 := by sorry

theorem compress_zero (P : SYT t) (d : ℕ) (hne : s ≠ t) :
    compress P d (shapeProjection s d) = 0 := by sorry

theorem compressed_intertwiner (f : (unitaryRep s d).IntertwiningMap (unitaryRep t d))
    (P : SYT s) (Q : SYT t) {T : Operator k d} (hT : T ∈ unitarySpan k d)
    (v : SSYT s d → ℂ) :
    f ((compress P d T).toLin' v) = (compress Q d T).toLin' (f v) := by sorry

theorem inter_zero (hne : s ≠ t)
    (f : (unitaryRep s d).IntertwiningMap (unitaryRep t d)) (v : SSYT s d → ℂ) : f v = 0 := by sorry

theorem inequivalent (hd : height s ≤ d) (hne : s ≠ t) :
    ¬ Nonempty ((unitaryRep s d).Equiv (unitaryRep t d)) := by sorry

/-- The simultaneous action on arbitrary word superpositions. -/
theorem joint_action (U : Mat d) (g : Perm k) (x : words k d) (H : SSYT s d) (P : SYT s) :
    S k d (tensor k U (slots g x)) ⟨s,H,P⟩ =
      ∑ G : SSYT s d, matrix s U H G * (Y s g (readBlock G (S k d x))) P := by sorry

/-- Lemma B.3, in coordinates on the direct sum over shapes.
The linear equivalence S has one summand per shape, indexed by pairs
of semistandard and standard tableaux. The two actions are irreducible
on their respective indices, and the highest-weight line is specified
by its torus character and the upper-triangular character. -/
theorem schur_weyl (k d : ℕ) :
    (∀ (x y : words k d), Coset.ip (S k d x) (S k d y) = Coset.ip x y) ∧
    (∀ (U : unitary (Mat d)) (g : Perm k) (x : words k d),
      tensor k U.val (slots g x) = slots g (tensor k U.val x)) ∧
    (∀ (U : unitary (Mat d)) (g : Perm k) (x : words k d)
      (s : Shape k) (H : SSYT s d) (P : SYT s),
      S k d (tensor k U.val (slots g x)) ⟨s,H,P⟩ =
        ∑ G : SSYT s d, matrix s U.val H G * (Y s g (readBlock G (S k d x))) P) ∧
    (∀ s : Shape k, Nonempty (SSYT s d) ↔ height s ≤ d) ∧
    (∀ s : Shape k, height s ≤ d →
      (unitaryRep s d).IsIrreducible ∧ (Y s).IsIrreducible ∧
      (∃ v : SSYT s d → ℂ, v ≠ 0 ∧ HasWeight s (shapeWeight s d) v ∧
        (∀ U : Mat d, U.IsUpperTriangular →
          monoidRep s d U v = (∏ i, U i i ^ shapeWeight s d i) • v))) ∧
    (∀ s t : Shape k, height s ≤ d → s ≠ t →
      ¬ Nonempty ((unitaryRep s d).Equiv (unitaryRep t d)) ∧
      ¬ Nonempty ((Y s).Equiv (Y t))) := by sorry

end FourierSchur.UnitaryIrrep

end
end

-- Casimir
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
Lemma B.8 on the actual Schur multiplicity spaces.  We differentiate the
polynomial extension of the unitary action.  The identity obtained by
moving a tangent vector past a matrix gives the bracket upon a second
differentiation and proves conjugation covariance for invertible matrices.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix Matrix.Norms.Operator
open Matrix Finset
namespace FourierSchur.Casimir
open Tableaux LetterAction HighestWeight SlotBlocks

variable {k d : ℕ} {s : Shape k}

abbrev Block (s : Shape k) (d : ℕ) := Matrix (SSYT s d) (SSYT s d) ℂ
abbrev Space (s : Shape k) (d : ℕ) := SSYT s d → ℂ

theorem entry_diff (G H : SSYT s d) : Differentiable ℂ (fun U : Mat d => matrix s U H G) := by sorry

theorem matrix_diff (s : Shape k) (d : ℕ) :
    Differentiable ℂ (matrix s : Mat d → Block s d) := by sorry

def D (s : Shape k) (d : ℕ) : Mat d →L[ℂ] Block s d :=
  fderiv ℂ (matrix s) (1 : Mat d)

def curve (X : Mat d) (t : ℂ) := 1 + t • X

theorem curve_diff (X : Mat d) : HasDerivAt (curve X) X 0 := by sorry

theorem derived (s : Shape k) (X : Mat d) :
    HasDerivAt (fun t => matrix s (curve X t)) (D s d X) 0 := by sorry

theorem tangent (s : Shape k) (X U : Mat d) :
    D s d (U * X) * matrix s U = matrix s U * D s d (X * U) := by sorry

theorem bracket (s : Shape k) (X Y : Mat d) :
    D s d X * D s d Y - D s d Y * D s d X = D s d (X * Y - Y * X) := by sorry

def unit (s : Shape k) (a b : Fin d) : Module.End ℂ (Space s d) :=
  (D s d (Matrix.single a b 1)).toLin'

theorem relations (s : Shape k) (d : ℕ) :
    Branching.MatrixUnitRelations (unit s (d := d)) := by sorry

theorem derived_entry (s : Shape k) (X : Mat d) (H G : SSYT s d) :
    HasDerivAt (fun t => matrix s (curve X t) H G) (D s d X H G) 0 := by sorry

theorem derived_basis (X : Mat d) (G : SSYT s d) :
    HasDerivAt (fun t => monoidRep s d (curve X t) (e G)) ((D s d X).toLin' (e G)) 0 := by sorry

theorem raising (s : Shape k) (hd : height s ≤ d) (i j : Fin d) (hij : i < j) :
    unit s i j (e (highest s hd)) = 0 := by sorry

theorem diagonal_curve (i : Fin d) (t : ℂ) :
    curve (Matrix.single i i 1) t = diagonal (fun j => if j = i then 1 + t else 1) := by sorry

theorem diagonal (G : SSYT s d) (i : Fin d) :
    unit s i i (e G) = (weight G i : ℂ) • e G := by sorry

theorem expansion (s : Shape k) (U V : Mat d) (i j : Fin d) :
    (D s d (U * Matrix.single i j 1 * V)).toLin' =
      ∑ a, ∑ b, (U a i * V j b) • unit s a b := by sorry

theorem left_move (s : Shape k) (U V : Mat d) (h : U * V = 1) (i j : Fin d) :
    unit s i j * monoidRep s d U =
    ∑ a, ∑ b, (V a i * U j b) • (monoidRep s d U * unit s a b) := by sorry

theorem right_move (s : Shape k) (U V : Mat d) (h : V * U = 1) (i j : Fin d) :
    monoidRep s d U * unit s i j =
    ∑ a, ∑ b, (U a i * V j b) • (unit s a b * monoidRep s d U) := by sorry

theorem sum_swap {R : Type*} [AddCommMonoid R] (f : Fin d → Fin d → Fin d → Fin d → R) :
    (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by sorry

theorem central (s : Shape k) (U : unitary (Mat d)) :
    Branching.casimir (unit s) * unitaryRep s d U =
      unitaryRep s d U * Branching.casimir (unit s) := by sorry

def shapeIntegral (s : Shape k) (d : ℕ) : Fin d → ℤ := fun i => shapeWeight s d i

theorem highest_eigenvalue (s : Shape k) (hd : height s ≤ d) :
    Branching.casimir (unit s (d := d)) (e (highest s hd)) =
      Branching.casimirScalar (shapeIntegral s d) • e (highest s hd) := by sorry

/-- Formula (B.5) in the concrete unitary Schur representation of weight s. -/
theorem quadratic (s : Shape k) (hd : height s ≤ d) :
    (∑ i : Fin d, ∑ j, unit s i j * unit s j i) =
      Branching.casimirScalar (shapeIntegral s d) • (1 : Module.End ℂ (Space s d)) := by sorry

end FourierSchur.Casimir

end
end

-- Integral Weight
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Integral highest weights via the determinant character. -/
set_option autoImplicit false
open scoped Classical Matrix
noncomputable section
open FourierSchur.Tableaux FourierSchur.LaurentCharacter FourierSchur.HighestWeight
namespace FourierSchur.IntegralWeight

variable {d : ℕ} {I : Type} [Fintype I]

abbrev UGroup (d : ℕ) := unitary (Mat d)

def twist (c : ℤ) (ρ : Representation ℂ (UGroup d) (I → ℂ)) :
    Representation ℂ (UGroup d) (I → ℂ) where
  toFun U := (U.val.det ^ c) • ρ U
  map_one' := by
    rw [map_one,show (1 : UGroup d).val = 1 from rfl, Matrix.det_one,one_zpow, one_smul]
  map_mul' U V := by
    rw [map_mul, show (U * V).val = U.val * V.val from rfl, Matrix.det_mul, mul_zpow,
      smul_mul_assoc, mul_smul_comm, smul_smul]

def shape (l : Fin d → ℤ) (hl : Antitone l) :=
  Partition.diagram (partition l) (partition_dominant l hl)

theorem height_bound (l : Fin d → ℤ) (hl : Antitone l) : height (shape l hl) ≤ d := by sorry

theorem weight_eq (l : Fin d → ℤ) (hl : Antitone l) :
    shapeWeight (shape l hl) d = partition l := by sorry

abbrev Label (l : Fin d → ℤ) (hl : Antitone l) := SSYT (shape l hl) d

def rep (l : Fin d → ℤ) (hl : Antitone l) :
    Representation ℂ (UGroup d) (Label l hl → ℂ) :=
  twist (-shift l) (unitaryRep (shape l hl) d)

theorem rep_apply (l : Fin d → ℤ) (hl : Antitone l) (U : UGroup d) :
    rep l hl U = (U.val.det ^ (-shift l)) • unitaryRep (shape l hl) d U := by sorry

theorem det_ne_zero (U : UGroup d) : U.val.det ≠ 0 := by sorry

omit [Fintype I] in
theorem twist_character (c : ℤ) (ρ : Representation ℂ (UGroup d) (I → ℂ)) (U : UGroup d) :
    (twist c ρ).character U = U.val.det ^ c * ρ.character U := by sorry

theorem twist_unitary [DecidableEq I] (c : ℤ) (ρ : Representation ℂ (UGroup d) (I → ℂ))
    (hρ : ∀ U, LinearMap.toMatrix' (ρ U) ∈ unitary (Matrix I I ℂ)) (U : UGroup d) :
    LinearMap.toMatrix' (twist c ρ U) ∈ unitary (Matrix I I ℂ) := by sorry

theorem rep_unitary (l : Fin d → ℤ) (hl : Antitone l) (U : UGroup d) :
    LinearMap.toMatrix' (rep l hl U) ∈ unitary (Matrix (Label l hl) (Label l hl) ℂ) := by sorry

theorem twist_irreducible [Nonempty I] (c : ℤ) (ρ : Representation ℂ (UGroup d) (I → ℂ))
    (hρ : ρ.IsIrreducible) : (twist c ρ).IsIrreducible := by sorry

theorem rep_irreducible (l : Fin d → ℤ) (hl : Antitone l) : (rep l hl).IsIrreducible := by sorry

end FourierSchur.IntegralWeight

end
end

-- Casimir Twist
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
The determinant twist supplies every integral dominant weight, including
those with a negative last component. This module differentiates that
action and proves the Casimir identity on the twisted representation.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
open Matrix Finset
namespace FourierSchur.CasimirTwist
open Tableaux LetterAction HighestWeight Casimir

variable {k d : ℕ} {s : Shape k}

def unit (s : Shape k) (z : ℤ) (i j : Fin d) : Module.End ℂ (Space s d) :=
  Casimir.unit s i j + if i = j then (z : ℂ) • (1 : Module.End ℂ (Space s d)) else 0

theorem det_deriv (z : ℤ) (i j : Fin d) :
    HasDerivAt (fun t => (curve (Matrix.single i j 1) t).det ^ z)
      (if i = j then (z : ℂ) else 0) 0 := by sorry

theorem vector_deriv (X : Mat d) (v : Space s d) :
    HasDerivAt (fun t => monoidRep s d (curve X t) v) ((D s d X).toLin' v) 0 := by sorry

def extension (s : Shape k) (z : ℤ) (M : Mat d) : Module.End ℂ (Space s d) :=
  M.det ^ z • monoidRep s d M

theorem extension_unitary (s : Shape k) (z : ℤ) (U : unitary (Mat d)) :
    extension s z U.val = U.val.det ^ z • unitaryRep s d U := by sorry

theorem derivative (s : Shape k) (z : ℤ) (i j : Fin d) (v : Space s d) :
    HasDerivAt (fun t => extension s z (curve (Matrix.single i j 1) t) v)
      (unit s z i j v) 0 := by sorry

theorem trace_units (s : Shape k) (d : ℕ) :
    (∑ i : Fin d, Casimir.unit s i i) = (k : ℂ) • (1 : Module.End ℂ (Space s d)) := by sorry

theorem unit_product (s : Shape k) (z : ℤ) (i j : Fin d) :
    unit s z i j * unit s z j i =
      Casimir.unit s i j * Casimir.unit s j i +
        if i = j then (2 * (z : ℂ)) • Casimir.unit s i i +
          ((z : ℂ)^2) • (1 : Module.End ℂ (Space s d)) else 0 := by sorry

theorem scalar_shift (z : ℤ) (l : Fin d → ℤ) :
    Branching.casimirScalar (fun i => l i + z) =
      Branching.casimirScalar l + (2 * (z : ℂ) * (∑ i, (l i : ℂ)) + d * (z : ℂ)^2) := by sorry

theorem shifted (s : Shape k) (hd : height s ≤ d) (z : ℤ) :
    (∑ i : Fin d, ∑ j, unit s z i j * unit s z j i) =
      Branching.casimirScalar (fun i => shapeIntegral s d i + z) •
        (1 : Module.End ℂ (Space s d)) := by sorry

open LaurentCharacter

open IntegralWeight (shape)

theorem extension_rep (l : Fin d → ℤ) (hl : Antitone l) (U : unitary (Mat d)) :
    extension (shape l hl) (-shift l) U.val = IntegralWeight.rep l hl U := by sorry

theorem integral_derivative (l : Fin d → ℤ) (hl : Antitone l) (i j : Fin d)
    (v : IntegralWeight.Label l hl → ℂ) :
    HasDerivAt (fun t => extension (shape l hl) (-shift l) (curve (Matrix.single i j 1) t) v)
      (unit (shape l hl) (-shift l) i j v) 0 := by sorry

/-- Lemma B.8, with no Lie bracket, highest-vector or irreducibility assumptions. -/
theorem lemma_B_8 (l : Fin d → ℤ) (hl : Antitone l) :
    let E := unit (shape l hl) (-shift l) (d := d)
    (∑ i, ∑ j, E i j * E j i) = Branching.casimirScalar l •
      (1 : Module.End ℂ (Space (shape l hl) d)) := by sorry

/-- The full Casimir difference for a one-box perturbation. -/
theorem scalar_step (l : Fin d → ℤ) (i : Fin d) (z : ℤ) :
    Branching.casimirScalar (l + Branching.bump {i} z) - Branching.casimirScalar l =
      (z : ℂ) * (2 * (l i : ℂ) + z + d + 1 - 2 * ((i.val : ℂ) + 1)) := by sorry

/-- The two cross-term eigenvalues used by the proof of Lemma F.5. -/
theorem cross_eigenvalues (l : Fin d → ℤ) (i : Fin d) :
    (Branching.casimirScalar (l + Branching.bump {i} 1) - Branching.casimirScalar l - d =
        2 * ((l i : ℂ) - i.val)) ∧
    (Branching.casimirScalar (l + Branching.bump {i} (-1)) - Branching.casimirScalar l - d =
        -2 * ((l i : ℂ) + d - (i.val + 1 : ℂ))) := by sorry

end FourierSchur.CasimirTwist

end
end
