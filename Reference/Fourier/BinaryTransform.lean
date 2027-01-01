import Reference.Synthesis.DenseLibrary
import Reference.Foundations.CircuitModel
import Reference.Foundations.ErrorBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Reference.QueryCircuits.QueryKeyBase
import Reference.RepresentationTheory.RowCut
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Reference.Fourier.DiscreteKernel
import Reference.CircuitPrimitives.CFourBlocks
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Logic.Equiv.Fin.Basic
set_option Elab.async true

-- Binary QFT
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.8. Exact binary Fourier circuits

Bits are little endian. The induction works inside any larger register, with
arbitrary input and output wire orders on the same subset. Swaps used to put
the output in order are charged as ordinary two-qubit gates. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open FourierSchur.Model
open scoped Real ComplexConjugate
namespace FourierSchur.BinaryQFT

variable {p n k : ℕ}

def number : {p : ℕ} → Bits p → ℕ
  | 0, _ => 0
  | p+1, x => 2 * number (fun i : Fin p => x i.succ) + (x 0).toNat

theorem number_lt (x : Bits p) : number x < 2^p := by sorry

theorem number_cons (x : Bits (p+1)) :
    number x = 2 * number (fun i : Fin p => x i.succ) + (x 0).toNat := by sorry

theorem number_snoc (x : Bits (p+1)) :
    number x = number (fun i : Fin p => x i.castSucc) + 2^p * (x (Fin.last p)).toNat := by sorry

theorem number_injective (p : ℕ) : Function.Injective (number (p := p)) := by sorry

def label (p : ℕ) : Bits p ≃ ZMod (2^p) :=
  Equiv.ofBijective (fun x => (number x : ZMod (2^p))) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro x y e
      have h := congrArg ZMod.val e
      simp only [ZMod.val_natCast_of_lt (number_lt _)] at h
      exact number_injective p h
    · simp [Bits, ZMod.card])

theorem label_val (x : Bits p) : (label p x).val = number x := by sorry

section Local

/-- Ordered active wires determine the gate exactly, by Model.extend_eq_of_active. -/
def auxCount (w : Fin k ↪ Fin n) := (layout_exists w).choose

def localLayout (w : Fin k ↪ Fin n) : Layout n k (auxCount w) :=
  (layout_exists w).choose_spec.choose

theorem layout_active (w : Fin k ↪ Fin n) (i : Fin k) :
    localLayout w (.inl i) = w i := by sorry

def localGate (w : Fin k ↪ Fin n) (h : k = 1 ∨ k = 2) (u : UnitaryOn k) : Gate n :=
  ⟨k,h,auxCount w,localLayout w,u⟩

def slice (w : Fin k ↪ Fin n) (ψ : Space n) (x : Bits n) : Space k :=
  split (localLayout w) ψ (splitBits (localLayout w) x).1

theorem localGate_apply (w : Fin k ↪ Fin n) (h : k = 1 ∨ k = 2) (u : UnitaryOn k)
    (ψ : Space n) (x : Bits n) :
    (localGate w h u).act ψ x = u (slice w ψ x) (x ∘ w) := by sorry

theorem slice_self (w : Fin k ↪ Fin n) (ψ : Space n) (x : Bits n) :
    slice w ψ x (x ∘ w) = ψ x := by sorry

def oneWire (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩

def pair (i j : Fin n) (h : i ≠ j) : Fin 2 ↪ Fin n :=
  ⟨![i,j], by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp [h, h.symm] at e ⊢⟩

def oneBit (b : Bool) : Bits 1 := fun _ => b

theorem slice_one (i : Fin n) (ψ : Space n) (x : Bits n) (b : Bool) :
    slice (oneWire i) ψ x (oneBit b) = ψ (Function.update x i b) := by sorry

/-- A diagonal gate using real radian angles, including its absolute phase. -/
def diag (θ : Bits k → ℝ) : UnitaryOn k where
  toFun ψ := WithLp.toLp 2 (fun b => Complex.exp (θ b * Complex.I) * ψ b)
  invFun ψ := WithLp.toLp 2 (fun b => Complex.exp (-(θ b * Complex.I)) * ψ b)
  left_inv ψ := by
    apply PiLp.ext; intro b
    change Complex.exp (-(θ b * Complex.I)) * (Complex.exp (θ b * Complex.I) * ψ b) = ψ b
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  right_inv ψ := by
    apply PiLp.ext; intro b
    change Complex.exp (θ b * Complex.I) * (Complex.exp (-(θ b * Complex.I)) * ψ b) = ψ b
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  map_add' a b := by
    apply PiLp.ext; intro i
    exact mul_add _ (a i) (b i)
  map_smul' c a := by
    apply PiLp.ext; intro i
    change Complex.exp (θ i * Complex.I) * (c * a i) = c * (Complex.exp (θ i * Complex.I) * a i)
    ring
  norm_map' ψ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro i _
    change ‖Complex.exp (θ i * Complex.I) * ψ i‖ ^ 2 = ‖ψ i‖ ^ 2
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem diag_apply (w : Fin k ↪ Fin n) (h : k = 1 ∨ k = 2) (θ : Bits k → ℝ)
    (ψ : Space n) (x : Bits n) :
    (localGate w h (diag θ)).act ψ x = Complex.exp (θ (x ∘ w) * Complex.I) * ψ x := by sorry

def bitEquiv : Bool ≃ Bits 1 where
  toFun := oneBit
  invFun x := x 0
  left_inv b := rfl
  right_inv x := by funext i; have e : i = 0 := Subsingleton.elim _ _; subst i; rfl

theorem one_norm (ψ : Space 1) :
    ‖ψ‖^2 = ‖ψ (oneBit false)‖^2 + ‖ψ (oneBit true)‖^2 := by sorry

def hAct (ψ : Space 1) : Space 1 :=
  WithLp.toLp 2 (fun b => (ψ (oneBit false) + (-1:ℂ)^(b 0).toNat * ψ (oneBit true)) /
    (Real.sqrt 2 : ℂ))

theorem hAct_at (ψ : Space 1) (b : Bits 1) :
    hAct ψ b = (ψ (oneBit false) + (-1:ℂ)^(b 0).toNat * ψ (oneBit true)) /
      (Real.sqrt 2 : ℂ) := by sorry

theorem hAct_twice (ψ : Space 1) : hAct (hAct ψ) = ψ := by sorry

def hadamard : UnitaryOn 1 where
  toFun := hAct
  invFun := hAct
  left_inv := hAct_twice
  right_inv := hAct_twice
  map_add' a b := by
    apply PiLp.ext; intro i
    simp only [hAct_at, PiLp.add_apply]
    ring
  map_smul' c a := by
    apply PiLp.ext; intro i
    simp only [hAct_at, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  norm_map' ψ := by
    change ‖hAct ψ‖ = ‖ψ‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [one_norm, one_norm]
    simp only [hAct_at, oneBit, Bool.toNat_false, Bool.toNat_true, pow_zero,
      pow_one, one_mul, neg_one_mul, ← sub_eq_add_neg, norm_div, div_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [← add_div, parallelogram_law_with_norm ℂ]
    ring

def hGate (i : Fin n) : Gate n := localGate (oneWire i) (.inl rfl) hadamard

theorem hadamard_sparse (i : Fin n) (ψ : Space n) (x : Bits n) (b : Bool)
    (h : ∀ z : Bits n, z i ≠ b → ψ z = 0) :
    (hGate i).act ψ x = ψ (Function.update x i b) *
      ((-1:ℂ)^(b.toNat * (x i).toNat) / Real.sqrt 2) := by sorry

end Local

section Wiring

def switch : UnitaryOn 2 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.arrowCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl Bool))

theorem switch_at (ψ : Space 2) (x : Bits 2) :
    switch ψ x = ψ (x ∘ Equiv.swap 0 1) := by sorry

def switchWires (i j : Fin n) : Circuit n :=
  if h : i = j then [] else [localGate (pair i j h) (.inr rfl) switch]

theorem switch_cost (i j : Fin n) : (switchWires i j).length ≤ 1 := by sorry

theorem switch_apply (i j : Fin n) (ψ : Space n) (x : Bits n) :
    run (switchWires i j) ψ x = ψ (x ∘ Equiv.swap i j) := by sorry

def tail (w : Fin (p+1) ↪ Fin n) : Fin p ↪ Fin n := (Fin.succEmb p).trans w

theorem tail_at (w : Fin (p+1) ↪ Fin n) (i : Fin p) : tail w i = w i.succ := by sorry

theorem tail_ne (w : Fin (p+1) ↪ Fin n) (i : Fin p) : tail w i ≠ w 0 := by sorry

def upper (w v : Fin (p+1) ↪ Fin n) : Fin p ↪ Fin n :=
  (Fin.castSuccEmb.trans v).trans (Equiv.swap (w 0) (v (Fin.last p))).toEmbedding

theorem upper_at (w v : Fin (p+1) ↪ Fin n) (i : Fin p) :
    upper w v i = Equiv.swap (w 0) (v (Fin.last p)) (v i.castSucc) := by sorry

theorem upper_ne (w v : Fin (p+1) ↪ Fin n) (i : Fin p) : upper w v i ≠ w 0 := by sorry

theorem tail_range (w : Fin (p+1) ↪ Fin n) (t : Fin n) :
    t ∈ Set.range (tail w) ↔ t ∈ Set.range w ∧ t ≠ w 0 := by sorry

theorem upper_range (w v : Fin (p+1) ↪ Fin n) (hr : Set.range w = Set.range v) :
    Set.range (tail w) = Set.range (upper w v) := by sorry

/-- All wires outside the active register have unchanged values. -/
def Outside (w : Fin p ↪ Fin n) (x y : Bits n) : Prop :=
  ∀ t, t ∉ Set.range w → x t = y t

def beforeH (w v : Fin (p+1) ↪ Fin n) (x y : Bits n) : Bits n :=
  Function.update (y ∘ Equiv.swap (w 0) (v (Fin.last p))) (w 0) (x (w 0))

theorem beforeH_at (w v : Fin (p+1) ↪ Fin n) (x y : Bits n) :
    beforeH w v x y ∘ upper w v = fun i => y (v i.castSucc) := by sorry

theorem outside_iff (w v : Fin (p+1) ↪ Fin n) (hr : Set.range w = Set.range v)
    (x y : Bits n) :
    Outside (tail w) x (beforeH w v x y) ↔ Outside w x y := by sorry

end Wiring

section Forward

theorem descend (a : Fin n) (w : Fin (p+1) ↪ Fin n) (h : ∀ i, w i ≠ a) :
    ∀ i, tail w i ≠ a := by sorry

/-- Stage of the Fourier transform controlled by a retained input bit.
Each iteration addresses one distinct output bit. -/
def phaseRow (a : Fin n) : {p : ℕ} → (w : Fin p ↪ Fin n) → (∀ i, w i ≠ a) → Circuit n
  | 0, _, _ => []
  | p+1, w, h =>
    localGate (pair a (w 0) (h 0).symm) (.inr rfl)
      (diag fun x => 2 * π * (x 0).toNat * (x 1).toNat / 2^(p+2)) ::
      phaseRow a (tail w) (descend a w h)

theorem phaseRow_cost (a : Fin n) (w : Fin p ↪ Fin n) (h : ∀ i, w i ≠ a) :
    (phaseRow a w h).length = p := by sorry

theorem phaseRow_apply (a : Fin n) (w : Fin p ↪ Fin n) (h : ∀ i, w i ≠ a)
    (ψ : Space n) (x : Bits n) :
    run (phaseRow a w h) ψ x =
      ψ x * Errors.twiddle p (x a).toNat (number (x ∘ w)) := by sorry

/-- The inner output avoids the low input wire. This wire can therefore
be kept intact until the row of controlled phases is finished. -/
def compile : {p : ℕ} → (Fin p ↪ Fin n) → (Fin p ↪ Fin n) → Circuit n
  | 0, _, _ => []
  | p+1, w, v =>
    ((compile (tail w) (upper w v) ++ phaseRow (w 0) (upper w v) (upper_ne w v)) ++
      [hGate (w 0)]) ++ switchWires (w 0) (v (Fin.last p))

theorem compile_cost (w v : Fin p ↪ Fin n) : (compile w v).length ≤ p*(p+3)/2 := by sorry

open scoped Classical in
theorem compile_column (w v : Fin p ↪ Fin n) (hr : Set.range w = Set.range v)
    (x y : Bits n) :
    run (compile w v) (EuclideanSpace.single x 1) y =
      if Outside w x y then Errors.kernel p (number (x ∘ w)) (number (y ∘ v)) else 0 := by sorry

def transform (p : ℕ) : Circuit p :=
  compile (Function.Embedding.refl _) (Function.Embedding.refl _)

theorem transform_cost (p : ℕ) : (transform p).length ≤ p^2 + p := by sorry

theorem transform_entry (x y : Bits p) :
    Generation.entry p (run (transform p)) y x = Errors.kernel p (number x) (number y) := by sorry

theorem inverse_entry (x y : Bits p) :
    Generation.entry p (run (dagger (transform p))) y x =
      Complex.exp (-(2 * (π:ℂ) * Complex.I * number x * number y / (2:ℂ)^p)) /
        (Real.sqrt 2 : ℂ)^p := by sorry

end Forward

section Payload

/-- Encode any complex superposition by the little-endian wire convention. -/
def encode (p : ℕ) (f : ZMod (2^p) → ℂ) : Space p :=
  WithLp.toLp 2 (fun x => f (label p x))

theorem encode_at (f : ZMod (2^p) → ℂ) (x : Bits p) :
    encode p f x = f (label p x) := by sorry

theorem sum_at {ι : Type} [Fintype ι] (v : ι → Space n) (x : Bits n) :
    (∑ i, v i) x = ∑ i, v i x := by sorry

theorem expansion (ψ : Space p) :
    ψ = ∑ x : Bits p, ψ x • EuclideanSpace.single x (1:ℂ) := by sorry

theorem run_at (c : Circuit p) (ψ : Space p) (y : Bits p) :
    run c ψ y = ∑ x : Bits p, Generation.entry p (run c) y x * ψ x := by sorry

theorem transform_apply (f : ZMod (2^p) → ℂ) :
    run (transform p) (encode p f) = encode p (Errors.positiveQFT p f) := by sorry

theorem inverse_apply (f : ZMod (2^p) → ℂ) :
    run (dagger (transform p)) (encode p f) = encode p (Errors.negativeQFT p f) := by sorry

/-- A direct statement of A.8 for arbitrary input vectors. No ancillas. -/
theorem binary_qft (p : ℕ) :
    ∃ c : Circuit p, c.length ≤ p^2 + p ∧ (dagger c).length ≤ p^2 + p ∧
      ∀ f : ZMod (2^p) → ℂ, run c (encode p f) = encode p (Errors.positiveQFT p f) ∧
      run (dagger c) (encode p f) = encode p (Errors.negativeQFT p f) := by sorry

end Payload

section Shift

def ramp : {p : ℕ} → (Fin p ↪ Fin n) → ℝ → Circuit n
  | 0, _, _ => []
  | _+1, w, a => localGate (oneWire (w 0)) (.inl rfl)
      (diag (fun b => a * (b 0).toNat)) :: ramp (tail w) (2*a)

theorem ramp_cost (w : Fin p ↪ Fin n) (a : ℝ) : (ramp w a).length = p := by sorry

theorem ramp_apply (w : Fin p ↪ Fin n) (a : ℝ) (ψ : Space n) (x : Bits n) :
    run (ramp w a) ψ x = Complex.exp (↑(a * number (x ∘ w) : ℝ) * Complex.I) * ψ x := by sorry

/-- A phase affine in the entire integer and in its sign bit. -/
def adjustment (p : ℕ) (a b d : ℝ) : Circuit (p+1) :=
  ramp (Function.Embedding.refl _) a ++
  [localGate (oneWire (Fin.last p)) (.inl rfl) (diag (fun x => b*(x 0).toNat + d))]

theorem adjustment_cost (p : ℕ) (a b d : ℝ) : (adjustment p a b d).length = p+2 := by sorry

theorem adjustment_apply (p : ℕ) (a b d : ℝ) (ψ : Space (p+1)) (x : Bits (p+1)) :
    run (adjustment p a b d) ψ x =
      Complex.exp (↑(a * number x + b * (x (Fin.last p)).toNat + d : ℝ) * Complex.I) * ψ x := by sorry

/-- A diagonal phase on a computational basis vector. -/
theorem diagonal_single (c : Circuit n) (a : Bits n → ℂ)
    (h : ∀ ψ x, run c ψ x = a x * ψ x) (x : Bits n) :
    run c (EuclideanSpace.single x 1) = a x • EuclideanSpace.single x 1 := by sorry

theorem sandwich (l c r : Circuit n) (a b : Bits n → ℂ)
    (hl : ∀ ψ x, run l ψ x = a x * ψ x) (hr : ∀ ψ x, run r ψ x = b x * ψ x)
    (x y : Bits n) :
    Generation.entry n (run (l ++ c ++ r)) y x =
      b y * (a x * Generation.entry n (run c) y x) := by sorry

end Shift

section Centering

/-- Center the axes at the integer midpoint. The gate on the sign wire
carries the global phase, which survives controlled use of this transform. -/
def centered (p : ℕ) : Circuit (p+1) :=
  adjustment p π 0 0 ++ transform (p+1) ++ adjustment p π 0 ((2:ℝ)^p * π)

theorem centered_cost (p : ℕ) : (centered p).length ≤ (p+1)^2 + 3*(p+1) + 2 := by sorry

theorem centered_entry (p : ℕ) (x y : Bits (p+1)) :
    Generation.entry (p+1) (run (centered p)) y x =
      Complex.exp (2 * (π:ℂ) * Complex.I * ((number x:ℂ) - 2^p) * ((number y:ℂ) - 2^p) /
        (2:ℂ)^(p+1)) / (Real.sqrt 2 : ℂ)^(p+1) := by sorry

/-- The signed binary representatives in Appendix E differ by exactly
one period on the high half, detected by the final bit. -/
theorem signed_label (x : Bits (p+1)) :
    Grid.signed (label (p+1) x) =
      (number x : ℤ) - (2:ℤ)^(p+1) * (x (Fin.last p)).toNat := by sorry

/-- Physical half-cell correction for the signed grid of E.1. -/
def gridShift (p : ℕ) : Circuit (p+1) :=
  adjustment p (-π / 2^(p+1)) π (-π / (4 * 2^(p+1)))

theorem gridShift_apply (p : ℕ) (ψ : Space (p+1)) (x : Bits (p+1)) :
    run (gridShift p) ψ x = Grid.phase (label (p+1) x) * ψ x := by sorry

theorem inverse_character (x y : Bits p) :
    Generation.entry p (run (dagger (transform p))) y x =
      (Real.sqrt (↑((2:ℕ)^p) : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-(label p y * label p x)) := by sorry

def gridTransform (p : ℕ) : Circuit (p+1) :=
  gridShift p ++ dagger (transform (p+1)) ++ gridShift p

theorem grid_cost (p : ℕ) : (gridTransform p).length ≤ (p+1)^2 + 3*(p+1) + 2 := by sorry

theorem grid_entry (p : ℕ) (x y : Bits (p+1)) :
    Generation.entry (p+1) (run (gridTransform p)) y x =
      Grid.gridDFT (label (p+1) y) (label (p+1) x) := by sorry

theorem grid_apply (p : ℕ) (f : ZMod (2^(p+1)) → ℂ) :
    run (gridTransform p) (encode (p+1) f) =
      encode (p+1) (fun i => ∑ j, Grid.gridDFT i j * f j) := by sorry

theorem grid_inverse_apply (p : ℕ) (f : ZMod (2^(p+1)) → ℂ) :
    run (dagger (gridTransform p)) (encode (p+1) f) =
      encode (p+1) (fun i => ∑ j, conj (Grid.gridDFT j i) * f j) := by sorry

theorem centered_qft (p : ℕ) :
    ∃ c : Circuit (p+1), c.length ≤ 6 * (p+1)^2 ∧ (dagger c).length ≤ 6 * (p+1)^2 ∧
      ∀ f : ZMod (2^(p+1)) → ℂ,
        run c (encode (p+1) f) = encode (p+1) (fun i => ∑ j, Grid.gridDFT i j * f j) ∧
        run (dagger c) (encode (p+1) f) =
          encode (p+1) (fun i => ∑ j, conj (Grid.gridDFT j i) * f j) := by sorry

end Centering
end FourierSchur.BinaryQFT

end
end

-- SK Evaluate Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.6. Exact integer matrix products for evaluating a small circuit

Each coefficient consists of its real and imaginary integer numerators.
The scale of a product is the product of the two scales. This permits
one rounding operation per output coordinate after the last product.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKEvaluateCore
open Model Model.Generation

variable {n k a q : ℕ}

abbrev Gaussian := ℤ × ℤ

def value : Gaussian →+ ℂ where
  toFun z := ⟨z.1,z.2⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' := by intro x y; apply Complex.ext <;> simp

theorem value_re (x : Gaussian) : (value x).re = x.1 := by sorry

theorem value_im (x : Gaussian) : (value x).im = x.2 := by sorry

def mul (x y : Gaussian) : Gaussian :=
  (x.1*y.1 - x.2*y.2, x.1*y.2 + x.2*y.1)

theorem value_mul (x y : Gaussian) : value (mul x y) = value x * value y := by sorry

theorem entry_le (U : UnitaryOn n) (i j : Bits n) : ‖entry n U i j‖ ≤ 1 := by sorry

theorem entry_trans (U V : UnitaryOn n) (i j : Bits n) :
    entry n (U.trans V) i j = ∑ x, entry n V i x * entry n U x j := by sorry

def place (e : Layout n k a) (A : Numerators k) : Numerators n :=
  fun i j => if (splitBits e i).1 = (splitBits e j).1 then
    A (splitBits e i).2 (splitBits e j).2 else 0

theorem entry_extend (e : Layout n k a) (U : UnitaryOn k) (i j : Bits n) :
    entry n (extend e U) i j =
      if (splitBits e i).1 = (splitBits e j).1 then
        entry k U (splitBits e i).2 (splitBits e j).2 else 0 := by sorry

theorem accurate_place (e : Layout n k a) {U : UnitaryOn k} {A : Numerators k}
    (h : Accurate U A q) : Accurate (extend e U) (place e A) q := by sorry

theorem accurate_bound {U : UnitaryOn n} {A : Numerators n} (h : Accurate U A q)
    (i j : Bits n) : ‖value (A i j) - entry n U i j * (2 : ℂ)^q‖ ≤ 2 := by sorry

theorem small {n : ℕ} (hn : n ≤ 3) : Fintype.card (Bits n) ≤ 8 := by sorry

/-- Materialize the whole square table once at each recursive step. -/
def cache (A : Numerators n) : Numerators n :=
  let e := Fintype.equivFin (Bits n × Bits n)
  let t := List.ofFn fun z => A (e.symm z).1 (e.symm z).2
  fun i j => t[(e (i,j)).val]'(by simpa only [t,List.length_ofFn] using (e (i,j)).isLt)

theorem cache_eq (A : Numerators n) : cache A = A := by sorry

def multiply (A B : Numerators n) : Numerators n :=
  fun i j => ∑ x, mul (A i x) (B x j)

abbrev Source (n : ℕ) := ∀ g : Gate n, ℕ → Numerators g.active

def raw (num : Source n) (q : ℕ) : Circuit n → Numerators n
  | [] => fun i j => if i = j then (2^q,0) else 0
  | g :: C => cache (multiply (raw num q C) (place g.wires (num g q)))

theorem raw_cons (num : Source n) (q : ℕ) (g : Gate n) (C : Circuit n) (i j : Bits n) :
    value (raw num q (g :: C) i j) =
      ∑ x, value (raw num q C i x) * value (place g.wires (num g q) x j) := by sorry

theorem norm_pow (q : ℕ) : ‖(2:ℂ)^q‖ = (2:ℝ)^q := by sorry

theorem product_error (A B a b : ℂ) (q m : ℕ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hA : ‖A - a * (2:ℂ)^(q*(m+1))‖ ≤ (2:ℝ)^((q+6)*m))
    (hB : ‖B - b * (2:ℂ)^q‖ ≤ 2) :
    ‖A*B - a*b * (2:ℂ)^(q*(m+1+1))‖ ≤ 8*((2:ℝ)^((q+6)*m+q)) := by sorry

theorem raw_error (hn : n ≤ 3) (num : Source n) (C : Circuit n) (q : ℕ)
    (h : ∀ g ∈ C, Accurate g.U (num g q) q) (i j : Bits n) :
    ‖value (raw num q C i j) - entry n (run C) i j * (2:ℂ)^(q*(C.length+1))‖ ≤
      (2:ℝ)^((q+6)*C.length) := by sorry

end FourierSchur.SKEvaluateCore

end
end

-- Diamond Dual
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two formulations of Lemma A.11 agree. Discarding an output
workspace is also contractive in the trace norm on arbitrary matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.DiamondDual
open ContinuousLinearMap Errors Diamond
open scoped Classical InnerProductSpace

variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

section Norms

def stateTests (U V : E →L[ℂ] F) : Set ℝ :=
  {d : ℝ | ∃ (r : ℕ) (T : Op (Register (Fin r) E)), traceNorm T ≤ 1 ∧
    d = traceNorm (push (amplified (Fin r) U) T - push (amplified (Fin r) V) T)}

def observableTests (U V : E →L[ℂ] F) : Set ℝ :=
  {d : ℝ | ∃ (r : ℕ) (X : Op (Register (Fin r) F)), ‖X‖ ≤ 1 ∧
    d = ‖pull (amplified (Fin r) U) X - pull (amplified (Fin r) V) X‖}

theorem stateTests_bdd (u v : E →ₗᵢ[ℂ] F) :
    BddAbove (stateTests u.toContinuousLinearMap v.toContinuousLinearMap) := by sorry

theorem observableTests_bdd (u v : E →ₗᵢ[ℂ] F) :
    BddAbove (observableTests u.toContinuousLinearMap v.toContinuousLinearMap) := by sorry

theorem diamond_eq_dual (u v : E →ₗᵢ[ℂ] F) :
    diamond u.toContinuousLinearMap v.toContinuousLinearMap =
      diamondDistance u.toContinuousLinearMap v.toContinuousLinearMap := by sorry

end Norms

section Discard
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def project (i : ι) : Register ι E →L[ℂ] E := PiLp.proj 2 (fun _ => E) i

/-- Trace out the first tensor factor by summing the diagonal blocks. -/
def discard (T : Op (Register ι E)) : Op E := ∑ i : ι, push (project i) T

theorem sum_pull (X : Op E) : (∑ i : ι, pull (project i) X) = amplified ι X := by sorry

theorem discard_pair (X : Op E) (T : Op (Register ι E)) :
    pair X (discard T) = pair (amplified ι X) T := by sorry

theorem discard_le (T : Op (Register ι E)) : traceNorm (discard T) ≤ traceNorm T := by sorry

theorem push_contractive (U : E →L[ℂ] F) (hu : ‖U‖ ≤ 1) (T : Op E) :
    traceNorm (push U T) ≤ traceNorm T := by sorry

/-- Swap the reference and the workspace while retaining the output system. -/
def exchange : Register ι (Register κ E) →ₗᵢ[ℂ] Register κ (Register ι E) where
  toFun x := WithLp.toLp 2 fun j => WithLp.toLp 2 fun i => x i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_comm

def discardWorkspace (T : Op (Register ι (Register κ E))) : Op (Register ι E) :=
  discard (push exchange.toContinuousLinearMap T)

theorem discardWorkspace_le (T : Op (Register ι (Register κ E))) :
    traceNorm (discardWorkspace T) ≤ traceNorm T := by sorry

theorem push_sub (U : E →L[ℂ] F) (S T : Op E) :
    push U (S - T) = push U S - push U T := by sorry

theorem discard_sub (S T : Op (Register ι E)) :
    discard (S - T) = discard S - discard T := by sorry

theorem discardWorkspace_sub (S T : Op (Register ι (Register κ E))) :
    discardWorkspace (S - T) = discardWorkspace S - discardWorkspace T := by sorry

def reduced (ι : Type*) [Fintype ι] (U : E →L[ℂ] Register κ F)
    (T : Op (Register ι E)) : Op (Register ι F) :=
  discardWorkspace (push (amplified ι U) T)

/-- The reference is retained when the workspace is discarded. -/
theorem reduced_error (u v : E →ₗᵢ[ℂ] Register κ F) {δ : ℝ}
    (h : ‖u.toContinuousLinearMap - v.toContinuousLinearMap‖ ≤ δ)
    (T : Op (Register ι E)) :
    traceNorm (reduced ι u.toContinuousLinearMap T - reduced ι v.toContinuousLinearMap T)
      ≤ 2 * δ * traceNorm T := by sorry

def reducedDiamond (U V : E →L[ℂ] Register κ F) : ℝ :=
  sSup {d : ℝ | ∃ (r : ℕ) (T : Op (Register (Fin r) E)), traceNorm T ≤ 1 ∧
    d = traceNorm (reduced (Fin r) U T - reduced (Fin r) V T)}

/-- Appendix J's use of Lemma A.11 after tracing out ancillary qubits. -/
theorem reduced_diamond_bound (u v : E →ₗᵢ[ℂ] Register κ F) {ε : ℝ}
    (h : ‖u.toContinuousLinearMap - v.toContinuousLinearMap‖ ≤ ε / 2) :
    reducedDiamond u.toContinuousLinearMap v.toContinuousLinearMap ≤ ε := by sorry

end Discard
end FourierSchur.DiamondDual

end
end

-- Cut Width Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Comparing one-letter residual shapes

For two diagrams a and b with a ≤ b + v compare their interlacing
transitions after shifting the second diagram by v. Pairing two children
by coordinatewise minimum and maximum preserves total size. Concavity
of the logarithm of each Weyl factor gives the four-functions inequality,
so every increasing statistic of the residual shape admits comparison. -/

set_option autoImplicit false
noncomputable section
open scoped Classical FinsetFamily
namespace FourierSchur.CutWidthOrder
open RowCut Finset
variable {q : ℝ} {n v : ℕ} {a b x y : Shape}

def shift (v : ℕ) (a : Shape) : Shape := fun i => a i + v
def drop (v : ℕ) (a : Shape) : Shape := fun i => a i - v

theorem drop_shift (v : ℕ) (a : Shape) : drop v (shift v a) = a := by sorry

theorem shift_injective (v : ℕ) : Function.Injective (shift v) := by sorry

theorem shift_sup (v : ℕ) (x y : Shape) :
    shift v (drop v (x ⊔ shift v y)) = x ⊔ shift v y := by sorry

theorem paired_support (ha : ∀ i, n+1 ≤ i → a i = 0) (hb : ∀ i, n+1 ≤ i → b i = 0)
    (hab : a ≤ shift v b) (hx : x ∈ supportSet n a) (hy : y ∈ supportSet n b) :
    (x ⊓ shift v y) ∈ supportSet n a ∧
      drop v (x ⊔ shift v y) ∈ supportSet n b := by sorry

theorem concave_ordered (hq : 0 ≤ q) (hq' : q ≤ 1) {a b c d : ℕ}
    (he : a+b = c+d) (hc : a ≤ c) (hd : a ≤ d) :
    (1-q^a) * (1-q^b) ≤ (1-q^c) * (1-q^d) := by sorry

theorem concave (hq : 0 ≤ q) (hq' : q ≤ 1) {a b c d : ℕ}
    (he : a+b = c+d) (hc : min a b ≤ c) (hd : min a b ≤ d) :
    (1-q^a) * (1-q^b) ≤ (1-q^c) * (1-q^d) := by sorry

theorem row_pair (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : Antitone x) (hy : Antitone y)
    (n i v : ℕ) :
    row n q x i * row n q y i ≤
      row n q (x ⊓ shift v y) i * row n q (drop v (x ⊔ shift v y)) i := by sorry

theorem weight_pair (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : Antitone x) (hy : Antitone y)
    (n v : ℕ) :
    weight n q x * weight n q y ≤
      weight n q (x ⊓ shift v y) * weight n q (drop v (x ⊔ shift v y)) := by sorry

theorem prob_pair (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : Antitone x) (hy : Antitone y)
    (n v : ℕ) (a b : Shape) :
    prob n q a x * prob n q b y ≤
      prob n q a (x ⊓ shift v y) * prob n q b (drop v (x ⊔ shift v y)) := by sorry

/-- A supported form of the four functions theorem. -/
theorem compare_sums {α : Type} [DistribLattice α] (S T : Finset α)
    (f g F G : α → ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (h : ∀ x ∈ S, ∀ y ∈ T, x ⊓ y ∈ S ∧ x ⊔ y ∈ T ∧ f x * g y ≤ F (x ⊓ y) * G (x ⊔ y)) :
    (∑ x ∈ S, f x) * (∑ y ∈ T, g y) ≤ (∑ x ∈ S, F x) * (∑ y ∈ T, G y) := by sorry

/-- One transition preserves comparison with a shifted shape. -/
theorem compare_step (hq : 0 < q) (hq' : q < 1) (aa : Antitone a) (ab : Antitone b)
    (ha : ∀ i, n+1 ≤ i → a i = 0) (hb : ∀ i, n+1 ≤ i → b i = 0)
    (hab : a ≤ shift v b) {f g : Shape → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hfg : ∀ x y, Antitone x → Antitone y → (∀ i, n ≤ i → x i = 0) →
      (∀ i, n ≤ i → y i = 0) → x ≤ shift v y → f x ≤ g y) :
    (∑ x ∈ supportSet n a, prob n q a x * f x) ≤ ∑ y ∈ supportSet n b, prob n q b y * g y := by sorry

end FourierSchur.CutWidthOrder

end
end

-- Partial Block
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A partial injection into a direct sum on each side of a block
diagonal operator cannot increase its operator norm. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.PartialBlock
open Matrix Finset
variable {I X Y Z : Type} [Fintype I] [Fintype X] [Fintype Y]

def push (f : X → Z → Prop) (x : X → ℂ) (z : Z) : ℂ :=
  ∑ i, if f i z then x i else 0

theorem push_at (f : X → Z → Prop) (x : X → ℂ)
    (hf' : ∀ i j z, f i z → f j z → i = j) {i : X} {z : Z} (h : f i z) :
    push f x z = x i := by sorry

variable [Fintype Z]

theorem push_energy (f : X → Z → Prop) (x : X → ℂ)
    (hf : ∀ i z w, f i z → f i w → z = w)
    (hf' : ∀ i j z, f i z → f j z → i = j) :
    ∑ z, ‖push f x z‖^2 ≤ ∑ i, ‖x i‖^2 := by sorry

theorem norm_energy [DecidableEq X] (A : Matrix Y X ℂ) {L : ℝ}
    (h : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ L) (ψ : X → ℂ) :
    ∑ y, ‖(A *ᵥ ψ) y‖^2 ≤ L^2 * ∑ x, ‖ψ x‖^2 := by sorry

variable {C R : I → Type} [∀ i, Fintype (C i)] [∀ i, Fintype (R i)]

theorem block_energy (A : ∀ i, Matrix (R i) (C i) ℂ) {L : ℝ}
    (hA : ∀ i, ‖(Matrix.toEuclideanLin (A i)).toContinuousLinearMap‖ ≤ L)
    (x : (Σ i, C i) → ℂ) :
    ∑ z : (Σ i, R i), ‖(A z.1 *ᵥ (fun a => x ⟨z.1,a⟩)) z.2‖^2 ≤
      L^2 * ∑ i, ‖x i‖^2 := by sorry

theorem contract (P : Matrix Y X ℂ) (A : ∀ i, Matrix (R i) (C i) ℂ)
    (f : X → (Σ i,C i) → Prop) (g : Y → (Σ i,R i) → Prop)
    (hf : ∀ x z z', f x z → f x z' → z = z')
    (hf' : ∀ x x' z, f x z → f x' z → x = x')
    (hg : ∀ y z z', g y z → g y z' → z = z')
    (hg' : ∀ y y' z, g y z → g y' z → y = y')
    (hP : ∀ y x i a b, f x ⟨i,a⟩ → g y ⟨i,b⟩ → P y x = A i b a)
    (hn : ∀ y x, P y x ≠ 0 → ∃ i a b, f x ⟨i,a⟩ ∧ g y ⟨i,b⟩)
    {L : ℝ} (hL : 0 ≤ L) (hA : ∀ i, ‖(Matrix.toEuclideanLin (A i)).toContinuousLinearMap‖ ≤ L) :
    ‖(Matrix.toEuclideanLin P).toContinuousLinearMap‖ ≤ L := by sorry

end FourierSchur.PartialBlock

end
end

-- C Four Numeric
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4. Truncated interpolation on the specified integer nodes and its
absolute error budget. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourNumeric
open Interpolation CFourKernel CFourPrincipal Matrix Finset

variable {m L : ℕ}

def scale (L : ℕ) (c : Bool) := signed (shiftScale (size L)) c

def degree (L : ℕ) := 100*L

def budget (L : ℕ) := size L ^ (500*L)

variable (A : Sites m L)

def logSum (i : Fin m) (s : ℝ) :=
  ∑ j ∈ univ.erase i, (logarithm A i s j - logarithm A i 0 j)

def ideal : Output m :=
  of fun i => kernelRow i.1 (scale L i.2) (logSum A i.1 (scale L i.2))
    (reciprocal A i.1 (scale L i.2))

theorem scale_bound (h : 2 ≤ size L) (c : Bool) : |scale L c| ≤ 1/2 := by sorry

theorem log_error (i : Fin m) {s : ℝ} (hs : |s| ≤ 1/2) :
    |logSum A i s - logShift A.x i s| ≤ 2/size L ^ 99 := by sorry

theorem log_small (hN : 32 ≤ size L) : 2/size L ^ 99 ≤ 1 := by sorry

theorem exp_bound (i : Fin m) {s : ℝ} (hs : |s| ≤ 1/2) :
    |Real.exp (logSum A i s)| ≤ 3 * size L := by sorry

theorem ideal_error (i : Fin m × Bool) (j : Fin m) :
    |ideal A i j - E A.x (shiftScale (size L)) i j| ≤ 1/size L^90 := by sorry

theorem entry_error {F : Output m} (h : ∀ i j, |F i j - ideal A i j| ≤ 1/size L^90)
    (i : Fin m × Bool) (j : Fin m) :
    |F i j - E A.x (shiftScale (size L)) i j| ≤ 1/size L^81 := by sorry

theorem assembled_error {F : Output m} (h : ∀ i j, |F i j - ideal A i j| ≤ 1/size L^90) :
    EuclideanLE (F - E A.x (shiftScale (size L))) (1/size L^80) := by sorry

theorem one_size (L : ℕ) : 1 ≤ size L := by sorry

theorem L_pos (hN : 32 ≤ size L) : 1 ≤ L := by sorry

theorem degree_le (hN : 32 ≤ size L) : ((degree L + 1 : ℕ):ℝ) ≤ size L^3 := by sorry

theorem budget_big (hN : 32 ≤ size L) : 2*size L^28 ≤ budget L := by sorry

theorem budget_two (hN : 32 ≤ size L) : 2 ≤ budget L := by sorry

theorem budget_exp (L : ℕ) : budget L ^ 15 = (2:ℝ)^(7500*L^2) := by sorry

end FourierSchur.CFourNumeric

end
end

-- C Four System
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4 with arbitrary auxiliary boundary data. Matrices are indexed by
the unknown type first, so the per-site blocks are interleaved. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourSystem
open Interpolation CFourBlocks CFourPrincipal Matrix Finset

variable {m : ℕ} (J : Finset (Fin m)) {Y : Type} [Fintype Y] [DecidableEq Y]

abbrev Out (J : Finset (Fin m)) := J × Bool

def rowsOn (F : Output m) : Matrix (Out J) J ℝ :=
  of fun i j => F (i.1.val,i.2) j.val

def choose (p : Bits m) (U : Finset (Fin m)) : Matrix J (Out J) ℝ :=
  of fun i j => if i = j.1 then
    if i.val ∈ U then 1/2 else if p i.val = j.2 then 1 else 0 else 0

theorem choose_mul (p : Bits m) (U : Finset (Fin m)) (F : Output m) :
    choose J p U * rowsOn J F = restricted (selected p U F) J := by sorry

theorem choose_bound {Q : ℝ} (hq : 2 ≤ Q) (p : Bits m) (U : Finset (Fin m)) :
    Bound Q 1 (choose J p U) := by sorry

theorem choose_local (p q : Bits m) (U V : Finset (Fin m)) (k : Fin m)
    (h : ∀ i ≠ k, p i = q i ∧ (i ∈ U ↔ i ∈ V))
    (i : J) (j : Out J) (hij : i.val ≠ k ∨ j.1.val ≠ k) :
    choose J p U i j = choose J q V i j := by sorry

variable (C : Matrix (Out J) Y ℝ) (I : Matrix Y J ℝ) (V : Matrix (Out J) J ℝ)
  (Z P : Matrix Y Y ℝ)

def aux : Matrix (Out J ⊕ Y) (Out J ⊕ Y) ℝ := fromBlocks 1 (-C) 0 Z

def undo : Matrix (Out J ⊕ Y) (Out J ⊕ Y) ℝ := fromBlocks 1 (C*P) 0 P

def system (p : Bits m) (U : Finset (Fin m)) :=
  H (fromCols (choose J p U) (0 : Matrix J Y ℝ)) (fromRows V I) (aux J C Z)

theorem undo_aux (h : Z*P = 1) : aux J C Z * undo J C P = 1 := by sorry

theorem realizes (h : Z*P = 1) :
    aux J C Z * fromRows (V+C*P*I) (P*I) = fromRows V I := by sorry

theorem inverse_bound {Q N : ℝ} {x : Nodes m} (gx : Geometry x N) (hN : 32 ≤ N)
    (hm : (m : ℝ) ≤ N) {F : Output m}
    (he : ∀ i j, |F i j - E x (shiftScale N) i j| ≤ 1/N^81)
    (p : Bits m) (U : Finset (Fin m)) (hP : Z*P = 1) (hF : V+C*P*I = rowsOn J F)
    (hq : 2 ≤ Q) (hn : 2*N^28 ≤ Q) (hcard : (Fintype.card (J ⊕ Out J ⊕ Y) : ℝ) ≤ Q)
    (hc : Bound Q 1 C) (hi : Bound Q 1 I) (hv : Bound Q 1 V)
    (hz : Bound Q 2 Z) (hp : Bound Q 1 P) :
    IsUnit (system J C I V Z p U).det ∧ EuclideanLE (system J C I V Z p U) (Q^15) ∧
      EuclideanLE (system J C I V Z p U)⁻¹ (Q^15) := by sorry

end FourierSchur.CFourSystem

end
end

-- C One Law Distance
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.1. Normalization, overlap and distance of the full product law -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneLaw
open Finset Interpolation

variable {m n N : ℕ}

theorem law_eq (x : Nodes m) (a : ℝ) (z : Bits m) :
    law x a z = Refinement.prob x (2*a) z := by sorry

theorem Q_eq (L : Lists m n) (N : ℕ) (z : Bits m) :
    Q L N z = ∏ b, Refinement.prob (L.nodes b) (1-1/(N:ℝ)^12) (L.read z b) := by sorry

theorem P_sum (L : Lists m n) : ∑ z, P L z = 1 := by sorry

theorem Q_sum (L : Lists m n) (N : ℕ) : ∑ z, Q L N z = 1 := by sorry

theorem P_nonneg (L : Lists m n) (z : Bits m) : 0 ≤ P L z := by sorry

theorem epsilon_le (h : 0 < N) : 1/(N:ℝ)^12 ≤ 1 := by sorry

theorem Q_nonneg (L : Lists m n) (h : 0<N) (z : Bits m) : 0 ≤ Q L N z := by sorry

theorem pairs_eq (k : ℕ) : Refinement.pairs k = k.choose 2 := by sorry

theorem pairs_le (L : Lists m n) :
    ∑ b, Refinement.pairs (L.len b) ≤ n.choose 2 := by sorry

theorem domination (L : Lists m n) (h : 0<N) (z : Bits m) :
    (1-1/(N:ℝ)^12)^n.choose 2 * P L z ≤ Q L N z := by sorry

theorem overlap (L : Lists m n) (h : 0<N) :
    (1-1/(N:ℝ)^12)^n.choose 2 ≤ ∑ z, Real.sqrt (P L z) * Real.sqrt (Q L N z) := by sorry

theorem distance_sq (L : Lists m n) (h : 0<N) :
    ∑ z, (Real.sqrt (P L z)-Real.sqrt (Q L N z))^2 ≤ ((n:ℝ)/(N:ℝ)^6)^2 := by sorry

theorem distance (L : Lists m n) (_hN : 32*n ≤ N) (h : 0<N) :
    ∑ z, (Real.sqrt (P L z)-Real.sqrt (Q L N z))^2 ≤ ((n:ℝ)/(N:ℝ)^6)^2 := by sorry

end FourierSchur.COneLaw

end
end

-- C One Law Lists
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.1. Constructing the layout from arbitrary lengths
The address equivalence is determined by prefix sums. It need not be
provided separately by a family of lists.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneLaw
open Finset

variable {m n k : ℕ} (w : Fin k → ℕ)

def offset (i : Fin k) := ∑ j ∈ Iio i, w j

theorem offset_add_le_sum (i : Fin k) (s : Finset (Fin k)) (hs : ∀ j, j ≤ i → j ∈ s) :
    offset w i + w i ≤ ∑ j ∈ s, w j := by sorry

theorem offset_separate {i j : Fin k} (h : i < j) :
    offset w i + w i ≤ offset w j := by sorry

def location (a : Σ b, Fin (w b)) : Fin (∑ b, w b) :=
  ⟨offset w a.1 + a.2.val, (Nat.add_lt_add_left a.2.isLt _).trans_le
    (offset_add_le_sum w a.1 univ (fun _ _ => mem_univ _))⟩

theorem location_injective : Function.Injective (location w) := by sorry

def locations : (Σ b, Fin (w b)) ≃ Fin (∑ b, w b) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card (location w)).mpr
    ⟨location_injective w,by simp [Fintype.card_sigma]⟩)

def assemble (hw : ∀ b, 0 < w b) (a : ∀ b, Fin (w b) → ℤ)
    (ha : ∀ b, StrictMono (a b)) (hb : ∀ b j, -(n:ℤ) ≤ a b j ∧ a b j ≤ n)
    (hn : ∑ b, w b ≤ n) : Lists (∑ b, w b) n :=
  ⟨k,w,hw,locations w,fun _ _ => rfl,a,ha,hb,hn⟩

theorem assemble_coord (hw : ∀ b, 0 < w b) (a : ∀ b, Fin (w b) → ℤ)
    (ha : ∀ b, StrictMono (a b)) (hb : ∀ b j, -(n:ℤ) ≤ a b j ∧ a b j ≤ n)
    (hn : ∑ b, w b ≤ n) (b : Fin k) (j : Fin (w b)) :
    (assemble w hw a ha hb hn).coord (location w ⟨b,j⟩) = a b j := by sorry

theorem Lists.before (L : Lists m n) {i j : Fin L.count} (h : i < j)
    (a : Fin (L.len i)) (b : Fin (L.len j)) : L.ix ⟨i,a⟩ < L.ix ⟨j,b⟩ := by sorry

theorem Lists.block_mono (L : Lists m n) : Monotone L.block := by sorry

theorem Lists.coord_strict (L : Lists m n) {r s : Fin m} (h : r < s)
    (he : L.block r = L.block s) : L.coord r < L.coord s := by sorry

end FourierSchur.COneLaw

end
end

-- C One Law Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.1 and C.2. Conditioning the full law at the next bit
The proof sums over all compatible global words and factors the marginal
by the equivalence with dependent tuples of local words. C.3 is then
applied only in the block containing the requested bit.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.COneLaw
open Finset Interpolation

variable {m n N : ℕ}

/-- Translate a global set of free sites into the indices of one block. -/
def free (L : Lists m n) (U : Finset (Fin m)) (b : Fin L.count) : Finset (Fin (L.len b)) :=
  univ.filter fun j => L.ix ⟨b,j⟩ ∈ U

theorem compatible_iff (L : Lists m n) (y z : Bits m) (U : Finset (Fin m)) :
    y ∈ compatible z U ↔
      ∀ b, L.read y b ∈ compatible (L.read z b) (free L U b) := by sorry

theorem factor (L : Lists m n) (N : ℕ) (z : Bits m) (U : Finset (Fin m)) :
    (∑ y ∈ compatible z U, Q L N y) =
      ∏ b, mass (L.nodes b) (shiftScale N) (L.read z b) (free L U b) := by sorry

theorem prefix_free (z : Bits m) (i : Fin m) :
    compatible z (insert i (Ioi i)) =
      univ.filter (fun y : Bits m => ∀ j < i, y j = z j) := by sorry

theorem prefix_zero (z : Bits m) (i : Fin m) :
    compatible (Function.update z i false) (Ioi i) =
      univ.filter (fun y : Bits m => (∀ j < i, y j = z j) ∧ y i = false) := by sorry

theorem cond_factor (L : Lists m n) (N : ℕ) (z : Bits m) (i : Fin m) :
    cond L N z i =
    (∏ b, mass (L.nodes b) (shiftScale N) (L.read (Function.update z i false) b)
      (free L (Ioi i) b)) /
    (∏ b, mass (L.nodes b) (shiftScale N) (L.read z b) (free L (insert i (Ioi i)) b)) := by sorry

theorem free_oi (L : Lists m n) (b : Fin L.count) (j : Fin (L.len b)) :
    free L (Ioi (L.ix ⟨b,j⟩)) b = Ioi j := by sorry

theorem free_insert (L : Lists m n) (U : Finset (Fin m)) (b : Fin L.count)
    (j : Fin (L.len b)) :
    free L (insert (L.ix ⟨b,j⟩) U) b = insert j (free L U b) := by sorry

theorem free_other (L : Lists m n) (U : Finset (Fin m)) (b : Fin L.count)
    (j : Fin (L.len b)) {c : Fin L.count} (hc : c ≠ b) :
    free L (insert (L.ix ⟨b,j⟩) U) c = free L U c := by sorry

theorem read_insert (L : Lists m n) (z : Bits m) (b : Fin L.count)
    (j : Fin (L.len b)) :
    L.read (Function.update z (L.ix ⟨b,j⟩) false) b = Function.update (L.read z b) j false := by sorry

theorem read_other (L : Lists m n) (z : Bits m) (b : Fin L.count)
    (j : Fin (L.len b)) {c : Fin L.count} (hc : c ≠ b) :
    L.read (Function.update z (L.ix ⟨b,j⟩) false) c = L.read z c := by sorry

theorem cancel_others {ι : Type} [Fintype ι] [DecidableEq ι] (f g : ι → ℝ) (i : ι)
    (h : ∀ j, j ≠ i → f j = g j) (hp : ∀ j, 0 < g j) :
    (∏ j, f j) / (∏ j, g j) = f i / g i := by sorry

theorem conditional (L : Lists m n) (hN : 32*n ≤ N) (z : Bits m)
    (b : Fin L.count) (j : Fin (L.len b)) :
    cond L N z (L.ix ⟨b,j⟩) =
      estimate (L.nodes b) (N:ℝ) (L.read z b) (Ioi j) j := by sorry

theorem positive (L : Lists m n) (hN : 32*n ≤ N) (z : Bits m) (U : Finset (Fin m)) :
    0 < ∑ y ∈ compatible z U, Q L N y := by sorry

theorem Q_pos (L : Lists m n) (hN : 32*n ≤ N) (z : Bits m) : 0 < Q L N z := by sorry

theorem conditional_bounds (L : Lists m n) (hN : 32*n ≤ N) (z : Bits m) (i : Fin m) :
    0 < cond L N z i ∧ cond L N z i < 1 := by sorry

theorem conditional_prefix (L : Lists m n) (N : ℕ) {z z' : Bits m} (i : Fin m)
    (hz : ∀ j < i, z j = z' j) : cond L N z i = cond L N z' i := by sorry

end FourierSchur.COneLaw

end
end

-- Refinement Pad Tableau
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.1. Extending tableaux to a common capacity

The old cells retain their coordinates and labels. The new first-row
labels are k through n−1 and the fresh letters are d+k through d+n−1.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RefinementPad
open Tableaux

variable {k n d : ℕ} {s : Shape k} (hn : k ≤ n)

theorem cases_cell (c : Cell (shape hn s)) :
    (∃ a : Cell s, c = old hn a) ∨ (∃ j : Fin (n-k), c = extra hn s j) := by sorry

def slots (hn : k ≤ n) : Fin k ⊕ Fin (n-k) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))

def place (hn : k ≤ n) (T : SYT s) : Cell (shape hn s) ≃ Fin n :=
  (cells hn s).symm.trans ((Equiv.sumCongr T.val (Equiv.refl _)).trans (slots hn))

theorem place_old (T : SYT s) (c : Cell s) :
    place hn T (old hn c) = Fin.castLE hn (T.val c) := by sorry

theorem place_extra (T : SYT s) (j : Fin (n-k)) :
    (place hn T (extra hn s j)).val = k+j.val := by sorry

theorem old_order {a b : Cell s} : old hn a ≤ old hn b ↔ a ≤ b := by sorry

theorem no_before (a : Cell s) (j : Fin (n-k)) : ¬extra hn s j ≤ old hn a := by sorry

theorem extra_order {i j : Fin (n-k)} (h : extra hn s i ≤ extra hn s j) :
    i.val ≤ j.val := by sorry

def syt (hn : k ≤ n) (T : SYT s) : SYT (shape hn s) :=
  ⟨place hn T,by
    apply Monotone.strictMono_of_injective _ (place hn T).injective
    intro a b hab
    obtain ⟨a,rfl⟩ | ⟨i,rfl⟩ := cases_cell hn a <;>
      obtain ⟨b,rfl⟩ | ⟨j,rfl⟩ := cases_cell hn b
    · rw [place_old,place_old]
      exact T.property.monotone ((old_order hn).mp hab)
    · rw [Fin.le_def,place_old,place_extra,Fin.val_castLE]
      omega
    · exact False.elim (no_before hn b i hab)
    · rw [Fin.le_def,place_extra,place_extra]
      exact Nat.add_le_add_left (extra_order hn hab) _⟩

theorem syt_old (T : SYT s) (c : Cell s) :
    (syt hn T).val (old hn c) = Fin.castLE hn (T.val c) := by sorry

theorem syt_extra (T : SYT s) (j : Fin (n-k)) :
    ((syt hn T).val (extra hn s j)).val = k + j.val := by sorry

theorem syt_injective (s : Shape k) : Function.Injective (syt hn (s:=s)) := by sorry

theorem syt_symm_old (T : SYT s) (i : Fin k) :
    (syt hn T).val.symm (Fin.castLE hn i) = old hn (T.val.symm i) := by sorry

theorem syt_symm_extra (T : SYT s) (i : Fin n) (hi : k ≤ i.val) :
    (syt hn T).val.symm i = extra hn s ⟨i.val-k,by omega⟩ := by sorry

theorem axial_eq (T : SYT s) (i j : Fin k) :
    axial (syt hn T) (Fin.castLE hn i) (Fin.castLE hn j) = axial T i j := by sorry

def mark (G : SSYT s d) (c : Cell (shape hn s)) : Fin (d+n) :=
  Sum.elim (fun a => Fin.castAdd n (G.val a))
    (fun j : Fin (n-k) => ⟨d+(k+j.val),by omega⟩) ((cells hn s).symm c)

theorem mark_old (G : SSYT s d) (a : Cell s) :
    (mark hn G (old hn a)).val = (G.val a).val := by sorry

theorem mark_extra (G : SSYT s d) (j : Fin (n-k)) :
    (mark hn G (extra hn s j)).val = d + (k+j.val) := by sorry

def ssyt (G : SSYT s d) : SSYT (shape hn s) (d+n) :=
  ⟨mark hn G,by
    intro a b hab
    rw [Fin.le_def]
    obtain ⟨a,rfl⟩ | ⟨i,rfl⟩ := cases_cell hn a <;>
      obtain ⟨b,rfl⟩ | ⟨j,rfl⟩ := cases_cell hn b
    · rw [mark_old,mark_old]
      exact G.property.1 ((old_order hn).mp hab)
    · rw [mark_old,mark_extra]
      omega
    · exact False.elim (no_before hn b i hab)
    · rw [mark_extra,mark_extra]
      have := extra_order hn hab
      omega,by
    intro a b hc hr
    rw [Fin.lt_def] at hr ⊢
    obtain ⟨a,rfl⟩ | ⟨i,rfl⟩ := cases_cell hn a <;>
      obtain ⟨b,rfl⟩ | ⟨j,rfl⟩ := cases_cell hn b
    · rw [mark_old,mark_old]
      have he := congrArg Fin.val hc
      rw [old_col,old_col] at he
      exact G.property.2 a b (Fin.ext he) hr
    · rw [extra_row] at hr
      omega
    · have he := congrArg Fin.val hc
      rw [extra_col,old_col] at he
      have := col_lt b
      omega
    · rw [extra_row,extra_row] at hr
      omega⟩

theorem ssyt_old (G : SSYT s d) (c : Cell s) :
    ((ssyt hn G).val (old hn c)).val = (G.val c).val := by sorry

theorem ssyt_extra (G : SSYT s d) (j : Fin (n-k)) :
    ((ssyt hn G).val (extra hn s j)).val = d + (k + j.val) := by sorry

theorem ssyt_injective (s : Shape k) (d : ℕ) :
    Function.Injective (ssyt hn (s:=s) (d:=d)) := by sorry

end FourierSchur.RefinementPad

end
end
