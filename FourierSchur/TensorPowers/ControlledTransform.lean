import Mathlib.Analysis.CStarAlgebra.Spectrum
import FourierSchur.Fourier.RestrictedTransform
import FourierSchur.Synthesis.EffectiveLibrary
import FourierSchur.Interactions.TwoGroupCoupling
import FourierSchur.RowOperations.RowRecursionSplitLength
import FourierSchur.RowOperations.RowCutBound
import FourierSchur.Synthesis.UniformSynthesis
import FourierSchur.Hecke.PhaseCorrection
import FourierSchur.CircuitPrimitives.CBuildPadding
import FourierSchur.Interactions.QueryCapacity
import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.SchurTransform.TrimmingCircuit
import FourierSchur.CircuitPrimitives.CountPhase
import FourierSchur.SchurTransform.RefinementCircuit
import FourierSchur.Uniformity.ReversibleEvaluation
import FourierSchur.Arithmetic.ModularOperations
import FourierSchur.Arithmetic.ConditionalProbabilities
import FourierSchur.QueryCircuits.QueryKeyBase
import FourierSchur.SchurTransform.MultisetShuffles
import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.QueryCircuits.QueryCapacityPackBase
import FourierSchur.SchurTransform.TrimmingCost

-- Digital Pulse
section

/-! # Algorithm 7.2, line 4. Conjugate-paired dyadic rounding

Half-integers are rounded away from the origin on both real axes.
This makes negation and conjugation exact, also on ties. The output
uses the same two's-complement words and decoder as the tensor call.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.DigitalPulse
open Matrix ShearGatesWords ShearGatesDigits ShearGatesNumbers
open scoped ComplexConjugate Matrix.Norms.L2Operator
variable {b d : ℕ}

def numerator (d : ℕ) (x : ℝ) : ℤ :=
  if x < 0 then -round (-x * 2^d) else round (x * 2^d)

theorem numerator_zero (d : ℕ) : numerator d 0 = 0 := by simp [numerator]

theorem numerator_neg (d : ℕ) (x : ℝ) : numerator d (-x) = -numerator d x := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [numerator,h,not_lt.mpr (neg_nonneg.mpr h.le)]
  · simp [h,numerator_zero]
  · simp [numerator,not_lt.mpr h.le,neg_neg_iff_pos.mpr h]

def roundedReal (d : ℕ) (x : ℝ) : ℝ := (numerator d x:ℝ) / 2^d

theorem real_error (d : ℕ) (x : ℝ) :
    |roundedReal d x - x| ≤ (1/2)*((2:ℝ)^d)⁻¹ := by
  by_cases h : x < 0
  · have he : roundedReal d x = -RoundedTaylor.dyadic d (-x) := by
      simp [roundedReal,numerator,h,RoundedTaylor.dyadic,neg_div]
    rw [he,show -RoundedTaylor.dyadic d (-x) - x =
      -(RoundedTaylor.dyadic d (-x) - -x) by ring,abs_neg]
    exact RoundedTaylor.dyadic_error d (-x)
  · simpa only [roundedReal,numerator,if_neg h,RoundedTaylor.dyadic]
      using RoundedTaylor.dyadic_error d x

def rounded (d : ℕ) (z : ℂ) : ℂ := ⟨roundedReal d z.re,roundedReal d z.im⟩

theorem rounded_star (d : ℕ) (z : ℂ) : rounded d (star z) = star (rounded d z) := by
  apply Complex.ext <;> simp [rounded,roundedReal,numerator_neg,neg_div]

theorem rounded_neg (d : ℕ) (z : ℂ) : rounded d (-z) = -rounded d z := by
  apply Complex.ext <;> simp [rounded,roundedReal,numerator_neg,neg_div]

theorem rounded_zero (d : ℕ) : rounded d 0 = 0 := by
  apply Complex.ext <;> simp [rounded,roundedReal,numerator_zero]

theorem rounded_error (d : ℕ) (z : ℂ) : ‖rounded d z - z‖ ≤ ((2:ℝ)^d)⁻¹ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |roundedReal d z.re - z.re| + |roundedReal d z.im - z.im| ≤ _
  linarith [real_error d z.re,real_error d z.im]

def integerTable (d : ℕ) (H : Mat b) : ZPair b :=
  (Matrix.of fun i j => numerator d (H i j).re,Matrix.of fun i j => numerator d (H i j).im)

def digital (d : ℕ) (H : Mat b) : Block b (d+3) := pack (d+3) (integerTable d H)

theorem table_eq (d : ℕ) (H : Mat b) :
    scaled d (integerTable d H) = H.map (rounded d) := by
  ext i j
  change ((2:ℂ)^d)⁻¹ * complexInteger (numerator d (H i j).re) (numerator d (H i j).im)
    = rounded d (H i j)
  rw [show ((2:ℂ)^d)⁻¹ = (((2:ℝ)^d)⁻¹:ℝ) by push_cast; rfl]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]
    simp [complexInteger,rounded,roundedReal,div_eq_mul_inv,mul_comm]
  · rw [Complex.im_ofReal_mul]
    simp [complexInteger,rounded,roundedReal,div_eq_mul_inv,mul_comm]

theorem round_self {H : Mat b} (h : IsSelfAdjoint H) (d : ℕ) :
    IsSelfAdjoint (H.map (rounded d)) := by
  change Hᴴ = H at h
  change (H.map (rounded d))ᴴ = _
  ext i j
  rw [conjTranspose_apply,Matrix.map_apply,← rounded_star,← conjTranspose_apply,h]
  rfl

theorem matrix_error (d : ℕ) (H : Mat b) :
    ‖H.map (rounded d) - H‖ ≤ b * ((2:ℝ)^d)⁻¹ := by
  simpa only [Fintype.card_fin] using
    RoundedTaylor.entry_error (H.map (rounded d) - H) (by positivity : 0 ≤ ((2:ℝ)^d)⁻¹)
      (fun i j => rounded_error d (H i j))

theorem digital_exact {H : Mat b} (h : ‖H.map (rounded d)‖ ≤ 1) :
    decode d (digital d H) = H.map (rounded d) := by
  have hm : ‖scaled d (integerTable d H)‖ ≤ 2 := by rw [table_eq]; exact h.trans (by norm_num)
  rw [digital,ShearGatesAccuracy.no_wrap le_rfl _ hm,table_eq]

variable {u : ℕ}

def inclusion (e : Fin u ↪ Fin b) : Matrix (Fin b) (Fin u) ℂ :=
  Matrix.of fun i j => if i = e j then 1 else 0

def extend (e : Fin u ↪ Fin b) (Z : Mat u) : Mat b :=
  inclusion e * Z * (inclusion e)ᴴ

theorem inclusion_iso (e : Fin u ↪ Fin b) : (inclusion e)ᴴ * inclusion e = 1 := by
  ext i j
  simp [Matrix.mul_apply,inclusion,Matrix.one_apply,e.injective.eq_iff,eq_comm]

theorem inclusion_le (e : Fin u ↪ Fin b) : ‖inclusion e‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (inclusion e)
  rw [inclusion_iso] at h
  have ho : ‖(1 : Mat u)‖ ≤ 1 := by
    by_cases hu : u = 0
    · subst u
      rw [show (1:Mat 0) = 0 from Subsingleton.elim _ _,norm_zero]
      norm_num
    · let _ : NeZero u := ⟨hu⟩
      exact norm_one.le
  nlinarith

theorem extend_le (e : Fin u ↪ Fin b) (Z : Mat u) : ‖extend e Z‖ ≤ ‖Z‖ := by
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  refine (mul_le_of_le_one_right (norm_nonneg _) (inclusion_le e)).trans ?_
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (inclusion_le e))

theorem extend_self (e : Fin u ↪ Fin b) {Z : Mat u} (h : IsSelfAdjoint Z) :
    IsSelfAdjoint (extend e Z) := by
  change Zᴴ = Z at h
  change (extend e Z)ᴴ = _
  rw [extend,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,h,Matrix.mul_assoc]

theorem extend_at (e : Fin u ↪ Fin b) (Z : Mat u) (i j : Fin u) :
    extend e Z (e i) (e j) = Z i j := by
  simp [extend,Matrix.mul_apply,inclusion,e.injective.eq_iff]

theorem extend_outside (e : Fin u ↪ Fin b) (Z : Mat u) (i j : Fin b)
    (h : i ∉ Set.range e ∨ j ∉ Set.range e) : extend e Z i j = 0 := by
  rcases h with hi|hj
  · have he (k : Fin u) : i ≠ e k := fun h => hi ⟨k,h.symm⟩
    simp [extend,Matrix.mul_apply,inclusion,he]
  · have he (k : Fin u) : j ≠ e k := fun h => hj ⟨k,h.symm⟩
    simp [extend,Matrix.mul_apply,inclusion,he]

theorem extend_sub (e : Fin u ↪ Fin b) (Z Y : Mat u) :
    extend e Z - extend e Y = extend e (Z-Y) := by
  rw [extend,extend,extend,Matrix.mul_sub,Matrix.sub_mul]

theorem extend_act (e : Fin u ↪ Fin b) (Z : Mat u) :
    extend e Z * inclusion e = inclusion e * Z := by
  rw [extend,Matrix.mul_assoc (_ * Z),inclusion_iso,Matrix.mul_one]

def signedMatrix (dual : Bool) (Z : Mat u) : Mat u := if dual then Zᵀ else -Z

theorem signed_self (dual : Bool) {Z : Mat u} (h : IsSelfAdjoint Z) :
    IsSelfAdjoint (signedMatrix dual Z) := by
  cases dual
  · exact h.neg
  · change (Zᵀ)ᴴ = Zᵀ
    change Zᴴ = Z at h
    rw [transpose_conjTranspose,← conjTranspose_transpose,h]

theorem signed_le (dual : Bool) (Z : Mat u) : ‖signedMatrix dual Z‖ ≤ ‖Z‖ := by
  cases dual
  · exact (norm_neg Z).le
  · simpa only [signedMatrix,if_true,transpose_zero,sub_zero] using FiniteShears.transpose_error Z 0

theorem signed_sub (dual : Bool) (Z Y : Mat u) :
    ‖signedMatrix dual Z - signedMatrix dual Y‖ ≤ ‖Z-Y‖ := by
  cases dual
  · change ‖-Z - -Y‖ ≤ _
    rw [neg_sub_neg,norm_sub_rev]
  · exact FiniteShears.transpose_error Z Y

variable {q k : ℕ} {t η : ℝ} {Z Y : Mat u}

def pulse (e : Fin u ↪ Fin b) (dual : Bool) (t : ℝ) (q : ℕ) (Z : Mat u) : Mat b :=
  (t / q : ℝ) • extend e (signedMatrix dual Z)

def pad (e : Fin u ↪ Fin b) (dual : Bool) (t : ℝ) (q d k : ℕ) (Y : Mat u) : Block b (d+3) :=
  if k = 0 then 0 else digital d (pulse e dual t q Y)

theorem empty_pad (e : Fin u ↪ Fin b) (dual : Bool) (t : ℝ) (q d : ℕ) (Y : Mat u) :
    pad e dual t q d 0 Y = 0 := if_pos rfl

theorem decode_empty (e : Fin u ↪ Fin b) (dual : Bool) (t : ℝ) (q d : ℕ) (Y : Mat u) :
    decode d (pad e dual t q d 0 Y) = 0 := by
  ext i j
  simp [empty_pad,decode,scaled,gauss,ShearGatesWords.read,ModularProduct.signed,complexInteger]

theorem pulse_self (e : Fin u ↪ Fin b) (dual : Bool) (t : ℝ) (q : ℕ)
    (h : IsSelfAdjoint Z) : IsSelfAdjoint (pulse e dual t q Z) := by
  rw [pulse,IsSelfAdjoint,star_smul,star_trivial,show star (extend e (signedMatrix dual Z)) = _ from extend_self e (signed_self dual h)]

theorem pulse_le (e : Fin u ↪ Fin b) (dual : Bool) (q : ℕ) (Z : Mat u) (ht : |t| ≤ 1) :
    ‖pulse e dual t q Z‖ ≤ ‖Z‖ / q := by
  rw [pulse,norm_smul,Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ (q:ℝ)),
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) ht).trans
    ((extend_le _ _).trans (signed_le _ _))) (by positivity)

theorem pulse_perturb (e : Fin u ↪ Fin b) (dual : Bool) (q : ℕ)
    (ht : |t| ≤ 1) (h : ‖Y-Z‖ ≤ η) :
    ‖pulse e dual t q Y - pulse e dual t q Z‖ ≤ η / q := by
  rw [pulse,pulse,← smul_sub,extend_sub,norm_smul,Real.norm_eq_abs,abs_div,
    abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ (q:ℝ)),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) ht).trans
    ((extend_le _ _).trans ((signed_sub _ _ _).trans h))) (by positivity)

def radius (b q d : ℕ) (η : ℝ) : ℝ := b * ((2:ℝ)^d)⁻¹ + η / q

theorem cell_margin (e : Fin u ↪ Fin b) (dual : Bool) (hq : 0 < q)
    (ht : |t| ≤ 1) (hz : 2 * ‖Z‖ ≤ q) (hc : ‖Y-Z‖ ≤ η) (hm : radius b q d η ≤ 1/2) :
    ‖(pulse e dual t q Y).map (rounded d)‖ ≤ 1 ∧
    ‖(pulse e dual t q Y).map (rounded d) - pulse e dual t q Z‖ ≤ radius b q d η := by
  have hb := (pulse_le e dual q Z ht).trans
    ((div_le_iff₀ (by positivity : (0:ℝ) < q)).mpr
      (by linarith : ‖Z‖ ≤ 1/2 * (q:ℝ)))
  have he := (norm_sub_le_norm_sub_add_norm_sub _ (pulse e dual t q Y) _).trans
    (add_le_add (matrix_error d _) (pulse_perturb e dual q ht hc))
  refine ⟨?_,he⟩
  exact (norm_le_norm_sub_add _ (pulse e dual t q Z)).trans
    ((add_le_add (he.trans hm) hb).trans (by norm_num))

theorem call_promise (e : Fin u ↪ Fin b) (dual : Bool) (k : ℕ)
    (hq : 0 < q) (ht : |t| ≤ 1) (hz : 2 * ‖Z‖ ≤ q) (hy : IsSelfAdjoint Y)
    (hc : ‖Y-Z‖ ≤ η) (hm : radius b q d η ≤ 1/2) :
    IsSelfAdjoint (decode d (pad e dual t q d k Y)) ∧ ‖decode d (pad e dual t q d k Y)‖ ≤ 1 := by
  by_cases hk : k = 0
  · subst k
    rw [decode_empty]
    exact ⟨IsSelfAdjoint.zero _,by simp⟩
  have h := cell_margin e dual hq ht hz hc hm
  rw [pad,if_neg hk,digital_exact h.1]
  exact ⟨round_self (pulse_self e dual t q hy) d,h.1⟩

theorem pad_outside (e : Fin u ↪ Fin b) (dual : Bool) (k : ℕ)
    (hq : 0 < q) (ht : |t| ≤ 1) (hz : 2 * ‖Z‖ ≤ q)
    (hc : ‖Y-Z‖ ≤ η) (hm : radius b q d η ≤ 1/2)
    (i j : Fin b) (hout : i ∉ Set.range e ∨ j ∉ Set.range e) :
    decode d (pad e dual t q d k Y) i j = 0 := by
  by_cases hk : k = 0
  · subst k
    rw [decode_empty]
    rfl
  rw [pad,if_neg hk,digital_exact (cell_margin e dual hq ht hz hc hm).1,
    Matrix.map_apply,pulse,Matrix.smul_apply,extend_outside _ _ _ _ hout,smul_zero,rounded_zero]

open NormedSpace ModeDecomposition
open ShearGatesAccuracy (target)

theorem exponential_flow (A : Type*) [CStarAlgebra A] {X : A} (h : IsSelfAdjoint X) :
    TwistFlow.Flow (Set.Icc 0 1) (fun _ => Complex.I • X) (rotation X) := by
  refine ⟨fun s _ => rotation_unitary X h s,fun s _ => HolomorphicSpin.rotation_deriv' X s,?_⟩
  intro s _
  rw [star_smul,show star X = X from h]
  simp

theorem exponential_error (A : Type*) [CStarAlgebra A] {X Y : A}
    (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y) :
    ‖exp (Complex.I • X) - exp (Complex.I • Y)‖ ≤ ‖X-Y‖ := by
  have h := (exponential_flow A hx).compare (exponential_flow A hy) zero_le_one
    (C:=‖X-Y‖) (fun _ _ => by rw [← smul_sub,norm_smul,Complex.norm_I,one_mul])
  simpa [TwistNear.seg,ModeDecomposition.rotation] using h

theorem repeat_error [NeZero b] (q : ℕ) {A B : Mat b}
    (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) :
    ‖exp (Complex.I • A)^q - exp (Complex.I • B)^q‖ ≤ q * ‖A-B‖ := by
  let +nondep : NormedAlgebra ℚ (Mat b) := .restrictScalars ℚ ℂ _
  rw [← NormedSpace.exp_nsmul,← NormedSpace.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_comm (q:ℝ),smul_comm (q:ℝ)]
  have h₁ : IsSelfAdjoint ((q:ℝ) • A) := by
    rw [IsSelfAdjoint,star_smul,star_trivial,show star A = A from ha]
  have h₂ : IsSelfAdjoint ((q:ℝ) • B) := by
    rw [IsSelfAdjoint,star_smul,star_trivial,show star B = B from hb]
  refine (exponential_error _ h₁ h₂).trans ?_
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]

def ideal (dual : Bool) (t : ℝ) (Z : Mat u) : Mat u :=
  exp (Complex.I • (t • signedMatrix dual Z))

def lifted (e : Fin u ↪ Fin b) (dual : Bool) (t : ℝ) (Z : Mat u) : Mat b :=
  exp (Complex.I • (t • extend e (signedMatrix dual Z)))

theorem pulse_pow (e : Fin u ↪ Fin b) (dual : Bool) (t : ℝ) (Z : Mat u) (hq : 0 < q) :
    exp (Complex.I • pulse e dual t q Z)^q = lifted e dual t Z := by
  let +nondep : NormedAlgebra ℚ (Mat b) := .restrictScalars ℚ ℂ _
  rw [← NormedSpace.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_comm (q:ℝ),pulse,smul_smul,
    mul_div_cancel₀ t (Nat.cast_ne_zero.mpr hq.ne' : (q:ℝ) ≠ 0)]
  rfl

theorem repeated_target [NeZero b] (e : Fin u ↪ Fin b) (dual : Bool)
    (hk : 0 < k) (hq : 0 < q) (ht : |t| ≤ 1) (hz : 2 * ‖Z‖ ≤ q)
    (hs : IsSelfAdjoint Z) (hy : IsSelfAdjoint Y)
    (hc : ‖Y-Z‖ ≤ η) (hm : radius b q d η ≤ 1/2) :
    ‖target d (pad e dual t q d k Y)^q - lifted e dual t Z‖ ≤ q * radius b q d η := by
  have HP := call_promise e dual k hq ht hz hy hc hm
  have HE := cell_margin e dual hq ht hz hc hm
  rw [← pulse_pow e dual t Z hq]
  refine (repeat_error q HP.1 (pulse_self e dual t q hs)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [pad,if_neg hk.ne',digital_exact HE.1]
  exact HE.2

theorem exponential_intertwine (A : Mat b) (B : Mat u) (P : Matrix (Fin b) (Fin u) ℂ)
    (h : A * P = P * B) : exp A * P = P * exp B := by
  let L : Mat b →ₗ[ℂ] Matrix (Fin b) (Fin u) ℂ :=
    { toFun := fun X => X * P
      map_add' := fun X Y => Matrix.add_mul X Y P
      map_smul' := fun c X => Matrix.smul_mul c X P }
  let R : Mat u →ₗ[ℂ] Matrix (Fin b) (Fin u) ℂ :=
    { toFun := fun X => P * X
      map_add' := fun X Y => Matrix.mul_add P X Y
      map_smul' := fun c X => Matrix.mul_smul P c X }
  have hpow (j : ℕ) : L (A^j) = R (B^j) := by
    change A^j * P = P * B^j
    induction j with
    | zero => rw [pow_zero,pow_zero,Matrix.one_mul,Matrix.mul_one]
    | succ j ih =>
      rw [pow_succ,Matrix.mul_assoc,h,← Matrix.mul_assoc,ih,Matrix.mul_assoc,pow_succ]
  have hl := (exp_series_hasSum_exp' (𝕂:=ℂ) A).map L L.continuous_of_finiteDimensional
  have hr := (exp_series_hasSum_exp' (𝕂:=ℂ) B).map R R.continuous_of_finiteDimensional
  simp only [Function.comp_def,map_smul,hpow] at hl hr
  exact hl.unique hr

theorem lifted_act (e : Fin u ↪ Fin b) (dual : Bool) (t : ℝ) (Z : Mat u) :
    lifted e dual t Z * inclusion e = inclusion e * ideal dual t Z := by
  apply exponential_intertwine
  rw [Matrix.smul_mul,Matrix.smul_mul,extend_act,Matrix.mul_smul,Matrix.mul_smul]

theorem hamiltonian_unitary {A : Mat b} (h : IsSelfAdjoint A) :
    exp (Complex.I • A) ∈ unitary (Mat b) := by
  let +nondep : NormedAlgebra ℚ (Mat b) := .restrictScalars ℚ ℂ _
  exact exp_mem_unitary_of_mem_skewAdjoint (h.smul_mem_skewAdjoint Complex.conj_I)

theorem lifted_unitary (e : Fin u ↪ Fin b) (dual : Bool) (t : ℝ) (h : IsSelfAdjoint Z) :
    lifted e dual t Z ∈ unitary (Mat b) := by
  apply hamiltonian_unitary
  rw [IsSelfAdjoint,star_smul,star_trivial,
    show star (extend e (signedMatrix dual Z)) = _ from extend_self e (signed_self dual h)]

open Tableaux (Word)
open HighestWeight (powerMatrix powerMatrix_mul powerMatrix_one powerMatrix_adjoint)
open Finset

def multi (U : Fin k → Mat b) : Matrix (Word k b) (Word k b) ℂ :=
  Matrix.of fun x y => ∏ i, U i (x i) (y i)

theorem multi_mul (U V : Fin k → Mat b) :
    multi (fun i => U i * V i) = multi U * multi V := by
  ext x y
  simp only [multi,Matrix.mul_apply,Matrix.of_apply,Fintype.prod_sum,Finset.prod_mul_distrib]

theorem multi_star (U : Fin k → Mat b) :
    multi (fun i => star (U i)) = star (multi U) := by
  ext x y
  simp [multi]

theorem multi_unitary {U : Fin k → Mat b} (h : ∀ i, U i ∈ unitary (Mat b)) :
    multi U ∈ unitary (Matrix (Word k b) (Word k b) ℂ) := by
  have h₁ (i : Fin k) : star (U i) * U i = 1 := (h i).1
  have h₂ (i : Fin k) : U i * star (U i) = 1 := (h i).2
  constructor
  · rw [← multi_star,← multi_mul]
    simp only [h₁]
    exact powerMatrix_one k b
  · rw [← multi_star,← multi_mul]
    simp only [h₂]
    exact powerMatrix_one k b

def atSite (i : Fin k) (A : Mat b) (j : Fin k) : Mat b := if j = i then A else 1

theorem atSite_entry (i : Fin k) (A : Mat b) (x y : Word k b) :
    multi (atSite i A) x y =
      A (x i) (y i) * ∏ j ∈ univ.erase i, (1:Mat b) (x j) (y j) := by
  unfold multi
  rw [Matrix.of_apply,← Finset.mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp [atSite]
  · exact Finset.prod_congr rfl fun j hj => by simp [atSite,(mem_erase.mp hj).1]

def siteHom (i : Fin k) : Mat b →⋆ₙₐ[ℂ] Matrix (Word k b) (Word k b) ℂ where
  toFun A := multi (atSite i A)
  map_zero' := by ext x y; simp [atSite_entry]
  map_smul' c A := by ext x y; simp [atSite_entry,mul_assoc]
  map_add' A B := by ext x y; simp [atSite_entry,add_mul]
  map_mul' A B := by
    rw [← multi_mul]
    apply congrArg multi
    funext j
    by_cases h : j = i <;> simp [atSite,h]
  map_star' A := by
    rw [← multi_star]
    apply congrArg multi
    funext j
    by_cases h : j = i <;> simp [atSite,h]

theorem change_site (i : Fin k) (A : Mat b) (V : Fin k → Mat b) :
    multi (fun j => if j = i then A else V j) =
      siteHom i A * multi (fun j => if j = i then 1 else V j) := by
  change _ = multi (atSite i A) * _
  rw [← multi_mul]
  apply congrArg multi
  funext j
  by_cases h : j = i <;> simp [atSite,h]

theorem site_error (i : Fin k) (A B : Mat b) (V : Fin k → Mat b)
    (h : ∀ j, V j ∈ unitary (Mat b)) :
    ‖multi (fun j => if j = i then A else V j) - multi (fun j => if j = i then B else V j)‖ ≤
      ‖A-B‖ := by
  have hu : multi (fun j => if j = i then 1 else V j) ∈
      unitary (Matrix (Word k b) (Word k b) ℂ) := by
    apply multi_unitary
    intro j
    split
    · exact (unitary (Mat b)).one_mem
    · exact h j
  rw [change_site i A V,change_site i B V,← sub_mul,CStarRing.norm_mul_mem_unitary _ hu,← map_sub]
  exact NonUnitalStarAlgHom.norm_apply_le (siteHom i) (A-B)

theorem tensor_error (k : ℕ) {A B : Mat b} (ha : A ∈ unitary (Mat b))
    (hb : B ∈ unitary (Mat b)) :
    ‖powerMatrix k A - powerMatrix k B‖ ≤ k * ‖A-B‖ := by
  let D (s : Finset (Fin k)) (j : Fin k) := if j ∈ s then A else B
  have h (s : Finset (Fin k)) :
      ‖multi (D s) - powerMatrix k B‖ ≤ s.card * ‖A-B‖ := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show multi (D ∅) = powerMatrix k B by
        change multi (D ∅) = multi (fun _ : Fin k => B)
        simp [D]]
      simp
    | @insert i s hi ih =>
      have huv (j : Fin k) : D s j ∈ unitary (Mat b) := by
        unfold D
        split <;> assumption
      have he := site_error i A B (D s) huv
      have h₁ : (fun j => if j = i then A else D s j) = D (insert i s) := by
        funext j
        by_cases hji : j = i <;> simp [D,hji]
      have h₂ : (fun j => if j = i then B else D s j) = D s := by
        funext j
        by_cases hji : j = i <;> simp [D,hji,hi]
      rw [h₁,h₂] at he
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (multi (D s)) _).trans (add_le_add he ih)
  have hu : D univ = fun _ => A := by funext j; simp [D]
  have he := h univ
  rw [hu,card_univ,Fintype.card_fin] at he
  exact he

def wordMatrix (k : ℕ) (A : Matrix (Fin b) (Fin u) ℂ) :
    Matrix (Word k b) (Word k u) ℂ := Matrix.of fun x y => ∏ i, A (x i) (y i)

theorem wordMatrix_mul {v : ℕ} (k : ℕ) (A : Matrix (Fin b) (Fin u) ℂ)
    (B : Matrix (Fin u) (Fin v) ℂ) :
    wordMatrix k (A * B) = wordMatrix k A * wordMatrix k B := by
  ext x y
  simp only [wordMatrix,Matrix.mul_apply,Matrix.of_apply,Fintype.prod_sum,Finset.prod_mul_distrib]

theorem wordMatrix_star (k : ℕ) (A : Matrix (Fin b) (Fin u) ℂ) :
    wordMatrix k Aᴴ = (wordMatrix k A)ᴴ := by
  ext x y
  simp [wordMatrix]

def wordInclusion (k : ℕ) (e : Fin u ↪ Fin b) := wordMatrix k (inclusion e)

theorem wordInclusion_iso (k : ℕ) (e : Fin u ↪ Fin b) :
    (wordInclusion k e)ᴴ * wordInclusion k e = 1 := by
  rw [wordInclusion,← wordMatrix_star,← wordMatrix_mul,inclusion_iso]
  exact powerMatrix_one k u

theorem wordInclusion_le [NeZero u] (k : ℕ) (e : Fin u ↪ Fin b) :
    ‖wordInclusion k e‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (wordInclusion k e)
  rw [wordInclusion_iso,norm_one] at h
  nlinarith

theorem word_lifted_act (k : ℕ) (e : Fin u ↪ Fin b) (dual : Bool) (t : ℝ) (Z : Mat u) :
    powerMatrix k (lifted e dual t Z) * wordInclusion k e =
      wordInclusion k e * powerMatrix k (ideal dual t Z) := by
  change wordMatrix k (lifted e dual t Z) * wordMatrix k (inclusion e) =
    wordMatrix k (inclusion e) * wordMatrix k (ideal dual t Z)
  rw [← wordMatrix_mul,← wordMatrix_mul,lifted_act]

theorem wordMatrix_pow (k q : ℕ) (A : Mat b) :
    powerMatrix k (A^q) = powerMatrix k A ^ q := by
  induction q with
  | zero => rw [pow_zero,powerMatrix_one,pow_zero]
  | succ q ih => rw [pow_succ,powerMatrix_mul,ih,pow_succ]

def wordCall (k d : ℕ) (H : Block b (d+3)) := powerMatrix k (target d H)

theorem word_error [NeZero b] (e : Fin u ↪ Fin b) (dual : Bool) (k : ℕ)
    (hq : 0 < q) (ht : |t| ≤ 1) (hz : 2 * ‖Z‖ ≤ q)
    (hs : IsSelfAdjoint Z) (hy : IsSelfAdjoint Y)
    (hc : ‖Y-Z‖ ≤ η) (hm : radius b q d η ≤ 1/2) :
    ‖wordCall k d (pad e dual t q d k Y)^q - powerMatrix k (lifted e dual t Z)‖ ≤
      k * (q * radius b q d η) := by
  by_cases hk : k = 0
  · subst k
    have he (A : Mat b) : powerMatrix 0 A = 1 := by
      rw [← powerMatrix_one 0 b]
      ext x y
      simp [powerMatrix,Branching.tensorPower]
    rw [wordCall,he,he,one_pow,sub_self,norm_zero,Nat.cast_zero,zero_mul]
  have hu : target d (pad e dual t q d k Y) ∈ unitary (Mat b) :=
    hamiltonian_unitary (call_promise e dual k hq ht hz hy hc hm).1
  rw [wordCall,← wordMatrix_pow]
  exact (tensor_error k ((unitary _).pow_mem hu q) (lifted_unitary e dual t hs)).trans
    (mul_le_mul_of_nonneg_left (repeated_target e dual (Nat.pos_of_ne_zero hk) hq ht hz hs hy hc hm)
      (Nat.cast_nonneg _))

theorem embedded_error [NeZero b] [NeZero u] (e : Fin u ↪ Fin b) (dual : Bool) (k : ℕ)
    (hq : 0 < q) (ht : |t| ≤ 1) (hz : 2 * ‖Z‖ ≤ q)
    (hs : IsSelfAdjoint Z) (hy : IsSelfAdjoint Y)
    (hc : ‖Y-Z‖ ≤ η) (hm : radius b q d η ≤ 1/2) :
    ‖wordCall k d (pad e dual t q d k Y)^q * wordInclusion k e -
      wordInclusion k e * powerMatrix k (ideal dual t Z)‖ ≤ k * (q * radius b q d η) := by
  rw [← word_lifted_act,← Matrix.sub_mul]
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (wordInclusion_le k e)).trans
      (word_error e dual k hq ht hz hs hy hc hm))

end FourierSchur.DigitalPulse

end
end

-- Tensor Call State End
section

/-! # Lemma 3.3. The joint occupation state has norm one and the desired action -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.TensorCall
open ShearGatesWords (Block)
open ShearEndJoint (State operator)
open ShearEndUnitary (extended)
open TensorPad (T)
open TensorAction (compress active)
open SchurFront (VariableInput)
open scoped Classical ShearGatesPhysical

variable {l a p d : ℕ} [NeZero a]

theorem state_norm (ha : 2 ≤ a) (μ : Block a p → ℂ) (x : Block a p → VariableInput l a)
    (hμ : ∑ h, ‖μ h‖^2 = 1) : ‖state ha μ x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow,PiLp.norm_sq_eq_of_L2]
  have hp (t : T l a) : ‖state ha μ x t‖^2 =
      ∑ h, ‖μ h‖^2 * (∑ y, ‖TensorPad.f (x h) t y‖^2) := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [state_apply,norm_smul,mul_pow,TensorMatch.norm_pad]
  simp only [hp]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,TensorPad.norm_f,mul_one,hμ]

theorem state_operator (ha : 2 ≤ a) (w : Sample l a p d) :
    operator w.U (state ha w.weight w.src) = state ha w.weight w.dst := by
  apply PiLp.ext
  intro t
  apply PiLp.ext
  intro h
  change extended l (w.U h) (state ha w.weight w.src t h) = state ha w.weight w.dst t h
  rw [state_apply,state_apply,map_smul]
  by_cases hh : w.weight h = 0
  · rw [hh,zero_smul,zero_smul]
  rw [TensorAction.intertwine _ _ _ (promised_unitary (w.promise h hh)),
    controlled_branch w h hh]

end FourierSchur.TensorCall

end
end

-- Tensor Interface
section

/-! # Section 8. Identification of the occupation state on the wires of the shear -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FourierSchur.TensorPayload
open Model NandCompiler BitCircuit TensorPad
open TensorCall (header)
open SchurFront (VariableInput)
open scoped Classical
variable {l a : ℕ} [NeZero l] [NeZero a] {δ : ℝ}

theorem identification (ha : 2 ≤ a) : numbers (l:=l) ha = TensorCall.counts ha := by
  funext x
  rw [numbers,TensorCall.counts]
  apply Finset.sum_congr rfl
  intro t _
  have h := TensorMatch.sum_labels ha x t
    (fun v => ket (join (code (header t.val)) (code v)))
  simp only [coeff,source,GridFlagAux.code_pair]
  exact h

theorem conversion (ha : 2 ≤ a) (hl : l ≤ a^2) (he : 0 < δ) (he' : δ ≤ 1/10) :
    Routed (TensorCall.encoded (l:=l) ha) (TensorCall.counts ha)
      (TensorBill.pass l a δ) (δ+δ) := by
  rw [← identification]
  obtain ⟨w,hx,hy,c,hc,h⟩ := encode ha hl he he'
  exact ⟨w,hx,hy,c,hc,fun x => (h x).1⟩

end FourierSchur.TensorPayload

end
end

-- Query Pulse Threshold Layer
section

/-! # Lemma 6.1. Simultaneous error, query precision and gate cost of a layer -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.QueryPulseThreshold
open QuerySegments QuerySegmentsBank QueryPhysical QueryPulse Duhamel Model ElementaryFixed

variable {E U J X : Type} [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  {q L r n g : ℕ} {A C : ℝ} {Y : Fin q → End E}
  (F : Flow Y) (e : E →ₗᵢ[ℂ] U) (P : PiLp 2 (fun _ : J => U) →ₗᵢ[ℂ] Space n)

theorem layer (T : J → U →L[ℂ] U) (hL : threshold A C r ≤ L)
    (hc : ∀ j, Compiled e F L 2 9 r g (A+1) (5*(C+1)+1) (T j)) :
    ∃ z : J → RegisterWord q (segmentBits L 2 9 r (A+1) (5*(C+1)+1)),
      (∀ j, (z j).map Prod.fst = pattern L 2 q (g * meshSize L 2 9 r (A+1) (5*(C+1)+1)) ∧
        (z j).length ≤ L^pulseDegree A C r ∧ ∀ a ∈ z j, |val a.2| ≤ 1) ∧
      ∀ {lib : Library} {M d D G R b f t : ℕ} {δ : ℝ},
        Bank lib (callBits L A C r) M d D G R δ →
        (M:ℝ) ≤ Real.exp (C*L) → (d:ℝ) ≤ Real.exp (C*L) →
        δ ≤ Real.exp (-callExponent A C r * L) →
        2 ≤ t → b ≤ L^t → G ≤ L^t → R ≤ L^t → f ≤ M*L^t →
        Fits F e P X (callBits L A C r) M d D b f z →
        ∀ v : X → J → E, (∀ x, ‖input e P (v x)‖ ≤ 1) →
          TwoWay (fun x => input e P (v x)) (fun x => pack P (fun j => T j (e (v x j))))
            (M * L^(pulseDegree A C r + 4*t+12)) (Real.exp (-A*L)) := by
  obtain ⟨z,hz,hz'⟩ := compile_layer (X := X) F e P T (base hL).1 hc
  refine ⟨z,hz,?_⟩
  intro lib M d D G R b f t δ hB hM hd hδ ht hb hG hR hf hfit v hv
  have hp := precision hL hM hd (hB.letters.trans_le hB.scale) hδ
  have he := gate_cost hL hM ht hb hG hR hf
  obtain ⟨a,ha,c,hc',hc'',hw⟩ := hz' hB hp hfit v hv
  exact ⟨a,ha.trans he,c,hc'.trans he,hc''.trans he,hw⟩

end FourierSchur.QueryPulseThreshold

end
end

-- Query Segments Budget
section

/-! # The cost of all site and alphabet levels for one parameter query -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegmentsBudget
open QueryPulseThreshold QueryPulse QueryPhysical QuerySegmentsBank
open Model

variable {k d L r n M D G R t b f : ℕ} {A C δ : ℝ}
  {lib : Library} {X : Type} {x y : X → Space n}

theorem rounds_bound (hL : threshold A C r ≤ L)
    (hk : (k:ℝ) ≤ Real.exp (C*L)) (hd : (d:ℝ) ≤ Real.exp (C*L)) :
    2 * Nat.clog 2 k + (Nat.clog 2 k + 2) * Nat.clog 2 d ≤ L^6 := by
  have ha := (digits hL hk).1
  have hb := (digits hL hd).1
  have hl : 4 ≤ L^2 := (base hL).1.trans (Nat.le_self_pow (by decide) _)
  calc
    _ ≤ 2 * L^2 + 2 * L^2 * L^2 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
        (Nat.mul_le_mul (by omega) (by omega))
    _ ≤ 4 * L^2 * L^2 := by nlinarith [show L^2 ≤ L^2 * L^2 from
      Nat.le_mul_of_pos_right _ (by omega)]
    _ ≤ L^2 * L^2 * L^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl)
    _ = _ := by ring

theorem bill (hL : threshold (A+6) C r ≤ L)
    (hk : (k:ℝ) ≤ Real.exp (C*L)) (hd : (d:ℝ) ≤ Real.exp (C*L))
    (hM : (M:ℝ) ≤ Real.exp (C*L)) (ht : 2 ≤ t)
    (hb : b ≤ L^t) (hG : G ≤ L^t) (hR : R ≤ L^t) (hf : f ≤ M*L^t)
    (hu : let N := 2 * Nat.clog 2 k + (Nat.clog 2 k + 2) * Nat.clog 2 d
          TwoWay x y (N * (L^pulseDegree (A+6) C r * price M b G R f))
            (N * Real.exp (-(A+6)*L))) :
    TwoWay x y (M * L^(pulseDegree (A+6) C r + 4*t + 18)) (Real.exp (-A*L)) := by
  have hn := rounds_bound hL hk hd
  refine both ((two_way hu).mono ((Nat.mul_le_mul hn (gate_cost hL hM ht hb hG hR hf)).trans ?_) ?_)
  · rw [show pulseDegree (A+6) C r + 4*t + 18 = (pulseDegree (A+6) C r + 4*t + 12) + 6
      by omega, pow_add]
    exact le_of_eq (by ring)
  simpa using call_tolerance hn A

end FourierSchur.QuerySegmentsBudget

end
end

-- Query Segments Targets
section

/-! # The ideal phase-corrected program on physically encoded tableau columns -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open scoped Classical
namespace FourierSchur.QuerySegmentsTargets
open Matrix PhaseLogHecke PrefixCoordinates HeckeEncoding PhaseLogCoherent
open PhaseLogCalls PhaseLogRetained PhaseLogResult
open QueryPulse TwoGroupsCoherent

variable {J X : Type} [Fintype J] {n k d : ℕ}

abbrev Reg (k d : ℕ) := MixedConnection.Space (Sites k) (Fin d)
abbrev Coeff (J : Type) (k d : ℕ) := J → Labels k d → ℂ

def data (h : J → ℝ) (x : Coeff J k d) (j : J) : Reg k d :=
  WithLp.toLp 2 (fun u => (Wref k d (h j) *ᵥ x j) (β k d u))

def energy (x : Coeff J k d) := ∑ j, ∑ a, ‖x j a‖ ^ 2

omit [Fintype J] in
theorem data_apply (h : J → ℝ) (x : Coeff J k d) (j : J) (u : Sites k → Fin d) :
    data h x j u = (Wref k d (h j) *ᵥ x j) (β k d u) := rfl

omit [Fintype J] in
theorem op_data (M : Matrix (Register k d) (Register k d) ℂ)
    (h : J → ℝ) (x : Coeff J k d) (j : J) (u : Sites k → Fin d) :
    op k d M (data h x j) u = (M *ᵥ (Wref k d (h j) *ᵥ x j)) (β k d u) := by
  rw [op_apply]
  simp only [data_apply,Equiv.apply_symm_apply]

theorem data_norm (h : J → ℝ) (P : PiLp 2 (fun _ : J => Reg k d) →ₗᵢ[ℂ] Model.Space n)
    (x : Coeff J k d) : ‖pack P (data h x)‖ ^ 2 = energy x := by
  rw [pack,P.norm_map,PiLp.norm_sq_eq_of_L2,energy]
  apply Finset.sum_congr rfl
  intro j _
  change ‖data h x j‖ ^ 2 = _
  have hu := congrArg (fun t : ℝ => t^2)
    (Orthogonality.norm_mulVec (Wref k d (h j))
      (PhaseLogHecke.isometry (HeckeCharacter.realization k d) _) (x j))
  simp only [EuclideanSpace.norm_sq_eq] at hu
  refine Eq.trans ?_ hu
  rw [EuclideanSpace.norm_sq_eq]
  exact Fintype.sum_equiv (β k d) _ _ fun _ => rfl

variable [Nonempty (Fin d)]

theorem realize {A : ℝ} (ha : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℕ, 1 ≤ L →
      ∃ l : List Query, Inside (-1) l ∧ (l.length:ℝ) ≤ B*L^2 ∧
      ((k:ℝ) ≤ Real.exp L → (d:ℝ) ≤ Real.exp L →
      ∀ h : J → ℝ, (∀ j, h j ∈ Set.Icc (-1:ℝ) 0) →
      ∀ (P : PiLp 2 (fun _ : J => Reg k d) →ₗᵢ[ℂ] Model.Space n) (x : X → Coeff J k d),
        (∀ i, energy (x i) ≤ 1) →
        Close (fun i => pack P (fun j => op k d
          (run (family k d) (l.map (scale (-(h j))))) (data (fun _ => 0) (x i) j)))
          (fun i => pack P (data h (x i))) 0 (Real.exp (-A*L))) := by
  obtain ⟨B,hB,hh⟩ := TwoGroupsCoherent.coherent ha
  refine ⟨B,hB,fun L hL => ?_⟩
  obtain ⟨p,u,_,_,ha,hc⟩ := hh L (by exact_mod_cast hL)
  obtain ⟨_,hi,he⟩ := ha (-1) (by constructor <;> norm_num)
  refine ⟨program u p (-1),hi,he,?_⟩
  intro hk hd h hg P x hx
  refine Close.of_norm fun i => ?_
  rw [pack_error,square,tsum_fintype,Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos _).le,?_⟩
  have hf := (hc J (fun _ => k) (fun _ => d) h hg (fun _ => hk) (fun _ => hd)).2 (x i)
  refine le_trans (le_trans ?_ hf) (mul_le_of_le_one_right (sq_nonneg _) (hx i))
  apply Finset.sum_le_sum
  intro j _
  rw [EuclideanSpace.norm_sq_eq]
  refine le_of_eq (Fintype.sum_equiv (β k d) _ _ (fun z => ?_))
  rw [PiLp.sub_apply,op_data,data_apply,Pi.sub_apply,act,(ha _ (hg j)).1]

end FourierSchur.QuerySegmentsTargets

end
end

-- Interaction Layer Price Chain
section

/-! A billed sequence follows the retained digital time table, once per
occurrence, including every unoccupied request. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.InteractionLayerPrice
open Model QueryPhysical QuerySegmentsBank QueryPulse QuerySegments Duhamel ElementaryFixed
variable {J X E U : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {q n L p m r g K a M d D G R b f : ℕ} {A Z δ : ℝ}
  {lib : QueryPhysical.Library} {Y : Fin q → End E} (F : Flow Y)

theorem chain (hB : Bank lib a M d D G R δ)
    {u : ℕ} {enc : (J → E) → Space n}
    (hn : ∀ v w, (∀ j, ‖v j‖ = ‖w j‖) → ‖enc v‖ = ‖enc w‖)
    {z : J → RegisterWord q K} {v : X → J → E}
    (h : Trace F a M d D b f enc u z v) (hx : ∀ i, ‖enc (v i)‖ ≤ 1) :
    Paid lib (fun x => enc (v x)) (fun x => enc (QuerySegmentsBank.apply F z (v x)))
      (u * price M b G 0 f) (u * (capBill M*G)) (peak M D G)
      (u * accuracy a M d D δ) := by
  induction h with
  | nil v =>
    simpa [QuerySegmentsBank.apply,decode,evolve] using!
      (Paid.ordinary (lib:=lib) (H:=peak M D G) (Reach.refl (fun x => enc (v x))).close)
  | @cons u i t z v _ step _ ih =>
    have hm := ih (fun x => (hn _ _ (fun j => F.norm i _ _)).trans_le (hx x))
    have h' := (pulse hB step hx).trans hm
    have he (x : X) : QuerySegmentsBank.apply F (fun j => (i,t j)::z j) (v x) =
        QuerySegmentsBank.apply F z (fun j => F.P i (val (t j)) (v x j)) := by
      funext j
      simp only [QuerySegmentsBank.apply,decode,List.map_cons,evolve,mul_one,Module.End.mul_apply]
    simp only [he,Nat.cast_succ,add_mul,one_mul]
    rw [Nat.add_comm,Nat.add_comm (u * (capBill M*G)),add_comm ((u:ℝ)*_)]
    exact h'

variable [Fintype J] [Nonempty J] [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [CompleteSpace U] (e : E →ₗᵢ[ℂ] U) (P : PiLp 2 (fun _ : J => U) →ₗᵢ[ℂ] Space n)

theorem compile_layer (T : J → U →L[ℂ] U) (hL : 4 ≤ L)
    (hc : ∀ j, Compiled e F L p m r g (A+1) Z (T j)) :
    ∃ z : J → RegisterWord q (segmentBits L p m r (A+1) Z),
      (∀ j, (z j).map Prod.fst = pattern L p q (g * meshSize L p m r (A+1) Z) ∧
        (z j).length ≤ L^lengthExponent p m r (A+1) Z ∧ ∀ a ∈ z j, |val a.2| ≤ 1) ∧
      ∀ {lib : Library} {a M d D G R b f : ℕ} {δ : ℝ}, Bank lib a M d D G R δ →
        accuracy a M d D δ ≤ Real.exp (-(A+1+lengthExponent p m r (A+1) Z)*L) →
        Fits F e P X a M d D b f z →
        ∀ v : X → J → E, (∀ x, ‖input e P (v x)‖ ≤ 1) →
          Paid lib (fun x => input e P (v x)) (fun x => pack P (fun j => T j (e (v x j))))
            (L^lengthExponent p m r (A+1) Z * price M b G 0 f)
            (L^lengthExponent p m r (A+1) Z * (capBill M*G))
            (peak M D G) (Real.exp (-A*L)) := by
  obtain ⟨z,hz,he⟩ := table F e P T hc
  refine ⟨z,hz,?_⟩
  intro lib a M d D G R b f δ hB hδ ht v hv
  have htr := fits_trace F e P _ z (fun i => (hz i).1) (fun i => (hz i).2.2) ht v hv
  have h := chain F hB (input_eq e P) htr hv
  obtain ⟨j⟩ := ‹Nonempty J›
  have hl : (pattern L p q (g * meshSize L p m r (A+1) Z)).length ≤
      L^lengthExponent p m r (A+1) Z := by
    rw [← (hz j).1,List.length_map]
    exact (hz j).2.1
  have hend : Close (fun x => input e P (QuerySegmentsBank.apply F z (v x)))
      (fun x => pack P (fun j => T j (e (v x j)))) 0 (2*Real.exp (-(A+1)*L)) :=
    Close.of_norm (fun x => (he (v x)).trans (mul_le_of_le_one_right (by positivity) (hv x)))
  refine (h.trans (Paid.ordinary hend)).mono ?_ ?_ le_rfl ?_
  · rw [add_zero]; exact Nat.mul_le_mul_right _ hl
  · rw [add_zero]; exact Nat.mul_le_mul_right _ hl
  have hh := (mul_le_mul_of_nonneg_left hδ
    (Nat.cast_nonneg (pattern L p q (g * meshSize L p m r (A+1) Z)).length)).trans
      (call_tolerance hl (A+1))
  linarith [three_errors hL A]

end FourierSchur.InteractionLayerPrice

end
end

-- Query Segments Rows
section

/-!
# A single list of sector Hamiltonians for the full transport

The list is chosen before the real deformation parameter is supplied.
The exact row operators are assigned separately for each branch.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.QuerySegmentsRows
open Finset PrefixCoordinates QuerySegmentsFlow QuerySegmentsRotation QuerySegmentsTemplate
open QueryCapacity (Rect Row Wire zone)
open QueryCutTemplate (Matches)
open TwoGroupsCoherent (canonical family)

structure Stage (k d : ℕ) where
  q : ℕ
  g : ℕ
  T : ℕ → Submodule ℂ (WordCasimir.V (2*k) d)
  H : Fin q → Module.End ℂ (WordCasimir.V (2*k) d)

variable {k d w L p r : ℕ} {D h A C : ℝ}
abbrev Tile (k d : ℕ) := Rect (Sites k) (Fin d) × Finset (Fin d)

def Works (w L p r : ℕ) (A C : ℝ) (s : Stage k d) (W : O k d) : Prop :=
  W ∈ unitary (O k d) ∧ Built (source k) (s.T w) s.H L p r s.g A C W

def cut (D : ℝ) (xs : List (Tile k d)) : Stage k d :=
  ⟨3,4,sector (source k) xs,bank (source k) Prod.fst xs D⟩

def turn (b : Bool) (H : Fin (Nat.clog 2 k+1) →
    Module.End ℂ (WordCasimir.V (2*k) d)) : Stage k d :=
  ⟨Nat.clog 2 k+1,3,TransportLevel.pairSpace ((zone k b).map (source k).symm.toEmbedding) d,H⟩

def Allowed (D : ℝ) (s : Stage k d) : Prop :=
  (∃ b H, s = turn b H ∧ ∀ j, QueryRotation.Routed (source k) (Nat.clog 2 k)
    (zone k b) Prod.fst (D:ℂ)⁻¹ (H j)) ∨
  ∃ xs, s = cut D xs ∧ QueryCutLevelRows.Cuts xs

def Capacity (k L p : ℕ) : Prop := ((Nat.clog 2 k+1:ℕ):ℝ) ≤ (L:ℝ)^p ∧ (3:ℝ) ≤ (L:ℝ)^p

theorem rotate_rows (hk : 0 < k) (hd : 0 < d) (hD : 0 < D)
    (rs : List (Row (Sites k)))
    (hr : ∀ z ∈ rs, z.n ≤ 2^Nat.clog 2 k ∧ z.Valid (zone k z.b)) :
    ∃ ss : List (Stage k d), ss.length = rs.length ∧ (∀ s ∈ ss, Allowed D s) ∧
      ∀ {h : ℝ} {w L p r : ℕ} {A C : ℝ} {ls : List (List (O k d))},
        Data (2*k) d w L p r C D A h → Capacity k L p →
        List.Forall₂ (Row.matches Prod.fst univ h) rs ls →
        ∃ Ws, List.Forall₂ (Works w L p r A C) ss Ws ∧ Ws.reverse.prod = ls.flatten.reverse.prod := by
  induction rs with
  | nil =>
    refine ⟨[],rfl,by simp,?_⟩
    intro h w L p r A C ls _ _ hl
    cases hl
    exact ⟨[],.nil,rfl⟩
  | cons z rs ih =>
    obtain ⟨hn,h₁,h₂,h₃⟩ := hr z (by simp)
    obtain ⟨H,_,hR,hH⟩ := arm hk hd hD z.b hn h₁ h₂ h₃
    obtain ⟨ss,he,ha,hb⟩ := ih (fun y hy => hr y (List.mem_cons_of_mem _ hy))
    refine ⟨turn (k := k) (d := d) z.b H :: ss,by simp [he],?_,?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with he|he
      · exact .inl ⟨_,_,he,hR⟩
      · exact ha s he
    intro h w L p r A C ls hx hc hl
    cases hl with
    | @cons _ fs _ ls hf hl =>
      obtain ⟨Ws,hw,he⟩ := hb hx hc hl
      refine ⟨fs.reverse.prod :: Ws,.cons ⟨hf.2.2.2.2.1,hH hx hc.1 hf.2.2⟩ hw,?_⟩
      simp [he]

theorem cut_rows {rows : List (List (Tile k d))}
    {zs : List (List (Wire (Sites k) (Fin d)))} {bs : List (Finset ℕ)}
    (hm : List.Forall₂ (List.Forall₂ (Matches Prod.fst h)) rows zs)
    (hb : List.Forall₂ (QueryCut.Batch Prod.fst h univ univ) bs zs) :
    Data (2*k) d w L p r C D A h → Capacity k L p →
      List.Forall₂ (Works w L p r A C) (rows.map (cut D))
        (zs.map fun zs => (zs.map Prod.snd).prod) := by
  induction hm generalizing bs with
  | nil => exact fun _ _ => .nil
  | @cons xs ys rows zs hm _ ih =>
    cases hb with
    | cons hy hb =>
      have hh := ih hb
      intro hx hc
      obtain ⟨_,hU,_⟩ := QuerySegmentsStatic.signal hm hy.base
      exact .cons ⟨hU.2.2.1,alphabet (source k) hx hc.2 hm hy⟩ (hh hx hc)

def rounds (k d : ℕ) := 2 * Nat.clog 2 k + (Nat.clog 2 k+2) * Nat.clog 2 d

theorem family_rows [Nonempty (Fin d)] (hk : 0 < k) (hd : 0 < d) (hD : 0 < D) :
    ∃ ss : List (Stage k d), ss.length ≤ rounds k d ∧ (∀ s ∈ ss, Allowed D s) ∧
      ∀ {h : ℝ} {w L p r : ℕ} {A C : ℝ},
        Data (2*k) d w L p r C D A h → Capacity k L p →
        ∃ Ws, List.Forall₂ (Works w L p r A C) ss Ws ∧
          Ws.reverse.prod = op k d (family k d h) := by
  obtain ⟨rs,zs,hn,hr,hz,hlev,hh⟩ := QueryCutLevel.factor k d
  obtain ⟨ss,he,ha,hb⟩ := rotate_rows hk hd hD rs hr
  refine ⟨ss ++ zs.map (cut D),?_,?_,?_⟩
  · rw [List.length_append,List.length_map,hz,he,rounds]
    exact Nat.add_le_add_right hn _
  · intro s hs
    obtain ⟨_,_,_,hm,hc,_⟩ := hh 0
    rcases List.mem_append.mp hs with hs|hs
    · exact ha s hs
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hs
    exact .inr ⟨row,rfl,QueryCutLevelRows.cut_rows hm hc
      (QueryCapacity.plan_width (TwoGroupsCoherent.tree d).2.1 _) hlev row hrow⟩
  intro h w L p r A C hx hc
  obtain ⟨ls,ys,hl,hm,hy,hg⟩ := hh h
  obtain ⟨Ws,hw,hp⟩ := hb hx hc hl
  refine ⟨_,List.rel_append hw (cut_rows hm hy hx hc),?_⟩
  rw [List.reverse_append,List.prod_append,hp,hg]

end FourierSchur.QuerySegmentsRows

end
end

-- Krovi
section

/-! Appendix J, Lemma J.2, the one-call reduction. No polynomial
Fourier synthesis estimate is assumed. The explicit bound for the
exterior circuit even has a linear factor in place of the cubic factor. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.Krovi
open Model GateBounds SchurSlice

theorem linear_overhead {c : ℝ} (hc : 0 < c) :
    ∃ s : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ (n d : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ d →
      (d:ℝ) ≤ (n:ℝ)^c → 0 < ε → ε ≤ 1/10 →
      OneCall n d (K*n*Real.log (n/ε)^s) ε := by
  obtain ⟨s,hs⟩ := native
  exact ⟨s+1,factor c s,by unfold factor; positivity,
    fun n d ε hn hd hd' he he' =>
      (hs n d ε hn hd he he').mono (overhead s hc hn hd he he' hd')⟩

/-- One invocation of the complete fixed-length F_n, with the stated
cubic polylogarithmic upper bound on all the other gates. -/
theorem lemma_J_2_first {c : ℝ} (hc : 0 < c) :
    ∃ s : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ (n d : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ d →
      (d:ℝ) ≤ (n:ℝ)^c → 0 < ε → ε ≤ 1/10 →
      OneCall n d (K*(n:ℝ)^3*Real.log (n/ε)^s) ε ∧
      ∃ C : Circuit (W n+0), Fourier n 0 C (ε/6) ∧ C.length ≤ 90^(W n) ∧
        ∃ b, ∃ D : Circuit (B n d+b),
          (D.length:ℝ) ≤ C.length + K*(n:ℝ)^3*Real.log (n/ε)^s ∧ Accurate n d b D ε := by
  obtain ⟨s,hs⟩ := native
  refine ⟨s+1,factor c s,by unfold factor; positivity,fun n d ε hn hd hd' he he' => ?_⟩
  have h := (hs n d ε hn hd he he').mono (cubic s hc hn hd he he' hd')
  obtain ⟨C,hC,hf⟩ := exact_oracle hn
  have hε : Fourier n 0 C (ε/6) := fun x hx => (hf x hx).trans (by positivity)
  exact ⟨h,C,hε,hC,h.use hε⟩

/-- A second interface when the supplied Fourier circuit already
supports all length blocks coherently. -/
theorem coherent_fourier {c : ℝ} (hc : 0 < c) :
    ∃ s : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ (n d : ℕ) (ε g : ℝ), 2 ≤ n → 2 ≤ d →
      (d:ℝ) ≤ (n:ℝ)^c → 0 < ε → ε ≤ 1/10 →
      (full Main.data n).has g (ε/6) →
      ∃ a, ∃ C : Circuit (B n d+a),
        (C.length:ℝ) ≤ g + K*(n:ℝ)^3*Real.log (n/ε)^s ∧ Accurate n d a C ε := by
  obtain ⟨s,hs⟩ := SchurDirect.fixed_length
  refine ⟨s+1,factor c s,by unfold factor; positivity,fun n d ε g hn hd hd' he he' hf => ?_⟩
  have h : (short Main.data n d).has g (ε/2/3) := by
    rw [show ε/2/3 = ε/6 by ring]
    obtain ⟨a,C,hC,hf⟩ := hf
    refine ⟨a,C,hC,?_⟩
    rintro x y ⟨z,_,hx,hy⟩ hu
    exact hf x y ⟨z,fun _ h => False.elim (h trivial),hx,hy⟩ hu
  obtain ⟨a,C,hC,e⟩ := hs n d (ε/2) hn hd (by positivity) (by linarith) g h
  exact channel_of_task he.le ⟨a,C,hC.trans (add_le_add le_rfl (cubic s hc hn hd he he' hd')),
    fun x y hv hx => (e x y hv hx).1⟩

end FourierSchur.Krovi

end
end

-- Tensor Call Fourier
section

/-! # Lemma 3.3. Charging the four Fourier calls in Algorithm 8.1 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.TensorCall
open Model GateBounds SchurFront
open scoped Classical

theorem coherent_target (l a : ℕ) [NeZero l] [NeZero a] :
    @tableauState l a _ _ = @SchurPadBack.dst l a _ _ := rfl

def overhead (c l a : ℕ) (δ : ℝ) : ℝ :=
  4*l*(bits a:ℝ)*Real.log (2*l/δ)^c + 2*(exchange l a:ℝ)

/-- At positive capacity the overhead does not depend on the number of
classical controls. At capacity one even the Fourier calls are unnecessary. -/
theorem fourier_calls :
    ∃ c : ℕ, ∀ (l a : ℕ) [NeZero l] [NeZero a] (ha : 2 ≤ a)
      (δ : ℝ), 0 < δ → δ ≤ 1/10 → ∀ g : ℝ, (short Main.data l a).has g (δ/3) →
    ∀ {I : Type} [Fintype I] {P : I → Mat a → Prop} {t : ℕ} (p : I → Bits t),
      Function.Injective p → ∀ {C ε : ℝ},
      Routed
        (fun w : Data l a I P => controlled p (encoded ha ∘ w.src) w.weight)
        (fun w => controlled p (encoded ha ∘ w.dst) w.weight) C ε →
      RoutedBoth
        (fun w : Data l a I P => controlled p (variableSource ha ∘ w.src) w.weight)
        (fun w => controlled p (variableSource ha ∘ w.dst) w.weight)
        (4*g+overhead c l a δ+C) (4*δ+ε) := by
  obtain ⟨c,hc⟩ := SchurCoherent.lemma_3_1
  refine ⟨c,?_⟩
  intro l a _ _ ha δ hδ hδ' g hg I _ P t p hp C ε mid
  by_cases hl : 2 ≤ l
  · have hs := hc l a δ hl ha hδ hδ' g hg
    rw [← coherent_target] at hs
    rw [show 4*g+overhead c l a δ+C =
        4*(g+l*(bits a:ℝ)*Real.log (2*l/δ)^c)+2*(exchange l a:ℝ)+C
          by unfold overhead; ring]
    exact four_calls ha p hp hδ.le hs mid
  have hl' : l = 1 := by have := NeZero.pos l; omega
  subst l
  have hg' : 0 ≤ g := by
    obtain ⟨b,d,hd,_⟩ := hg
    exact (Nat.cast_nonneg _).trans hd
  have hlog : 0 ≤ Real.log (2*(1:ℝ)/δ) := Real.log_nonneg
    ((le_div_iff₀ hδ).mpr (by norm_num; linarith))
  obtain ⟨N,hx,hy,d,hd,he⟩ := controlled_circuit p hp _ _ le_rfl
    (tiny_encode ha).close.routed.both
  have hb : (d.length:ℝ) ≤ 2*g+2*(1:ℝ)*(bits a:ℝ)*Real.log (2*(1:ℝ)/δ)^c+
      (exchange 1 a:ℝ) := hd.trans (le_add_of_nonneg_left (by positivity))
  rw [show 4*g+overhead c 1 a δ+C =
      2*(2*g+2*(1:ℝ)*(bits a:ℝ)*Real.log (2*(1:ℝ)/δ)^c+(exchange 1 a:ℝ))+C
        by unfold overhead; push_cast; ring,show 4*δ+ε = 2*(2*δ)+ε by ring]
  have hh : (0:ℝ) ≤ 2*δ := by positivity
  exact sandwich d hx hy _ _ _ _ hb (fun w => (he w.src w.weight w.norm).trans hh)
    (fun w => (he w.dst w.weight w.norm).trans hh) mid

end FourierSchur.TensorCall

end
end

-- Small Digits Rounds
section

/-! The cost of amplification uses the square root of the actual
capacity. Padding to a power of two changes it by a constant factor. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace FourierSchur.SmallDigits
open SmallCycleControl (bits)
open SmallLayer (calls)
open SmallCornersBits (cap)
variable {k n : ℕ}

theorem binary_range (k : ℕ) : 2^bits k ≤ 2*(k+1) := by
  change 2^Nat.clog 2 (k+1) ≤ _
  cases he : Nat.clog 2 (k+1) with
  | zero => rw [pow_zero]; omega
  | succ b =>
    have h := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp
      (show b < Nat.clog 2 (k+1) by omega)
    rw [pow_succ]
    omega

theorem calls_le (k : ℕ) : (calls k : ℝ) ≤ 3 * Real.sqrt (k+1) := by
  have h := Nat.ceil_lt_add_one (Real.sqrt_nonneg (((2^bits k:ℕ):ℝ)))
  have h₁ : (((2^bits k:ℕ):ℝ)) ≤ 2*((k:ℝ)+1) := by exact_mod_cast binary_range k
  have h₂ : 1 ≤ Real.sqrt ((k:ℝ)+1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    simp
  have h₃ : Real.sqrt (((2^bits k:ℕ):ℝ)) ≤ 2 * Real.sqrt (k+1) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  unfold calls SmallErase.rounds
  linarith

theorem calls_linear (h : k+1 ≤ n) : (calls k : ℝ) ≤ 3*n := by
  refine (calls_le k).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [Real.sqrt_le_iff]
  have ht : (k:ℝ)+1 ≤ n := by exact_mod_cast h
  exact ⟨by positivity,ht.trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) k])⟩

def precision (n D : ℕ) := 8 + Nat.clog 2 n * 3 + D

theorem precision_bound (n D : ℕ) :
    256*n^3*2^D ≤ 2^precision n D := by
  rw [precision,pow_add,pow_add,pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.le_pow_clog (by decide : 1 < 2) n) _))

theorem addresses (h : k+1 ≤ n) (D : ℕ) : cap k ≤ 2^precision n D :=
  (SmallRows.cap_k k).trans (h.trans ((Nat.le_pow_clog (by decide : 1 < 2) n).trans
    (Nat.pow_le_pow_right (by decide) (by unfold precision; omega))))

end FourierSchur.SmallDigits

end
end

-- Small Growth
section

/-! The entry read from the addable list is the new final cell on both paths. -/
set_option autoImplicit false
set_option maxHeartbeats 530000
noncomputable section
namespace FourierSchur.SmallGrowth
open Tableaux (Shape SYT)
open SmallFourier SmallCornersBits SmallValid BitCircuit
open scoped Classical
variable {k : ℕ} {s : Shape k}

abbrev CellPos (k : ℕ) := Fin (k+1) × Fin (k+1)
abbrev Addr (k : ℕ) := SmallPrepare.Addr (cap k)
def address (u : Up s) : Addr k := code (up s u)
def cell (i : Item k) : CellPos k := (i.2.2,i.2.1)

theorem entry_cell (u : Up s) :
    cell ((book s).1 (up s u)) = SmallCorner.corner ((SmallCorner.rows s).symm u) := by
  obtain ⟨_|j,rfl⟩ := (chain s).surjective u
  · simp [book,up_chain,offset,cell,SmallCornersBits.rows,SmallCorner.corner,row_chain,SmallCorner.nextRow]
  · simp [book,up_chain,offset,entry,((ordered s).symm j).isLt,cell,SmallCornersBits.rows,
      SmallCorner.corner,row_chain,SmallCorner.nextRow]

theorem actual (u : Up s) :
    (extra u.property).val = cell ((book s).1 (up s u)) := by
  rw [entry_cell]
  let i := (SmallCorner.rows s).symm u
  have hs : SmallCorner.add i = u := (SmallCorner.rows s).apply_symm_apply _
  have hh : (extra u.property).val ∈ (SmallCorner.add i).val.val := by
    rw [hs]
    exact (extra u.property).property
  apply (Finset.mem_insert.mp hh).resolve_right
  intro h
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
  exact extra_new u.property p hp he

theorem cell_injective (u v : Up s)
    (h : cell ((book s).1 (up s u)) = cell ((book s).1 (up s v))) : u = v := by
  rw [entry_cell,entry_cell] at h
  exact (SmallCorner.rows s).symm.injective (Subtype.ext (congrArg Prod.fst h))

def extend (p : Path k) (a : CellPos k) : Path (k+1) :=
  ⟨Fin.lastCases a (fun i => YoungPrefix.liftPos (Nat.le_succ k) (p.data i))⟩

def attach (x : Label k) (a : CellPos k) : Label (k+1) :=
  (extend x.1 a,extend x.2 a)

theorem extend_path (u : Up s) (P : SYT s) :
    extend (path P) (cell ((book s).1 (up s u))) = path (grow u.property P) := by
  unfold extend path
  congr 1
  funext i
  cases i using Fin.lastCases with
  | last => simp only [path,Fin.lastCases_last,grow_inv_last,actual]
  | cast i => simp only [path,Fin.lastCases_castSucc,grow_inv,old]

theorem attach_pair (p : Step k) :
    attach (label p.1) (cell ((book p.1.1).1 (up p.1.1 p.2))) = label (pair p) := by
  exact Prod.ext (extend_path _ _) (extend_path _ _)

end FourierSchur.SmallGrowth

end
end

-- Small Growth Error
section

/-! The error of the address column on arbitrary (also subnormalized)
coherent vectors is controlled by the largest error of a single column. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace FourierSchur.SmallGrowth
open Model NandCompiler BitCircuit Finset COneCoherent
open SmallValid (Label label label_injective)
open SmallCornersBits (cap)
open SmallPrepare (digits)
open SmallColumn (ideal labelSpace labelCost)
open Tableaux (FourierLabel)
open scoped Classical
variable {k n : ℕ}

theorem columns {A J : Type} [Encoding A] [Fintype J] {a : J → A}
    (ha : Function.Injective a) {m w : ℕ} {δ : ℝ} (hd : 0 ≤ δ)
    {c : Circuit (width A+m+w)} {f g : J → Bits m → ℂ}
    (hc : COneCost.Column a f w c) (he : ∀ x, ∑ z, ‖f x z - g x z‖^2 ≤ δ^2)
    (hn : width A+m+w ≤ n) :
    ∃ b : Circuit n, b.length = c.length ∧ ∀ ψ : EuclideanSpace ℂ J,
      ‖run b (ReachPad (show width A ≤ n by omega) (∑ j, ψ j • ket (code (a j)))) -
        ReachPad (show width A+m ≤ n by omega) (super a g ψ)‖ ≤ δ * ‖ψ‖ := by
  obtain ⟨b,hb,eb⟩ := ReachPad_place hn c
  refine ⟨b,hb,fun ψ => ?_⟩
  have hs : source ha m ψ = clean _ m (∑ j, ψ j • ket (code (a j))) := by
    simp only [source,map_sum,map_smul,NandCompiler.clean_ket]
    rfl
  have e := eb (clean _ w (source ha m ψ))
  rw [run_source ha _ _ hc,hs] at e
  simp only [← ReachPad_add,ReachPad_comp] at e
  rw [e,← map_sub,LinearIsometry.norm_map,COneCoherent.difference,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _)),energy ha]
  refine (sum_le_sum (s:=Finset.univ) (g:=fun j => ‖ψ j‖^2 * δ^2)
    fun j _ => mul_le_mul_of_nonneg_left (he j) (sq_nonneg _)).trans_eq ?_
  rw [← sum_mul,← PiLp.norm_sq_eq_of_L2,mul_pow,mul_comm]

def loss (k L : ℕ) := 5*(cap k:ℝ)*COneError.scale L
theorem loss_nonneg (k L : ℕ) : 0 ≤ loss k L := by
  unfold loss COneError.scale
  positivity

abbrev Vector (k : ℕ) := EuclideanSpace ℂ (FourierLabel k)
def intermediate (z : FourierLabel k → ℂ) :=
  super label ideal (WithLp.toLp 2 z)

theorem initial (hk : 0 < k) (L : ℕ) (h : cap k ≤ 2^L)
    (hn : width (Label k)+digits (cap k)+labelSpace k L ≤ n)
    (hi : width (Label k) ≤ n) (hm : width (Label k)+digits (cap k) ≤ n) :
    ∃ c : Circuit n, c.length ≤ labelCost k L ∧ ∀ z : FourierLabel k → ℂ,
      ‖run c (ReachPad hi (SmallYoung.input z)) -
        ReachPad hm (intermediate z)‖ ≤
        loss k L * ‖(WithLp.toLp 2 z : Vector k)‖ := by
  obtain ⟨C,hC,f,hf,ef⟩ := SmallColumn.prepare_label hk L h
  obtain ⟨b,hb,eb⟩ := columns label_injective (loss_nonneg k L) hf (g:=ideal) ef hn
  refine ⟨b,hb.trans_le hC,fun z => ?_⟩
  unfold SmallYoung.input intermediate
  exact eb (WithLp.toLp 2 z)

end FourierSchur.SmallGrowth

end
end

-- Small Rows Charges
section

/-! Linear space and quasilinear gate bounds for a batch of row queries. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.SmallRows
open SmallValid (bits blocks spanSize)
open LabelConversion (digits)
open BitCircuit RoutingCircuit SparseLookup
variable {k n : ℕ}

theorem first_bound (hn : blocks k * n ≤ scale k) :
    firstPass k (digits k) n ≤ 200000000 * storeSize k := by
  have h₁ := Nat.mul_le_mul_left (spanSize k+n) (digit_cube k)
  have h₂ := span_scale k
  have h₃ := linear_count (small_count hn)
  have h₄ := (small_count hn).trans (room_scale k)
  unfold firstPass answerPrice rate
  linarith only [hn,h₁,h₂,h₃,h₄,room_scale k,unit_store k]

theorem second_bound (hn : blocks k * n ≤ scale k) :
    secondPass k (digits k) n ≤ 14 * storeSize k := by
  have h₁ := linear_count hn
  have h₂ := hn.trans (room_scale k)
  have h₃ := (small_count hn).trans (room_scale k)
  unfold secondPass maxPrice
  linarith only [h₁,h₂,h₃]

theorem scratch_bound (hn : blocks k * n ≤ scale k) :
    scratch k (digits k) n ≤ 4000000000 * storeSize k := by
  rw [scratch,kept_eq,← Nat.mul_assoc]
  have h := first_bound hn
  have h' := second_bound hn
  have h'' := linear_count hn
  omega

theorem price_bound (hn : blocks k * n ≤ scale k) :
    price k (digits k) n ≤ 100000000000 * (blocks k * storeSize k) := by
  have h := Nat.mul_le_mul_left (blocks k) (first_bound hn)
  have h' := second_bound hn
  have h₀ := Nat.le_mul_of_pos_left (storeSize k) (SmallValid.blocks_pos k)
  have he : width (Arr (digits k) n) = n*digits k := by
    simp only [Arr,width_function,Fintype.card_fin,SortedJoin.width_word]
  rw [price,he]
  linarith only [h,h',h₀,linear_count hn,linear_count (small_count hn),
    Nat.zero_le (storeSize k)]

end FourierSchur.SmallRows

end
end

-- Small Erase TM
section

/-! # A.7. Definition 2.1 for the actual one-gate family and its inverse

On the input tape k is in binary. The count of its bits is exactly the
width of a digit taking values in 0,...,k. The requested precision is
read after the separator. The time bound charges just one output gate.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SmallEraseTM
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryLoop (unary)
open A2TM
open SmallCycleControl (bits registers)
open TMPlaceCore (cat fast_unsigned)
open Polynomial (X eval_X)

def parameters : Encoding ℕ Bool where
  encode := encodeNat
  decode s := some (decodeNat s)
  decode_encode := by intro k; simp

theorem bit_length (k : ℕ) : (encodeNat k).length = bits k := by
  rw [← TMRequest.size_nat]
  change size k = Nat.clog 2 (k+1)
  apply Nat.le_antisymm
  · exact TMRequest.size_bound k _ (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) (k+1)))
  · exact Nat.clog_le_of_le_pow (Nat.succ_le_of_lt (TMRequest.value_lt k))

theorem query_eq (t : ℕ × ℕ) :
    query parameters t = unsigned t.1 ++ unsigned t.2 := by
  simp only [query,parameters,EffectiveLibraryOutput.request,unsigned,List.append_assoc]

def input (t : ℕ × ℕ) : Ix × Ix := (⟨bits t.1⟩,⟨t.2⟩)

theorem parse {width : ℕ → ℕ} (C : ∀ k, Circuit (width k)) :
    Writes (charge parameters C) (query parameters) (fun t => code (input t)) := by
  have hm : Fast (fun s : Tape => Ix.mk (TMParse.fieldBits s).length) :=
    (show Fast (fun a : List Bool => Ix.mk a.length) from TMReadTape.unary_count).comp
      TMParse.fieldBits_fast
  have hm' : Writes (charge parameters C) (query parameters) (fun t => code (Ix.mk (bits t.1))) := by
    have h := Poly.apply (show Poly (fun s : Tape => code (Ix.mk (TMParse.fieldBits s).length))
      from hm) (query_bound parameters C)
    simpa only [query_eq,TMParse.fieldBits_unsigned,bit_length] using h
  have hp : Writes (charge parameters C) (query parameters) (fun t => unsigned t.2) := by
    have h := Poly.apply (show Poly TMParse.rest from TMParse.rest_fast) (query_bound parameters C)
    simpa only [query_eq,TMParse.rest_unsigned] using h
  have hp' : Writes (charge parameters C) (query parameters) (fun t => code (Ix.mk t.2)) :=
    EffectiveLibraryArithmetic.decode (n:=fun t : ℕ × ℕ => t.2) hp X
      (fun t => by rw [eval_X,charge]; omega)
  exact EffectiveLibraryInteger.tuple hm' hp'

theorem uniform_tilt : Generation.Uniform parameters registers
    (fun k => [SmallErase.tilt (bits k)]) := by
  let C := fun k => [SmallErase.tilt (bits k)]
  have h := fast_id (α:=Ix × Ix)
  have hm := Small.of_fast h.fst
  obtain ⟨t,ht,et⟩ := tilt_record hm (Small.of_fast h.snd)
  have hw := fast_unsigned.comp (hm.add (Small.const 1)).binary
  apply (uniform_iff parameters C).mpr
  refine ⟨_,(cat hw ht).apply (u:=input) (parse C),?_⟩
  intro q
  refine ⟨[t (input q)],.cons (et (input q)) .nil,?_⟩
  rw [List.flatten_cons,List.flatten_nil,List.append_nil]
  rfl

theorem uniform_tilt_inverse : Generation.Uniform parameters registers
    (fun k => dagger [SmallErase.tilt (bits k)]) :=
  TMAdjoint.uniform_dagger uniform_tilt

end FourierSchur.SmallEraseTM

end
end

-- Query Narrow Factor
section

/-! Simultaneous timed rows for every value of the retained parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
noncomputable section
namespace FourierSchur.QuerySegmentsAncestry
open Finset PrefixCoordinates TwistTree QueryCutLevel
open QueryCapacity (Rect Wire plan plan_length template zone)
open QueryCutTemplate (Matches)
open TwoGroupsCoherent (canonical family)

theorem factor_timed (k d : ℕ) [Nonempty (Fin d)] :
    ∃ (rs : List (QueryCapacity.Row (Sites k))) (rows : List (Row (Sites k) d)),
      rs.length ≤ 2 * Nat.clog 2 k ∧
      (∀ r ∈ rs, r.n ≤ 2^Nat.clog 2 k ∧ r.Valid (zone k r.b)) ∧
      rows.length = (Nat.clog 2 k+2) * Nat.clog 2 d ∧
      (∀ row ∈ rows, ∃ n ≤ Nat.clog 2 d, Level n row) ∧ Later rows ∧
      ∀ h : ℝ, ∃ (ls : List (List (O k d))) (zs : List (List (Wire (Sites k) (Fin d)))),
        List.Forall₂ (QueryCapacity.Row.matches Prod.fst univ h) rs ls ∧
        List.Forall₂ (List.Forall₂ (Matches Prod.fst h)) rows zs ∧
        List.Forall₂ (QueryCut.Batch Prod.fst h univ univ) (plan (canonical d) (Nat.clog 2 k+2)) zs ∧
        (zs.map fun row => (row.map Prod.snd).prod).reverse.prod * ls.flatten.reverse.prod =
          op k d (family k d h) := by
  obtain ⟨s,rs,hv,ha,he,ht,hn,hr,hs⟩ := template k (univ : Finset (Fin d))
  have hu : s.support = univ := (congrArg List.toFinset he).trans (comb_support k)
  have hx := (schedule_timed Prod.fst (canonical d) (TwoGroupsCoherent.tree d).1
    (TwoGroupsCoherent.tree d).2.1 hv ha (Nat.clog 2 k+2) ht).rows
  rw [hu] at hx
  obtain ⟨rows,hlev,hrows⟩ := hx
  simp only [Nat.zero_add,(TwoGroupsCoherent.tree d).2.2] at hlev
  have hlen : rows.length = (Nat.clog 2 k+2) * Nat.clog 2 d := by
    obtain ⟨zs,hm,hb,_⟩ := hrows 0
    rw [hm.length_eq,← hb.length_eq,plan_length,(TwoGroupsCoherent.tree d).2.2]
  refine ⟨rs,rows,hn,hr,hlen,?_,chronological (k := Nat.clog 2 d) hv (fun i hi => (hlev i hi).2),?_⟩
  · intro row hrow
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hrow
    have hd : 0 < Nat.clog 2 d := Nat.pos_of_ne_zero (by
      intro hz
      rw [hz,mul_zero] at hlen
      omega)
    exact ⟨_,(Nat.mod_lt i hd).le,(hlev i hi).1⟩
  · intro h
    obtain ⟨ls,hl,hm⟩ := hs h
    obtain ⟨zs,hz,hb,hp⟩ := hrows h
    refine ⟨ls,zs,hl,hz,hb,?_⟩
    rw [hp,family,TwoGroupsConclusion.S,(op k d).apply_symm_apply]
    exact hm.correct (canonical d) (comb_valid k)

end FourierSchur.QuerySegmentsAncestry

end
end

-- Interaction Layer Ledger Sites
section

/-! Every site mask in a scheduled alphabet cut is a truncated power-of-two
interval. At the root the two children are the two entire arms. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.InteractionLayerLedger.Comb
open Finset TwistTree PrefixCoordinates QueryCapacity
open QuerySegmentsAncestry (At)
variable {b : Bool} {k n e : ℕ} {xs : List (Site (Sites k))}
  {x y : Site (Sites k)} {A : Finset (Sites k)}

def Block (b : Bool) (e : ℕ) (A : Finset (Sites k)) :=
  ∀ a ∈ A, ∀ z : Sites k, z ∈ A ↔ z.1 = b ∧ z.2.val / 2^e = a.2.val / 2^e

def Subtrees (b : Bool) (e : ℕ) (x : Site (Sites k)) :=
  ∀ n A, At x n A → ∃ j, j + n < e ∧ Block b j A

theorem Chunks.block (h : Chunks b xs e) (hx : x ∈ xs) : Block b e x.support := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  have ht (a : Sites k) : a ∈ xs[i].support ↔ a.1 = b ∧ a.2.val / 2^e = i := by
    rw [← h.2]
    exact ⟨fun ha => ⟨hi,ha⟩,fun ⟨_,ha⟩ => ha⟩
  intro a ha z
  rw [((ht a).mp ha).2]
  exact ht z

theorem Subtrees.node (hx : Subtrees b e x) (hy : Subtrees b e y)
    (hX : Block b e x.support) (hY : Block b e y.support) :
    Subtrees b (e+1) (.node x y) := by
  intro n A h
  cases n with
  | zero =>
    refine ⟨e,by omega,?_⟩
    rw [At] at h
    rcases h with rfl|rfl
    · exact hX
    · exact hY
  | succ n =>
    rw [At] at h
    obtain ⟨j,hj,hA⟩ := h.elim (hx n A) (hy n A)
    exact ⟨j,by omega,hA⟩

theorem Subtrees.join (hx : Subtrees b e x) (hy : Subtrees b e y)
    (hX : Block b e x.support) (hY : Block b e y.support) :
    Subtrees b (e+1) (joinSide b x y) := by
  unfold joinSide
  split
  · exact hy.node hx hY hX
  · exact hx.node hy hX hY

theorem pair_origin (ht : x ∈ pairSites b xs) :
    x ∈ xs ∨ ∃ u ∈ xs, ∃ v ∈ xs, x = joinSide b u v := by
  induction xs using List.twoStepInduction with
  | nil => simp [pairSites] at ht
  | singleton s => rw [pairSites] at ht; exact .inl ht
  | cons_cons u v ys ih _ =>
    rw [pairSites] at ht
    rcases List.mem_cons.mp ht with rfl|h
    · exact .inr ⟨u,by simp,v,by simp,rfl⟩
    rcases ih h with h|⟨u',hu,v',hv,rfl⟩
    · exact .inl (by simp [h])
    · exact .inr ⟨u',by simp [hu],v',by simp [hv],rfl⟩

theorem Chunks.combine (h : Chunks b xs e)
    (hs : ∀ x ∈ xs, Subtrees b e x) :
    ∀ x ∈ pairSites b xs, Subtrees b (e+1) x := by
  intro x hx
  rcases pair_origin hx with ha|⟨u,hu,v,hv,rfl⟩
  · intro n A ht
    obtain ⟨j,hj,hA⟩ := hs x ha n A ht
    exact ⟨j,by omega,hA⟩
  · exact (hs u hu).join (hs v hv) (h.block hu) (h.block hv)

theorem Chunks.finish (h : Chunks b xs e) (hs : ∀ x ∈ xs, Subtrees b e x)
    (hn : xs.length ≤ 2^n) : Subtrees b (e+n+1) (root b xs n) := by
  induction n generalizing e xs with
  | zero =>
    have he : Subtrees b e (Site.empty : Site (Sites k)) := by
      intro i A ha
      simp [At] at ha
    rw [pow_zero] at hn
    match xs with
    | [] =>
      intro i A ha
      change At Site.empty i A at ha
      simp [At] at ha
    | [x] =>
      exact he.join (hs x (by simp)) (by simp [Block]) (h.block (by simp))
    | _ :: _ :: _ => simp at hn
  | succ n ih =>
    have hp : (pairSites b xs).length ≤ 2^n := by
      rw [pair_count]
      rw [pow_succ] at hn
      omega
    rw [root,show e + (n+1)+1 = (e+1)+n+1 by omega]
    exact ih h.next (h.combine hs) hp

theorem branch_masks (b : Bool) (k : ℕ) :
    Subtrees b (Nat.clog 2 k+1) (branch k b) := by
  have hl : ((word k b).map Site.leaf).length ≤ 2^Nat.clog 2 k := by
    simpa [word] using Nat.le_pow_clog (by decide : 1 < 2) k
  have hs : ∀ x ∈ (word k b).map Site.leaf, Subtrees b 0 x := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    intro i A ha
    simp [At] at ha
  simpa only [zero_add,branch] using (chunks_word k b).finish hs hl

theorem branch_zone (b : Bool) (k : ℕ) : (branch k b).support = zone k b := by
  obtain ⟨_,_,_,eq,_,_,_,ht⟩ := Comb.fixed_half (univ : Finset (Fin 1)) b k
  obtain ⟨_,_,hm⟩ := ht 0
  rw [← eq,← hm.support]
  refine Subset.antisymm (in_zone b k) ?_
  intro a ha
  have hw : a ∈ word k b := List.mem_map.mpr ⟨a.2,by simp,Prod.ext (mem_filter.mp ha).2.symm rfl⟩
  rw [Site.support,List.mem_toFinset,half_leaves]
  split <;> simpa using hw

theorem root_mask (h : At (tree k) 0 A) : A = zone k false ∨ A = zone k true := by
  rw [tree,At,branch_zone,branch_zone] at h
  exact h

theorem child_mask (h : At (tree k) (n+1) A) :
    ∃ b j, j + n ≤ Nat.clog 2 k ∧ Block b j A := by
  rw [tree,At] at h
  rcases h with h|h
  · obtain ⟨j,hj,hu⟩ := branch_masks false k n A h
    exact ⟨false,j,by omega,hu⟩
  · obtain ⟨j,hj,hu⟩ := branch_masks true k n A h
    exact ⟨true,j,by omega,hu⟩

end FourierSchur.InteractionLayerLedger.Comb

end
end

-- Interaction Layer Layout Embed
section

/-! The ordered physical word on a chosen site enumeration. Coordinates
are changed on the entire entangled reference state, before any pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLayout
open Model BitCircuit QueryCapacityPack
open NandCompiler (ket join)
variable {S J : Type} [Fintype S] [DecidableEq S] [Fintype J] {n d t : ℕ}

def read (e : Fin n ≃ S) (v : Sector S d) : EuclideanSpace ℂ (Tableaux.Word n d) :=
  WithLp.toLp 2 (fun z => v (z ∘ e.symm))

theorem read_apply (e : Fin n ≃ S) (v : Sector S d) (w : Tableaux.Word n d) :
    read e v w = v (w ∘ e.symm) := rfl

theorem read_at (e : Fin n ≃ S) (v : Sector S d) (w : S → Fin d) :
    read e v (w ∘ e) = v w := by
  rw [read_apply,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]

def siteOrder (e : Fin n ≃ S) (d : ℕ) : (S → Fin d) ≃ Tableaux.Word n d where
  toFun w := w ∘ e
  invFun z := z ∘ e.symm
  left_inv w := by funext i; simp
  right_inv z := by funext i; simp

theorem read_norm (e : Fin n ≃ S) (v : Sector S d) : ‖read e v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  symm
  exact Fintype.sum_equiv (siteOrder e d) _ _ (fun w => by
    change _ = ‖read e v (w ∘ e)‖^2
    rw [read_at])

theorem loaded_embed (e : Fin n ≃ S) {τ : J → Bits t} (hτ : Function.Injective τ)
    (v : J → Sector S d) :
    embed d e hτ (WithLp.toLp 2 v) = loaded τ (fun i => read e (v i)) := by
  change (∑ z : J × (S → Fin d), v z.1 z.2 • ket (label e τ z)) = _
  unfold loaded
  refine Fintype.sum_equiv ((Equiv.refl J).prodCongr (siteOrder e d)) _ _ ?_
  intro z
  change _ = read e (v z.1) (z.2 ∘ e) • ket (label e τ z)
  rw [read_at]

open QueryPhysical ElementaryFixed
variable {K p : ℕ}

def maskL (e : Fin (K+K) ≃ S) (A : Finset S) : Bits K :=
  fun i => decide (e (Fin.castAdd K i) ∈ A)

def maskR (e : Fin (K+K) ≃ S) (B : Finset S) : Bits K :=
  fun i => decide (e (Fin.natAdd K i) ∈ B)

omit [Fintype S] in
theorem maskL_eq (e : Fin (K+K) ≃ S) (A : Finset S)
    (hA : ∀ i ∈ A, (e.symm i).val < K) (q : W p) (neg : Bool) (u : Bits K) :
    QueryPhysical.left (q,neg,maskL e A,u) = A.map e.symm.toEmbedding := by
  ext z
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have ht : e (Fin.castAdd K i) ∈ A := of_decide_eq_true (Finset.mem_filter.mp hi).2
    exact Finset.mem_map.mpr ⟨_,ht,e.symm_apply_apply _⟩
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
    let i := (⟨(e.symm x).val,hA _ hx⟩ : Fin K)
    have hi : Fin.castAdd K i = e.symm x := Fin.ext rfl
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by simp [maskL,hi,hx]⟩,hi⟩

omit [Fintype S] in
theorem maskR_eq (e : Fin (K+K) ≃ S) (B : Finset S)
    (hB : ∀ i ∈ B, K ≤ (e.symm i).val) (q : W p) (neg : Bool) (l : Bits K) :
    QueryPhysical.right (q,neg,l,maskR e B) = B.map e.symm.toEmbedding := by
  ext z
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have ht : e (Fin.natAdd K i) ∈ B := of_decide_eq_true (Finset.mem_filter.mp hi).2
    exact Finset.mem_map.mpr ⟨_,ht,e.symm_apply_apply _⟩
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
    let i := (⟨(e.symm x).val-K,by have := (e.symm x).isLt; omega⟩ : Fin K)
    have hi : Fin.natAdd K i = e.symm x := Fin.ext (Nat.add_sub_of_le (hB _ hx))
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by
        change decide (e (Fin.natAdd K i) ∈ B) = true
        rw [hi,e.apply_symm_apply]
        exact decide_eq_true hx⟩,hi⟩

end FourierSchur.InteractionLayerLayout

end
end

-- Exterior Power Moment Joint
section

/-! I.1. Preparation and ordered moments in the very same joint word
register as the exact pulse. Each local letter carries its group tag. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.ExteriorPowerMoment.Physical
open Finset Flow MixedConnection HilbertConnection HaarOrder
open scoped Classical
variable {G W : Type} [Fintype G] [DecidableEq G] [Fintype W] [DecidableEq W] {r v : ℕ}

abbrev Joint (W G : Type) [Fintype G] [DecidableEq G] [Fintype W] [DecidableEq W]
    (r : ℕ) := Space (Addresses W G r) (Letters G r)

def vacuum (w : W → Letters G r) : Joint W G r := Port.inject (ψ G r) w

theorem vacuum_norm (w : W → Letters G r) : ‖vacuum w‖^2 = 1 := by
  rw [vacuum,Port.inject_norm,ψ_norm]

def auxiliary (G : Type) [Fintype G] [DecidableEq G] (r : ℕ) (d : W → Bool) :
    Matrix (Letters G r) (Letters G r) (Op (Joint W G r)) :=
  (r:ℂ)⁻¹ • blocks Prod.fst (fun g =>
    units (Letters G r) (polarity G r d) (group W r g))

def gate (d : W → Bool) (e : Minor.Label G (r+r)) : Op (Joint W G r) :=
  auxiliary G r d (e.1,e.2.2) (e.1,e.2.1)

theorem gate_entries (r : ℕ) (d : W → Bool) :
    Port.Entries (r:ℂ)⁻¹ (gate (G:=G) (r:=r) d) := by
  intro g i j F x
  rw [gate,auxiliary,Matrix.smul_apply,Flow.blocks,Matrix.of_apply,if_pos rfl,units,Matrix.of_apply,
    _root_.smul_apply,PiLp.smul_apply,smul_eq_mul]
  unfold block group
  rw [sum_image (fun p _ q _ h => congrArg Prod.snd (Sum.inr.inj h))]
  have h (p : Fin (r*r)) : polarity G r d (.inr (g,p)) = false := rfl
  simp only [oriented,h,Bool.false_eq_true,if_false,_root_.sum_apply,
    WithLp.ofLp_sum,Finset.sum_apply,letter_apply]

theorem joint_expectation (w : W → Letters G r) (d : W → Bool) (L : List (Minor.Label G (r+r))) :
    inner ℂ (vacuum w) ((L.map (gate d)).prod (vacuum w)) =
      inner ℂ (ψ G r) ((L.map (generator (r:=r))).prod (ψ G r)) := by
  exact Port.expectation (ψ G r) (entries r) (gate_entries r d) w L

theorem joint_estimate (w : W → Letters G r) (d : W → Bool)
    (hr : 0 < r) (a b : Fin v → Bool) :
    ∃ n, n ≤ (2*v)^v ∧ ∃ p : Fin n → Equiv.Perm (Fin v), ∃ c : Fin n → ℂ,
      (∀ z, ‖c z‖ * (r:ℝ)^distance (p z) ≤ 1) ∧
      ∀ (g : Fin v → G) (x y : Fin v → Fin r),
        let f := (Fin.natAdd r : Fin r → Fin (r+r))
        let L := labels a b g x y
        let value := ∑ z, if ∀ i, g i = g (p z i) ∧ a i = b (p z i) ∧ x i = y (p z i)
          then c z else 0
        inner ℂ (vacuum w) ((L.map (gate d)).prod (vacuum w)) = value ∧
        Minor.mixed (r : ℂ)⁻¹ L (Minor.character f) 1 = value ∧
        Minor.mixed (r : ℂ)⁻¹ L (Minor.logarithmic f) 1 = value := by
  obtain ⟨n,hn,p,c,hc,h⟩ := determinant_estimate G hr a b
  refine ⟨n,hn,p,c,hc,?_⟩
  intro g x y
  refine ⟨?_,(h g x y).2⟩
  rw [joint_expectation,labels,List.map_ofFn]
  exact (h g x y).1

end FourierSchur.ExteriorPowerMoment.Physical

end
end

-- Append Insert
section

/-! # Lemma 5.5. Simultaneous insertion in the two tableaux

On each side the lower row labels retain their original clock. Their
zero slots specify exactly the two increasing maps of the upper paths.
The residual labels determine these same lower records after insertion.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.AppendInsert
open HeckeEncoding HeckeSplit CutRatioDelete CutInsert
open AlphabetMask (low)
open AlphabetRestriction (lengths lengths_mono)
open CutWidthProjection
open CutWidth (cutoff)
open HeckeFactor (U)
open Tableaux (width)
open CutLaw (act)
open Finset
variable {k m n r c d u h M w v : ℕ} {t : ℝ}

abbrev Marks (k : ℕ) := Bool → Fin k → Fin (k+1)

def marked (u : ℕ) (p : Labels k c) : Marks k :=
  fun b i => if u ≤ row p b i then
    Fin.succ (Tableaux.row ((PathMarginals.turn b p).2.1.val.symm i)) else 0

theorem marked_val (u : ℕ) (p : Labels k c) (b : Bool) (i : Fin k) :
    (marked u p b i).val = if u ≤ row p b i then row p b i + 1 else 0 := by
  unfold marked
  split <;> rfl

theorem marked_zero (u : ℕ) (p : Labels k c) (b : Bool) (i : Fin k) :
    marked u p b i = 0 ↔ row p b i < u := by
  rw [← Fin.val_inj, marked_val]
  simp

theorem mark_iff {p q : Labels k c} (he : marked u p = marked u q) (b : Bool) (i : Fin k) :
    row p b i < u ↔ row q b i < u := by
  rw [← marked_zero,← marked_zero,he]

theorem mark_row {p q : Labels k c} (he : marked u p = marked u q) (b : Bool) (i : Fin k)
    (hi : u ≤ row p b i) : row p b i = row q b i := by
  have hq := le_of_not_gt (mt (mark_iff he b i).mpr hi.not_gt)
  have hh := congrArg (fun f : Marks k => (f b i).val) he
  simp only [marked_val,if_pos hi,if_pos hq] at hh
  exact Nat.succ.inj hh

theorem upper_le {p : Labels k c} {a : Labels m u} {e}
    (ha : Upper p a e) : m ≤ k := by
  simpa using Fintype.card_le_of_injective (e false) (ha.mono false).injective

theorem upper_size {p q : Labels k c} {a : Labels m u} {a' : Labels n u} {e e'}
    (he : marked u p = marked u q) (ha : Upper p a e) (ha' : Upper q a' e') :
    m = n := by
  rw [ha.card false,ha'.card false]
  exact congrArg card (filter_congr fun i _ => mark_iff he _ i)

theorem slots_unique {p q : Labels k c} {a a' : Labels m u} {e e'}
    (he : marked u p = marked u q) (ha : Upper p a e) (ha' : Upper q a' e') :
    e = e' := by
  funext b
  apply ((ha.mono b).range_inj (ha'.mono b)).mp
  ext i
  rw [ha.kept,ha'.kept]
  exact mark_iff he b i

theorem restore {p q : Labels k c} {a : Labels m u} {e e'}
    (he : marked u p = marked u q) (ha : Upper p a e) (ha' : Upper q a e') :
    p = q := by
  obtain rfl := slots_unique he ha ha'
  apply CutRatioUnique.row_ext
  intro b i
  rcases lt_or_ge (row p b i) u with hi|hi
  · obtain ⟨j,rfl⟩ := (ha.kept b i).mpr hi
    exact (ha.rows b j).trans (ha'.rows b j).symm
  · exact mark_row he b i hi

variable {p q : Labels k (r+c)} {a a' : Labels m (r+d)}
  {y y' : Residual k r c} {z z' : Residual m r d}

def recover (d : ℕ) (y : Residual k r c) (b : Bool) (i : Fin k) : ℕ :=
  match flat y b i with
  | .inl _ => 0
  | .inr j => if d ≤ j then r+j+1 else 0

theorem recover_eq (hr : Recorded p y a z) (b : Bool) (i : Fin k) :
    recover d y b i = (marked (r+d) p b i).val := by
  obtain ⟨e,ha,hk,hl⟩ := hr
  rw [marked_val]
  unfold recover
  rcases lt_or_ge (row p b i) (r+d) with hi|hi
  · rw [if_neg hi.not_ge]
    obtain ⟨j,rfl⟩ := (ha.kept b i).mpr hi
    rw [hk]
    cases hx : flat z b j with
    | inl x => rfl
    | inr x => exact if_neg (flat_lt _ _ _ _ hx).not_ge
  · rw [if_pos hi,hl b i hi]
    dsimp
    rw [if_pos (by omega : d ≤ row p b i - r)]
    omega

theorem recover_unique (hr : Recorded p y a z) {a'' : Labels n (r+d)} {z'' : Residual n r d}
    (hr' : Recorded q y a'' z'') : marked (r+d) p = marked (r+d) q := by
  funext b i
  exact Fin.ext ((recover_eq hr b i).symm.trans (recover_eq hr' b i))

theorem transfer {e'} (hr : Recorded p y a z)
    (he : marked (r+d) p = marked (r+d) q) (ha' : Upper q a' e') :
    Recorded q y a' z := by
  obtain ⟨e,ha,hk,hl⟩ := hr
  obtain rfl := slots_unique he ha ha'
  refine ⟨e,ha',hk,?_⟩
  intro b i hi
  have hh := mark_row he.symm b i hi
  rw [hh]
  exact hl b i (hh ▸ hi)

theorem mutually_unique (hr : Recorded p y a z) (hr' : Recorded q y' a' z') :
    y = y' ↔ marked (r+d) p = marked (r+d) q ∧ z = z' := by
  constructor
  · rintro rfl
    have he := recover_unique hr hr'
    exact ⟨he,((transfer hr he hr'.choose_spec.1).input_unique hr').2⟩
  · rintro ⟨he,rfl⟩
    exact (transfer hr he hr'.choose_spec.1).output_unique hr'

theorem upper_lengths {p : Labels k c} {a : Labels m u} {e}
    (ha : Upper p a e) (j : ℕ) (hj : j < u) :
    lengths a.1.val j = lengths p.1.val j := by
  rw [row_count a false,row_count p false]
  refine card_bij (fun i _ => e false i) ?_
    (fun _ _ _ _ h => (ha.mono false).injective h) ?_
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(ha.rows false i).trans (mem_filter.mp hi).2⟩
  · intro i hi
    have h := (mem_filter.mp hi).2
    obtain ⟨l,rfl⟩ := (ha.kept false i).mpr (h.trans_lt hj)
    exact ⟨l, mem_filter.mpr ⟨mem_univ _,(ha.rows false l).symm.trans h⟩,rfl⟩

theorem upper_width {p : Labels k c} {a : Labels m u} {e}
    (hu : 0 < u) (ha : Upper p a e) :
    width a.1.val = width p.1.val := by
  rw [width_first,width_first,upper_lengths ha 0 hu]

theorem flat_lengths (y : Residual k r c) (b : Bool) (j : ℕ) :
    lengths y.2.1.val j = (univ.filter fun i => flat y b i = Sum.inr j).card := by
  rw [← CutLaw.output_total k le_rfl b y,output_tally,tally]
  exact congrArg card (filter_congr fun i _ => and_iff_right i.isLt)

theorem inserted_lengths (hr : Recorded p y a z) (j : ℕ) (hj : j < d) :
    lengths y.2.1.val j = lengths z.2.1.val j := by
  obtain ⟨e,ha,hk,hl⟩ := hr
  rw [flat_lengths y false,flat_lengths z false]
  symm
  refine card_bij (fun i _ => e false i) ?_
    (fun _ _ _ _ h => (ha.mono false).injective h) ?_
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(hk false i).trans (mem_filter.mp hi).2⟩
  · intro i hi
    have h := (mem_filter.mp hi).2
    have hu : row p false i < r+d := by
      by_contra! hh
      have := Sum.inr.inj (h.symm.trans (hl false i hh))
      omega
    obtain ⟨l,rfl⟩ := (ha.kept false i).mpr hu
    exact ⟨l, mem_filter.mpr ⟨mem_univ _,(hk false l).symm.trans h⟩,rfl⟩

theorem inserted_width (hd : 0 < d) (hr : Recorded p y a z) :
    width y.2.1.val = width z.2.1.val := by
  rw [width_first,width_first,inserted_lengths hr 0 hd]

theorem capacities (hd : 0 < d) (hr : Recorded p y a z) (hw : width z.2.1.val ≤ v) :
    z.1.1.val ≤ d*v ∧ width y.2.1.val ≤ v ∧ y.1.1.val ≤ c*v := by
  have hh := (inserted_width hd hr).trans_le hw
  exact ⟨length_le z.2 hw,hh,length_le y.2 hh⟩

theorem row_size {p : Labels k c} (i : ℕ) (hi : i < c) :
    (i+1) * lengths p.1.val i ≤ k := by
  have h₁ : (∑ _ ∈ range (i+1), lengths p.1.val i) ≤ ∑ j ∈ range (i+1), lengths p.1.val j :=
    sum_le_sum fun j hj => lengths_mono _ (Nat.le_of_lt_succ (mem_range.mp hj))
  have h₂ := sum_le_sum_of_subset (f := lengths p.1.val) (range_mono hi)
  rw [size_eq _ p.1.property] at h₂
  simpa using h₁.trans h₂

theorem lower_width {p : Labels k c} (hk : k ≤ M) (hw : width p.1.val ≤ w) (hu : 0 < u)
    (huc : u < c) (j : ℕ) (hj : u ≤ j) :
    lengths p.1.val j ≤ min w (M/(u+1)) ∧ lengths p.1.val j ≤ cutoff M u w := by
  have h₁ := (lengths_mono p.1.val (Nat.zero_le j)).trans ((width_first _).symm.trans_le hw)
  have h₂ : (u+1) * lengths p.1.val j ≤ M :=
    (Nat.mul_le_mul_left _ (lengths_mono _ hj)).trans ((row_size (p:=p) u huc).trans hk)
  have h₃ : lengths p.1.val j ≤ M/(u+1) := by
    rw [Nat.le_div_iff_mul_le (by omega),mul_comm]
    exact h₂
  refine ⟨le_min h₁ h₃,le_min h₁ ?_⟩
  have h₄ := (Encoding.up_bounds (2*M) u hu).1
  exact Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right _ (show u ≤ u+1 by omega)).trans (h₂.trans ((by omega : M ≤ 2*M).trans h₄))) hu

end FourierSchur.AppendInsert

end
end

-- Row Recursion Split Physical
section

/-! The cost of the complete local split and inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.RowRecursionSplit
open AppendRoute BitCircuit Model NandCompiler
variable {M r d : ℕ}

theorem bill (hm : 0 < M) (hn : r+d ≤ 2*M) :
    192*(forwardPrice M + inversePrice M) +
    3*(8*Nat.clog 2 (M+1) + 8*(M*size M) +
      2*(M*Nat.clog 2 (r+d)) + 2*(M*Nat.clog 2 d)) ≤ fee M := by
  let L := Nat.clog 2 (M+1)+1
  have hs : size M ≤ L := size_le M
  have hl : 1 ≤ L := Nat.succ_pos _
  have hw : Nat.clog 2 (M+1) < L := Nat.lt_succ_self _
  have hu : unitPrice M ≤ 800*L^3 := by
    have hx := Nat.pow_le_pow_left (show size M + 1 ≤ 2*L by omega) 2
    have hy : L^2 ≤ L^3 := Nat.pow_le_pow_right hl (by decide)
    unfold unitPrice
    nlinarith only [hx,hy]
  have hc : L ≤ L^3 := Nat.le_self_pow (by decide) _
  have hk := Nat.le_mul_of_pos_left (L^3) hm
  have hr : readPrice M ≤ 20*(M*L^3) := by
    have he : 4*size M+7+2+Nat.clog 2 (M+1)*3 ≤ 16*L^3 := by omega
    have h := Nat.mul_le_mul_left M he
    rw [Nat.mul_left_comm M 16] at h
    unfold readPrice
    omega
  have hg : Nat.clog 2 (r+d) ≤ L :=
    (Nat.clog_mono_right _ (by omega : r+d ≤ 2*M+1)).trans hs
  have hd : Nat.clog 2 d ≤ L := (Nat.clog_mono_right _ (by omega : d ≤ r+d)).trans hg
  have hs' := Nat.mul_le_mul_left M (hs.trans hc)
  have hg' := Nat.mul_le_mul_left M (hg.trans hc)
  have hd' := Nat.mul_le_mul_left M (hd.trans hc)
  have hu' := Nat.mul_le_mul_left M hu
  rw [Nat.mul_left_comm M 800] at hu'
  have hq : charge M = 10000*(M*L^3) := Nat.mul_assoc _ _ _
  have hf : fee M = 15000000*(M*L^3) := Nat.mul_assoc _ _ _
  unfold forwardPrice inversePrice
  rw [hq,hf]
  omega

def inputBits (hd : 2 ≤ d) (z : Input M r d) :=
  RectOne.variableWord (d:=r+d) (by omega) z.1 (first z)

def splitBits (hd : 2 ≤ d) (z : Input M r d) :=
  join (code (z.1,retained z))
    (RectOne.variableWord (d:=d) (by omega) (residualLength z) z.2.2.2)

theorem source_code (hd : 2 ≤ d) (z : Input M r d) :
    code (source hd z) = inputBits hd z := by
  simp only [source,inputBits,RectOne.variableWord,dif_pos (show 2 ≤ r+d by omega),
    HodgeLift.code_prod,SchurFront.variableWord]

theorem target_code (hd : 2 ≤ d) (z : Input M r d) :
    code (target hd z) = splitBits hd z := by
  simp only [target,splitBits,RectOne.variableWord,dif_pos hd,HodgeLift.code_prod,
    SchurFront.variableWord]

theorem split_word (hd : 2 ≤ d) (hn : r+d ≤ 2*M) :
    Reach (fun z : Input M r d => ket (inputBits hd z)) (fun z => ket (splitBits hd z))
      (fee M) := by
  have h := Reach.of_from (forward hd hn) (backward hd hn)
  simp only [source_code,target_code] at h
  refine h.mono ?_
  have hM : 0 < M := by omega
  apply le_trans _ (bill hM hn)
  simp only [Tableaux.Word,Reg,width_product,width_function,Fintype.card_fin]
  change 192*(forwardPrice M + inversePrice M) + 3 *
    ((Nat.clog 2 (M+1) + M * Nat.clog 2 (r+d)) +
      ((Nat.clog 2 (M+1) + M*size M) + (Nat.clog 2 (M+1) + M * Nat.clog 2 d))) ≤ _
  omega

theorem merge_word (hd : 2 ≤ d) (hn : r+d ≤ 2*M) :
    Reach (fun z : Input M r d => ket (splitBits hd z)) (fun z => ket (inputBits hd z))
      (fee M) :=
  (split_word hd hn).symm

end FourierSchur.RowRecursionSplit

end
end

-- Init Physical
section

/-!
# Lemma 5.3. Physical initialization, including the collision branch

The initial permutation is supplied in the length-tagged Fourier register.
Fresh letters fill the suffix and the collision branch retains the padded
image list. The clean reference state occupies the zero-flag branch. Width
and gate costs are charged in terms of b, with d + M ≤ 2^b.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open scoped Classical
namespace FourierSchur.InitPhysical
open InitLayout InitPacking InitWires

variable {M d b : ℕ}

def budget (M b : ℕ) := 10^51 * M * (b+1)^20

theorem price (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    front M d b + InitUniform.budget M d b + back M d b ≤ budget M b := by
  have h := InitWires.bounded hm hd hb
  have h₁ := InitUniform.bound M d b hm hd (by omega)
  have h₂ : 10^12*M*(b+1)^3 ≤ 10^12*M*(b+1)^20 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have h₃ := h.trans h₂
  unfold budget
  rw [Nat.mul_assoc (10^51)]
  rw [Nat.mul_assoc (10^12)] at h₃
  rw [Nat.mul_assoc (10^50)] at h₁
  omega

theorem flagged (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    Close (@src M) (signal d) (budget M b) (M * (2:ℝ)⁻¹ ^ (8*b)) := by
  have h := InitUniform.uniform M d b hm hd (by omega)
  exact (((setup hm d b).close.trans h).trans (finish hm hd b).close).mono
    (price hm hd hb) (by simp)

theorem small (M : ℕ) (hd : 2 ≤ d) (hb : d ≤ 2^b) :
    M * (2:ℝ)⁻¹ ^ (8*b) ≤ (M:ℝ) / Real.sqrt d := by
  rw [inv_pow,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply inv_anti₀ (by positivity)
  have hh : (d:ℝ) ≤ 2^b := by exact_mod_cast hb
  have hs : Real.sqrt d ≤ (d:ℝ) :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ d by omega)))
  exact hs.trans
    (hh.trans (pow_le_pow_right₀ (by norm_num) (by omega)))

theorem initialization (hm : 2 ≤ M) (hd : M ≤ d) (hb : d+M ≤ 2^b) :
    Close (@src M) (desired d) (budget M b) (3 * (M:ℝ) / Real.sqrt d) := by
  have h := flagged hm (hm.trans hd) hb
  have h' := Close.of_norm (InitPacking.error (show 0 < d by omega) hd)
  refine (h.trans h').mono (by omega) ?_
  have he := small M (hm.trans hd) (show d ≤ 2^b by omega)
  exact (add_le_add he le_rfl).trans (le_of_eq (by ring))

theorem reverse (hm : 2 ≤ M) (hd : M ≤ d) (hb : d+M ≤ 2^b) :
    Close (@desired M d) src (budget M b) (3 * (M:ℝ) / Real.sqrt d) :=
  (initialization hm hd hb).symm

end FourierSchur.InitPhysical

end
end

-- Tensor Call Shear
section

/-! # Algorithm 8.1. Executing the joint shear on the compressed row amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.TensorCall
open scoped Classical ShearGatesPhysical
open ShearEndBudget (bound)
open ShearEndEncoder (threshold)

theorem shear {τ : ℝ} (hτ : Rank.omega < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (l a p κ d : ℕ) [NeZero l] (A c L : ℝ),
      ∀ ha : 2 ≤ a, 1 ≤ p → l ≤ a^2 → d ≤ p → 0 ≤ A → 1 ≤ L →
      (a:ℝ) ≤ Real.exp (c*L) → threshold A c * L ≤ (κ:ℝ) →
      RoutedBoth
        (fun w : Sample l a p d => TensorShear.encode (state ha w.weight w.src))
        (fun w => TensorShear.encode (state ha w.weight w.dst))
        (bound K τ a p κ) (Real.exp (-A*L)) := by
  obtain ⟨K,hK,h⟩ := TensorShear.implementation hτ
  refine ⟨K,hK,?_⟩
  intro l a p κ d _ A c L ha hp hl hd hA hL hn hk
  let : NeZero a := ⟨by omega⟩
  have hs := h l a p κ d A c L ha hp hl hd hA hL hn hk (Sample l a p d)
    (fun w => w.U) (fun w => state ha w.weight w.src)
    (fun w => state_norm ha w.weight w.src w.norm) (state_promise ha)
  simpa only [state_operator] using hs

end FourierSchur.TensorCall

end
end

-- Query Pulse Threshold Flow
section

/-!
# Lemma 6.1. Applying the price and precision bounds to the physical generators

All branches use the same generator family and subspace. The witnesses
for preservation and self-adjointness are proofs and can be chosen once.
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
noncomputable section
namespace FourierSchur.QueryPulseThreshold
open QuerySegments QuerySegmentsFlow QuerySegmentsBank QueryPhysical QueryPulse Model
open QueryFlow TransportAdjoint WordCasimir ElementaryFixed

open Duhamel
def Guaranteed {E U J : Type} (X : Type) [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  (L r g : ℕ) (A C : ℝ) {q n : ℕ}  {Y : Fin q → End E}
  (F : Flow Y) (e : E →ₗᵢ[ℂ] U) (P : PiLp 2 (fun _ : J => U) →ₗᵢ[ℂ] Space n)
    (T : J → U →L[ℂ] U) : Prop :=
    ∃ z : J → RegisterWord q (segmentBits L 2 9 r (A+1) (5*(C+1)+1)),
      (∀ j, (z j).map Prod.fst = pattern L 2 q (g * meshSize L 2 9 r (A+1) (5*(C+1)+1)) ∧
        (z j).length ≤ L^pulseDegree A C r ∧ ∀ a ∈ z j, |val a.2| ≤ 1) ∧
      ∀ {lib : Library} {M d D G R b f t : ℕ} {δ : ℝ},
        Bank lib (callBits L A C r) M d D G R δ →
        (M:ℝ) ≤ Real.exp (C*L) → (d:ℝ) ≤ Real.exp (C*L) →
        δ ≤ Real.exp (-callExponent A C r * L) →
        2 ≤ t → b ≤ L^t → G ≤ L^t → R ≤ L^t → f ≤ M*L^t →
        Fits F e P X (callBits L A C r) M d D b f z →
        ∀ v : X → J → E, (∀ x, ‖input e P (v x)‖ ≤ 1) →
          TwoWay (fun x => input e P (v x)) (fun x => pack P (fun j => T j (e (v x j))))
            (M * L^(pulseDegree A C r + 4*t+12)) (Real.exp (-A*L))

theorem guarantee {E U J X : Type} [Fintype J] [Nonempty J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [CompleteSpace U] {L r g q n : ℕ} {A C : ℝ}
    {Y : Fin q → End E}
    (F : Flow Y) (e : E →ₗᵢ[ℂ] U) (P : PiLp 2 (fun _ : J => U) →ₗᵢ[ℂ] Space n)
    (T : J → U →L[ℂ] U) (hL : threshold A C r ≤ L)
    (hc : ∀ j, Compiled e F L 2 9 r g (A+1) (5*(C+1)+1) (T j)) :
    Guaranteed X L r g A C F e P T :=
  layer F e P T hL hc

theorem shared {E U J X : Type} [Fintype J] [Nonempty J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [CompleteSpace U] {L r g q n : ℕ} {A C : ℝ}
    {I B : Prop} (Y : I → Fin q → End E) (F : ∀ i : I, B → Flow (Y i))
    (e : E →ₗᵢ[ℂ] U) (P : PiLp 2 (fun _ : J => U) →ₗᵢ[ℂ] Space n)
    (T : J → U →L[ℂ] U) (hL : threshold A C r ≤ L)
    (hc : ∀ j, ∃ (i : I) (b : B), Compiled e (F i b) L 2 9 r g (A+1) (5*(C+1)+1) (T j)) :
    ∃ (i : I) (b : B), Guaranteed X L r g A C (F i b) e P T := by
  obtain ⟨i,b,_⟩ := hc (Classical.choice ‹Nonempty J›)
  refine ⟨i,b,guarantee (F i b) e P T hL ?_⟩
  intro j
  exact (hc j).choose_spec.choose_spec

attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global Guaranteed

attribute [local instance 2500] InnerProductSpace.toNormedSpace

variable {J X S : Type} [Fintype J] [Nonempty J] [Fintype S] [DecidableEq S]
  {k d q L r n g : ℕ} {A C : ℝ} (s : Fin k ≃ S)
  (T : Submodule ℂ (V k d)) (H : Fin q → Module.End ℂ (V k d))
  (P : PiLp 2 (fun _ : J => MixedConnection.Space S (Fin d)) →ₗᵢ[ℂ] Model.Space n)

theorem sector_shared (U : J → HilbertConnection.Op (MixedConnection.Space S (Fin d)))
    (hL : threshold A C r ≤ L)
    {I B : Prop} (Y : I → Fin q → End (Sector T)) (F : ∀ i : I, B → Flow (Y i))
    (e : Sector T →ₗᵢ[ℂ] MixedConnection.Space S (Fin d))
    (hc : ∀ j, ∃ (i : I) (b : B),
        Compiled (E := Sector T) (U := MixedConnection.Space S (Fin d)) (G := Y i) e (F i b)
          L 2 9 r g (A+1) (5*(C+1)+1) (U j)) :
    ∃ (i : I) (b : B),
      Guaranteed (E := Sector T) (U := MixedConnection.Space S (Fin d)) (Y := Y i)
        X L r g A C (F i b) e P U :=
  shared (X := X) (E := Sector T) (U := MixedConnection.Space S (Fin d))
    (L := L) (n := n) (J := J) (A := A) (C := C) (r := r) (q := q) (g := g)
    (I := I) (B := B) Y F e P U hL hc

theorem built_layer (U : J → HilbertConnection.Op (MixedConnection.Space S (Fin d)))
    (hL : threshold A C r ≤ L)
    (hc : ∀ j, Built s T H L 2 r g (A+1) (C+1) (U j)) :
    ∃ (hi : ∀ i, Preserves T (H i)) (ha : ∀ i, Adj (H i) (H i)),
      Guaranteed (E := Sector T) (U := MixedConnection.Space S (Fin d)) (Y := QueryFlow.Y H hi) X L r g A C
        (pulses H hi ha) (embed s T) P U :=
  sector_shared (X := X) (g := g) (q := q) T P U hL
    (I := ∀ i, Preserves T (H i)) (B := ∀ i, Adj (H i) (H i))
    (QueryFlow.Y (S := T) H) (pulses (S := T) H) (embed s T) hc

end FourierSchur.QueryPulseThreshold

end
end

-- Query Narrow Targets
section

/-! # The ideal phase-corrected program on physically encoded tableau columns -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open scoped Classical
namespace FourierSchur.QuerySegmentsTargets
open Matrix PhaseLogHecke PrefixCoordinates HeckeEncoding PhaseLogCoherent
open PhaseLogCalls PhaseLogRetained PhaseLogResult
open QueryPulse TwoGroupsCoherent

variable {J X : Type} [Fintype J] {n k d : ℕ}

variable [Nonempty (Fin d)]

theorem realize_program {A : ℝ} (ha : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℕ, 1 ≤ L →
      ∃ l : List Query, (∃ u p, l = PhaseLogResult.program u p (-1)) ∧ Inside (-1) l ∧ (l.length:ℝ) ≤ B*L^2 ∧
      ((k:ℝ) ≤ Real.exp L → (d:ℝ) ≤ Real.exp L →
      ∀ h : J → ℝ, (∀ j, h j ∈ Set.Icc (-1:ℝ) 0) →
      ∀ (P : PiLp 2 (fun _ : J => Reg k d) →ₗᵢ[ℂ] Model.Space n) (x : X → Coeff J k d),
        (∀ i, energy (x i) ≤ 1) →
        Close (fun i => pack P (fun j => op k d
          (run (family k d) (l.map (scale (-(h j))))) (data (fun _ => 0) (x i) j)))
          (fun i => pack P (data h (x i))) 0 (Real.exp (-A*L))) := by
  obtain ⟨B,hB,hh⟩ := TwoGroupsCoherent.coherent ha
  refine ⟨B,hB,fun L hL => ?_⟩
  obtain ⟨p,u,_,_,ha,hc⟩ := hh L (by exact_mod_cast hL)
  obtain ⟨_,hi,he⟩ := ha (-1) (by constructor <;> norm_num)
  refine ⟨program u p (-1),⟨u,p,rfl⟩,hi,he,?_⟩
  intro hk hd h hg P x hx
  refine Close.of_norm fun i => ?_
  rw [pack_error,square,tsum_fintype,Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos _).le,?_⟩
  have hf := (hc J (fun _ => k) (fun _ => d) h hg (fun _ => hk) (fun _ => hd)).2 (x i)
  refine le_trans (le_trans ?_ hf) (mul_le_of_le_one_right (sq_nonneg _) (hx i))
  apply Finset.sum_le_sum
  intro j _
  rw [EuclideanSpace.norm_sq_eq]
  refine le_of_eq (Fintype.sum_equiv (β k d) _ _ (fun z => ?_))
  rw [PiLp.sub_apply,op_data,data_apply,Pi.sub_apply,act,(ha _ (hg j)).1]

end FourierSchur.QuerySegmentsTargets

end
end

-- Query Segments Controlled
section

/-! # The retained real parameter and the normalized forward input of each query -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
open scoped Classical
namespace FourierSchur.QuerySegmentsFlags
open Matrix PrefixCoordinates QueryPhysical QueryPulse Model
open PhaseLogCalls PhaseLogRetained QuerySegmentsConjugate TwoGroupsCoherent

variable {k d n r D L : ℕ} [Nonempty (Fin d)] {X J : Type}

theorem scaled {h : J → ℝ} (hh : ∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r)
    {q : Query} (hq : q.parameter ∈ Set.Icc (-1:ℝ) 0) (j : J) :
    -1 ≤ (branch h q j).parameter ∧ (branch h q j).parameter ≤ 0 ∧
      D * |(branch h q j).parameter| ≤ (L:ℝ)^r := by
  obtain ⟨h₁,h₂,h₃⟩ := hh j
  change -1 ≤ -h j * q.parameter ∧ -h j * q.parameter ≤ 0 ∧
      D * |-h j * q.parameter| ≤ (L:ℝ)^r
  have hn : 0 ≤ -h j := by linarith
  have he : |q.parameter| ≤ 1 := abs_le.mpr ⟨hq.1,le_trans hq.2 (by norm_num)⟩
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_left hq.1 hn],
    mul_nonpos_of_nonneg_of_nonpos hn hq.2,?_⟩
  rw [abs_mul,abs_neg]
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (abs_nonneg _) he) (Nat.cast_nonneg _)) h₃

theorem family_unitary (k d : ℕ) [Nonempty (Fin d)] (a : ℝ) :
    family k d a ∈ unitary (Mat k d) := by
  have hu := TwistTree.eval_unitary Prod.fst a (canonical d) (TwistTree.comb k)
  exact ⟨by rw [family,TwoGroupsConclusion.S,← map_star,← map_mul,hu.1,map_one],
    by rw [family,TwoGroupsConclusion.S,← map_star,← map_mul,hu.2,map_one]⟩

theorem gate_unit (k d : ℕ) [Nonempty (Fin d)] (q : Query) (hq : q.parameter ≤ 0) :
    op k d (PhaseLogCalls.gate (family k d) q) ∈ unitary (O k d) := by
  have hu := gate_unitary (S := family k d)
    (fun a _ => (family_unitary k d a).1) q (Set.left_mem_Icc.mpr hq)
  have hv := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hu
  constructor
  · rw [← map_star,← map_mul,Matrix.star_eq_conjTranspose,hu,map_one]
  · rw [← map_star,← map_mul,Matrix.star_eq_conjTranspose,hv,map_one]

variable [Fintype J] (P : PiLp 2 (fun _ : J => U k d) →ₗᵢ[ℂ] Model.Space n)

def normalized (v : X → J → U k d) := ∀ x, ‖pack P (v x)‖ ≤ 1

omit [Nonempty (Fin d)] in
theorem normalized_of {v u : X → J → U k d} (hv : normalized P v)
    (hu : ∀ x j, ‖u x j‖ = ‖v x j‖) : normalized P u := by
  intro x
  refine le_trans (le_of_eq ?_) (hv x)
  rw [pack,pack,P.norm_map,P.norm_map]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2,hu]

theorem ready_norm (h : J → ℝ) {l : List Query}
    (hn : ∀ q ∈ l, ∀ j, (branch h q j).parameter ≤ 0)
    {domain : Query → (X → J → U k d) → Prop} {v : X → J → U k d}
    (hv : normalized P v) (hd : Ready h (family k d) domain l v) :
    Ready h (family k d) (fun q x => normalized P x ∧ domain q x) l v := by
  induction l generalizing v with
  | nil => trivial
  | cons q l ih =>
    rw [Ready] at hd ⊢
    have hm (x : X) (j : J) : ‖next h (family k d) q v x j‖ = ‖v x j‖ :=
      ContinuousLinearMap.norm_map_of_mem_unitary (gate_unit k d _ (hn q (by simp) j)) _
    refine ⟨⟨normalized_of P hv ?_,hd.1⟩,ih (fun z hz => hn z (List.mem_cons_of_mem _ hz))
      (normalized_of P hv hm) hd.2⟩
    intro x j
    specialize hm x j
    unfold next at hm
    simp only [source,start,mirror]
    split_ifs <;> simp [bar_norm,hm]

end FourierSchur.QuerySegmentsFlags

end
end

-- Query Segments Initial Arm
section

/-! # Lemma 6.1. Width of the two physical words at parameter zero -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.QuerySegmentsWidth
open Tableaux HeckeEncoding PhaseLogCoherent PrefixCoordinates WordCasimir
open RectTrace SiteWidth SiteRestriction BlockWidth QueryFlow QueryCapacity
open scoped Matrix Classical
variable {k d w : ℕ}

/-- Ordinary Schur coefficients are real, so the two arms are exchanged
by transposing the matrix unit. -/
theorem W1_flip {s : Shape k} (P Q : SYT s) (hd : height s ≤ d)
    (x y : Word k d) : W1 P Q hd x y = W1 Q P hd y x := by
  rw [W1_formula,W1_formula]
  congr 1
  apply Finset.sum_congr rfl
  intro G _
  rw [RectPhase.basis_amplitude G P x,RectPhase.basis_amplitude G Q y,
    Complex.star_def,Complex.conj_ofReal,Complex.conj_ofReal,mul_comm]

def paired (b : Bool) (y z : Word k d) : PhaseLogHecke.Register k d :=
  if b then (y,z) else (z,y)

theorem arm_width (a : Labels k d) (ha : width a.1.val ≤ w) (b : Bool) (y : Word k d) :
    Width w ((vec k d).symm fun z => Wref k d 0 (paired b y z) a) := by
  rcases a with ⟨⟨s,hd⟩,P,Q⟩
  change width s ≤ w at ha
  intro l hl
  rw [LinearEquiv.apply_symm_apply,Wref,PhaseLogHecke.at_zero]
  have he (U : SYT s) (G : SSYT s d) : l ≠ ⟨s,G,U⟩ := by
    rintro rfl
    exact (not_lt_of_ge ha) hl
  cases b
  · change Canonical.transform (fun z => W1 P Q hd z y) l = 0
    simp_rw [W1_flip P Q hd]
    exact RectChange.support Q P hd y l (he P)
  · exact RectChange.support P Q hd y l (he Q)

theorem superposed_arm (x : Labels k d → ℂ) (hx : ∀ a, w < width a.1.val → x a = 0)
    (b : Bool) (y : Word k d) :
    Width w ((vec k d).symm fun z => (Wref k d 0 *ᵥ x) (paired b y z)) := by
  intro l hl
  rw [LinearEquiv.apply_symm_apply]
  have hs : (fun z => (Wref k d 0 *ᵥ x) (paired b y z)) =
      ∑ a, x a • (fun z => Wref k d 0 (paired b y z) a) := by
    funext z
    rw [Matrix.mulVec,dotProduct,Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  change SlotBlocks.S k d _ l = 0
  rw [hs,map_sum,Finset.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [map_smul,Pi.smul_apply]
  rcases le_or_gt (width a.1.val) w with ha|ha
  · have hh := arm_width a ha b y l hl
    rw [LinearEquiv.apply_symm_apply] at hh
    exact (congrArg (x a • ·) hh).trans (smul_zero _)
  · rw [hx a ha,zero_smul]

theorem change_order {n : ℕ} {f : Word k d → ℂ} (hf : Width w ((vec k d).symm f))
    (p : Fin k ≃ Fin n) :
    Width w ((vec n d).symm fun z => f (z ∘ p)) := by
  have hn : k = n := by simpa using Fintype.card_congr p
  subst n
  have h := slot_width hf p
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

end FourierSchur.QuerySegmentsWidth

end
end

-- Interaction Layer Width Generator
section

/-! The masks above realize the exact generator at every control value. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.InteractionLayerAddress
open Finset QueryFlow QueryCapacity QueryRotation MixedConnection
open InteractionLayerLedger.Comb (axisFor axis)
variable {k m n d : ℕ} {S : Type} [Fintype S] [DecidableEq S]
  {E : Finset S} {A B : Fin m → Finset S}

theorem realize (e : Fin k ≃ S) (o : S → Bool) (δ : ℂ) (d : ℕ) (hl : m ≤ 2^n)
    (hd : ∀ i, Disjoint (A i) (B i))
    (he : ∀ i, A i ∪ B i ⊆ E)
    (hp : Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j))) (i : Fin (n+1)) :
    let P := left hl A B i
    let Q := right hl A B i
    Pulse (fun j => ⟨P j,Q j,(univ : Finset (Fin d))⟩) ∧
    (∀ j, P j ∪ Q j ⊆ E) ∧
    global e (axisFor e o δ d hl A B i) = δ • ∑ j, coupling o (P j) (Q j) univ := by
  obtain ⟨hP,hQ,hc⟩ := binary hl A B d hd he hp i
  have h := exact_masks e o δ d _ _ hP hQ hc
  cases i using Fin.cases with
  | zero => exact h
  | succ l => exact h

end FourierSchur.InteractionLayerAddress

end
end

-- Query Segments Layer
section

/-! # Digitally controlled alphabet and site rows at the actual slot interface -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.QuerySegmentsLayer
open PrefixCoordinates QuerySegmentsFlow QuerySegmentsRotation QuerySegmentsRows
open QuerySegmentsBank QuerySegments QueryPulse QueryPhysical QueryFlow ElementaryFixed Model

/-- One digital table and its prescribed action at each control value. -/
structure Layer (J : Type) (k d w m : ℕ) where
  s : Stage k d
  T : J → O k d
  unit : ∀ j, T j ∈ unitary (O k d)
  inv : ∀ i, Preserves (s.T w) (s.H i)
  self : ∀ i, TransportAdjoint.Adj (s.H i) (s.H i)
  z : J → RegisterWord s.q m

attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {J X : Type} {n k d w L p r a M D G R b f m : ℕ} {δ A C : ℝ}
  {lib : Library}

abbrev Full (k d : ℕ) := MixedConnection.Space (Sites k) (Fin d)

def bits (L p r : ℕ) (A C : ℝ) := segmentBits L p 9 r (A+1) (5*C+1)
def exponent (p r : ℕ) (A C : ℝ) := lengthExponent p 9 r (A+1) (5*C+1)
def tally (L p r : ℕ) (A C : ℝ) (M b G R f : ℕ) :=
  L^exponent p r A C * price M b G R f
def tolerance (L p r : ℕ) (A C : ℝ) :=
  Real.exp (-(A+1+exponent p r A C)*L)

variable [Fintype J] [Nonempty J]
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

def Wired (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)
    (X : Type) (a M D b f : ℕ) (y : Layer J k d w m) :=
  Fits (E := Sector (y.s.T w)) (U := Full k d) (pulses y.s.H y.inv y.self)
    (embed (source k) (y.s.T w)) P X a M d D b f y.z

def Admits (y : Layer J k d w m) (v : X → J → Full k d) : Prop :=
  ∀ x j, ∃ u : Sector (y.s.T w), embed (source k) (y.s.T w) u = v x j

def step (y : Layer J k d w m) (v : X → J → Full k d) : X → J → Full k d :=
  fun x j => y.T j (v x j)

def Valid (X : Type) (L p r : ℕ) (A C : ℝ) (y : Layer J k d w (bits L p r A C)) : Prop :=
  (∀ j, (y.z j).map Prod.fst =
    pattern L p y.s.q (y.s.g * meshSize L p 9 r (A+1) (5*C+1)) ∧
    (y.z j).length ≤ L^exponent p r A C ∧ ∀ u ∈ y.z j, |val u.2| ≤ 1) ∧
  ∀ {lib : Library} {a M D G R b f : ℕ} {δ : ℝ}, Bank lib a M d D G R δ →
    accuracy a M d D δ ≤ tolerance L p r A C → Wired P X a M D b f y →
    ∀ v : X → J → Full k d, (∀ x, ‖pack P (v x)‖ ≤ 1) → Admits y v →
      Close (fun x => pack P (v x)) (fun x => pack P (step y v x))
        (tally L p r A C M b G R f) (Real.exp (-A*L))

theorem stream {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {q g : ℕ} {Y : Fin q → Duhamel.End E} (F : Duhamel.Flow Y)
    (e : E →ₗᵢ[ℂ] Full k d) (hL : 4 ≤ L) (T : J → O k d)
    (hc : ∀ j, Compiled e F L p 9 r g (A+1) (5*C+1) (T j)) :
    ∃ z : J → RegisterWord q (bits L p r A C),
      (∀ j, (z j).map Prod.fst = pattern L p q (g * meshSize L p 9 r (A+1) (5*C+1)) ∧
      (z j).length ≤ L^exponent p r A C ∧ ∀ u ∈ z j, |val u.2| ≤ 1) ∧
      ∀ {lib : Library} {a M D G R b f : ℕ} {δ : ℝ}, Bank lib a M d D G R δ →
        accuracy a M d D δ ≤ tolerance L p r A C → Fits F e P X a M d D b f z →
        ∀ v : X → J → Full k d, (∀ x, ‖pack P (v x)‖ ≤ 1) →
          (∀ x j, ∃ u : E, e u = v x j) →
          Close (fun x => pack P (v x)) (fun x => pack P (fun j => T j (v x j)))
            (tally L p r A C M b G R f) (Real.exp (-A*L)) := by
  obtain ⟨z,hz,hc'⟩ := compile_layer (X := X) F e P T hL hc
  refine ⟨z,hz,?_⟩
  intro lib a M D G R b f δ hB he hw v hv h
  choose u hu using h
  have heq : v = (fun x j => e (u x j)) := (funext fun x => funext (hu x)).symm
  rw [heq] at hv ⊢
  exact two_way (hc' hB he hw u hv)

theorem sector_stream {T₀ : Submodule ℂ (WordCasimir.V (2*k) d)}
    {q g : ℕ} {Y : Fin q → Duhamel.End (Sector T₀)} (F : Duhamel.Flow Y)
    (e : Sector T₀ →ₗᵢ[ℂ] Full k d) (hL : 4 ≤ L) (T : J → O k d)
    (hc : ∀ j, Compiled (E := Sector T₀) (U := Full k d) (G := Y) e F L p 9 r g (A+1) (5*C+1) (T j)) :
    ∃ z : J → RegisterWord q (bits L p r A C),
      (∀ j, (z j).map Prod.fst = pattern L p q (g * meshSize L p 9 r (A+1) (5*C+1)) ∧
      (z j).length ≤ L^exponent p r A C ∧ ∀ u ∈ z j, |val u.2| ≤ 1) ∧
      ∀ {lib : Library} {a M D G R b f : ℕ} {δ : ℝ}, Bank lib a M d D G R δ →
        accuracy a M d D δ ≤ tolerance L p r A C → Fits (E := Sector T₀) (U := Full k d) (Y := Y) F e P X a M d D b f z →
        ∀ v : X → J → Full k d, (∀ x, ‖pack P (v x)‖ ≤ 1) →
          (∀ x j, ∃ u : Sector T₀, e u = v x j) →
          Close (fun x => pack P (v x)) (fun x => pack P (fun j => T j (v x j)))
            (tally L p r A C M b G R f) (Real.exp (-A*L)) := by
  exact stream (E := Sector T₀) (Y := Y) P F e hL T hc

theorem realize (hL : 4 ≤ L) (s : Stage k d) (T : J → O k d)
    (hh : ∀ j, Works w L p r (A+1) C s (T j)) :
    ∃ y : Layer J k d w (bits L p r A C), y.s = s ∧ y.T = T ∧ Valid P X L p r A C y := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  obtain ⟨hi,ha,_⟩ := (hh j₀).2
  have hc (j : J) : Compiled (E := Sector (s.T w)) (U := Full k d)
      (embed (source k) (s.T w)) (pulses s.H hi ha) L p 9 r s.g (A+1) (5*C+1) (T j) := by
    obtain ⟨_,_,hc⟩ := (hh j).2
    exact hc
  obtain ⟨z,hz,hc'⟩ := sector_stream (X := X) (T₀ := s.T w) (Y := QueryFlow.Y s.H hi)
    (L := L) (p := p) (r := r) (A := A) (C := C) (g := s.g)
    P (pulses s.H hi ha) (embed (source k) (s.T w)) hL T hc
  exact ⟨⟨s,T,fun j => (hh j).1,hi,ha,z⟩,rfl,rfl,hz,hc'⟩

omit [Nonempty J] in
theorem step_norm (y : Layer J k d w m) (v : X → J → Full k d) (x : X) :
    ‖pack P (step y v x)‖ = ‖pack P (v x)‖ := by
  rw [pack,pack,P.norm_map,P.norm_map]
  have he (j : J) : ‖step y v x j‖ = ‖v x j‖ :=
    ContinuousLinearMap.norm_map_of_mem_unitary (y.unit j) _
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2,he]

end FourierSchur.QuerySegmentsLayer

end
end

-- Tensor Budget Base
section

/-! Section 8. A common scale for all widths in the tensor-power
reduction, including the logarithms of the shuffle errors. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.TensorBudget

def total (s l a p κ : ℕ) (K τ δ : ℝ) :=
  TensorCall.overhead s l a δ +
    (10^22*(a:ℝ)^2*((Nat.clog 2 (a*a+1):ℝ)+1)^8 +
      2*((MultisetShuffle.budget l (a+1) δ:ℝ) + MultisetShuffle.budget l ((a+1)*a) δ) +
      ShearEndBudget.bound K τ a p κ)

def ratio (A c K R : ℝ) := 1+|A|+|c|+|K|+|R|
def degree (c : ℝ) := ⌈c⌉₊+1

structure Widths (l a p κ : ℕ) (δ K S : ℝ) : Prop where
  big : 2 ≤ S
  constant : K ≤ S
  fields : ∀ n : ℕ, n ≤ 2*a^2 → (Nat.clog 2 n:ℝ)+1 ≤ S
  precision : (ShuffleCost.logBudget l δ:ℝ) ≤ S
  fourier : |Real.log (2*l/δ)| ≤ S
  shear : (ShearGatesBudget.parameter a p κ:ℝ) ≤ S

variable {l a p κ : ℕ} {A c K R L U : ℝ}

theorem logarithm (hU : 1 ≤ U) {n : ℕ} (hn : (n:ℝ) ≤ Real.exp (5*U)) :
    (Nat.clog 2 n:ℝ) ≤ 11*U := by
  rcases n with _|n
  · simp only [Nat.clog_zero_right,Nat.cast_zero]
    linarith
  have h := DyadicCounts.levels_budget (Nat.succ_pos n) hn
  have hb := HeightBudget.binary
  have hp : 5*U / Real.log 2 ≤ 10*U :=
    (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr (by nlinarith)
  linarith

theorem shuffle_log (hU : 1 ≤ U) (h : (l:ℝ)+2 ≤ Real.exp (3*U)) (hA : |A| ≤ U) :
    (ShuffleCost.logBudget l (Real.exp (-A)):ℝ) ≤ 17*U := by
  have h₁ : ((l:ℝ)+2)/Real.exp (-A) ≤ Real.exp (4*U) := by
    rw [Real.exp_neg,div_inv_eq_mul,show 4*U = 3*U+U by ring,Real.exp_add]
    exact mul_le_mul h (Real.exp_le_exp.mpr ((le_abs_self _).trans hA))
      (Real.exp_pos _).le (Real.exp_pos _).le
  have h₂ : (⌈((l:ℝ)+2)/Real.exp (-A)⌉₊:ℝ) ≤ Real.exp (5*U) := by
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    have hh : 1 ≤ Real.exp (4*U) := Real.one_le_exp (by linarith)
    have he : 2 ≤ Real.exp U := by linarith [Real.add_one_le_exp U]
    rw [show 5*U = 4*U+U by ring,Real.exp_add]
    exact (show ((l:ℝ)+2)/Real.exp (-A)+1 ≤ Real.exp (4*U)*2 by linarith).trans
      (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
  unfold ShuffleCost.logBudget
  push_cast
  linarith [logarithm hU h₂]

theorem estimates (hl : 1 ≤ l) (hl' : l ≤ a^2) (ha : 2 ≤ a) (hU : 1 ≤ U)
    (he : (a:ℝ) ≤ Real.exp U) (hA : |A| ≤ U) (hK : K ≤ U) (hp : (p:ℝ) ≤ U)
    (hk : (κ:ℝ) ≤ U) : Widths l a p κ (Real.exp (-A)) K (20*U) := by
  have h₁ : 2*(a:ℝ)^2 ≤ Real.exp (3*U) := by
    rw [show 3*U = U+(U+U) by ring,Real.exp_add,Real.exp_add,sq]
    have hh : 2 ≤ Real.exp U := by linarith [Real.add_one_le_exp U]
    gcongr
  have h₂ (n : ℕ) (hn : n ≤ 2*a^2) : (Nat.clog 2 n:ℝ) ≤ 11*U := by
    have hg : (n:ℝ) ≤ 2*(a:ℝ)^2 := by exact_mod_cast hn
    exact logarithm hU (hg.trans (h₁.trans (Real.exp_le_exp.mpr (by linarith))))
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  have ht : (l:ℝ) ≤ (a:ℝ)^2 := by exact_mod_cast hl'
  have hu : (1:ℝ) ≤ l := by exact_mod_cast hl
  refine ⟨by linarith,by linarith,fun n hn => by linarith [h₂ n hn],?_,?_,?_⟩
  · exact (shuffle_log hU ((show (l:ℝ)+2 ≤ 2*(a:ℝ)^2 by nlinarith).trans h₁)
      hA).trans (by linarith)
  · have hv := Real.log_nonneg (show 1 ≤ 2*(l:ℝ) by linarith)
    have hw : Real.log (2*(l:ℝ)) ≤ 3*U :=
      (Real.log_le_log (by positivity)
        ((show 2*(l:ℝ) ≤ 2*(a:ℝ)^2 by linarith).trans h₁)).trans_eq (Real.log_exp _)
    rw [Real.log_div (by positivity) (by positivity),Real.log_exp]
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp hA]
  · unfold ShearGatesBudget.parameter
    push_cast
    linarith [h₂ a (by nlinarith)]

theorem widths (hl : 1 ≤ l) (hl' : l ≤ a^2) (ha : 2 ≤ a) (hL : 1 ≤ L)
    (he : (a:ℝ) ≤ Real.exp (c*L)) (hp : (p:ℝ) ≤ L^c) (hk : (κ:ℝ) ≤ R*L)
    (A K : ℝ) : Widths l a p κ (Real.exp (-A*L)) K
      (20*(ratio A c K R * L^degree c)) := by
  let d := degree c
  let H := ratio A c K R
  have hH : 1 ≤ H := by
    unfold H ratio
    linarith [abs_nonneg A,abs_nonneg c,abs_nonneg K,abs_nonneg R]
  have hd : 1 ≤ d := Nat.succ_pos _
  have ht : L ≤ L^d := by simpa using pow_le_pow_right₀ hL hd
  have hu : L^d ≤ H*L^d := le_mul_of_one_le_left (by positivity) hH
  have hh : H ≤ H*L^d := le_mul_of_one_le_right (by linarith) (hL.trans ht)
  have hm (x : ℝ) (hx : x ≤ H) : x*L ≤ H*L^d :=
    (mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ L)).trans
      (mul_le_mul_of_nonneg_left ht (by linarith))
  rw [neg_mul]
  apply estimates hl hl' ha (hL.trans (ht.trans hu))
  · apply he.trans
    apply Real.exp_le_exp.mpr
    apply hm
    unfold H ratio
    linarith [abs_nonneg A,le_abs_self c,abs_nonneg K,abs_nonneg R]
  · rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ L)]
    apply hm
    unfold H ratio
    linarith [abs_nonneg c,abs_nonneg K,abs_nonneg R]
  · refine le_trans ?_ hh
    unfold H ratio
    linarith [abs_nonneg A,abs_nonneg c,le_abs_self K,abs_nonneg R]
  · refine hp.trans (le_trans ?_ hu)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL ((Nat.le_ceil c).trans
      (Nat.cast_le.mpr (Nat.le_succ _)))
  · refine hk.trans (hm _ ?_)
    unfold H ratio
    linarith [abs_nonneg A,abs_nonneg c,abs_nonneg K,le_abs_self R]

end FourierSchur.TensorBudget

end
end

-- Small Growth Pick
section

/-! Search a small table in either direction, retaining the first match. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallGrowth
open BitCircuit
open scoped Classical
variable {A B X I : Type} [Encoding A] [Encoding B] [Encoding X] {s t : ℕ}

def same (x : A × A) := decide (x.1 = x.2)

theorem same_cost (A : Type) [Encoding A] : HasCost (@same A) (width A * 2 + 2) := by
  let f := fun (i : Fin (width A)) (x : A × A) => decide (code x.1 i = code x.2 i)
  have hf (i : Fin (width A)) : HasCost (f i) 1 := by
    have h : HasCost (fun y : A => code y i) 0 :=
      HasCost.rewire (fun _ => i) (fun _ => rfl)
    exact (HasCost.binary (fun a b => decide (a = b))).comp
      ((h.comp (HasCost.fst _ _)).pair (h.comp (HasCost.snd _ _)))
  have e : same = fun x : A × A => SmallValid.reduce true Finset.univ (fun i => f i x) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [same,SmallValid.reduce,if_true,decide_eq_true_eq,Finset.mem_univ,true_implies,f]
    exact ⟨fun h i => congrFun (congrArg code h) i,fun h => Encoding.inj (funext h)⟩
  rw [e]
  simpa only [Finset.card_univ,Fintype.card_fin] using SmallValid.reduce_cost hf true Finset.univ

def find (p : I → Bool) (v : I → B) (d : B) : List I → B
  | [] => d
  | i :: is => if p i then v i else find p v d is

omit [Encoding B] in
theorem found {p : I → Bool} {v : I → B} (d : B) (is : List I) (i : I)
    (hi : i ∈ is) (hp : ∀ j, p j = true ↔ j = i) : find p v d is = v i := by
  induction is with
  | nil => simp at hi
  | cons j is ih =>
    simp only [find,hp]
    split
    · subst j; rfl
    · exact ih ((List.mem_cons.mp hi).resolve_left (Ne.symm ‹_›))

theorem find_cost {p : I → X → Bool} {v : I → X → B}
    (hp : ∀ i, HasCost (p i) s) (hv : ∀ i, HasCost (v i) t)
    (d : B) (is : List I) :
    HasCost (fun x => find (fun i => p i x) (fun i => v i x) d is)
      (is.length * (s+t+width B * 3)+2) := by
  induction is with
  | nil => simpa only [find,List.length_nil,Nat.zero_mul,Nat.zero_add] using HasCost.const X d
  | cons i is ih =>
    simp only [List.length_cons,find]
    exact ((RoutingCircuit.select B).comp ((hp i).pair ((hv i).pair ih))).mono
      (by rw [Nat.add_mul]; omega)

end FourierSchur.SmallGrowth

end
end

-- Small Growth Resize
section

/-! Repacking the coordinates at a size boundary costs a linear number
of gates per binary word. The inverse is total also on unused labels. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
noncomputable section
namespace FourierSchur.SmallGrowth
open BitCircuit LabelConversion RoutingCircuit LabelRankBits
variable {k : ℕ}

theorem enlarge (k : ℕ) : HasCost (fun i : Fin k => i.castSucc) (digits k * 2) := by
  apply ofCode
  intro j
  by_cases hj : j.val < Nat.clog 2 k
  · refine (HasCost.rewire (fun _ => (⟨j.val,hj⟩ : Fin (width (Fin k)))) ?_).mono (by decide)
    intro i
    funext r
    rw [Function.comp_apply,LabelRankBits.code_fin,LabelRankBits.code_fin]
    rfl
  · have he : (fun i : Fin k => code i.castSucc j) = fun _ => false := by
      funext i
      rw [LabelRankBits.code_fin]
      exact Nat.testBit_lt_two_pow (i.isLt.trans_le
        ((Nat.le_pow_clog (by decide : 1 < 2) k).trans
          (Nat.pow_le_pow_right (by decide) (le_of_not_gt hj))))
    rw [he]
    exact HasCost.const _ _

def low (i : Fin (k+1)) := BitVec.ofNat (Nat.clog 2 k) i.val
def crop (hk : 0 < k) (i : Fin (k+1)) : Fin k := narrow hk (toWord (low i))

theorem low_cost (k : ℕ) : HasCost (@low k) 0 := by
  refine HasCost.rewire (fun j => ⟨j.val,lt_of_lt_of_le j.isLt
    (Nat.clog_mono_right 2 (Nat.le_succ k))⟩) ?_
  intro i
  funext j
  rw [Function.comp_apply,LabelRankBits.code_fin]
  change i.val.testBit j.val = (BitVec.ofNat (Nat.clog 2 k) i.val).getLsbD j.val
  rw [BitVec.getLsbD_ofNat]
  simp [show j.val < Nat.clog 2 k from j.isLt]

theorem crop_cost (hk : 0 < k) : HasCost (crop hk) (7*Nat.clog 2 k+9) := by
  have h := (narrow_cost hk).comp ((toWord_cost _).comp (low_cost k))
  simp only [Nat.zero_add] at h
  exact h

theorem crop_old (hk : 0 < k) (i : Fin k) : crop hk i.castSucc = i := by
  have h : toWord (low i.castSucc) = widen i := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (i.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) k))
  rw [crop,h,narrow_widen]

end FourierSchur.SmallGrowth

end
end

-- Small Rows Budget
section

/-! Resource bounds for the two passes over a path. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace FourierSchur.SmallRows
open SmallValid (bits blocks spanSize)
open SmallCornersBits (cap)
open LabelConversion (digits Index)
open SparseLookup BitCircuit RoutingRecord
variable {k n : ℕ}

theorem table_size (k : ℕ) :
    width (Table (digits k) k) ≤ 2 * storeSize k := by
  simp only [Table,width_function,width_product,Fintype.card_fin,SortedJoin.width_word]
  linarith only [linear_count ((Nat.le_succ _).trans (k_scale k))]

theorem profile_size (k : ℕ) : width (Profile k) ≤ storeSize k := by
  simp only [Profile,width_function,Fintype.card_fin,Index,SortedJoin.width_word]
  exact linear_count ((Nat.le_succ _).trans (k_scale k))

theorem chunks_size (k : ℕ) : width (Chunks k) ≤ storeSize k := by
  change kept k (digits k) (spanSize k) ≤ _
  rw [kept_eq,← Nat.mul_assoc]
  exact linear_count (span_scale k)

theorem path_costs (k : ℕ) :
    recordPrice k ≤ 16*storeSize k ∧ streamPrice k ≤ 64*storeSize k := by
  have h : k ≤ scale k := (Nat.le_succ _).trans (k_scale k)
  unfold recordPrice streamPrice rankStep perRow
  constructor <;> linarith only [h.trans (room_scale k),linear_count h,unit_store k]

theorem work (k : ℕ) :
    rowRoom k ≤ 5000000000*storeSize k ∧ fieldRoom k ≤ 5000000000*storeSize k := by
  have ht := table_size k
  have hc := chunks_size k
  obtain ⟨h₁,h₂⟩ := path_costs k
  have hs := scratch_bound (span_scale k)
  have hq := scratch_bound (cap_scale k)
  unfold rowRoom fieldRoom
  constructor <;> omega

def opSize (k : ℕ) := blocks k * (blocks k * storeSize k)

theorem op_ge (k : ℕ) :
    storeSize k ≤ blocks k * storeSize k ∧ blocks k * storeSize k ≤ opSize k :=
  ⟨Nat.le_mul_of_pos_left _ (SmallValid.blocks_pos _),
   Nat.le_mul_of_pos_left _ (SmallValid.blocks_pos _)⟩

theorem op_bounds (k : ℕ) :
    rowPrice k ≤ 300000000000*opSize k ∧ fieldPrice k ≤ 300000000000*opSize k := by
  have ht := table_size k
  have hc : width (Fin k → Index k) ≤ storeSize k := profile_size k
  obtain ⟨h₁,h₂⟩ := path_costs k
  have hs := Nat.mul_le_mul_left (blocks k) (price_bound (span_scale k))
  have hq := price_bound (cap_scale k)
  obtain ⟨h₃,h₄⟩ := op_ge k
  rw [Nat.mul_left_comm] at hs
  change blocks k * price _ _ _ ≤ _ * opSize k at hs
  unfold rowPrice fieldPrice
  constructor <;> omega

end FourierSchur.SmallRows

end
end

-- Original Alphabet Gate Printer
section

/-! # Definition 2.1 for the fixed rational alphabet

Use a single exact fraction followed by a dyadic floor at the requested
precision. The construction also gives the entry printer on a polynomially
bounded precision counter, for insertion into larger generated circuits.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RationalPair
open Computability Model Model.Generation A2TM EffectiveLibraryBits
open EffectiveLibraryTime (uniform_iff uniform_pullback)
open TMPlaceCore (cat fast_unsigned)
variable {α : Type} [Data α] {k : ℕ} {p : α → ℕ}

theorem rational_exact {x : ℝ} (h : ∃ q : ℚ, x = (q : ℝ)) :
    Exact (fun _ : α => x) := by
  obtain ⟨q,rfl⟩ := h
  simp only [Rat.cast_def]
  exact (Exact.integer (fast_const q.num)).div (Small.const q.den).exact

def numerators (U : UnitaryOn k) (p : ℕ) : Numerators k :=
  fun i j => (⌊(entry k U i j).re * 2 ^ p⌋,⌊(entry k U i j).im * 2 ^ p⌋)

theorem numerators_accurate (U : UnitaryOn k) (p : ℕ) :
    Accurate U (numerators U p) p :=
  fun _ _ => ⟨floor_accurate _ _,floor_accurate _ _⟩

theorem numerators_fast (U : UnitaryOn k) (h : ∀ i j, Gaussian (entry k U i j))
    (hp : Small p) : Fast (fun a => numerators U (p a)) := by
  apply TMMatrix.assemble
  intro i j
  have hr := rational_exact (α:=α) (h i j).1
  have hi := rational_exact (α:=α) (h i j).2
  exact (hr.mul (Exact.two.pow hp)).floor.pair (hi.mul (Exact.two.pow hp)).floor

theorem rational_fixed (g : Gate k)
    (h : ∀ i j, Gaussian (entry g.active g.U i j)) :
    EffectiveLibraryOutput.Fixed [g] := by
  let C := fun _ : ℕ => [g]
  have hm : Generation.Uniform SmallEraseTM.parameters (fun _ => k) C := by
    have hp := Small.of_fast (fast_id (α:=Ix × Ix)).snd
    have hn := numerators_fast g.U h hp
    have ht := cat (fast_const (unsigned k))
      (cat (cat (fast_const (EffectiveLibraryOutput.heading g)) hn) (fast_const [Γ'.ket]))
    apply (uniform_iff _ C).mpr
    refine ⟨_,ht.apply (u:=SmallEraseTM.input) (SmallEraseTM.parse C),?_⟩
    intro t
    refine ⟨[record g (numerators g.U t.2)],.cons ⟨_,numerators_accurate _ _,rfl⟩ .nil,?_⟩
    rw [List.flatten_cons,List.flatten_nil,List.append_nil,TMMatrix.record_eq]
    rfl
  exact uniform_pullback hm (fun _ : Unit => 0) FlipTM.unitParams id
    EffectiveLibraryScan.poly_id (by intro i p; rfl)

theorem library_uniform (v : Fin (library.count+1)) :
    Generation.Uniform FlipTM.unitParams (fun _ => 2)
      (fun _ => [EffectiveLibrary.canonical (Or.inr rfl) (library.gate v)]) :=
  rational_fixed _ (library_gaussian v)

theorem library_inverse_uniform (v : Fin (library.count+1)) :
    Generation.Uniform FlipTM.unitParams (fun _ => 2)
      (fun _ => dagger [EffectiveLibrary.canonical (Or.inr rfl) (library.gate v)]) :=
  TMAdjoint.uniform_dagger (library_uniform v)

end FourierSchur.OriginalAlphabet.RationalPair

end
end

-- Small Erase TM Fourier Entries
section

/-! # A.7 and A.8. Entry printers for the gates of the binary Fourier circuit

The controlled phase depends on the distance in the Fourier row. Its
argument is divided before evaluation, so a fixed compact interval
suffices for every register width.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.SmallEraseTM
open Model Model.Generation BinaryQFT EffectiveLibraryBits A2TM
open scoped Classical
variable {α : Type} [Data α] {p m : α → ℕ} {f : α → ℝ}

theorem Printable.cosine (hf : Printable f) (hb : ∀ i, |f i| ≤ 4) :
    Printable (fun i => Real.cos (f i)) := by
  intro p hp
  obtain ⟨F,hF,h⟩ := cosine_machine
  have hq := hp.add (Small.const 1)
  have hd := hq.add (Small.const 1)
  obtain ⟨z,hz,he⟩ := hf.dyadic hq
  have ht := fast_call hF hd hq 5 hz
  refine ⟨_,exact_dyad hd ht,fun i => ?_⟩
  let x := dyad (p i+1+1) (z i)
  have hx : |x - f i| ≤ err (p i+1) := he i
  have hr : radius 5 x := by
    have hv := abs_add_le (x - f i) (f i)
    rw [sub_add_cancel] at hv
    unfold radius
    norm_num
    linarith [hb i,err_one (p i+1)]
  refine (abs_sub_le _ (Real.cos x) _).trans ?_
  exact (add_le_add ((h (p i+1+1) (p i+1) 5 (z i)).1 hr)
    ((Real.abs_cos_sub_cos_le _ _).trans hx)).trans_eq (err_add _)

theorem Printable.neg (hf : Printable f) : Printable (fun i => -f i) := by
  intro p hp
  obtain ⟨x,hx,he⟩ := hf hp
  refine ⟨_,hx.neg,fun i => ?_⟩
  rw [neg_sub_neg,abs_sub_comm]
  exact he i

theorem matrix_printer {k : ℕ} (U : α → UnitaryOn k) (hp : Small p)
    (h : ∀ x y, Printable (fun i => (entry k (U i) x y).re) ∧
      Printable (fun i => (entry k (U i) x y).im)) :
    ∃ A : α → Numerators k, Fast A ∧ ∀ i, Accurate (U i) (A i) (p i) := by
  choose a ha ea using fun x y => Printable.numerators (h x y).1 hp
  choose b hb eb using fun x y => Printable.numerators (h x y).2 hp
  refine ⟨fun i x y => (a x y i,b x y i),?_,fun i x y => ⟨ea x y i,eb x y i⟩⟩
  exact TMMatrix.assemble _ (fun x y => (ha x y).pair (hb x y))

def twistAngle (m : ℕ) (x : Bits 2) : ℝ :=
  2 * Real.pi * (x 0).toNat * (x 1).toNat / 2^(m+2)

theorem twist_angle (m : ℕ) (x : Bits 2) :
    twistAngle m x = if x 0 && x 1 then Real.pi / 2^(m+1) else 0 := by
  cases h : x 0 <;> cases h' : x 1 <;> simp [twistAngle,h,h']
  rw [show m+2=m+1+1 by omega,pow_succ (2:ℝ) (m+1)]
  field_simp

theorem twist_bound (m : ℕ) (x : Bits 2) : |twistAngle m x| ≤ 4 := by
  rw [twist_angle]
  split
  · rw [abs_of_nonneg (by positivity)]
    exact (div_le_self Real.pi_pos.le (one_le_pow₀ (by norm_num))).trans Real.pi_le_four
  · norm_num

theorem twist_printable (hm : Small m) (x : Bits 2) :
    Printable (fun i => twistAngle (m i) x) := by
  cases h : (x 0 && x 1)
  · simp only [twist_angle,h,Bool.false_eq_true,if_false]
    exact @printable_exact α _ _ Exact.zero
  · simp only [twist_angle,h,if_true]
    exact @Printable.divide α _ _ _ (@printable_pi α _)
      (Exact.two.pow (hm.add (Small.const 1))) (fun _ => one_le_pow₀ (by norm_num))

theorem phase_printer (hm : Small m) (hp : Small p) :
    ∃ A : α → Numerators 2, Fast A ∧
      ∀ i, Accurate (diag (twistAngle (m i))) (A i) (p i) := by
  apply matrix_printer _ hp
  intro x y
  have he (i : α) : entry 2 (diag (twistAngle (m i))) x y =
      Complex.exp ((twistAngle (m i) x : ℂ) * Complex.I) *
        (EuclideanSpace.single y 1 : Space 2) x := rfl
  by_cases h : x = y
  · subst y
    simp only [he,PiLp.single_apply,if_true,mul_one,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    exact ⟨@Printable.cosine α _ _ (@twist_printable α _ m hm x) (fun _ => twist_bound _ _),
      @Printable.sine α _ _ (@twist_printable α _ m hm x) (fun _ => twist_bound _ _)⟩
  · simp only [he,PiLp.single_apply,if_neg h,mul_zero,Complex.zero_re,Complex.zero_im]
    exact ⟨@printable_exact α _ _ Exact.zero,@printable_exact α _ _ Exact.zero⟩

theorem switch_printer (hp : Small p) :
    ∃ A : α → Numerators 2, Fast A ∧ ∀ i, Accurate switch (A i) (p i) := by
  apply matrix_printer (fun _ => switch) hp
  intro x y
  rw [show entry 2 switch x y = (EuclideanSpace.single y 1 : Space 2)
    (x ∘ Equiv.swap 0 1) from switch_at _ _]
  rw [PiLp.single_apply]
  split
  · exact ⟨@printable_exact α _ _ Exact.one,@printable_exact α _ _ Exact.zero⟩
  · exact ⟨@printable_exact α _ _ Exact.zero,@printable_exact α _ _ Exact.zero⟩

theorem hadamard_entry (a b : Bool) :
    entry 1 hadamard (oneBit a) (oneBit b) =
      ((if a && b then -(Real.sqrt 2 / 2) else Real.sqrt 2 / 2 : ℝ) : ℂ) := by
  change hAct (EuclideanSpace.single (oneBit b) 1) (oneBit a) = _
  have hn : oneBit false ≠ oneBit true := SKTwoRotation.lo_ne_hi
  have h₀ : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt 2 ≠ 0 by positivity)
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have bit (b : Bool) : oneBit b 0 = b := rfl
  cases a <;> cases b <;>
    simp only [hAct_at,bit,PiLp.single_apply,if_true,if_neg hn,if_neg hn.symm,Bool.toNat_false,
      Bool.toNat_true,pow_zero,pow_one,Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false,
      mul_zero,mul_one,add_zero,zero_add,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat]
    <;> field_simp <;> rw [hs]

theorem hadamard_printer (hp : Small p) :
    ∃ A : α → Numerators 1, Fast A ∧ ∀ i, Accurate hadamard (A i) (p i) := by
  have hc := @Printable.divide α _ _ _
    (@Printable.sqrt α _ _ (@printable_exact α _ _ Exact.two)) Exact.two (fun _ => by norm_num)
  apply matrix_printer (fun _ => hadamard) hp
  intro x y
  obtain ⟨a,rfl⟩ := bitEquiv.surjective x
  obtain ⟨b,rfl⟩ := bitEquiv.surjective y
  change Printable (fun _ : α => (entry 1 hadamard (oneBit a) (oneBit b)).re) ∧
    Printable (fun _ : α => (entry 1 hadamard (oneBit a) (oneBit b)).im)
  simp only [hadamard_entry,Complex.ofReal_re,Complex.ofReal_im]
  split
  · exact ⟨@Printable.neg α _ _ hc,@printable_exact α _ _ Exact.zero⟩
  · exact ⟨hc,@printable_exact α _ _ Exact.zero⟩

end FourierSchur.SmallEraseTM

end
end
