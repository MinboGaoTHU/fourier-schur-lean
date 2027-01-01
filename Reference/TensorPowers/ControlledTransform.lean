import Mathlib.Analysis.CStarAlgebra.Spectrum
import Reference.Fourier.RestrictedTransform
import Reference.Synthesis.EffectiveLibrary
import Reference.Interactions.TwoGroupCoupling
import Reference.RowOperations.RowRecursionSplitLength
import Reference.RowOperations.RowCutBound
import Reference.Synthesis.UniformSynthesis
import Reference.Hecke.PhaseCorrection
import Reference.CircuitPrimitives.CBuildPadding
import Reference.Interactions.QueryCapacity
import Reference.QueryCircuits.QueryKeyCost
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.SchurTransform.TrimmingCircuit
import Reference.CircuitPrimitives.CountPhase
import Reference.SchurTransform.RefinementCircuit
import Reference.Uniformity.ReversibleEvaluation
import Reference.Arithmetic.ModularOperations
import Reference.Arithmetic.ConditionalProbabilities
import Reference.QueryCircuits.QueryKeyBase
import Reference.SchurTransform.MultisetShuffles
import Reference.AlphabetCircuits.DensePair
import Reference.QueryCircuits.QueryCapacityPackBase
import Reference.SchurTransform.TrimmingCost

-- Digital Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem numerator_zero (d : ℕ) : numerator d 0 = 0 := by sorry

theorem numerator_neg (d : ℕ) (x : ℝ) : numerator d (-x) = -numerator d x := by sorry

def roundedReal (d : ℕ) (x : ℝ) : ℝ := (numerator d x:ℝ) / 2^d

theorem real_error (d : ℕ) (x : ℝ) :
    |roundedReal d x - x| ≤ (1/2)*((2:ℝ)^d)⁻¹ := by sorry

def rounded (d : ℕ) (z : ℂ) : ℂ := ⟨roundedReal d z.re,roundedReal d z.im⟩

theorem rounded_star (d : ℕ) (z : ℂ) : rounded d (star z) = star (rounded d z) := by sorry

theorem rounded_neg (d : ℕ) (z : ℂ) : rounded d (-z) = -rounded d z := by sorry

theorem rounded_zero (d : ℕ) : rounded d 0 = 0 := by sorry

theorem rounded_error (d : ℕ) (z : ℂ) : ‖rounded d z - z‖ ≤ ((2:ℝ)^d)⁻¹ := by sorry

def integerTable (d : ℕ) (H : Mat b) : ZPair b :=
  (Matrix.of fun i j => numerator d (H i j).re,Matrix.of fun i j => numerator d (H i j).im)

def digital (d : ℕ) (H : Mat b) : Block b (d+3) := pack (d+3) (integerTable d H)

theorem table_eq (d : ℕ) (H : Mat b) :
    scaled d (integerTable d H) = H.map (rounded d) := by sorry

theorem round_self {H : Mat b} (h : IsSelfAdjoint H) (d : ℕ) :
    IsSelfAdjoint (H.map (rounded d)) := by sorry

theorem matrix_error (d : ℕ) (H : Mat b) :
    ‖H.map (rounded d) - H‖ ≤ b * ((2:ℝ)^d)⁻¹ := by sorry

theorem digital_exact {H : Mat b} (h : ‖H.map (rounded d)‖ ≤ 1) :
    decode d (digital d H) = H.map (rounded d) := by sorry

variable {u : ℕ}

def inclusion (e : Fin u ↪ Fin b) : Matrix (Fin b) (Fin u) ℂ :=
  Matrix.of fun i j => if i = e j then 1 else 0

def extend (e : Fin u ↪ Fin b) (Z : Mat u) : Mat b :=
  inclusion e * Z * (inclusion e)ᴴ

theorem inclusion_iso (e : Fin u ↪ Fin b) : (inclusion e)ᴴ * inclusion e = 1 := by sorry

theorem inclusion_le (e : Fin u ↪ Fin b) : ‖inclusion e‖ ≤ 1 := by sorry

theorem extend_le (e : Fin u ↪ Fin b) (Z : Mat u) : ‖extend e Z‖ ≤ ‖Z‖ := by sorry

theorem extend_self (e : Fin u ↪ Fin b) {Z : Mat u} (h : IsSelfAdjoint Z) :
    IsSelfAdjoint (extend e Z) := by sorry

theorem extend_at (e : Fin u ↪ Fin b) (Z : Mat u) (i j : Fin u) :
    extend e Z (e i) (e j) = Z i j := by sorry

theorem extend_outside (e : Fin u ↪ Fin b) (Z : Mat u) (i j : Fin b)
    (h : i ∉ Set.range e ∨ j ∉ Set.range e) : extend e Z i j = 0 := by sorry

theorem extend_sub (e : Fin u ↪ Fin b) (Z Y : Mat u) :
    extend e Z - extend e Y = extend e (Z-Y) := by sorry

theorem extend_act (e : Fin u ↪ Fin b) (Z : Mat u) :
    extend e Z * inclusion e = inclusion e * Z := by sorry

def signedMatrix (dual : Bool) (Z : Mat u) : Mat u := if dual then Zᵀ else -Z

theorem signed_self (dual : Bool) {Z : Mat u} (h : IsSelfAdjoint Z) :
    IsSelfAdjoint (signedMatrix dual Z) := by sorry

theorem signed_le (dual : Bool) (Z : Mat u) : ‖signedMatrix dual Z‖ ≤ ‖Z‖ := by sorry

theorem signed_sub (dual : Bool) (Z Y : Mat u) :
    ‖signedMatrix dual Z - signedMatrix dual Y‖ ≤ ‖Z-Y‖ := by sorry

variable {q k : ℕ} {t η : ℝ} {Z Y : Mat u}

def pulse (e : Fin u ↪ Fin b) (dual : Bool) (t : ℝ) (q : ℕ) (Z : Mat u) : Mat b :=
  (t / q : ℝ) • extend e (signedMatrix dual Z)

def pad (e : Fin u ↪ Fin b) (dual : Bool) (t : ℝ) (q d k : ℕ) (Y : Mat u) : Block b (d+3) :=
  if k = 0 then 0 else digital d (pulse e dual t q Y)

theorem empty_pad (e : Fin u ↪ Fin b) (dual : Bool) (t : ℝ) (q d : ℕ) (Y : Mat u) :
    pad e dual t q d 0 Y = 0 := by sorry

theorem decode_empty (e : Fin u ↪ Fin b) (dual : Bool) (t : ℝ) (q d : ℕ) (Y : Mat u) :
    decode d (pad e dual t q d 0 Y) = 0 := by sorry

theorem pulse_self (e : Fin u ↪ Fin b) (dual : Bool) (t : ℝ) (q : ℕ)
    (h : IsSelfAdjoint Z) : IsSelfAdjoint (pulse e dual t q Z) := by sorry

theorem pulse_le (e : Fin u ↪ Fin b) (dual : Bool) (q : ℕ) (Z : Mat u) (ht : |t| ≤ 1) :
    ‖pulse e dual t q Z‖ ≤ ‖Z‖ / q := by sorry

theorem pulse_perturb (e : Fin u ↪ Fin b) (dual : Bool) (q : ℕ)
    (ht : |t| ≤ 1) (h : ‖Y-Z‖ ≤ η) :
    ‖pulse e dual t q Y - pulse e dual t q Z‖ ≤ η / q := by sorry

def radius (b q d : ℕ) (η : ℝ) : ℝ := b * ((2:ℝ)^d)⁻¹ + η / q

theorem cell_margin (e : Fin u ↪ Fin b) (dual : Bool) (hq : 0 < q)
    (ht : |t| ≤ 1) (hz : 2 * ‖Z‖ ≤ q) (hc : ‖Y-Z‖ ≤ η) (hm : radius b q d η ≤ 1/2) :
    ‖(pulse e dual t q Y).map (rounded d)‖ ≤ 1 ∧
    ‖(pulse e dual t q Y).map (rounded d) - pulse e dual t q Z‖ ≤ radius b q d η := by sorry

theorem call_promise (e : Fin u ↪ Fin b) (dual : Bool) (k : ℕ)
    (hq : 0 < q) (ht : |t| ≤ 1) (hz : 2 * ‖Z‖ ≤ q) (hy : IsSelfAdjoint Y)
    (hc : ‖Y-Z‖ ≤ η) (hm : radius b q d η ≤ 1/2) :
    IsSelfAdjoint (decode d (pad e dual t q d k Y)) ∧ ‖decode d (pad e dual t q d k Y)‖ ≤ 1 := by sorry

theorem pad_outside (e : Fin u ↪ Fin b) (dual : Bool) (k : ℕ)
    (hq : 0 < q) (ht : |t| ≤ 1) (hz : 2 * ‖Z‖ ≤ q)
    (hc : ‖Y-Z‖ ≤ η) (hm : radius b q d η ≤ 1/2)
    (i j : Fin b) (hout : i ∉ Set.range e ∨ j ∉ Set.range e) :
    decode d (pad e dual t q d k Y) i j = 0 := by sorry

open NormedSpace ModeDecomposition
open ShearGatesAccuracy (target)

theorem exponential_flow (A : Type*) [CStarAlgebra A] {X : A} (h : IsSelfAdjoint X) :
    TwistFlow.Flow (Set.Icc 0 1) (fun _ => Complex.I • X) (rotation X) := by sorry

theorem exponential_error (A : Type*) [CStarAlgebra A] {X Y : A}
    (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y) :
    ‖exp (Complex.I • X) - exp (Complex.I • Y)‖ ≤ ‖X-Y‖ := by sorry

theorem repeat_error [NeZero b] (q : ℕ) {A B : Mat b}
    (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) :
    ‖exp (Complex.I • A)^q - exp (Complex.I • B)^q‖ ≤ q * ‖A-B‖ := by sorry

def ideal (dual : Bool) (t : ℝ) (Z : Mat u) : Mat u :=
  exp (Complex.I • (t • signedMatrix dual Z))

def lifted (e : Fin u ↪ Fin b) (dual : Bool) (t : ℝ) (Z : Mat u) : Mat b :=
  exp (Complex.I • (t • extend e (signedMatrix dual Z)))

theorem pulse_pow (e : Fin u ↪ Fin b) (dual : Bool) (t : ℝ) (Z : Mat u) (hq : 0 < q) :
    exp (Complex.I • pulse e dual t q Z)^q = lifted e dual t Z := by sorry

theorem repeated_target [NeZero b] (e : Fin u ↪ Fin b) (dual : Bool)
    (hk : 0 < k) (hq : 0 < q) (ht : |t| ≤ 1) (hz : 2 * ‖Z‖ ≤ q)
    (hs : IsSelfAdjoint Z) (hy : IsSelfAdjoint Y)
    (hc : ‖Y-Z‖ ≤ η) (hm : radius b q d η ≤ 1/2) :
    ‖target d (pad e dual t q d k Y)^q - lifted e dual t Z‖ ≤ q * radius b q d η := by sorry

theorem exponential_intertwine (A : Mat b) (B : Mat u) (P : Matrix (Fin b) (Fin u) ℂ)
    (h : A * P = P * B) : exp A * P = P * exp B := by sorry

theorem lifted_act (e : Fin u ↪ Fin b) (dual : Bool) (t : ℝ) (Z : Mat u) :
    lifted e dual t Z * inclusion e = inclusion e * ideal dual t Z := by sorry

theorem hamiltonian_unitary {A : Mat b} (h : IsSelfAdjoint A) :
    exp (Complex.I • A) ∈ unitary (Mat b) := by sorry

theorem lifted_unitary (e : Fin u ↪ Fin b) (dual : Bool) (t : ℝ) (h : IsSelfAdjoint Z) :
    lifted e dual t Z ∈ unitary (Mat b) := by sorry

open Tableaux (Word)
open HighestWeight (powerMatrix powerMatrix_mul powerMatrix_one powerMatrix_adjoint)
open Finset

def multi (U : Fin k → Mat b) : Matrix (Word k b) (Word k b) ℂ :=
  Matrix.of fun x y => ∏ i, U i (x i) (y i)

theorem multi_mul (U V : Fin k → Mat b) :
    multi (fun i => U i * V i) = multi U * multi V := by sorry

theorem multi_star (U : Fin k → Mat b) :
    multi (fun i => star (U i)) = star (multi U) := by sorry

theorem multi_unitary {U : Fin k → Mat b} (h : ∀ i, U i ∈ unitary (Mat b)) :
    multi U ∈ unitary (Matrix (Word k b) (Word k b) ℂ) := by sorry

def atSite (i : Fin k) (A : Mat b) (j : Fin k) : Mat b := if j = i then A else 1

theorem atSite_entry (i : Fin k) (A : Mat b) (x y : Word k b) :
    multi (atSite i A) x y =
      A (x i) (y i) * ∏ j ∈ univ.erase i, (1:Mat b) (x j) (y j) := by sorry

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
      siteHom i A * multi (fun j => if j = i then 1 else V j) := by sorry

theorem site_error (i : Fin k) (A B : Mat b) (V : Fin k → Mat b)
    (h : ∀ j, V j ∈ unitary (Mat b)) :
    ‖multi (fun j => if j = i then A else V j) - multi (fun j => if j = i then B else V j)‖ ≤
      ‖A-B‖ := by sorry

theorem tensor_error (k : ℕ) {A B : Mat b} (ha : A ∈ unitary (Mat b))
    (hb : B ∈ unitary (Mat b)) :
    ‖powerMatrix k A - powerMatrix k B‖ ≤ k * ‖A-B‖ := by sorry

def wordMatrix (k : ℕ) (A : Matrix (Fin b) (Fin u) ℂ) :
    Matrix (Word k b) (Word k u) ℂ := Matrix.of fun x y => ∏ i, A (x i) (y i)

theorem wordMatrix_mul {v : ℕ} (k : ℕ) (A : Matrix (Fin b) (Fin u) ℂ)
    (B : Matrix (Fin u) (Fin v) ℂ) :
    wordMatrix k (A * B) = wordMatrix k A * wordMatrix k B := by sorry

theorem wordMatrix_star (k : ℕ) (A : Matrix (Fin b) (Fin u) ℂ) :
    wordMatrix k Aᴴ = (wordMatrix k A)ᴴ := by sorry

def wordInclusion (k : ℕ) (e : Fin u ↪ Fin b) := wordMatrix k (inclusion e)

theorem wordInclusion_iso (k : ℕ) (e : Fin u ↪ Fin b) :
    (wordInclusion k e)ᴴ * wordInclusion k e = 1 := by sorry

theorem wordInclusion_le [NeZero u] (k : ℕ) (e : Fin u ↪ Fin b) :
    ‖wordInclusion k e‖ ≤ 1 := by sorry

theorem word_lifted_act (k : ℕ) (e : Fin u ↪ Fin b) (dual : Bool) (t : ℝ) (Z : Mat u) :
    powerMatrix k (lifted e dual t Z) * wordInclusion k e =
      wordInclusion k e * powerMatrix k (ideal dual t Z) := by sorry

theorem wordMatrix_pow (k q : ℕ) (A : Mat b) :
    powerMatrix k (A^q) = powerMatrix k A ^ q := by sorry

def wordCall (k d : ℕ) (H : Block b (d+3)) := powerMatrix k (target d H)

theorem word_error [NeZero b] (e : Fin u ↪ Fin b) (dual : Bool) (k : ℕ)
    (hq : 0 < q) (ht : |t| ≤ 1) (hz : 2 * ‖Z‖ ≤ q)
    (hs : IsSelfAdjoint Z) (hy : IsSelfAdjoint Y)
    (hc : ‖Y-Z‖ ≤ η) (hm : radius b q d η ≤ 1/2) :
    ‖wordCall k d (pad e dual t q d k Y)^q - powerMatrix k (lifted e dual t Z)‖ ≤
      k * (q * radius b q d η) := by sorry

theorem embedded_error [NeZero b] [NeZero u] (e : Fin u ↪ Fin b) (dual : Bool) (k : ℕ)
    (hq : 0 < q) (ht : |t| ≤ 1) (hz : 2 * ‖Z‖ ≤ q)
    (hs : IsSelfAdjoint Z) (hy : IsSelfAdjoint Y)
    (hc : ‖Y-Z‖ ≤ η) (hm : radius b q d η ≤ 1/2) :
    ‖wordCall k d (pad e dual t q d k Y)^q * wordInclusion k e -
      wordInclusion k e * powerMatrix k (ideal dual t Z)‖ ≤ k * (q * radius b q d η) := by sorry

end FourierSchur.DigitalPulse

end
end

-- Tensor Call State End
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (hμ : ∑ h, ‖μ h‖^2 = 1) : ‖state ha μ x‖ = 1 := by sorry

theorem state_operator (ha : 2 ≤ a) (w : Sample l a p d) :
    operator w.U (state ha w.weight w.src) = state ha w.weight w.dst := by sorry

end FourierSchur.TensorCall

end
end

-- Tensor Interface
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem identification (ha : 2 ≤ a) : numbers (l:=l) ha = TensorCall.counts ha := by sorry

theorem conversion (ha : 2 ≤ a) (hl : l ≤ a^2) (he : 0 < δ) (he' : δ ≤ 1/10) :
    Routed (TensorCall.encoded (l:=l) ha) (TensorCall.counts ha)
      (TensorBill.pass l a δ) (δ+δ) := by sorry

end FourierSchur.TensorPayload

end
end

-- Query Pulse Threshold Layer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
            (M * L^(pulseDegree A C r + 4*t+12)) (Real.exp (-A*L)) := by sorry

end FourierSchur.QueryPulseThreshold

end
end

-- Query Segments Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    2 * Nat.clog 2 k + (Nat.clog 2 k + 2) * Nat.clog 2 d ≤ L^6 := by sorry

theorem bill (hL : threshold (A+6) C r ≤ L)
    (hk : (k:ℝ) ≤ Real.exp (C*L)) (hd : (d:ℝ) ≤ Real.exp (C*L))
    (hM : (M:ℝ) ≤ Real.exp (C*L)) (ht : 2 ≤ t)
    (hb : b ≤ L^t) (hG : G ≤ L^t) (hR : R ≤ L^t) (hf : f ≤ M*L^t)
    (hu : let N := 2 * Nat.clog 2 k + (Nat.clog 2 k + 2) * Nat.clog 2 d
          TwoWay x y (N * (L^pulseDegree (A+6) C r * price M b G R f))
            (N * Real.exp (-(A+6)*L))) :
    TwoWay x y (M * L^(pulseDegree (A+6) C r + 4*t + 18)) (Real.exp (-A*L)) := by sorry

end FourierSchur.QuerySegmentsBudget

end
end

-- Query Segments Targets
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    data h x j u = (Wref k d (h j) *ᵥ x j) (β k d u) := by sorry

omit [Fintype J] in
theorem op_data (M : Matrix (Register k d) (Register k d) ℂ)
    (h : J → ℝ) (x : Coeff J k d) (j : J) (u : Sites k → Fin d) :
    op k d M (data h x j) u = (M *ᵥ (Wref k d (h j) *ᵥ x j)) (β k d u) := by sorry

theorem data_norm (h : J → ℝ) (P : PiLp 2 (fun _ : J => Reg k d) →ₗᵢ[ℂ] Model.Space n)
    (x : Coeff J k d) : ‖pack P (data h x)‖ ^ 2 = energy x := by sorry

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
          (fun i => pack P (data h (x i))) 0 (Real.exp (-A*L))) := by sorry

end FourierSchur.QuerySegmentsTargets

end
end

-- Interaction Layer Price Chain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (u * accuracy a M d D δ) := by sorry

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
            (peak M D G) (Real.exp (-A*L)) := by sorry

end FourierSchur.InteractionLayerPrice

end
end

-- Query Segments Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        ∃ Ws, List.Forall₂ (Works w L p r A C) ss Ws ∧ Ws.reverse.prod = ls.flatten.reverse.prod := by sorry

theorem cut_rows {rows : List (List (Tile k d))}
    {zs : List (List (Wire (Sites k) (Fin d)))} {bs : List (Finset ℕ)}
    (hm : List.Forall₂ (List.Forall₂ (Matches Prod.fst h)) rows zs)
    (hb : List.Forall₂ (QueryCut.Batch Prod.fst h univ univ) bs zs) :
    Data (2*k) d w L p r C D A h → Capacity k L p →
      List.Forall₂ (Works w L p r A C) (rows.map (cut D))
        (zs.map fun zs => (zs.map Prod.snd).prod) := by sorry

def rounds (k d : ℕ) := 2 * Nat.clog 2 k + (Nat.clog 2 k+2) * Nat.clog 2 d

theorem family_rows [Nonempty (Fin d)] (hk : 0 < k) (hd : 0 < d) (hD : 0 < D) :
    ∃ ss : List (Stage k d), ss.length ≤ rounds k d ∧ (∀ s ∈ ss, Allowed D s) ∧
      ∀ {h : ℝ} {w L p r : ℕ} {A C : ℝ},
        Data (2*k) d w L p r C D A h → Capacity k L p →
        ∃ Ws, List.Forall₂ (Works w L p r A C) ss Ws ∧
          Ws.reverse.prod = op k d (family k d h) := by sorry

end FourierSchur.QuerySegmentsRows

end
end

-- Krovi
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      OneCall n d (K*n*Real.log (n/ε)^s) ε := by sorry

/-- One invocation of the complete fixed-length F_n, with the stated
cubic polylogarithmic upper bound on all the other gates. -/
theorem lemma_J_2_first {c : ℝ} (hc : 0 < c) :
    ∃ s : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ (n d : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ d →
      (d:ℝ) ≤ (n:ℝ)^c → 0 < ε → ε ≤ 1/10 →
      OneCall n d (K*(n:ℝ)^3*Real.log (n/ε)^s) ε ∧
      ∃ C : Circuit (W n+0), Fourier n 0 C (ε/6) ∧ C.length ≤ 90^(W n) ∧
        ∃ b, ∃ D : Circuit (B n d+b),
          (D.length:ℝ) ≤ C.length + K*(n:ℝ)^3*Real.log (n/ε)^s ∧ Accurate n d b D ε := by sorry

/-- A second interface when the supplied Fourier circuit already
supports all length blocks coherently. -/
theorem coherent_fourier {c : ℝ} (hc : 0 < c) :
    ∃ s : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ (n d : ℕ) (ε g : ℝ), 2 ≤ n → 2 ≤ d →
      (d:ℝ) ≤ (n:ℝ)^c → 0 < ε → ε ≤ 1/10 →
      (full Main.data n).has g (ε/6) →
      ∃ a, ∃ C : Circuit (B n d+a),
        (C.length:ℝ) ≤ g + K*(n:ℝ)^3*Real.log (n/ε)^s ∧ Accurate n d a C ε := by sorry

end FourierSchur.Krovi

end
end

-- Tensor Call Fourier
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.3. Charging the four Fourier calls in Algorithm 8.1 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.TensorCall
open Model GateBounds SchurFront
open scoped Classical

theorem coherent_target (l a : ℕ) [NeZero l] [NeZero a] :
    @tableauState l a _ _ = @SchurPadBack.dst l a _ _ := by sorry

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
        (4*g+overhead c l a δ+C) (4*δ+ε) := by sorry

end FourierSchur.TensorCall

end
end

-- Small Digits Rounds
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem binary_range (k : ℕ) : 2^bits k ≤ 2*(k+1) := by sorry

theorem calls_le (k : ℕ) : (calls k : ℝ) ≤ 3 * Real.sqrt (k+1) := by sorry

theorem calls_linear (h : k+1 ≤ n) : (calls k : ℝ) ≤ 3*n := by sorry

def precision (n D : ℕ) := 8 + Nat.clog 2 n * 3 + D

theorem precision_bound (n D : ℕ) :
    256*n^3*2^D ≤ 2^precision n D := by sorry

theorem addresses (h : k+1 ≤ n) (D : ℕ) : cap k ≤ 2^precision n D := by sorry

end FourierSchur.SmallDigits

end
end

-- Small Growth
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    cell ((book s).1 (up s u)) = SmallCorner.corner ((SmallCorner.rows s).symm u) := by sorry

theorem actual (u : Up s) :
    (extra u.property).val = cell ((book s).1 (up s u)) := by sorry

theorem cell_injective (u v : Up s)
    (h : cell ((book s).1 (up s u)) = cell ((book s).1 (up s v))) : u = v := by sorry

def extend (p : Path k) (a : CellPos k) : Path (k+1) :=
  ⟨Fin.lastCases a (fun i => YoungPrefix.liftPos (Nat.le_succ k) (p.data i))⟩

def attach (x : Label k) (a : CellPos k) : Label (k+1) :=
  (extend x.1 a,extend x.2 a)

theorem extend_path (u : Up s) (P : SYT s) :
    extend (path P) (cell ((book s).1 (up s u))) = path (grow u.property P) := by sorry

theorem attach_pair (p : Step k) :
    attach (label p.1) (cell ((book p.1.1).1 (up p.1.1 p.2))) = label (pair p) := by sorry

end FourierSchur.SmallGrowth

end
end

-- Small Growth Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        ReachPad (show width A+m ≤ n by omega) (super a g ψ)‖ ≤ δ * ‖ψ‖ := by sorry

def loss (k L : ℕ) := 5*(cap k:ℝ)*COneError.scale L
theorem loss_nonneg (k L : ℕ) : 0 ≤ loss k L := by sorry

abbrev Vector (k : ℕ) := EuclideanSpace ℂ (FourierLabel k)
def intermediate (z : FourierLabel k → ℂ) :=
  super label ideal (WithLp.toLp 2 z)

theorem initial (hk : 0 < k) (L : ℕ) (h : cap k ≤ 2^L)
    (hn : width (Label k)+digits (cap k)+labelSpace k L ≤ n)
    (hi : width (Label k) ≤ n) (hm : width (Label k)+digits (cap k) ≤ n) :
    ∃ c : Circuit n, c.length ≤ labelCost k L ∧ ∀ z : FourierLabel k → ℂ,
      ‖run c (ReachPad hi (SmallYoung.input z)) -
        ReachPad hm (intermediate z)‖ ≤
        loss k L * ‖(WithLp.toLp 2 z : Vector k)‖ := by sorry

end FourierSchur.SmallGrowth

end
end

-- Small Rows Charges
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    firstPass k (digits k) n ≤ 200000000 * storeSize k := by sorry

theorem second_bound (hn : blocks k * n ≤ scale k) :
    secondPass k (digits k) n ≤ 14 * storeSize k := by sorry

theorem scratch_bound (hn : blocks k * n ≤ scale k) :
    scratch k (digits k) n ≤ 4000000000 * storeSize k := by sorry

theorem price_bound (hn : blocks k * n ≤ scale k) :
    price k (digits k) n ≤ 100000000000 * (blocks k * storeSize k) := by sorry

end FourierSchur.SmallRows

end
end

-- Small Erase TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem bit_length (k : ℕ) : (encodeNat k).length = bits k := by sorry

theorem query_eq (t : ℕ × ℕ) :
    query parameters t = unsigned t.1 ++ unsigned t.2 := by sorry

def input (t : ℕ × ℕ) : Ix × Ix := (⟨bits t.1⟩,⟨t.2⟩)

theorem parse {width : ℕ → ℕ} (C : ∀ k, Circuit (width k)) :
    Writes (charge parameters C) (query parameters) (fun t => code (input t)) := by sorry

theorem uniform_tilt : Generation.Uniform parameters registers
    (fun k => [SmallErase.tilt (bits k)]) := by sorry

theorem uniform_tilt_inverse : Generation.Uniform parameters registers
    (fun k => dagger [SmallErase.tilt (bits k)]) := by sorry

end FourierSchur.SmallEraseTM

end
end

-- Query Narrow Factor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
          op k d (family k d h) := by sorry

end FourierSchur.QuerySegmentsAncestry

end
end

-- Interaction Layer Ledger Sites
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem Chunks.block (h : Chunks b xs e) (hx : x ∈ xs) : Block b e x.support := by sorry

theorem Subtrees.node (hx : Subtrees b e x) (hy : Subtrees b e y)
    (hX : Block b e x.support) (hY : Block b e y.support) :
    Subtrees b (e+1) (.node x y) := by sorry

theorem Subtrees.join (hx : Subtrees b e x) (hy : Subtrees b e y)
    (hX : Block b e x.support) (hY : Block b e y.support) :
    Subtrees b (e+1) (joinSide b x y) := by sorry

theorem pair_origin (ht : x ∈ pairSites b xs) :
    x ∈ xs ∨ ∃ u ∈ xs, ∃ v ∈ xs, x = joinSide b u v := by sorry

theorem Chunks.combine (h : Chunks b xs e)
    (hs : ∀ x ∈ xs, Subtrees b e x) :
    ∀ x ∈ pairSites b xs, Subtrees b (e+1) x := by sorry

theorem Chunks.finish (h : Chunks b xs e) (hs : ∀ x ∈ xs, Subtrees b e x)
    (hn : xs.length ≤ 2^n) : Subtrees b (e+n+1) (root b xs n) := by sorry

theorem branch_masks (b : Bool) (k : ℕ) :
    Subtrees b (Nat.clog 2 k+1) (branch k b) := by sorry

theorem branch_zone (b : Bool) (k : ℕ) : (branch k b).support = zone k b := by sorry

theorem root_mask (h : At (tree k) 0 A) : A = zone k false ∨ A = zone k true := by sorry

theorem child_mask (h : At (tree k) (n+1) A) :
    ∃ b j, j + n ≤ Nat.clog 2 k ∧ Block b j A := by sorry

end FourierSchur.InteractionLayerLedger.Comb

end
end

-- Interaction Layer Layout Embed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    read e v w = v (w ∘ e.symm) := by sorry

theorem read_at (e : Fin n ≃ S) (v : Sector S d) (w : S → Fin d) :
    read e v (w ∘ e) = v w := by sorry

def siteOrder (e : Fin n ≃ S) (d : ℕ) : (S → Fin d) ≃ Tableaux.Word n d where
  toFun w := w ∘ e
  invFun z := z ∘ e.symm
  left_inv w := by funext i; simp
  right_inv z := by funext i; simp

theorem read_norm (e : Fin n ≃ S) (v : Sector S d) : ‖read e v‖ = ‖v‖ := by sorry

theorem loaded_embed (e : Fin n ≃ S) {τ : J → Bits t} (hτ : Function.Injective τ)
    (v : J → Sector S d) :
    embed d e hτ (WithLp.toLp 2 v) = loaded τ (fun i => read e (v i)) := by sorry

open QueryPhysical ElementaryFixed
variable {K p : ℕ}

def maskL (e : Fin (K+K) ≃ S) (A : Finset S) : Bits K :=
  fun i => decide (e (Fin.castAdd K i) ∈ A)

def maskR (e : Fin (K+K) ≃ S) (B : Finset S) : Bits K :=
  fun i => decide (e (Fin.natAdd K i) ∈ B)

omit [Fintype S] in
theorem maskL_eq (e : Fin (K+K) ≃ S) (A : Finset S)
    (hA : ∀ i ∈ A, (e.symm i).val < K) (q : W p) (neg : Bool) (u : Bits K) :
    QueryPhysical.left (q,neg,maskL e A,u) = A.map e.symm.toEmbedding := by sorry

omit [Fintype S] in
theorem maskR_eq (e : Fin (K+K) ≃ S) (B : Finset S)
    (hB : ∀ i ∈ B, K ≤ (e.symm i).val) (q : W p) (neg : Bool) (l : Bits K) :
    QueryPhysical.right (q,neg,l,maskR e B) = B.map e.symm.toEmbedding := by sorry

end FourierSchur.InteractionLayerLayout

end
end

-- Exterior Power Moment Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem vacuum_norm (w : W → Letters G r) : ‖vacuum w‖^2 = 1 := by sorry

def auxiliary (G : Type) [Fintype G] [DecidableEq G] (r : ℕ) (d : W → Bool) :
    Matrix (Letters G r) (Letters G r) (Op (Joint W G r)) :=
  (r:ℂ)⁻¹ • blocks Prod.fst (fun g =>
    units (Letters G r) (polarity G r d) (group W r g))

def gate (d : W → Bool) (e : Minor.Label G (r+r)) : Op (Joint W G r) :=
  auxiliary G r d (e.1,e.2.2) (e.1,e.2.1)

theorem gate_entries (r : ℕ) (d : W → Bool) :
    Port.Entries (r:ℂ)⁻¹ (gate (G:=G) (r:=r) d) := by sorry

theorem joint_expectation (w : W → Letters G r) (d : W → Bool) (L : List (Minor.Label G (r+r))) :
    inner ℂ (vacuum w) ((L.map (gate d)).prod (vacuum w)) =
      inner ℂ (ψ G r) ((L.map (generator (r:=r))).prod (ψ G r)) := by sorry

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
        Minor.mixed (r : ℂ)⁻¹ L (Minor.logarithmic f) 1 = value := by sorry

end FourierSchur.ExteriorPowerMoment.Physical

end
end

-- Append Insert
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (marked u p b i).val = if u ≤ row p b i then row p b i + 1 else 0 := by sorry

theorem marked_zero (u : ℕ) (p : Labels k c) (b : Bool) (i : Fin k) :
    marked u p b i = 0 ↔ row p b i < u := by sorry

theorem mark_iff {p q : Labels k c} (he : marked u p = marked u q) (b : Bool) (i : Fin k) :
    row p b i < u ↔ row q b i < u := by sorry

theorem mark_row {p q : Labels k c} (he : marked u p = marked u q) (b : Bool) (i : Fin k)
    (hi : u ≤ row p b i) : row p b i = row q b i := by sorry

theorem upper_le {p : Labels k c} {a : Labels m u} {e}
    (ha : Upper p a e) : m ≤ k := by sorry

theorem upper_size {p q : Labels k c} {a : Labels m u} {a' : Labels n u} {e e'}
    (he : marked u p = marked u q) (ha : Upper p a e) (ha' : Upper q a' e') :
    m = n := by sorry

theorem slots_unique {p q : Labels k c} {a a' : Labels m u} {e e'}
    (he : marked u p = marked u q) (ha : Upper p a e) (ha' : Upper q a' e') :
    e = e' := by sorry

theorem restore {p q : Labels k c} {a : Labels m u} {e e'}
    (he : marked u p = marked u q) (ha : Upper p a e) (ha' : Upper q a e') :
    p = q := by sorry

variable {p q : Labels k (r+c)} {a a' : Labels m (r+d)}
  {y y' : Residual k r c} {z z' : Residual m r d}

def recover (d : ℕ) (y : Residual k r c) (b : Bool) (i : Fin k) : ℕ :=
  match flat y b i with
  | .inl _ => 0
  | .inr j => if d ≤ j then r+j+1 else 0

theorem recover_eq (hr : Recorded p y a z) (b : Bool) (i : Fin k) :
    recover d y b i = (marked (r+d) p b i).val := by sorry

theorem recover_unique (hr : Recorded p y a z) {a'' : Labels n (r+d)} {z'' : Residual n r d}
    (hr' : Recorded q y a'' z'') : marked (r+d) p = marked (r+d) q := by sorry

theorem transfer {e'} (hr : Recorded p y a z)
    (he : marked (r+d) p = marked (r+d) q) (ha' : Upper q a' e') :
    Recorded q y a' z := by sorry

theorem mutually_unique (hr : Recorded p y a z) (hr' : Recorded q y' a' z') :
    y = y' ↔ marked (r+d) p = marked (r+d) q ∧ z = z' := by sorry

theorem upper_lengths {p : Labels k c} {a : Labels m u} {e}
    (ha : Upper p a e) (j : ℕ) (hj : j < u) :
    lengths a.1.val j = lengths p.1.val j := by sorry

theorem upper_width {p : Labels k c} {a : Labels m u} {e}
    (hu : 0 < u) (ha : Upper p a e) :
    width a.1.val = width p.1.val := by sorry

theorem flat_lengths (y : Residual k r c) (b : Bool) (j : ℕ) :
    lengths y.2.1.val j = (univ.filter fun i => flat y b i = Sum.inr j).card := by sorry

theorem inserted_lengths (hr : Recorded p y a z) (j : ℕ) (hj : j < d) :
    lengths y.2.1.val j = lengths z.2.1.val j := by sorry

theorem inserted_width (hd : 0 < d) (hr : Recorded p y a z) :
    width y.2.1.val = width z.2.1.val := by sorry

theorem capacities (hd : 0 < d) (hr : Recorded p y a z) (hw : width z.2.1.val ≤ v) :
    z.1.1.val ≤ d*v ∧ width y.2.1.val ≤ v ∧ y.1.1.val ≤ c*v := by sorry

theorem row_size {p : Labels k c} (i : ℕ) (hi : i < c) :
    (i+1) * lengths p.1.val i ≤ k := by sorry

theorem lower_width {p : Labels k c} (hk : k ≤ M) (hw : width p.1.val ≤ w) (hu : 0 < u)
    (huc : u < c) (j : ℕ) (hj : u ≤ j) :
    lengths p.1.val j ≤ min w (M/(u+1)) ∧ lengths p.1.val j ≤ cutoff M u w := by sorry

end FourierSchur.AppendInsert

end
end

-- Row Recursion Split Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      2*(M*Nat.clog 2 (r+d)) + 2*(M*Nat.clog 2 d)) ≤ fee M := by sorry

def inputBits (hd : 2 ≤ d) (z : Input M r d) :=
  RectOne.variableWord (d:=r+d) (by omega) z.1 (first z)

def splitBits (hd : 2 ≤ d) (z : Input M r d) :=
  join (code (z.1,retained z))
    (RectOne.variableWord (d:=d) (by omega) (residualLength z) z.2.2.2)

theorem source_code (hd : 2 ≤ d) (z : Input M r d) :
    code (source hd z) = inputBits hd z := by sorry

theorem target_code (hd : 2 ≤ d) (z : Input M r d) :
    code (target hd z) = splitBits hd z := by sorry

theorem split_word (hd : 2 ≤ d) (hn : r+d ≤ 2*M) :
    Reach (fun z : Input M r d => ket (inputBits hd z)) (fun z => ket (splitBits hd z))
      (fee M) := by sorry

theorem merge_word (hd : 2 ≤ d) (hn : r+d ≤ 2*M) :
    Reach (fun z : Input M r d => ket (splitBits hd z)) (fun z => ket (inputBits hd z))
      (fee M) := by sorry

end FourierSchur.RowRecursionSplit

end
end

-- Init Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    front M d b + InitUniform.budget M d b + back M d b ≤ budget M b := by sorry

theorem flagged (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    Close (@src M) (signal d) (budget M b) (M * (2:ℝ)⁻¹ ^ (8*b)) := by sorry

theorem small (M : ℕ) (hd : 2 ≤ d) (hb : d ≤ 2^b) :
    M * (2:ℝ)⁻¹ ^ (8*b) ≤ (M:ℝ) / Real.sqrt d := by sorry

theorem initialization (hm : 2 ≤ M) (hd : M ≤ d) (hb : d+M ≤ 2^b) :
    Close (@src M) (desired d) (budget M b) (3 * (M:ℝ) / Real.sqrt d) := by sorry

theorem reverse (hm : 2 ≤ M) (hd : M ≤ d) (hb : d+M ≤ 2^b) :
    Close (@desired M d) src (budget M b) (3 * (M:ℝ) / Real.sqrt d) := by sorry

end FourierSchur.InitPhysical

end
end

-- Tensor Call Shear
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        (bound K τ a p κ) (Real.exp (-A*L)) := by sorry

end FourierSchur.TensorCall

end
end

-- Query Pulse Threshold Flow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Guaranteed X L r g A C F e P T := by sorry

theorem shared {E U J X : Type} [Fintype J] [Nonempty J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [CompleteSpace U] {L r g q n : ℕ} {A C : ℝ}
    {I B : Prop} (Y : I → Fin q → End E) (F : ∀ i : I, B → Flow (Y i))
    (e : E →ₗᵢ[ℂ] U) (P : PiLp 2 (fun _ : J => U) →ₗᵢ[ℂ] Space n)
    (T : J → U →L[ℂ] U) (hL : threshold A C r ≤ L)
    (hc : ∀ j, ∃ (i : I) (b : B), Compiled e (F i b) L 2 9 r g (A+1) (5*(C+1)+1) (T j)) :
    ∃ (i : I) (b : B), Guaranteed X L r g A C (F i b) e P T := by sorry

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
        X L r g A C (F i b) e P U := by sorry

theorem built_layer (U : J → HilbertConnection.Op (MixedConnection.Space S (Fin d)))
    (hL : threshold A C r ≤ L)
    (hc : ∀ j, Built s T H L 2 r g (A+1) (C+1) (U j)) :
    ∃ (hi : ∀ i, Preserves T (H i)) (ha : ∀ i, Adj (H i) (H i)),
      Guaranteed (E := Sector T) (U := MixedConnection.Space S (Fin d)) (Y := QueryFlow.Y H hi) X L r g A C
        (pulses H hi ha) (embed s T) P U := by sorry

end FourierSchur.QueryPulseThreshold

end
end

-- Query Narrow Targets
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
          (fun i => pack P (data h (x i))) 0 (Real.exp (-A*L))) := by sorry

end FourierSchur.QuerySegmentsTargets

end
end

-- Query Segments Controlled
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      D * |(branch h q j).parameter| ≤ (L:ℝ)^r := by sorry

theorem family_unitary (k d : ℕ) [Nonempty (Fin d)] (a : ℝ) :
    family k d a ∈ unitary (Mat k d) := by sorry

theorem gate_unit (k d : ℕ) [Nonempty (Fin d)] (q : Query) (hq : q.parameter ≤ 0) :
    op k d (PhaseLogCalls.gate (family k d) q) ∈ unitary (O k d) := by sorry

variable [Fintype J] (P : PiLp 2 (fun _ : J => U k d) →ₗᵢ[ℂ] Model.Space n)

def normalized (v : X → J → U k d) := ∀ x, ‖pack P (v x)‖ ≤ 1

omit [Nonempty (Fin d)] in
theorem normalized_of {v u : X → J → U k d} (hv : normalized P v)
    (hu : ∀ x j, ‖u x j‖ = ‖v x j‖) : normalized P u := by sorry

theorem ready_norm (h : J → ℝ) {l : List Query}
    (hn : ∀ q ∈ l, ∀ j, (branch h q j).parameter ≤ 0)
    {domain : Query → (X → J → U k d) → Prop} {v : X → J → U k d}
    (hv : normalized P v) (hd : Ready h (family k d) domain l v) :
    Ready h (family k d) (fun q x => normalized P x ∧ domain q x) l v := by sorry

end FourierSchur.QuerySegmentsFlags

end
end

-- Query Segments Initial Arm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (x y : Word k d) : W1 P Q hd x y = W1 Q P hd y x := by sorry

def paired (b : Bool) (y z : Word k d) : PhaseLogHecke.Register k d :=
  if b then (y,z) else (z,y)

theorem arm_width (a : Labels k d) (ha : width a.1.val ≤ w) (b : Bool) (y : Word k d) :
    Width w ((vec k d).symm fun z => Wref k d 0 (paired b y z) a) := by sorry

theorem superposed_arm (x : Labels k d → ℂ) (hx : ∀ a, w < width a.1.val → x a = 0)
    (b : Bool) (y : Word k d) :
    Width w ((vec k d).symm fun z => (Wref k d 0 *ᵥ x) (paired b y z)) := by sorry

theorem change_order {n : ℕ} {f : Word k d → ℂ} (hf : Width w ((vec k d).symm f))
    (p : Fin k ≃ Fin n) :
    Width w ((vec n d).symm fun z => f (z ∘ p)) := by sorry

end FourierSchur.QuerySegmentsWidth

end
end

-- Interaction Layer Width Generator
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    global e (axisFor e o δ d hl A B i) = δ • ∑ j, coupling o (P j) (Q j) univ := by sorry

end FourierSchur.InteractionLayerAddress

end
end

-- Query Segments Layer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
            (tally L p r A C M b G R f) (Real.exp (-A*L)) := by sorry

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
            (tally L p r A C M b G R f) (Real.exp (-A*L)) := by sorry

theorem realize (hL : 4 ≤ L) (s : Stage k d) (T : J → O k d)
    (hh : ∀ j, Works w L p r (A+1) C s (T j)) :
    ∃ y : Layer J k d w (bits L p r A C), y.s = s ∧ y.T = T ∧ Valid P X L p r A C y := by sorry

omit [Nonempty J] in
theorem step_norm (y : Layer J k d w m) (v : X → J → Full k d) (x : X) :
    ‖pack P (step y v x)‖ = ‖pack P (v x)‖ := by sorry

end FourierSchur.QuerySegmentsLayer

end
end

-- Tensor Budget Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (Nat.clog 2 n:ℝ) ≤ 11*U := by sorry

theorem shuffle_log (hU : 1 ≤ U) (h : (l:ℝ)+2 ≤ Real.exp (3*U)) (hA : |A| ≤ U) :
    (ShuffleCost.logBudget l (Real.exp (-A)):ℝ) ≤ 17*U := by sorry

theorem estimates (hl : 1 ≤ l) (hl' : l ≤ a^2) (ha : 2 ≤ a) (hU : 1 ≤ U)
    (he : (a:ℝ) ≤ Real.exp U) (hA : |A| ≤ U) (hK : K ≤ U) (hp : (p:ℝ) ≤ U)
    (hk : (κ:ℝ) ≤ U) : Widths l a p κ (Real.exp (-A)) K (20*U) := by sorry

theorem widths (hl : 1 ≤ l) (hl' : l ≤ a^2) (ha : 2 ≤ a) (hL : 1 ≤ L)
    (he : (a:ℝ) ≤ Real.exp (c*L)) (hp : (p:ℝ) ≤ L^c) (hk : (κ:ℝ) ≤ R*L)
    (A K : ℝ) : Widths l a p κ (Real.exp (-A*L)) K
      (20*(ratio A c K R * L^degree c)) := by sorry

end FourierSchur.TensorBudget

end
end

-- Small Growth Pick
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Search a small table in either direction, retaining the first match. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallGrowth
open BitCircuit
open scoped Classical
variable {A B X I : Type} [Encoding A] [Encoding B] [Encoding X] {s t : ℕ}

def same (x : A × A) := decide (x.1 = x.2)

theorem same_cost (A : Type) [Encoding A] : HasCost (@same A) (width A * 2 + 2) := by sorry

def find (p : I → Bool) (v : I → B) (d : B) : List I → B
  | [] => d
  | i :: is => if p i then v i else find p v d is

omit [Encoding B] in
theorem found {p : I → Bool} {v : I → B} (d : B) (is : List I) (i : I)
    (hi : i ∈ is) (hp : ∀ j, p j = true ↔ j = i) : find p v d is = v i := by sorry

theorem find_cost {p : I → X → Bool} {v : I → X → B}
    (hp : ∀ i, HasCost (p i) s) (hv : ∀ i, HasCost (v i) t)
    (d : B) (is : List I) :
    HasCost (fun x => find (fun i => p i x) (fun i => v i x) d is)
      (is.length * (s+t+width B * 3)+2) := by sorry

end FourierSchur.SmallGrowth

end
end

-- Small Growth Resize
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Repacking the coordinates at a size boundary costs a linear number
of gates per binary word. The inverse is total also on unused labels. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
noncomputable section
namespace FourierSchur.SmallGrowth
open BitCircuit LabelConversion RoutingCircuit LabelRankBits
variable {k : ℕ}

theorem enlarge (k : ℕ) : HasCost (fun i : Fin k => i.castSucc) (digits k * 2) := by sorry

def low (i : Fin (k+1)) := BitVec.ofNat (Nat.clog 2 k) i.val
def crop (hk : 0 < k) (i : Fin (k+1)) : Fin k := narrow hk (toWord (low i))

theorem low_cost (k : ℕ) : HasCost (@low k) 0 := by sorry

theorem crop_cost (hk : 0 < k) : HasCost (crop hk) (7*Nat.clog 2 k+9) := by sorry

theorem crop_old (hk : 0 < k) (i : Fin k) : crop hk i.castSucc = i := by sorry

end FourierSchur.SmallGrowth

end
end

-- Small Rows Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    width (Table (digits k) k) ≤ 2 * storeSize k := by sorry

theorem profile_size (k : ℕ) : width (Profile k) ≤ storeSize k := by sorry

theorem chunks_size (k : ℕ) : width (Chunks k) ≤ storeSize k := by sorry

theorem path_costs (k : ℕ) :
    recordPrice k ≤ 16*storeSize k ∧ streamPrice k ≤ 64*storeSize k := by sorry

theorem work (k : ℕ) :
    rowRoom k ≤ 5000000000*storeSize k ∧ fieldRoom k ≤ 5000000000*storeSize k := by sorry

def opSize (k : ℕ) := blocks k * (blocks k * storeSize k)

theorem op_ge (k : ℕ) :
    storeSize k ≤ blocks k * storeSize k ∧ blocks k * storeSize k ≤ opSize k := by sorry

theorem op_bounds (k : ℕ) :
    rowPrice k ≤ 300000000000*opSize k ∧ fieldPrice k ≤ 300000000000*opSize k := by sorry

end FourierSchur.SmallRows

end
end

-- Original Alphabet Gate Printer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Exact (fun _ : α => x) := by sorry

def numerators (U : UnitaryOn k) (p : ℕ) : Numerators k :=
  fun i j => (⌊(entry k U i j).re * 2 ^ p⌋,⌊(entry k U i j).im * 2 ^ p⌋)

theorem numerators_accurate (U : UnitaryOn k) (p : ℕ) :
    Accurate U (numerators U p) p := by sorry

theorem numerators_fast (U : UnitaryOn k) (h : ∀ i j, Gaussian (entry k U i j))
    (hp : Small p) : Fast (fun a => numerators U (p a)) := by sorry

theorem rational_fixed (g : Gate k)
    (h : ∀ i j, Gaussian (entry g.active g.U i j)) :
    EffectiveLibraryOutput.Fixed [g] := by sorry

theorem library_uniform (v : Fin (library.count+1)) :
    Generation.Uniform FlipTM.unitParams (fun _ => 2)
      (fun _ => [EffectiveLibrary.canonical (Or.inr rfl) (library.gate v)]) := by sorry

theorem library_inverse_uniform (v : Fin (library.count+1)) :
    Generation.Uniform FlipTM.unitParams (fun _ => 2)
      (fun _ => dagger [EffectiveLibrary.canonical (Or.inr rfl) (library.gate v)]) := by sorry

end FourierSchur.OriginalAlphabet.RationalPair

end
end

-- Small Erase TM Fourier Entries
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Printable (fun i => Real.cos (f i)) := by sorry

theorem Printable.neg (hf : Printable f) : Printable (fun i => -f i) := by sorry

theorem matrix_printer {k : ℕ} (U : α → UnitaryOn k) (hp : Small p)
    (h : ∀ x y, Printable (fun i => (entry k (U i) x y).re) ∧
      Printable (fun i => (entry k (U i) x y).im)) :
    ∃ A : α → Numerators k, Fast A ∧ ∀ i, Accurate (U i) (A i) (p i) := by sorry

def twistAngle (m : ℕ) (x : Bits 2) : ℝ :=
  2 * Real.pi * (x 0).toNat * (x 1).toNat / 2^(m+2)

theorem twist_angle (m : ℕ) (x : Bits 2) :
    twistAngle m x = if x 0 && x 1 then Real.pi / 2^(m+1) else 0 := by sorry

theorem twist_bound (m : ℕ) (x : Bits 2) : |twistAngle m x| ≤ 4 := by sorry

theorem twist_printable (hm : Small m) (x : Bits 2) :
    Printable (fun i => twistAngle (m i) x) := by sorry

theorem phase_printer (hm : Small m) (hp : Small p) :
    ∃ A : α → Numerators 2, Fast A ∧
      ∀ i, Accurate (diag (twistAngle (m i))) (A i) (p i) := by sorry

theorem switch_printer (hp : Small p) :
    ∃ A : α → Numerators 2, Fast A ∧ ∀ i, Accurate switch (A i) (p i) := by sorry

theorem hadamard_entry (a b : Bool) :
    entry 1 hadamard (oneBit a) (oneBit b) =
      ((if a && b then -(Real.sqrt 2 / 2) else Real.sqrt 2 / 2 : ℝ) : ℂ) := by sorry

theorem hadamard_printer (hp : Small p) :
    ∃ A : α → Numerators 1, Fast A ∧ ∀ i, Accurate hadamard (A i) (p i) := by sorry

end FourierSchur.SmallEraseTM

end
end
