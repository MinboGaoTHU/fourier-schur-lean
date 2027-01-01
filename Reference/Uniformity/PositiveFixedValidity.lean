import Reference.Uniformity.PositiveElementaryValues
import Reference.SchurTransform.MultisetShuffles
import Reference.TensorPowers.ControlledTransform
import Reference.Uniformity.LetterEncoding
import Reference.Interactions.LedgerChosen
import Reference.Interactions.PriceChecked

-- Small Uniform Chronology Positive Fixed Validity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Accuracy of the explicit local weights -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open scoped Classical
namespace PositiveFixed
open CBuildFixed CBuildFixedBound ElementaryFixed CFourNumeric CFourKernel
open CBuildFixedAnalytic (accuracy)
variable {L : ℕ} {x : Word L}

theorem exp_transfer (h : 32 ≤ size L) {y : ℝ} (hy : |y| ≤ ((2*L+3:ℕ):ℝ))
    (he : |Real.exp y| ≤ 3*size L) (hx : |val x-y| ≤ B L^80*ulp L) :
    |val (positiveExpWord L x) - Real.exp y| ≤ B L^82 * ulp L := by sorry

theorem diagonal_error {m L : ℕ} (A : Sites m L) (i : Fin m) (c : Bool) (y : Word L)
    (hy : |val y - logSum A i (scale L c)| ≤ ((2:ℝ)^(1000*L^2))⁻¹) :
    |val (positiveExpWord L y) - Real.exp (logSum A i (scale L c))| ≤ ((2:ℝ)^(900*L^2))⁻¹ := by sorry

open CFourCoeff (Deg)

theorem evaluate_zero {L : ℕ} (x : evalInput L) (hu : ∀ a, val (x.2.2 a) = 0) :
    val (evaluate L x) = 0 := by sorry

section
open CBuildFixedTerms CBuildFixedRows CFourSlots CFourPolynomial Interpolation

variable {m L : ℕ} (A : Sites m L) (i : Fin m) (t : Bool × Code L)

theorem eval_good {s : ℝ} (hs : |s| ≤ 1/2) (x : evalInput L)
    (hl : val x.1 = lower A t.1 i (rep A t.1 i t.2))
    (hd : val x.2.1 = gap A t.1 i (rep A t.1 i t.2) s)
    (hu : ∀ a : Deg L, val (x.2.2 a) = CFourLog.unit A i t a.val)
    (hr : rank t.1 (rep A t.1 i t.2) < rank t.1 i) :
    Good L 21 (evaluate L x) (CFourLog.evaluate A i s t) := by sorry

theorem evaluate_error {m L : ℕ} (A : Sites m L) (i : Fin m) (t : Bool × Code L)
    {s : ℝ} (hs : |s| ≤ 1/2) (x : evalInput L)
    (hl : val x.1 = lower A t.1 i (rep A t.1 i t.2))
    (hd : val x.2.1 = gap A t.1 i (rep A t.1 i t.2) s)
    (hu : ∀ a : Deg L, val (x.2.2 a) = CFourLog.unit A i t a.val) :
    |val (evaluate L x) - CFourLog.evaluate A i s t| ≤ ((2:ℝ)^(2000*L^2))⁻¹ := by sorry

end

open ElementaryFixed (val)
open CFourKernel CFourNumeric CFourSlots CBuildFixed CBuildBase CBuildPower
open CBuildLists (Context Valid)
open CFourCoeff (Deg)
open Finset hiding val
variable {m L : ℕ} {A : Sites m L} {i : Fin m} {x : Context L}

open CBuildCorrect (live vacant grid)

theorem both (hx : Valid A i x) (c : Bool) (t : Bool × Code L) :
    |val (shifted L c t x) - CFourLog.evaluate A i (scale L c) t| ≤ ((2:ℝ)^(2000*L^2))⁻¹ ∧
    |val (center L t x) - CFourLog.evaluate A i 0 t| ≤ ((2:ℝ)^(2000*L^2))⁻¹ := by sorry

theorem base_error (hx : Valid A i x) (c : Bool) :
    |val (base L c x) - Real.exp (logSum A i (scale L c))| ≤ ((2:ℝ)^(900*L^2))⁻¹ := by sorry

theorem coeff_error (hx : Valid A i x) (c b : Bool) {j : Fin m}
    (hj : rank b j < rank b i) (a : Deg L) :
    |val (coeff L c b (slot A b i j) a x) - CFourCoeff.raw A i c b j a| ≤
      ((2:ℝ)^(500*L^2))⁻¹ := by sorry

theorem empty (hx : Valid A i x) (c b : Bool) (s : Code L)
    (h : ∀ j, rank b j < rank b i → slot A b i j ≠ s) (a : Deg L) :
    coeff L c b s a x = 0 := by sorry

theorem valid (A : Sites m L) (y : Fin m → Context L)
    (h : ∀ i, Valid A i (y i)) : CBuildModel.Valid A (weights y) := by sorry

end PositiveFixed
end FourierSchur.SmallUniform

end
end

-- Main Payload State
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The occupation labels of Figure 4, in the actual sequential register order. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.MainTensor
open Model NandCompiler BitCircuit
open TensorCall (header block fits)
open SchurFront (VariableInput)
open TensorPad (T Pairs)
open LinearOccupationParallel (Labels)
open scoped Classical
variable {l a : ℕ}

def labels (z : Labels (a*a)) :=
  SchurCode.pack (fun i => code (z i))

theorem labels_injective : Function.Injective (@labels a) := by sorry

variable [NeZero l]

def counts (ha : 2 ≤ a) (x : VariableInput l a) :=
  ∑ t : T l a, ∑ u : ↥(ShearEndAction.cutoff a l),
    TensorAction.compress (fits t.val) (TensorAction.active ha t) (block x t.val) u •
      ket (join (code (header t.val)) (labels (TensorShear.label u)))

variable [NeZero a]

def table (ha : 2 ≤ a) (x : VariableInput l a) :=
  ∑ t : T l a, ∑ μ : Pairs l a, TensorPayload.coeff ha x t μ •
    ket (join (code (header t.val))
      (labels (TensorRows.flat (TensorRows.counts (TensorPayload.source ha t μ)))))

theorem table_eq (ha : 2 ≤ a) (x : VariableInput l a) :
    table ha x = counts ha x := by sorry

end FourierSchur.MainTensor

end
end

-- Main Payload Stream
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Read the joint word directly. Its last row has only the zero letter on
the support of the compressed state, so its packed address is the sentinel.
The two joins below can therefore work without a separate length converter. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.MainTensor
open Model NandCompiler BitCircuit
open TensorCall (header block fits)
open SchurFront (VariableInput)
open TensorPad (T Pairs)
open LinearOccupationParallel (Labels)
open scoped Classical
variable {l a : ℕ}

open TensorBundle (row val)
open LabelConversion (slot coord)
open TensorRows (address address_mono address_freq totals flat)
open TensorPayload (source Support)

theorem pair_number (u : Fin ((a+1)*a)) :
    u.val = (val u).val + a*(row u).val := by sorry

theorem stream_number [NeZero l] [NeZero a] (ha : 2 ≤ a) (s : Support l a ha) (i : Fin l) :
    (s.val.2.val i).val = (address (source ha s.val.1 s.val.2) i).val := by sorry

def flip (i : Fin (a*a)) := slot (coord i).2 (coord i).1

theorem flip_flip (i : Fin (a*a)) : flip (flip i) = i := by sorry

theorem stream_total (y : TensorRows.Source l a) (i : Fin (a*a)) :
    totals (TensorRows.bits (a*a)) (address y) (flip i) =
      flat (TensorRows.counts y) i := by sorry

end FourierSchur.MainTensor

end
end

-- Main Constant Window
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Dyadic support radius for the occupation oracle, with an effective integer exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
noncomputable section
open scoped Real
namespace FourierSchur.MainConstant
open Model Control BitCircuit
open A2TM (Small Exact)
open EffectiveLibraryBits (Data Fast fast_const)
open OccupationPreparation (step positive_step Fits family scale_bound)
open LinearOccupationSampling (count count_pos error midNo)
open LinearOccupationOracle (precision depth radix evaluator accuracy)
open LinearOccupationDAG (Aux Point)
open GridFlagAux (bitvec bitvec_code bitvec_toNat code_pack)
open ElementaryFixed (W C cv val quant)
variable {κ b p u : ℕ}

open GridAmplification (angle)
open LinearOccupationUniform (uniform)

def winPow (κ b : ℕ) := min (2*κ-1) (κ + b + Nat.clog 2 (3*κ) - 3)
def window (κ b : ℕ) := 2 ^ winPow κ b
def gain (κ b : ℕ) := 4 * (window κ b:ℝ) * step κ * Real.sin (angle (count κ b))
def initial (κ b : ℕ) := uniform (2*κ) (window κ b) (midNo κ)

theorem small_clog : Small (Nat.clog 2) := by sorry

theorem winPow_small {α : Type} [Data α] {K B : α → ℕ} (hK : Small K) (hB : Small B) :
    Small (fun a => winPow (K a) (B a)) := by sorry

theorem window_fast {α : Type} [Data α] {K B : α → ℕ} (hK : Small K) (hB : Small B) :
    Fast (fun a => window (K a) (B a)) := by sorry

theorem window_bounds (hκ : 2 ≤ κ) (b : ℕ) :
    0 < window κ b ∧ window κ b ≤ midNo κ ∧ midNo κ + window κ b ≤ 2^(2*κ) := by sorry

end FourierSchur.MainConstant

end
end

-- Main Constant Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Calibrating the dyadic window against the Gaussian spacing. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
noncomputable section
open scoped Real
namespace FourierSchur.MainConstant
open Model Control BitCircuit
open A2TM (Small Exact)
open EffectiveLibraryBits (Data Fast fast_const)
open OccupationPreparation (step positive_step Fits family scale_bound)
open LinearOccupationSampling (count count_pos error midNo)
open LinearOccupationOracle (precision depth radix evaluator accuracy)
open LinearOccupationDAG (Aux Point)
open GridFlagAux (bitvec bitvec_code bitvec_toNat code_pack)
open ElementaryFixed (W C cv val quant)
variable {κ b p u : ℕ}

theorem spacing (κ : ℕ) : step κ = √(2*π) / 2^κ := by sorry

theorem root_bounds : 12 / 5 ≤ √(2*π) ∧ √(2*π) ≤ 8 / 3 := by sorry

def target (κ b : ℕ) := 2^(κ+b+Nat.clog 2 (3*κ)-3)

theorem target_eq (hκ : 2 ≤ κ) (b : ℕ) :
    (target κ b : ℝ) * step κ = ((2:ℝ)^b * 2^(Nat.clog 2 (3*κ)) * √(2*π)) / 8 := by sorry

theorem target_bounds (hκ : 2 ≤ κ) (b : ℕ) :
    9 / 10 * κ * (2:ℝ)^b ≤ target κ b * step κ ∧
    (target κ b:ℝ) * step κ ≤ 2 * (κ:ℝ) * 2^b ∧
    (κ ≤ 3 → (κ:ℝ) * (2:ℝ)^b ≤ target κ b * step κ) := by sorry

theorem window_eq (hκ : 2 ≤ κ) (b : ℕ) :
    window κ b = min (midNo κ) (target κ b) := by sorry

theorem size_bound (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) :
    9 / 10 * κ * (2:ℝ)^b ≤ window κ b * step κ ∧
    (window κ b:ℝ) * step κ ≤ 2 * (κ:ℝ) * 2^b ∧
    (κ ≤ 3 → (κ:ℝ) * (2:ℝ)^b ≤ window κ b * step κ) := by sorry

end FourierSchur.MainConstant

end
end

-- Main Constant Sample
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Unchanged gain interval, midpoint accuracy and tail bound for the dyadic support. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
noncomputable section
open scoped Real
namespace FourierSchur.MainConstant
open Model Control BitCircuit
open A2TM (Small Exact)
open EffectiveLibraryBits (Data Fast fast_const)
open OccupationPreparation (step positive_step Fits family scale_bound)
open LinearOccupationSampling (count count_pos error midNo)
open LinearOccupationOracle (precision depth radix evaluator accuracy)
open LinearOccupationDAG (Aux Point)
open GridFlagAux (bitvec bitvec_code bitvec_toNat code_pack)
open ElementaryFixed (W C cv val quant)
variable {κ b p u : ℕ}
open Grid GridGaussian GridCenters GridWindow GridSampling GridAmplification
open OccupationPreparation GaussianPreparation MPSCoordinates LinearOccupationUniform

def signal (κ b : ℕ) (f : ℕ → ℕ → ℂ) (j k : ℕ) : ℂ :=
  (step κ:ℂ) / gain κ b * mask (window κ b) (midNo κ) j k * f j k

theorem window_tail (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) (hu : u+1 ≤ 2^b) :
    Real.exp (-((window κ b:ℝ)*step κ)^2/2) * 2^(u+1) ≤
      Real.exp 3 * tolerance κ ^ 2 := by sorry

theorem gain_bound (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) :
    1/64 ≤ gain κ b ∧ gain κ b ≤ 1/4 := by sorry

theorem midpoint_error (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) {u : ℕ} (hu : u+1 ≤ 2^b) :
    ‖occupationState κ u - plane (2*κ) (fun j k =>
      (step κ:ℂ) * planeAt u (window κ b) (midNo κ) (step κ) j k)‖ ≤
      (16*(κ:ℝ)*2^b*2^b + 6) * step κ := by sorry

theorem sample_error (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) {u : ℕ} (hu : u+1 ≤ 2^b) (f : ℕ → ℕ → ℂ)
    (hf : ∀ j < 2^(2*κ), ∀ k < 2^(2*κ),
      ‖f j k - (gain κ b:ℂ) * wave u (mid (step κ) (GridWindow.index (midNo κ) j),
        mid (step κ) (GridWindow.index (midNo κ) k))‖ ≤ ((2:ℝ)^(2*κ))⁻¹) :
    ‖plane (2*κ) (signal κ b f) - occupationState κ u‖ ≤ error κ b := by sorry

end FourierSchur.MainConstant

end
end

-- Main Constant Root
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Integer square-root evaluation after binary rounding with explicit input precision. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
noncomputable section
open scoped Real
namespace FourierSchur.MainConstant
open Model Control BitCircuit
open A2TM (Small Exact)
open EffectiveLibraryBits (Data Fast fast_const)
open OccupationPreparation (step positive_step Fits family scale_bound)
open LinearOccupationSampling (count count_pos error midNo)
open LinearOccupationOracle (precision depth radix evaluator accuracy)
open LinearOccupationDAG (Aux Point)
open GridFlagAux (bitvec bitvec_code bitvec_toNat code_pack)
open ElementaryFixed (W C cv val quant)
variable {κ b p u : ℕ}

open A2TM (dyad quantize)
def eps (p : ℕ) := ((2:ℝ)^p)⁻¹

theorem e_pos (p : ℕ) : 0 < eps p := by sorry

theorem e_one (p : ℕ) : eps p ≤ 1 := by sorry

theorem e_mono {n p : ℕ} (h : n ≤ p) : eps p ≤ eps n := by sorry

theorem e_shift (p m : ℕ) : (2:ℝ)^m * eps (p+m) = eps p := by sorry

theorem e_half (p : ℕ) : eps (p+1) + eps (p+1) = eps p := by sorry

def digits (p : ℕ) := 2*(p+1)+1
def root (p : ℕ) (x : ℝ) :=
  dyad (p+1+1) (A2TMSqrt.numerator (digits p) (p+1) (quantize (2*(p+1)) x))

theorem digits_small {α : Type} [Data α] {P : α → ℕ} (hp : Small P) :
    Small (fun a => digits (P a)) := by sorry

theorem root_exact {α : Type} [Data α] {P : α → ℕ} {x : α → ℝ}
    (hp : Small P) (hx : Exact x) : Exact (fun a => root (P a) (x a)) := by sorry

theorem sqrt_delta {x y d : ℝ} (hy : 0 ≤ y) (hd : 0 ≤ d) (h : |x-y| ≤ d^2) :
    |√x - √y| ≤ d := by sorry

theorem root_error {x y : ℝ} (hy : 0 ≤ y) (h : |x-y| ≤ eps (digits p)) :
    |root p x - √y| ≤ eps p := by sorry

end FourierSchur.MainConstant

end
end

-- Main Constant Series
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform sine and exponential approximants, including a binary reflection count. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
noncomputable section
open scoped Real
namespace FourierSchur.MainConstant
open Model Control BitCircuit
open A2TM (Small Exact)
open EffectiveLibraryBits (Data Fast fast_const)
open OccupationPreparation (step positive_step Fits family scale_bound)
open LinearOccupationSampling (count count_pos error midNo)
open LinearOccupationOracle (precision depth radix evaluator accuracy)
open LinearOccupationDAG (Aux Point)
open GridFlagAux (bitvec bitvec_code bitvec_toNat code_pack)
open ElementaryFixed (W C cv val quant)
variable {κ b p u : ℕ}
open A2TM ElementarySeries
open DiscreteGaussianArithmetic (piHat pi_exact pi_error)
def argDenom (b : ℕ) : ℝ := 4 * (b:ℝ) + 2

def trig (b p : ℕ) : ℝ :=
  (expPoly (expTerms p 5) Complex.I Complex.imLm).eval (piHat p / argDenom b)

theorem trig_exact {α : Type} [Data α] {b p : α → ℕ} (hb : Fast b) (hp : Small p) :
    Exact (fun a => trig (b a) (p a)) := by sorry

theorem trig_error (b p : ℕ) :
    |trig b p - Real.sin (π / argDenom b)| ≤ 2 * ((2:ℝ)^p)⁻¹ := by sorry

def expo (u p : ℕ) :=
  (expPoly (expTerms p u) 1 Complex.reLm).eval (-(u:ℝ))

theorem expo_exact {α : Type} [Data α] {U P : α → ℕ}
    (hu : Small U) (hp : Small P) : Exact (fun a => expo (U a) (P a)) := by sorry

theorem expo_error (u p : ℕ) : |expo u p - Real.exp (-u)| ≤ eps p := by sorry

end FourierSchur.MainConstant

end
end
