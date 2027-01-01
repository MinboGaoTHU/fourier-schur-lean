import Reference.Uniformity.PositiveFixedValidity
import Reference.SchurTransform.Padding
import Reference.Foundations.PulseOperations
import Reference.Interactions.ShareNarrow
import Reference.Gaussian.Sign
import Reference.Interactions.LedgerChosen
import Reference.AlphabetCircuits.GridSurround

-- Main Constant Factor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The normalization factor via one square root and the exponential at a negative integer. -/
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

open LinearOccupation (radius radius_sq radius_ge unit coeff coeff_bound)

def realCoeff (u : ℕ) : ℝ :=
  radius u ^ u * Real.exp (-(u:ℝ)/2) / √(π * u.factorial)

theorem complex_coeff (u : ℕ) : coeff u = (realCoeff u : ℂ) := by sorry

def factor (u : ℕ) : ℝ := √(2*π) * realCoeff u
def scaleFactor (u : ℕ) : ℝ := 2 * ((u:ℝ)+1)^u / u.factorial

theorem factor_nonneg (u : ℕ) : 0 ≤ factor u := by sorry

theorem factor_bound (u : ℕ) : |factor u| ≤ 8 := by sorry

theorem factor_square (u : ℕ) : (factor u)^2 = scaleFactor u * Real.exp (-u) := by sorry

theorem scaleFactor_bound (u : ℕ) : |scaleFactor u| ≤ 2^(u*u+1) := by sorry

def factorHat (u p : ℕ) : ℝ := root p (scaleFactor u * expo u (digits p + (u*u+1)))

theorem factor_exact {α : Type} [Data α] {U P : α → ℕ}
    (hu : Small U) (hp : Small P) : Exact (fun a => factorHat (U a) (P a)) := by sorry

theorem factor_error (u p : ℕ) : |factorHat u p - factor u| ≤ eps p := by sorry

end FourierSchur.MainConstant

end
end

-- Main Constant Ratio
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform evaluation of the grid-to-radius ratio. -/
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

open LinearOccupation (radius radius_ge radius_sq)
open LinearOccupationInput (ratio)
open DiscreteGaussianArithmetic (piHat pi_exact pi_error)

def ratioHat (κ u p : ℕ) :=
  root p (piHat (digits p) / (2 * ((u:ℝ)+1))) / (2:ℝ)^κ

theorem ratio_eq (κ u : ℕ) :
    ratio (step κ) u = √(π / (2 * ((u:ℝ)+1))) / (2:ℝ)^κ := by sorry

theorem ratio_exact {α : Type} [Data α] {K U P : α → ℕ}
    (hk : Small K) (hu : Fast U) (hp : Small P) :
    Exact (fun a => ratioHat (K a) (U a) (P a)) := by sorry

theorem ratio_error (κ u p : ℕ) :
    |ratioHat κ u p - ratio (step κ) u| ≤ eps p := by sorry

end FourierSchur.MainConstant

end
end

-- Main Constant Weight
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The normalized real factor multiplying each occupation sample. -/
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

open LinearOccupation (coeff coeff_bound)
open GridAmplification (angle)

def weight (κ b u : ℕ) := gain κ b * realCoeff u

theorem weight_eq (κ b u : ℕ) :
    weight κ b u = (4*(window κ b:ℝ)/2^κ) * (Real.sin (π / argDenom (count κ b)) * factor u) := by sorry

theorem weight_complex (κ b u : ℕ) :
    (weight κ b u:ℂ) = (gain κ b:ℂ)*coeff u := by sorry

def weightHat (κ b u p : ℕ) :=
  let q := p+(2*κ+7)
  (4*(window κ b:ℝ)/2^κ) * (trig (count κ b) q * factorHat u q)

theorem count_fast {α : Type} [Data α] {K B : α → ℕ}
    (hk : Small K) (hb : Small B) : Fast (fun a => count (K a) (B a)) := by sorry

theorem weight_exact {α : Type} [Data α] {K B U P : α → ℕ}
    (hk : Small K) (hb : Small B) (hu : Small U) (hp : Small P) :
    Exact (fun a => weightHat (K a) (B a) (U a) (P a)) := by sorry

theorem product_error (n u p : ℕ) :
    |trig n p * factorHat u p - Real.sin (π / argDenom n) * factor u| ≤ 32 * eps p := by sorry

theorem weight_error (hκ : 2 ≤ κ) (b u p : ℕ) :
    |weightHat κ b u p - weight κ b u| ≤ eps p := by sorry

end FourierSchur.MainConstant

end
end

-- Main Constant Oracle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Only the fixed-point evaluator consumes the three printed words. -/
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

open ElementaryFixed LinearOccupationError LinearOccupationEval LinearOccupationDAG
open LinearOccupation (coeff coeff_bound)
open LinearOccupationInput

def words (κ b p u : ℕ) : Aux p :=
  (quant p (ratioHat κ u p),quant p (weightHat κ b u p),0)

def constants (κ b : ℕ) (i : Bits b) : Aux (precision κ) :=
  words κ b (precision κ) (bitvec b i).toNat

def value (κ b : ℕ) (i : Bits b) (j k : ℕ) : ℂ :=
  cv (evaluator κ b ((BitVec.ofNat (2*κ) j,BitVec.ofNat (2*κ) k),bitvec b i,constants κ b i))

theorem approx_near {B x y : ℝ} (s : Sized B p) (hx : |x| ≤ 1)
    (h : |y-x| ≤ eps p) : Near B 255 (quant p y,0) (x:ℂ) := by sorry

variable {n : ℕ}
theorem near_input {B : ℝ} (s : Sized B p) (hn : n ≤ p) (hB : (2:ℝ)^(n+1) ≤ B)
    (x : Point n) {r y : ℝ} (hr : |r| ≤ 1) (hy : |y-r| ≤ eps p) :
    Near B 240 (cmul (LinearOccupationDAG.digits p x) (quant p y,0)) (point x * r) := by sorry

theorem approx_program {B : ℝ} {l : ℕ} (s : Sized B p)
    (hl : B^16 = 2^l) (hb : (2:ℝ)^(4*b) ≤ B) (hn : n ≤ p) (hn' : 0 < n)
    (hB : (2:ℝ)^(n+1) ≤ B) (x : Point n) (u : BitVec b)
    (hκ : 2 ≤ κ) (hh' : step κ ≤ 1) (hr : |gain κ b| ≤ 1/4) :
    ‖cv (program l (x,u,words κ b p u.toNat)) - (gain κ b:ℂ) * gridValue (step κ) u.toNat x‖ ≤ err B 3 ∧
      ‖cv (program l (x,u,words κ b p u.toNat))‖ ≤ 1 := by sorry

end FourierSchur.MainConstant

end
end

-- Main Constant Correct
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The effective constants give the same oracle accuracy and amplification column. -/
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
open LinearOccupationInput LinearOccupationError
open LinearOccupationUniform OccupationPreparation MPSCoordinates
open LinearOccupationOracle (sized enough number_code)

def image (κ b : ℕ) (i : Bits b) := plane (2*κ) (signal κ b (value κ b i))

theorem gain_positive (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) : 0 < gain κ b := by sorry

theorem estimate (hκ : 2 ≤ κ) (fit : Fits κ (2^b))
    (i : Bits b) (x : Point (2*κ)) :
    ‖cv (evaluator κ b (x,bitvec b i,constants κ b i)) -
      (gain κ b:ℂ) * gridValue (step κ) (bitvec b i).toNat x‖ ≤ ((2:ℝ)^(2*κ))⁻¹ ∧
    ‖cv (evaluator κ b (x,bitvec b i,constants κ b i))‖ ≤ 1 := by sorry

theorem image_error (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) (i : Bits b) :
    ‖image κ b i - family κ b i‖ ≤ error κ b := by sorry

theorem success (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) (i : Bits b) (x : Point (2*κ)) :
    initial κ b (code x) * (cv (evaluator κ b (x,bitvec b i,constants κ b i))/2) =
      (Real.sin (GridAmplification.angle (count κ b)):ℂ) * image κ b i (code x) := by sorry

end FourierSchur.MainConstant

end
end

-- Main Swap Root
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Clip an arbitrary width to the capacity using the binary input tape.
The unrestricted compiler uses the same tape map as TMFull and does not
require the weight exponent to be strictly positive. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.MainSwap
open Computability Model Model.Generation GateBounds Recursion
open EffectiveLibraryTime EffectiveLibraryBits TMParse TMPlaceCore
open FourierSchur.Uniform (Instance params generated)
variable {p C c : ℝ}

def clip (x : Instance) : Instance := (x.1,min x.2.1 x.1,x.2.2)

def clipIndex (n : ℕ) : ℕ :=
  Nat.pair n.unpair.1 (Nat.pair (min n.unpair.2.unpair.1 n.unpair.1) n.unpair.2.unpair.2)

theorem clip_fast : Fast clipIndex := by sorry

def clipTape (t : Tape) : Tape := unsigned (clipIndex (number t)) ++ rest t

theorem clip_tape : Poly clipTape := by sorry

theorem clip_query (x : Instance) (r : ℕ) :
    clipTape (query params (x,r)) = query params (clip x,r) := by sorry

theorem uncapped (h : generated (narrow Main.data) (fun n v => 2 ≤ n ∧ 1 ≤ v ∧ v ≤ n)
    (weight (p-2)) C c) :
    generated (narrow Main.data) (fun n v => 2 ≤ n ∧ 1 ≤ v) (weight (p-2)) C c := by sorry

theorem unrestricted
    (hw : generated (narrow Main.data) (fun n v => 2 ≤ n ∧ 1 ≤ v) (weight (p-2)) C c) :
    generated (fun n _ => full Main.data n) (fun n v => 2 ≤ n ∧ v = 0)
      (fun n _ => (n:ℝ) ^ ((2+(p-2))/2)) C c := by sorry

end FourierSchur.MainSwap

end
end

-- Main Constant Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform indexed access to the actual signed words in the occupancy table. -/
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

def label (b i : ℕ) : Bits b := fun r => i.testBit r.val

def constantBit (κ b i j : ℕ) :=
  if hj : j < width (Aux (precision κ)) then
    code (constants κ b (label b i)) ⟨j,hj⟩ else false

theorem label_value (b i : ℕ) :
    (bitvec b (label b i)).toNat = i % 2^b := by sorry

def readWords (n x y j : ℕ) :=
  if j < n then x.testBit j else if j-n < n then y.testBit (j-n) else false

theorem readWords_code {n : ℕ} (x y : BitVec n)
    (j : Fin (n+(n+n))) :
    readWords n x.toNat y.toNat j.val = code (x,y,(0:BitVec n)) j := by sorry

theorem read_constant (κ b i j : ℕ) :
    constantBit κ b i j =
      let p := precision κ
      let u := i % 2^b
      readWords (2*p+4) (quant p (ratioHat κ u p)).toNat
        (quant p (weightHat κ b u p)).toNat j := by sorry

open EffectiveLibraryBinary (nat_lt nat_sub nat_cast positive)
variable {α : Type} [Data α] {K B I J P : α → ℕ}

theorem quant_fast {X : α → ℝ} (hp : Small P) (hx : Exact X) :
    Fast (fun a => (quant (P a) (X a)).toNat) := by sorry

theorem readWords_fast {N X Y : α → ℕ} (hn : Fast N) (hx : Fast X) (hy : Fast Y)
    (hj : Fast J) : Fast (fun a => readWords (N a) (X a) (Y a) (J a)) := by sorry

theorem precision_small (hk : Small K) : Small (fun a => precision (K a)) := by sorry

theorem constantBit_fast (hκ : Small K) (hb : Small B) (hi : Small I) (hj : Fast J) :
    Fast (fun a => constantBit (K a) (B a) (I a) (J a)) := by sorry

end FourierSchur.MainConstant

end
end

-- Main Constant Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reading the encoded table on arbitrary labels and binary addresses. -/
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

theorem label_number (i : Bits b) : label b (BinaryQFT.number i) = i := by sorry

theorem constantBit_read (i : Bits b) (j : Fin (width (Aux (precision κ)))) :
    constantBit κ b (BinaryQFT.number i) j.val = code (constants κ b i) j := by sorry

theorem constantBit_rows {α : Type} [Data α] {K B I J : α → ℕ}
    (hk : Small K) (hb : Small B) (hrows : Small (fun a => 2^(B a)))
    (hi : Fast I) (hj : Fast J) :
    Fast (fun a => constantBit (K a) (B a) (I a) (J a)) := by sorry

theorem code_fast {α : Type} [Data α] {K B : α → ℕ}
    {i : (a : α) → Bits (B a)} {j : (a : α) → Fin (width (Aux (precision (K a))))}
    (hk : Small K) (hb : Small B) (hrows : Small (fun a => 2^(B a)))
    (hi : Fast (fun a => BinaryQFT.number (i a))) (hj : Fast (fun a => (j a).val)) :
    Fast (fun a => code (constants (K a) (B a) (i a)) (j a)) := by sorry

end FourierSchur.MainConstant

end
end

-- Main Grover Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Bounded range printers with a unary charge for each row index -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform.MainGrover
open Model BinaryQFT SmallCycleControl SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open SKInput (Slot description)
open EffectiveLibraryScan (poly_id)
open EffectiveLibraryLoop (unary unary_length)
open Polynomial (eval_add eval_mul eval_ofNat eval_one)

variable {w : ℕ → ℕ} {C : ∀ i, Circuit (w i)}

def fat (D : ∀ k, ℕ → Circuit (w k)) (z : ℕ) :=
  D z.unpair.1 (Nat.clog 2 z.unpair.2)

theorem fat_eq (a i : ℕ) :
    ((Nat.pair a (2^i)).unpair.1, Nat.clog 2 (Nat.pair a (2^i)).unpair.2) = (a,i) := by sorry

theorem uniform_range_small (D : ∀ k, ℕ → Circuit (w k)) (hw : Fast w)
    {r : ℕ → ℕ} (hr : Fast r) (hl : ∀ k, r k ≤ (rows D r k).length)
    (hD : ∀ {K I : ℕ → ℕ}, Fast K → Small I → Uniform parameters (fun i => w (K i)) (fun i => D (K i) (I i))) :
    Uniform parameters w (rows D r) := by sorry

end FourierSchur.SmallUniform.MainGrover

end
end
