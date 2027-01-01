import FourierSchur.Uniformity.PositiveFixedValidity
import FourierSchur.SchurTransform.Padding
import FourierSchur.Foundations.PulseOperations
import FourierSchur.Interactions.ShareNarrow
import FourierSchur.Gaussian.Sign
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.AlphabetCircuits.GridSurround

-- Main Constant Factor
section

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

theorem complex_coeff (u : ℕ) : coeff u = (realCoeff u : ℂ) := by
  have hr := zero_le_one.trans (radius_ge u)
  have he : Real.exp (1/2) * Real.exp (-(radius u)^2/2) =
      Real.exp (-(u:ℝ)/2) := by rw [← Real.exp_add,radius_sq]; congr 1; ring
  rw [coeff,unit,Shears.occupation,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,
    realCoeff,← he]
  push_cast
  ring

def factor (u : ℕ) : ℝ := √(2*π) * realCoeff u
def scaleFactor (u : ℕ) : ℝ := 2 * ((u:ℝ)+1)^u / u.factorial

theorem factor_nonneg (u : ℕ) : 0 ≤ factor u := by
  have hr := zero_le_one.trans (radius_ge u)
  unfold factor realCoeff
  positivity

theorem factor_bound (u : ℕ) : |factor u| ≤ 8 := by
  have hc := coeff_bound u
  rw [complex_coeff,Complex.norm_real,Real.norm_eq_abs] at hc
  rw [factor,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul root_bounds.2 hc (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem factor_square (u : ℕ) : (factor u)^2 = scaleFactor u * Real.exp (-u) := by
  rw [factor,realCoeff,mul_pow,Real.sq_sqrt (by positivity),div_pow,
    Real.sq_sqrt (by positivity),mul_pow,← pow_mul,mul_comm u 2,pow_mul,radius_sq,
    sq (Real.exp _),← Real.exp_add,show -(u:ℝ)/2 + -(u:ℝ)/2 = -u by ring,scaleFactor]
  have hp := Real.pi_pos
  field_simp

theorem scaleFactor_bound (u : ℕ) : |scaleFactor u| ≤ 2^(u*u+1) := by
  have h : (u:ℝ)+1 ≤ (2:ℝ)^u := by
    exact_mod_cast (show u + 1 ≤ 2 ^ u from Nat.lt_two_pow_self)
  have hf : (1:ℝ) ≤ (u.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [scaleFactor,abs_of_nonneg (by positivity),pow_succ',pow_mul]
  exact (div_le_self (by positivity) hf).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by norm_num))

def factorHat (u p : ℕ) : ℝ := root p (scaleFactor u * expo u (digits p + (u*u+1)))

theorem factor_exact {α : Type} [Data α] {U P : α → ℕ}
    (hu : Small U) (hp : Small P) : Exact (fun a => factorHat (U a) (P a)) := by
  have hs : Exact (fun a => scaleFactor (U a)) :=
    (Exact.two.mul ((hu.exact.add Exact.one).pow hu)).div hu.factorial
  exact root_exact hp (hs.mul (expo_exact hu
    ((digits_small hp).add ((hu.mul hu).add (Small.const 1)))))

theorem factor_error (u p : ℕ) : |factorHat u p - factor u| ≤ eps p := by
  conv_lhs => rhs; rw [← Real.sqrt_sq (factor_nonneg u)]
  apply root_error (sq_nonneg _)
  rw [factor_square,← mul_sub,abs_mul]
  exact (mul_le_mul (scaleFactor_bound u) (expo_error _ _) (abs_nonneg _) (by positivity)).trans_eq
    (e_shift _ _)

end FourierSchur.MainConstant

end
end

-- Main Constant Ratio
section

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
    ratio (step κ) u = √(π / (2 * ((u:ℝ)+1))) / (2:ℝ)^κ := by
  have hr : 0 < radius u := zero_lt_one.trans_le (radius_ge _)
  rw [ratio,spacing]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,div_pow,Real.sq_sqrt (by positivity),mul_pow,radius_sq,div_pow,
    Real.sq_sqrt (by positivity)]
  field_simp
  <;> ring

theorem ratio_exact {α : Type} [Data α] {K U P : α → ℕ}
    (hk : Small K) (hu : Fast U) (hp : Small P) :
    Exact (fun a => ratioHat (K a) (U a) (P a)) := by
  have hx : Exact (fun a => (U a:ℝ)) := by
    simpa using Exact.integer (EffectiveLibraryBinary.nat_cast.comp hu)
  exact (root_exact hp ((pi_exact (digits_small hp)).div
    (Exact.two.mul (hx.add Exact.one)))).div (Exact.two.pow hk)

theorem ratio_error (κ u p : ℕ) :
    |ratioHat κ u p - ratio (step κ) u| ≤ eps p := by
  rw [ratioHat,ratio_eq,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^κ)]
  apply (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans
  apply root_error (by positivity)
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<2*(u+1:ℝ))]
  exact (div_le_self (abs_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) u])).trans
    (pi_error _)

end FourierSchur.MainConstant

end
end

-- Main Constant Weight
section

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
    weight κ b u = (4*(window κ b:ℝ)/2^κ) * (Real.sin (π / argDenom (count κ b)) * factor u) := by
  rw [weight,gain,spacing,GridAmplification.angle,argDenom,factor]
  ring

theorem weight_complex (κ b u : ℕ) :
    (weight κ b u:ℂ) = (gain κ b:ℂ)*coeff u := by
  rw [complex_coeff,weight,Complex.ofReal_mul]

def weightHat (κ b u p : ℕ) :=
  let q := p+(2*κ+7)
  (4*(window κ b:ℝ)/2^κ) * (trig (count κ b) q * factorHat u q)

theorem count_fast {α : Type} [Data α] {K B : α → ℕ}
    (hk : Small K) (hb : Small B) : Fast (fun a => count (K a) (B a)) :=
  EffectiveLibraryBinary.nat_mul.comp
    (((Small.const 64).mul hk).binary.pair (A2TMSqrt.power hb))

theorem weight_exact {α : Type} [Data α] {K B U P : α → ℕ}
    (hk : Small K) (hb : Small B) (hu : Small U) (hp : Small P) :
    Exact (fun a => weightHat (K a) (B a) (U a) (P a)) := by
  have h4 : Exact (fun _ : α => (4:ℝ)) := by simpa using (Small.const (α:=α) 4).exact
  have hw : Exact (fun a => (window (K a) (B a):ℝ)) := by
    simpa using Exact.integer (EffectiveLibraryBinary.nat_cast.comp (window_fast hk hb))
  have hq := hp.add (((Small.const 2).mul hk).add (Small.const 7))
  exact ((h4.mul hw).div (Exact.two.pow hk)).mul
    ((trig_exact (count_fast hk hb) hq).mul (factor_exact hu hq))

theorem product_error (n u p : ℕ) :
    |trig n p * factorHat u p - Real.sin (π / argDenom n) * factor u| ≤ 32 * eps p := by
  let t := Real.sin (π / argDenom n)
  have hs : |trig n p - t| ≤ 2 * eps p := trig_error _ _
  have ht : |trig n p| ≤ 3 := by
    linarith [abs_sub_abs_le_abs_sub (trig n p) t,show |t| ≤ 1 from Real.abs_sin_le_one _,e_one p]
  rw [show trig n p * factorHat u p - Real.sin (π / argDenom n) * factor u =
    trig n p * (factorHat u p-factor u) + (trig n p - t) * factor u by unfold t; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul ht (factor_error u p) (abs_nonneg _) (by norm_num))
    (mul_le_mul hs (factor_bound u) (abs_nonneg _) (by linarith [e_pos p]))).trans ?_
  linarith [e_pos p]

theorem weight_error (hκ : 2 ≤ κ) (b u p : ℕ) :
    |weightHat κ b u p - weight κ b u| ≤ eps p := by
  have hw : (window κ b:ℝ) ≤ 2^(2*κ) := by
    exact_mod_cast (window_bounds hκ b).2.1.trans (Nat.div_le_self _ 2)
  have ht : 4 * (window κ b:ℝ) / 2^κ ≤ 4 * 2^(2*κ) :=
    (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans
      (mul_le_mul_of_nonneg_left hw (by norm_num))
  unfold weightHat
  dsimp only
  rw [weight_eq,← mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤4*(window κ b:ℝ)/2^κ)]
  apply (mul_le_mul ht (product_error _ _ _) (abs_nonneg _) (by positivity)).trans
  rw [← mul_assoc,show 4 * (2:ℝ)^(2*κ) * 32 = 2^(2*κ+7) by rw [pow_add]; ring]
  exact (e_shift _ _).le

end FourierSchur.MainConstant

end
end

-- Main Constant Oracle
section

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
    (h : |y-x| ≤ eps p) : Near B 255 (quant p y,0) (x:ℂ) := by
  have hy : |y| ≤ 2*2^p := by
    have hs : (1:ℝ) ≤ 2^p := one_le_pow₀ (by norm_num)
    linarith [abs_sub_abs_le_abs_sub y x,e_one p]
  have he : cv (quant p y,(0:W p)) = (val (quant p y):ℂ) := by
    apply Complex.ext
    · rfl
    · change val (0:W p) = 0
      simp [val]
  unfold Near
  rw [he,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (abs_sub_le _ y _).trans ((add_le_add (val_quant' _ hy) h).trans ?_)
  rw [eps,← s.scale]
  refine le_trans ?_ (s.spend 255 1).le
  rw [pow_one]
  exact (two_mul _).symm.le.trans (mul_le_mul_of_nonneg_right
    (by linarith [s.lower]) (inv_nonneg.mpr (pow_nonneg s.pos.le _)))

variable {n : ℕ}
theorem near_input {B : ℝ} (s : Sized B p) (hn : n ≤ p) (hB : (2:ℝ)^(n+1) ≤ B)
    (x : Point n) {r y : ℝ} (hr : |r| ≤ 1) (hy : |y-r| ≤ eps p) :
    Near B 240 (cmul (LinearOccupationDAG.digits p x) (quant p y,0)) (point x * r) := by
  have h₁ : Near B 243 (LinearOccupationDAG.digits p x) (point x) := by
    unfold Near err
    rw [digits_exact hn,sub_self,norm_zero]
    exact inv_nonneg.mpr (pow_nonneg s.pos.le _)
  apply Near.mul s h₁ ((approx_near s hr hy).weaken s (by decide)) _ _ (by decide)
  · exact (point_bound x).trans (hB.trans (by nlinarith [s.one]))
  · rw [Complex.norm_real,Real.norm_eq_abs]
    exact hr.trans (one_le_pow₀ s.one)

theorem approx_program {B : ℝ} {l : ℕ} (s : Sized B p)
    (hl : B^16 = 2^l) (hb : (2:ℝ)^(4*b) ≤ B) (hn : n ≤ p) (hn' : 0 < n)
    (hB : (2:ℝ)^(n+1) ≤ B) (x : Point n) (u : BitVec b)
    (hκ : 2 ≤ κ) (hh' : step κ ≤ 1) (hr : |gain κ b| ≤ 1/4) :
    ‖cv (program l (x,u,words κ b p u.toNat)) - (gain κ b:ℂ) * gridValue (step κ) u.toNat x‖ ≤ err B 3 ∧
      ‖cv (program l (x,u,words κ b p u.toNat))‖ ≤ 1 := by
  have hratio := ratio_bound u.toNat (positive_step κ).le hh'
  have hx := near_input s hn hB x hratio (ratio_error κ _ p)
  have hq : ‖point x * ratio (step κ) u.toNat‖ ≤ B := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) hratio).trans ((point_bound x).trans hB)
  have hc : ‖(gain κ b:ℂ)*coeff u.toNat‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul hr (coeff_bound _) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hw : |weight κ b u.toNat| ≤ 1 := by
    rw [← weight_complex,Complex.norm_real,Real.norm_eq_abs] at hc
    exact hc
  have hnear := approx_near s hw (weight_error hκ b u.toNat p)
  rw [weight_complex] at hnear
  have he := evaluate_error s hl hb hq hx hc hnear u
  have ha : ‖cv (program l (x,u,words κ b p u.toNat)) - (gain κ b:ℂ) * gridValue (step κ) u.toNat x‖ ≤ err B 3 := by
    rw [formula hn',← mul_assoc,← mul_assoc]
    unfold Near at he
    simp only [program,words]
    exact he
  refine ⟨ha,(norm_le_norm_sub_add _ _).trans (le_trans (add_le_add ha le_rfl) ?_)⟩
  have hg : ‖gridValue (step κ) u.toNat x‖ ≤ 1 := GridMoments.occupation_modulus _ _
  have ht : err B 3 ≤ 1/2 := by
    rw [err,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((by linarith [s.lower] : 2 ≤ B).trans (by simpa using s.pow 1 3 (by decide)))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  linarith [mul_le_of_le_one_right (abs_nonneg (gain κ b)) hg]

end FourierSchur.MainConstant

end
end

-- Main Constant Correct
section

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

theorem gain_positive (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) : 0 < gain κ b := by
  linarith [(gain_bound hκ fit).1]

theorem estimate (hκ : 2 ≤ κ) (fit : Fits κ (2^b))
    (i : Bits b) (x : Point (2*κ)) :
    ‖cv (evaluator κ b (x,bitvec b i,constants κ b i)) -
      (gain κ b:ℂ) * gridValue (step κ) (bitvec b i).toNat x‖ ≤ ((2:ℝ)^(2*κ))⁻¹ ∧
    ‖cv (evaluator κ b (x,bitvec b i,constants κ b i))‖ ≤ 1 := by
  have hl : radix κ ^ 16 = 2^(depth κ) := by
    unfold radix depth
    rw [← pow_mul,show 4*(κ+1)*16=64*(κ+1) by omega]
  have hb := (scale_bound κ b hκ fit).2
  have hu : (2:ℝ)^(4*b) ≤ radix κ := by
    unfold radix
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hg : |gain κ b| ≤ 1/4 := by
    rw [abs_of_pos (gain_positive hκ fit)]
    exact (gain_bound hκ fit).2
  have hB : (2:ℝ)^(2*κ+1) ≤ radix κ := by
    unfold radix
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨he,hm⟩ := approx_program (sized κ) hl hu (enough κ) (by omega)
    hB x (bitvec b i) hκ (GaussianDeficit.spacing_parameters κ hκ).2 hg
  refine ⟨he.trans ?_,hm⟩
  rw [err,radix,← pow_mul]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
theorem image_error (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) (i : Bits b) :
    ‖image κ b i - family κ b i‖ ≤ error κ b := by
  apply sample_error hκ fit (Nat.succ_le_of_lt (BinaryQFT.number_lt i))
  intro j hj k hk
  have he := (estimate hκ fit i (BitVec.ofNat (2*κ) j,BitVec.ofNat (2*κ) k)).1
  rw [gridValue,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk,
    bitvec_toNat] at he
  exact he
theorem success (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) (i : Bits b) (x : Point (2*κ)) :
    initial κ b (code x) * (cv (evaluator κ b (x,bitvec b i,constants κ b i))/2) =
      (Real.sin (GridAmplification.angle (count κ b)):ℂ) * image κ b i (code x) := by
  obtain ⟨j,k⟩ := x
  have hw : (window κ b:ℂ) ≠ 0 := by exact_mod_cast (window_bounds hκ b).1.ne'
  have hg : (gain κ b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (gain_positive hκ fit).ne'
  have hval : value κ b i j.toNat k.toNat =
      cv (evaluator κ b ((j,k),bitvec b i,constants κ b i)) := by
    simp only [value,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [initial,uniform,image,show code (j,k) =
    pack (flat (2*κ) (2*κ)) (code k) (code j) from code_pack _ _]
  rw [plane_at,plane_at,signal,number_code,number_code,hval]
  field_simp
  unfold gain
  push_cast
  ring

end FourierSchur.MainConstant

end
end

-- Main Swap Root
section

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

theorem clip_fast : Fast clipIndex := by
  have h := TMPair.unpair.comp TMPair.unpair.snd
  have h₁ := SmallUniform.min_fast.comp (h.fst.pair TMPair.unpair.fst)
  have h₂ := TMPair.pair.comp (h₁.pair h.snd)
  have h₃ := TMPair.pair.comp (TMPair.unpair.fst.pair h₂)
  exact h₃

def clipTape (t : Tape) : Tape := unsigned (clipIndex (number t)) ++ rest t

theorem clip_tape : Poly clipTape :=
  cat (fast_unsigned.comp (clip_fast.comp number_fast)) rest_fast

theorem clip_query (x : Instance) (r : ℕ) :
    clipTape (query params (x,r)) = query params (clip x,r) := by
  rw [clipTape,TMFull.request,TMFull.request,number_unsigned,rest_unsigned]
  simp [clipIndex,TMFull.index,clip]

theorem uncapped (h : generated (narrow Main.data) (fun n v => 2 ≤ n ∧ 1 ≤ v ∧ v ≤ n)
    (weight (p-2)) C c) :
    generated (narrow Main.data) (fun n v => 2 ≤ n ∧ 1 ≤ v) (weight (p-2)) C c := by
  obtain ⟨a,f,hf,_,h⟩ := h
  have hU := uniform_pullback hf clip params _ clip_tape clip_query
  refine ⟨fun x => a (clip x),fun x => f (clip x),hU,TMAdjoint.uniform_dagger hU,?_⟩
  intro x hx hr
  have hn := (by decide : 1 ≤ 2).trans hx.1
  obtain ⟨h₁,h₂⟩ := h (clip x) ⟨hx.1,le_min hx.2 hn,min_le_right _ _⟩ hr
  simp only [clip,min_weight] at h₁
  refine ⟨h₁,?_⟩
  rintro u v ⟨z,hz,hu,hv⟩
  exact h₂ u v ⟨z,fun l hl => hz l (fun h' => hl (le_min h' (all_width l))),hu,hv⟩

theorem unrestricted
    (hw : generated (narrow Main.data) (fun n v => 2 ≤ n ∧ 1 ≤ v) (weight (p-2)) C c) :
    generated (fun n _ => full Main.data n) (fun n v => 2 ≤ n ∧ v = 0)
      (fun n _ => (n:ℝ) ^ ((2+(p-2))/2)) C c := by
  obtain ⟨a,f,hf,_,h⟩ := hw
  have hU := uniform_pullback hf TMFull.lift params _ TMFull.fast_tape TMFull.tape
  refine ⟨fun x => a (TMFull.lift x),fun x => f (TMFull.lift x),hU,
    TMAdjoint.uniform_dagger hU,?_⟩
  intro x hx hr
  have hn := (by decide : 1 ≤ 2).trans hx.1
  obtain ⟨h₁,h₂⟩ := h (TMFull.lift x) ⟨hx.1,hn⟩ hr
  have he : weight (p-2) x.1 x.1 = (x.1:ℝ)^((2+(p-2))/2) := by
    rw [show 2+(p-2) = p by ring]
    exact Transfer.weight_full _ hn p
  simp only [TMFull.lift,he] at h₁
  refine ⟨h₁,?_⟩
  rintro u v ⟨z,_,hu,hv⟩
  exact h₂ u v ⟨z,fun l hl => (hl (all_width l)).elim,hu,hv⟩

end FourierSchur.MainSwap

end
end

-- Main Constant Print
section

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
    (bitvec b (label b i)).toNat = i % 2^b := by
  have he : label b i = code (BitVec.ofNat b i) := by
    funext r
    change i.testBit r.val = (BitVec.ofNat b i).getLsbD r.val
    rw [BitVec.getLsbD_ofNat,decide_eq_true r.isLt,Bool.true_and]
  rw [he,bitvec_code,BitVec.toNat_ofNat]

def readWords (n x y j : ℕ) :=
  if j < n then x.testBit j else if j-n < n then y.testBit (j-n) else false

theorem readWords_code {n : ℕ} (x y : BitVec n)
    (j : Fin (n+(n+n))) :
    readWords n x.toNat y.toNat j.val = code (x,y,(0:BitVec n)) j := by
  change _ = Fin.append (fun i : Fin n => x.toNat.testBit i.val)
    (Fin.append (fun i : Fin n => y.toNat.testBit i.val) (fun i : Fin n => (0:BitVec n).getLsbD i.val)) j
  cases j using Fin.addCases with
  | left z =>
    rw [Fin.append_left,readWords,Fin.val_castAdd,if_pos z.isLt]
  | right z =>
    rw [Fin.append_right,readWords,Fin.val_natAdd,
      if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left]
    cases z using Fin.addCases with
    | left w =>
      rw [Fin.append_left,Fin.val_castAdd,if_pos w.isLt]
    | right w =>
      rw [Fin.append_right,Fin.val_natAdd,if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _))]
      change false = (0:BitVec n).getLsbD w.val
      simp

theorem read_constant (κ b i j : ℕ) :
    constantBit κ b i j =
      let p := precision κ
      let u := i % 2^b
      readWords (2*p+4) (quant p (ratioHat κ u p)).toNat
        (quant p (weightHat κ b u p)).toNat j := by
  rw [constantBit,constants,label_value,words]
  dsimp only
  split
  · rename_i h
    exact (readWords_code _ _ ⟨j,h⟩).symm
  · rename_i h
    change ¬ j < (2*precision κ+4) + ((2*precision κ+4)+(2*precision κ+4)) at h
    rw [readWords,if_neg (by omega),if_neg (by omega)]

open EffectiveLibraryBinary (nat_lt nat_sub nat_cast positive)
variable {α : Type} [Data α] {K B I J P : α → ℕ}

theorem quant_fast {X : α → ℝ} (hp : Small P) (hx : Exact X) :
    Fast (fun a => (quant (P a) (X a)).toNat) := by
  have hi := nat_cast.comp (A2TMSqrt.power (((Small.const 2).mul hp).add (Small.const 4)))
  have hz := (hx.mul (Exact.two.pow hp)).floor
  have hh := TMDiv.int_mod.comp (hz.pair hi)
  have ht (z : ℤ) : z.toNat = EffectiveLibraryBinary.posPart z := by
    unfold EffectiveLibraryBinary.posPart; split <;> omega
  simp only [quant,BitVec.toNat_ofInt,ht]
  exact positive.comp hh

theorem readWords_fast {N X Y : α → ℕ} (hn : Fast N) (hx : Fast X) (hy : Fast Y)
    (hj : Fast J) : Fast (fun a => readWords (N a) (X a) (Y a) (J a)) := by
  have hk := nat_sub.comp (hj.pair hn)
  exact A2TM.choose (nat_lt.comp (hj.pair hn)) (SmallUniform.bit_fast.comp (hx.pair hj))
    (A2TM.choose (nat_lt.comp (hk.pair hn)) (SmallUniform.bit_fast.comp (hy.pair hk))
      (fast_const false))

theorem precision_small (hk : Small K) : Small (fun a => precision (K a)) :=
  (Small.const 1024).mul (hk.add (Small.const 1))

theorem constantBit_fast (hκ : Small K) (hb : Small B) (hi : Small I) (hj : Fast J) :
    Fast (fun a => constantBit (K a) (B a) (I a) (J a)) := by
  have hp := precision_small hκ
  have hn := ((Small.const 2).mul hp).add (Small.const 4)
  have hu := SmallUniform.small_of_cap (TMDiv.nat_mod.comp (hi.binary.pair (A2TMSqrt.power hb)))
    hi (fun _ => Nat.mod_le _ _)
  simp only [read_constant]
  exact readWords_fast hn.binary (quant_fast hp (ratio_exact hκ hu.binary hp))
    (quant_fast hp (weight_exact hκ hb hu hp)) hj

end FourierSchur.MainConstant

end
end

-- Main Constant Address
section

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

theorem label_number (i : Bits b) : label b (BinaryQFT.number i) = i := by
  funext r
  exact GridFlagAux.number_bit i r

theorem constantBit_read (i : Bits b) (j : Fin (width (Aux (precision κ)))) :
    constantBit κ b (BinaryQFT.number i) j.val = code (constants κ b i) j := by
  rw [constantBit,dif_pos j.isLt,label_number]

theorem constantBit_rows {α : Type} [Data α] {K B I J : α → ℕ}
    (hk : Small K) (hb : Small B) (hrows : Small (fun a => 2^(B a)))
    (hi : Fast I) (hj : Fast J) :
    Fast (fun a => constantBit (K a) (B a) (I a) (J a)) := by
  let reduced := fun a => I a % 2^(B a)
  have hs : Small reduced := SmallUniform.small_of_cap
    (TMDiv.nat_mod.comp (hi.pair hrows.binary)) hrows
    (fun a => (Nat.mod_lt _ (by positivity)).le)
  have he : (fun a => constantBit (K a) (B a) (I a) (J a)) =
      (fun a => constantBit (K a) (B a) (reduced a) (J a)) := by
    funext a
    simp only [read_constant,reduced,Nat.mod_mod]
  rw [he]
  exact constantBit_fast hk hb hs hj

theorem code_fast {α : Type} [Data α] {K B : α → ℕ}
    {i : (a : α) → Bits (B a)} {j : (a : α) → Fin (width (Aux (precision (K a))))}
    (hk : Small K) (hb : Small B) (hrows : Small (fun a => 2^(B a)))
    (hi : Fast (fun a => BinaryQFT.number (i a))) (hj : Fast (fun a => (j a).val)) :
    Fast (fun a => code (constants (K a) (B a) (i a)) (j a)) := by
  simpa only [constantBit_read] using constantBit_rows hk hb hrows hi hj

end FourierSchur.MainConstant

end
end

-- Main Grover Rows
section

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
    ((Nat.pair a (2^i)).unpair.1, Nat.clog 2 (Nat.pair a (2^i)).unpair.2) = (a,i) := by
  rw [Nat.unpair_pair,Nat.clog_pow _ _ (by decide)]

theorem uniform_range_small (D : ∀ k, ℕ → Circuit (w k)) (hw : Fast w)
    {r : ℕ → ℕ} (hr : Fast r) (hl : ∀ k, r k ≤ (rows D r k).length)
    (hD : ∀ {K I : ℕ → ℕ}, Fast K → Small I → Uniform parameters (fun i => w (K i)) (fun i => D (K i) (I i))) :
    Uniform parameters w (rows D r) := by
  obtain ⟨S,hS,hu⟩ := SKInput.input (fat D) (hD TMPair.unpair.fst (small_index.comp TMPair.unpair.snd))
  let req := fun (q : ℕ × ℕ) j => description (S (Nat.pair q.1 (2^j))) q.2
  let gen := fun q j => TMParse.rest (req q j)
  have ha := EffectiveLibraryInteger.tuple (f:=fun q : ℕ × ℕ => q.1) (g:=fun q => Ix.mk q.2)
    (binary_k (rows D r)) ((fast_id (α:=Ix × Ix)).snd.apply
      (u:=SmallEraseTM.input) (parse (rows D r)))
  have hk : Writes (charge parameters (rows D r)) (query parameters)
      (fun q => unary (r q.1)) := unary_budget (rows D r) hr hl
  have he : Writes (charge parameters (rows D r)) (query parameters)
      (fun q => (List.range (r q.1)).flatMap (gen q)) := by
    obtain ⟨P,hP⟩ := ha.output_bound
    obtain ⟨Q,hQ⟩ := hk.output_bound
    refine TMList.writes_flat_tabulate (k:=fun q => r q.1) (f:=gen) ha hk ?_
    let J := {t : (ℕ × ℕ) × ℕ // t.2 < r t.1.1}
    let a := fun t : J => ((t.val.1.1,Ix.mk t.val.1.2),Ix.mk t.val.2)
    let v := fun t : J => charge parameters (rows D r) t.val.1
    have hx : Writes v (fun t => code (a t)) (fun t => code (a t)) := by
      apply poly_id.apply (Q:=2*P+1+Q)
      intro t
      have hq := hQ t.val.1
      rw [unary_length] at hq
      change (EffectiveLibraryBits.pack (code (t.val.1.1,Ix.mk t.val.1.2))
        (unary t.val.2)).length ≤ _
      rw [TMList.pack_length,eval_add,eval_add,eval_mul,eval_ofNat,eval_one]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hP _)) _)
        ((unary_length t.val.2).le.trans (t.property.le.trans hq))
    have H := fast_id (α:=(ℕ × Ix) × Ix)
    have hpow : Fast (fun x : (ℕ × Ix) × Ix => 2^x.2.val) := by
      simpa only [List.length_replicate] using TMMultiplyShift.power_nat.comp (Small.of_fast H.snd).digits
    have hi := (TMPair.pair.comp (H.fst.fst.pair hpow)).apply (u:=a) hx
    have hp := H.fst.snd.apply (u:=a) hx
    have hc : ∀ t : J, (fat D (Nat.pair t.val.1.1 (2^t.val.2))).length ≤ v t := by
      intro t
      have he := congrArg (fun u : ℕ × ℕ => (D u.1 u.2).length)
        (fat_eq t.val.1.1 t.val.2)
      apply le_trans he.le
      unfold v EffectiveLibraryTime.charge
      exact (length_member (D t.val.1.1) (List.mem_range.mpr t.property)).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have hrow := TMRequestTable.row (params:=parameters) (C:=fat D)
      (i:=fun t : J => Nat.pair t.val.1.1 (2^t.val.2)) (p:=fun t : J => t.val.1.2)
      S hu hi hp hc
    exact TMParse.rest_fast.apply (u:=fun t : J => req t.val.1 t.val.2) hrow
  have hs (q : ℕ × ℕ) (j : ℕ) : Stream q.2 (D q.1 j) (gen q j) := by
    have hstream (z : ℕ) : Stream q.2 (fat D z) (TMParse.rest (description (S z) q.2)) := by
      rw [← hS z,description,TMParse.rest_unsigned]
      exact slot_stream (S z) q.2
    have hs' := hstream (Nat.pair q.1 (2^j))
    have hm (y : Tape) (u : ℕ × ℕ) (he : u = (q.1,j)) :
        Stream q.2 (D u.1 u.2) y → Stream q.2 (D q.1 j) y := by rw [he]; exact id
    exact hm _ _ (fat_eq q.1 j) hs'
  have ht := (fast_unsigned.comp hw).apply (u:=Prod.fst) (binary_k (rows D r))
  apply (uniform_iff parameters (rows D r)).mpr
  refine ⟨_,ht.append he,?_⟩
  intro q
  obtain ⟨ts,h,he⟩ := stream_list (D q.1) (gen q) q.2 (hs q) (List.range (r q.1))
  exact ⟨ts,h,congrArg (fun x => unsigned (w q.1) ++ x) he⟩

end FourierSchur.SmallUniform.MainGrover

end
end
