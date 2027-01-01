import Reference.Foundations.MatrixMultiplication
import Mathlib.Logic.Encodable.Pi
import Reference.Workspace.Ledger
import Reference.MatrixMultiplication.RationalRank
import Mathlib.Data.Nat.Factorization.Basic
import Reference.RepresentationTheory.ExteriorRepresentation
import Mathlib.Analysis.Real.Pi.Bounds
import Reference.AlphabetCircuits.DensePair
import Reference.SchurTransform.RefinementCircuit
import Reference.SchurTransform.MultisetShuffles
import Reference.TensorPowers.ControlledTransform
import Reference.RowOperations.RowRecursionPathRead
import Reference.RowOperations.RowHalvingScaleLayer
import Reference.Gaussian.Sign
import Reference.SchurTransform.TrimmingCircuit
import Reference.ExteriorPowers.ExteriorHaarOpen

-- Main Horner Tables
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Finite integer coefficient search for the multiplication subroutine.
Bilinearity reduces the verifier to finitely many tests on matrix units.
The denominator and all three arrays are part of the searched data. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace FourierSchur.MainHorner.Tables
open Rank (ZMat dot ZIdentity)
variable {v R d p q : ℕ} {τ : ℝ}

def gap (d : ℕ) (a b c : Fin R → ZMat v) (X Y : ZMat v) (i j : Fin v) : ℤ :=
  (d:ℤ) * (X * Y) i j - ∑ r, dot (a r) X * dot (b r) Y * c r i j

def Certified (d : ℕ) (a b c : Fin R → ZMat v) : Prop :=
  ∀ i j k l s t : Fin v, gap d a b c (Matrix.single i j 1) (Matrix.single k l 1) s t = 0

theorem dot_add (A X Y : ZMat v) : dot A (X+Y) = dot A X + dot A Y := by sorry

theorem add_left (d : ℕ) (a b c : Fin R → ZMat v) (X Y Z : ZMat v) (i j : Fin v) :
    gap d a b c (X+Y) Z i j = gap d a b c X Z i j + gap d a b c Y Z i j := by sorry

theorem add_right (d : ℕ) (a b c : Fin R → ZMat v) (X Y Z : ZMat v) (i j : Fin v) :
    gap d a b c X (Y+Z) i j = gap d a b c X Y i j + gap d a b c X Z i j := by sorry

theorem on_units (f : ZMat v → ℤ) (ha : ∀ X Y, f (X+Y) = f X + f Y)
    (hu : ∀ i j : Fin v, f (Matrix.single i j 1) = 0) (X : ZMat v) : f X = 0 := by sorry

theorem certified_iff (d : ℕ) (a b c : Fin R → ZMat v) :
    Certified d a b c ↔ ZIdentity d a b c := by sorry

abbrev Rows (v R : ℕ) := Fin R → Fin v → Fin v → ℤ

def table (f : Rows v R) : Fin R → ZMat v := fun r => Matrix.of (f r)

abbrev Candidate :=
  Σ v : ℕ, Σ R : ℕ, ℕ × Rows v R × Rows v R × Rows v R

def read (n : ℕ) : Candidate :=
  (Encodable.decode n : Option Candidate).getD ⟨0,0,0,0,0,0⟩

def Valid (p q : ℕ) (x : Candidate) : Prop :=
  2 ≤ x.1 ∧ x.1^2 ≤ x.2.1 ∧ 0 < x.2.2.1 ∧ x.2.1 ^ q < x.1 ^ p ∧
  Certified x.2.2.1 (table x.2.2.2.1) (table x.2.2.2.2.1) (table x.2.2.2.2.2)

instance decidableValid (p q : ℕ) (x : Candidate) : Decidable (Valid p q x) := by
  unfold Valid Certified
  infer_instance

theorem terminates (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) :
    ∃ n, Valid p q (read n) := by sorry

def search (p q : ℕ) (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) : Candidate :=
  read (Nat.find (terminates hq hp))

theorem search_spec (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) :
    Valid p q (search p q hq hp) := by sorry

theorem margin (hτ : Rank.omega < τ) :
    ∃ p q : ℕ, 0 < q ∧ Rank.omega < (p:ℝ)/q ∧ (p:ℝ)/q < τ := by sorry

theorem rate (hq : 0 < q) (ht : (p:ℝ)/q ≤ τ) {x : Candidate} (hx : Valid p q x) :
    (x.2.1:ℝ) < (x.1:ℝ)^τ := by sorry

end FourierSchur.MainHorner.Tables

end

-- Main Horner Block Search
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Search for integer multiplication tables with enough rank slack for any
fixed number of forward and cleanup passes. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
namespace FourierSchur.MainHorner.Tables
variable {p q : ℕ} {τ : ℝ}

def FitsPasses (m p q : ℕ) (x : Candidate) : Prop :=
  Valid p q x ∧ (m*x.2.1)^q < x.1^p

instance decidableFits (m p q : ℕ) (x : Candidate) : Decidable (FitsPasses m p q x) := by
  unfold FitsPasses
  infer_instance

theorem passes_terminate (m : ℕ) (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) :
    ∃ n, FitsPasses m p q (read n) := by sorry

def forPasses (m p q : ℕ) (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) : Candidate :=
  read (Nat.find (passes_terminate m hq hp))

theorem passes_spec (m : ℕ) (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) :
    FitsPasses m p q (forPasses m p q hq hp) := by sorry

theorem passes_rate (m : ℕ) (hq : 0 < q) (ht : (p:ℝ)/q ≤ τ)
    {x : Candidate} (hx : FitsPasses m p q x) :
    ((m*x.2.1:ℕ):ℝ) < (x.1:ℝ)^τ := by sorry

end FourierSchur.MainHorner.Tables

end

-- Main Horner Rates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit divisor and padding computations for the enumerated scheme.
A positive integer k specifies a numerical exponent without computing ω. -/
set_option autoImplicit false
set_option maxHeartbeats 610000
namespace FourierSchur.MainHorner.Tables
variable {d k n R v : ℕ} {τ η : ℝ}

theorem split_exists (hd : 0 < d) :
    ∃ s : ℕ, Odd (d / 2^s) ∧ d = 2^s*(d / 2^s) := by sorry

def shift (hd : 0 < d) := Nat.find (split_exists hd)

theorem shift_spec (hd : 0 < d) :
    Odd (d / 2^(shift hd)) ∧ d = 2^(shift hd)*(d / 2^(shift hd)) ∧ shift hd ≤ d := by sorry

theorem padded_bound (hv : 2 ≤ v) (hτ : 0 ≤ τ) (hr : (R:ℝ) < (v:ℝ)^τ)
    (hn : 0 < n) : ((R^Nat.clog v n:ℕ):ℝ) ≤ (v:ℝ)^τ * (n:ℝ)^τ := by sorry

noncomputable def exponent (k : ℕ) : ℝ := ((9*k+1:ℕ):ℝ)/((4*k:ℕ):ℝ)

theorem exponent_gt (hk : 0 < k) : Rank.omega < exponent k := by sorry

theorem tight (hη : 0 < η) : ∃ k, 0 < k ∧ exponent k ≤ 9/4+η := by sorry

def coefficients (k : ℕ) (hk : 0 < k) : Candidate :=
  search (9*k+1) (4*k) (by positivity) (exponent_gt hk)

theorem coefficients_spec (k : ℕ) (hk : 0 < k) :
    let x := coefficients k hk
    2 ≤ x.1 ∧ x.1^2 ≤ x.2.1 ∧ 0 < x.2.2.1 ∧
      (x.2.1:ℝ) < (x.1:ℝ)^exponent k ∧
      Rank.ZIdentity x.2.2.1 (table x.2.2.2.1) (table x.2.2.2.2.1) (table x.2.2.2.2.2) := by sorry

end FourierSchur.MainHorner.Tables

end

-- Main Install Hook
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The last removal of letters has a dimension-independent overlap.
Summing over the two hook coordinates separately avoids the factor k
in the general tail estimate when the smallest hook exponent is one. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.MainInstall.Hook
open Tableaux RowCut AlphabetRestriction HeckeEncoding
open Finset
variable {q : ℝ} {d h k c : ℕ}

theorem combine {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    1 - x*y ≤ (1-x)+(1-y) := by sorry

theorem line_le (h₀ : 0 ≤ q) (h₁ : q < 1) {i : ℕ} (_hi : i < d) (b : ℕ) :
    hookRow q d i b ≤ 1 := by sorry

theorem line_loss (h₀ : 0 ≤ q) (h₁ : q ≤ 1/2) (a b : ℕ) :
    1 - ∏ j ∈ range b, (1-q^(a+j)) ≤ 2*q^a := by sorry

theorem row_loss (h₀ : 0 ≤ q) (h₁ : q ≤ 1/2) {i : ℕ} (hi : i < d) (b : ℕ) :
    1-hookRow q d i b ≤ 2*q^(d-i) := by sorry

theorem hook_le (h₀ : 0 ≤ q) (h₁ : q < 1) (hh : h ≤ d) (f : ℕ → ℕ) :
    hook q d h f ≤ 1 := by sorry

theorem area_loss (h₀ : 0 ≤ q) (h₁ : q ≤ 1/2) (f : ℕ → ℕ) (hh : h ≤ d) :
    1-hook q d h f ≤ 4*q^(d+1-h) := by sorry

theorem alphabet_loss {s : Tableaux.Shape k} (hs : height s ≤ d) (hd : d ≤ c)
    {t : ℝ} (ht : 1 < t) (ht' : t⁻¹^2 ≤ 1/2) :
    1 - coefficient s (principal t c) (Fin.castLE hd) ^ 2 ≤ 4*(t⁻¹^2) := by sorry

theorem endpoint {s : Tableaux.Shape k} (hs : height s ≤ d) (hd : d ≤ c) :
    15/16 ≤ coefficient s (principal (Real.exp Real.pi) c) (Fin.castLE hd) := by sorry

end FourierSchur.MainInstall.Hook

end
end

-- Main Install Amplify
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Cubic amplification after attenuating the amplitude by one half.
The iteration count is logarithmic in the requested number of bits.
The number of ordinary calls grows as three to this count. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.MainInstall.Hook
open Tableaux RowCut AlphabetRestriction HeckeEncoding
open Finset
variable {d c k n : ℕ} {x : ℝ}

theorem upper {s : Tableaux.Shape k} (hs : height s ≤ d) (hd : d ≤ c) {t : ℝ} (ht : 1 < t) :
    coefficient s (principal t c) (Fin.castLE hd) ≤ 1 := by sorry

def boost (x : ℝ) := (3*x-x^3)/2

def gain (x : ℝ) : ℕ → ℝ :=
  Nat.rec (motive:=fun _ => ℝ) x (fun _ y => boost y)

theorem gain_at_zero (x : ℝ) : gain x 0 = x := by sorry

theorem gain_at_succ (x : ℝ) (j : ℕ) : gain x (j+1) = boost (gain x j) := by sorry

theorem gap (x : ℝ) : 1 - boost x = (1-x)^2 * (2+x)/2 := by sorry

theorem stays (hx : 0 ≤ x) (hu : x ≤ 1) : 0 ≤ boost x ∧ boost x ≤ 1 := by sorry

theorem stable (hx : 0 ≤ x) (hu : x ≤ 1) (n : ℕ) : 0 ≤ gain x n ∧ gain x n ≤ 1 := by sorry

theorem decrease (hx : 15/16 ≤ x) (hu : x ≤ 1) (n : ℕ) :
    2*(1-gain x n) ≤ (1/8:ℝ)^(2^n) := by sorry

def rounds (p : ℕ) := Nat.clog 2 (p+2)

theorem precision (hx : 15/16 ≤ x) (hu : x ≤ 1) (p : ℕ) :
    2*(1-gain x (rounds p)) ≤ ((2:ℝ)^p)⁻¹ ^ 2 := by sorry

theorem usage (p : ℕ) : 3^rounds p ≤ (2*(p+2))^2 := by sorry

theorem endpoint_accurate {s : Tableaux.Shape k} (hs : height s ≤ d) (hd : d ≤ c) (p : ℕ) :
    2*(1-gain (coefficient s (principal (Real.exp Real.pi) c) (Fin.castLE hd)) (rounds p)) ≤
      ((2:ℝ)^p)⁻¹ ^ 2 := by sorry

end FourierSchur.MainInstall.Hook

end
end

-- Main Bundle Count Cells
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Normalization and signed cell averages for an arbitrary number of packed modes -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.MainCount.Packed

open Model Control BitCircuit GridFlagAux Finset
open ExactThree (ket zeroBits ket_norm)
open MeasureTheory ShearCells OccupationSigned
open LinearOccupationParallel (Labels)
open LinearOccupationSort (bits)
open scoped Classical

variable {X : Type} {m b n κ : ℕ}

theorem input_norm (S : Finset X) (f : X → Bits b) (hf : Function.Injective f) (α : X → ℂ) :
    ‖∑ x ∈ S, α x • branch (f x) (ket (zeroBits n))‖ =
      Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by sorry

def wave (S : Finset (Labels m)) (α : Labels m → ℂ) (z : Fin m → ℂ) :=
  ∑ x ∈ S, α x * Shears.array (fun i => (x i).toNat) z

theorem point (x : Labels m) (k : Code (2^(2*κ)) (Fin m)) :
    (∏ i, signedFamily κ (bits m) (code (x i))
      (code (CountEncoding.cellWord (2*κ) (k i)))) =
      CountCells.many (fun i => (x i).toNat) k := by sorry

theorem average (S : Finset (Labels m)) (α : Labels m → ℂ) (k : Code (2^(2*κ)) (Fin m)) :
    (∑ x ∈ S, α x * CountCells.many (fun i => (x i).toNat) k) =
      CellPermutation.sample (Grid.spacing (2^(2*κ)) ^ m) (boxC k) (wave S α) := by sorry

end FourierSchur.MainCount.Packed

end
end

-- Main Swap Create Header
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The apparent constant chosen from the full tableau is computed by
integer division and remainder. No tableau oracle is used. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.RectCreate.Direct
open RectRegisters RectWire Tableaux
variable {k N d v : ℕ} {s : Shape k}

theorem row_major (he : k = d*v) (hd : height s ≤ d) (hw : width s ≤ v)
    (j : Fin k) :
    let c := (standardize (HighestWeight.highest s hd)).val.symm j
    (row c).val = j.val/v ∧ (col c).val = j.val%v := by sorry

end FourierSchur.RectCreate.Direct

end
end

-- Main Bundle Count Precision
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit occupation precision from the input tape -/
set_option autoImplicit false
set_option maxHeartbeats 390000
noncomputable section
namespace FourierSchur.MainCount.Binary

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_sub)
open SmallEraseTM (parameters)
open LinearOccupationSort (bits)

def modes (z : ℕ) := z.unpair.1 + 2
def denominator (z : ℕ) := z.unpair.2 + 1
def request (m q : ℕ) := Nat.pair (m-2) (q-1)

theorem request_spec {m q : ℕ} (hm : 2 ≤ m) (hq : 1 ≤ q) :
    modes (request m q) = m ∧ denominator (request m q) = q := by sorry

attribute [local irreducible] EffectiveLibraryBits.Fast
theorem request_fast : Fast (fun x : ℕ × ℕ => request x.1 x.2) := by sorry

def clock (z : ℕ) := bits (modes z) + bits (denominator z) + 1
def precision (z : ℕ) := 256 * clock z + 2

theorem modes_fast : Fast modes := by sorry

theorem denominator_fast : Fast denominator := by sorry

theorem two_modes (z : ℕ) : 2 ≤ modes z := by sorry

theorem two_precision (z : ℕ) : 2 ≤ precision z := by sorry

theorem fit (z : ℕ) : bits (modes z) ≤ precision z + 1 := by sorry

theorem slope : CountBudget.slope 1 1 ≤ 256 := by sorry

theorem exp_bound (m : ℕ) : (m:ℝ) ≤ Real.exp (bits m) := by sorry

theorem precision_ok (z : ℕ) :
    1 ≤ (clock z:ℝ) ∧ (modes z:ℝ) ≤ Real.exp (2*1*(clock z:ℝ)) ∧
    CountBudget.slope 1 1 * (clock z:ℝ) ≤ (precision z:ℝ) ∧
    Real.exp (-1*(clock z:ℝ)) ≤ (denominator z:ℝ)⁻¹ := by sorry

theorem clock_tape (z : ℕ) : clock z ≤ 2*(parameters.encode z).length + 4 := by sorry

end FourierSchur.MainCount.Binary

end
end

-- Main Bundle Count Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary length of a square request at exponential accuracy -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace FourierSchur.MainCount.Binary
open SmallEraseTM (parameters)
open Real (exp)
variable {A c L : ℝ} {a : ℕ}

def rate (A c : ℝ) := ⌈2 * (A + 2*c + 1)⌉₊
def budget (A L : ℝ) := ⌈exp (A*L)⌉₊
def ask (a : ℕ) (A L : ℝ) := Nat.pair (a^2) (budget A L - 1)

theorem request_modes (a : ℕ) (A L : ℝ) : (ask a A L).unpair.1 = a^2 := by sorry

theorem budget_positive (A L : ℝ) : 1 ≤ budget A L := by sorry

theorem budget_bound (A L : ℝ) : (budget A L:ℝ)⁻¹ ≤ exp (-A*L) := by sorry

private theorem extra_digit {x : ℝ} (hx : 0 ≤ x) : exp x + 1 ≤ exp (x+1) := by
  have h := Real.one_le_exp_iff.mpr hx
  have h₂ : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  rw [Real.exp_add]
  nlinarith only [h,h₂]

private theorem rate_exp (A c : ℝ) (hL : 1 ≤ L) :
    exp ((A+2*c+1)*L) ≤ 2^(rate A c * ⌈L⌉₊) := by
  let N := rate A c * ⌈L⌉₊
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have hr : 2 * (A + 2*c + 1) ≤ (rate A c:ℝ) := Nat.le_ceil _
  have hn : 2*(A+2*c+1)*L ≤ (N:ℝ) := by
    rw [show N = rate A c * ⌈L⌉₊ from rfl,Nat.cast_mul]
    exact mul_le_mul hr (Nat.le_ceil L) (by linarith) (Nat.cast_nonneg _)
  have hb : (A+2*c+1)*L ≤ (N:ℝ)*Real.log 2 := by
    linarith only [hn,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg N)]
  have he := Real.exp_le_exp.mpr hb
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)] at he
  exact he

theorem tape_bound (hA : 0 ≤ A) (hc : 0 ≤ c) (hL : 1 ≤ L) (ha : (a:ℝ) ≤ exp (c*L)) :
    (parameters.encode (ask a A L)).length ≤ 2 * (rate A c * ⌈L⌉₊) := by sorry

end FourierSchur.MainCount.Binary

end
end

-- Main Bundle Count Tiny
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The two legal scalar labels and the precision margin for their joint error -/
set_option autoImplicit false
set_option maxHeartbeats 440000
noncomputable section
namespace FourierSchur.MainCount.Binary

open Model EffectiveLibraryBits A2TM Computability
open LinearOccupationSort (bits)
open LinearOccupationParallel (Labels sorted)
open scoped Classical

theorem margin (z : ℕ) : 2*Real.exp (-1*(clock z:ℝ)) ≤ (denominator z:ℝ)⁻¹ := by sorry

theorem one_sorted (x : Labels 1) : sorted x = x := by sorry

theorem two_labels (S : Finset (Labels 1)) : S.card ≤ 2 := by sorry

theorem two_error {n : ℕ} {δ : ℝ} (S : Finset (Labels 1)) (c : Circuit n)
    (u v : Labels 1 → Space n) (hδ : 0 ≤ δ)
    (he : ∀ x ∈ S, ‖run c (u x) - v x‖ ≤ δ) (α : Labels 1 → ℂ) :
    ‖run c (∑ x ∈ S, α x • u x) - ∑ x ∈ S, α x • v x‖ ≤
      2 * δ * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by sorry

def adjust (z : ℕ) := request z.unpair.1 (denominator z)

theorem adjust_fast : Fast adjust := by sorry

theorem adjust_spec (z : ℕ) (hz : 2 ≤ z.unpair.1) :
    modes (adjust z) = z.unpair.1 ∧ denominator (adjust z) = denominator z := by sorry

theorem clock_adjust (z : ℕ) (hz : 2 ≤ z.unpair.1) : clock (adjust z) ≤ clock z := by sorry

end FourierSchur.MainCount.Binary

end
end

-- Main Install Sector
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Relative errors for a labelled singular block. The labels are
retained as a single Hilbert space so that the estimates are uniform
over all superpositions. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainInstall.Hook
open Model SmallReflection
open scoped Classical InnerProductSpace
variable {n : ℕ} {ι : Type} [Fintype ι] {P Q : Bits n → Bool} {U : UnitaryOn n}
  {X Y : ι → Space n} {a : ι → ℝ} {δ : ℝ}

def projection (P : Bits n → Bool) : Space n →ₗ[ℂ] Space n :=
  (2:ℂ)⁻¹ • (LinearMap.id - (phase P true).toLinearEquiv.toLinearMap)

theorem projection_apply (P : Bits n → Bool) (v : Space n) (x : Bits n) :
    projection P v x = if P x then v x else 0 := by sorry

theorem projection_fix (P : Bits n → Bool) (x : Space n) :
    projection P (projection P x) = projection P x := by sorry

theorem projection_norm (P : Bits n → Bool) (x : Space n) :
    ‖projection P x‖ ≤ ‖x‖ := by sorry

theorem projection_left (P : Bits n → Bool) (x y : Space n) :
    ⟪projection P x,y⟫_ℂ = ⟪x,projection P y⟫_ℂ := by sorry

theorem positive (P : Bits n → Bool) (x : Space n) :
    phase P false x = (2:ℂ) • projection P x - x := by sorry

theorem negative (P : Bits n → Bool) (x : Space n) :
    phase P true x = x - (2:ℂ) • projection P x := by sorry

theorem phase_self (P : Bits n → Bool) (b : Bool) (x : Space n) :
    (phase P b).symm x = phase P b x := by sorry

def wave (X : ι → Space n) (t : ι → ℂ) := ∑ i, t i • X i

def band (a : ι → ℝ) (t : ι → ℂ) : ι → ℂ := fun i => (a i : ℂ) * t i

def size (t : ι → ℂ) := ‖WithLp.toLp 2 t‖

theorem band_norm (h : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (t : ι → ℂ) :
    size (band a t) ≤ size t := by sorry

structure Sector (P Q : Bits n → Bool) (U : UnitaryOn n)
    (X Y : ι → Space n) (a : ι → ℝ) (δ : ℝ) : Prop where
  source : ∀ t, projection P (wave X t) = wave X t
  target : ∀ t, projection Q (wave Y t) = wave Y t
  interval : ∀ i, 0 ≤ a i ∧ a i ≤ 1
  nonneg : 0 ≤ δ
  forward : ∀ t, ‖projection Q (U (wave X t)) - wave Y (band a t)‖ ≤ δ * size t
  reverse : ∀ t, ‖projection P (U.symm (wave Y t)) - wave X (band a t)‖ ≤ δ * size t

theorem Sector.symm (h : Sector P Q U X Y a δ) : Sector Q P U.symm Y X a δ := by sorry

end FourierSchur.MainInstall.Hook

end
end

-- Main Install Cubic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The signed tests and the adjoint in one physical amplification step
produce a cubic polynomial on every diagonal sector. The estimate tracks
the two compression errors without making any assumption on the garbage. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainInstall.Hook
open Model SmallReflection
open scoped Classical InnerProductSpace
variable {n : ℕ} {ι : Type} [Fintype ι] {P Q : Bits n → Bool} {U : UnitaryOn n}
  {X Y : ι → Space n} {a : ι → ℝ} {δ : ℝ}

def walk (P Q : Bits n → Bool) (U : UnitaryOn n) : UnitaryOn n :=
  U.trans (SmallAmplify.step U (phase Q true) (phase P false))

def cubic (x : ℝ) := 3*x-4*x^3

theorem walk_symm (P Q : Bits n → Bool) (U : UnitaryOn n) :
    (walk P Q U).symm = walk Q P U.symm := by sorry

theorem walk_action {x : Space n} (hx : projection P x = x) :
    projection Q (walk P Q U x) = (3:ℂ) • projection Q (U x) -
      (4:ℂ) • projection Q (U (projection P (U.symm (projection Q (U x))))) := by sorry

theorem polynomial (Y : ι → Space n) (a : ι → ℝ) (t : ι → ℂ) :
    wave Y (band (fun i => cubic (a i)) t) =
      (3:ℂ) • wave Y (band a t) - (4:ℂ) • wave Y (band a (band a (band a t))) := by sorry

theorem Sector.compression (h : Sector P Q U X Y a δ) {v : Space n}
    {t : ι → ℂ} {r : ℝ} (he : ‖v-wave X t‖ ≤ r) :
    ‖projection Q (U v) - wave Y (band a t)‖ ≤ r + δ * size t := by sorry

theorem Sector.triple (h : Sector P Q U X Y a δ) (t : ι → ℂ) :
    ‖projection Q (U (projection P (U.symm (projection Q (U (wave X t)))))) -
       wave Y (band a (band a (band a t)))‖ ≤ 3*δ*size t := by sorry

theorem Sector.amplify (h : Sector P Q U X Y a δ) (t : ι → ℂ) :
    ‖projection Q (walk P Q U (wave X t)) -
      wave Y (band (fun i => cubic (a i)) t)‖ ≤ 15*δ*size t := by sorry

theorem Sector.round (h : Sector P Q U X Y (fun i => a i/2) δ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    Sector P Q (walk P Q U) X Y (fun i => boost (a i)) (15*δ) := by sorry

theorem program (A S D : Circuit n) (hS : run S = phase Q true) (hD : run D = phase P false) :
    run (SmallAmplify.program A S D 1) = walk P Q (run A) := by sorry

end FourierSchur.MainInstall.Hook

end
end

-- Main Install Geometry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The lower height bound of an actual leaf survives both changes
of orientation. In particular no leaf of the large branch needs a
zero-length or unary special case. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.MainInstall.Leaves
open RecursionNode (Site sites program convertPair)
open Encoding (Plan)
variable {L m W s v d x y a : ℕ}

theorem not_flip (s v : ℕ) : Site.leaf x y ∉ convertPair s v := by sorry

theorem lower_in_sites (h : Plan (L^5) m W d s v a)
    (hs : (L^5)^2 ≤ 4*s) (hm : Site.leaf x y ∈ sites L m d s v) :
    (L^5)^2 ≤ 4*x := by sorry

theorem lower (hL : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (h : Site.leaf s v ∈ program L m W) : (L^5)^2 ≤ 4*s := by sorry

theorem ranges (hL : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (h : Site.leaf s v ∈ program L m W) :
    2 ≤ s ∧ 1 ≤ v ∧ v ≤ s ∧ min m (s*v) = s*v ∧ s*v ≤ (L^5)^4 ∧
      RowHalvingScale.Input L (s*v) (s*v) (s*v) := by sorry

end FourierSchur.MainInstall.Leaves

end
end

-- Main Bundle Count Select
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Selecting a circuit without paying the unchosen circuit's output length

The unused printer runs only on its fixed parameter zero. This permits
selection between different wire counts, including the empty register.
-/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4300
noncomputable section
namespace FourierSchur.MainCount.Select

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex binary_k)
open Polynomial (X eval_X eval_add eval_C)

abbrev Program := Σ n, Circuit n

def Generated (T : ℕ → Program) : Prop :=
  Uniform parameters (fun i => (T i).1) (fun i => (T i).2)

variable {A B E : ℕ → Program} {f : ℕ → Bool} {g : ℕ → ℕ}

theorem Generated.reindex (h : Generated A) (hg : Fast g) : Generated (fun i => A (g i)) := by sorry

theorem Generated.reverse (h : Generated A) :
    Generated (fun i => ⟨(A i).1,dagger (A i).2⟩) := by sorry

private theorem key (ha : Generated A) (hg : Fast g)
    (he : ∀ i, A (g i) = E i ∨ g i = 0) :
    ∃ y, Writes (charge parameters (fun i => (E i).2)) (query parameters) y ∧
      ∀ t, describes (fun i => (A (g i)).2) t (y t) := by
  obtain ⟨y,hy,hs⟩ := (uniform_iff parameters (fun i => (A (g i)).2)).mp (ha.reindex hg)
  refine ⟨y,?_,hs⟩
  refine hy.reindex id (X+Polynomial.C (A 0).2.length) ?_
  intro t
  rw [eval_add,eval_X,eval_C]
  simp only [charge,id]
  rcases he t.1 with h|h
  · rw [h]
    omega
  · rw [h]
    omega

def choose (f : ℕ → Bool) (A B : ℕ → Program) (i : ℕ) := if f i then A i else B i

theorem width_fast (hf : Fast f) (ha : Fast (fun i => (A i).1)) (hb : Fast (fun i => (B i).1)) :
    Fast (fun i => (choose f A B i).1) := by sorry

theorem generated (hf : Fast f) (ha : Generated A) (hb : Generated B) :
    Generated (choose f A B) := by sorry

theorem empty : Generated (fun _ => ⟨0,[]⟩) := by sorry

end FourierSchur.MainCount.Select

end
end

-- Exterior Sparse Domain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two single-copy exterior banks are two binary sparse mode
registers. Ground occupancy is the right summand of the alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1350
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open PulseSparse (Modes support)
open ExteriorHaar (Register)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {m p k l : ℕ}

def payloads (z : Register (2^p) 1) (side : Bool) : Modes p 1 :=
  fun j => Sum.elim (fun _ => 1) (fun _ => 0) (z.2 (((side,j),0),0))

theorem payloads_inj (p : ℕ) : Function.Injective (payloads (p:=p)) := by sorry

def Fits (m : ℕ) (z : Register (2^p) 1) :=
  ∀ side, (support (payloads z side)).card ≤ m

theorem vacant (p : ℕ) (σ : ExteriorPulse.Order (Bool × Fin (2^p)) 1) :
    payloads ((),ExteriorPulse.fill σ) = fun _ _ => 0 := by sorry

theorem vacant_fits (m p : ℕ) (σ : ExteriorPulse.Order (Bool × Fin (2^p)) 1) :
    Fits m ((),ExteriorPulse.fill σ) := by sorry

abbrev Archive (p m : ℕ) := {z : Register (2^p) 1 // Fits m z}

def Supported (m : ℕ) (x : ExteriorHaar.W k l (2^p) 1) :=
  ∀ z, ¬ Fits m z → x z = 0

theorem view_supported (m : ℕ) (x : HaarLoops.States k l (2^p) 1) :
    Supported (p:=p) m (ExteriorHaar.initial x) := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Vacuum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single copy of the alternating representation has a unique
permutation, with weight one. Hence the normalized two-bank input is
exactly a basis state, without an approximation parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open ExteriorPulse (Order fill vacuum weight sgn)
open ExteriorHaar (Register initial)
open HaarLoops (States)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {m p k l : ℕ}

def ground (p : ℕ) : Register (2^p) 1 := ((),fill (fun _ => 1))

def groundRow (p m : ℕ) : Archive p m :=
  ⟨ground p,vacant_fits m p (fun _ => 1)⟩

theorem sole (p : ℕ) :
    vacuum (Bool × Fin (2^p)) 1 () = Fock.basis (ground p) := by sorry

theorem initial_at (x : States k l (2^p) 1) (z : Register (2^p) 1) :
    initial x z = if ground p = z then x else 0 := by sorry

theorem initial_archive (x : States k l (2^p) 1) (z : Archive p m) :
    initial x z.val = if groundRow p m = z then x else 0 := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end
