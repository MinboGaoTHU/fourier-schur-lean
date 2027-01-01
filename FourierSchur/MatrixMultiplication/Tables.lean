import FourierSchur.Foundations.MatrixMultiplication
import Mathlib.Logic.Encodable.Pi
import FourierSchur.Workspace.Ledger
import FourierSchur.MatrixMultiplication.RationalRank
import Mathlib.Data.Nat.Factorization.Basic
import FourierSchur.RepresentationTheory.ExteriorRepresentation
import Mathlib.Analysis.Real.Pi.Bounds
import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.SchurTransform.RefinementCircuit
import FourierSchur.SchurTransform.MultisetShuffles
import FourierSchur.TensorPowers.ControlledTransform
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.RowOperations.RowHalvingScaleLayer
import FourierSchur.Gaussian.Sign
import FourierSchur.SchurTransform.TrimmingCircuit
import FourierSchur.ExteriorPowers.ExteriorHaarOpen

-- Main Horner Tables
section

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

theorem dot_add (A X Y : ZMat v) : dot A (X+Y) = dot A X + dot A Y := by
  simp only [dot,Matrix.add_apply,mul_add,Finset.sum_add_distrib]

theorem add_left (d : ℕ) (a b c : Fin R → ZMat v) (X Y Z : ZMat v) (i j : Fin v) :
    gap d a b c (X+Y) Z i j = gap d a b c X Z i j + gap d a b c Y Z i j := by
  simp only [gap,add_mul,Matrix.add_apply,mul_add,dot_add,Finset.sum_add_distrib]
  ring

theorem add_right (d : ℕ) (a b c : Fin R → ZMat v) (X Y Z : ZMat v) (i j : Fin v) :
    gap d a b c X (Y+Z) i j = gap d a b c X Y i j + gap d a b c X Z i j := by
  simp only [gap,add_mul,Matrix.add_apply,mul_add,dot_add,Finset.sum_add_distrib]
  ring

theorem on_units (f : ZMat v → ℤ) (ha : ∀ X Y, f (X+Y) = f X + f Y)
    (hu : ∀ i j : Fin v, f (Matrix.single i j 1) = 0) (X : ZMat v) : f X = 0 := by
  let F : ZMat v →+ ℤ := AddMonoidHom.mk' f ha
  change F X = 0
  rw [Matrix.matrix_eq_sum_single X,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h : F (Matrix.single i j 1) = 0 := hu i j
  have e : (Matrix.single i j (X i j) : ZMat v) = X i j • Matrix.single i j (1:ℤ) := by
    simp [Matrix.smul_single]
  rw [e,map_zsmul,h,smul_zero]

theorem certified_iff (d : ℕ) (a b c : Fin R → ZMat v) :
    Certified d a b c ↔ ZIdentity d a b c := by
  constructor
  · intro h X Y i j
    apply sub_eq_zero.mp
    refine on_units (fun U => gap d a b c U Y i j)
      (fun U V => add_left d a b c U V Y i j) ?_ X
    intro k l
    exact on_units (fun V => gap d a b c (Matrix.single k l 1) V i j)
      (fun U V => add_right d a b c _ U V i j) (fun s t => h k l s t i j) Y
  · intro h i j k l s t
    exact sub_eq_zero.mpr (h (Matrix.single i j 1) (Matrix.single k l 1) s t)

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
    ∃ n, Valid p q (read n) := by
  obtain ⟨v,R,hv,alg,hr⟩ := Rank.exists_algorithm hp
  obtain ⟨d,hd,a,b,c,hi⟩ := Rank.integer_identity alg
  let x : Candidate := ⟨v,R,d,fun r i j => a r i j,fun r i j => b r i j,fun r i j => c r i j⟩
  have hx : read (Encodable.encode x) = x := by simp [read]
  refine ⟨Encodable.encode x,?_⟩
  rw [hx]
  have ht : R^q < v^p := by
    have h := pow_lt_pow_left₀ hr (Nat.cast_nonneg _) hq.ne'
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), div_mul_cancel₀ _ hq'.ne',
      Real.rpow_natCast] at h
    exact_mod_cast h
  exact ⟨hv,Rank.square_le_rank alg,hd,ht,(certified_iff d a b c).mpr hi⟩

def search (p q : ℕ) (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) : Candidate :=
  read (Nat.find (terminates hq hp))

theorem search_spec (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) :
    Valid p q (search p q hq hp) :=
  Nat.find_spec (terminates hq hp)

theorem margin (hτ : Rank.omega < τ) :
    ∃ p q : ℕ, 0 < q ∧ Rank.omega < (p:ℝ)/q ∧ (p:ℝ)/q < τ := by
  have hg := sub_pos.mpr hτ
  obtain ⟨q,hq⟩ := exists_nat_gt (1 / (τ-Rank.omega))
  have hq' : (0:ℝ) < q := (by positivity : (0:ℝ) < 1/(τ-Rank.omega)).trans hq
  refine ⟨⌊Rank.omega*q⌋₊ + 1,q,by exact_mod_cast hq',?_,?_⟩
  · rw [lt_div_iff₀ hq',Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  · rw [div_lt_iff₀ hq',Nat.cast_add,Nat.cast_one]
    have hw : 0 ≤ Rank.omega := by linarith [Rank.two_le_omega]
    linarith [Nat.floor_le (show 0 ≤ Rank.omega*q by positivity), (div_lt_iff₀ hg).mp hq]

theorem rate (hq : 0 < q) (ht : (p:ℝ)/q ≤ τ) {x : Candidate} (hx : Valid p q x) :
    (x.2.1:ℝ) < (x.1:ℝ)^τ := by
  have hv : (1:ℝ) < x.1 := by exact_mod_cast show 1 < x.1 from hx.1
  refine lt_of_lt_of_le ?_ (Real.rpow_le_rpow_of_exponent_le hv.le ht)
  by_contra! h
  have he := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) h q
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),div_mul_cancel₀ _ hq'.ne',Real.rpow_natCast] at he
  exact (not_lt_of_ge he) (by exact_mod_cast hx.2.2.2.1)

end FourierSchur.MainHorner.Tables

end

-- Main Horner Block Search
section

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
    ∃ n, FitsPasses m p q (read n) := by
  obtain ⟨v,R,hv,alg,hr⟩ := MainSpace.blocked hp (max 1 m)
  obtain ⟨d,hd,a,b,c,hi⟩ := Rank.integer_identity alg
  let x : Candidate := ⟨v,R,d,fun r i j => a r i j,fun r i j => b r i j,fun r i j => c r i j⟩
  have hx : read (Encodable.encode x) = x := by simp [read]
  refine ⟨Encodable.encode x,?_⟩
  rw [hx]
  have ht : (max 1 m * R)^q < v^p := by
    have h := pow_lt_pow_left₀ hr (Nat.cast_nonneg _) hq.ne'
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),div_mul_cancel₀ _ hq'.ne',
      Real.rpow_natCast] at h
    exact_mod_cast h
  have h₀ : R ≤ max 1 m * R := Nat.le_mul_of_pos_left _ (le_max_left 1 m)
  have h₁ : m*R ≤ max 1 m * R := Nat.mul_le_mul_right _ (le_max_right _ _)
  exact ⟨⟨hv,Rank.square_le_rank alg,hd,(Nat.pow_le_pow_left h₀ q).trans_lt ht,
    (certified_iff d a b c).mpr hi⟩,(Nat.pow_le_pow_left h₁ q).trans_lt ht⟩

def forPasses (m p q : ℕ) (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) : Candidate :=
  read (Nat.find (passes_terminate m hq hp))

theorem passes_spec (m : ℕ) (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q) :
    FitsPasses m p q (forPasses m p q hq hp) :=
  Nat.find_spec (passes_terminate m hq hp)

theorem passes_rate (m : ℕ) (hq : 0 < q) (ht : (p:ℝ)/q ≤ τ)
    {x : Candidate} (hx : FitsPasses m p q x) :
    ((m*x.2.1:ℕ):ℝ) < (x.1:ℝ)^τ := by
  have hv : (1:ℝ) < x.1 := by exact_mod_cast show 1 < x.1 from hx.1.1
  refine lt_of_lt_of_le ?_ (Real.rpow_le_rpow_of_exponent_le hv.le ht)
  by_contra! h
  have he := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) h q
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),div_mul_cancel₀ _ hq'.ne',Real.rpow_natCast] at he
  exact (not_lt_of_ge he) (by exact_mod_cast hx.2)

end FourierSchur.MainHorner.Tables

end

-- Main Horner Rates
section

/-! Explicit divisor and padding computations for the enumerated scheme.
A positive integer k specifies a numerical exponent without computing ω. -/
set_option autoImplicit false
set_option maxHeartbeats 610000
namespace FourierSchur.MainHorner.Tables
variable {d k n R v : ℕ} {τ η : ℝ}

theorem split_exists (hd : 0 < d) :
    ∃ s : ℕ, Odd (d / 2^s) ∧ d = 2^s*(d / 2^s) := by
  obtain ⟨s,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  refine ⟨s,?_⟩
  rw [he,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  exact ⟨hm,rfl⟩

def shift (hd : 0 < d) := Nat.find (split_exists hd)

theorem shift_spec (hd : 0 < d) :
    Odd (d / 2^(shift hd)) ∧ d = 2^(shift hd)*(d / 2^(shift hd)) ∧ shift hd ≤ d := by
  have hs : Odd (d / 2^(shift hd)) ∧ d = 2^(shift hd)*(d / 2^(shift hd)) :=
    Nat.find_spec (split_exists hd)
  exact ⟨hs.1,hs.2,(Nat.lt_two_pow_self (n:=shift hd)).le.trans
    (Nat.le_of_dvd hd ⟨d / 2^(shift hd),hs.2⟩)⟩

theorem padded_bound (hv : 2 ≤ v) (hτ : 0 ≤ τ) (hr : (R:ℝ) < (v:ℝ)^τ)
    (hn : 0 < n) : ((R^Nat.clog v n:ℕ):ℝ) ≤ (v:ℝ)^τ * (n:ℝ)^τ := by
  have hp : (v:ℝ)^Nat.clog v n ≤ (v:ℝ)*n := by
    exact_mod_cast (Rank.padding hv hn).2
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hr.le (Nat.clog v n)).trans ?_
  rw [Real.rpow_pow_comm (Nat.cast_nonneg _),
    ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact Real.rpow_le_rpow (by positivity) hp hτ

noncomputable def exponent (k : ℕ) : ℝ := ((9*k+1:ℕ):ℝ)/((4*k:ℕ):ℝ)

theorem exponent_gt (hk : 0 < k) : Rank.omega < exponent k := by
  refine NineQuarters.omega_bound.trans_lt ?_
  unfold exponent
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < ((4*k:ℕ):ℝ))]
  push_cast
  linarith

theorem tight (hη : 0 < η) : ∃ k, 0 < k ∧ exponent k ≤ 9/4+η := by
  obtain ⟨j,hj⟩ := exists_nat_gt (1 / (4*η))
  have hj' : 0 < j := by
    exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 1/(4*η)) hj)
  refine ⟨j,hj',?_⟩
  unfold exponent
  rw [div_le_iff₀ (by positivity : (0:ℝ) < ((4*j:ℕ):ℝ))]
  push_cast
  linarith [(div_lt_iff₀ (by positivity : (0:ℝ) < 4*η)).mp hj]

def coefficients (k : ℕ) (hk : 0 < k) : Candidate :=
  search (9*k+1) (4*k) (by positivity) (exponent_gt hk)

theorem coefficients_spec (k : ℕ) (hk : 0 < k) :
    let x := coefficients k hk
    2 ≤ x.1 ∧ x.1^2 ≤ x.2.1 ∧ 0 < x.2.2.1 ∧
      (x.2.1:ℝ) < (x.1:ℝ)^exponent k ∧
      Rank.ZIdentity x.2.2.1 (table x.2.2.2.1) (table x.2.2.2.2.1) (table x.2.2.2.2.2) := by
  have hq : 0 < 4*k := by positivity
  have hv : Valid (9*k+1) (4*k) (coefficients k hk) :=
    search_spec (p:=9*k+1) hq (exponent_gt hk)
  exact ⟨hv.1,hv.2.1,hv.2.2.1,rate hq le_rfl hv,(certified_iff _ _ _ _).mp hv.2.2.2.2⟩

end FourierSchur.MainHorner.Tables

end

-- Main Install Hook
section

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
    1 - x*y ≤ (1-x)+(1-y) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

theorem line_le (h₀ : 0 ≤ q) (h₁ : q < 1) {i : ℕ} (_hi : i < d) (b : ℕ) :
    hookRow q d i b ≤ 1 :=
  Finset.prod_le_one (fun j _ => factor_nonneg h₀ h₁.le _)
    (fun j _ => sub_le_self _ (pow_nonneg h₀ _))

theorem line_loss (h₀ : 0 ≤ q) (h₁ : q ≤ 1/2) (a b : ℕ) :
    1 - ∏ j ∈ range b, (1-q^(a+j)) ≤ 2*q^a := by
  induction b generalizing a with
  | zero => simp; positivity
  | succ b ih =>
    have h : (∏ j ∈ range b, (1-q^((a+1)+j))) ≤ 1 :=
      Finset.prod_le_one (fun j _ => factor_nonneg h₀ (by linarith : q ≤ 1) _)
        (fun j _ => sub_le_self _ (pow_nonneg h₀ _))
    rw [Finset.prod_range_succ']
    have he : (∏ j ∈ range b, (1-q^(a+(j+1)))) =
        ∏ j ∈ range b, (1-q^((a+1)+j)) := by
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [show a+(j+1) = a+1+j by omega]
    rw [he,Nat.add_zero]
    have hh := ih (a+1)
    rw [pow_succ] at hh
    refine (combine h (sub_le_self _ (pow_nonneg h₀ _))).trans ?_
    simp only [Nat.add_zero]
    nlinarith only [hh, mul_le_mul_of_nonneg_right h₁ (pow_nonneg h₀ a)]

theorem row_loss (h₀ : 0 ≤ q) (h₁ : q ≤ 1/2) {i : ℕ} (hi : i < d) (b : ℕ) :
    1-hookRow q d i b ≤ 2*q^(d-i) := by
  simpa only [hookRow,show ∀ j, d+j-i = d-i+j by intro j; omega] using
    line_loss h₀ h₁ (d-i) b

theorem hook_le (h₀ : 0 ≤ q) (h₁ : q < 1) (hh : h ≤ d) (f : ℕ → ℕ) :
    hook q d h f ≤ 1 :=
  Finset.prod_le_one
    (fun i hi => (hookRow_pos h₀ h₁ ((mem_range.mp hi).trans_le hh) _).le)
    (fun i hi => line_le h₀ h₁ ((mem_range.mp hi).trans_le hh) _)

theorem area_loss (h₀ : 0 ≤ q) (h₁ : q ≤ 1/2) (f : ℕ → ℕ) (hh : h ≤ d) :
    1-hook q d h f ≤ 4*q^(d+1-h) := by
  have hq : q < 1 := by linarith
  induction h with
  | zero =>
    simp only [hook,range_zero,prod_empty,sub_self]
    positivity
  | succ h ih =>
    have hl := combine (hook_le h₀ hq (show h ≤ d by omega) f)
      (line_le h₀ hq (show h < d from hh) (f h))
    rw [hook,prod_range_succ]
    have hs := ih (by omega)
    rw [show d+1-h = d-h+1 by omega,pow_succ] at hs
    rw [show d+1-(h+1) = d-h by omega]
    refine hl.trans ((add_le_add hs (row_loss h₀ h₁ (show h < d from hh) _)).trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (pow_nonneg h₀ (d-h))]

theorem alphabet_loss {s : Tableaux.Shape k} (hs : height s ≤ d) (hd : d ≤ c)
    {t : ℝ} (ht : 1 < t) (ht' : t⁻¹^2 ≤ 1/2) :
    1 - coefficient s (principal t c) (Fin.castLE hd) ^ 2 ≤ 4*(t⁻¹^2) := by
  let z := t⁻¹^2
  have hz : 0 ≤ z := sq_nonneg _
  have hu : z < 1 := lt_of_le_of_lt ht' (by norm_num)
  rw [principal_hook hs hd ht]
  have hd' := hook_pos hz hu (hs.trans hd) (lengths s)
  have h := hook_le hz hu (hs.trans hd) (lengths s)
  have hnum := hook_pos hz hu hs (lengths s)
  refine (sub_le_sub_left (le_div_iff₀ hd' |>.mpr
    (mul_le_of_le_one_right hnum.le h)) _).trans ?_
  refine (area_loss hz ht' _ hs).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_of_le_one hz hu.le (by omega : d+1-height s ≠ 0)) (by norm_num)

theorem endpoint {s : Tableaux.Shape k} (hs : height s ≤ d) (hd : d ≤ c) :
    15/16 ≤ coefficient s (principal (Real.exp Real.pi) c) (Fin.castLE hd) := by
  have ht : 8 ≤ Real.exp Real.pi := by
    have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 3
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    exact h.trans (Real.exp_le_exp.mpr Real.pi_gt_three.le)
  have hu : (Real.exp Real.pi)⁻¹ ^ 2 ≤ 1/64 := by
    rw [inv_pow,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hb := alphabet_loss hs hd (by linarith : 1 < Real.exp Real.pi) (by linarith)
  have he := coefficient_pos hs (hs.trans hd) (principal_pos (Real.exp_pos Real.pi) c)
    (Fin.castLE hd)
  nlinarith only [hu,hb,he]

end FourierSchur.MainInstall.Hook

end
end

-- Main Install Amplify
section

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
    coefficient s (principal t c) (Fin.castLE hd) ≤ 1 := by
  have hp : 0 < t⁻¹ := inv_pos.mpr (by linarith)
  have hq : t⁻¹^2 < 1 := pow_lt_one₀ hp.le (inv_lt_one_of_one_lt₀ ht) (by decide)
  have h : coefficient s (principal t c) (Fin.castLE hd) ^ 2 ≤ 1 := by
    rw [principal_hook hs hd ht]
    apply (div_le_one (hook_pos (sq_nonneg _) hq (hs.trans hd) _)).mpr
    apply Finset.prod_le_prod
      (fun i hi => (hookRow_pos (sq_nonneg _) hq ((mem_range.mp hi).trans_le hs) _).le)
    intro i _
    apply Finset.prod_le_prod (fun _ _ => factor_nonneg (sq_nonneg _) hq.le _)
    intro j _
    exact factor_mono (sq_nonneg _) hq.le (by omega)
  nlinarith

def boost (x : ℝ) := (3*x-x^3)/2

def gain (x : ℝ) : ℕ → ℝ :=
  Nat.rec (motive:=fun _ => ℝ) x (fun _ y => boost y)

theorem gain_at_zero (x : ℝ) : gain x 0 = x := rfl
theorem gain_at_succ (x : ℝ) (j : ℕ) : gain x (j+1) = boost (gain x j) := rfl

theorem gap (x : ℝ) : 1 - boost x = (1-x)^2 * (2+x)/2 := by
  unfold boost
  ring

theorem stays (hx : 0 ≤ x) (hu : x ≤ 1) : 0 ≤ boost x ∧ boost x ≤ 1 := by
  constructor
  · have hh := pow_le_of_le_one hx hu (by decide : 3 ≠ 0)
    unfold boost
    linarith
  · apply sub_nonneg.mp
    rw [gap]
    positivity

theorem stable (hx : 0 ≤ x) (hu : x ≤ 1) (n : ℕ) : 0 ≤ gain x n ∧ gain x n ≤ 1 := by
  induction n with
  | zero => exact ⟨hx,hu⟩
  | succ n ih => exact stays ih.1 ih.2

theorem decrease (hx : 15/16 ≤ x) (hu : x ≤ 1) (n : ℕ) :
    2*(1-gain x n) ≤ (1/8:ℝ)^(2^n) := by
  induction n with
  | zero =>
    rw [gain_at_zero,pow_zero,pow_one]
    linarith
  | succ j ih =>
    have h := (stable (show 0 ≤ x by linarith) hu j).2
    rw [gain_at_succ,gap,pow_succ (2:ℕ),pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by linarith) ih 2)
    nlinarith only [mul_le_mul_of_nonneg_left (by linarith : 2+gain x j ≤ 4)
      (sq_nonneg (1-gain x j))]

def rounds (p : ℕ) := Nat.clog 2 (p+2)

theorem precision (hx : 15/16 ≤ x) (hu : x ≤ 1) (p : ℕ) :
    2*(1-gain x (rounds p)) ≤ ((2:ℝ)^p)⁻¹ ^ 2 := by
  refine (decrease hx hu _).trans ?_
  have hh : p ≤ 2^rounds p := (by omega : p ≤ p+2).trans (Nat.le_pow_clog (by decide) _)
  rw [inv_pow,← pow_mul,mul_comm p 2,pow_mul,← inv_pow]
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num) hh).trans ?_
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem usage (p : ℕ) : 3^rounds p ≤ (2*(p+2))^2 := by
  have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < p+2 by omega)
  have hr : 0 < rounds p := Nat.clog_pos (by decide) (by omega)
  have hu : 2^rounds p ≤ 2*(p+2) := by
    rw [← Nat.sub_add_cancel hr, pow_succ']
    exact Nat.mul_le_mul_left _ h.le
  refine (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) (rounds p)).trans ?_
  rw [← pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left hu _

theorem endpoint_accurate {s : Tableaux.Shape k} (hs : height s ≤ d) (hd : d ≤ c) (p : ℕ) :
    2*(1-gain (coefficient s (principal (Real.exp Real.pi) c) (Fin.castLE hd)) (rounds p)) ≤
      ((2:ℝ)^p)⁻¹ ^ 2 :=
  precision (endpoint hs hd) (upper hs hd (Real.one_lt_exp_iff.mpr Real.pi_pos)) p

end FourierSchur.MainInstall.Hook

end
end

-- Main Bundle Count Cells
section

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
      Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by
  let v := ∑ x ∈ S, α x • branch (f x) (ket (zeroBits n))
  have read (i : Bits b) : split (flat n b) v i =
      ∑ x ∈ S, α x • if i = f x then ket (zeroBits n) else 0 := by
    unfold v
    rw [map_sum,WithLp.ofLp_sum,Finset.sum_apply]
    simp only [map_smul,PiLp.smul_apply,branch_at]
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity),← (split (flat n b)).norm_map,PiLp.norm_sq_eq_of_L2]
  rw [← sum_subset (subset_univ (S.image f)) ?_,sum_image hf.injOn]
  · refine sum_congr rfl fun x hx => ?_
    rw [read,sum_eq_single_of_mem x hx]
    · rw [if_pos rfl,norm_smul,ket_norm,mul_one]
    · intro j _ hj
      rw [if_neg (hf.ne hj.symm),smul_zero]
  · intro i _ hi
    rw [read,sum_eq_zero]
    · simp
    · intro x hx
      rw [if_neg (fun h => hi (mem_image.mpr ⟨x,hx,h.symm⟩)),smul_zero]

def wave (S : Finset (Labels m)) (α : Labels m → ℂ) (z : Fin m → ℂ) :=
  ∑ x ∈ S, α x * Shears.array (fun i => (x i).toNat) z

theorem point (x : Labels m) (k : Code (2^(2*κ)) (Fin m)) :
    (∏ i, signedFamily κ (bits m) (code (x i))
      (code (CountEncoding.cellWord (2*κ) (k i)))) =
      CountCells.many (fun i => (x i).toNat) k := by
  unfold CountCells.many
  refine prod_congr rfl fun i _ => ?_
  rw [signedFamily,LinearOccupationOracle.number_code,CountEncoding.evaluate]

theorem average (S : Finset (Labels m)) (α : Labels m → ℂ) (k : Code (2^(2*κ)) (Fin m)) :
    (∑ x ∈ S, α x * CountCells.many (fun i => (x i).toNat) k) =
      CellPermutation.sample (Grid.spacing (2^(2*κ)) ^ m) (boxC k) (wave S α) := by
  have hf : volume (boxC k) ≠ ⊤ := by
    rw [volume_box]
    exact ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hi (x : Labels m) : IntegrableOn
      (fun z => α x * Shears.array (fun i => (x i).toNat) z) (boxC k) :=
    (CellPermutation.local_integrable hf (Shears.array_memLp _)).const_mul _
  unfold CellPermutation.sample wave
  rw [integral_finsetSum _ (fun x _ => hi x),mul_sum,Complex.ofReal_pow,← inv_pow]
  refine sum_congr rfl fun x _ => ?_
  rw [CountCells.many_eq, Fintype.card_fin, integral_const_mul]
  ring

end FourierSchur.MainCount.Packed

end
end

-- Main Swap Create Header
section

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
    (row c).val = j.val/v ∧ (col c).val = j.val%v := by
  let G := HighestWeight.highest s hd
  let t := (standardize G).val
  let q := Equiv.ofBijective _ (RectLayout.loc_bijective he hd hw)
  let f := t.symm.trans (q.trans (finProdFinEquiv.trans (finCongr he.symm)))
  have express (i : Fin k) : (f i).val =
      (col (t.symm i)).val + v*(row (t.symm i)).val := rfl
  have h : Monotone f := by
    intro i j hij
    have hr : (row (t.symm i)).val ≤ (row (t.symm j)).val :=
      (Prod.Lex.toLex_le_toLex'.mp (refineOrder_mono G hij)).1
    change (f i).val ≤ (f j).val
    rw [express,express]
    rcases hr.eq_or_lt with heq|hlt
    · have hc : col (t.symm i) ≤ col (t.symm j) := by
        by_contra! hv
        have ht : t.symm j < t.symm i :=
          lt_of_le_not_ge ⟨heq.ge,hv.le⟩ (fun h => hv.not_ge h.2)
        have hu := (standardize G).property ht
        change t _ < t _ at hu
        rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hu
        exact hu.not_ge hij
      exact Nat.add_le_add hc (Nat.mul_le_mul_left v heq.le)
    · have hi : (col (t.symm i)).val < v := (q (t.symm i)).2.isLt
      have hs := Nat.mul_le_mul_left v (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at hs
      omega
  have hf : StrictMono f := fun a b hab =>
    lt_of_le_of_ne (h hab.le) (fun he => hab.ne (f.injective he))
  have hz : f j = j := hf.apply_eq
  have ht : finProdFinEquiv (q (t.symm j)) = (finCongr he.symm).symm j :=
    (finCongr he.symm).eq_symm_apply.mpr hz
  have heq := finProdFinEquiv.eq_symm_apply.mpr ht
  exact ⟨congrArg (fun p : Fin d × Fin v => p.1.val) heq,
    congrArg (fun p : Fin d × Fin v => p.2.val) heq⟩

end FourierSchur.RectCreate.Direct

end
end

-- Main Bundle Count Precision
section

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
    modes (request m q) = m ∧ denominator (request m q) = q := by
  simp only [modes,denominator,request,Nat.unpair_pair,Nat.sub_add_cancel hm,Nat.sub_add_cancel hq,
    and_self]

attribute [local irreducible] EffectiveLibraryBits.Fast
theorem request_fast : Fast (fun x : ℕ × ℕ => request x.1 x.2) := by
  have h := fast_id (α:=ℕ × ℕ)
  have hm : Fast (fun x : ℕ × ℕ => x.1 - 2) := nat_sub.comp (h.fst.pair (fast_const 2))
  have hq : Fast (fun x : ℕ × ℕ => x.2 - 1) := nat_sub.comp (h.snd.pair (fast_const 1))
  have hk := TMPair.pair.comp (hm.pair hq)
  exact hk

def clock (z : ℕ) := bits (modes z) + bits (denominator z) + 1
def precision (z : ℕ) := 256 * clock z + 2

theorem modes_fast : Fast modes :=
  nat_add.comp (TMPair.unpair.fst.pair (fast_const 2))

theorem denominator_fast : Fast denominator :=
  nat_add.comp (TMPair.unpair.snd.pair (fast_const 1))

theorem two_modes (z : ℕ) : 2 ≤ modes z := Nat.le_add_left _ _
theorem two_precision (z : ℕ) : 2 ≤ precision z := Nat.le_add_left _ _
theorem fit (z : ℕ) : bits (modes z) ≤ precision z + 1 := by
  unfold precision clock
  omega

theorem slope : CountBudget.slope 1 1 ≤ 256 := by
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (4/3)⁻¹)
  rw [Real.log_inv] at hl
  have hu := Real.log_le_log (by norm_num : (0:ℝ) < 2000000*4^6)
    (by norm_num : (2000000:ℝ)*4^6 ≤ 2^33)
  rw [Real.log_pow] at hu
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  unfold CountBudget.slope
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 4/3))).mpr
  norm_num at hl hu
  linarith only [hl,hu,h2]

theorem exp_bound (m : ℕ) : (m:ℝ) ≤ Real.exp (bits m) := by
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (CountRates.labels_le m).trans ?_
  simpa only [← Real.exp_nat_mul,mul_one] using
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2 (bits m)

theorem precision_ok (z : ℕ) :
    1 ≤ (clock z:ℝ) ∧ (modes z:ℝ) ≤ Real.exp (2*1*(clock z:ℝ)) ∧
    CountBudget.slope 1 1 * (clock z:ℝ) ≤ (precision z:ℝ) ∧
    Real.exp (-1*(clock z:ℝ)) ≤ (denominator z:ℝ)⁻¹ := by
  have hm : bits (modes z) ≤ clock z := by unfold clock; omega
  have hd : bits (denominator z) ≤ clock z := by unfold clock; omega
  have hc : 1 ≤ clock z := Nat.le_add_left _ _
  refine ⟨by exact_mod_cast hc, (exp_bound _).trans (Real.exp_le_exp.mpr ?_),?_,?_⟩
  · have h : (bits (modes z):ℝ) ≤ clock z := by exact_mod_cast hm
    linarith only [h,Nat.cast_nonneg (α:=ℝ) (clock z)]
  · apply (mul_le_mul_of_nonneg_right slope (Nat.cast_nonneg (clock z))).trans
    unfold precision
    push_cast
    linarith
  · rw [neg_one_mul,Real.exp_neg]
    have he : 0 < (denominator z:ℝ) := by unfold denominator; positivity
    apply (inv_le_inv₀ (Real.exp_pos _) he).mpr
    exact (exp_bound _).trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr hd))

theorem clock_tape (z : ℕ) : clock z ≤ 2*(parameters.encode z).length + 4 := by
  have hz : z < 2^(parameters.encode z).length := by
    have h := TMRequest.value_lt z
    rw [TMRequest.size_nat] at h
    exact h
  have hm : bits (modes z) ≤ (parameters.encode z).length + 2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    unfold modes
    have := Nat.unpair_left_le z
    omega
  have hq : bits (denominator z) ≤ (parameters.encode z).length + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    unfold denominator
    have := Nat.unpair_right_le z
    omega
  unfold clock
  omega

end FourierSchur.MainCount.Binary

end
end

-- Main Bundle Count Schedule
section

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

theorem request_modes (a : ℕ) (A L : ℝ) : (ask a A L).unpair.1 = a^2 := by
  rw [ask,Nat.unpair_pair]

theorem budget_positive (A L : ℝ) : 1 ≤ budget A L := Nat.ceil_pos.mpr (Real.exp_pos _)

theorem budget_bound (A L : ℝ) : (budget A L:ℝ)⁻¹ ≤ exp (-A*L) := by
  rw [neg_mul,Real.exp_neg]
  have he : exp (A*L) ≤ (budget A L:ℝ) := Nat.le_ceil _
  exact (inv_le_inv₀ ((Real.exp_pos _).trans_le he) (Real.exp_pos _)).mpr he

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
    (parameters.encode (ask a A L)).length ≤ 2 * (rate A c * ⌈L⌉₊) := by
  have h₀ : 0 ≤ L := by linarith
  have hn := rate_exp A c hL
  have hm : ((a^2:ℕ):ℝ) ≤ exp (2*c*L) := by
    rw [Nat.cast_pow,show 2*c*L = c*L+c*L by ring,Real.exp_add,sq]
    exact mul_self_le_mul_self (Nat.cast_nonneg _) ha
  have hu : a^2+1 ≤ 2^(rate A c * ⌈L⌉₊) := by
    have h' := (add_le_add hm (le_refl (1:ℝ))).trans ((extra_digit (by positivity : 0 ≤ 2*c*L)).trans
      ((Real.exp_le_exp.mpr (by nlinarith : 2*c*L+1 ≤ (A+2*c+1)*L)).trans hn))
    exact_mod_cast h'
  have hq : budget A L ≤ 2^(rate A c * ⌈L⌉₊) := by
    have hb : (budget A L:ℝ) < exp (A*L)+1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h := hb.le.trans ((extra_digit (mul_nonneg hA h₀)).trans
      ((Real.exp_le_exp.mpr (by nlinarith : A*L+1 ≤ (A+2*c+1)*L)).trans hn))
    exact_mod_cast h
  have hmax : max (a^2) (budget A L-1)+1 ≤ 2^(rate A c * ⌈L⌉₊) := by omega
  have hpair : ask a A L < 2^(2 * (rate A c * ⌈L⌉₊)) := by
    rw [Nat.mul_comm 2,pow_mul]
    exact (Nat.pair_lt_max_add_one_sq _ _).trans_le (Nat.pow_le_pow_left hmax 2)
  have h := TMRequest.size_bound _ _ hpair
  rw [TMRequest.size_nat] at h
  exact h

end FourierSchur.MainCount.Binary

end
end

-- Main Bundle Count Tiny
section

/-! # The two legal scalar labels and the precision margin for their joint error -/
set_option autoImplicit false
set_option maxHeartbeats 440000
noncomputable section
namespace FourierSchur.MainCount.Binary

open Model EffectiveLibraryBits A2TM Computability
open LinearOccupationSort (bits)
open LinearOccupationParallel (Labels sorted)
open scoped Classical

theorem margin (z : ℕ) : 2*Real.exp (-1*(clock z:ℝ)) ≤ (denominator z:ℝ)⁻¹ := by
  have h₀ : 0 < (denominator z:ℝ) := by unfold denominator; positivity
  have h₁ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hd : bits (denominator z) + 1 ≤ clock z := by unfold clock; omega
  have hr : (bits (denominator z):ℝ) + 1 ≤ clock z := by exact_mod_cast hd
  rw [neg_one_mul,Real.exp_neg,← div_eq_mul_inv,← one_div]
  rw [div_le_div_iff₀ (Real.exp_pos _) h₀,one_mul]
  refine (mul_le_mul h₁ (exp_bound _) h₀.le (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,add_comm,Real.exp_le_exp]
  exact hr

theorem one_sorted (x : Labels 1) : sorted x = x := by
  funext i
  exact congrArg x (Subsingleton.elim _ _)

theorem two_labels (S : Finset (Labels 1)) : S.card ≤ 2 := by
  let f := fun x : Labels 1 => BitCircuit.code (x 0)
  have hf : Function.Injective f := by
    intro x y h
    have h₀ : x 0 = y 0 := BitCircuit.Encoding.inj h
    funext i
    rw [Subsingleton.elim i (0 : Fin 1),h₀]
  rw [← Finset.card_image_of_injective S hf]
  apply (Finset.card_le_univ _).trans
  change Fintype.card (Bits (bits 1)) ≤ 2
  simp [Bits,show bits 1 = 1 from by decide]

theorem two_error {n : ℕ} {δ : ℝ} (S : Finset (Labels 1)) (c : Circuit n)
    (u v : Labels 1 → Space n) (hδ : 0 ≤ δ)
    (he : ∀ x ∈ S, ‖run c (u x) - v x‖ ≤ δ) (α : Labels 1 → ℂ) :
    ‖run c (∑ x ∈ S, α x • u x) - ∑ x ∈ S, α x • v x‖ ≤
      2 * δ * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by
  let R := Real.sqrt (∑ x ∈ S, ‖α x‖^2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have ha (x : Labels 1) (hx : x ∈ S) : ‖α x‖ ≤ R := by
    apply (sq_le_sq₀ (norm_nonneg _) hR).mp
    unfold R
    rw [Real.sq_sqrt (by positivity)]
    exact Finset.single_le_sum (f:=fun y => ‖α y‖^2) (fun _ _ => sq_nonneg _) hx
  rw [map_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ S, δ * R := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [map_smul,← smul_sub,norm_smul,mul_comm]
      exact mul_le_mul (he x hx) (ha x hx) (norm_nonneg _) hδ
    _ = (S.card:ℝ) * (δ * R) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 2 * (δ * R) := mul_le_mul_of_nonneg_right (by exact_mod_cast two_labels S)
      (mul_nonneg hδ hR)
    _ = _ := (mul_assoc _ _ _).symm

def adjust (z : ℕ) := request z.unpair.1 (denominator z)

theorem adjust_fast : Fast adjust := by
  have h := request_fast.comp (TMPair.unpair.fst.pair denominator_fast)
  exact h

theorem adjust_spec (z : ℕ) (hz : 2 ≤ z.unpair.1) :
    modes (adjust z) = z.unpair.1 ∧ denominator (adjust z) = denominator z :=
  request_spec hz (Nat.le_add_left _ _)

theorem clock_adjust (z : ℕ) (hz : 2 ≤ z.unpair.1) : clock (adjust z) ≤ clock z := by
  unfold clock
  rw [(adjust_spec z hz).1,(adjust_spec z hz).2]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 (Nat.le_add_right z.unpair.1 2))) _) _

end FourierSchur.MainCount.Binary

end
end

-- Main Install Sector
section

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
    projection P v x = if P x then v x else 0 := by
  change ((2:ℂ)⁻¹ • (v - phase P true v) : Space n) x = _
  rw [PiLp.smul_apply,smul_eq_mul,PiLp.sub_apply,phase_apply]
  cases P x <;> simp [weight] <;> ring

theorem projection_fix (P : Bits n → Bool) (x : Space n) :
    projection P (projection P x) = projection P x := by
  apply PiLp.ext
  intro i
  cases hp : P i <;> simp [projection_apply,hp]

theorem projection_norm (P : Bits n → Bool) (x : Space n) :
    ‖projection P x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i _
  rw [projection_apply]
  split
  · exact le_rfl
  · simpa using sq_nonneg ‖x i‖

theorem projection_left (P : Bits n → Bool) (x y : Space n) :
    ⟪projection P x,y⟫_ℂ = ⟪x,projection P y⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  cases hi : P i <;> simp [projection_apply,hi]

theorem positive (P : Bits n → Bool) (x : Space n) :
    phase P false x = (2:ℂ) • projection P x - x := by
  apply PiLp.ext
  intro i
  rw [phase_apply,PiLp.sub_apply,PiLp.smul_apply,projection_apply]
  cases P i <;> simp [weight] <;> ring

theorem negative (P : Bits n → Bool) (x : Space n) :
    phase P true x = x - (2:ℂ) • projection P x := by
  apply PiLp.ext
  intro i
  rw [phase_apply,PiLp.sub_apply,PiLp.smul_apply,projection_apply]
  cases P i <;> simp [weight] <;> ring

theorem phase_self (P : Bits n → Bool) (b : Bool) (x : Space n) :
    (phase P b).symm x = phase P b x := by
  apply (phase P b).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply PiLp.ext
  intro i
  simp only [phase_apply]
  unfold weight
  split <;> simp

def wave (X : ι → Space n) (t : ι → ℂ) := ∑ i, t i • X i

def band (a : ι → ℝ) (t : ι → ℂ) : ι → ℂ := fun i => (a i : ℂ) * t i

def size (t : ι → ℂ) := ‖WithLp.toLp 2 t‖

theorem band_norm (h : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (t : ι → ℂ) :
    size (band a t) ≤ size t := by
  unfold size
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i _
  change ‖(a i:ℂ)*t i‖^2 ≤ ‖t i‖^2
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h i).1]
  exact pow_le_pow_left₀ (mul_nonneg (h i).1 (norm_nonneg _)) (mul_le_of_le_one_left (norm_nonneg _) (h i).2) 2

structure Sector (P Q : Bits n → Bool) (U : UnitaryOn n)
    (X Y : ι → Space n) (a : ι → ℝ) (δ : ℝ) : Prop where
  source : ∀ t, projection P (wave X t) = wave X t
  target : ∀ t, projection Q (wave Y t) = wave Y t
  interval : ∀ i, 0 ≤ a i ∧ a i ≤ 1
  nonneg : 0 ≤ δ
  forward : ∀ t, ‖projection Q (U (wave X t)) - wave Y (band a t)‖ ≤ δ * size t
  reverse : ∀ t, ‖projection P (U.symm (wave Y t)) - wave X (band a t)‖ ≤ δ * size t

theorem Sector.symm (h : Sector P Q U X Y a δ) : Sector Q P U.symm Y X a δ :=
  ⟨h.target,h.source,h.interval,h.nonneg,h.reverse,h.forward⟩

end FourierSchur.MainInstall.Hook

end
end

-- Main Install Cubic
section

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
    (walk P Q U).symm = walk Q P U.symm := by
  apply LinearIsometryEquiv.ext
  intro z
  simp only [walk,SmallAmplify.step,LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_symm,phase_self,
    negative,positive,map_sub,map_smul]
  module

theorem walk_action {x : Space n} (hx : projection P x = x) :
    projection Q (walk P Q U x) = (3:ℂ) • projection Q (U x) -
      (4:ℂ) • projection Q (U (projection P (U.symm (projection Q (U x))))) := by
  simp only [walk,SmallAmplify.step,LinearIsometryEquiv.trans_apply,negative,positive,
    map_sub,map_smul,LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.apply_symm_apply,
    hx,projection_fix]
  module

theorem polynomial (Y : ι → Space n) (a : ι → ℝ) (t : ι → ℂ) :
    wave Y (band (fun i => cubic (a i)) t) =
      (3:ℂ) • wave Y (band a t) - (4:ℂ) • wave Y (band a (band a (band a t))) := by
  simp only [wave,band,cubic,Finset.smul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  module

theorem Sector.compression (h : Sector P Q U X Y a δ) {v : Space n}
    {t : ι → ℂ} {r : ℝ} (he : ‖v-wave X t‖ ≤ r) :
    ‖projection Q (U v) - wave Y (band a t)‖ ≤ r + δ * size t := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (projection Q (U (wave X t))) _).trans
    (add_le_add ?_ (h.forward t))
  rw [← map_sub,← map_sub]
  exact (projection_norm _ _).trans ((U.norm_map _).trans_le he)

theorem Sector.triple (h : Sector P Q U X Y a δ) (t : ι → ℂ) :
    ‖projection Q (U (projection P (U.symm (projection Q (U (wave X t)))))) -
       wave Y (band a (band a (band a t)))‖ ≤ 3*δ*size t := by
  have h₂ := h.symm.compression (t:=band a t) (h.forward t)
  have h₃ := h.compression (t:=band a (band a t)) h₂
  have hn := band_norm h.interval t
  exact h₃.trans (by linarith only [mul_le_mul_of_nonneg_left hn h.nonneg,
    mul_le_mul_of_nonneg_left (band_norm h.interval (band a t)) h.nonneg])

theorem Sector.amplify (h : Sector P Q U X Y a δ) (t : ι → ℂ) :
    ‖projection Q (walk P Q U (wave X t)) -
      wave Y (band (fun i => cubic (a i)) t)‖ ≤ 15*δ*size t := by
  rw [walk_action (h.source t),polynomial,sub_sub_sub_comm,← smul_sub,← smul_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Complex.norm_ofNat,Complex.norm_ofNat]
  linarith only [h.forward t,h.triple t]

theorem Sector.round (h : Sector P Q U X Y (fun i => a i/2) δ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    Sector P Q (walk P Q U) X Y (fun i => boost (a i)) (15*δ) := by
  have eq : (fun i => boost (a i)) = fun i => cubic (a i/2) := by
    funext i
    unfold boost cubic
    ring
  refine ⟨h.source,h.target,fun i => stays (ha i).1 (ha i).2,
    mul_nonneg (by norm_num) h.nonneg,?_,?_⟩
  · rw [eq]
    exact h.amplify
  · rw [eq,walk_symm]
    exact h.symm.amplify

theorem program (A S D : Circuit n) (hS : run S = phase Q true) (hD : run D = phase P false) :
    run (SmallAmplify.program A S D 1) = walk P Q (run A) := by
  apply LinearIsometryEquiv.ext
  intro x
  rw [SmallAmplify.run_program,hS,hD]
  rfl

end FourierSchur.MainInstall.Hook

end
end

-- Main Install Geometry
section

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

theorem not_flip (s v : ℕ) : Site.leaf x y ∉ convertPair s v := by
  unfold convertPair
  split <;> simp

theorem lower_in_sites (h : Plan (L^5) m W d s v a)
    (hs : (L^5)^2 ≤ 4*s) (hm : Site.leaf x y ∈ sites L m d s v) :
    (L^5)^2 ≤ 4*x := by
  induction h with
  | @leaf d s v hv ho hl hw hc =>
    rw [sites,if_pos hc,List.mem_singleton] at hm
    cases hm
    exact hs
  | @node d s v u p w a b hv ho hl hw hc hu hp hw' hf ht hb ih₁ ih₂ =>
    rw [sites,if_neg (not_le.mpr hc)] at hm
    dsimp only at hm
    rw [← hu,← hp,← hw'] at hm
    simp only [List.mem_append,not_flip,or_false,List.mem_singleton,reduceCtorEq] at hm
    exact hm.elim
      (ih₁ (hf.transposeUpper.1.trans (Nat.mul_le_mul_left _ (le_max_left _ _))))
      (ih₂ (hf.transposeLower.1.trans (Nat.mul_le_mul_left _ (le_max_left _ _))))

theorem lower (hL : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (h : Site.leaf s v ∈ program L m W) : (L^5)^2 ≤ 4*s := by
  unfold program at h
  split at h
  · simp at h
  next hl =>
    have hb : 16 ≤ L^5 := (by decide : 16 ≤ 4^5).trans (Nat.pow_le_pow_left hL _)
    obtain ⟨a,plan⟩ := Encoding.plan_exists hb hw hw' le_rfl le_rfl
      (Encoding.logarithmic_depth (by omega) hw' hm)
    simp only [List.mem_append,List.mem_singleton,reduceCtorEq,or_false] at h
    exact lower_in_sites plan
      ((Nat.pow_le_pow_right (show 0 < L^5 by omega) (by decide : 2 ≤ 4)).trans
        ((lt_of_not_ge hl).le.trans (Nat.le_mul_of_pos_left _ (by decide)))) h

theorem ranges (hL : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (h : Site.leaf s v ∈ program L m W) :
    2 ≤ s ∧ 1 ≤ v ∧ v ≤ s ∧ min m (s*v) = s*v ∧ s*v ≤ (L^5)^4 ∧
      RowHalvingScale.Input L (s*v) (s*v) (s*v) := by
  obtain ⟨hv,_,ho,hb,ha⟩ := (RecursionNode.schedule hL hw hw' hm).1 _ h
  have h₁ := lower hL hw hw' hm h
  have hi : s ≤ s*v := Nat.le_mul_of_pos_right _ hv
  have h₂ : RowHalvingScale.Input L (s*v) s v := ⟨by omega,h₁,by omega,hi,le_rfl⟩
  have hs := (RowHalvingScale.data h₂).2.2.1
  refine ⟨hs,hv,ho,min_eq_right ha,?_,by omega,h₁.trans (Nat.mul_le_mul_left _ hi),
    by omega,le_rfl,Nat.le_mul_of_pos_right _ (by omega)⟩
  exact (Nat.mul_le_mul hb (ho.trans hb)).trans_eq (by ring)

end FourierSchur.MainInstall.Leaves

end
end

-- Main Bundle Count Select
section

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

theorem Generated.reindex (h : Generated A) (hg : Fast g) : Generated (fun i => A (g i)) :=
  uniform_reindex h hg

theorem Generated.reverse (h : Generated A) :
    Generated (fun i => ⟨(A i).1,dagger (A i).2⟩) :=
  TMAdjoint.uniform_dagger h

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
    Fast (fun i => (choose f A B i).1) := by
  have e : (fun i => (choose f A B i).1) = fun i => if f i then (A i).1 else (B i).1 := by
    funext i
    unfold choose
    split <;> rfl
  rw [e]
  exact hf.branch ha hb

theorem generated (hf : Fast f) (ha : Generated A) (hb : Generated B) :
    Generated (choose f A B) := by
  let a := fun i => if f i then i else 0
  let b := fun i => if f i then 0 else i
  have h₁ : Fast a := hf.branch fast_id (fast_const 0)
  have h₂ : Fast b := hf.branch (fast_const 0) fast_id
  obtain ⟨y,hy,dy⟩ := key (E:=choose f A B) ha h₁ (fun i => by
    by_cases ht : f i = true <;> simp [a,choose,ht])
  obtain ⟨z,hz,dz⟩ := key (E:=choose f A B) hb h₂ (fun i => by
    by_cases ht : f i = true <;> simp [b,choose,ht])
  have hu := EffectiveLibraryInteger.tuple (f:=y) (g:=z) hy hz
  have hx := hf.apply (u:=Prod.fst) (binary_k (fun i => (choose f A B i).2))
  have hs := EffectiveLibraryInteger.tuple (f:=fun t : ℕ × ℕ => f t.1)
    (g:=fun t => (y t,z t)) hx hu
  have h := fast_id (α:=Bool × Tape × Tape)
  have ho := (h.fst.branch h.snd.fst h.snd.snd).apply
    (u:=fun t : ℕ × ℕ => (f t.1,y t,z t)) hs
  apply (uniform_iff parameters (fun i => (choose f A B i).2)).mpr
  refine ⟨fun t => if f t.1 then y t else z t,ho,?_⟩
  intro t
  let good (u : Program) (s : Tape) := describes (fun _ : ℕ => u.2) t s
  change good (choose f A B t.1) (if f t.1 then y t else z t)
  by_cases ht : f t.1 = true
  · have hy : good (A (a t.1)) (y t) := dy t
    simpa only [choose,a,ht,if_true] using hy
  · have hz : good (B (b t.1)) (z t) := dz t
    simpa only [choose,b,if_neg ht] using hz

theorem empty : Generated (fun _ => ⟨0,[]⟩) := by
  let C : ℕ → Circuit 0 := fun _ => []
  refine (uniform_iff parameters C).mpr ⟨_,(TMPlaceCore.fast_unsigned.comp
    (fast_const (α:=ℕ) 0)).apply (u:=Prod.fst) (binary_k C),?_⟩
  intro t
  exact ⟨[],.nil,by simp; rfl⟩

end FourierSchur.MainCount.Select

end
end

-- Exterior Sparse Domain
section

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

theorem payloads_inj (p : ℕ) : Function.Injective (payloads (p:=p)) := by
  intro x y h
  refine Prod.ext (Subsingleton.elim _ _) ?_
  funext ⟨⟨⟨side,j⟩,i⟩,s⟩
  have he := congrFun (congrFun h side) j
  rw [Subsingleton.elim i 0,Subsingleton.elim s 0]
  unfold payloads at he
  generalize x.2 (((side,j),0),0) = u at he ⊢
  generalize y.2 (((side,j),0),0) = v at he ⊢
  cases u with
  | inl u =>
    cases v with
    | inl v => exact congrArg Sum.inl (Subsingleton.elim _ _)
    | inr v => exact (show (1 : RoutingRecord.Word 1) ≠ 0 by decide) he |>.elim
  | inr u =>
    cases v with
    | inl v => exact (show (0 : RoutingRecord.Word 1) ≠ 1 by decide) he |>.elim
    | inr v => exact congrArg Sum.inr (Subsingleton.elim _ _)

def Fits (m : ℕ) (z : Register (2^p) 1) :=
  ∀ side, (support (payloads z side)).card ≤ m

theorem vacant (p : ℕ) (σ : ExteriorPulse.Order (Bool × Fin (2^p)) 1) :
    payloads ((),ExteriorPulse.fill σ) = fun _ _ => 0 := rfl

theorem vacant_fits (m p : ℕ) (σ : ExteriorPulse.Order (Bool × Fin (2^p)) 1) :
    Fits m ((),ExteriorPulse.fill σ) := by
  intro side
  rw [vacant]
  simp [support]

abbrev Archive (p m : ℕ) := {z : Register (2^p) 1 // Fits m z}

def Supported (m : ℕ) (x : ExteriorHaar.W k l (2^p) 1) :=
  ∀ z, ¬ Fits m z → x z = 0

theorem view_supported (m : ℕ) (x : HaarLoops.States k l (2^p) 1) :
    Supported (p:=p) m (ExteriorHaar.initial x) := by
  intro z hz
  have hh (σ : ExteriorPulse.Order (Bool × Fin (2^p)) 1) :
      ((),ExteriorPulse.fill σ) ≠ z := fun e => hz (e ▸ vacant_fits m p σ)
  change ExteriorPulse.vacuum (Bool × Fin (2^p)) 1 () z • x = 0
  simp [ExteriorPulse.vacuum,Finsupp.finsetSum_apply,Fock.basis,Finsupp.single_apply,hh]

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Vacuum
section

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
    vacuum (Bool × Fin (2^p)) 1 () = Fock.basis (ground p) := by
  let Γ := Bool × Fin (2^p)
  letI : Unique (Order Γ 1) :=
    ⟨⟨fun _ => 1⟩,fun σ => funext fun _ => Equiv.ext fun i => Subsingleton.elim (α:=Fin 1) _ _⟩
  change vacuum Γ 1 () = _
  rw [vacuum,Fintype.sum_unique]
  have he : (default : Order Γ 1) = fun _ => 1 := rfl
  have hc : Fintype.card (Order Γ 1) = 1 := Fintype.card_unique
  rw [he,weight,hc]
  simp [sgn,ground]
  rfl

theorem initial_at (x : States k l (2^p) 1) (z : Register (2^p) 1) :
    initial x z = if ground p = z then x else 0 := by
  change vacuum (Bool × Fin (2^p)) 1 () z • x = _
  rw [sole,Fock.basis,Finsupp.single_apply]
  split <;> simp

theorem initial_archive (x : States k l (2^p) 1) (z : Archive p m) :
    initial x z.val = if groundRow p m = z then x else 0 := by
  rw [initial_at]
  by_cases hz : groundRow p m = z
  · subst z
    rw [if_pos (show ground p = (groundRow p m).val from rfl),if_pos (rfl : groundRow p m = _)]
  rw [if_neg (show ground p ≠ z.val from fun h => hz (Subtype.ext h)),if_neg hz]

end FourierSchur.ExteriorJoin.Indexed

end
end
