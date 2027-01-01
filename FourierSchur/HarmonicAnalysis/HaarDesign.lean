import FourierSchur.HarmonicAnalysis.Oscillator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import FourierSchur.Interactions.CollectiveOperators
import FourierSchur.Foundations.Encodings
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Matrix.Basic
import FourierSchur.HarmonicAnalysis.FockUnitaryFlow
import FourierSchur.Foundations.RegisterBlocks
import Mathlib.Data.Finset.Sort

-- Haar Design
section

/-! # Replacing the Haar integral by the entrywise design of Lemma 7.3. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Haar

open Finset MeasureTheory
open scoped Matrix.Norms.L2Operator
attribute [local instance] compact_group groupMeasurable groupBorel probability left_invariant
variable {s b t : ℕ} {δ : ℝ} {E : Type*}

structure Design (s : ℕ) where
  n : ℕ
  p : Fin n → ℝ
  U : Fin n → Group s
  nonneg : ∀ j, 0 ≤ p j
  total : ∑ j, p j = 1

def balanced (i k x y : Word b s) (U : Group s) : ℂ :=
  ∏ a, U.val (i a) (x a) * star (U.val (k a) (y a))

theorem balanced_eq (i k x y : Word b s) (U : Group s) :
    balanced i k x y U = power U.val i x * power (star U.val) y k := by
  simp only [balanced,prod_mul_distrib,power,Matrix.star_apply]

theorem balanced_continuous (i k x y : Word b s) : Continuous (balanced i k x y) := by
  simp_rw [show balanced i k x y = fun U => power U.val i x * power (star U.val) y k from
    funext (balanced_eq i k x y)]
  exact ((continuous_power _ _).comp continuous_subtype_val).mul
    ((continuous_power _ _).comp continuous_subtype_val.star)

variable [NeZero s]

/-- Exactly the balanced-entry test, allowing repeated indices. -/
def Design.Good (D : Design s) (t : ℕ) (δ : ℝ) : Prop :=
  ∀ (b : ℕ), b ≤ t → ∀ i k x y : Word b s,
    ‖(∑ j, (D.p j : ℂ) * balanced i k x y (D.U j)) -
      (∫ U, balanced i k x y U ∂measure s)‖ ≤ δ

variable [NormedRing E] [NormedAlgebra ℂ E]

def Design.moment (D : Design s) (T : Factors b s E) (i k : Word b s) : E :=
  ∑ j, (D.p j : ℂ) • ordered (fun a => conjugateBlock (D.U j) (T a) (i a) (k a))

omit [NeZero s] in
theorem expand_rotated (T : Factors b s E) (i k : Word b s) (U : Group s) :
    ordered (fun j => conjugateBlock U (T j) (i j) (k j)) =
      ∑ z : Word b s × Word b s, balanced i k z.1 z.2 U • kernelOf T z.1 z.2 := by
  rw [← rotate_kernel, Fintype.sum_prod_type]
  simp only [balanced_eq,rotate,left,right,smul_sum,mul_smul]

omit [NeZero s] in
theorem Design.expand (D : Design s) (T : Factors b s E) (i k : Word b s) :
    D.moment T i k = ∑ z : Word b s × Word b s,
      (∑ j, (D.p j : ℂ) * balanced i k z.1 z.2 (D.U j)) • kernelOf T z.1 z.2 := by
  unfold Design.moment
  simp_rw [expand_rotated,smul_sum,sum_smul,mul_smul]
  exact sum_comm

variable [CompleteSpace E]

theorem expand_haar (T : Factors b s E) (i k : Word b s) :
    moment T i k = ∑ z : Word b s × Word b s,
      (∫ U, balanced i k z.1 z.2 U ∂measure s) • kernelOf T z.1 z.2 := by
  unfold moment
  simp_rw [expand_rotated]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun _ _ => integral_smul_const _ _
  · intro z _
    exact ((balanced_continuous _ _ _ _).smul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- The full coefficient mass is bounded using the number s^(2b) of
pairs of alphabet assignments and a bound on the original entry products. -/
theorem Design.error {D : Design s} (hD : D.Good t δ) (hbt : b ≤ t)
    (T : Factors b s E) {K : ℝ} (hT : ∀ x y, ‖kernelOf T x y‖ ≤ K)
    (hδ : 0 ≤ δ) (i k : Word b s) :
    ‖D.moment T i k - Haar.moment T i k‖ ≤
      (s:ℝ)^(2*b) * (δ*K) := by
  rw [D.expand,expand_haar,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have h : (s:ℝ)^(2*b) * (δ*K) =
      ∑ _ : Word b s × Word b s, δ*K := by
    simp [Word,Fintype.card_fun,two_mul,pow_add]
  rw [h]
  apply sum_le_sum
  intro z _
  rw [← sub_smul,norm_smul]
  exact mul_le_mul (hD _ hbt i k z.1 z.2) (hT _ _) (norm_nonneg _) hδ

end FourierSchur.Haar

end
end

-- Haar Estimate
section

/-!
# Extracting norm estimates for operator-valued Haar coefficients
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Haar

open Finset MeasureTheory
open scoped Matrix.Norms.L2Operator
attribute [local instance] compact_group groupMeasurable groupBorel probability left_invariant

variable {b s a : ℕ}

section Bound
variable [NeZero s] {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]

/-- The Haar integral is an average, including for noncommuting coefficients. -/
theorem coefficient_bound (T : Factors b s E) (e : Fin b × Fin a ↪ Fin s)
    (π : Perm b) (v : E) {B : ℝ}
    (h : (∫ U, cycleSum T e π U ∂measure s) = (a^b) • v)
    (hB : ∀ U, ‖cycleSum T e π U‖ ≤ B) :
    (a:ℝ)^b * ‖v‖ ≤ B := by
  have ht := norm_integral_le_of_norm_le_const (μ := measure s)
    (f := cycleSum T e π) (Filter.Eventually.of_forall hB)
  rw [h, ← Nat.cast_smul_eq_nsmul ℂ, norm_smul] at ht
  simpa [measureReal_def] using ht

/-- Normalization by a^b and restoring the r^{-b} from T = S/r.
The input is a pointwise cycle-sum estimate on the unscaled S. -/
theorem scaled_coefficients (S : Factors b s E)
    (hb : 0 < b) (hbs : b ≤ s) (length : Perm b → ℕ)
    (hlen : ∀ π, length π ≤ b) {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hcyc : ∀ π U, ‖cycleSum S (testSets b s) π U‖ ≤
      C * (s:ℝ)^b * r^(b - length π)) :
    ∃ c : Perm b → E,
      (∀ i k, moment S i k = Moments.permutationExpansion c i k) ∧
      ∀ π, (‖c π‖ / r^b) * r^(length π) ≤ C * (2 * b : ℝ)^b := by
  obtain ⟨c, hm, hc⟩ := haar_moment S hbs
  refine ⟨c, hm, fun π => ?_⟩
  obtain ⟨hapos, hsize⟩ := test_size hb hbs
  have hbound := coefficient_bound S _ π _ (hc π) (hcyc π)
  have ha : 0 < ((s/b:ℕ):ℝ) := Nat.cast_pos.mpr hapos
  apply Moments.normalize_cycle (a := (s/b:ℕ)) (s := (s:ℝ)) (hlen π) ha hr
    (by positivity) hC (by exact_mod_cast hsize)
  rw [mul_pow]
  convert hbound using 1
  field_simp

end Bound

end FourierSchur.Haar

end
end

-- Haar Leibniz
section

/-! # Removing a single quadrature from a differentiated ordered string -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse
open Haar Collective Finset
variable {I R : Type*} [Ring R] [Algebra ℂ R]

def derive (H X : R) := Complex.I • bracket H X

theorem derive_mul (H A B : R) :
    derive H (A*B) = derive H A * B + A * derive H B := by
  simp only [derive,smul_mul_assoc,mul_smul_comm,← smul_add]
  congr 1
  unfold bracket
  noncomm_ring

theorem derive_term (H : R) (Q : I → R)
    (h : ∀ i j, Commute (derive H (Q i)) (Q j)) (d : ℕ) (a : Fin (d+1) → I) :
    derive H (ordered (fun i => Q (a i))) = ∑ i, derive H (Q (a i)) *
      ordered (fun j => Q (a (i.succAbove j))) := by
  induction d with
  | zero => simp [ordered]
  | succ d ih =>
    rw [ordered_cons,derive_mul,Fin.sum_univ_succ,ih (fun j => a j.succ),mul_sum]
    simp only [Fin.zero_succAbove]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [ordered_cons (b:=d) (fun j => Q (a (i.succ.succAbove j)))]
    simp only [Fin.succ_succAbove_succ,Fin.succ_succAbove_zero,← mul_assoc,(h _ _).eq]

end FourierSchur.HaarPulse

end
end

-- Haar Rotation
section

/-! # Transport the collective norm estimates to all Haar rotations. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Haar
open FourierSchur.HaarTrace Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {s : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def mix (U : Mat s) (v : Fin s → H) (i : Fin s) : H := ∑ j, U i j • v j

def pairing (v w : Fin s → H) : ℂ := ∑ i, inner ℂ (v i) (w i)

theorem mix_mul (A B : Mat s) (v : Fin s → H) :
    mix A (mix B v) = mix (A*B) v := by
  funext i
  simp only [mix,Matrix.mul_apply,smul_sum,sum_smul,mul_smul]
  exact sum_comm

theorem mix_one (v : Fin s → H) : mix 1 v = v := by
  funext i
  simp [mix,Matrix.one_apply,ite_smul]

theorem mix_adjoint (A : Mat s) (v w : Fin s → H) :
    pairing (mix A v) w = pairing v (mix (star A) w) := by
  simp only [pairing,mix,sum_inner,inner_sum,inner_smul_left,inner_smul_right,Matrix.star_apply]
  exact sum_comm

theorem pairing_energy (v : Fin s → H) : (pairing v v).re = energy v := by
  rw [pairing,Complex.re_sum]
  exact sum_congr rfl fun i _ => (norm_sq_eq_re_inner (𝕜 := ℂ) (v i)).symm

theorem mix_energy (U : Mat s) (hu : U ∈ unitary (Mat s)) (v : Fin s → H) :
    energy (mix U v) = energy v := by
  rw [← pairing_energy, mix_adjoint, mix_mul, hu.1, mix_one, pairing_energy]

def rotated (U : Group s) (A : Matrix (Fin s) (Fin s) (Op H)) :=
  Matrix.of (conjugateBlock U A)

theorem rotate_run (U : Group s) (A : Matrix (Fin s) (Fin s) (Op H)) (v : Fin s → H) :
    run (rotated U A) v = mix U.val (run A (mix (star U.val) v)) := by
  funext i
  simp only [rotated,conjugateBlock,Matrix.of_apply,run,mix,Matrix.star_apply,
    _root_.sum_apply, _root_.smul_apply, map_sum, map_smul, smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem rotate_bound (U : Group s) {A : Matrix (Fin s) (Fin s) (Op H)} {K : ℝ}
    (h : BlockBound A K) : BlockBound (rotated U A) K := by
  intro v
  rw [rotate_run,mix_energy _ U.property]
  apply (h _).trans
  rw [mix_energy _ (show star U.val ∈ unitary (Mat s) by
    exact (star U).property)]

theorem rotate_end (U : Group s) {A : Matrix (Fin s) (Fin s) (Op H)} {R : ℝ}
    (h : EndBound A R) : EndBound (rotated U A) R := by
  intro v
  let W := U.val.map star
  have hw : W ∈ unitary (Mat s) := Matrix.map_star_mem_unitaryGroup_iff.mpr U.property
  let f := fun x => mix W (fun y => A x y v)
  have he (j : Fin s) : (fun i => rotated U A i j v) = mix U.val (fun x => f x j) := by
    funext i
    simp only [rotated, Matrix.of_apply, conjugateBlock, _root_.sum_apply,
      _root_.smul_apply,mix,f,W,Matrix.map_apply]
  rw [sum_comm]
  apply le_trans _ (h v)
  apply le_of_eq
  calc
    _ = ∑ j, energy (fun i => rotated U A i j v) := rfl
    _ = ∑ j, energy (fun x => f x j) := by simp_rw [he,mix_energy _ U.property]
    _ = ∑ x, energy (f x) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      exact mix_energy _ hw (fun y => A x y v)

variable [CompleteSpace H]

theorem rotate_star (U : Group s) (A : Matrix (Fin s) (Fin s) (Op H)) :
    (rotated U A)ᴴ = rotated U (Aᴴ) := by
  apply Matrix.ext
  intro i j
  simp only [rotated,Matrix.conjTranspose_apply,Matrix.of_apply,conjugateBlock,
    star_sum,star_smul,star_star,smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  exact smul_comm _ _ _

end FourierSchur.Haar

end
end

-- Haar CCR
section

/-! # The entrywise canonical relations underlying (H.3) -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarQuadrature
open Fock FockFields Collective Oscillator
variable {X M : Type*} [DecidableEq M]

theorem split_entry (r : ℕ) (q b : Bool) (m : M) :
    entry (X:=X) r q b m = lower r q b m + star (lower r q (!b) m) := by
  have h : star (phase (!b)) = phase b := by cases b <;> simp [phase]
  simp only [entry,lower,split_Q,low,star_add,star_smul,h,normFactor_real,star_star,smul_add]
  abel

theorem star_entry (r : ℕ) (q b : Bool) (m : M) :
    star (entry (X:=X) r q (!b) m) = entry r q b m := by
  cases b <;> simp [actual]

def orientation (q : Bool) := if q then -Complex.I else Complex.I

theorem difference (r : ℕ) (q t : Bool) :
    factor r q t - star (factor r q t) =
      if q = t then 0 else orientation q * (r:ℂ)⁻¹ := by
  have h : normFactor 1 * normFactor 1 = 2⁻¹ := by simpa using normFactor_sq 1
  cases q <;> cases t <;>
    simp [factor,amplitude,normFactor_real,orientation,star_mul]
  all_goals ring_nf <;> simp only [sq,h] <;> ring

theorem canonical (r : ℕ) (q t b c : Bool) (m n : M) :
    bracket (entry (X:=X) r q b m) (entry r t c n) =
      (if m = n ∧ b ≠ c ∧ q ≠ t then orientation q * (r:ℂ)⁻¹ else 0) •
        (1 : Op (States X M)) := by
  have h := congrArg star (contraction (X:=X) r q t (!b) (!c) m n)
  have he : bracket (star (lower (X:=X) r q (!b) m)) (entry r t c n) =
      -(if m = n ∧ b ≠ c then star (factor r q t) else 0) • (1 : Op (States X M)) := by
    simp only [bracket,star_sub,star_mul,star_entry,star_smul,star_one,apply_ite star,
      star_zero,show ((!b) ≠ !c) ↔ b ≠ c by cases b <;> cases c <;> decide] at h
    rw [bracket,neg_smul,← h,neg_sub]
  rw [split_entry r q b m,br_sum,contraction,he,← add_smul,← sub_eq_add_neg]
  by_cases hm : m = n ∧ b ≠ c
  · rw [if_pos hm,if_pos hm,difference]
    by_cases ht : q = t <;> simp [ht,hm.1,hm.2]
  · simp [hm,← and_assoc]

end FourierSchur.HaarQuadrature

end
end

-- Haar Vacuum
section

/-! # The full vacuum pairing estimate for an ordered list of (7.3) entries. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarQuadrature
open FourierSchur.Fock FourierSchur.Oscillator FourierSchur.FockFields FourierSchur.HaarWick
open Finset
variable {X M V : Type*} [DecidableEq M] [Fintype M] (p : X → Prop) [DecidablePred p]

def rule (r : ℕ) (q b : V → Bool) (m : V → M) : Rule V (Op (States X M)) where
  bra := vacuum (M × Bool) p
  ket := vacuum (M × Bool) p
  field i := entry r (q i) (b i) (m i)
  lower i := lower r (q i) (b i) (m i)
  cov i j := if m i = m j ∧ b i ≠ b j then factor r (q i) (q j) else 0
  init i := bra _ _ _ _ _
  last i := ket _ _ _ _ _
  move i j := by
    have he := contraction (X:=X) r (q i) (q j) (b i) (b j) (m i) (m j)
    unfold Collective.bracket at he
    exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

variable {b r : ℕ}

def ordered (r : ℕ) (q t : Fin b → Bool) (m : Fin b → M) : Op (States X M) :=
  (List.ofFn fun i => entry r (q i) (t i) (m i)).prod

/-- Neither the choice of permutation nor its coefficient depends on
the mode labels. This is essential before summing over the endpoints. -/
theorem vacuum_moment (hr : 0 < r) (q t : Fin b → Bool) :
    ∃ n, n ≤ b.factorial ∧ ∃ ν : Fin n → Equiv.Perm (Fin b), ∃ c : Fin n → ℂ,
      (∀ a i, ν a i ≠ i ∧ ν a (ν a i) = i) ∧
      (∀ a, ‖c a‖ * (r:ℝ)^(HaarOrder.distance (ν a)) ≤ 1) ∧
      ∀ m : Fin b → M,
        vacuum (M × Bool) p * ordered r q t m * vacuum (M × Bool) p =
        (∑ a, if ∀ i, m i = m (ν a i) ∧ t i ≠ t (ν a i) then c a else 0) •
          vacuum (M × Bool) p := by
  obtain ⟨n,hn,P,hp,hw⟩ := expansion (E := Op (States X M)) (List.finRange b)
  let f := fun i j => factor r (q i) (q j)
  refine ⟨n, by simpa using hn,fun a => perm (P a),fun a => weight f (P a),?_,?_,?_⟩
  · intro a i
    apply moved (P a) ((hp a).nodup_iff.mpr (List.nodup_finRange b))
    exact (hp a).mem_iff.mpr (List.mem_finRange i)
  · intro a
    exact HaarWick.distance_bound (by exact_mod_cast hr : 1 ≤ (r:ℝ))
      (f:=f) (fun _ _ => factor_le _ _ _) _
  · intro m
    have h := hw (rule p r q t m)
    have he (a : Fin n) : weight (rule p r q t m).cov (P a) =
        if ∀ i, m i = m (perm (P a) i) ∧ t i ≠ t (perm (P a) i) then weight f (P a)
        else 0 := by
      simpa only [List.mem_finRange,true_implies] using!
        endpoint_weight (fun i j => m i = m j ∧ t i ≠ t j)
          (fun _ _ h => ⟨h.1.symm,h.2.symm⟩) f (hp a) (List.nodup_finRange b)
    simp_rw [he] at h
    simpa only [Rule.value,Rule.suffix,rule,ordered,List.ofFn_eq_map,
      ← mul_assoc,vacuum_squared] using h

variable {G P : Type*} [Fintype G] [Fintype P] [DecidableEq G] [DecidableEq P]

/-- The physical mode for the original or adjoint entry. -/
def mode (a t : Bool) (g : G) (x y : P) : Bool × G × (P × P) :=
  (a,g,if t then (y,x) else (x,y))

omit [Fintype G] [Fintype P] [DecidableEq G] [DecidableEq P] in
theorem reverse_match (a a' t t' : Bool) (g g' : G) (x y x' y' : P) :
    (mode a t g x y = mode a' t' g' x' y' ∧ t ≠ t') ↔
    (a = a' ∧ g = g' ∧ t ≠ t' ∧ x = y' ∧ y = x') := by
  cases t <;> cases t' <;> simp [mode,and_comm]

omit [Fintype G] [Fintype P] [DecidableEq G] [DecidableEq P] in
theorem physical_match (ν : Equiv.Perm (Fin b)) (hν : ∀ i, ν (ν i) = i)
    (a t : Fin b → Bool) (g : Fin b → G) (x y : Fin b → P) :
    (∀ i, mode (a i) (t i) (g i) (x i) (y i) =
        mode (a (ν i)) (t (ν i)) (g (ν i)) (x (ν i)) (y (ν i)) ∧ t i ≠ t (ν i)) ↔
    (∀ i, a i = a (ν i) ∧ g i = g (ν i) ∧ t i ≠ t (ν i) ∧ x i = y (ν i)) := by
  simp_rw [reverse_match]
  constructor
  · exact fun h i => ⟨(h i).1,(h i).2.1,(h i).2.2.1,(h i).2.2.2.1⟩
  · intro h i
    have hy := (h (ν i)).2.2.2.symm
    rw [hν] at hy
    exact ⟨(h i).1,(h i).2.1,(h i).2.2.1,(h i).2.2.2,hy⟩

/-- The two independent arrays, group indices, and directed endpoints.
Each matched pair forces equal groups and opposite orientations. -/
theorem vacuum_matching (hr : 0 < r) (q t a : Fin b → Bool) :
    ∃ n, n ≤ b.factorial ∧ ∃ ν : Fin n → Equiv.Perm (Fin b), ∃ c : Fin n → ℂ,
      (∀ z i, ν z i ≠ i ∧ ν z (ν z i) = i) ∧
      (∀ z, ‖c z‖ * (r:ℝ)^(HaarOrder.distance (ν z)) ≤ 1) ∧
      ∀ (g : Fin b → G) (x y : Fin b → P),
        let Ω := vacuum ((Bool × G × (P × P)) × Bool) p
        Ω * ordered r q t (fun i => mode (a i) (t i) (g i) (x i) (y i)) * Ω =
          (∑ z, if ∀ i, a i = a (ν z i) ∧ g i = g (ν z i) ∧ t i ≠ t (ν z i) ∧
            x i = y (ν z i) then c z else 0) • Ω := by
  obtain ⟨n,hn,ν,c,hν,hc,h⟩ := vacuum_moment (M:=Bool × G × (P × P)) p hr q t
  refine ⟨n,hn,ν,c,hν,hc,fun g x y => ?_⟩
  dsimp only
  rw [h]
  apply congrArg (fun z : ℂ => z • _)
  apply sum_congr rfl
  intro z _
  simp only [physical_match (ν z) (fun i => (hν z i).2) a t g x y]

end FourierSchur.HaarQuadrature

end
end

-- Haar Shift
section

/-! # The two-set unitary and conjugate letter actions of (7.6) -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Haar
open Finset Matrix
open scoped Classical ComplexConjugate
variable {s : ℕ}

def bar (U : Mat s) : Mat s := Matrix.of fun i j => star (U i j)

theorem bar_eq (U : Mat s) (i j : Fin s) : bar U i j = star (U i j) := by rfl

theorem bar_unitary (U : Group s) : bar U.val ∈ unitary (Mat s) := by
  change (bar U.val)ᴴ * bar U.val = 1 ∧ bar U.val * (bar U.val)ᴴ = 1
  constructor
  · have h : U.valᴴ * U.val = 1 := U.property.1
    apply Matrix.ext
    intro i j
    have he := congrArg (fun X : Mat s => star (X i j)) h
    simpa [mul_apply,conjTranspose_apply,star_sum,star_mul,bar_eq,one_apply,mul_comm] using he
  · have h : U.val * U.valᴴ = 1 := U.property.2
    apply Matrix.ext
    intro i j
    have he := congrArg (fun X : Mat s => star (X i j)) h
    simpa [mul_apply,conjTranspose_apply,star_sum,star_mul,bar_eq,one_apply,mul_comm] using he

def onSets (U : Mat s) : Mat (2*s) :=
  Matrix.of fun x y => if (finProdFinEquiv.symm x : Fin 2 × Fin s).1 =
      (finProdFinEquiv.symm y : Fin 2 × Fin s).1 then
    U (finProdFinEquiv.symm x : Fin 2 × Fin s).2 (finProdFinEquiv.symm y : Fin 2 × Fin s).2 else 0

theorem onSets_eq (U : Mat s) (a b : Fin 2) (i j : Fin s) :
    onSets U (finProdFinEquiv (a,i)) (finProdFinEquiv (b,j)) =
      if a = b then U i j else 0 := by simp only [onSets,Matrix.of_apply,Equiv.symm_apply_apply]

theorem onSets_one : onSets (1 : Mat s) = 1 := by
  apply Matrix.ext
  intro x y
  obtain ⟨⟨a,i⟩,rfl⟩ := (finProdFinEquiv (m:=2) (n:=s)).surjective x
  obtain ⟨⟨b,j⟩,rfl⟩ := (finProdFinEquiv (m:=2) (n:=s)).surjective y
  by_cases h : a = b <;> simp [onSets_eq,one_apply,h]

theorem onSets_mul (U T : Mat s) : onSets (U*T) = onSets U * onSets T := by
  apply Matrix.ext
  intro x y
  obtain ⟨⟨a,i⟩,rfl⟩ := (finProdFinEquiv (m:=2) (n:=s)).surjective x
  obtain ⟨⟨b,j⟩,rfl⟩ := (finProdFinEquiv (m:=2) (n:=s)).surjective y
  rw [Matrix.mul_apply,← Equiv.sum_comp (finProdFinEquiv (m:=2) (n:=s)),Fintype.sum_prod_type]
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · by_cases h : a=b <;> simp [onSets_eq,h,Matrix.mul_apply]
  · intro c _ h; simp [onSets_eq,Ne.symm h]

theorem onSets_star (U : Mat s) : onSets Uᴴ = (onSets U)ᴴ := by
  apply Matrix.ext
  intro x y
  obtain ⟨⟨a,i⟩,rfl⟩ := (finProdFinEquiv (m:=2) (n:=s)).surjective x
  obtain ⟨⟨b,j⟩,rfl⟩ := (finProdFinEquiv (m:=2) (n:=s)).surjective y
  by_cases h : a = b <;> simp [onSets_eq,h,eq_comm]

theorem onSets_unitary {U : Mat s} (h : U ∈ unitary (Mat s)) :
    onSets U ∈ unitary (Mat (2*s)) := by
  change Uᴴ * U = 1 ∧ U * Uᴴ = 1 at h
  change (onSets U)ᴴ * onSets U = 1 ∧ onSets U * (onSets U)ᴴ = 1
  rw [← onSets_star,← onSets_mul,← onSets_mul,h.1,h.2,onSets_one]
  exact ⟨rfl,rfl⟩

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

theorem onSets_expansion (U : Mat s) (a b : Fin 2) (i j : Fin s)
    (f : Fin (2*s) → Fin (2*s) → H) :
    (∑ x, ∑ y, ((onSets U)ᴴ x (finProdFinEquiv (a,i)) *
        onSets U (finProdFinEquiv (b,j)) y) • f x y) =
    ∑ x, ∑ y, (star (U i x) * U j y) • f (finProdFinEquiv (a,x)) (finProdFinEquiv (b,y)) := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m:=2) (n:=s)),Fintype.sum_prod_type,
    sum_eq_single_of_mem a (mem_univ _)]
  · apply sum_congr rfl
    intro x _
    rw [← Equiv.sum_comp (finProdFinEquiv (m:=2) (n:=s)),Fintype.sum_prod_type,
      sum_eq_single_of_mem b (mem_univ _)]
    · simp [onSets_eq]
    · intro c _ h; simp [onSets_eq,Ne.symm h]
  · intro c _ h; simp [onSets_eq,Ne.symm h]

end FourierSchur.Haar

end
end

-- Haar Words
section

/-! # The two choices of data matrix in §7.1. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Haar

open FourierSchur.Collective
variable {s : ℕ} {W D I E : Type*} [Ring E]

def oriented (b : Bool) (A : I → I → E) : I → I → E :=
  if b then dual A else A

def letters (ι : D × Fin s ↪ I) (b : W → Bool) (A : W → I → I → E) : Data W D s E :=
  fun w a c i j => oriented (b w) (A w) (ι (c,j)) (ι (a,i))

theorem oriented_independent {A B : I → I → E} (h : Independent A B) (b c : Bool) :
    Independent (oriented b A) (oriented c B) := by
  intro i j k l
  cases b <;> cases c <;> simp [oriented, dual, commute_iff_eq, (h _ _ _ _).eq]

variable [DecidableEq I]

theorem oriented_law {A : I → I → E} (h : UnitsLaw A) (b : Bool) :
    UnitsLaw (oriented b A) := by
  cases b
  · exact h
  · exact dual_law h

theorem letters_law [DecidableEq W] [DecidableEq D] {R : Type*} [NormedRing R]
    (ι : D × Fin s ↪ I) (b : W → Bool) (A : W → I → I → R)
    (h : ∀ w, UnitsLaw (A w)) (hc : ∀ w v, w ≠ v → Independent (A w) (A v)) :
    DataLaw (letters ι b A) := by
  intro w v a d c e i j k l
  by_cases hw : w = v
  · subst v
    have ht := oriented_law (h w) (b w) (ι (d,j)) (ι (a,i)) (ι (e,l)) (ι (c,k))
    simp only [bracket, ι.injective.eq_iff, Prod.mk.injEq] at ht
    simp only [letters, true_and]
    rw [sub_eq_iff_eq_add.mp ht]
    abel
  · simpa [letters, hw, Ne.symm hw] using
      (oriented_independent (hc w v hw) (b w) (b v) (ι (d,j)) (ι (a,i)) (ι (e,l)) (ι (c,k))).eq

end FourierSchur.Haar

end
end

-- Haar Data
section

/-!
# Haar coefficient decay in Appendix H.2

For each data factor fix the word and the incoming and outgoing set
indices. All factors are conjugated by the same Haar unitary. Matrix
units for the two words commute across words. We use the transposed
matrix-unit relations and the three collective norm estimates.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Haar

open FourierSchur.HaarOrder FourierSchur.HaarTrace Finset
open scoped Matrix Matrix.Norms.L2Operator
attribute [local instance] compact_group groupMeasurable groupBorel probability left_invariant

variable {s b a : ℕ} {W D E : Type*}

def factor (S : Data W D s E) (w : Fin b → W) (l h : Fin b → D) : Factors b s E :=
  fun i => S (w i) (l i) (h i)

/-- The set index at the right endpoint travels with its matched vertex. -/
def edges (S : Data W D s E) (w : Fin b → W) (l h : Fin b → D)
    (e : Fin b × Fin a ↪ Fin s) (π : Perm b) : Blocks (Fin b) (Fin a) E :=
  fun i j x y => S (w i) (l i) (h (π j)) (e (i,x)) (e (j,y))

theorem cycle_edges [NormedRing E] [NormedAlgebra ℂ E] (U : Group s)
    (S : Data W D s E) (w : Fin b → W) (l h : Fin b → D)
    (e : Fin b × Fin a ↪ Fin s) (π : Perm b) :
    cycleSum (factor S w l h) e π U =
      tour (edges (rotateData U S) w l h e π) π⁻¹ (List.finRange b) := by
  simp only [cycleSum, ordered, List.ofFn_eq_map, testWord, factor, tour,
    product]
  apply sum_congr rfl
  intro z _
  congr 1
  apply List.map_congr_left
  intro j _
  change _ = conjugateBlock U (S (w j) (l j) (h (π (π.symm j))))
      (e (j,z j)) (e (π.symm j,z (π.symm j)))
  rw [Equiv.apply_symm_apply]

variable [DecidableEq W] [DecidableEq D]

theorem edge_exchange [NormedRing E] [NormedAlgebra ℂ E] {S : Data W D s E}
    (hs : DataLaw S) (w : Fin b → W) (l h : Fin b → D)
    (e : Fin b × Fin a ↪ Fin s) (π : Perm b) :
    Exchange (edges S w l h e π) (fun i j => w i = w j ∧ l i = h (π i)) := by
  intro p z i j _
  have he (u v : Fin b) : e (u,z u) = e (v,z v) ↔ u = v := by
    exact ⟨fun heq => congrArg Prod.fst (e.injective heq), fun heq => heq ▸ rfl⟩
  simp only [term, edges, splice, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [hs]
  have h₁ : ((w i = w j ∧ l i = h (π (p j))) ∧ e (i,z i) = e (p j,z (p j))) ↔
      ((w i = w j ∧ l i = h (π i)) ∧ p j = i) := by
    rw [he]
    by_cases hx : p j = i
    · simp [hx]
    · simp [hx,Ne.symm hx]
  have h₂ : ((w j = w i ∧ l j = h (π (p i))) ∧ e (j,z j) = e (p i,z (p i))) ↔
      ((w j = w i ∧ l j = h (π j)) ∧ p i = j) := by
    rw [he]
    by_cases hx : p i = j
    · simp [hx]
    · simp [hx,Ne.symm hx]
  simp only [h₁,h₂]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H]

/-- The three pointwise collective bounds on rotated blocks. The last
is the one-edge sum over a partial matching of the alphabet. -/
def Estimates (S : Data W D s (Op H)) (r : ℝ) : Prop :=
  ∀ (U : Group s) w l h,
    let R := Matrix.of (rotateData U S w l h)
    BlockBound R (3*s) ∧ BlockBound (Rᴴ) (3*s) ∧
    EndBound R (r*(3*s)^2) ∧ EndBound (Rᴴ) (r*(3*s)^2) ∧
    ∀ (m : ℕ) (i j : Fin m ↪ Fin s), ‖Matrix.trace (R.submatrix i j)‖ ≤ 3*s*r

def testEmbedding (e : Fin b × Fin a ↪ Fin s) (j : Fin b) : Fin a ↪ Fin s :=
  ⟨fun x => e (j,x), fun _ _ h => congrArg Prod.snd (e.injective h)⟩

omit [DecidableEq W] [DecidableEq D] [Nontrivial H] in
theorem edge_norm {S : Data W D s (Op H)} {r : ℝ} (hs : Estimates S r)
    (U : Group s) (w : Fin b → W) (l h : Fin b → D)
    (e : Fin b × Fin a ↪ Fin s) (π : Perm b) (i j : Fin b) :
    Segment r (3*s) (Matrix.of (edges (rotateData U S) w l h e π i j)) := by
  obtain ⟨hb,hd,he,hf,ht⟩ := hs U (w i) (l i) (h (π j))
  exact segment_compress (by positivity) hb hd he hf (testEmbedding e i) (testEmbedding e j)
    (ht a (testEmbedding e i) (testEmbedding e j))

theorem cycle_pointwise {S : Data W D s (Op H)} {r : ℝ} (hr : 1 ≤ r)
    (hS : DataLaw S) (hs : Estimates S r) (hb : 0 < b) (hbs : b ≤ s)
    (w : Fin b → W) (l h : Fin b → D) (π : Perm b) (U : Group s) :
    ‖cycleSum (factor S w l h) (testSets b s) π U‖ ≤
      (3*(1+2*(b:ℝ)^2))^b * (s:ℝ)^b * r^(b - distance π) := by
  have : NeZero (s/b) := ⟨(Nat.div_pos hbs hb).ne'⟩
  have ha : ((s/b:ℕ):ℝ) ≤ 3*s := by
    exact_mod_cast (show s/b ≤ 3*s by have := Nat.div_le_self s b; omega)
  rw [cycle_edges, ← distance_inv π]
  have hdim : 2 * (3 * (s:ℝ) / 2) = 3*s := by ring
  have hp := polynomial_bound (s := 3 * (s:ℝ) / 2)
    (edge_exchange (hS.rotate U) w l h (testSets b s) π) hr (by rw [hdim]; exact ha)
    (by rw [hdim]; exact edge_norm hs U w l h _ π) π⁻¹
  apply hp.trans_eq
  rw [← mul_pow, ← mul_pow (3 * (1 + _)) (s:ℝ)]
  congr 2
  ring

variable [NeZero s]

theorem coefficient_decay {S : Data W D s (Op H)} {r : ℝ} (hr : 1 ≤ r)
    (hS : DataLaw S) (hs : Estimates S r) (hb : 0 < b) (hbs : b ≤ s)
    (w : Fin b → W) (l h : Fin b → D) :
    ∃ c : Perm b → Op H,
      (∀ i k, moment (factor S w l h) i k = Moments.permutationExpansion c i k) ∧
      ∀ π, (‖c π‖ / r^b) * r^(distance π) ≤ (6*b*(1+2*(b:ℝ)^2))^b := by
  obtain ⟨c,hc,hd⟩ := scaled_coefficients (factor S w l h) hb hbs distance
    (fun π => by simpa using distance_bound π) (lt_of_lt_of_le zero_lt_one hr)
    (by positivity) (cycle_pointwise hr hS hs hb hbs w l h)
  refine ⟨c,hc,fun π => (hd π).trans_eq ?_⟩
  rw [← mul_pow]
  congr 1
  ring

omit [CompleteSpace H] [Nontrivial H] in
theorem moment_scaling (T : Factors b s (Op H)) (z : ℂ) (i k : Word b s) :
    moment (fun j x y => z • T j x y) i k = z^b • moment T i k := by
  have hk (a c : Word b s) : kernelOf (fun j x y => z • T j x y) a c =
      z^b • kernelOf T a c := by
    simpa only [kernelOf,prod_const,card_univ,Fintype.card_fin] using!
      ordered_smul (fun _ : Fin b => z) (fun j => T j (a j) (c j))
  rw [moment_eq_average,moment_eq_average]
  unfold average rotate left right
  rw [← MeasureTheory.integral_smul]
  apply congrArg (fun g => MeasureTheory.integral (measure s) g)
  funext U
  simp only [hk, smul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [smul_comm _ (z^b), smul_comm _ (z^b)]

/-- Data-factor conclusion of H.2, with exactly the scaled factors T = S/r.
The polynomial prefactor is explicit and independent of s,r. -/
theorem normalized_coefficients {S : Data W D s (Op H)} {r : ℝ} (hr : 1 ≤ r)
    (hS : DataLaw S) (hs : Estimates S r) (hb : 0 < b) (hbs : b ≤ s)
    (w : Fin b → W) (l h : Fin b → D) :
    ∃ c : Perm b → Op H,
      (∀ i k, moment (fun j x y => (r:ℂ)⁻¹ • S (w j) (l j) (h j) x y) i k =
        Moments.permutationExpansion c i k) ∧
      ∀ π, ‖c π‖ * r^(distance π) ≤ (6*b*(1+2*(b:ℝ)^2))^b := by
  obtain ⟨c,hc,hd⟩ := coefficient_decay hr hS hs hb hbs w l h
  refine ⟨fun π => ((r:ℂ)⁻¹)^b • c π, ?_, ?_⟩
  · intro i k
    apply (moment_scaling (factor S w l h) ((r:ℂ)⁻¹) i k).trans
    rw [hc]
    simp [Moments.permutationExpansion, smul_sum, smul_ite]
  · intro π
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
    rw [norm_smul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0,
      inv_pow,inv_mul_eq_div]
    exact hd π

end FourierSchur.Haar

end
end

-- Haar Pulse
section

/-! # Infinitesimal Heisenberg formulas at a pulse, H.3 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse
open Collective Finset HaarQuadrature
variable {I R : Type*} [DecidableEq I] [Fintype I] [Ring R] [Algebra ℂ R]
variable {A Z : I → I → R}

/-- Matrix of transposed collective entries scaled as in §7.1. -/
def T (r : ℕ) (A : I → I → R) (i j : I) := (r:ℂ)⁻¹ • A j i

/-- The pulse has been expressed in its moving basis. -/
theorem data (hA : UnitsLaw A) (hZ : Independent A Z) (r : ℕ) (i j : I) :
    bracket (J A Z) (T r A i j) = compose (T r A) Z i j - compose Z (T r A) i j := by
  have he (x y) : bracket (A x y * Z x y) (A j i) =
      bracket (A x y) (A j i) * Z x y := by
    have hc : bracket (Z x y) (A j i) = 0 := sub_eq_zero.mpr (hZ j i x y).eq.symm
    rw [bracket_mul_right,hc,mul_zero,add_zero]
  rw [T,br_scale,J]
  simp only [bracket_sum_left,he,hA _ _ _ _,sub_mul,ite_mul,zero_mul,sum_sub_distrib]
  rw [smul_sub,compose,compose]
  congr 1
  · simp [T,smul_sum]
  · rw [sum_comm]
    simp only [T,smul_sum,mul_smul_comm]
    apply sum_congr rfl
    intro x _
    simp [(hZ j x i x).eq]

theorem quadrature (r : ℕ) (i j : I) (X : R) (c : ℂ)
    (hA : ∀ x y, Commute (A x y) X)
    (hZ : ∀ x y, bracket (Z x y) X =
      if x = j ∧ y = i then (c * (r:ℂ)⁻¹) • (1:R) else 0) :
    bracket (J A Z) X = c • T r A i j := by
  simp only [J,bracket_sum_left,bracket_mul_right,hZ]
  have he (x y) : bracket (A x y) X = 0 := sub_eq_zero.mpr (hA x y).eq
  simp only [he,zero_mul,zero_add]
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp [T,mul_smul]
  · intro a _ h; simp [h]

omit [DecidableEq I] [Algebra ℂ R] in
theorem fixed (X : R) (hA : ∀ x y, Commute (A x y) X)
    (hZ : ∀ x y, Commute (Z x y) X) : bracket (J A Z) X = 0 := by
  have h : Commute (J A Z) X := by
    apply Commute.sum_left
    intro i _
    exact Commute.sum_left _ _ X fun j _ => (hA i j).mul_left (hZ i j)
  exact sub_eq_zero.mpr h.eq

end FourierSchur.HaarPulse

end
end

-- Haar Idle
section

/-! # Identity occurrences at arbitrary cuts in a numerical string

An identity has both endpoints but contributes no field to a vacuum
expectation. Its position delta is encoded by a fixed point of the same
Wick permutation. This permits pinching at either side of any numerical
factor, including inside a longer string.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarQuadrature
open FourierSchur.Fock FourierSchur.Oscillator FourierSchur.FockFields FourierSchur.HaarWick
open Finset
variable {X M V G P E : Type*} {b r : ℕ} [DecidableEq M] [Fintype M]
  [Fintype G] [Fintype P] [DecidableEq G] [DecidableEq P] (p : X → Prop) [DecidablePred p]

omit [Fintype P] in
theorem skip_product [MonoidWithZero E] (f : V → E) (idle : V → Bool)
    (x y : V → P) (L : List V) :
    (L.map (fun i => if idle i then if x i = y i then 1 else 0 else f i)).prod =
    if ∀ i ∈ L, idle i = true → x i = y i then
      ((L.filter (fun i => !(idle i))).map f).prod else 0 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    cases h : idle i <;> by_cases h' : x i = y i <;>
      simp [ih,h,h',mul_ite]

def padded (r : ℕ) (q t a idle : Fin b → Bool) (g : Fin b → G) (x y : Fin b → P) :
    Op (States X (Bool × G × (P × P))) :=
  (List.ofFn (fun i => if idle i then if x i = y i then 1 else 0 else
    entry r (q i) (t i) (mode (a i) (t i) (g i) (x i) (y i)))).prod

omit [Fintype G] [Fintype P] [DecidableEq G] [DecidableEq P] in
theorem padded_match (idle : Fin b → Bool) (ν : Equiv.Perm (Fin b))
    (hf : ∀ i, idle i = true → ν i = i)
    (hi : ∀ i, idle i = false → ν (ν i) = i)
    (a t : Fin b → Bool) (g : Fin b → G) (x y : Fin b → P) :
    ((∀ i, idle i = true → x i = y i) ∧
      ∀ i, idle i = false → mode (a i) (t i) (g i) (x i) (y i) =
        mode (a (ν i)) (t (ν i)) (g (ν i)) (x (ν i)) (y (ν i)) ∧ t i ≠ t (ν i)) ↔
      ((∀ i, g i = g (ν i) ∧ x i = y (ν i)) ∧
      ∀ i, idle i = false → a i = a (ν i) ∧ t i ≠ t (ν i)) := by
  simp_rw [reverse_match]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i h' => ⟨(h.2 i h').1,(h.2 i h').2.2.1⟩⟩
    cases e : idle i
    · exact ⟨(h.2 i e).2.1,(h.2 i e).2.2.2.1⟩
    · rw [hf i e]
      exact ⟨rfl,h.1 i e⟩
  · intro h
    refine ⟨fun i h' => by simpa only [hf i h'] using (h.1 i).2, fun i h' => ?_⟩
    exact ⟨(h.2 i h').1,(h.1 i).1,(h.2 i h').2,(h.1 i).2,
      by simpa only [hi i h'] using (h.1 (ν i)).2.symm⟩

theorem padded_matching (hr : 0 < r) (q t a idle : Fin b → Bool) :
    ∃ n, n ≤ b.factorial ∧ ∃ ν : Fin n → Equiv.Perm (Fin b), ∃ c : Fin n → ℂ,
      (∀ z, ‖c z‖ * (r:ℝ)^(HaarOrder.distance (ν z)) ≤ 1) ∧
      ∀ (g : Fin b → G) (x y : Fin b → P),
        let Ω := vacuum ((Bool × G × (P × P)) × Bool) p
        Ω * padded r q t a idle g x y * Ω =
          (∑ z, if ∀ i, g i = g (ν z i) ∧ x i = y (ν z i) then
            if ∀ i, idle i = false → a i = a (ν z i) ∧ t i ≠ t (ν z i) then c z else 0
            else 0) • Ω := by
  let L := (List.finRange b).filter (fun i => !(idle i))
  have hL (i : Fin b) : i ∈ L ↔ idle i = false := by simp [L]
  have hnodup : L.Nodup := (List.nodup_finRange b).filter _
  have hlen : L.length ≤ b := by
    simpa using List.length_filter_le (fun i => !(idle i)) (List.finRange b)
  obtain ⟨n,hn,B,hp,hw⟩ := expansion (E := Op (States X (Bool × G × (P × P)))) L
  let f := fun i j => factor r (q i) (q j)
  refine ⟨n,hn.trans (Nat.factorial_le hlen),fun z => perm (B z),fun z => weight f (B z),?_,?_⟩
  · intro z
    exact HaarWick.distance_bound (by exact_mod_cast hr : 1 ≤ (r:ℝ))
      (f:=f) (fun _ _ => factor_le _ _ _) _
  intro g x y
  let m := fun i => mode (a i) (t i) (g i) (x i) (y i)
  have hf (z : Fin n) (i : Fin b) (he : idle i = true) : perm (B z) i = i := by
    apply untouched
    rw [(hp z).mem_iff,hL,he]
    decide
  have hi (z : Fin n) (i : Fin b) (he : idle i = false) : perm (B z) (perm (B z) i) = i :=
    (moved _ ((hp z).nodup_iff.mpr hnodup) ((hp z).mem_iff.mpr ((hL i).mpr he))).2
  have h := hw (rule p r q t m)
  have he (z : Fin n) : weight (rule p r q t m).cov (B z) =
      if ∀ i, idle i = false → m i = m (perm (B z) i) ∧ t i ≠ t (perm (B z) i)
      then weight f (B z) else 0 := by
    simpa only [hL] using! endpoint_weight (fun i j => m i = m j ∧ t i ≠ t j)
      (fun _ _ h => ⟨h.1.symm,h.2.symm⟩) f (hp z) hnodup
  simp_rw [he] at h
  have htest (z : Fin n) := padded_match idle (perm (B z)) (hf z) (hi z) a t g x y
  dsimp only
  simp only [padded,List.ofFn_eq_map,skip_product,List.mem_finRange,true_implies,
    ← ite_and,← htest]
  simp only [ite_and]
  by_cases hxy : ∀ i, idle i = true → x i = y i
  · simp only [if_pos hxy]
    simpa only [Rule.value,Rule.suffix,rule,← mul_assoc,vacuum_squared,L,m] using h
  · simp [hxy]

end FourierSchur.HaarQuadrature

end
end

-- Haar Match
section

/-! # The singleton estimate and the data moment before choosing a basis. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Haar
open FourierSchur.HaarOrder FourierSchur.HaarTrace Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {s m b : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def matchMatrix (U : Group s) (e f : Fin m ↪ Fin s) : Mat s :=
  Matrix.of fun i j => ∑ a, U.val (e a) i * star (U.val (f a) j)

def IsContraction (B : Mat s) : Prop := ∀ v : Fin s → ℂ, energy (mix B v) ≤ energy v

/-- An independent matching of the rows and columns is a partial isometry.
Rotating both sides preserves the contraction bound. -/
theorem match_contraction (U : Group s) (e f : Fin m ↪ Fin s) :
    IsContraction (matchMatrix U e f) := by
  intro v
  let w := mix (U.val.map star) v
  let z := Function.extend e (fun a => w (f a)) (fun _ => (0 : ℂ))
  have he (a : Fin m) : z (e a) = w (f a) := e.injective.extend_apply _ _ _
  have hz (x : Fin s) (hx : x ∉ Set.range e) : z x = 0 :=
    Function.extend_apply' _ _ _ hx
  have hm : mix (matchMatrix U e f) v = mix U.valᵀ z := by
    funext i
    simp only [mix,matchMatrix,Matrix.of_apply,Matrix.transpose_apply,sum_smul,mul_smul]
    rw [sum_comm]
    apply Fintype.sum_of_injective _ e.injective
    · exact fun x hx => by simp [hz x hx]
    · exact fun a => by rw [he]; simp only [w, mix, Matrix.map_apply,smul_sum]
  have hw : energy w = energy v :=
    mix_energy _ (Matrix.map_star_mem_unitaryGroup_iff.mpr U.property) _
  rw [hm,mix_energy _ (Matrix.transpose_mem_unitaryGroup_iff.mpr U.property),← hw]
  have hsum : energy z = ∑ a, ‖w (f a)‖ ^ 2 := by
    symm
    apply Fintype.sum_of_injective _ e.injective
    · exact fun x hx => by simp [hz x hx]
    · exact fun a => by rw [he]
  rw [hsum]
  exact embedded_sum (fun x => ‖w x‖^2) f (fun _ => sq_nonneg _)

/-- The one-edge estimate is an estimate on testing against scalar contractions. -/
def TestBound (A : Matrix (Fin s) (Fin s) (Op H)) (R : ℝ) : Prop :=
  ∀ B : Mat s, IsContraction B → ‖∑ i, ∑ j, B i j • A i j‖ ≤ R

theorem rotate_trace {A : Matrix (Fin s) (Fin s) (Op H)} {R : ℝ} (h : TestBound A R)
    (U : Group s) (e f : Fin m ↪ Fin s) :
    ‖Matrix.trace ((rotated U A).submatrix e f)‖ ≤ R := by
  apply le_trans _ (h _ (match_contraction U e f))
  apply le_of_eq
  congr 1
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.submatrix_apply,rotated,
    Matrix.of_apply,conjugateBlock,matchMatrix,mul_smul,sum_smul,smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable {W D : Type*} [CompleteSpace H]

/-- All hypotheses on entries in the original basis. No quantification over
Haar rotations or test sets occurs in this condition. -/
def InputBounds (S : Data W D s (Op H)) (r : ℝ) : Prop :=
  ∀ w l h,
    let R := Matrix.of (S w l h)
    BlockBound R (3*s) ∧ BlockBound (Rᴴ) (3*s) ∧
    EndBound R (r*(3*s)^2) ∧ EndBound (Rᴴ) (r*(3*s)^2) ∧ TestBound R (3*s*r)

theorem InputBounds.estimates {S : Data W D s (Op H)} {r : ℝ} (h : InputBounds S r) :
    Estimates S r := by
  intro U w l k
  obtain ⟨hb, hd, he, hf, ht⟩ := h w l k
  let A := Matrix.of (S w l k)
  refine ⟨rotate_bound U hb,?_,rotate_end U he,?_,fun _ e f => rotate_trace ht U e f⟩
  · change BlockBound (rotated U A)ᴴ _
    rw [rotate_star]
    exact rotate_bound U hd
  · change EndBound (rotated U A)ᴴ _
    rw [rotate_star]
    exact rotate_end U hf

variable [DecidableEq W] [DecidableEq D] [Nontrivial H] [NeZero s]

/-- Main data coefficient bound of H.2. The factors may be noncommuting
and choose arbitrary pairs of set indices at each position. -/
theorem data_moment {S : Data W D s (Op H)} {r : ℝ} (hr : 1 ≤ r)
    (hS : DataLaw S) (hs : InputBounds S r) (hb : 0 < b) (hbs : b ≤ s)
    (w : Fin b → W) (l h : Fin b → D) :
    ∃ c : Perm b → Op H,
      (∀ i k, moment (fun j x y => (r:ℂ)⁻¹ • S (w j) (l j) (h j) x y) i k =
        Moments.permutationExpansion c i k) ∧
      ∀ π, ‖c π‖ * r^(distance π) ≤ (6*b*(1+2*(b:ℝ)^2))^b :=
  normalized_coefficients hr hS hs.estimates hb hbs w l h

end FourierSchur.Haar

end
end

-- Haar Response
section

/-! # Heisenberg derivatives of a full sparse quadrature block, H.3 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse
open Collective Finset HaarQuadrature Fock FockFields
variable {I M X R : Type*} [DecidableEq I] [Fintype I]
  [DecidableEq M] [Fintype M] [Ring R] [Algebra ℂ R]

/-- The endpoint maps specify one coordinate for each nonzero position
in the (1,0) block of the chosen array. -/
def field (r : ℕ) (q : Bool) (a : M → ℂ) (src dst : M → I)
    (ι : Op (States X M) →ₐ[ℂ] R) (i j : I) :=
  ∑ m, ((if i = src m ∧ j = dst m then a m • ι (entry r q false m) else 0) +
        (if i = dst m ∧ j = src m then star (a m) • ι (entry r q true m) else 0))

omit [Fintype M] in
theorem scalar_relation (r : ℕ) (q t b c : Bool) (m n : M)
    (ι : Op (States X M) →ₐ[ℂ] R) :
    bracket (ι (entry r q b m)) (ι (entry r t c n)) =
      (if m = n ∧ b ≠ c ∧ q ≠ t then orientation q * (r:ℂ)⁻¹ else 0) • (1 : R) := by
  have h := congrArg ι (canonical (X:=X) r q t b c m n)
  simpa only [bracket,map_sub,map_mul,map_smul,map_one] using h

omit [Fintype I] in
theorem field_relation (r : ℕ) (q t : Bool) (a : M → ℂ) (src dst : M → I)
    (ι : Op (States X M) →ₐ[ℂ] R) (n : M) (i j : I) :
    bracket (field r q a src dst ι i j) (ι (entry r t false n)) =
      if i = dst n ∧ j = src n then
        ((if q = t then 0 else star (a n) * orientation q) * (r:ℂ)⁻¹) • (1:R) else 0 := by
  rw [field,bracket_sum_left,sum_eq_single_of_mem n (mem_univ _)]
  · have he : bracket (if i = src n ∧ j = dst n then a n • ι (entry r q false n) else 0)
        (ι (entry r t false n)) = 0 := by
      split
      · simp [bracket_scale_left,scalar_relation]
      · simp [bracket]
    rw [br_sum,he,zero_add]
    by_cases h : i = dst n ∧ j = src n
    · rw [if_pos h,if_pos h,bracket_scale_left,scalar_relation]
      by_cases heq : q=t <;> simp [heq,smul_smul,mul_assoc]
    · rw [if_neg h,if_neg h]; simp [bracket]
  · intro m _ h
    rw [br_sum]
    split_ifs <;> simp [bracket_scale_left,scalar_relation,h,
      show ∀ x : R, bracket 0 x = 0 from fun x => by simp [bracket]]

theorem field_deriv (r : ℕ) (q t : Bool) (a : M → ℂ) (src dst : M → I)
    (ι : Op (States X M) →ₐ[ℂ] R) (n : M) (A : I → I → R)
    (hA : ∀ x y, Commute (A x y) (ι (entry r t false n))) :
    Complex.I • bracket (J A (field r q a src dst ι)) (ι (entry r t false n)) =
      (if q = t then 0 else if q then star (a n) else -star (a n)) • T r A (src n) (dst n) := by
  rw [quadrature r (src n) (dst n) _ _ hA (field_relation r q t a src dst ι n),smul_smul]
  congr 1
  cases q <;> cases t <;> simp [orientation,mul_left_comm Complex.I,Complex.I_mul_I]

end FourierSchur.HaarPulse

end
end

-- Haar Taylor
section

/-! # All formal data-pulse coefficients, on a common invariant domain -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse
open Collective Finset
variable {R : Type*} [Ring R] [Algebra ℂ R]

def ad (H : R) : Module.End ℂ R :=
  LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H

def sandwich (Z : R) : Module.End ℂ R :=
  LinearMap.mulLeft ℂ (-Z) + LinearMap.mulRight ℂ Z

theorem ad_apply (H X : R) : ad H X = H*X - X*H := by rfl

theorem sandwich_apply (Z X : R) : sandwich Z X = X*Z - Z*X := by
  change -Z*X + X*Z = _
  rw [neg_mul,add_comm,sub_eq_add_neg]

theorem ad_comm {H Z : R} (h : Commute H Z) : Commute (ad H) (sandwich Z) := by
  apply LinearMap.ext
  intro X
  change ad H (sandwich Z X) = sandwich Z (ad H X)
  rw [ad_apply,sandwich_apply,sandwich_apply,ad_apply]
  simp only [mul_sub,sub_mul,mul_assoc,← h.eq]
  rw [← mul_assoc H Z X,h.eq,mul_assoc]
  abel

theorem repeated {H Z X : R} (h : Commute H Z) (he : ad H X = X*Z - Z*X) (n : ℕ) :
    (ad H ^ n) X = (sandwich Z ^ n) X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply,he,← sandwich_apply]
    rw [← Module.End.mul_apply,((ad_comm h).pow_left n).eq,
      Module.End.mul_apply,ih,← Module.End.mul_apply,← pow_succ']

theorem binomial (Z X : R) (n : ℕ) :
    (sandwich Z ^ n) X =
      ∑ m ∈ antidiagonal n, n.choose m.1 • ((-Z)^m.1 * (X * Z^m.2)) := by
  have h : Commute (LinearMap.mulLeft ℂ (-Z)) (LinearMap.mulRight ℂ Z) :=
    LinearMap.commute_mulLeft_right _ _
  rw [sandwich,h.add_pow',LinearMap.sum_apply]
  refine sum_congr rfl fun m _ => ?_
  rw [LinearMap.pow_mulLeft,LinearMap.pow_mulRight,LinearMap.smul_apply]
  rfl

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem scalar_ad (H : R) (X : Matrix I I R) (i j : I) :
    (ad (Matrix.scalar I H) X) i j = bracket H (X i j) := by
  rw [ad_apply,Matrix.sub_apply,Matrix.scalar_apply,Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  rfl

theorem matrix_expansion {H : R} {Z X : Matrix I I R}
    (hz : ∀ i j, bracket H (Z i j) = 0)
    (hx : ∀ i j, bracket H (X i j) = compose X Z i j - compose Z X i j)
    (n : ℕ) :
    (ad (Matrix.scalar I H) ^ n) X =
      ∑ m ∈ antidiagonal n, n.choose m.1 • ((-Z)^m.1 * (X * Z^m.2)) := by
  have h : Commute (Matrix.scalar I H) Z := by
    suffices h : ad (Matrix.scalar I H) Z = 0 from sub_eq_zero.mp h
    exact Matrix.ext fun i j => (scalar_ad _ _ _ _).trans (hz i j)
  have e : ad (Matrix.scalar I H) X = X*Z - Z*X :=
    Matrix.ext fun i j => (scalar_ad _ _ _ _).trans (hx i j)
  exact (repeated h e n).trans (binomial _ _ _)

end FourierSchur.HaarPulse

end
end

-- Haar Diagram
section

/-!
# Index expansion of a trace of data and auxiliary entries

Vertices are the nonlinear factors, in two classes. A numerical transition
runs from each outgoing endpoint to the incoming endpoint of its successor
τ. A diagram is indexed by its start and first vertex after its end.
A pinch in K relates the incoming label of its first vertex to the
outgoing label of its last vertex, before the next numerical transition.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops

open FourierSchur.Haar Finset
open scoped Matrix.Norms.L2Operator Classical
variable {b c g r n : ℕ}

abbrev Ports (b c : ℕ) := Fin b ⊕ Fin c
abbrev Labels (b c g r : ℕ) := (Ports b c → Fin g) × (Ports b c → Fin r)
abbrev Pins (b c : ℕ) := List (Ports b c × Ports b c)

inductive Diagram (τ : Equiv.Perm (Ports b c)) (K : Pins b c) :
    Ports b c → Ports b c → ℕ → List (Ports b c) → Prop where
  | empty (i) : Diagram τ K i i 0 []
  | data (i : Fin b) : Diagram τ K (.inl i) (τ (.inl i)) 1 [.inl i]
  | auxiliary (i : Fin c) : Diagram τ K (.inr i) (τ (.inr i)) 0 [.inr i]
  | product {i j k} {a b : ℕ} {P Q} :
      Diagram τ K i j a P → Diagram τ K j k b Q → Diagram τ K i k (a+b) (P++Q)
  | pinch {i j} {a : ℕ} {P} :
      Diagram τ K i j a P → a ≤ 1 → (i,τ.symm j) ∈ K → Diagram τ K i j 0 P

def ties (K : Pins b c) (p : Equiv.Perm (Ports b c)) : Pins b c :=
  K.map (fun t => (p t.1,t.2)) ++ (List.finRange c).map (fun i => (p (.inr i),.inr i))

theorem Diagram.walk {τ : Equiv.Perm (Ports b c)} {K : Pins b c} {x y L}
    (h : Diagram τ K x y n L) (p : Equiv.Perm (Ports b c)) :
    Walk τ p (ties K p) x y n L := by
  induction h with
  | empty i => exact .empty _
  | data i => exact .data _
  | auxiliary i =>
    exact .auxiliary _ (List.mem_append.mpr (.inr (List.mem_map_of_mem (List.mem_finRange i))))
  | product _ _ ih ig => exact .product ih ig
  | pinch _ hn ht ih =>
    exact .pinch ih hn (List.mem_append.mpr (.inl (List.mem_map_of_mem ht)))

def relabel (p : Equiv.Perm (Ports b c)) (o : Labels b c g r) : Labels b c g r :=
  (o.1 ∘ p,o.2 ∘ p)

def valid (K : Pins b c) (i o : Labels b c g r) : Prop :=
  (∀ e ∈ K, i.1 e.1 = o.1 e.2) ∧ ∀ j, i.1 (.inr j) = o.1 (.inr j)

theorem valid_iff (K : Pins b c) (p : Equiv.Perm (Ports b c)) (o : Labels b c g r) :
    valid K (relabel p o) o ↔ agrees (ties K p) o.1 := by
  simp only [valid,agrees,relabel,ties,List.forall_mem_append,List.forall_mem_map,
    Function.comp_apply,List.mem_finRange,true_implies]

def dataMatch (π : Perm b) (i o : Labels b c g r) : Prop :=
  ∀ j, (i.1 (.inl j), i.2 (.inl j)) = (o.1 (.inl (π j)),o.2 (.inl (π j)))

def auxMatch (ν : Perm c) (i o : Labels b c g r) : Prop :=
  ∀ j, o.1 (.inr j) = o.1 (.inr (ν j)) ∧ i.2 (.inr j) = o.2 (.inr (ν j))

theorem unique_labels {K : Pins b c} {i o : Labels b c g r} {π : Perm b} {ν : Perm c}
    (h : valid K i o) (hd : dataMatch π i o) (ha : auxMatch ν i o) :
    i = relabel (Equiv.sumCongr π ν) o := by
  apply Prod.ext
  · funext v
    cases v with
    | inl j => exact congrArg Prod.fst (hd j)
    | inr j => exact (h.2 j).trans (ha j).1
  · funext v
    cases v with
    | inl j => exact congrArg Prod.snd (hd j)
    | inr j => exact (ha j).2

theorem aux_relabel {K : Pins b c} {o : Labels b c g r} {π : Perm b} {ν : Perm c}
    (h : valid K (relabel (Equiv.sumCongr π ν) o) o) :
    auxMatch ν (relabel (Equiv.sumCongr π ν) o) o := fun i => ⟨(h.2 i).symm,rfl⟩

def edge (A : Ports b c → Mat g) (τ : Equiv.Perm (Ports b c))
    (z z' : Ports b c → Fin g) := ∏ x, A x (z x) (z' (τ x))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The group pinches, numerical transitions, auxiliary vacuum expectation
and the ordered data moment, summed over all endpoint labels. -/
def raw (τ : Equiv.Perm (Ports b c)) (K : Pins b c)
    (A : Ports b c → Mat g) (B : Ports b c → Mat r)
    (D : Labels b c g r → Labels b c g r → E)
    (F : Labels b c g r → Labels b c g r → ℂ) : E :=
  ∑ o, ∑ i, if valid K i o then
      (edge A τ o.1 i.1 * edge B τ o.2 i.2 * F i o) • D i o else 0

def dataTerm (π : Perm b) (C : E) (i o : Labels b c g r) : E :=
  if dataMatch π i o then C else 0

def auxTerm (ν : Perm c) (a : ℂ) (i o : Labels b c g r) : ℂ :=
  if auxMatch ν i o then a else 0

theorem separate {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : Equiv.Perm (Ports b c)) (K : Pins b c)
    (A : Ports b c → Mat g) (B : Ports b c → Mat r)
    (D : ι → Labels b c g r → Labels b c g r → E)
    (F : κ → Labels b c g r → Labels b c g r → ℂ) :
    raw τ K A B (fun i o => ∑ x, D x i o) (fun i o => ∑ y, F y i o) =
      ∑ x, ∑ y, raw τ K A B (D x) (F y) := by
  unfold raw
  conv_rhs =>
    arg 2; ext x
    rw [sum_comm]
  rw [sum_comm (s:=(univ : Finset ι))]
  apply sum_congr rfl
  intro o _
  conv_rhs =>
    arg 2; ext x
    rw [sum_comm]
  rw [sum_comm (s:=(univ : Finset ι))]
  apply sum_congr rfl
  intro i _
  by_cases h : valid K i o <;> simp [h,mul_sum,smul_sum,sum_smul]

end FourierSchur.HaarLoops

end
end

-- Haar Loops
section

/-! # Scalar loops of numerical contractions in Appendix H.2 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator
variable {V W : Type*} [Fintype V] [Fintype W] {s : ℕ}

theorem diagonal {A : Mat s} (h : IsContraction A) (i : Fin s) : ‖A i i‖ ≤ 1 := by
  have hs : mix A (Pi.single i 1) = fun j => A j i := by
    funext j
    simp [mix,Pi.single_apply]
  have hh := h (Pi.single i 1)
  rw [hs] at hh
  have he : energy (Pi.single i (1 : ℂ)) = 1 := by
    rw [energy, sum_eq_single_of_mem i (mem_univ _)]
    · simp
    · intro j _ hj; simp [hj]
  rw [he] at hh
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  exact (single_le_sum (f:=fun j => ‖A j i‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hh

theorem trace {A : Mat s} (h : IsContraction A) : ‖Matrix.trace A‖ ≤ s := by
  rw [Matrix.trace]
  apply (norm_sum_le _ _).trans
  simpa using (sum_le_sum (s:=univ) (fun i _ => diagonal h i))

theorem comp {A B : Mat s} (hA : IsContraction A) (hB : IsContraction B) :
    IsContraction (A*B) := by
  intro v
  rw [← mix_mul]
  exact (hA _).trans (hB v)

variable [DecidableEq V]

def network (A : V → Mat s) (p : Equiv.Perm V) : ℂ :=
  ∑ z : V → Fin s, ∏ i, A i (z i) (z (p i))

variable [NeZero s]

theorem scalar_order (A : V → Mat s) (ha : ∀ i, IsContraction (A i))
    (p : Equiv.Perm V) (L : List V) (hl : Valid p L) :
    (s:ℝ)^(distance p) * ‖tour (blocks A) p L‖ ≤ (s:ℝ)^(Fintype.card V) := by
  have hs : 1 ≤ (s:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ s)
  have h0 := lt_of_lt_of_le zero_lt_one hs
  have hw (x : ℂ) : ‖Fintype.card (Fin s) • x‖ = s * ‖x‖ := by
    rw [Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,norm_smul,Complex.norm_natCast]
  induction L generalizing A p with
  | nil =>
    have hp : p = 1 := Equiv.ext fun x => hl.2 x (by simp)
    simp [tour,product,hp,distance_one]
  | cons i L ih =>
    have hnl := List.nodup_cons.mp hl.1
    by_cases hpi : p i = i
    · have htail : Valid p L := by
        refine ⟨hnl.2,?_⟩
        intro x hx
        by_cases he : x = i
        · exact he.symm ▸ hpi
        exact hl.2 x (by simp [he,hx])
      apply le_of_mul_le_mul_left _ h0
      rw [mul_left_comm, ← hw, singleton_factor A p i L hnl.1 hpi,norm_mul]
      apply (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (trace (ha i)) (norm_nonneg _)) (by positivity)).trans
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ih A ha p htail) h0.le
    · let j := p.symm i
      have hp : p j = i := p.apply_symm_apply i
      have hji : j ≠ i := fun he => hpi (he ▸ hp)
      obtain ⟨hj,hsp⟩ := splice_predecessor hl hp hji
      have hm (x : V) : IsContraction (merged A i j x) := by
        by_cases he : x = j
        · simpa [he,merged] using comp (ha j) (ha i)
        · simpa [merged,he] using ha x
      obtain ⟨P,Q,rfl⟩ := List.append_of_mem hj
      have hperm := perm_insert P Q i j
      have he : tour (blocks A) p (i :: (P ++ j :: Q)) =
          tour (blocks A) p (P ++ j :: i :: Q) :=
        sum_congr rfl fun z _ => (hperm.map (term (blocks A) p z)).prod_eq
      apply le_of_mul_le_mul_left _ h0
      rw [he,mul_left_comm, ← hw,merge_adjacent A p i j hp P Q (hperm.nodup hl.1)]
      apply (mul_le_mul_of_nonneg_right (weight_step p i j hs) (norm_nonneg _)).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih _ hm _ hsp) h0.le

theorem network_bound (A : V → Mat s) (ha : ∀ i, IsContraction (A i))
    (p : Equiv.Perm V) :
    ‖network A p‖ ≤ (s:ℝ)^(Nat.card (OrbitOf p)) := by
  classical
  have hv : Valid p univ.toList := ⟨nodup_toList _,fun _ h => False.elim (h (by simp))⟩
  have h := scalar_order A ha p univ.toList hv
  have hs : 0 < s := NeZero.pos _
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)^distance p by positivity)
  rw [← pow_add,add_comm,cycles_distance]
  simpa only [tour,product,prod_map_toList,network] using! h

/-- One initial position loop. Independent data and oscillator permutations
may reconnect it. This gives the exact power needed to cancel both costs. -/
theorem position [DecidableEq W] (A : V ⊕ W → Mat s) (ha : ∀ i, IsContraction (A i))
    (τ : Equiv.Perm (V ⊕ W)) (ht : Nat.card (OrbitOf τ) ≤ 1)
    (π : Equiv.Perm V) (ν : Equiv.Perm W) :
    ‖network A (τ * Equiv.sumCongr π ν)‖ ≤
      (s:ℝ)^(distance π) * (s:ℝ)^(distance ν) * s := by
  apply (network_bound A ha _).trans
  rw [← pow_add,← pow_succ]
  apply pow_le_pow_right₀ (by exact_mod_cast (NeZero.one_le : 1 ≤ s))
  exact (loop_budget τ _ ht).trans (Nat.succ_le_succ (parallel_distance π ν))

end FourierSchur.HaarLoops

end
end

-- Haar Numerical
section

/-! # Combining the prescribed seed-independent numerical matrices -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {s g r : ℕ}

theorem adjoint_bound {A : Mat s} (h : IsContraction A) : IsContraction (star A) := by
  intro v
  let w := mix (star A) v
  have h₁ : energy w ≤ ‖pairing (mix A w) v‖ := by
    rw [mix_adjoint,← pairing_energy]
    exact Complex.re_le_norm _
  have h₂ : ‖pairing (mix A w) v‖^2 ≤ energy w * energy v :=
    (inner_sum_bound (mix A w) v).trans (mul_le_mul_of_nonneg_right (h w) (energy_nonneg _))
  change energy w ≤ _
  rcases (energy_nonneg w).eq_or_lt with he|he
  · rw [← he]; exact energy_nonneg _
  apply le_of_mul_le_mul_left _ he
  rw [← sq]
  exact (pow_le_pow_left₀ he.le h₁ _).trans h₂

abbrev Alphabet (g r : ℕ) := Fin 2 × Fin g × Fin r

/-- A missing transition is encoded by a zero matrix on that row of sets.
The partial permutation on two sets is completed on unused rows. -/
structure Numerical (g r : ℕ) where
  next : Equiv.Perm (Fin 2)
  A : Fin 2 → Mat g
  B : Fin 2 → Mat r
  ha : ∀ i, IsContraction (A i)
  hb : ∀ i, IsContraction (B i)

namespace Numerical

def matrix (N : Numerical g r) : Matrix (Alphabet g r) (Alphabet g r) ℂ :=
  Matrix.of fun x y => if N.next x.1 = y.1 then
    N.A x.1 x.2.1 y.2.1 * N.B x.1 x.2.2 y.2.2 else 0

def unit (g r : ℕ) : Numerical g r :=
  ⟨1,fun _ => 1,fun _ => 1,fun _ v => by rw [mix_one],fun _ v => by rw [mix_one]⟩

theorem unit_matrix : (unit g r).matrix = 1 := by
  apply Matrix.ext
  rintro ⟨i,x,y⟩ ⟨j,u,v⟩
  by_cases hi : i=j <;> by_cases hx : x=u <;> by_cases hy : y=v <;>
    simp [matrix,unit,Matrix.one_apply,hi,hx,hy]

def append (N M : Numerical g r) : Numerical g r where
  next := M.next * N.next
  A i := N.A i * M.A (N.next i)
  B i := N.B i * M.B (N.next i)
  ha i := comp (N.ha i) (M.ha _)
  hb i := comp (N.hb i) (M.hb _)

theorem append_matrix (N M : Numerical g r) :
    (N.append M).matrix = N.matrix * M.matrix := by
  apply Matrix.ext
  rintro ⟨i,x,y⟩ ⟨j,u,v⟩
  simp only [matrix,append,Matrix.of_apply,Matrix.mul_apply,Equiv.Perm.mul_apply,
    Fintype.sum_prod_type]
  rw [sum_eq_single_of_mem (N.next i) (mem_univ _)]
  · by_cases h : M.next (N.next i) = j
    · rw [if_pos h,sum_mul]
      refine sum_congr rfl fun _ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun _ _ => ?_
      simp only [if_pos h,if_true]
      ring
    · simp [h]
  · intro a _ ha
    simp [Ne.symm ha]

def dagger (N : Numerical g r) : Numerical g r where
  next := N.next⁻¹
  A i := star (N.A (N.next⁻¹ i))
  B i := star (N.B (N.next⁻¹ i))
  ha i := adjoint_bound (N.ha (N.next⁻¹ i))
  hb i := adjoint_bound (N.hb (N.next⁻¹ i))

theorem dagger_matrix (N : Numerical g r) : N.dagger.matrix = N.matrixᴴ := by
  apply Matrix.ext
  rintro ⟨i,x,y⟩ ⟨j,u,v⟩
  by_cases h : N.next j = i
  · subst i
    simp [matrix,dagger,Matrix.star_apply]
  · have hn : N.next.symm i ≠ j := fun he => h (by rw [← he];simp)
    simp [matrix,dagger,hn,h]

def collapse : List (Numerical g r) → Numerical g r
  | [] => unit g r
  | M::L => M.append (collapse L)

theorem collapse_matrix (L : List (Numerical g r)) :
    (collapse L).matrix = (L.map matrix).prod := by
  induction L with
  | nil => exact unit_matrix
  | cons M L ih => rw [collapse,append_matrix,ih,List.map_cons,List.prod_cons]

end Numerical
end FourierSchur.HaarLoops

end
end

-- Haar Signs
section

/-! # A shared diagonal sign enforces a repeated group label. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Classical
variable {V : Type} [Fintype V] [DecidableEq V] {s n : ℕ}

abbrev Signs (s : ℕ) := Fin s → Bool

def sign (σ : Signs s) (i : Fin s) : ℂ := Moments.signAt σ i

theorem sign_norm (σ : Signs s) (i : Fin s) : ‖sign σ i‖ = 1 := by
  cases h : σ i <;> simp [sign,Moments.signAt,h]

theorem sign_identity (i j : Fin s) :
    ∑ σ : Signs s, sign σ i * sign σ j = if i = j then (Fintype.card (Signs s) : ℂ) else 0 := by
  simpa [sign,Signs,apply_ite Complex.ofReal] using
    congrArg Complex.ofReal (Moments.diagonal_sign_pair i j)

def tagged (A : V → Mat s) (a : V) (σ : Signs s) : V → Mat s :=
  fun i => Matrix.of fun x y => (if i = a then sign σ x else 1) * A i x y

theorem tag_bound (A : V → Mat s) (ha : ∀ i, IsContraction (A i))
    (a : V) (σ : Signs s) (i : V) : IsContraction (tagged A a σ i) := by
  intro v
  apply le_trans _ (ha i v)
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  have he : mix (tagged A a σ i) v x =
      (if i = a then sign σ x else 1) * mix (A i) v x := by
    simp only [tagged,mix,Matrix.of_apply,smul_eq_mul,mul_assoc,mul_sum]
  rw [he,norm_mul]
  by_cases hi : i = a <;> simp [hi,sign_norm]

def eval (A : V → Mat s) (p : Equiv.Perm V) (z : V → Fin s) :=
  ∏ i, A i (z i) (z (p i))

def constrained (A : V → Mat s) (p : Equiv.Perm V) (T : List (V × V)) : ℂ :=
  ∑ z : V → Fin s, if agrees T z then eval A p z else 0

theorem tag_eval (A : V → Mat s) (p : Equiv.Perm V) (a : V) (σ : Signs s) (z : V → Fin s) :
    eval (tagged A a σ) p z = sign σ (z a) * eval A p z := by
  simp only [eval,tagged,Matrix.of_apply,prod_mul_distrib]
  simp

theorem enforce (A : V → Mat s) (p : Equiv.Perm V) (T : List (V × V)) (a b : V) :
    (∑ σ : Signs s, constrained (tagged (tagged A a σ) b σ) p T) =
      (Fintype.card (Signs s):ℂ) * constrained A p ((a,b)::T) := by
  unfold constrained
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro z _
  have he : agrees ((a,b)::T) z ↔ z a = z b ∧ agrees T z := by
    simp only [agrees,List.forall_mem_cons]
  by_cases ht : agrees T z
  · simp only [if_pos ht,tag_eval,←mul_assoc,←sum_mul,sign_identity]
    by_cases hz : z a = z b
    · rw [if_pos (he.mpr ⟨hz,ht⟩),if_pos hz.symm]
    · rw [if_neg (fun h => hz (he.mp h).1),if_neg (Ne.symm hz),zero_mul,mul_zero]
  · simp [ht,show ¬agrees ((a,b)::T) z from fun h => ht (he.mp h).2]

variable [NeZero s]

theorem constrained_bound (A : V → Mat s) (ha : ∀ i, IsContraction (A i))
    (p : Equiv.Perm V) (T : List (V × V)) :
    ‖constrained A p T‖ ≤ (s:ℝ)^(Nat.card (OrbitOf p)) := by
  induction T generalizing A with
  | nil =>
    simpa [constrained,agrees,eval,network] using network_bound A ha p
  | cons e T ih =>
    obtain ⟨a,b⟩ := e
    have hs : 0 < (Fintype.card (Signs s) : ℝ) := by exact_mod_cast Fintype.card_pos
    apply le_of_mul_le_mul_left _ hs
    rw [← Complex.norm_natCast,← norm_mul,← enforce,Complex.norm_natCast]
    apply (norm_sum_le _ _).trans
    have hh := sum_le_sum (s:=univ) fun σ : Signs s => fun _ =>
      ih _ (tag_bound _ (tag_bound A ha a σ) b σ)
    simpa using hh

theorem equivalent_value (A : V → Mat s) {p q : Equiv.Perm V}
    {T : List (V × V)} (h : Equivalent T q p) :
    constrained A p T = constrained A q T := by
  apply sum_congr rfl
  intro z _
  by_cases hz : agrees T z
  · rw [if_pos hz,if_pos hz]
    exact prod_congr rfl fun i _ => by rw [h _ z hz i]
  · rw [if_neg hz,if_neg hz]

/-- Every pinched interval allows at most one exposed data factor.
For n external data factors, at most n+1 group loops survive. -/
theorem group_bound (A : V → Mat s) (ha : ∀ i, IsContraction (A i))
    {τ p : Equiv.Perm V} {T : List (V × V)} {x y : V} {L : List V}
    (h : Walk τ p T x y n L) (hall : ∀ i, i ∈ L) :
    ‖constrained A (p * τ) T‖ ≤ (s:ℝ)^(n+1) := by
  obtain ⟨q,hq,hc⟩ := h.min_loops hall
  rw [equivalent_value A hq]
  exact (constrained_bound A ha q T).trans
    (pow_le_pow_right₀ (by exact_mod_cast (NeZero.one_le : 1 ≤ s)) hc)

end FourierSchur.HaarLoops

end
end

-- Haar Outside
section

/-! # Numerical factors to the left and right of an open product -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Matrix Classical

variable {s g r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem mix_finite [FiniteDimensional ℂ H] {A : Mat s} (ha : IsContraction A)
    (v : Fin s → H) : energy (mix A v) ≤ energy v := by
  let e := stdOrthonormalBasis ℂ H
  simp only [energy,← e.sum_sq_norm_inner_right]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro i _
  simpa only [energy,mix,inner_sum,inner_smul_right,smul_eq_mul]
    using ha (fun j => inner ℂ (e i) (v j))

theorem mix_arbitrary {A : Mat s} (ha : IsContraction A)
    (v : Fin s → H) : energy (mix A v) ≤ energy v := by
  let S := Submodule.span ℂ (Set.range v)
  let _ : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  let w : Fin s → S := fun i => ⟨v i,Submodule.subset_span (Set.mem_range_self i)⟩
  have he (i : Fin s) : S.subtype (mix A w i) = mix A v i := by
    simp only [mix,map_sum,map_smul]
    rfl
  have h := mix_finite ha w
  unfold energy
  simp_rw [← he]
  exact h

theorem transpose_bound {A : Mat s} (ha : IsContraction A) : IsContraction Aᵀ := by
  intro v
  have he (i : Fin s) : mix Aᵀ v i = star (mix (star A) (fun j => star (v j)) i) := by
    simp [mix,star_sum,Matrix.star_apply]
  simp only [energy,he,norm_star]
  simpa only [energy,norm_star] using
    adjoint_bound ha (fun j => star (v j))

namespace Numerical

def transpose (N : Numerical g r) : Numerical g r where
  next := N.next⁻¹
  A i := (N.A (N.next⁻¹ i))ᵀ
  B i := (N.B (N.next⁻¹ i))ᵀ
  ha _ := transpose_bound (N.ha _)
  hb _ := transpose_bound (N.hb _)

theorem transpose_matrix (N : Numerical g r) : N.transpose.matrix = N.matrixᵀ := by
  apply Matrix.ext
  rintro ⟨i,x,y⟩ ⟨j,u,v⟩
  by_cases h : N.next j = i
  · subst i; simp [matrix,transpose]
  · have hn : N.next.symm i ≠ j := fun he => h (by rw [← he];simp)
    simp [matrix,transpose,hn,h]

def run (N : Numerical g r) (v : Alphabet g r → H) (i : Alphabet g r) :=
  ∑ j, N.matrix i j • v j

theorem run_eq (N : Numerical g r) (v : Alphabet g r → H) (a : Fin 2) (x : Fin g) (i : Fin r) :
    N.run v (a,x,i) = mix (N.A a) (fun y => mix (N.B a) (fun j => v (N.next a,y,j)) i) x := by
  unfold run
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem (N.next a) (mem_univ _)]
  · simp [Fintype.sum_prod_type,matrix,mix,mul_smul,smul_sum]
  · intro b _ h; simp [matrix,Ne.symm h]

theorem run_bound (N : Numerical g r) (v : Alphabet g r → H) :
    energy (N.run v) ≤ energy v := by
  simp only [energy,Fintype.sum_prod_type,N.run_eq]
  conv_rhs => rw [← Equiv.sum_comp N.next]
  apply sum_le_sum
  intro a _
  rw [sum_comm]
  refine le_trans (sum_le_sum fun i _ => mix_arbitrary (N.ha a)
    (fun y => mix (N.B a) (fun j => v (N.next a,y,j)) i)) ?_
  unfold energy
  rw [sum_comm]
  exact sum_le_sum fun x _ => mix_arbitrary (N.hb a) (fun j => v (N.next a,x,j))

def sandwich {I : Type*} (A B : Numerical g r) (M : Alphabet g r → Alphabet g r → I → H)
    (x y : Alphabet g r) (z : I) :=
  ∑ i, ∑ j, (A.matrix x i * B.matrix j y) • M i j z

theorem sandwich_one (A B : Numerical g r) (M : Alphabet g r → Alphabet g r → H) :
    (∑ x, ∑ y, ‖∑ i, ∑ j, (A.matrix x i * B.matrix j y) • M i j‖ ^ 2) ≤
      ∑ x, ∑ y, ‖M x y‖ ^ 2 := by
  rw [sum_comm]
  have he (x y) : (∑ i, ∑ j, (A.matrix x i * B.matrix j y) • M i j) =
      A.run (fun i => B.transpose.run (M i) y) x := by
    simp [run,transpose_matrix,mul_smul,smul_sum]
  simp_rw [he]
  refine le_trans (sum_le_sum fun y _ => A.run_bound (fun i => B.transpose.run (M i) y)) ?_
  unfold energy
  rw [sum_comm]
  exact sum_le_sum fun i _ => B.transpose.run_bound (M i)

theorem sandwich_bound {I : Type*} [Fintype I] (A B : Numerical g r)
    (M : Alphabet g r → Alphabet g r → I → H) :
    (∑ x, ∑ y, ∑ z, ‖sandwich A B M x y z‖ ^ 2) ≤ ∑ x, ∑ y, ∑ z, ‖M x y z‖ ^ 2 := by
  conv_lhs =>
    enter [2,x]
    rw [sum_comm]
  conv_rhs =>
    enter [2,x]
    rw [sum_comm]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun z _ => sandwich_one A B (fun i j => M i j z)

end Numerical
end FourierSchur.HaarLoops

end
end

-- Haar Collapse
section

/-! # Applying the permutation deltas and summing the numerical indices -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarOrder Finset
open scoped Matrix.Norms.L2Operator Classical

variable {b c n g r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem collapse_sum (τ : Equiv.Perm (Ports b c)) (K : Pins b c)
    (A : Ports b c → Mat g) (B : Ports b c → Mat r)
    (π : Perm b) (ν : Perm c) (C : E) (a : ℂ) :
    let p := Equiv.sumCongr π ν
    raw τ K A B (dataTerm π C) (auxTerm ν a) =
      (constrained A (p*τ) (ties K p) * network B (p*τ) * a) • C := by
  intro p
  have red (o : Labels b c g r) :
      (∑ i, if valid K i o then (edge A τ o.1 i.1 * edge B τ o.2 i.2 * auxTerm ν a i o) •
         dataTerm π C i o else 0) =
      ((if agrees (ties K p) o.1 then eval A (p*τ) o.1 else 0) * eval B (p*τ) o.2 * a) • C := by
    rw [sum_eq_single_of_mem (relabel p o) (mem_univ _)]
    · rw [← valid_iff]
      by_cases h : valid K (relabel p o) o
      · have hd : dataMatch π (relabel p o) o := fun _ => rfl
        have ha : auxMatch ν (relabel p o) o := aux_relabel h
        rw [if_pos h,if_pos h,dataTerm,auxTerm,if_pos hd,if_pos ha]
        rfl
      · rw [if_neg h,if_neg h,zero_mul,zero_mul,zero_smul]
    · intro i _ hi
      by_cases h : valid K i o
      · rw [if_pos h,dataTerm,auxTerm]
        by_cases hd : dataMatch π i o
        · have ha : ¬auxMatch ν i o := fun hx => hi (unique_labels h hd hx)
          rw [if_neg ha,mul_zero,zero_smul]
        · rw [if_neg hd,smul_zero]
      · rw [if_neg h]
  unfold raw
  simp_rw [red]
  rw [Fintype.sum_prod_type]
  unfold constrained
  change _ = ((∑ z, if agrees (ties K p) z then eval A (p * τ) z else 0) *
    (∑ z, eval B (p*τ) z) * a) • C
  simp only [sum_mul,mul_sum,sum_smul]
  exact sum_comm

theorem positions [NeZero r] (B : Ports b c → Mat r) (hb : ∀ i, IsContraction (B i))
    (τ : Equiv.Perm (Ports b c)) (ht : Nat.card (OrbitOf τ) ≤ 1)
    (π : Perm b) (ν : Perm c) :
    ‖network B (Equiv.sumCongr π ν * τ)‖ ≤
      (r:ℝ)^(distance π) * (r:ℝ)^(distance ν) * r := by
  let p := Equiv.sumCongr π ν
  have h := triangle p⁻¹ (p*τ)
  rw [inv_mul_cancel_left,distance_inv] at h
  apply (network_bound B hb _).trans
  rw [← pow_add,← pow_succ]
  apply pow_le_pow_right₀ (by exact_mod_cast (NeZero.one_le : 1 ≤ r))
  have he := cycles_distance τ
  change Nat.card (OrbitOf τ) + distance τ = Fintype.card (Fin b ⊕ Fin c) at he
  have hf := cycles_distance (p*τ)
  have hd : distance p ≤ distance π + distance ν := parallel_distance π ν
  change Nat.card (OrbitOf (p*τ)) ≤ _
  omega

theorem term_bound [NeZero r] [NeZero g]
    (A : Ports b c → Mat g) (B : Ports b c → Mat r)
    (ha : ∀ i, IsContraction (A i)) (hb : ∀ i, IsContraction (B i))
    {τ : Equiv.Perm (Ports b c)} {K : Pins b c} {x y L} (ht : Nat.card (OrbitOf τ) ≤ 1)
    (h : Diagram τ K x y n L) (hall : ∀ i, i ∈ L) (π : Perm b) (ν : Perm c)
    {C : E} {a : ℂ} {D : ℝ} (hc : ‖C‖ * (r:ℝ)^(distance π) ≤ D)
    (hd : ‖a‖ * (r:ℝ)^(distance ν) ≤ 1) :
    ‖raw τ K A B (dataTerm π C) (auxTerm ν a)‖ ≤ (g:ℝ)^(n+1) * r * D := by
  rw [collapse_sum,norm_smul,norm_mul,norm_mul]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (group_bound A ha (h.walk _) hall) (positions B hb τ ht π ν)
      (norm_nonneg _) (by positivity)) (norm_nonneg _)) (norm_nonneg _)).trans
  calc
    _ = (g:ℝ)^(n+1)*r*((‖a‖ * (r:ℝ)^(distance ν)) * (‖C‖ * (r:ℝ)^(distance π))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (by positivity) hd).trans hc) (by positivity)

end FourierSchur.HaarLoops

end
end

-- Haar Action Matrix
section

/-! # Matrix action on the columns of an evaluated open product

A column carries one copy of the alphabet sum on which the matrix flow
acts. The outer Hilbert sum retains both the design seed and the column.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.HaarAction
open HaarLoops FockUnitary Finset

abbrev Space (g r n : ℕ) (W : Type) [NormedAddCommGroup W] :=
  Multi (Fin n × Alphabet g r) (Multi (Alphabet g r) W)

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {g r : ℕ}

abbrev Mat (g r : ℕ) (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] :=
  Matrix (Alphabet g r) (Alphabet g r) (Module.End ℂ W)

def onColumns (n : ℕ) (A : Mat g r W) : Module.End ℂ (Space g r n W) where
  toFun x := WithLp.toLp 2 fun h => matrix (fun i j => A i j) (x h)
  map_add' x y := by
    apply PiLp.ext
    intro h
    exact map_add (matrix (fun i j => A i j)) (x h) (y h)
  map_smul' z x := by
    apply PiLp.ext
    intro h
    exact map_smul (matrix (fun i j => A i j)) z (x h)

theorem columns_apply (n : ℕ) (A : Mat g r W) (x : Space g r n W)
    (h : Fin n × Alphabet g r) (i : Alphabet g r) :
    onColumns n A x h i = ∑ j, A i j (x h j) := rfl

theorem columns_add (n : ℕ) (A B : Mat g r W) :
    onColumns n (A+B) = onColumns n A + onColumns n B := by
  apply LinearMap.ext
  intro x
  apply PiLp.ext
  intro h
  apply PiLp.ext
  intro i
  simp only [LinearMap.add_apply,PiLp.add_apply,columns_apply,Matrix.add_apply,
    sum_add_distrib]

theorem columns_smul (n : ℕ) (z : ℂ) (A : Mat g r W) :
    onColumns n (z • A) = z • onColumns n A := by
  apply LinearMap.ext
  intro x
  apply PiLp.ext
  intro h
  apply PiLp.ext
  intro i
  simp only [LinearMap.smul_apply,PiLp.smul_apply,columns_apply,
    Matrix.smul_apply,smul_sum]

def linear (n : ℕ) : Mat g r W →ₗ[ℂ] Module.End ℂ (Space g r n W) where
  toFun := onColumns n
  map_add' := columns_add n
  map_smul' := columns_smul n

theorem columns_one (n : ℕ) :
    onColumns n (1 : Mat g r W) = 1 := by
  apply LinearMap.ext
  intro x
  apply PiLp.ext
  intro h
  apply PiLp.ext
  intro i
  rw [columns_apply,sum_eq_single_of_mem i (mem_univ _)]
  · rw [Matrix.one_apply_eq,Module.End.one_apply,Module.End.one_apply]
  · intro j _ hj
    rw [Matrix.one_apply_ne (Ne.symm hj),LinearMap.zero_apply]

theorem columns_mul (n : ℕ) (A B : Mat g r W) :
    onColumns n (A * B) = onColumns n A * onColumns n B := by
  apply LinearMap.ext
  intro x
  apply PiLp.ext
  intro h
  apply PiLp.ext
  intro i
  simp only [Module.End.mul_apply,columns_apply,Matrix.mul_apply,LinearMap.sum_apply,map_sum]
  rw [sum_comm]

def act (n : ℕ) : Mat g r W →ₐ[ℂ] Module.End ℂ (Space g r n W) :=
  AlgHom.ofLinearMap (linear n) (columns_one n) (columns_mul n)

theorem act_apply (n : ℕ) (A : Mat g r W) (x : Space g r n W) (h : Fin n × Alphabet g r) :
    act n A x h = matrix (fun i j => A i j) (x h) := rfl

theorem act_entry (n : ℕ) (A : Mat g r W) (x : Space g r n W)
    (h : Fin n × Alphabet g r) (i : Alphabet g r) :
    act n A x h i = ∑ j, A i j (x h j) := rfl

omit [InnerProductSpace ℂ W] in
theorem norm_sq {n : ℕ} (x : Space g r n W) :
    ‖x‖^2 = ∑ h : Fin n × Alphabet g r, ∑ i, ‖x h i‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2 _ x]
  exact sum_congr rfl fun h _ => PiLp.norm_sq_eq_of_L2 _ (x h)

def num (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (N : Numerical g r) : Mat g r W :=
  Matrix.of fun i j => N.matrix i j • 1

theorem act_num (n : ℕ) (N : Numerical g r) (x : Space g r n W)
    (h : Fin n × Alphabet g r) (i : Alphabet g r) :
    act n (num W N) x h i = N.run (fun j => x h j) i := by
  simp only [act_entry,num,Matrix.of_apply,LinearMap.smul_apply,Module.End.one_apply,
    Numerical.run]

theorem num_bound (n : ℕ) (N : Numerical g r) (x : Space g r n W) :
    ‖act n (num W N) x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq,norm_sq]
  apply sum_le_sum
  intro h _
  simp only [act_num]
  exact N.run_bound (fun j => x h j)

end FourierSchur.HaarAction

end
end

-- Word Casimir
section

/-!
The collective units in (2.8) are the differential of the letter action on
words. Compressing a collective unit to a fixed standard tableau gives the
corresponding infinitesimal matrix of the Schur representation. In particular
the partial trace of the square in (F.3) is diagonal in the actual Schur basis.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
open Matrix Finset
namespace FourierSchur.WordCasimir
open Tableaux SlotBlocks HighestWeight Casimir Collective

variable {k d : ℕ} {s : Shape k}

abbrev V (k d : ℕ) := WordSpace (Fin k) (Fin d)
abbrev vec (k d : ℕ) : V k d ≃ₗ[ℂ] words k d := Finsupp.linearEquivFunOnFinite ℂ ℂ _
abbrev E (k : ℕ) (i j : Fin d) : Module.End ℂ (V k d) := Collective.units univ i j

theorem site_entry (i j : Fin d) (x y : Word k d) (a : Fin k) :
    (∏ b ∈ univ.erase a, (1 : Mat d) (y b) (x b)) * Matrix.single i j (1 : ℂ) (y a) (x a) =
      vec k d (site a i j (ket x)) y := by
  rw [site_ket]
  by_cases hj : j = x a
  · rw [if_pos hj, ket, vec, Finsupp.linearEquivFunOnFinite_single, Pi.single_apply]
    by_cases h : y = Function.update x a i
    · subst y
      have he : (∏ b ∈ univ.erase a, (1 : Mat d) (Function.update x a i b) (x b)) = 1 := by
        apply Finset.prod_eq_one
        intro b hb
        rw [Function.update_of_ne (mem_erase.mp hb).1]
        exact Matrix.one_apply_eq _
      simp [he,hj]
    · rw [if_neg h]
      by_cases hi : i = y a
      · obtain ⟨b,hb⟩ := Function.ne_iff.mp h
        have hba : b ≠ a := by
          rintro rfl
          simp [hi] at hb
        rw [Function.update_of_ne hba] at hb
        have hz : (∏ p ∈ univ.erase a, (1 : Mat d) (y p) (x p)) = 0 := by
          apply Finset.prod_eq_zero (mem_erase.mpr ⟨hba,mem_univ _⟩)
          exact Matrix.one_apply_ne hb
        rw [hz,zero_mul]
      · simp [hi]
  · simp [hj]

theorem ket_derivative (i j : Fin d) (x : Word k d) :
    HasDerivAt (fun t => tensor k (curve (Matrix.single i j 1) t) (vec k d (ket x)))
      (vec k d (E k i j (ket x))) 0 := by
  apply hasDerivAt_pi.mpr
  intro y
  let f := fun a : Fin k => fun t => curve (Matrix.single i j 1) t (y a) (x a)
  let g := fun a : Fin k => Matrix.single i j (1 : ℂ) (y a) (x a)
  have hf (a : Fin k) : HasDerivAt (f a) (g a) 0 := by
    change HasDerivAt (fun t : ℂ => (1 : Mat d) (y a) (x a) + t * g a) (g a) 0
    exact (hasDerivAt_mul_const (g a)).const_add _
  have he (t : ℂ) :
      tensor k (curve (Matrix.single i j 1) t) (vec k d (ket x)) y = ∏ a, f a t := by
    rw [ket, vec, Finsupp.linearEquivFunOnFinite_single, tensor, Matrix.toLin'_apply,
      Matrix.mulVec_single_one]
    rfl
  simp_rw [he]
  have hq := HasDerivAt.fun_finsetProd (u := univ) (f := f) (f' := g) (fun a _ => hf a)
  have hp : (∑ a, (∏ b ∈ univ.erase a, f b 0) • g a) = vec k d (E k i j (ket x)) y := by
    rw [E, units, LinearMap.sum_apply, map_sum, Finset.sum_apply]
    refine sum_congr rfl fun a _ => ?_
    simpa [f, g, curve] using site_entry i j x y a
  rw [hp] at hq
  exact hq

theorem derivative (i j : Fin d) (v : V k d) :
    HasDerivAt (fun t => tensor k (curve (Matrix.single i j 1) t) (vec k d v))
      (vec k d (E k i j v)) 0 := by
  induction v using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero]
    exact hasDerivAt_const _ _
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy
  | single x c =>
    have he : Finsupp.single x c = c • ket x := by simp [ket, Finsupp.smul_single]
    rw [he]
    simp only [map_smul]
    exact (ket_derivative i j x).const_smul c

def component (d : ℕ) (P : SYT s) : words k d →ₗ[ℂ] Space s d where
  toFun v G := S k d v ⟨s,G,P⟩
  map_add' x y := by funext G; simp
  map_smul' c v := by funext G; simp

theorem components (P : SYT s) (U : Mat d) (v : words k d) :
    component d P (tensor k U v) = monoidRep s d U (component d P v) :=
  funext (fun H => LetterAction.action U v H P)

theorem intertwine (P : SYT s) (i j : Fin d) (v : V k d) :
    component d P (vec k d (E k i j v)) =
      Casimir.unit s i j (component d P (vec k d v)) := by
  have h := (component d P).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (derivative i j v)
  change HasDerivAt (fun t => component d P
    (tensor k (curve (Matrix.single i j 1) t) (vec k d v))) (component d P _) 0 at h
  simp_rw [components] at h
  exact h.unique (CasimirTwist.vector_deriv _ _)

theorem trace_square (P : SYT s) (hd : height s ≤ d) (v : V k d) :
    component d P (vec k d ((∑ i : Fin d, ∑ j, E k i j * E k j i) v)) =
      Branching.casimirScalar (shapeIntegral s d) • component d P (vec k d v) := by
  have h := DFunLike.congr_fun (Casimir.quadratic s hd) (component d P (vec k d v))
  simp only [map_sum, LinearMap.sum_apply, Module.End.mul_apply, intertwine] at h ⊢
  exact h

theorem row_width (s : Shape k) (i : Fin d) : shapeWeight s d i ≤ width s := by
  by_contra! h
  obtain ⟨c,_,hc⟩ := (Partition.in_row s i _).mp h
  have hle : (col c).val < width s :=
    Finset.le_sup (f := fun p : Fin k × Fin k => p.2.val+1) c.property
  exact hle.ne hc

def scalar (s : Shape k) (d : ℕ) : ℝ :=
  ∑ i : Fin d, (shapeWeight s d i : ℝ) *
    (shapeWeight s d i + (d : ℝ) + 1 - 2 * (i.val + 1 : ℝ))

theorem scalar_eq (s : Shape k) (d : ℕ) :
    Branching.casimirScalar (shapeIntegral s d) = (scalar s d : ℂ) := by
  simp [scalar, shapeIntegral, Branching.casimirScalar]

theorem scalar_bound (s : Shape k) (hd : height s ≤ d) {w : ℕ} (hw : width s ≤ w) :
    scalar s d ≤ ((d : ℝ) + w) * k := by
  have hwgt : (∑ i, (shapeWeight s d i : ℝ)) = (k : ℝ) := by
    rw [← Nat.cast_sum, ← highest_weight s hd, weight_sum]
  rw [← hwgt, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h : (shapeWeight s d i : ℝ) ≤ w := by exact_mod_cast (row_width s i).trans hw
  rw [mul_comm ((d : ℝ) + w)]
  exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) i.val])
    (Nat.cast_nonneg _)

def trSq (k d : ℕ) : Module.End ℂ (V k d) := ∑ i : Fin d, ∑ j, E k i j * E k j i

theorem action (v : V k d) (l : SchurLabel k d) :
    Canonical.transform (vec k d (trSq k d v)) l =
      (scalar l.1 d : ℂ) * Canonical.transform (vec k d v) l := by
  obtain ⟨s,G,P⟩ := l
  have h := congrFun (trace_square P (height_le G) v) G
  rw [scalar_eq] at h
  exact h

/-- Third inequality in (F.3) as a quadratic-form bound on the width subspace. -/
theorem trace_bound (v : V k d) (w : ℕ)
    (hw : ∀ l : SchurLabel k d, w < width l.1 → Canonical.transform (vec k d v) l = 0) :
    (Coset.ip (vec k d v) (vec k d (trSq k d v))).re ≤
      ((d : ℝ) + w) * k * (Coset.ip (vec k d v) (vec k d v)).re := by
  rw [← Canonical.inner, ← Canonical.inner (vec k d v) (vec k d v)]
  simp only [Coset.ip, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [action]
  by_cases h : width l.1 ≤ w
  · rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_right (scalar_bound l.1 (height_le l.2.1) h)
      (Complex.normSq_nonneg _)
  · simp [hw l (lt_of_not_ge h)]

end FourierSchur.WordCasimir

end
end

-- Site Width
section

/-! # Lemma F.6, growth of width under a one-site operator

A state has width at most w iff, in every common orthonormal letter basis,
each word in its support contains each letter at most w times. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SiteWidth
open Tableaux SlotBlocks HighestWeight Collective WordCasimir
open scoped Classical Matrix

variable {k d w : ℕ} {s : Shape k}

def Width (w : ℕ) (v : V k d) : Prop :=
  ∀ l : SchurLabel k d, w < width l.1 → Canonical.transform (vec k d v) l = 0

def count (y : Word k d) (i : Fin d) := (Finset.univ.filter fun b => y b = i).card

theorem count_basis (G : SSYT s d) (P : SYT s) (y : Word k d)
    (hy : Canonical.basis ⟨s,G,P⟩ y ≠ 0) (i : Fin d) :
    count y i = weight G i := by
  obtain ⟨e,he⟩ := word_reindex G y (basis_support G P y hy)
  rw [count,weight,Finset.card_filter,Finset.card_filter]
  exact (Fintype.sum_equiv e _ _ (fun a => by simp [he])).symm

theorem weight_le_width (G : SSYT s d) (i : Fin d) : weight G i ≤ width s := by
  let f : ↥(Finset.univ.filter fun c : Cell s => G.val c = i) → Fin (width s) :=
    fun c => ⟨(col c.val).val,Finset.le_sup
      (f := fun z : Fin k × Fin k => z.2.val+1) c.val.property⟩
  have hf : Function.Injective f := by
    intro a b h
    have hc : col a.val = col b.val := Fin.ext (congrArg (@Fin.val (width s)) h)
    have hg : G.val a.val = G.val b.val := (Finset.mem_filter.mp a.property).2.trans
      (Finset.mem_filter.mp b.property).2.symm
    rcases lt_trichotomy (row a.val) (row b.val) with hr|hr|hr
    · exact ((G.property.2 _ _ hc hr).ne hg).elim
    · exact Subtype.ext (Subtype.ext (Prod.ext hr hc))
    · exact ((G.property.2 _ _ hc.symm hr).ne hg.symm).elim
  simpa only [weight,Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hf

theorem heavy_zero (x : words k d) (hx : ∀ l : SchurLabel k d,
    w < width l.1 → Canonical.transform x l = 0) (y : Word k d) (i : Fin d)
    (hi : w < count y i) : x y = 0 := by
  conv_lhs => rw [← Canonical.inversion x]
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  rintro ⟨s,G,P⟩ _
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases h : Canonical.basis ⟨s,G,P⟩ y = 0
  · rw [h,mul_zero]
  · have hw := hi.trans_le ((count_basis G P y h i).trans_le (weight_le_width G i))
    rw [hx ⟨s,G,P⟩ hw,zero_mul]

theorem heavy_row (s : Shape k) (hd : height s ≤ d) (hw : w < width s) :
    ∃ i : Fin d, w < shapeWeight s d i := by
  by_contra! h
  apply hw.not_ge
  apply Finset.sup_le
  intro z hz
  let c : Cell s := ⟨z,hz⟩
  let i := (highest s hd).val c
  exact ((Partition.in_row s i (col c).val).mpr ⟨c,rfl,rfl⟩).trans_le (h i)

theorem highest_zero (x : words k d) (hd : height s ≤ d) (hw : w < width s)
    (hx : ∀ y : Word k d, ∀ i, w < count y i → x y = 0) (P : SYT s) :
    S k d x ⟨s,highest s hd,P⟩ = 0 := by
  obtain ⟨i,hi⟩ := heavy_row s hd hw
  let H := highest s hd
  have he : Coset.ip (Canonical.basis ⟨s,H,P⟩) x = S k d x ⟨s,H,P⟩ :=
    SchurBasis.schur_entry _ Canonical.vectors (SchurAssembly.irreps _)
      (Canonical.complete k) _ _
  change S k d x ⟨s,H,P⟩ = 0
  rw [← he]
  apply Finset.sum_eq_zero
  intro y _
  by_cases h : Canonical.basis ⟨s,H,P⟩ y = 0
  · simp [h]
  · have hc := count_basis H P y h i
    dsimp only [H] at hc
    rw [highest_weight] at hc
    rw [hx y i (hi.trans_eq hc.symm),mul_zero]

theorem width_iff (w : ℕ) (v : V k d) :
    Width w v ↔ ∀ (U : unitary (Mat d)) (y : Word k d) (i : Fin d),
      w < count y i → tensor k U.val (vec k d v) y = 0 := by
  constructor
  · intro h U
    exact heavy_zero _ (LetterAction.width_preserved U.val _ w h)
  · intro h
    rintro ⟨s,G,P⟩ hw
    let H := highest s (height_le G)
    have hh (T : DoubleCentralizer.Operator k d) (hT : T ∈ DoubleCentralizer.unitarySpan k d) :
        S k d (T (vec k d v)) ⟨s,H,P⟩ = 0 := by
      unfold DoubleCentralizer.unitarySpan at hT
      induction hT using Submodule.span_induction with
      | mem T hT =>
        obtain ⟨U,rfl⟩ := hT
        exact highest_zero _ (height_le G) hw (h U) P
      | zero => simp
      | add _ _ _ _ ha hb => simp [ha,hb]
      | smul _ _ _ ha => simp [ha]
    have he := hh _ (UnitaryIrrep.copyUnit_mem H G)
    change readBlock H (S k d (liftBlock H (readBlock G (S k d (vec k d v))))) P = 0 at he
    rw [apply_lift, read_self] at he
    exact he

def probe (r : Fin k → Fin d → ℂ) (v : V k d) : ℂ :=
  ∑ y : Word k d, (∏ a, r a (y a)) * vec k d v y

theorem probe_ket (r : Fin k → Fin d → ℂ) (x : Word k d) :
    probe r (ket x) = ∏ a, r a (x a) := by
  simp [probe,ket,vec,Finsupp.single_apply]

theorem probe_site (r : Fin k → Fin d → ℂ) (v : V k d) (a : Fin k) (i j : Fin d) :
    probe r (site a i j v) =
      r a i * probe (Function.update r a (Pi.single j 1)) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp [probe]
  | add x y hx hy =>
    have ha (r : Fin k → Fin d → ℂ) (u v : V k d) :
        probe r (u+v) = probe r u + probe r v := by
      simp [probe,mul_add,Finset.sum_add_distrib]
    rw [map_add,ha,hx,hy,ha,mul_add]
  | single x c =>
    have hs (r : Fin k → Fin d → ℂ) (u : V k d) :
        probe r (c • u) = c * probe r u := by
      simp [probe,Finset.mul_sum,mul_left_comm]
    have he : Finsupp.single x c = c • ket x := by simp [ket,Finsupp.smul_single]
    rw [he,map_smul,hs,hs,mul_left_comm (r a i),site_ket,probe_ket]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),Function.update_self,Pi.single_apply]
    split_ifs with h g
    · rw [probe_ket,← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
        Function.update_self,one_mul]
      congr 1
      apply Finset.prod_congr rfl
      intro b hb
      rw [Function.update_of_ne (Finset.mem_erase.mp hb).1,
        Function.update_of_ne (Finset.mem_erase.mp hb).1]
    · exact (g h.symm).elim
    · exact (h (Eq.symm (by assumption))).elim
    · simp [probe]

theorem probe_expand (v : V k d) (r : Fin k → Fin d → ℂ)
    (U : Mat d) (c : Fin k → Fin d → ℂ)
    (hc : ∀ a j, ∑ i, c a i * U i j = r a j) :
    probe r v = ∑ y : Word k d, (∏ a, c a (y a)) * tensor k U (vec k d v) y := by
  simp only [tensor,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Matrix.of_apply,
    Branching.tensorPower,Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold probe
  apply Finset.sum_congr rfl
  intro x _
  simp only [← mul_assoc,← Finset.sum_mul, ← Finset.prod_mul_distrib]
  congr 1
  simp_rw [← hc]
  rw [Fintype.prod_sum]

theorem probe_zero {v : V k d} (hv : Width w v) (U : unitary (Mat d))
    (r : Fin k → Fin d → ℂ) (A : Finset (Fin k)) (i : Fin d)
    (ha : w < A.card) (hr : ∀ a ∈ A, r a = U.val i) : probe r v = 0 := by
  let c (a : Fin k) : Fin d → ℂ :=
    if a ∈ A then Pi.single i 1 else Matrix.vecMul (r a) U.valᴴ
  have hc (a : Fin k) (j : Fin d) : ∑ b, c a b * U.val b j = r a j := by
    change (Matrix.vecMul (c a) U.val) j = _
    by_cases h : a ∈ A
    · simp [c,h,hr a h,Matrix.vecMul,dotProduct,Pi.single_apply]
    · rw [show c a = _ from if_neg h,Matrix.vecMul_vecMul,
        show U.valᴴ * U.val = 1 from U.property.1,Matrix.vecMul_one]
  rw [probe_expand v r U.val c hc]
  apply Finset.sum_eq_zero
  intro y _
  by_cases h : A ⊆ Finset.univ.filter fun a => y a = i
  · have hy : w < count y i := ha.trans_le (Finset.card_le_card h)
    rw [(width_iff _ _).mp hv U y i hy,mul_zero]
  · obtain ⟨a,ha,hy⟩ := Finset.not_subset.mp h
    have hn : y a ≠ i := fun e => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (show c a (y a) = 0 by
      simp [c,ha,hn]),zero_mul]

theorem site_width {v : V k d} (hv : Width w v) (a : Fin k) (i j : Fin d) :
    Width (w+1) (site a i j v) := by
  apply (width_iff _ _).mpr
  intro U y b hy
  let r (p : Fin k) := U.val (y p)
  change probe r (site a i j v) = 0
  rw [probe_site]
  suffices h : probe (Function.update r a (Pi.single j 1)) v = 0 by rw [h,mul_zero]
  let A := Finset.univ.filter fun p => y p = b
  apply probe_zero hv U _ (A.erase a) b
  · change w+1 < A.card at hy
    by_cases h : a ∈ A
    · rw [Finset.card_erase_of_mem h]
      omega
    · rw [Finset.erase_eq_of_notMem h]
      omega
  · intro p hp
    rw [Function.update_of_ne (Finset.mem_erase.mp hp).1]
    exact congrArg U.val (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2

theorem masked_width {v : V k d} (hv : Width w v) (p : Fin k → ℂ) (i j : Fin d) :
    Width (w+1) ((∑ a, p a • site a i j) v) := by
  intro l hl
  change S k d (vec k d ((∑ a, p a • site a i j) v)) l = 0
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    Finset.sum_apply,Pi.smul_apply]
  apply Finset.sum_eq_zero
  intro a _
  exact congrArg (p a • ·) (site_width hv a i j l hl) |>.trans (smul_zero _)

section Restriction

abbrev Outside (s : Finset (Fin k)) (d : ℕ) := ↥(sᶜ : Finset (Fin k)) → Fin d

def wordEquiv (s : Finset (Fin k)) : Word k d ≃ Outside s d × Word s.card d where
  toFun y := (fun a => y a.val,fun i => y (s.orderIsoOfFin rfl i).val)
  invFun z a := if h : a ∈ s then z.2 ((s.orderIsoOfFin rfl).symm ⟨a,h⟩)
    else z.1 ⟨a,Finset.mem_compl.mpr h⟩
  left_inv y := by
    funext a
    dsimp only
    split
    · rw [OrderIso.apply_symm_apply]
    · rfl
  right_inv z := by
    apply Prod.ext
    · funext a
      exact dif_neg (Finset.mem_compl.mp a.property)
    · funext i
      dsimp only
      rw [dif_pos (s.orderIsoOfFin rfl i).property]
      exact congrArg z.2 ((s.orderIsoOfFin rfl).symm_apply_apply i)

def subword (s : Finset (Fin k)) (v : V k d) (x : Outside s d) : V s.card d :=
  (vec s.card d).symm (fun z => vec k d v ((wordEquiv s).symm (x,z)))

theorem subword_apply (s : Finset (Fin k)) (v : V k d) (x : Outside s d)
    (z : Word s.card d) :
    vec s.card d (subword s v x) z = vec k d v ((wordEquiv s).symm (x,z)) := by
  rw [subword, LinearEquiv.apply_symm_apply]

def restricted (s : Finset (Fin k)) (x : Outside s d) (r : Fin s.card → Fin d → ℂ)
    (a : Fin k) : Fin d → ℂ :=
  if h : a ∈ s then r ((s.orderIsoOfFin rfl).symm ⟨a,h⟩)
  else Pi.single (x ⟨a,Finset.mem_compl.mpr h⟩) 1

theorem restricted_at (s : Finset (Fin k)) (x : Outside s d)
    (r : Fin s.card → Fin d → ℂ) (i : Fin s.card) :
    restricted s x r (s.orderIsoOfFin rfl i).val = r i := by
  rw [restricted,dif_pos (s.orderIsoOfFin rfl i).property]
  exact congrArg r ((s.orderIsoOfFin rfl).symm_apply_apply i)

theorem restricted_prod (s : Finset (Fin k)) (x : Outside s d)
    (r : Fin s.card → Fin d → ℂ) (y : Word k d) :
    (∏ a, restricted s x r a (y a)) =
      if (wordEquiv s y).1 = x then ∏ i, r i ((wordEquiv s y).2 i) else 0 := by
  split
  · rename_i h
    have hh : (∏ a ∈ sᶜ, restricted s x r a (y a)) = 1 := by
      apply Finset.prod_eq_one
      intro a ha
      rw [restricted,dif_neg (Finset.mem_compl.mp ha)]
      have he : y a = x ⟨a,ha⟩ := congrFun h ⟨a,ha⟩
      rw [Pi.single_apply, if_pos he]
    rw [← Finset.prod_mul_prod_compl s,hh,mul_one,← Finset.prod_coe_sort,
      ← Equiv.prod_comp (s.orderIsoOfFin rfl).toEquiv]
    exact Finset.prod_congr rfl fun i _ => congrArg (fun f => f (y (s.orderIsoOfFin rfl i)))
      (restricted_at s x r i)
  · rename_i h
    obtain ⟨a,ha⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ a.val)
    rw [restricted,dif_neg (Finset.mem_compl.mp a.property),Pi.single_apply]
    exact if_neg ha

theorem probe_subword (s : Finset (Fin k)) (v : V k d) (x : Outside s d)
    (r : Fin s.card → Fin d → ℂ) :
    probe (restricted s x r) v = probe r (subword s v x) := by
  unfold probe
  rw [← Equiv.sum_comp (wordEquiv s).symm,Fintype.sum_prod_type]
  simp only [restricted_prod,Equiv.apply_symm_apply,ite_mul,zero_mul,subword_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

theorem subword_width {v : V k d} (hv : Width w v) (s : Finset (Fin k)) (x : Outside s d) :
    Width w (subword s v x) := by
  apply (width_iff _ _).mpr
  intro U y b hy
  let r (p : Fin s.card) := U.val (y p)
  change probe r (subword s v x) = 0
  rw [← probe_subword]
  let A := Finset.univ.filter fun p => y p = b
  let e (i : Fin s.card) := (s.orderIsoOfFin rfl i).val
  have he : Function.Injective e := fun _ _ h => (s.orderIsoOfFin rfl).injective (Subtype.ext h)
  apply probe_zero hv U _ (A.image e) b
  · rw [Finset.card_image_of_injective _ he]
    exact hy
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact (restricted_at s x r i).trans (congrArg U.val (Finset.mem_filter.mp hi).2)

end Restriction
end FourierSchur.SiteWidth

end
end
