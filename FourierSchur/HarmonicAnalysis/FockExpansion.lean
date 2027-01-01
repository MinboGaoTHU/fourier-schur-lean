import FourierSchur.MainResults.TransformDefinitions
import FourierSchur.MatrixMultiplication.RationalRank
import FourierSchur.Fourier.CosetCircuits
import FourierSchur.CircuitPrimitives.ElementarySeries
import FourierSchur.HarmonicAnalysis.HermiteState
import FourierSchur.Interactions.PhaseLogBounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import FourierSchur.Foundations.FreeWords
import FourierSchur.Discretization.GridGroverInput
import FourierSchur.Foundations.Encodings
import FourierSchur.Synthesis.EffectiveLibrary
import FourierSchur.Interactions.TwistSites

-- Fock Expansion
section

/-! # Term count and real coefficients of the commutator in Lemma 7.2
Multiplicity is retained in this expansion, including possible cancellations.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockExpansion

open FourierSchur.Fock FourierSchur.Collective FourierSchur.FockCoupling FourierSchur.FockLie

section General
variable {R : Type*} [Ring R]

/-- A single Lie monomial in the permitted generator family. -/
inductive Monomial (P : R → Prop) : ℕ → R → Prop
  | gen {x : R} (h : P x) : Monomial P 1 x
  | comm {x y : R} {d e : ℕ} (h : Monomial P d x) (k : Monomial P e y) :
      Monomial P (d + e) (bracket x y)

def Signed (P : R → Prop) (d : ℕ) (x : R) : Prop :=
  Monomial P d x ∨ Monomial P d (-x)

variable {P : R → Prop} {d e m n : ℕ} {x y : R}

theorem Signed.neg (h : Signed P d x) : Signed P d (-x) := by
  simpa only [Signed, neg_neg, or_comm] using h

theorem Signed.comm (h : Signed P d x) (k : Signed P e y) :
    Signed P (d + e) (bracket x y) := by
  rcases h with h|h <;> rcases k with k|k
  · exact Or.inl (h.comm k)
  · exact Or.inr (by simpa [bracket, sub_eq_add_neg, add_comm] using h.comm k)
  · exact Or.inr (by simpa [bracket, sub_eq_add_neg, add_comm] using h.comm k)
  · exact Or.inl (by simpa [bracket, sub_eq_add_neg, add_comm] using h.comm k)

variable [Algebra ℂ R]

def Expansion (P : R → Prop) (d n : ℕ) (x : R) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (f : I → R),
    Fintype.card I = n ∧ (∀ i, Signed P d (f i)) ∧ x = (κ ^ d) • ∑ i, f i

theorem Expansion.gen (h : P x) : Expansion P 1 1 (κ • x) := by
  refine ⟨Unit, inferInstance, fun _ => x, by simp, fun _ => Or.inl (.gen h), ?_⟩
  simp

theorem Expansion.add (h : Expansion P d m x) (k : Expansion P d n y) :
    Expansion P d (m+n) (x+y) := by
  obtain ⟨I, iI, f, rfl, hf, rfl⟩ := h
  obtain ⟨J, iJ, g, rfl, hg, rfl⟩ := k
  refine ⟨I ⊕ J, inferInstance, Sum.elim f g, Fintype.card_sum, ?_, ?_⟩
  · rintro (i|j)
    · exact hf i
    · exact hg j
  · rw [Fintype.sum_sum_type, smul_add]
    rfl

theorem Expansion.neg (h : Expansion P d m x) : Expansion P d m (-x) := by
  obtain ⟨I, iI, f, rfl, hf, rfl⟩ := h
  refine ⟨I, iI, fun i => -f i, rfl, fun i => (hf i).neg, ?_⟩
  rw [Finset.sum_neg_distrib, smul_neg]

theorem Expansion.sub (h : Expansion P d m x) (k : Expansion P d n y) :
    Expansion P d (m+n) (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem Expansion.comm (h : Expansion P d m x) (k : Expansion P e n y) :
    Expansion P (d+e) (m*n) (bracket x y) := by
  obtain ⟨I, iI, f, rfl, hf, rfl⟩ := h
  obtain ⟨J, iJ, g, rfl, hg, rfl⟩ := k
  refine ⟨I × J, inferInstance, fun p => bracket (f p.1) (g p.2), Fintype.card_prod _ _,
    fun p => (hf p.1).comm (hg p.2), ?_⟩
  rw [bracket_scales, pow_add, bracket_sum_left, Fintype.sum_prod_type]
  simp only [bracket_sum_right]

end General

variable {S : Type*} {g r : ℕ}

def Allowed (A B : FockCoupling.Units S g r) (x : Op (Register S g r)) : Prop :=
  ∃ a p c, x = pulse A a p c ∨ x = pulse B a p c

theorem quadratic {A : FockCoupling.Units S g r} {P : Op (Register S g r) → Prop}
    (h : ∀ a p c, P (pulse A a p c)) :
    Expansion P 2 8
      (bracket (realPart A false) (realPart A true) - bracket (imagPart A false) (imagPart A true)) ∧
    Expansion P 2 8
      (bracket (realPart A false) (imagPart A true) + bracket (imagPart A false) (realPart A true)) := by
  have hr (a : Bool) : Expansion P 1 2 (realPart A a) := by
    rw [FourierSchur.FockLie.realPart, smul_add]
    exact (Expansion.gen (h a false true)).add (Expansion.gen (h a true false))
  have hi (a : Bool) : Expansion P 1 2 (imagPart A a) := by
    rw [FourierSchur.FockLie.imagPart, smul_sub]
    exact (Expansion.gen (h a false false)).sub (Expansion.gen (h a true true))
  exact ⟨((hr false).comm (hr true)).sub ((hi false).comm (hi true)),
    ((hr false).comm (hi true)).add ((hi false).comm (hr true))⟩

theorem quartic_expansion (A B : FockCoupling.Units S g r) :
    Expansion (Allowed A B) 4 128 ((-Complex.I) • interaction A B) := by
  have hA := quadratic (A := A) (P := Allowed A B)
    (fun a p c => ⟨a,p,c,Or.inl rfl⟩)
  have hB := quadratic (A := B) (P := Allowed A B)
    (fun a p c => ⟨a,p,c,Or.inr rfl⟩)
  rw [degree_four, quartic]
  exact (hA.2.comm hB.1).sub (hA.1.comm hB.2)

/-- The number 128 is independent of the group size, word lengths and alphabet.
Each signed term is a fourfold Lie monomial with coefficient ±1/64. -/
theorem bounded_real_combination (A B : FockCoupling.Units S g r) :
    ∃ (I : Type) (_ : Fintype I) (f : I → Op (Register S g r)),
      Fintype.card I = 128 ∧ (∀ i, Signed (Allowed A B) 4 (f i)) ∧
      (-Complex.I) • interaction A B = (64:ℂ)⁻¹ • ∑ i, f i := by
  obtain ⟨I, iI, f, hI, hf, hx⟩ := quartic_expansion A B
  rw [κ_fourth] at hx
  exact ⟨I, iI, f, hI, hf, hx⟩

end FourierSchur.FockExpansion

end
end

-- Numerical
section

/-! Numerical corollaries in §1.1. The construction of the uniform circuit
families remains an explicit hypothesis. The rational rank bound is proved. -/
set_option autoImplicit false
open FourierSchur.GateBounds FourierSchur.Tableaux FourierSchur.Recursion
open FourierSchur.Main
namespace FourierSchur.Numerical

theorem numerical_bounds (h : Theorem_1_1)
    {η : ℝ} (hη : 0 < η) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n d w : ℕ, ∀ ε : ℝ,
      2 ≤ n → 2 ≤ d → 1 ≤ w → 0 < ε → ε ≤ 1/10 →
        (full data n).both ((n:ℝ)^(9/8 + η) * (C * Real.log (2*n/ε)^c)) ε ∧
        (narrow data n w).both (weight (1/4+η) n w * (C * Real.log (2*n/ε)^c)) ε ∧
        (short data n w).both (weight (1/4+η) n w * (C * Real.log (2*n/ε)^c)) ε ∧
        (schur data n d).both (((n:ℝ)*bits d + weight (1/4+η) n d) *
          (C * Real.log (2*n/ε)^c)) ε := by
  exact Main.numerical_bounds h NineQuarters.nine_quarters hη

end FourierSchur.Numerical

end

-- Bridge
section

/-! Relating Definition 2.1 to the actual encoded Schur task and composing
the three stages on its precise input support. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Model FourierSchur.GateBounds
open FourierSchur.Physical FourierSchur.Recursion
namespace FourierSchur.Bridge

variable {n d a : ℕ} {b g ε : ℝ}

def ideal (n d : ℕ) : Source n d →ₗᵢ[ℂ] Register n d :=
  (Target n d).subtypeₗᵢ.comp (Physical.unitary n d).toLinearIsometry

theorem encoded (x : Source n d) : (schur Main.data n d).valid x.val (ideal n d x) :=
  (Physical.valid_iff FourierCode.code).mpr ⟨x.property,rfl⟩

theorem clean_iff (C : Circuit ((SchurCode.code n d).wires + a)) :
    CleanImplements C (Source n d) (ideal n d) ε ↔
    ∀ x y : Register n d, (schur Main.data n d).valid x y → ‖x‖ = 1 →
      ‖run C (clean _ a x) - clean _ a y‖ ≤ ε := by
  constructor
  · intro h x y hxy hx
    obtain ⟨hx',rfl⟩ := (Physical.valid_iff FourierCode.code).mp hxy
    exact h ⟨x,hx'⟩ hx
  · intro h x hx
    exact h _ _ (encoded x) hx

theorem schur_iff :
    (schur Main.data n d).has b ε ↔
    ∃ a : ℕ, ∃ C : Circuit ((SchurCode.code n d).wires + a),
      (C.length : ℝ) ≤ b ∧ CleanImplements C (Source n d) (ideal n d) ε := by
  constructor
  · rintro ⟨a,C,hc,h⟩
    exact ⟨a,C,hc,(clean_iff (n := n) (d := d) C).mpr h⟩
  · rintro ⟨a,C,hc,h⟩
    exact ⟨a,C,hc,(clean_iff (n := n) (d := d) C).mp h⟩

theorem algorithm_4_1 {b₁ b₂ : ℝ}
    (J F : Source n d →ₗᵢ[ℂ] Space ((SchurCode.code n d).wires + a))
    (C : Circuit ((SchurCode.code n d).wires + a))
    (hJ : Within ((clean _ a).comp (Source n d).subtypeₗᵢ) J b₁ (ε/3))
    (hF : Implements C J F (ε/3))
    (hD : Within F ((clean _ a).comp (ideal n d)) b₂ (ε/3)) :
    (schur Main.data n d).both ((C.length : ℝ) + (b₁+b₂)) ε := by
  obtain ⟨A,B,hc,h,_,_⟩ := Coset.schur_circuit C hJ hF hD
  exact GateBounds.reverse (schur_iff.mpr ⟨a,A ++ C ++ B,hc,h⟩)

/-- The sufficient hypotheses are the node compiler, two parity circuits
and a one-call Schur decoder. Only the numerical composition is automatic. -/
theorem combine {p B : ℝ}
    (nodes : Reduces (fun m v => (narrow Main.data m v).has) n p B (localError n ε p))
    (parity : SignReduction.SignedCircuits (FourierCode.code n) (n * B))
    (decode : ∀ d g, 2 ≤ d → (short Main.data n d).has g (ε/3) →
      (schur Main.data n d).has (g + n*(bits d:ℝ)*B) ε) :
    Local Main.data n p ε B :=
  ⟨nodes, fun _ _ _ h => SignReduction.reduce parity h, decode⟩

end FourierSchur.Bridge

end
end

-- Refinement Pad Coeff
section

/-! # Lemma 3.1. Invariance of positive refinement coefficients under padding

Only equality of the original letters, and the original axial distances,
enter the conditional probabilities. Each fresh letter forms a singleton
strip. The argument includes the empty prefix. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RefinementPad
open Tableaux StripLaw Finset

variable {k n d : ℕ} {s : Shape k} {u : Shape n}
  {G : SSYT s d} {G' : SSYT u (d+n)} {T : SYT s} {T' : SYT u}

theorem beyond (hn : k ≤ n) (j : Fin n) (hj : j ∉ Set.range (Fin.castLE hn)) :
    k ≤ j.val := by
  by_contra! he
  exact hj ⟨⟨j.val,he⟩,rfl⟩

theorem tails_singleton (hunique : ∀ i j : Fin n, k ≤ i.val →
    letters G' i = letters G' j → i = j) (i : Fin n) (hi : k ≤ i.val) :
    tails G' i = {i} := by
  ext j
  simp only [tails,mem_filter,mem_univ,true_and,mem_singleton]
  exact ⟨fun h => (hunique i j hi h.2).symm,fun e => e.symm ▸ ⟨le_rfl,rfl⟩⟩

theorem step_singleton (hT : Refines G' T') (hunique : ∀ i j : Fin n, k ≤ i.val →
    letters G' i = letters G' j → i = j) (i : Fin n) (hi : k ≤ i.val) : step G' T' i = 1 := by
  rw [step_positions G' T' hT i,tails_singleton hunique i hi]
  have hem : (univ.filter fun j => i < j ∧ letters G' i = letters G' j) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨_,hlt,he⟩ := mem_filter.mp hj
    exact hlt.ne (hunique i j hi he)
  rw [hem]
  simp

theorem prefix_separate (hn : k ≤ n)
    (hunique : ∀ i j : Fin n, k ≤ i.val → letters G' i = letters G' j → i = j)
    (i : Fin k) (j : Fin n) (hj : k ≤ j.val) :
    letters G' (Fin.castLE hn i) ≠ letters G' j := by
  intro e
  have he := hunique j _ hj e.symm
  rw [he] at hj
  exact (not_lt_of_ge hj) i.isLt

theorem tails_image (hn : k ≤ n)
    (heq : ∀ i j : Fin k, letters G' (Fin.castLE hn i) =
      letters G' (Fin.castLE hn j) ↔ letters G i = letters G j)
    (hunique : ∀ i j : Fin n, k ≤ i.val → letters G' i = letters G' j → i = j)
    (i : Fin k) : tails G' (Fin.castLE hn i) = (tails G i).image (Fin.castLE hn) := by
  ext j
  by_cases hj : j ∈ Set.range (Fin.castLE hn)
  · obtain ⟨p,rfl⟩ := hj
    simp only [tails,mem_filter,mem_univ,true_and,mem_image,(Fin.castLE_injective hn).eq_iff,
      exists_eq_right,heq,Fin.le_def,Fin.val_castLE]
  · have he := prefix_separate hn hunique i j (beyond hn j hj)
    simp only [tails,mem_filter,mem_univ,true_and,he,and_false,mem_image]
    exact iff_of_false id (fun ⟨p,_,hp⟩ => hj ⟨p,hp⟩)

theorem step_prefix (hn : k ≤ n) (hT : Refines G T) (hT' : Refines G' T')
    (heq : ∀ i j : Fin k, letters G' (Fin.castLE hn i) =
      letters G' (Fin.castLE hn j) ↔ letters G i = letters G j)
    (hunique : ∀ i j : Fin n, k ≤ i.val → letters G' i = letters G' j → i = j)
    (haxial : ∀ i j : Fin k, axial T' (Fin.castLE hn i) (Fin.castLE hn j) = axial T i j)
    (i : Fin k) : step G T i = step G' T' (Fin.castLE hn i) := by
  rw [step_positions G T hT,step_positions G' T' hT',tails_image hn heq hunique,
    card_image_of_injective _ (Fin.castLE_injective hn),prod_filter,prod_filter]
  congr 1
  apply Fintype.prod_of_injective (Fin.castLE hn) (Fin.castLE_injective hn)
  · intro j hj
    simp [prefix_separate hn hunique i j (beyond hn j hj)]
  · intro j
    simp only [heq,Strip.factor,haxial,Fin.lt_def,Fin.val_castLE]

theorem coeff_general {R : YoungSystem k} {R' : YoungSystem n} (hn : k ≤ n)
    {G : SSYT s d} {G' : SSYT u (d+n)} {T : SYT s} {T' : SYT u}
    (v : Positive R G) (w : Positive R' G') (href : Refines G T ↔ Refines G' T')
    (heq : ∀ i j : Fin k, letters G' (Fin.castLE hn i) =
      letters G' (Fin.castLE hn j) ↔ letters G i = letters G j)
    (hunique : ∀ i j : Fin n, k ≤ i.val → letters G' i = letters G' j → i = j)
    (haxial : ∀ i j : Fin k, axial T' (Fin.castLE hn i) (Fin.castLE hn j) = axial T i j) :
    w.coeff T' = v.coeff T := by
  by_cases ht : Refines G T
  · rw [coefficient_product w T' (href.mp ht),coefficient_product v T ht]
    symm
    apply Fintype.prod_of_injective (Fin.castLE hn) (Fin.castLE_injective hn)
    · intro j hj
      rw [step_singleton (href.mp ht) hunique j (beyond hn j hj),Real.sqrt_one]
    · intro i
      rw [step_prefix hn ht (href.mp ht) heq hunique haxial]
  · rw [v.support T ht,w.support T' (mt href.mpr ht)]

end FourierSchur.RefinementPad

end
end

-- Gaussian Deficit
section

/-! # Appendix E.1. Loss of norm under the Gaussian encoder -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory
open scoped Real
namespace FourierSchur.GaussianDeficit
open FourierSchur.Grid FourierSchur.GridGaussian FourierSchur.GridOperators
open FourierSchur.GridFourier FourierSchur.MPSCoordinates

theorem derivative (x : ℝ) : HasDerivAt gaussian (-(x • gaussian x)) x := by
  have h := ((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp.ofReal_comp).div_const
    (√(√π):ℂ)
  convert! h using 1
  unfold gaussian envelope
  simp only [Complex.real_smul, Pi.neg_apply, Pi.pow_apply]
  push_cast
  ring

theorem continuous_gaussian : Continuous gaussian := by
  exact continuous_iff_continuousAt.mpr (fun x => (derivative x).continuousAt)

theorem gaussian_integrable : Integrable (fun x => ‖gaussian x‖^2) :=
  .of_integral_ne_zero (by rw [gaussian_norm_integral]; exact one_ne_zero)

theorem gaussian_lp : MemLp gaussian 2 volume :=
  (memLp_two_iff_integrable_sq_norm continuous_gaussian.aestronglyMeasurable).mpr
    gaussian_integrable

theorem moment_bound (x : ℝ) : ‖x • gaussian x‖^2 ≤ 2 * reference x := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,gaussian_norm_sq,reference,← mul_div_assoc,
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hx : x^2 ≤ 2 * Real.exp (x^2/2) := by linarith [Real.add_one_le_exp (x^2/2)]
  refine (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x]))
    (by norm_num)

theorem moment_integral :
    Integrable (fun x : ℝ => ‖x • gaussian x‖^2) ∧
      (∫ x : ℝ, ‖x • gaussian x‖^2) ≤ 4 := by
  have hr : Integrable reference := .of_integral_ne_zero (by rw [reference_integral]; norm_num)
  have hc : AEStronglyMeasurable (fun x : ℝ => ‖x • gaussian x‖^2) volume :=
    ((continuous_id.smul continuous_gaussian).norm.pow 2).aestronglyMeasurable
  have hi : Integrable (fun x : ℝ => ‖x • gaussian x‖^2) :=
    (hr.const_mul 2).mono' hc (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact moment_bound x)
  refine ⟨hi,(integral_mono hi (hr.const_mul 2) moment_bound).trans ?_⟩
  rw [integral_const_mul,reference_integral]
  norm_num

theorem projection_error (N : ℕ) [NeZero N] (hN : Even N) :
    √(energy (gaussian - projected N gaussian)) ≤ 3 * spacing N := by
  let h := spacing N
  have hp : 0 < h := spacing_pos N
  have hg : Continuous (fun x : ℝ => -(x • gaussian x)) :=
    (continuous_id.smul continuous_gaussian).neg
  have hi : Integrable (fun x : ℝ => ‖-(x • gaussian x)‖^2) := by
    simp only [norm_neg]
    exact moment_integral.1
  have he := reconstruction_error hp (N/2) (spacing_radius hN) hg derivative
    gaussian_integrable hi moment_integral.1
  simp only [norm_neg] at he
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  unfold energy projected
  rw [signed_image hN]
  refine he.trans ?_
  have hπ : 1 ≤ π^2 := by nlinarith [Real.two_le_pi]
  have h₁ : (∫ x : ℝ, ‖x • gaussian x‖^2) / (π/h)^2 ≤ 4 * h^2 := by
    rw [div_pow,div_div_eq_mul_div]
    exact (div_le_self (by positivity) hπ).trans
      (mul_le_mul_of_nonneg_right moment_integral.2 (sq_nonneg _))
  change _ ≤ (3*h)^2
  linarith [mul_le_mul_of_nonneg_left moment_integral.2 (sq_nonneg h),sq_nonneg h]

theorem sample_norm (N : ℕ) [NeZero N] (hN : Even N) :
    |1 - ‖E N ℂ (gaussian_lp.toLp gaussian)‖| ≤ 3 * spacing N := by
  let v := gaussian_lp.toLp gaussian
  have hv : ‖v‖ = 1 := by
    have h : ‖v‖^2 = 1 := by
      rw [← lp_energy, energy_ae gaussian_lp.coeFn_toLp]
      exact gaussian_norm_integral
    nlinarith [norm_nonneg v]
  let T := E N ℂ
  have ht : ‖T v‖ ≤ 1 := by
    exact hv ▸ sample_bound N v
  have hu : ‖ContinuousLinearMap.adjoint T (T v)‖ ≤ ‖T v‖ := by
    refine ((ContinuousLinearMap.adjoint T).le_opNorm _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) (E_contraction N ℂ)
  have hd := (reconstruction_norm N v gaussian_lp.coeFn_toLp).trans_le (projection_error N hN)
  change |1 - ‖T v‖| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr ht)]
  have hl := (abs_le.mp (abs_norm_sub_norm_le (ContinuousLinearMap.adjoint T (T v)) v)).1
  change ‖ContinuousLinearMap.adjoint T (T v) - v‖ ≤ _ at hd
  linarith

theorem lineSample_eq (m : ℕ) (h : ℝ) (j : ℕ) :
    GridWindow.lineSample m h j = encode h gaussian ((j:ℤ) - m) := by
  rw [GridWindow.lineSample, GridWindow.index, encode,Complex.real_smul,Complex.ofReal_inv]

/-- Signed residues and consecutive cell labels differ only by the
physical high-bit flip. -/
theorem line_deficit (p : ℕ) (hp : 0 < p) :
    |1 - ‖line p (GridWindow.lineSample (2^p/2) (spacing (2^p)))‖| ≤ 3 * spacing (2^p) := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hN : Even ((2:ℕ)^(p+1)) := ⟨2^p,by rw [pow_succ]; omega⟩
  let h := spacing (2^(p+1))
  let v := gaussian_lp.toLp gaussian
  have hv : (E (2^(p+1)) ℂ v) = WithLp.toLp 2 (fun i => encode h gaussian (signed i)) := by
    apply PiLp.ext
    exact E_representative _ v gaussian_lp.coeFn_toLp
  obtain ⟨c,_,hc⟩ := signed_line p (encode h gaussian)
  have he : ‖line (p+1) (GridWindow.lineSample (2^(p+1)/2) h)‖ =
      ‖E (2^(p+1)) ℂ v‖ := by
    rw [← (Model.run c).norm_map]
    rw [show GridWindow.lineSample (2^(p+1)/2) h =
      (fun i : ℕ => encode h gaussian ((i:ℤ) - ((2^(p+1)/2:ℕ):ℤ))) from
        funext (lineSample_eq _ h),hc]
    rw [hv,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.norm_sq_eq,
      PiLp.norm_sq_eq_of_L2]
    exact Fintype.sum_equiv (BinaryQFT.label (p+1)) _ _ (fun _ => rfl)
  rw [he]
  exact sample_norm _ hN

theorem spacing_parameters (κ : ℕ) (hκ : 2 ≤ κ) :
    tolerance κ ≤ spacing (2^(2*κ)) ∧ spacing (2^(2*κ)) ≤ 1 := by
  have hn : (16:ℝ) ≤ 2^(2*κ) :=
    (show (16:ℝ) ≤ 2^4 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hs : spacing (2^(2*κ))^2 = 2*π/2^(2*κ) := by
    unfold spacing
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  constructor
  · rw [← sq_le_sq₀ (tolerance_pos _).le (spacing_pos _).le,hs,tolerance,inv_pow,
      ← pow_mul,Nat.mul_comm,← one_div]
    exact div_le_div_of_nonneg_right (by linarith [Real.two_le_pi]) (by positivity)
  · rw [← sq_le_sq₀ (spacing_pos _).le zero_le_one,hs,one_pow,div_le_iff₀ (by positivity)]
    linarith [Real.pi_le_four]

end FourierSchur.GaussianDeficit

end
end

-- MPS
section

/-! # E.1. State preparation for truncated polynomial grids

The compiler produces a circuit over one- and two-qubit unitaries only.
It has no ancillas. The error estimates charge normalization as well as
the discrete approximation. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.MPS
open FourierSchur.Model FourierSchur.MPSCore FourierSchur.MPSCoordinates Polynomial
open FourierSchur.ExactThree (ket zeroBits)

def lineCost (p d : ℕ) := (p+1) * (4*(3*(d+1)+2))^8

def planeCost (p d : ℕ) := (p+p+1) * (4*(3*(d+1)^2+2))^8

def linePoly (a b : ℕ) (P : ℂ[X]) (j : ℕ) : ℂ :=
  if a ≤ j ∧ j < b then P.eval (j:ℂ) else 0

def planePoly (a b : ℕ) (P : (ℂ[X])[X]) (j k : ℕ) : ℂ :=
  if a ≤ j ∧ j < b ∧ a ≤ k ∧ k < b then (P.eval (C (j:ℂ))).eval (k:ℂ) else 0

theorem planeCost_mono (p : ℕ) : Monotone (planeCost p) := by
  intro a b h
  unfold planeCost
  gcongr

theorem lineCost_mono (p : ℕ) : Monotone (lineCost p) := by
  intro a b h
  unfold lineCost
  gcongr

theorem prepare_line (p d a b : ℕ) (hp : 0 < p) (P : ℂ[X]) (hP : P.natDegree ≤ d)
    (hne : line p (linePoly a b P) ≠ 0) :
    ∃ c : Circuit p, c.length ≤ lineCost p d ∧
      run c (ket (zeroBits p)) = ‖line p (linePoly a b P)‖⁻¹ • line p (linePoly a b P) := by
  exact MPSCompression.polynomial_bound _ (MPSThin.thin_polynomial a b p d P hP) hp hne

theorem prepare_plane (p d a b : ℕ) (hp : 0 < p) (P : (ℂ[X])[X])
    (hP : P.natDegree ≤ d) (hQ : ∀ i, (P.coeff i).natDegree ≤ d)
    (hne : plane p (planePoly a b P) ≠ 0) :
    ∃ c : Circuit (p+p), c.length ≤ planeCost p d ∧
      run c (ket (zeroBits (p+p))) =
        ‖plane p (planePoly a b P)‖⁻¹ • plane p (planePoly a b P) := by
  exact MPSCompression.polynomial_bound _ (MPSThin.thin_bivariate a b p d P hP hQ) (by omega) hne

theorem approximate_line (p d a b : ℕ) (hp : 0 < p) (P : ℂ[X]) (hP : P.natDegree ≤ d)
    (g : ℕ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∑ i : Fin (2^p), ‖g i - linePoly a b P i‖^2 ≤ δ^2) :
    ∃ c : Circuit p, c.length ≤ lineCost p d ∧
      ‖run c (ket (zeroBits p)) - line p g‖ ≤ 2*δ + |1 - ‖line p g‖| := by
  obtain ⟨c,hc,he⟩ := MPSCompression.preparation_error _
    (MPSThin.thin_polynomial a b p d P hP) hp (line p g)
  have hx : ‖line p (linePoly a b P) - line p g‖ ≤ δ := by
    rw [norm_sub_rev]
    apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
    rwa [line_dist_sq]
  exact ⟨c,hc,he.trans (add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num)) le_rfl)⟩

theorem approximate_plane (p d a b : ℕ) (hp : 0 < p) (P : (ℂ[X])[X])
    (hP : P.natDegree ≤ d) (hQ : ∀ i, (P.coeff i).natDegree ≤ d)
    (g : ℕ → ℕ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∑ ij : Fin (2^p) × Fin (2^p), ‖g ij.1 ij.2 - planePoly a b P ij.1 ij.2‖^2 ≤ δ^2) :
    ∃ c : Circuit (p+p), c.length ≤ planeCost p d ∧
      ‖run c (ket (zeroBits (p+p))) - plane p g‖ ≤ 2*δ + |1 - ‖plane p g‖| := by
  obtain ⟨c,hc,he⟩ := MPSCompression.preparation_error _
    (MPSThin.thin_bivariate a b p d P hP hQ) (by omega) (plane p g)
  have hx : ‖plane p (planePoly a b P) - plane p g‖ ≤ δ := by
    rw [norm_sub_rev]
    apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
    rwa [plane_dist_sq]
  exact ⟨c,hc,he.trans (add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num)) le_rfl)⟩

end FourierSchur.MPS

end
end

-- Duhamel Budget
section

/-! # G.4. Choosing the small amplitude after all polynomial losses -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelBudget

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelEndpoint
open FourierSchur.DuhamelPower FourierSchur.DuhamelRemainder FourierSchur.DuhamelQuartic
open FourierSchur.FreeWords

/-- Finite inequalities used in both branches. B bounds the absolute
charge of the pulse word and the target coefficients. -/
structure Admissible (L : ℕ) (B M W K ρ r s A Z : ℝ) : Prop where
  b₀ : 0 ≤ B
  m₀ : 0 ≤ M
  w₀ : 0 ≤ W
  k₀ : 0 ≤ K
  ρ₀ : 0 < ρ
  r₀ : 0 < r
  hm : M ≤ K*ρ
  hc : (B+3)*M ≤ K
  hσ : (B+3)*ρ ≤ 1/8
  hb : 4*ρ^4*B ≤ 1/3
  hs : |s| * K ≤ r
  hr : r*L ≤ 1
  hrL : r^L ≤ 1/4
  herr : ((L:ℝ)^(2*L))⁻¹ ≤ r^L/2
  hz : 2*W*(20+1) ≤ Real.exp (Z*L)
  ha : r ≤ Real.exp (-A-Z)

theorem budgets {L : ℕ} (b m d : ℕ) {Z A s : ℝ} (hl : 4 ≤ L)
    (ha : Real.exp (A+(Z+11)) ≤ L)
    (hs : |s| ≤ ((L:ℝ)^(b+d+3+m+2))⁻¹) :
    let x := (L:ℝ)
    let ρ := (x^(b+d+3))⁻¹
    let K := x^(b+d+3+m)
    Admissible L (x^b) (x^m) (Real.exp (Z*x)) K ρ (2/x^2) s A (Z+11) ∧
      ρ ≤ (x^d)⁻¹ ∧ |s| * x^b ≤ (x^m)⁻¹ := by
  intro x ρ K
  have h4 : 4 ≤ x := by unfold x; exact_mod_cast hl
  have h1 : 1 ≤ x := by linarith
  have hx : 0 < x := by linarith
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hK : 0 < K := by unfold K; positivity
  have hB : 1 ≤ x^b := one_le_pow₀ h1
  have hD : 1 ≤ x^d := one_le_pow₀ h1
  have hρ1 : ρ ≤ (x^d)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega : d ≤ b+d+3))
  have he : 64*x^b ≤ x^(b+d+3) := by
    rw [pow_add, pow_add]
    have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) h4 3
    calc
      64*x^b = x^b*1*4^3 := by ring
      _ ≤ _ := by gcongr
  have hk : K = x^(b+d+3)*x^m := pow_add _ _ _
  have hg : (x^b+3) * x^m ≤ K := by
    rw [hk]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have ht : |s| * K ≤ 1/x^2 := by
    refine (mul_le_mul_of_nonneg_right hs hK.le).trans ?_
    change (x^(b+d+3+m+2))⁻¹ * x^(b+d+3+m) ≤ 1/x^2
    rw [pow_add]
    exact le_of_eq (by field_simp)
  have h2 : 2/x^2 ≤ 1/4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h3 : 1/x^2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hτ : |s| * x^b ≤ (x^m)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity), mul_assoc]
    have hw : x^b*x^m ≤ K := (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 3)) (by positivity)).trans hg
    exact (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans (ht.trans h3)
  refine ⟨⟨by positivity,by positivity,by positivity,hK.le,hρ,by positivity,
    ?_,hg,?_,?_,?_,?_,?_,?_,?_,?_⟩,hρ1,hτ⟩
  · rw [hk]
    unfold ρ
    exact le_of_eq (by field_simp)
  · unfold ρ
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · have h1' : ρ ≤ 1 := hρ1.trans (inv_le_one_of_one_le₀ hD)
    have hf : ρ * x^b ≤ 1/64 := by
      rw [mul_comm]
      unfold ρ
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hi := mul_le_mul_of_nonneg_right (pow_le_of_le_one hρ.le h1' (by decide : 4 ≠ 0)) (zero_le_one.trans hB)
    linarith
  · exact ht.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  · change 2/x^2*x ≤ 1
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith
  · exact (pow_le_of_le_one (by positivity) (h2.trans (by norm_num)) (by omega : L ≠ 0)).trans h2
  · change (x^(2*L))⁻¹ ≤ _
    rw [div_pow, pow_mul, le_div_iff₀ (by norm_num), mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
  · change 2*Real.exp (Z*x)*(20+1) ≤ Real.exp ((Z+11)*x)
    rw [add_mul, Real.exp_add]
    have h11 : 42 ≤ Real.exp (11*x) := by linarith [Real.add_one_le_exp (11*x)]
    nlinarith [mul_le_mul_of_nonneg_left h11 (Real.exp_pos (Z*x)).le]
  · rw [show -A - (Z+11) = -(A+(Z+11)) by ring, Real.exp_neg]
    refine le_trans ?_ (inv_anti₀ (Real.exp_pos _) ha)
    change 2/x^2 ≤ x⁻¹
    rw [← one_div, div_le_div_iff₀ (by positivity) hx]
    nlinarith

end FourierSchur.DuhamelBudget

end
end

-- Duhamel Comparison
section

/-! # G.4. Comparing two pulse products on an invariant subspace
The comparison is independent of the number of pulses in either word.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelComparison

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelJet
open FourierSchur.FreeWords FourierSchur.DuhamelEvaluation FourierSchur.DuhamelEndpoint
open FourierSchur.DuhamelRemainder FourierSchur.DuhamelTransfer
open FourierSchur.DuhamelPower FourierSchur.DuhamelSeries FourierSchur.DuhamelQuartic
open Finset PowerSeries

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {X : ι → End E} {F : Flow X} {L : ℕ} {s W M K ρ r Z A : ℝ}

theorem derivative_word (F : Flow X) (w : Word ι) (u : ℝ) (v : E) :
    HasDerivAt (fun a => evolve F w a v)
      (logarithm F w u (evolve F w u v)) u := by
  induction w generalizing v with
  | nil => exact hasDerivAt_const _ _
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    have hh := moving_deriv (evolve F w) (logarithm F w u * evolve F w u) u
      (evolve_norm F w) (fun z => ih z) (scaled_orbit F i b u v)
    have h : conjugate F w u (X i) * evolve F w u = evolve F w u * X i := by
      rw [conjugate, mul_assoc, pull_evolve, mul_one]
    change HasDerivAt (fun t => evolve F w t (F.P i (b*t) v))
      ((logarithm F ((i,b)::w) u * evolve F w u) (F.P i (b*u) v)) u
    rw [logarithm, add_mul, smul_mul_assoc, h, LinearMap.add_apply,
      LinearMap.smul_apply, Module.End.mul_apply _ (X i)]
    simpa only [real_smul] using hh

theorem pulse_weight (hL : 1 ≤ L) (ρ : ℝ) (i : ι) (b : ℝ) :
    weight L ρ (DuhamelSeries.slope i b) = |b| * ρ := by
  rw [DuhamelSeries.slope, weight_smul, Complex.norm_real, Real.norm_eq_abs, weight,
    X_mul, ← pow_one (PowerSeries.X : Series ι), sum_eq_single 1]
  · simp
  · intro n _ hn
    rw [coeff_C_mul_X_pow, if_neg hn, mass_zero, mul_zero]
  · intro hn
    exact (hn (mem_range.mpr (by omega))).elim

theorem near_pulse (hL : 1 ≤ L) (hρ : 0 ≤ ρ) (i : ι) (b : ℝ) (hb : |b| * ρ ≤ 1/3) :
    weight L ρ (1 - pulseSeries i b) ≤ 2 * (|b| * ρ) := by
  let P := pulseSeries i b
  have h₀ : constantCoeff P = 1 := by
    unfold P
    rw [← coeff_zero_eq_constantCoeff_apply, pulseSeries, coeff_mk]
    simp [factor]
  have hd (n : ℕ) : coeff n (DuhamelSeries.slope i b * P) = n • coeff n P := by
    rw [← degree_pulse, coeff_degree]
  have hp := pulse_weight hL ρ i b
  have h₁ := weight_radial_control hρ P _ h₀ hd (hp.le.trans hb)
  have hw := weight_add (L := L) hρ (1 : Series ι) (-(1-P))
  rw [← sub_eq_add_neg, sub_sub_cancel, weight_one, weight_neg] at hw
  have h₂ : weight L ρ (1-P) ≤ weight L ρ (DuhamelSeries.slope i b * P) := by
    apply sum_le_sum
    intro n _
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ _)
    rw [hd, mass_nsmul, map_sub]
    by_cases hn : n = 0
    · simp [hn, coeff_zero_eq_constantCoeff, h₀]
    rw [coeff_one, if_neg hn, zero_sub, mass_neg]
    exact le_mul_of_one_le_left (mass_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  refine (h₂.trans (weight_mul hρ _ _)).trans ?_
  rw [hp, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem near_series (hL : 1 ≤ L) (hρ : 0 ≤ ρ)
    (w : Word ι) (hb : charge id w * ρ ≤ 1/8) :
    weight L ρ (1 - series w) ≤ 4 * (charge id w * ρ) := by
  induction w with
  | nil => simp [series, charge, weight_zero]
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    change (|b| + charge id w) * ρ ≤ 1/8 at hb
    rw [add_mul] at hb
    have h₁ := mul_nonneg (abs_nonneg b) hρ
    have h₂ := mul_nonneg (cost_nonneg w) hρ
    specialize ih (by linarith)
    have hw := weight_add (L := L) hρ (1 : Series ι) (-(1-series w))
    rw [← sub_eq_add_neg, sub_sub_cancel, weight_one, weight_neg] at hw
    rw [series, show 1 - series w * pulseSeries i b =
        (1-series w) + series w * (1-pulseSeries i b) by noncomm_ring]
    refine (weight_add hρ _ _).trans ((add_le_add ih ((weight_mul hρ _ _).trans
      (mul_le_mul (by linarith : weight L ρ (series w) ≤ 2)
        (near_pulse hL hρ i b (by linarith)) (weight_nonneg hρ _) (by norm_num)))).trans ?_)
    change _ ≤ 4 * ((|b| + charge id w)*ρ)
    exact le_of_eq (by ring)

def Uniform (X : ι → End E) (L : ℕ) (W M : ℝ) : Prop :=
  ∀ v : E, ‖v‖ = 1 → ∀ p j, p.length ≤ L → ‖nest X p j v‖ ≤ W*M^(p.length+1)

theorem compare (F : Flow X) (hL : 1 ≤ L) (hW : 0 ≤ W) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hρ : 0 < ρ) (hm : M ≤ K*ρ) (hs : |s| * K ≤ r) (hr : r*L ≤ 1)
    (hz : 2*W*(20+1) ≤ Real.exp (Z*L)) (hA : r ≤ Real.exp (-A-Z))
    (w a : Word ι) (hc : charge id w * M ≤ K) (ha : charge id a * M ≤ K)
    (hb : charge id a * ρ ≤ 1/8)
    (he : weight L ρ (series w - series a) ≤ 1/4)
    (hmass : weight L ρ (series w - series a) ≤ r^L)
    (v : E) (hv : ‖v‖ = 1) (h : Uniform X L W M) :
    ‖evolve F w s v - evolve F a s v‖ ≤ Real.exp (-A*L) := by
  let y := fun u => evolve F a u v
  let z := fun u => logarithm F a u (y u) - approxLog X L a u (y u)
  have hf (u τ : ℝ) (N : ℕ) : Moment F L N τ W M u (y u) := by
    intro q _ _
    apply h
    rw [pull_norm, evolve_norm, hv]
  have h₀ : y 0 = v := by simp [y, evolve_zero]
  rw [show evolve F w s v = evolve F w s (y 0) by rw [h₀]]
  refine formal_transfer hL hW hM hK hρ hm hs hr hz hA w (le_refl _) hc (le_refl _)
    (series a) (radial a) (constant_series _) ((near_series hL hρ.le a hb).trans (by linarith))
    (radial_deriv _) he hmass y z (logJet X a) ?_ ?_ ?_ (fun u _ => hf u _ _)
  · intro n _
    rw [coeff_radial]
    exact realize_log _ _ _
  · intro u _
    simp only [z, approxLog, show ∀ a b : E, a + (b-a) = b from fun a b => by abel]
    exact derivative_word F a u v
  · intro u hu
    exact error_bound hW hM hK a (le_refl _) ha (le_refl _) hu (hf u _ _)

end FourierSchur.DuhamelComparison

end
end

-- Duhamel Approx
section

/-! # Common pulse approximants for the k=1 target
The time-dependent generator may vary arbitrarily fast. No modulus
of continuity occurs in the total pulse duration estimate.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelApprox

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelJet FourierSchur.DuhamelPower
open FourierSchur.DuhamelRemainder FourierSchur.DuhamelClosure FourierSchur.FreeWords
open FourierSchur.DuhamelTangent Finset PowerSeries Filter Topology Set

variable {ι E R : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedRing R] [NormedAlgebra ℂ R]
variable {L : ℕ} {ρ B : ℝ}

theorem small {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : ℝ → H} {v : H} (h : HasDerivAt f v 0) (h₀ : f 0 = 0) (hb : ‖v‖ < B) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ‖f a‖ ≤ B*a := by
  have hh : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 v) :=
    (hasDerivAt_iff_tendsto_slope.mp h).mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt (show 0 < x from hx)))
  filter_upwards [hh.norm.eventually (gt_mem_nhds hb), self_mem_nhdsWithin] with a ha ha'
  have hp : (0:ℝ) < a := ha'
  simp only [slope_def_module, h₀, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hp] at ha
  rw [inv_mul_lt_iff₀ hp, mul_comm] at ha
  exact ha.le

variable (T : Series ι →ₐ[ℂ] R) {Y : ι → End E} (F : Flow Y) (s : ℝ)

theorem norm_linear (hL : 1 ≤ L) (_hρ : 0 ≤ ρ) (hT : ∀ f, ‖T f‖ = weight L ρ f)
    (w : Word ι) : ‖T (linear generator w)‖ ≤ charge id w * ρ := by
  induction w with
  | nil => simp [linear, charge]
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    have h : ‖T (generator i)‖ = ρ := by
      rw [hT, weight, sum_eq_single 1]
      · simp [generator, coeff_succ_mul_X]
      · intro n _ hn
        rw [generator, ← pow_one (X : Series ι), coeff_C_mul_X_pow, if_neg hn, mass_zero, mul_zero]
      · intro hh; exact (hh (mem_range.mpr (by omega))).elim
    rw [linear, map_add, map_smul, Complex.coe_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, h]
    change _ ≤ (|b| + charge id w)*ρ
    linarith

def joint (w : Word ι) (x : E × R) : E × R :=
  (evolve F w s x.1, T (series w) * x.2)

theorem joint_append (w v : Word ι) (x : E × R) :
    joint T F s (w++v) x = joint T F s v (joint T F s w x) := by
  simp only [joint, series_append, evolve_append, Module.End.mul_apply, map_mul, mul_assoc]

theorem joint_deriv (hL : 1 ≤ L) (hT : ∀ f, ‖T f‖ = weight L ρ f)
    (w : Word ι) (x : E × R) :
    HasDerivAt (fun a => joint T F s (scaled a w) x)
      (s • linear Y w x.1, T (linear generator w) * x.2) 0 := by
  have hd : HasDerivAt (fun u => evolve F w u x.1) (linear Y w x.1) (s*0) := by simpa using physical_deriv F w x.1
  have h := hd.scomp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_mul s)
  have hs : HasDerivAt (fun a => evolve F w (s*a) x.1) (s • linear Y w x.1) 0 := by
    simpa only [Function.comp_def, mul_one] using! h
  simp only [joint, evolve_scaled]
  exact hs.prodMk ((formal_deriv T hL hT w).mul_const x.2)

theorem joint_zero (w : Word ι) (x : E × R) : joint T F s (scaled 0 w) x = x := by
  simp [joint, scale_zero, evolve_scaled, evolve_zero]

variable [NormOneClass R]

theorem joint_lipschitz (w : Word ι) {d : ℝ} (hd : 0 ≤ d) (hw : ‖T (series w) - 1‖ ≤ d)
    (x z : E × R) :
    ‖joint T F s w x - joint T F s w z‖ ≤ (1+d)*‖x-z‖ := by
  rw [Prod.norm_def, max_le_iff]
  constructor
  · simp only [joint, Prod.fst_sub, ← map_sub, evolve_norm]
    exact (norm_fst_le (x-z)).trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
  · simp only [joint, Prod.snd_sub, ← mul_sub]
    have hb : ‖T (series w)‖ ≤ 1+d := by
      have h := norm_sub_le_norm_sub_add_norm_sub (T (series w)) 1 0
      rw [sub_zero, sub_zero, norm_one] at h
      linarith
    exact (norm_mul_le _ _).trans (mul_le_mul hb (norm_snd_le (x-z)) (norm_nonneg _) (by positivity))

theorem tangent_steps (hL : 1 ≤ L) (hρ : 0 ≤ ρ) (hT : ∀ f, ‖T f‖ = weight L ρ f)
    (y : ℝ → E × R) (w : ℝ → Word ι) (hB : 0 ≤ B)
    (hw : ∀ t ∈ Ico (0:ℝ) 1, charge id (w t) ≤ B)
    (hy : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt y
      (s • linear Y (w t) (y t).1, T (linear generator (w t)) * (y t).2) t) :
    Steps (joint T F s) y B (B*ρ+1) := by
  intro t ht e r he hr
  have hd : HasDerivAt (fun a => y (t+a)) (s • linear Y (w t) (y t).1,
      T (linear generator (w t)) * (y t).2) 0 := by
    have h := hy t ht
    rw [← add_zero t] at h
    simpa [Function.comp_def] using!
      h.scomp 0 ((hasDerivAt_id' (0:ℝ)).const_add t)
  have h₁ := (joint_deriv T F s hL hT (w t) (y t)).sub hd
  rw [sub_self] at h₁
  have hi := small h₁ (by simp [joint_zero]) (by simpa using he : ‖(0 : E × R)‖ < e)
  have h₂ := (formal_deriv T hL hT (w t)).sub_const (1:R)
  have h₃ := small h₂ (by simp [scale_zero]) (lt_of_le_of_lt
    ((norm_linear T hL hρ hT (w t)).trans (mul_le_mul_of_nonneg_right (hw t ht) hρ))
    (by linarith : B*ρ < B*ρ+1))
  obtain ⟨a,ha,ha',ha''⟩ := (hi.and (h₃.and (Ioc_mem_nhdsGT hr))).exists
  have hp : 0 < a := ha''.1
  refine ⟨a,hp,scaled a (w t),ha''.2,?_,joint_lipschitz T F s _ (by positivity) ha',ha⟩
  rw [cost_scaled, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_right (hw t ht) hp.le

end FourierSchur.DuhamelApprox

end
end

-- Grid Projection
section

/-! # Projection onto the actual word degree -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSymbol
open FreeWords DuhamelDynkin PowerSeries
variable {ι : Type*} {n : ℕ} {u : Poly ι}

def select (n : ℕ) : Poly ι →ₗ[ℂ] Poly ι where
  toFun u := coeff n (grade u)
  map_add' x y := by rw [map_add, map_add]
  map_smul' c x := by rw [map_smul,coeff_smul]; rfl

theorem select_pure (n : ℕ) (u : Poly ι) : Pure n (select n u) := by
  intro w hw
  change w.length = n
  by_contra he
  have hz : (coeff n (grade u)).coeff w = 0 := by rw [coeff_grade,if_neg (Ne.symm he)]
  exact Finsupp.mem_support_iff.mp hw hz

theorem select_mass (n : ℕ) (u : Poly ι) : mass (select n u) ≤ mass u := by
  change mass (coeff n (grade u)) ≤ mass u
  rw [mass_grade, mass]
  apply Finset.sum_le_sum
  intro w _
  split <;> simp

theorem select_fixed (h : Pure n u) : select n u = u := by
  apply MonoidAlgebra.coeff_injective
  ext w
  change (coeff n (grade u)).coeff w = u.coeff w
  rw [coeff_grade]
  split
  · rfl
  rename_i he
  exact (Finsupp.notMem_support_iff.mp (fun hw => he (h w hw).symm)).symm

end FourierSchur.GridSymbol

end
end

-- Free Words Product
section

/-!
# Appendix G. From the two local estimates to the signed grid word

All seed factors are supplied as units of the truncated algebra, so the
algorithm's reversed words act by their actual inverses. There are three
analytic inputs: majorants on the two endpoint expansions, one-step
translation defects and small seed norms. The grid truncation, product
and inverse stability, signed cancellation and all numerical constants
are derived below.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

open Finset PowerSeries Pulse

variable {ι : Type*} {L N : ℕ} {ρ δ M K C₀ : ℝ}

theorem endpoint_ratio_approx (hL : 0 < L) (hρ : 0 < ρ) {z : ℂ} (hz : ‖z‖ ≤ ρ)
    (hM : 0 ≤ M) (hs : ρ*M ≤ 1/8) {a b : PowerSeries (Jet ι L)}
    (h₁ : Bounded N a) (h₀ : Bounded N b)
    (hA : ∀ j ≤ N, Majorized M j (coeff j (1-a)))
    (hB : ∀ j ≤ N, Majorized M j (coeff j (1-b)))
    (g₁ g₀ : (Jet ι L)ˣ) (hδ : δ ≤ 1/4)
    (he₁ : jetMass ρ (eval N z a - (g₁ : Jet ι L)) ≤ δ)
    (he₀ : jetMass ρ (eval N z b - (g₀ : Jet ι L)) ≤ δ) :
    jetMass ρ ((↑(g₁ * g₀⁻¹) : Jet ι L) - eval (N+L*N) z (a*geometric L b)) ≤ 16 * δ := by
  let _ := jetNormedRing ι L hρ
  let _ := jetNormOne ι L hρ
  let _ := jetNormedAlgebra ι L hρ
  obtain ⟨ha,hA'⟩ := endpoint_majorant hM hρ.le hρ.le hs (by linarith) h₁ hA
  obtain ⟨hb,hB'⟩ := endpoint_majorant hM hρ.le hρ.le hs (by linarith) h₀ hB
  have hd : eval (L*N) z (geometric L b) * eval N z b = 1 :=
    eval_inverse h₀.geometric h₀ (geometric_inverse _ hb.nilpotent).1 z
  have hbi : ‖eval (L*N) z (geometric L b)‖ ≤ 2 := by
    have hb' : budget (L*N) ρ (1-b) ≤ 1/2 := by
      rw [(bounded_one.sub h₀).budget_eq (Nat.le_mul_of_pos_left _ hL)]
      exact hB'
    exact (eval_norm hz _).trans
      (budget_inverse hρ.le (geometric_inverse _ hb.nilpotent).2 hb')
  have hq : ‖eval N z a * eval (L*N) z (geometric L b)‖ ≤ 3 := by
    rw [← eval_mul h₁ h₀.geometric]
    exact (endpoint_values hρ hρ hz ha hb h₁ h₀ hA' hB').2.2.1
  have hg : ‖(↑g₀⁻¹ : Jet ι L)‖ ≤ 4 :=
    inverse_stable _ _ _ _ hd (Units.mul_inv g₀) hbi (he₀.trans hδ)
  have h₁' : ‖(g₁ : Jet ι L) - eval N z a‖ ≤ δ := by rw [norm_sub_rev]; exact he₁
  have h₀' : ‖eval N z b - (g₀ : Jet ι L)‖ ≤ δ := he₀
  have hd₀ := (norm_nonneg _).trans h₀'
  rw [eval_mul h₁ h₀.geometric, Units.val_mul]
  refine (ratio_defect _ _ _ _ _ _ (Units.mul_inv g₀) hd).trans ?_
  exact (mul_le_mul (add_le_add h₁' (mul_le_mul hq h₀' (norm_nonneg _) (by norm_num)))
    hg (norm_nonneg _) (by positivity)).trans (by linarith)

abbrev SeedTable (ι : Type*) (L : ℕ) := ℕ → ℕ → (Jet ι L)ˣ

def loop (k : ℕ) (z : ℝ) (S : SeedTable ι L) (i : ℕ) : (Jet ι L)ˣ :=
  ordered (S i) (steps L k z)

theorem ordered_val {R : Type*} [Monoid R] (S : ℕ → Rˣ) (n : ℕ) :
    (↑(ordered S n) : R) = ordered (fun j => (S j : R)) n := by
  induction n generalizing S with
  | zero => simp [ordered]
  | succ n ih => rw [ordered, ordered, Units.val_mul, ih]

def gridUnit (k : ℕ) (z : ℝ) (S₁ S₀ : SeedTable ι L) (i : ℕ) : (Jet ι L)ˣ :=
  loop k z S₁ i * (loop k z S₀ i)⁻¹

/-- G.1, lines 3 through 13, in the truncated algebra. -/
def gridProduct (k : ℕ) (z : ℝ) (S₁ S₀ : SeedTable ι L) : Jet ι L :=
  signedGrid (fun i => ↑(gridUnit k z S₁ S₀ i)) (fun i => ↑(gridUnit k z S₁ S₀ i)⁻¹)

/-- One endpoint of the regularized translation problem. `E` is a family
of formal solutions sampled on the shifted grid. -/
def GridLocal (hρ : 0 < ρ) (N k : ℕ) (z ν K C₀ : ℝ) (a : PowerSeries (Jet ι L))
    (S : SeedTable ι L) (E : ℕ → ℕ → Jet ι L) : Prop :=
  let _ := jetNormedRing ι L hρ
  ∀ i < 2*L-1, E i 0 = eval N (sampled L z i) a ∧
    Local (steps L k z) (spacing k ν (scale L (i+1) z)) K
      (C₀*(scale L (i+1) z)^(2*L)) (fun j => (S i j : Jet ι L)) (E i)

theorem GridLocal.approx {z ν : ℝ} {hρ : 0 < ρ} {k : ℕ} {a : PowerSeries (Jet ι L)}
    {S : SeedTable ι L} {E : ℕ → ℕ → Jet ι L}
    (h : GridLocal hρ N k z ν K C₀ a S E)
    (hL : 4 ≤ L) (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hK : 0 ≤ K) (hC : 0 ≤ C₀) (hz : 0 < z) (hz' : z ≤ 1) {i : ℕ} (hi : i < 2*L-1) :
    jetMass ρ (eval N (sampled L z i) a - (↑(loop k z S i) : Jet ι L)) ≤ localError L K C₀ z := by
  let _ := jetNormedRing ι L hρ
  let _ := jetNormOne ι L hρ
  obtain ⟨he,hl⟩ := h i hi
  rw [← he, loop, ordered_val]
  exact sample_endpoint _ _ hL hk hν (j := i+1) (by omega) (by omega) hK hC hz hz' hl

/-- Complete algebraic and numerical reduction in G.1/G.3. The hypotheses
remain local in grid spacing or coefficient order. There is no assumption
on the accuracy of an entire grid, its inverse or the extrapolated word. -/
theorem grid_product_bound {z ν : ℝ} {k : ℕ} (hρ : 0 < ρ) (hL : 4 ≤ L)
    (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hK : 0 ≤ K) (hC : 0 ≤ C₀) (hz : 0 < z) (hz' : z ≤ 1) (hzρ : z ≤ ρ)
    (hM : 0 ≤ M) (hs : ρ*M ≤ 1/8) {a b : PowerSeries (Jet ι L)}
    (h₁ : Bounded N a) (h₀ : Bounded N b)
    (hA : ∀ j ≤ N, Majorized M j (coeff j (1-a)))
    (hB : ∀ j ≤ N, Majorized M j (coeff j (1-b)))
    (S₁ S₀ : SeedTable ι L) (E₁ E₀ : ℕ → ℕ → Jet ι L)
    (hl₁ : GridLocal hρ N k z ν K C₀ a S₁ E₁)
    (hl₀ : GridLocal hρ N k z ν K C₀ b S₀ E₀)
    (hsmall : 16 * localError L K C₀ z ≤ 1/6) :
    jetMass ρ (gridProduct k z S₁ S₀ - constantCoeff (a*geometric L b)) ≤
      extrapolationError L ρ z (16 * localError L K C₀ z) := by
  have hz'' : ‖(z : ℂ)‖ ≤ ρ := by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]
  let G := gridUnit k z S₁ S₀
  refine grid_extrapolation (by omega) hρ hz'' hM hs h₁ h₀ hA hB
    (fun i => ↑(G i)) (fun i => ↑(G i)⁻¹) (fun i _ => Units.mul_inv _)
    (by unfold localError; positivity) hsmall ?_
  intro i hi
  exact endpoint_ratio_approx (by omega) hρ (sampled_norm (L := L) hz'' i)
    hM hs h₁ h₀ hA hB (loop k z S₁ i) (loop k z S₀ i)
    (show localError L K C₀ z ≤ 1/4 by linarith only [hsmall])
    (hl₁.approx hL hk hν hK hC hz hz' hi) (hl₀.approx hL hk hν hK hC hz hz' hi)

end FourierSchur.FreeWords

end
end

-- Free Words Rates
section

/-!
# Appendix G. Explicit choices of the extrapolation exponent

Write ρ=L⁻ᴰ, z=L⁻ᴮ. The coefficient of zᴸ in each endpoint error is
bounded by L^(cL). The exponents D and c can be rounded up independently
of L and the oscillation frequency. B≥D+5 and B≥c+13 then suffice for
the target accuracy L^(-2L).
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

variable {L D B c : ℕ} {ρ z C₀ K : ℝ}

theorem absorb (L : ℕ) (hL : 0 < L) {s a f : ℝ} (hs : 0 ≤ s) (hf : 1 ≤ 2*f)
    (ha : 2*f*s ≤ a) : f*s^L ≤ a^L/2 := by
  have h₁ : 2*f ≤ (2*f)^L := by
    simpa using pow_le_pow_right₀ hf (show 1 ≤ L from hL)
  have h₂ := (mul_le_mul_of_nonneg_right h₁ (pow_nonneg hs L)).trans
    (show (2*f)^L * s^L ≤ a^L by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (by linarith) hs) ha _)
  linarith

theorem decay_error (hL : 4 ≤ L) (hz : 0 ≤ z) (hρ : 0 < ρ) {ε t b : ℝ}
    (ht : t ≤ 1) (hb : 0 ≤ b) (he : 0 ≤ ε) (he' : ε ≤ b^L)
    (hfirst : 2*2*(9*(z/ρ)) ≤ t)
    (hsecond : 2*(576*L)*(36*b) ≤ t) :
    16*ε ≤ 1/6 ∧ extrapolationError L ρ z (16*ε) ≤ t^L := by
  have hl : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hl' : 0 < L := by omega
  have hbl : b ≤ 1/96 := by nlinarith
  have hpow : b^L ≤ b := by
    simpa using pow_le_pow_of_le_one hb (by linarith) (show 1 ≤ L from hl')
  refine ⟨by linarith, ?_⟩
  have hm : ((2*L-1 : ℕ) : ℝ) ≤ 2*L := by exact_mod_cast (show 2*L-1 ≤ 2*L by omega)
  have h₃ : (3:ℝ)^(2*L-1)+3 ≤ 2*9^L := by
    have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num) (show 2*L-1 ≤ 2*L by omega)
    have h' := pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num) (show 1 ≤ 2*L by omega)
    rw [pow_mul, show (3:ℝ)^2 = 9 by norm_num] at h h'
    linarith
  have h₆ : (6:ℝ)^(2*L-1) ≤ 36^L := by
    have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 6 by norm_num) (show 2*L-1 ≤ 2*L by omega)
    rwa [pow_mul, show (6:ℝ)^2 = 36 by norm_num] at h
  have h₁ : (z/ρ)^L * ((3:ℝ)^(2*L-1)+3) ≤ t^L/2 := by
    refine (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (z/ρ)^L)).trans ?_
    convert! absorb L hl' (by positivity) (by norm_num) hfirst using 1
    rw [mul_pow]
    ring
  have h₂ : ((2*L-1 : ℕ) : ℝ) * 6^(2*L-1) * (18 * (16*ε)) ≤ t^L/2 := by
    calc
      _ ≤ 2*L * 36^L * (18 * (16*b^L)) := by gcongr
      _ = 576*L * (36*b)^L := by rw [mul_pow]; ring
      _ ≤ _ := absorb L hl' (by positivity) (by linarith) hsecond
  rw [extrapolationError, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz]
  linarith

/-- Sufficient exponent gaps for Theorem G.1. -/
theorem rate (hL : 4 ≤ L) (hD : D+5 ≤ B) (hc : c+13 ≤ B)
    (hC : 0 ≤ C₀) (hm : 4*Real.exp (4*K)*C₀ ≤ (L : ℝ)^(c*L)) :
    let ρ := ((L : ℝ)^D)⁻¹
    let z := ((L : ℝ)^B)⁻¹
    let ε := localError L K C₀ z
    16*ε ≤ 1/6 ∧ extrapolationError L ρ z (16*ε) ≤ ((L : ℝ)^(2*L))⁻¹ := by
  intro ρ z ε
  let x : ℝ := L
  have hx : 4 ≤ x := by unfold x; exact_mod_cast hL
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hz : 0 < z := inv_pos.mpr (pow_pos hx₀ _)
  have hρ : 0 < ρ := inv_pos.mpr (pow_pos hx₀ _)
  have ht : (x^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hx₁)
  have h₁ : 2*2*(9*(z/ρ)) ≤ (x^2)⁻¹ := by
    have hf : 36 ≤ x^3 := by
      have hl := pow_le_pow_left₀ (by norm_num) hx 3
      norm_num at hl
      linarith
    change 2*2*(9*((x^B)⁻¹/(x^D)⁻¹)) ≤ _
    rw [div_inv_eq_mul]
    field_simp
    calc
      _ ≤ x^3 * x^2 * x^D := by
        convert! mul_le_mul_of_nonneg_right hf (show 0 ≤ x^2 * x^D by positivity) using 1 <;> ring
      _ = x^(D+5) := by rw [pow_add]; ring
      _ ≤ _ := pow_le_pow_right₀ hx₁ hD
  have h₂ : 2*(576*L)*(36*(x^c * z)) ≤ (x^2)⁻¹ := by
    have hf : 41472 ≤ x^10 := by
      have hl := pow_le_pow_left₀ (by norm_num) hx 10
      norm_num at hl
      linarith
    change 2*(576*x)*(36*(x^c * (x^B)⁻¹)) ≤ _
    field_simp
    calc
      _ ≤ x^10 * x^3 * x^c := by
        convert! mul_le_mul_of_nonneg_right hf (show 0 ≤ x^3 * x^c by positivity) using 1 <;> ring
      _ = x^(c+13) := by rw [pow_add]; ring
      _ ≤ _ := pow_le_pow_right₀ hx₁ hc
  have he : ε ≤ (x^c * z)^L := by
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right hm (pow_nonneg hz.le _)
  have h := decay_error hL hz.le hρ ht (by positivity)
    (show 0 ≤ ε by unfold ε localError; positivity) he h₁ h₂
  rw [inv_pow, ← pow_mul] at h
  exact h

end FourierSchur.FreeWords

end
end

-- Query Coefficients
section

/-! # Lemma 6.1. Actual three-mode coefficients for Theorem G.1 -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.QueryCoefficients
open Set
open GridSymbol (phase)
variable {q L p : ℕ} {a t : ℝ} {g : Profile}

theorem mode_norm (g : Profile) (m : ℤ) : ‖mode g m‖ ≤ 1 := by
  cases g with
  | constant | finite => by_cases h : m = 0 <;> simp [mode,h]
  | infinite x φ d =>
    rw [mode,norm_div,GridSymbol.unit_phase]
    norm_num

theorem phase_plus (m : ℤ) (x y : ℝ) : phase m x * phase m y = phase m (x+y) := by
  rw [phase,phase,phase,← Complex.exp_add,Complex.ofReal_add,mul_add]

theorem interpolate (x θ φ : ℝ) :
    (Transport.weight (x+θ) φ:ℂ) =
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * (phase m (x-φ)/3) := by
  have h : Finset.Icc (-1:ℤ) 1 = {-1,0,1} := by decide
  rw [h]
  simp only [Finset.sum_insert (by decide : (-1:ℤ) ∉ ({0,1}:Finset ℤ)),
    Finset.sum_insert (by decide : (0:ℤ) ∉ ({1}:Finset ℤ)),Finset.sum_singleton,
    ← mul_div_assoc,phase_plus,show θ+(x-φ) = x+θ-φ by ring]
  rw [Transport.weight,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_cos,Complex.cos]
  simp only [phase,Int.cast_neg,Int.cast_one,Int.cast_zero,neg_mul,one_mul,zero_mul,Complex.exp_zero]
  push_cast
  rw [mul_comm Complex.I]
  ring

theorem reconstruction (g : Profile) (a t θ : ℝ) :
    ((a*value g t θ : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * coefficient a g m t := by
  have h : (value g t θ:ℂ) =
      (∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * mode g m) * base g t := by
    cases g with
    | constant | finite =>
      rw [Finset.sum_eq_single_of_mem 0 (by decide)]
      · simp [phase,mode,value,base]
      · intro m _ hm
        simp [mode,hm]
    | infinite x φ d =>
      simp only [value,base,mode,Complex.ofReal_div,Complex.ofReal_inv,Complex.ofReal_mul,interpolate,div_eq_mul_inv]
  rw [Complex.ofReal_mul,h,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by unfold coefficient;ring

theorem coefficient_smooth (hg : Valid g) (N : ℕ) (a : ℝ) (m : ℤ) :
    ContDiffOn ℝ N (coefficient a g m) segment := by
  exact contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (base_smooth hg N))

theorem coefficient_bound (hg : Valid g) (ha : |a| ≤ 1) (m : ℤ) {j N : ℕ} (hj : j ≤ N)
    (ht : t ∈ segment) :
    ‖iteratedDerivWithin j (coefficient a g m) segment t‖ ≤ 2*(3*((N:ℝ)+1))^j := by
  unfold coefficient
  rw [iteratedDerivWithin_const_mul_field,real_derivative hg ht,norm_mul,norm_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (base_bound hg ht hj)
  exact mul_le_one₀ ha (norm_nonneg _) (mode_norm _ _)

theorem coefficients (g : Fin q → Profile) (hg : ∀ i, Valid (g i)) (α : Fin q → ℝ)
    (ha : ∀ i, |α i| ≤ 1) (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p) :
    ∃ f : Fin q → ℤ → ℝ → ℂ,
      (∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 → ContDiffOn ℝ (4*L:ℕ) (f i m) (Icc (-1) 1)) ∧
      (∀ i, ∀ t ∈ Icc (-1:ℝ) 1, ∀ θ, ((α i * value (g i) t θ:ℝ):ℂ) =
        ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * f i m t) ∧
      ∀ j ≤ 4*L, ∀ t ∈ Icc (-1:ℝ) 1,
        ∑ m ∈ Finset.Icc (-1:ℤ) 1, ∑ i, ‖iteratedDerivWithin j (f i m) (Icc (-1) 1) t‖ ≤
          ((L:ℝ)^(p+4))^(j+1) := by
  refine ⟨fun i => coefficient (α i) (g i),fun i m _ => coefficient_smooth (hg i) _ _ m,
    fun i t _ θ => reconstruction _ _ _ _,?_⟩
  intro j hj t ht
  refine (Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun i _ =>
    coefficient_bound (hg i) (ha i) m hj ht).trans ?_
  rw [Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,
    show (Finset.Icc (-1:ℤ) 1).card = 3 by decide,Finset.card_univ,Fintype.card_fin]
  push_cast
  have hl : 4 ≤ (L:ℝ) := by exact_mod_cast hL
  have he : 3*(4*(L:ℝ)+1) ≤ (L:ℝ)^4 := by
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hl 3
    rw [pow_succ]
    nlinarith
  have h₁ : 3*((q:ℝ)*2) ≤ (L:ℝ)^(p+4) := by
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ (L:ℝ)^p by positivity),
      mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ (L:ℝ)^p by positivity)]
  have h₂ := he.trans (pow_le_pow_right₀ (by linarith) (show 4 ≤ p+4 by omega))
  rw [pow_succ' _ j]
  convert! mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ j) (by positivity) (by positivity)
    using 1
  ring

end FourierSchur.QueryCoefficients

end
end

-- Grid Cutoff Real
section

/-! # Appendix G. Reality of the extension of a trigonometric sum

All the extensions preserve homogeneous linear relations among the
coefficients at each fixed angle. Apply this to the vanishing of the
imaginary part of the synthesized signal.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.GridCutoff
open Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I : Type*} {s : Finset I} {F : I → E →L[ℝ] ℝ}
variable {f : I → ℝ → E} {L p n : ℕ} {P t : ℝ}

theorem relation_deriv (hf : ∀ i ∈ s, ContDiffOn ℝ n (f i) (Icc 0 1))
    (hz : ∀ t ∈ Icc (0:ℝ) 1, ∑ i ∈ s, F i (f i t) = 0) (hp : p ≤ n) (ht : t ∈ Icc 0 1) :
    ∑ i ∈ s, F i (iteratedDerivWithin p (f i) (Icc 0 1) t) = 0 := by
  induction p generalizing t with
  | zero => simpa using hz t ht
  | succ p ih =>
    have hu := uniqueDiffOn_Icc (show (0:ℝ) < 1 by norm_num)
    have hh : HasDerivWithinAt
        (fun x => ∑ i ∈ s, F i (iteratedDerivWithin p (f i) (Icc 0 1) x))
        (∑ i ∈ s, F i (iteratedDerivWithin (p+1) (f i) (Icc 0 1) t)) (Icc 0 1) t := by
      apply HasDerivWithinAt.fun_sum
      intro i hi
      rw [iteratedDerivWithin_succ]
      have hd := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hu).mp
        (hf i hi) |>.2 p hp t ht
      exact (F i).hasFDerivAt.comp_hasDerivWithinAt t hd.hasDerivWithinAt
    have hh' := hh.congr_of_mem (f₁:=fun _ => 0)
      (fun _ h => (ih (by omega) h).symm) ht
    simpa using (hh'.derivWithin (hu t ht)).symm

theorem relation_poly (hf : ∀ i ∈ s, ContDiffOn ℝ n (f i) (Icc 0 1))
    (hz : ∀ t ∈ Icc (0:ℝ) 1, ∑ i ∈ s, F i (f i t) = 0) (t : ℝ) :
    ∑ i ∈ s, F i (poly n (f i) t) = 0 := by
  simp only [poly,taylor_within_apply,map_sum,map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [← Finset.smul_sum,relation_deriv hf hz (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    (by constructor <;> norm_num),smul_zero]

theorem relation_extend (hf : ∀ i ∈ s, ContDiffOn ℝ (4*L:ℕ) (f i) (Icc 0 1))
    (hz : ∀ t ∈ Icc (0:ℝ) 1, ∑ i ∈ s, F i (f i t) = 0) (P : ℝ) (ht : t ≤ 1) :
    ∑ i ∈ s, F i (extend L P (f i) t) = 0 := by
  by_cases h : t < 0
  · simp only [extend,patch,if_pos h,tail,map_smul,← Finset.smul_sum,relation_poly hf hz,smul_zero]
  simp only [extend_eq L P _ (le_of_not_gt h)]
  exact hz _ ⟨le_of_not_gt h,ht⟩

theorem relation_below (hf : ∀ i ∈ s, ContDiffOn ℝ n (f i) (Icc 0 1))
    (hz : ∀ t ∈ Icc (0:ℝ) 1, ∑ i ∈ s, F i (f i t) = 0) (ht : t ≤ 1) :
    ∑ i ∈ s, F i (GridSeed.below n (f i) t) = 0 := by
  by_cases h : t < 0
  · simp only [GridSeed.below,patch,if_pos h,relation_poly hf hz]
  simp only [GridSeed.below,patch,if_neg h]
  exact hz _ ⟨le_of_not_gt h,ht⟩

theorem relation_globalRep (hf : ∀ i ∈ s, ContDiffOn ℝ n (f i) (Icc (-1) 1))
    (hz : ∀ t ∈ Icc (-1:ℝ) 1, ∑ i ∈ s, F i (f i t) = 0) (t : ℝ) :
    ∑ i ∈ s, F i (GridSeed.globalRep n (f i) t) = 0 := by
  by_cases h : t < 0
  · simp only [GridSeed.globalRep,if_pos h]
    have hh : MapsTo (fun u : ℝ => u-1) (Icc 0 1) (Icc (-1) 1) := by
      rintro u ⟨hu,hv⟩
      change u-1 ∈ Icc (-1:ℝ) 1
      constructor <;> linarith
    exact relation_below (f:=fun i u => f i (u-1)) (F:=F)
      (fun i hi => (hf i hi).comp (by fun_prop) hh)
      (fun _ hx => hz _ (hh hx)) (by linarith)
  simp only [GridSeed.globalRep,if_neg h]
  have hh : MapsTo (fun u : ℝ => 1-u) (Icc 0 1) (Icc (-1) 1) := by
    rintro u ⟨hu,hv⟩
    change 1-u ∈ Icc (-1:ℝ) 1
    constructor <;> linarith
  exact relation_below (f:=fun i u => f i (1-u)) (F:=F)
    (fun i hi => (hf i hi).comp (by fun_prop) hh)
    (fun _ hx => hz _ (hh hx)) (by linarith)

theorem relation_globalExt (hP : 0 < P)
    (hf : ∀ i ∈ s, ContDiffOn ℝ (4*L:ℕ) (f i) (Icc 0 1))
    (hz : ∀ t ∈ Icc (0:ℝ) 1, ∑ i ∈ s, F i (f i t) = 0) (t : ℝ) :
    ∑ i ∈ s, F i (globalExt L P (f i) t) = 0 :=
  relation_globalRep (f:=fun i => extend L P (f i)) (F:=F)
    (fun i hi => extend_smooth hP (hf i hi)) (fun _ hx => relation_extend hf hz P hx.2) t

open GridSymbol
def imaginary (z : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ z)

variable {a : ℤ → ℝ → ℂ} {c : ℝ → ℝ → ℝ}

theorem modes_real (hP : 0 < P)
    (hf : ∀ m ∈ Finset.Icc (-1:ℤ) 1, ContDiffOn ℝ (4*L:ℕ) (a m) (Icc 0 1))
    (hc : ∀ x ∈ Icc (0:ℝ) 1, ∀ θ, (c x θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * a m x)
    (t θ : ℝ) :
    (∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * globalExt L P (a m) t).im = 0 := by
  rw [Complex.im_sum]
  apply relation_globalExt (F:=fun m => imaginary (phase m θ)) hP hf _ t
  intro x hx
  change ∑ m ∈ Finset.Icc (-1:ℤ) 1, (phase m θ * a m x).im = 0
  rw [← Complex.im_sum,← hc x hx,Complex.ofReal_im]

theorem modes_real_rep
    (hf : ∀ m ∈ Finset.Icc (-1:ℤ) 1, ContDiffOn ℝ n (a m) (Icc (-1) 1))
    (hc : ∀ x ∈ Icc (-1:ℝ) 1, ∀ θ, (c x θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * a m x)
    (t θ : ℝ) :
    (∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * GridSeed.globalRep n (a m) t).im = 0 := by
  rw [Complex.im_sum]
  apply relation_globalRep (F:=fun m => imaginary (phase m θ)) hf _ t
  intro x hx
  change ∑ m ∈ Finset.Icc (-1:ℤ) 1, (phase m θ * a m x).im = 0
  rw [← Complex.im_sum,← hc x hx,Complex.ofReal_im]

end FourierSchur.GridCutoff

end
end

-- Modular Shear
section

/-! # Appendix E.3, finite error of a single modular shear -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.ModularShear

open Finset MeasureTheory Shears ShearGradient ShearTranslation ShearCells CellPermutation
open scoped InnerProductSpace

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem normalized (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) :
    MemLp (wave s x) 2 volume ∧ (∫ z, energy (wave s x) z) = 1 := by
  let f := fun u : I → ℕ => x u • basisWave u
  let F := ∑ u ∈ s, f u
  have h (u : I → ℕ) : ∀ᵐ z ∂volume, f u z = x u * array u z := by
    filter_upwards [Lp.coeFn_smul (x u) (basisWave u), (array_memLp u).coeFn_toLp] with z hz hb
    change (basisWave u) z = _ at hb
    change (x u • basisWave u) z = _
    rw [hz, Pi.smul_apply, smul_eq_mul, hb]
  have he : ⇑F =ᵐ[volume] wave s x := by
    filter_upwards [Lp.coeFn_fun_finsetSum s f, ae_all_iff.mpr h] with z hz h'
    change (∑ u ∈ s, f u) z = _
    rw [hz]
    exact sum_congr rfl fun u _ => h' u
  refine ⟨(Lp.memLp F).ae_eq he, ?_⟩
  have hsq : (∫ z, energy (wave s x) z) = ∫ z, ‖F z‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [hz]
    rfl
  rw [hsq, integral_square, ← hx]
  apply Complex.ofReal_injective
  have hs : ⟪F,F⟫_ℂ = (‖F‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K _
  rw [Complex.ofReal_pow, ← hs, Complex.ofReal_sum]
  unfold F f
  rw [array_orthonormal.inner_sum]
  exact sum_congr rfl fun u _ => by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

theorem mean_size (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l) :
    Integrable (weighted size (wave s x)) ∧
    (∫ z, weighted size (wave s x) z) ≤ (Fintype.card I : ℝ) + l := by
  let f := fun i (z : I → ℂ) => ‖shiftedWave i s x z‖ ^ 2
  have hi : ∀ i ∈ univ, Integrable (f i) :=
    fun i _ => energy_integrable (Lp.memLp (shiftedWave i s x))
  have he : weighted size (wave s x) =ᵐ[volume] fun z => ∑ i, f i z := by
    filter_upwards [ae_all_iff.mpr (fun i => shifted_representative i s x)] with z hz
    rw [weighted, size, energy, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [show f i z = ‖shiftedWave i s x z‖ ^ 2 from rfl, hz i, norm_mul, mul_pow]
    rfl
  refine ⟨(integrable_finsetSum univ hi).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_finsetSum _ hi]
  unfold f
  simp_rw [integral_square]
  exact radius_bound s x hx l hl

theorem changed_size (s : Finset (I ⊕ I → ℕ)) (x : (I ⊕ I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l)
    {R : Pair I → Phase I} (hR : MeasurePreserving R volume volume)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hr : ∀ p, size p.1 + size p.2 ≤ C * size (R p)) :
    Integrable (weighted (moment δ) (wave s x ∘ R)) ∧
    (∫ p, weighted (moment δ) (wave s x ∘ R) p) ≤
      δ + C * ((Fintype.card (I ⊕ I) : ℝ) + l) := by
  obtain ⟨hi,he⟩ := normalized s x hx
  obtain ⟨hm,hb⟩ := mean_size s x hx l hl
  let g := fun z => δ * energy (wave s x) z + C * weighted size (wave s x) z
  have hg : Integrable g := ((energy_integrable hi).const_mul δ).add (hm.const_mul C)
  have hh (p : Pair I) :
      ‖weighted (moment δ) (wave s x ∘ R) p‖ ≤ g (R p) := by
    have hn : 0 ≤ moment δ p := add_nonneg (add_nonneg hδ (size_nonneg _)) (size_nonneg _)
    have hp : 0 ≤ energy (wave s x ∘ R) p := sq_nonneg _
    rw [weighted, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn hp)]
    unfold g weighted
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold moment; linarith [hr p]) hp
  have hf : Integrable (weighted (moment δ) (wave s x ∘ R)) := by
    refine (hR.integrable_comp_of_integrable hg).mono' ?_ (ae_of_all _ hh)
    have hmR := hR.measurable
    unfold weighted moment size energy wave array occupation
    fun_prop
  refine ⟨hf, (integral_mono hf (hR.integrable_comp_of_integrable hg)
    (fun p => (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hh p))).trans ?_⟩
  change (∫ p, g (R p)) ≤ _
  rw [← integral_map hR.measurable.aemeasurable (f := g) (by rw [hR.map_eq]; exact hg.1), hR.map_eq]
  unfold g
  rw [integral_add ((energy_integrable hi).const_mul _) (hm.const_mul _), integral_const_mul,
    integral_const_mul, he, mul_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hC)

omit [DecidableEq I] in
theorem size_join (p : Pair I) : size (join p) = size p.1 + size p.2 := by
  unfold size
  rw [Fintype.sum_sum_type]
  rfl

omit [DecidableEq I] in
theorem size_pushed {A : (I → ℂ) → I → ℂ} (ha : ∀ z, size (A z) ≤ size z) (p : Pair I) :
    size p.1 + size p.2 ≤ 3 * size (pushed A p) := by
  have h := size_sub (p.2 + A p.1) (A p.1)
  rw [add_sub_cancel_right] at h
  rw [pushed, size_join]
  change _ ≤ 3 * (size p.1 + size (p.2 + A p.1))
  linarith [ha p.1, size_nonneg (p.2 + A p.1)]

omit [DecidableEq I] in
theorem size_approx {A B : (I → ℂ) → I → ℂ} (ha : ∀ z, size (A z) ≤ size z)
    {δ : ℝ} (hab : ∀ z, size (B z - A z) ≤ δ) (z : I → ℂ) :
    size (B z) ≤ 2 * (δ + size z) := by
  have h := size_add (B z - A z) (A z)
  rw [sub_add_cancel] at h
  linarith [ha z, hab z]

def state (s : Finset (I ⊕ I → ℕ)) (x : (I ⊕ I → ℕ) → ℂ)
    (T : Phase I →ₗ[ℝ] Phase I) (p : Pair I) := wave s x (T (join p))

def shifted (s : Finset (I ⊕ I → ℕ)) (x : (I ⊕ I → ℕ) → ℂ)
    (T : Phase I →ₗ[ℝ] Phase I) (A : (I → ℂ) → I → ℂ)
    (p : Pair I) := wave s x (T (pushed A p))

def error (h δ C m : ℝ) := C * δ * (4 * m) + 2 * (4*h^2) * ((δ+C*m) + (δ+(3*C)*m))

variable {N : ℕ} [NeZero N]

theorem one_step (hn : 4 ≤ N) (he : Even N)
    (s : Finset (I ⊕ I → ℕ)) (x : (I ⊕ I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l)
    {A : (I → ℂ) → I → ℂ} (ha : Measurable A) (hu : ∀ y, size (A y) ≤ size y)
    (d : Code N I → Delta I) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdisp : ∀ k, ∀ y ∈ boxC k, size (liftDelta (Grid.spacing N) (d k) - A y) ≤ δ)
    (T : Phase I →ₗ[ℝ] Phase I) (ht : MeasurePreserving T volume volume)
    {C : ℝ} (hC : 0 ≤ C) (hT : ∀ z, size (T z) ≤ C * size z)
    (hiT : ∀ z, size z ≤ C * size (T z)) :
    ∑ p, ‖amplitude (permute d p) (state s x T) - amplitude p (shifted s x T A)‖ ^ 2 ≤
      error (Grid.spacing N) δ C ((Fintype.card (I ⊕ I) : ℝ) + l) := by
  let B := extend d A
  have hb : Measurable B := extend_measurable d ha
  have hv : ∀ z, size (B z - A z) ≤ δ := extend_bound d hδ hdisp
  have hf := (normalized s x hx).1.comp_measurePreserving (ht.comp (join_volume (I := I)))
  have hg := (normalized s x hx).1.comp_measurePreserving (ht.comp (pushed_volume A ha))
  have h₁ := changed_size s x hx l hl (ht.comp join_volume) hC hδ
    (fun p => (size_join p).symm.trans_le (hiT (join p)))
  have h₂ := changed_size s x hx l hl (ht.comp (pushed_volume A ha))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hC) hδ (fun p => by
      rw [mul_assoc]; exact (size_pushed hu p).trans
        (mul_le_mul_of_nonneg_left (hiT (pushed A p)) (by norm_num)))
  refine (finite_bound hn he d hb (fun k _ hy => extend_cell d A k hy) hδ
    (size_approx hu hv) (f := state s x T) (g := shifted s x T A) hf hg h₁.1 h₂.1).trans ?_
  exact add_le_add (transformed s x hx l hl ha hb hδ hv T ht hC hT)
    (mul_le_mul_of_nonneg_left (add_le_add h₁.2 h₂.2) (by positivity))

end FourierSchur.ModularShear

end
end

-- Design Fixed
section

/-! # Lemma 7.3. Fixed vectors for the balanced representation

A balanced action on two words is conjugation of the corresponding
kernel. An injective word determines its commutant in the stable range.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.DesignFixed
open DesignWalk
open DesignGram (e e_apply scale)
open Haar (power Word Kernel Intertwines rotate left right)
open scoped Classical

variable {d t : ℕ}

def unpack (x : Space t d) : Kernel t d ℂ := fun i j => x (i,j)

theorem unpack_injective : Function.Injective (unpack (t:=t) (d:=d)) := by
  intro x y h
  apply PiLp.ext
  rintro ⟨i,j⟩
  exact congrFun (congrFun h i) j

theorem unpack_rep (U : Haar.Group d) (x : Space t d) :
    unpack (rep t d U x) = rotate U (unpack x) := by
  funext i j
  simp only [unpack,rep_apply,Fintype.sum_prod_type,Haar.balanced_eq,rotate,left,right,
    smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem mem_iff (x : Space t d) :
    x ∈ fixed (rep t d) ↔ ∀ U : Haar.Group d, Intertwines (unpack x) U.val := by
  constructor
  · intro h U
    have hr : rotate U (unpack x) = unpack x := (unpack_rep U x).symm.trans
      (congrArg unpack (h U))
    have he := congrArg (right U.val) hr
    rw [rotate,Haar.commute,Haar.right_mul,U.property.1,Haar.right_one] at he
    exact fun i j => congrFun (congrFun he i) j
  · intro h U
    have he : left U.val (unpack x) = right U.val (unpack x) :=
      funext fun i => funext fun j => h U i j
    apply unpack_injective
    rw [unpack_rep,rotate,← Haar.commute,he,Haar.right_mul,U.property.2,Haar.right_one]

theorem relabel (U : Haar.Mat d) (π : Equiv.Perm (Fin t)) (i k : Word t d) :
    power U i (k ∘ π) = power U (i ∘ π.symm) k := by
  unfold power
  rw [← Equiv.prod_comp π (fun a => U ((i ∘ π.symm) a) (k a))]
  simp only [Function.comp_apply,Equiv.symm_apply_apply]

theorem mem_fixed (π : Equiv.Perm (Fin t)) : e d t π ∈ fixed (rep t d) := by
  apply (mem_iff _).mpr
  intro U i k
  simp only [unpack,e_apply,smul_eq_mul]
  rw [Finset.sum_eq_single (k ∘ π),Finset.sum_eq_single (i ∘ π.symm)]
  · rw [if_pos rfl,if_pos (by funext a; simp),relabel]
  · intro x _ hx
    have he : i ≠ x ∘ π := by
      rintro rfl
      apply hx
      funext a
      simp
    rw [if_neg he,mul_zero]
  · simp
  · intro x _ hx
    rw [if_neg hx,mul_zero]
  · simp

theorem scale_ne (ht : t ≤ d) : (scale d t : ℂ) ≠ 0 := by
  cases t with
  | zero => simp [scale]
  | succ t =>
    have hd : 0 < d := by omega
    apply Complex.ofReal_ne_zero.mpr
    unfold scale
    positivity

theorem decompose (ht : t ≤ d) {x : Space t d} (hx : x ∈ fixed (rep t d)) :
    ∃ c : Equiv.Perm (Fin t) → ℂ, x = ∑ π, c π • e d t π := by
  let q : Word t d := Fin.castLE ht
  have he : Function.Injective q := fun _ _ h => Fin.ext (congrArg (fun j : Fin d => j.val) h)
  refine ⟨fun π => unpack x (q ∘ π) q / (scale d t : ℂ),?_⟩
  apply PiLp.ext
  rintro ⟨i,k⟩
  have h := Haar.stable_commutant ((mem_iff x).mp hx) he i k
  refine h.trans ?_
  rw [Moments.permutationExpansion,WithLp.ofLp_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [PiLp.smul_apply,smul_eq_mul,e_apply]
  by_cases hu : i = k ∘ π
  · have hv : ∀ j, i j = k (π j) := fun j => congrFun hu j
    rw [if_pos hv,if_pos hu,div_mul_cancel₀ _ (scale_ne ht)]
  · have hv : ¬ ∀ j, i j = k (π j) := fun h => hu (funext h)
    rw [if_neg hv,if_neg hu,mul_zero]

theorem stable (ht : t ≤ d) :
    fixed (rep t d) = Submodule.span ℂ (Set.range (e d t)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨c,rfl⟩ := decompose ht hx
    exact Submodule.sum_mem _ fun π _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self π))
  · apply Submodule.span_le.mpr
    rintro _ ⟨π,rfl⟩
    exact mem_fixed π

end FourierSchur.DesignFixed

end
end

-- Design Split
section

/-! # Lemma 7.3. Product rule for permutation states under a register split -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignGram
open scoped Classical
variable {d f g t : ℕ}

theorem scale_split (s : Fin d ≃ Fin f × Fin g) :
    scale d t = scale f t * scale g t := by
  have h : d = f * g := by simpa using Fintype.card_congr s
  rw [scale,scale,scale,h,Nat.cast_mul,mul_pow,Real.sqrt_mul (by positivity),mul_inv]

theorem e_split (s : Fin d ≃ Fin f × Fin g) (π : Equiv.Perm (Fin t))
    (w : DesignWalk.Ind t d) :
    e d t π w =
      e f t π (fun u => (s (w.1 u)).1,fun u => (s (w.2 u)).1) *
      e g t π (fun u => (s (w.1 u)).2,fun u => (s (w.2 u)).2) := by
  rcases w with ⟨x,y⟩
  have he : (x = y ∘ π) ↔
      (fun u => (s (x u)).1) = (fun u => (s (y u)).1) ∘ π ∧
      (fun u => (s (x u)).2) = (fun u => (s (y u)).2) ∘ π := by
    refine ⟨fun h => by rw [h];exact ⟨rfl,rfl⟩,?_⟩
    rintro ⟨ha,hb⟩
    exact funext fun i => s.injective (Prod.ext (congrFun ha i) (congrFun hb i))
  simp only [e_apply,he,scale_split (t:=t) s,Complex.ofReal_mul]
  split_ifs <;> first | rfl | simp_all

end FourierSchur.DesignGram

end
end

-- Design Walk Coordinates
section

/-! # Lemma 7.3. The qubit and matrix alphabets use the same binary coordinates -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignWalk
open MPSCoordinates (index)
open Model (Bits UnitaryOn)
open scoped Matrix.Norms.L2Operator Classical

def coordinate (b : ℕ) : Model.Space b ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2^b)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (index b)

def conjugate {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) :
    (E ≃ₗᵢ[ℂ] E) ≃* (F ≃ₗᵢ[ℂ] F) where
  toFun U := e.symm.trans (U.trans e)
  invFun V := e.trans (V.trans e.symm)
  left_inv U := by ext x; simp
  right_inv V := by ext x; simp
  map_mul' U V := by ext x; simp

def asMatrix (b : ℕ) : UnitaryOn b ≃* Haar.Group (2^b) :=
  (conjugate (coordinate b)).trans (matrixEquiv (Fin (2^b))).symm

variable {b : ℕ}

theorem coordinate_apply (x : Model.Space b) (i : Bits b) :
    coordinate b x (index b i) = x i := by
  simp [coordinate]

theorem coordinate_single (j : Bits b) :
    coordinate b (EuclideanSpace.single j 1) = EuclideanSpace.single (index b j) 1 := by
  ext i
  obtain ⟨i,rfl⟩ := (index b).surjective i
  simp [coordinate_apply,PiLp.single_apply]

theorem coordinate_action (U : UnitaryOn b) (x : Model.Space b) :
    matrixEquiv _ (asMatrix b U) (coordinate b x) = coordinate b (U x) := by
  change matrixEquiv _ ((matrixEquiv _).symm (conjugate (coordinate b) U))
    (coordinate b x) = _
  rw [MulEquiv.apply_symm_apply]
  change coordinate b (U ((coordinate b).symm (coordinate b x))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem entry (U : UnitaryOn b) (i j : Bits b) :
    (asMatrix b U).val (index b i) (index b j) = U (EuclideanSpace.single j 1) i := by
  rw [← coordinate_apply (U _) i,← coordinate_action,coordinate_single]
  change _ = ∑ k, (asMatrix b U).val (index b i) k *
    (EuclideanSpace.single (index b j) (1 : ℂ)) k
  simp [PiLp.single_apply]

end FourierSchur.DesignWalk

end
end

-- Design Walk Haar
section

/-! # Lemma 7.3. Haar averaging is the projection onto the fixed space -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.DesignWalk
open MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator Classical
attribute [local instance] Haar.compact_group Haar.groupMeasurable Haar.groupBorel
  Haar.probability Haar.left_invariant

variable {t d : ℕ}

theorem rep_continuous (x : Space t d) : Continuous (fun U => rep t d U x) := by
  have h : Continuous (fun U => (rep t d U x).ofLp) := by
    apply continuous_pi
    intro i
    change Continuous fun U => rep t d U x i
    simp only [rep_apply]
    exact continuous_finsetSum _ fun j _ =>
      (Haar.balanced_continuous _ _ _ _).mul continuous_const
  exact (PiLp.continuous_toLp 2 (fun _ : Ind t d => ℂ)).comp h

variable [NeZero d]

theorem integrable_rep (x : Space t d) :
    Integrable (fun U => rep t d U x) (Haar.measure d) :=
  (rep_continuous x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem haar_mem (x : Space t d) :
    (∫ U, rep t d U x ∂Haar.measure d) ∈ fixed (rep t d) := by
  intro g
  let L := (rep t d g).toLinearIsometry
  change L _ = _
  rw [← L.integral_comp_comm (fun U => rep t d U x)]
  have he (U : Haar.Group d) : L (rep t d U x) = rep t d (g*U) x := (act _ _ _ _).symm
  simp only [he]
  exact integral_mul_left_eq_self (μ:=Haar.measure d) (fun U => rep t d U x) g

theorem inner_average (x y : Space t d) :
    ⟪y,∫ U, rep t d U x ∂Haar.measure d⟫_ℂ =
      ∫ U, ⟪y,rep t d U x⟫_ℂ ∂Haar.measure d :=
  ((innerSL ℂ y).integral_comp_comm (integrable_rep x)).symm

theorem haar_projection (x : Space t d) :
    (fixed (rep t d)).starProjection x = ∫ U, rep t d U x ∂Haar.measure d := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (haar_mem x)
  intro y hy
  change ∀ g, rep t d g y = y at hy
  have e (g : Haar.Group d) : ⟪y,rep t d g x⟫_ℂ = ⟪y,x⟫_ℂ := by
    rw [← hy g,(rep t d g).inner_map_map,hy g]
  rw [inner_sub_right,inner_average]
  simp [e]

theorem haar_coeff (i j : Ind t d) :
    ⟪basis i,(fixed (rep t d)).starProjection (basis j)⟫_ℂ =
      ∫ U, Haar.balanced i.1 i.2 j.1 j.2 U ∂Haar.measure d := by
  rw [haar_projection,inner_average]
  simp only [coeff]

end FourierSchur.DesignWalk

end
end

-- Exterior Power Moment Word
section

/-! Ordered exterior moments. A bracket identifies one outgoing endpoint
and removes an occurrence, leaving the other endpoint at the same position. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.ExteriorPowerMoment
open Transfer Finset
open scoped Classical
variable {V G : Type} [DecidableEq V] [DecidableEq G] {N : ℕ}

abbrev Reg (G : Type) (N r : ℕ) := States (G × Fin r) N
structure Model (G : Type) [DecidableEq G] (A : Type) [Ring A] [Algebra ℂ A] (r : ℕ)
    {N : ℕ} (I : Finset (Fin N)) where
  op : G → Fin N → Fin N → A
  ev : A →ₗ[ℂ] ℂ
  unit : ev 1 = 1
  bracket : ∀ g h u v a b,
    op g u v * op h a b - op h a b * op g u v =
      (r : ℂ)⁻¹ • ((if g = h ∧ u = b then op h a v else 0) -
        (if g = h ∧ a = v then op h u b else 0))
  left : ∀ g u v, v ∉ I ∨ u ∈ I → ∀ B, ev (op g u v * B) =
      if u = v ∧ v ∈ I then ev B else 0
  right : ∀ g u v, u ∉ I → ∀ B, ev (B * op g u v) = 0

def occupation (G : Type) [DecidableEq G] {r : ℕ} (hr : 0 < r) (I : Finset (Fin N)) :
    Model G (End (Reg G N r)) r I where
  op := entry r
  ev := {
    toFun := fun A => A (ket _ I) (fun _ => I)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  unit := by change ket (G × Fin r) I (fun _ => I) = 1; simp [ket]
  bracket := entry_lie r
  left := fun g u v h B => entry_bra hr _ _ h _
  right := by
    intro g u v h B
    change B (entry r g u v (ket _ I)) (fun _ => I) = 0
    rw [entry_ket r g _ h,map_zero]
    rfl

variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} {I : Finset (Fin N)}

def word (R : Model G A r I) (g : V → G) (x y : V → Fin N) (L : List V) : A :=
  (L.map fun j => R.op (g j) (x j) (y j)).prod

omit [DecidableEq V] in
theorem word_cons (R : Model G A r I) (g : V → G) (x y : V → Fin N) (i : V) (L : List V) :
    word R g x y (i::L) = R.op (g i) (x i) (y i) * word R g x y L := by
  simp [word]

theorem word_update (R : Model G A r I) (g : V → G) (x y : V → Fin N) {i : V} {L : List V}
    (hi : i ∉ L) (u v : Fin N) :
    word R g (Function.update x i u) (Function.update y i v) L = word R g x y L := by
  unfold word
  congr 1
  exact List.map_congr_left fun j hj => by
    simp only [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]

def merge (R : Model G A r I) (g : V → G) (x y : V → Fin N) (i j : V) (L : List V) :
    A :=
  (r : ℂ)⁻¹ • ((if g i = g j ∧ x i = y j then word R g x (Function.update y j (y i)) L else 0)
    - (if g i = g j ∧ x j = y i then word R g (Function.update x j (x i)) y L else 0))

theorem merge_head (R : Model G A r I) (g : V → G) (x y : V → Fin N) (i j : V) {L : List V}
    (hj : j ∉ L) :
    merge R g x y i j (j::L) = (R.op (g i) (x i) (y i) * R.op (g j) (x j) (y j)
      - R.op (g j) (x j) (y j) * R.op (g i) (x i) (y i)) * word R g x y L := by
  have h₁ := word_update R g x y hj (x j) (y i)
  have h₂ := word_update R g x y hj (x i) (y j)
  rw [Function.update_eq_self] at h₁ h₂
  simp only [merge,word_cons,Function.update_self,h₁,h₂,R.bracket,smul_mul_assoc,
    sub_mul,ite_mul,zero_mul]

theorem merge_cons (R : Model G A r I) (g : V → G) (x y : V → Fin N) (i j k : V) (L : List V)
    (hne : k ≠ j) :
    merge R g x y i j (k::L) = R.op (g k) (x k) (y k) * merge R g x y i j L := by
  simp only [merge,word_cons,Function.update_of_ne hne,mul_smul_comm,mul_sub,mul_ite,mul_zero]

theorem commute_word (R : Model G A r I) (g : V → G) (x y : V → Fin N) (i : V) {L : List V}
    (hl : L.Nodup) :
    R.op (g i) (x i) (y i) * word R g x y L -
      word R g x y L * R.op (g i) (x i) (y i) =
        ∑ j ∈ L.toFinset, merge R g x y i j L := by
  induction L with
  | nil => simp [word]
  | cons k L ih =>
    obtain ⟨hk,ht⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons,sum_insert (by simpa using hk),merge_head _ _ _ _ _ _ hk]
    have hh : (∑ j ∈ L.toFinset, merge R g x y i j (k::L)) =
        R.op (g k) (x k) (y k) * ∑ j ∈ L.toFinset, merge R g x y i j L := by
      rw [mul_sum]
      exact sum_congr rfl fun j hj => merge_cons _ _ _ _ _ _ _ _
        (fun e => hk (e.symm ▸ List.mem_toFinset.mp hj))
    rw [hh,← ih ht,word_cons,sub_mul,mul_sub]
    simp only [mul_assoc]
    abel

end FourierSchur.ExteriorPowerMoment

end
end

-- Query Segments Sample
section

/-! # Exact three-point residue recovery including the constant spectral component -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegments
open Transport QueryCoefficients

def sample (j : Fin 3) := (j.val:ℝ) * angle

variable {R : Type*} [CStarAlgebra R]

theorem field_chart (B P Q : R) (x : ℝ) :
    Infinity.field B P Q x =
      B + Real.cos x • (P+Q) + Real.sin x • (Complex.I • (P-Q)) := by
  rw [Infinity.field,cis,cis,Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,
    Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  simp only [add_smul,mul_smul,neg_smul,Complex.coe_smul,smul_sub,smul_add]
  abel

theorem interpolate (B P Q : R) (x : ℝ) :
    Infinity.field B P Q x =
      ∑ i : Fin 3, weight x (sample i) • Infinity.field B P Q (sample i) := by
  rw [Fin.sum_univ_three]
  simp only [sample,Fin.val_zero,Fin.val_one,show ((2 : Fin 3).val) = 2 from rfl,
    Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_mul,one_mul]
  exact eq_F_4 _ _ _ _ (field_chart B P Q) x

theorem average (B P Q : R) :
    B = ∑ i : Fin 3, (1/3:ℝ) • Infinity.field B P Q (sample i) := by
  have hc : Real.cos angle = -1/2 := by
    rw [show angle = Real.pi - Real.pi / 3 by unfold angle; ring,
      Real.cos_pi_sub,Real.cos_pi_div_three]
    ring
  have ht : 2*angle = 2*Real.pi - angle := by unfold angle; ring
  rw [Fin.sum_univ_three]
  simp only [sample,Fin.val_zero,Fin.val_one,show ((2 : Fin 3).val) = 2 from rfl,
    Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_mul,one_mul,
    field_chart,ht,Real.sin_two_pi_sub,Real.cos_two_pi_sub,hc,Real.cos_zero,Real.sin_zero]
  module

variable {q : ℕ}

def Signal (Z : Fin q → R) (ε : ℝ) (H : ℝ → R) : Prop :=
  ∃ (g : Fin q → Profile) (α : Fin q → ℝ) (ν s : ℝ),
    (∀ i, Valid (g i)) ∧ (∀ i, |α i| ≤ 1) ∧ 0 ≤ ν ∧ |s| ≤ ε ∧
    ∀ t : ℝ, H t = s • ∑ i, (α i * value (g i) t (ν*t)) • Z i

theorem constant_signal {Z : Fin q → R} {ε s : ℝ}
    (α : Fin q → ℝ) (hα : ∀ i, |α i| ≤ 1) (hs : |s| ≤ ε) :
    Signal Z ε (fun _ => s • ∑ i, α i • Z i) := by
  refine ⟨fun _ => .constant,α,0,s,fun _ => trivial,hα,le_rfl,hs,fun t => ?_⟩
  simp only [value,mul_one]

end FourierSchur.QuerySegments

end
end

-- Query Segments Split
section

/-! # Geometric subdivision of (6.3) with explicit frequency and offset -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegments
open Set NormedSpace Filter Topology Connection ConnectionCommute

variable {A : Type*} [CStarAlgebra A] {B P Q W : A} {T δ : ℝ} {n : ℕ}

def oscillatory (B P Q : A) (x d t : ℝ) : A :=
  (d/(1+d*t)) • Infinity.field B P Q (x*(1+d*t))

inductive SplitOK (B P Q : A) (T δ : ℝ) : (ℝ → A) → Prop
| first {a : ℝ} (ha : |a| ≤ δ) : SplitOK B P Q T δ (fun _ => a • (B+P+Q))
| last {a : ℝ} (ha : |a| ≤ δ) : SplitOK B P Q T δ (fun _ => a • B)
| interior {x d : ℝ} (hx : x ∈ Ioc (0:ℝ) (Real.exp T)) (hd : d ∈ Icc (0:ℝ) δ) :
    SplitOK B P Q T δ (oscillatory B P Q x d)

theorem oscillatory_deriv {U : ℝ → A} {x d t : ℝ} (hx : 0 < x)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hu : ∀ y > 0, HasDerivAt U (twist B P Q y * U y) y) :
    HasDerivAt (fun s => U (x*(1+d*s)))
      (oscillatory B P Q x d t * U (x*(1+d*t))) t := by
  have hp : 0 < x*(1+d*t) := by positivity
  have hx' : HasDerivAt (fun s => x*(1+d*s)) (x*d) t := by
    simpa using ((((hasDerivAt_id' t).const_mul d).const_add 1).const_mul x)
  refine ((hu _ hp).scomp t hx').congr_deriv ?_
  rw [twist,oscillatory,← smul_mul_assoc,smul_smul]
  congr 2
  field_simp

def start (T : ℝ) (n i : ℕ) := cutoff T * (1 + stretch T n)^i

theorem Mesh.start_pos (h : Mesh T δ n) (i : ℕ) : 0 < start T n i := by
  have hp := h.cut.1
  have hs := h.stretch_bounds.1
  unfold start
  positivity

theorem Mesh.start_mem (h : Mesh T δ n) (i : ℕ) (hi : i < 2*n) :
    start T n i ∈ Ioc (0:ℝ) (Real.exp T) := by
  refine ⟨h.start_pos i,?_⟩
  have hm : start T n i ≤ cutoff T * (1+stretch T n)^(2*n) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (le_add_of_nonneg_right h.stretch_bounds.1) hi.le) h.cut.1.le
  rwa [stretch_end h,cutoff,Real.exp_neg,inv_inv] at hm

theorem split_interior (h : Mesh T δ n) {U : ℝ → A}
    (hu : ∀ x > 0, U x ∈ unitary A)
    (hd : ∀ y > 0, HasDerivAt U (twist B P Q y * U y) y) :
    Uses (SplitOK B P Q T δ) (2*n) (U (cutoff T)⁻¹ * star (U (cutoff T))) := by
  have hs := h.stretch_bounds.1
  have j := Uses.subdivision (n := 2*n) (ok := SplitOK B P Q T δ)
    (fun i t => U (start T n i * (1 + stretch T n*t)))
    (fun i => oscillatory B P Q (start T n i) (stretch T n))
    (fun i hi => SplitOK.interior (h.start_mem i hi) h.stretch_bounds)
    (fun i t ht => hu _ (mul_pos (h.start_pos i) (by have := ht.1; positivity)))
    (fun i _ t ht => oscillatory_deriv (h.start_pos i) hs ht.1 hd)
    (fun i => by simp only [start,mul_one,mul_zero,add_zero,pow_succ,mul_assoc])
  simpa only [start,mul_zero,add_zero,mul_one,pow_zero,stretch_end h] using j

theorem split (h : Mesh T δ n) (hw : Split B P Q W) :
    ∃ V, Uses (SplitOK B P Q T δ) (4*n) V ∧ ‖V-W‖ ≤ twistCost B P Q * cutoff T := by
  obtain ⟨hb,hp,_,U,h0,hd,hl⟩ := hw
  have hq : star Q = -P := by
    have he := congrArg star hp
    rw [star_star,star_neg] at he
    rw [he,neg_neg]
  have hsum : star (B+P+Q) = -(B+P+Q) := by rw [star_add,star_add,hb,hp,hq]; abel
  have hu : ∀ x > 0, U x ∈ unitary A := propagator_unitary isOpen_Ioi isPreconnected_Ioi
    (fun t _ => twist_skew B P Q hb hp t) hd (by norm_num : (1:ℝ) ∈ Ioi (0:ℝ)) h0
  have hi := Infinity.infinite_endpoint B P Q U hb hu
    (fun t ht => by simpa only [twist,smul_mul_assoc] using hd t ht)
  refine ⟨_,?_,regularized_value ?_ hl h.cut⟩
  · have hv : Uses (SplitOK B P Q T δ) n (exp (Real.log (cutoff T) • (B+P+Q))) :=
      Uses.frame h.nonzero hsum (.first h.log_cut)
    have hv' : Uses (SplitOK B P Q T δ) n (exp (Real.log (cutoff T) • B)) :=
      Uses.frame h.nonzero hb (.last h.log_cut)
    rw [transport,strip_star hsum,Infinity.framed,Infinity.frame,← mul_assoc,
      mul_assoc _ (U _),show 4*n = n + 2*n + n by omega]
    exact (hv'.join (split_interior h hu hd)).join hv
  refine combine_limits (C := ‖P‖ + ‖Q‖)
    (fun t ht => stripped_unitary (B+P+Q) U hsum (hu t ht.1)) ?_ hi
  refine stripped_limit _ _ hsum (by norm_num) (by positivity) (fun t ht => hu t ht.1) ?_
  intro t ht
  refine ⟨_,twist_remainder B P Q ht.1,?_⟩
  rw [show t⁻¹ • (B+P+Q) + (twist B P Q t - t⁻¹ • (B+P+Q)) = twist B P Q t by abel]
  exact hd t ht.1

end FourierSchur.QuerySegments

end
end

-- Twist Signal
section

/-! # Lemma F.2. Bounds for the regularized edge generators -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistSignal

open Set FourierSchur.TwistData FourierSchur.Connection
open FourierSchur.Transport FourierSchur.Infinity

variable {A : Type*} [CStarAlgebra A] (X Y : Signal A)

def cost (X : Signal A) : ℝ := ‖X.b‖+‖X.p‖+‖X.q‖

theorem nonneg : 0 ≤ cost X := by unfold cost; positivity

theorem value_add : (combine X Y).value = X.value + Y.value := by
  simp only [Signal.value,combine]
  abel

theorem wave_add (t : ℝ) : (combine X Y).wave t = X.wave t + Y.wave t := by
  simp only [Signal.wave,combine,field,smul_add]
  abel

theorem coeff_add (t : ℝ) : (combine X Y).coeff t = X.coeff t + Y.coeff t := by
  change t⁻¹ • (combine X Y).wave t = _
  rw [wave_add,smul_add]
  rfl

theorem wave_zero : X.wave 0 = X.value := by simp [Signal.wave,Signal.value,field,cis]

theorem value_skew : star X.value = -X.value := by
  have hq : star X.q = -X.p := by rw [← neg_eq_iff_eq_neg.mpr X.hp,star_neg,star_star]
  rw [Signal.value,star_add,star_add,X.hb,X.hp,hq]
  abel

theorem coeff_skew (x : ℝ) : star (X.coeff x) = -X.coeff x :=
  twist_skew X.b X.p X.q X.hb X.hp x

theorem smooth : ContDiffOn ℝ 1 X.coeff (Ioi 0) := by
  unfold Signal.coeff twist field cis
  refine ContDiffOn.smul (𝕜':=ℝ) (contDiffOn_id.inv fun x hx => ne_of_gt (show 0 < x from hx)) ?_
  have hr : ContDiff ℝ 1 (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
  have hi : ContDiff ℝ 1 (fun x : ℝ => Complex.exp ((x:ℂ)*Complex.I)) :=
    (hr.mul contDiff_const).cexp
  exact ((contDiff_const.add (hi.smul contDiff_const)).add
    ((hi.comp contDiff_id.neg).smul contDiff_const)).contDiffOn

theorem zerobound : ‖X.b‖ ≤ cost X := by
  unfold cost
  linarith [norm_nonneg X.p,norm_nonneg X.q]

theorem wave_bound (x : ℝ) : ‖X.wave x‖ ≤ cost X := field_bound X.b X.p X.q x

theorem coeff_bound {x : ℝ} (hx : 0 < x) : ‖X.coeff x‖ ≤ x⁻¹ * cost X := by
  change ‖x⁻¹ • X.wave x‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hx]
  exact mul_le_mul_of_nonneg_left (wave_bound X x) (by positivity)

theorem remainder_bound {x : ℝ} (hx : 0 < x) :
    ‖X.coeff x - x⁻¹ • X.value‖ ≤ cost X := by
  apply (twist_remainder X.b X.p X.q hx).trans
  unfold cost
  linarith [norm_nonneg X.b]

theorem cis_lipschitz (x y : ℝ) : ‖cis x - cis y‖ ≤ |x-y| := by
  have he : cis x - cis y = (cis (x-y)-1)*cis y := by
    rw [sub_mul,one_mul,← cis_add,sub_add_cancel]
  rw [he,norm_mul,norm_cis,mul_one]
  exact oscillation_bound _

theorem wave_lipschitz (x y : ℝ) : ‖X.wave x - X.wave y‖ ≤ |x-y| * cost X := by
  have he : X.wave x - X.wave y =
      (cis x - cis y) • X.p + (cis (-x) - cis (-y)) • X.q := by
    simp only [Signal.wave,field,sub_smul]
    abel
  rw [he]
  have h := cis_lipschitz (-x) (-y)
  rw [neg_sub_neg,abs_sub_comm] at h
  have hp : ‖X.p‖ + ‖X.q‖ ≤ cost X := by unfold cost; linarith [norm_nonneg X.b]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  exact (add_le_add (mul_le_mul_of_nonneg_right (cis_lipschitz x y) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))).trans
    (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hp (abs_nonneg _))

theorem shift_bound {x b : ℝ} (hb : 0 < b) (hx : b < x) :
    ‖X.coeff (x-b) - X.coeff x‖ ≤
      ((x-b)⁻¹*b + (x-b)⁻¹*x⁻¹*b)*cost X := by
  have h : 0 < x-b := sub_pos.mpr hx
  have hx' := hb.trans hx
  have he : X.coeff (x-b) - X.coeff x =
      (x-b)⁻¹ • (X.wave (x-b) - X.wave x) + ((x-b)⁻¹*x⁻¹*b) • X.wave x := by
    rw [show (x-b)⁻¹*x⁻¹*b = (x-b)⁻¹-x⁻¹ by field_simp; ring,sub_smul,smul_sub]
    change _ = ((x-b)⁻¹ • X.wave (x-b) - _) + _
    unfold Signal.coeff Signal.wave twist
    abel
  have hp := wave_lipschitz X (x-b) x
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hb] at hp
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    add_mul,mul_assoc (x-b)⁻¹ b]
  exact add_le_add (mul_le_mul_of_nonneg_left hp (by positivity))
    (mul_le_mul_of_nonneg_left (wave_bound X x) (by positivity))

end FourierSchur.TwistSignal

end
end

-- Query Segments Finite
section

/-! # Subdividing the two-pole transport (6.2) in the logistic coordinate -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegments
open Set NormedSpace Filter Topology Connection ConnectionCommute QueryCoefficients

variable {A : Type*} [CStarAlgebra A] {X Y W : A} {T δ : ℝ} {n : ℕ}

def logisticField (X Y : A) (u d t : ℝ) : A :=
  d • ((1-logistic (u+d*t)) • X + (-logistic (u+d*t)) • Y)

inductive FiniteOK (X Y : A) (T δ : ℝ) : (ℝ → A) → Prop
| first {a : ℝ} (ha : |a| ≤ δ) : FiniteOK X Y T δ (fun _ => a • X)
| last {a : ℝ} (ha : |a| ≤ δ) : FiniteOK X Y T δ (fun _ => a • Y)
| interior {u d : ℝ} (hu : |u| ≤ T) (hd : |d| ≤ δ) :
    FiniteOK X Y T δ (logisticField X Y u d)

theorem logistic_mem (u : ℝ) : logistic u ∈ Ioo (0:ℝ) 1 := by
  have he := Real.exp_pos (-u)
  unfold logistic
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩

theorem logistic_derivative {U : ℝ → A} (u d t : ℝ)
    (hu : ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt U (phi X Y y * U y) y) :
    HasDerivAt (fun s => U (logistic (u+d*s)))
      (logisticField X Y u d t * U (logistic (u+d*t))) t := by
  have hp := logistic_mem (u+d*t)
  refine ((hu _ hp).scomp t (logistic_deriv u d t)).congr_deriv ?_
  have h0 := hp.1.ne'
  have h1 := sub_ne_zero.mpr hp.2.ne
  rw [phi,logisticField,← smul_mul_assoc,smul_add,smul_add,
    smul_smul,smul_smul,smul_smul,smul_smul]
  congr 3 <;> field_simp; ring

def location (T : ℝ) (n i : ℕ) := -edge T + (2*edge T/n)*i

theorem Mesh.location_bound (h : Mesh T δ n) (i : ℕ) (hi : i < n) :
    |location T n i| ≤ T := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast ne_of_gt h.nonzero
  have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi.le
  have hp := h.edge_bounds.1
  have hl := h.edge_bounds.2
  have hm := mul_le_mul_of_nonneg_left hi' (show 0 ≤ 2*edge T/n by positivity)
  rw [div_mul_cancel₀ _ hn] at hm
  unfold location
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ 2*edge T/n*i by positivity]

theorem finite_interior (h : Mesh T δ n) {U : ℝ → A}
    (hu : ∀ x ∈ Ioo (0:ℝ) 1, U x ∈ unitary A)
    (hd : ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt U (phi X Y y * U y) y) :
    Uses (FiniteOK X Y T δ) n (U (1-cutoff T) * star (U (cutoff T))) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast ne_of_gt h.nonzero
  have j := Uses.subdivision (n := n) (ok := FiniteOK X Y T δ)
    (fun i t => U (logistic (location T n i + (2*edge T/n)*t)))
    (fun i => logisticField X Y (location T n i) (2*edge T/n))
    (fun i hi => FiniteOK.interior (h.location_bound i hi) h.step)
    (fun _ _ _ => hu _ (logistic_mem _))
    (fun _ _ t _ => logistic_derivative _ _ t hd)
    (fun i => by
      simp only [location,Nat.cast_succ]
      congr 2
      ring)
  have he : location T n n = edge T := by
    rw [location,div_mul_cancel₀ _ hn]; ring
  have h0 : location T n 0 = -edge T := by simp [location]
  simpa only [mul_zero,add_zero,he,h0,edge_left h,edge_right h] using j

theorem finite (h : Mesh T δ n) (hw : Phi X Y W) :
    ∃ V, Uses (FiniteOK X Y T δ) (3*n) V ∧ ‖V-W‖ ≤ (2*‖Y‖+2*‖X‖) * cutoff T := by
  obtain ⟨hx,hy,_,U,h0,hd,hl⟩ := hw
  have hu := (show TwistSites.Solution X Y U from ⟨hx,hy,h0,hd⟩).unit
  refine ⟨_,?_,regularized_value ?_ hl h.cut⟩
  · have hv : Uses (FiniteOK X Y T δ) n (exp (Real.log (cutoff T) • X)) :=
      Uses.frame h.nonzero hx (.first h.log_cut)
    have hv' : Uses (FiniteOK X Y T δ) n (exp ((-Real.log (cutoff T)) • Y)) :=
      Uses.frame h.nonzero hy (.last (by rw [neg_div,abs_neg]; exact h.log_cut))
    rw [transport,strip_star hx,stripped,← mul_assoc,mul_assoc _ (U _),
      show 3*n = n + n + n by omega]
    exact (hv'.join (finite_interior h hu hd)).join hv
  refine combine_limits ?_ (phi_finite X Y U hx hu hd)
    (phi_finite Y X (fun t => U (1-t)) hy ?_ (reflected_phi X Y U hd))
  · intro t ht
    exact stripped_unitary X U hx (hu t ⟨ht.1,by linarith [ht.2]⟩)
  · intro t ht
    exact hu (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩

end FourierSchur.QuerySegments

end
end
