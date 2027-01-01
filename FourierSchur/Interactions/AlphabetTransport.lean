import FourierSchur.RepresentationTheory.YoungClassification
import FourierSchur.HarmonicAnalysis.PieriSpectrum
import FourierSchur.Interactions.PhaseLogarithm
import FourierSchur.Discretization.GridGroverInput
import FourierSchur.CircuitPrimitives.UniformDigitPhase
import FourierSchur.Hecke.InitialState
import FourierSchur.Interactions.TwoGroupLaplacian
import FourierSchur.Hecke.SuccessiveMeasurements
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import FourierSchur.Fourier.RestrictedTransform
import Mathlib.Data.List.Induction
import Mathlib.Analysis.InnerProductSpace.Adjoint
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.HarmonicAnalysis.FockExpansion
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.Synthesis.EffectiveLibrary
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Calculus

-- Transport Alphabet
section

/-! Lemma F.6 for a level of disjoint alphabet bisections. Each rectangle
has up to four oriented parts, with arbitrary complementary workspace. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TransportAlphabet
open Collective WordCasimir TransportBracket TransportNorm TransportWords TransportBlocks
open TransportEstimate TransportRectangles BlockWidth

variable {A J : Type} [Fintype A] {k d w : ℕ} {T : A → Finset (Fin k)} {b : A → Bool}

theorem mask_preserves (hT : Separate T) (p : A → ℂ) (i j : Fin d)
    {v : V k d} (hv : v ∈ familySpace T d w) :
    mask (parts T b) Finset.univ p i j v ∈ familySpace T d w := by
  rw [mask,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro a _
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (preserve hT hv _ _ _)

theorem invariant (hT : Separate T) {δ : ℂ} {x : Op (V k d)}
    (hx : Generator (parts T b) δ x) {v : V k d} (hv : v ∈ familySpace T d w) :
    x v ∈ familySpace T d w := by
  induction hx with
  | pair hp hq hd ha hb =>
    simp only [ham,coupled,LinearMap.smul_apply,LinearMap.sum_apply,Module.End.mul_apply]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (mask_preserves hT _ _ _ (mask_preserves hT _ _ _ hv))
  | average ht h ih =>
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (ih j)

open scoped Classical in
def restrictTo (T : A → Finset (Fin k)) (P : Finset A) (a : A) :=
  if a ∈ P then T a else ∅

theorem separate_restrict (hT : Separate T) (P : Finset A) : Separate (restrictTo T P) := by
  classical
  intro i j hij
  unfold restrictTo
  split_ifs <;> simp [hT i j hij]

theorem bound_empty (v : V k d) (w : ℕ) : Bound ∅ w v := by
  intro x l hl
  have he : Tableaux.width l.1 = 0 := by
    unfold Tableaux.width
    apply Finset.sup_eq_zero.mpr
    intro a _
    have ha := a.1.isLt
    simp at ha
  omega

theorem family_restrict {P : Finset A} {v : V k d} (hv : v ∈ familySpace T d w) :
    v ∈ familySpace (restrictTo T P) d w := by
  classical
  apply mem_family.mpr
  intro a
  unfold restrictTo
  split
  · exact mem_family.mp hv a
  · exact bound_empty v w

theorem restrict_generator {P : Finset A} {X : Set (Fin d)} {δ : ℂ} {x : Op (V k d)}
    (h : Piece (parts T b) δ P X x) :
    Generator (parts (restrictTo T P) b) δ x := by
  classical
  exact TransportRectangles.restrict h (fun a ha => by
    funext i j; simp [parts,restrictTo,ha])

theorem one_rectangle {P : Finset A} {X : Set (Fin d)} (hT : Separate T)
    (hP : P.card ≤ 4) {D : ℝ} {L : ℕ} (hL : 4 ≤ L)
    (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D) (hw : (w : ℝ) ≤ D)
    {x : Op (V k d)} (hx : Piece (parts T b) (D : ℂ)⁻¹ P X x)
    (l : List (Op (V k d))) (hl : ∀ y ∈ l, Piece (parts T b) (D : ℂ)⁻¹ P X y)
    (hn : l.length ≤ L) {v : V k d} (hv : v ∈ familySpace T d w) :
    word k d (nested x l v) ≤ bound d D L l.length * word k d v := by
  classical
  have h₁ := separate_restrict hT P
  have h₂ := TransportBlocks.controls b h₁ P hP
    (fun a ha => by simp [restrictTo,ha]) (D : ℂ)⁻¹ d w (l.length+2)
  have h := nested_bound (TransportBlocks.laws d h₁ b) h₂ (coordinates k d)
    (restrict_generator hx) l (fun y hy => restrict_generator (hl y hy))
    le_rfl (v := v) (family_restrict hv)
  have he : ‖(D : ℂ)⁻¹‖ = D⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [Fintype.card_fin,he] at h
  refine numerical hL hn hD (by positivity) ?_ (apply_nonneg _ _) h
  rw [inv_mul_le_iff₀ (by linarith : 0 < D)]
  have hh : (4 : ℝ) ≤ L := by exact_mod_cast hL
  nlinarith

variable [Fintype J]

theorem level_invariant {P : J → Finset A} {X : J → Set (Fin d)} (hT : Separate T)
    {δ : ℂ} {x : Op (V k d)} (hx : TransportRectangles.Group (parts T b) δ P X x)
    {v : V k d} (hv : v ∈ familySpace T d w) : x v ∈ familySpace T d w := by
  obtain ⟨f,hf,rfl⟩ := hx
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun j _ => invariant hT (generator (hf j)) hv

theorem level {P : J → Finset A} {X : J → Set (Fin d)} (hT : Separate T)
    (hp : partitioned P X) (hP : ∀ j, (P j).card ≤ 4) {D : ℝ} {L : ℕ} (hL : 4 ≤ L)
    (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D) (hw : (w : ℝ) ≤ D)
    {x : Op (V k d)} (hx : TransportRectangles.Group (parts T b) (D : ℂ)⁻¹ P X x)
    (l : List (Op (V k d)))
    (hl : ∀ y ∈ l, TransportRectangles.Group (parts T b) (D : ℂ)⁻¹ P X y)
    (hn : l.length ≤ L) {v : V k d} (hv : v ∈ familySpace T d w) :
    word k d (nested x l v) ≤ Fintype.card J * (bound d D L l.length * word k d v) := by
  obtain ⟨f,L',hf,hf',he,hs⟩ := regroup (TransportBlocks.laws d hT b) hp hx l hl
  rw [hs,LinearMap.sum_apply]
  refine (triangle (word k d) _).trans ?_
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← he j]
  exact one_rectangle hT (hP j) hL hD hd hw (hf j) _ (hf' j) (by rw [he]; exact hn) hv

end FourierSchur.TransportAlphabet

end
end

-- Grid Quartic Dyson
section

/-! # The constant quartic Dyson solution of Theorem G.1 -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.GridSymbol
open FreeWords DuhamelJet PowerSeries Finset
variable {ι : Type}

def quarticFlow (Y : Poly ι) (t : ℝ) : Series ι := PowerSeries.mk fun n =>
  if n % 4 = 0 then (factor t (n/4) : ℂ) • Y^(n/4) else 0

theorem quarticFlow_initial (Y : Poly ι) : quarticFlow Y 0 = 1 := by
  apply PowerSeries.ext
  intro n
  rw [quarticFlow,coeff_mk,coeff_one]
  by_cases hn : n = 0
  · subst n; simp [factor]
  by_cases h : n%4 = 0
  · simp [hn,h,factor,zero_pow (show n/4 ≠ 0 by omega)]
  simp [hn,h]

theorem quarticFlow_term (Y : Poly ι) (n : ℕ) {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (T : Poly ι →ₗ[ℂ] V) (t : ℝ) :
    HasDerivAt (fun x => T (coeff n (quarticFlow Y x)))
      (T (coeff n (C Y * X^4 * quarticFlow Y t))) t := by
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  by_cases hn : 4 ≤ n
  · rw [if_pos hn]
    by_cases he : n%4 = 0
    · have hs : n/4 = (n-4)/4 + 1 := by omega
      simp only [quarticFlow,coeff_mk,if_pos he,if_pos (show (n-4)%4 = 0 by omega),
        hs,pow_succ' Y,mul_smul_comm,map_smul]
      simp only [Complex.coe_smul]
      exact (factor_deriv t ((n-4)/4)).smul_const (T (Y * Y^((n-4)/4)))
    simp only [quarticFlow,coeff_mk,if_neg he,if_neg (show (n-4)%4 ≠ 0 by omega),
      mul_zero,map_zero]
    exact hasDerivAt_const t _
  rw [if_neg hn,mul_zero,map_zero]
  interval_cases n <;> simp [quarticFlow,factor,hasDerivAt_const]

theorem cut_homogeneous (L : ℕ) (u : Series ι) :
    cut L u = ∑ n ∈ range (L+1), monoJet L n (coeff n u) := by
  let E := fun n (_ _ : ℝ) (_ : ℂ) => coeff n u
  have h : total L E 0 0 0 = cut L u := by
    rw [total,cut_eq]
    exact fun i _ => coeff_mk _ _
  exact h.symm.trans (total_sum L E 0 0 0)

theorem quarticFlow_deriv (Y : Poly ι) {ρ : ℝ} (hρ : 0 < ρ) (L : ℕ) (t : ℝ) :
    let _ := jetNormedRing ι L hρ
    let _ := jetNormedAlgebra ι L hρ
    HasDerivAt (fun x => cut L (quarticFlow Y x))
      (cut L (C Y * X^4) * cut L (quarticFlow Y t)) t := by
  let _ := jetNormedRing ι L hρ
  let _ := jetNormedAlgebra ι L hρ
  rw [← map_mul]
  simp only [cut_homogeneous]
  exact HasDerivAt.fun_sum (A := fun n x => monoJet L n (coeff n (quarticFlow Y x)))
    (fun n _ => quarticFlow_term Y n (monoJet L n) t)

theorem quartic_dyson (l : List (ℝ × Pulse.Tree ι)) {ρ : ℝ} (hρ : 0 < ρ) (L : ℕ) :
    ∃ U, Dyson L hρ (quarticGenerator l) U ∧ U 1 = DuhamelQuartic.ideal (GridSeed.quarticY l) := by
  let _ := jetNormedRing ι L hρ
  let _ := jetNormedAlgebra ι L hρ
  let Y := GridSeed.quarticY l
  exact ⟨quarticFlow Y,⟨quarticFlow_initial Y,fun t _ => quarticFlow_deriv Y hρ L t,
    fun t _ => (quarticFlow_deriv Y hρ L t).continuousAt.continuousWithinAt⟩,rfl⟩

end FourierSchur.GridSymbol

end
end

-- Grid Radius
section

/-! # Restriction of the formal ODE to a smaller word radius

Lemma G.4 decreases the auxiliary radius after measuring endpoint
accuracy. The coefficientwise norm comparison preserves differentiability
of the very same formal path.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.GridSymbol

open FreeWords DuhamelTangent DuhamelRates DuhamelPower Pulse PowerSeries Set Filter

variable {ι : Type} {L : ℕ} {Y U : ℝ → Series ι} {ρ r : ℝ}

theorem mass_mono (hr : 0 ≤ r) (h : r ≤ ρ) (v : Jet ι L) :
    jetMass r v ≤ jetMass ρ v := by
  obtain ⟨f,rfl⟩ := cut_surjective L v
  rw [jetMass_cut,jetMass_cut]
  exact DuhamelEndpoint.weight_mono L f hr h

theorem Dyson.restrict {hρ : 0 < ρ} (h : Dyson L hρ Y U) (hr : 0 < r) (hle : r ≤ ρ) :
    Dyson L hr Y U := by
  refine ⟨h.initial, ?_, ?_⟩
  · let _ := jetNormedRing ι L hr
    let _ := jetNormedAlgebra ι L hr
    refine fun t ht => hasDerivAt_iff_tendsto.mpr ?_
    have h' := h.derivative t ht
    have h'' : Tendsto (fun x => ‖x-t‖⁻¹ *
        jetMass ρ (cut L (U x) - cut L (U t) - (x-t) • (cut L (Y t)*cut L (U t))))
        (nhds t) (nhds 0) := by
      let _ := jetNormedRing ι L hρ
      let _ := jetNormedAlgebra ι L hρ
      exact hasDerivAt_iff_tendsto.mp h'
    refine squeeze_zero (fun _ => by positivity) (fun x => ?_) h''
    exact mul_le_mul_of_nonneg_left (mass_mono hr.le hle
      (cut L (U x) - cut L (U t) - (x-t) • (cut L (Y t)*cut L (U t)))) (by positivity)

  · let _ := jetNormedRing ι L hr
    refine fun t ht => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h' : Tendsto (fun x => jetMass ρ (cut L (U x) - cut L (U t)))
        (nhdsWithin t (Icc 0 1)) (nhds 0) := by
      let _ := jetNormedRing ι L hρ
      exact tendsto_iff_norm_sub_tendsto_zero.mp (h.continuous t ht)
    exact squeeze_zero (fun _ => norm_nonneg _) (fun x => mass_mono hr.le hle
      (cut L (U x) - cut L (U t))) h'

def linearWord (l : List ι) (c : ι → ℝ → ℝ → ℝ) (ν t : ℝ) : Word ι :=
  l.map fun i => (i,c i t (ν*t))

theorem linear_eq (l : List ι) (c : ι → ℝ → ℝ → ℝ) (ν t : ℝ) :
    linear generator (linearWord l c ν t) = linearGenerator l c ν t := by
  unfold linearGenerator linearWord GridSeed.linearY
  induction l with
  | nil => simp [linear]
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,linear,ih,generator,map_add,add_mul,pow_one]
    rw [add_comm]
    congr 1
    rw [← smul_mul_assoc]
    congr 1
    apply PowerSeries.ext
    intro n
    rw [coeff_smul,coeff_C,coeff_C]
    split <;> simp

theorem Dyson.formal {hρ : 0 < ρ} {l : List ι} {c : ι → ℝ → ℝ → ℝ} {ν : ℝ}
    (h : Dyson L hρ (linearGenerator l c ν) U) :
    FormalSolution hρ (linearWord l c ν) (fun x => cut L (U x)) := by
  let _ := jetNormedRing ι L hρ
  let _ := jetNormedAlgebra ι L hρ
  refine ⟨by simp only [h.initial,map_one],h.continuous,fun t ht => ?_⟩
  rw [linear_eq]
  exact h.derivative t ht

end FourierSchur.GridSymbol

end
end

-- Grid Interval
section

/-! # Linear branch with coefficients given only on the closed interval -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSymbol

open Pulse FreeWords Set
variable {ι : Type} {L p D H : ℕ} {ν P : ℝ}

theorem linear_on_interval (hL : 4 ≤ L) (hν : 0 ≤ ν)
    (hD : 2*(2*p+25)+12 ≤ D) (hH : D+5 ≤ H) (hH' : 4*(2*p+25)+41 ≤ H)
    (l : List ι) (hl : (l.length:ℝ) ≤ (L:ℝ)^p) (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hs : ∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 →
      ContDiffOn ℝ (4*L:ℕ) (f i m) (Icc (-1) 1))
    (hc : ∀ i, ∀ t ∈ Icc (-1:ℝ) 1, ∀ θ, (c i t θ:ℂ) =
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * f i m t)
    (hb : ∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ j ≤ 4*L, ∀ t ∈ Icc (-1:ℝ) 1,
      ‖iteratedDerivWithin j (f i m) (Icc (-1) 1) t‖ ≤ P^(j+1)) :
    Result L 1 (2*p+25) D H ν (linearGenerator l c ν) (linearSeed (GridCutoff.g L) c l) := by
  obtain ⟨c',f',he,hs',hc',hb'⟩ := GridSeed.extend_modes c f hs hc hb
  apply (linear_expansion hL hν hD hH hH' l hl hP hp c' f' hs' hc' hb').congr hν
  · intro t ht
    have ht' : t ∈ Icc (-1:ℝ) 1 := ⟨le_trans (by norm_num) ht.1,ht.2.le⟩
    simp only [linearGenerator,he _ _ ht']
  intro t ht
  funext θ x w
  simp only [linearSeed,he _ _ ht]

theorem SameSeed.word {S T : Seed ι} (h : SameSeed S T) (hν : 0 ≤ ν)
    {z : ℝ} (hz : 0 ≤ z) (L k : ℕ) :
    pulseWord S L k ν z = pulseWord T L k ν z := by
  have hgrid (i : ℕ) (e : ℝ) (he : e ≤ 1) :
      gridWord S (steps L k z) k ν e (scale L (i+1) z) =
      gridWord T (steps L k z) k ν e (scale L (i+1) z) := by
    unfold gridWord
    dsimp only
    congr 1
    funext j
    have hw : 0 ≤ scale L (i+1) z := by unfold scale; positivity
    have ht : max (-1:ℝ) (e-(j+1:ℝ)*scale L (i+1) z ^ k * (1/(1+ν)+scale L (i+1) z))
        ∈ Set.Icc (-1:ℝ) 1 := by
      exact ⟨le_max_left _ _,max_le (by norm_num) ((sub_le_self _ (by positivity)).trans he)⟩
    rw [h _ ht]
  unfold pulseWord
  simp only [ratioWord,hgrid _ 1 le_rfl,hgrid _ 0 zero_le_one]

end FourierSchur.GridSymbol

end
end

-- Grid Cost
section

/-! # Theorem G.1. Number and total absolute duration of the implemented pulses -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridCost
open Pulse GridSeed FreeWords
variable {ι : Type*} {L p : ℕ} {ν P : ℝ}

theorem seed_price (hL : 4 ≤ L) {n : ℕ} (hl : (n:ℝ) ≤ (L:ℝ)^p)
    (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p) :
    128*n*P ≤ (L:ℝ)^(2*p+5) := by
  have hf : 4 ≤ (L:ℝ) := by exact_mod_cast hL
  have h₅ : (128:ℝ) ≤ (L:ℝ)^5 :=
    le_trans (by norm_num : (128:ℝ) ≤ (4:ℝ)^5) (pow_le_pow_left₀ (by norm_num) hf _)
  rw [pow_add,two_mul,pow_add,mul_comm _ ((L:ℝ)^5),mul_assoc]
  exact mul_le_mul h₅ (mul_le_mul hl hp (by linarith) (by positivity))
    (by positivity) (by positivity)

theorem linear (H : ℕ) (hL : 4 ≤ L) (hν : 0 ≤ ν)
    (l : List ι) (hl : (l.length:ℝ) ≤ (L:ℝ)^p) (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hc : ∀ i t θ, (c i t θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, GridSymbol.phase m θ * f i m t)
    (hb : ∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ j ≤ 4*L, ∀ t ∈ Set.Icc (-1:ℝ) 1,
      ‖iteratedDeriv j (f i m) t‖ ≤ P^(j+1)) :
    let w := (pulseWord (linearSeed (GridCutoff.g L) c l) L 1 ν ((L:ℝ)^H)⁻¹).reverse
    w.length ≤ L^(5*H + 2*p + 18) ∧ charge id w ≤ (L:ℝ)^(5*H + 2*p + 18) ∧
    ∀ t ∈ Set.Ico (0:ℝ) 1, charge id (l.map fun i => (i,c i t (ν*t))) ≤
      (L:ℝ)^(5*H + 2*p + 18) := by
  have h := linear_value (P := P) c f (fun i t _ => hc i t) (fun i m hm t ht =>
    by simpa using hb i m hm 0 (Nat.zero_le _) t ht)
  have hS := linear_cost L l c (by linarith : 1 ≤ 3*P) h
  have hu := seed_price hL hl hP hp
  have h₁ := mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg (α := ℝ) l.length)
  have hl' : (l.length:ℝ) ≤ (L:ℝ)^(2*p+5) := by linarith
  have hp' : (l.length:ℝ)*(2*(3*P)) ≤ (L:ℝ)^(2*p+5) := by linarith
  obtain ⟨hₙ,hc'⟩ := bounds H hL (by decide : 1 ≤ 4) hν _ hS hl' hp'
  refine ⟨hₙ,hc',?_⟩
  intro t ht
  refine (coefficient_charge l _ (fun i => h i t ⟨by linarith [ht.1],ht.2.le⟩ (ν*t))).trans ?_
  exact le_trans (by linarith : (l.length:ℝ)*(3*P) ≤ (L:ℝ)^(2*p+5))
    (pow_le_pow_right₀ (by exact_mod_cast show 1 ≤ L by omega) (by omega))

theorem quartic (H : ℕ) (hL : 4 ≤ L)
    (l : List (ℝ × Pulse.Tree ι)) (hl : (l.length:ℝ) ≤ (L:ℝ)^p) (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (ht : ∀ r ∈ l, leaves r.2 = 4) (hb : ∀ r ∈ l, |r.1| ≤ P) :
    let w := (pulseWord (bracketSeed (GridCutoff.g L) l) L 4 0 ((L:ℝ)^H)⁻¹).reverse
    w.length ≤ L^(5*H + 2*p + 18) ∧ charge id w ≤ (L:ℝ)^(5*H + 2*p + 18) := by
  have hS := quartic_cost L l ht hP hb
  have hu := seed_price hL hl hP hp
  have h₁ := mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg (α := ℝ) l.length)
  exact bounds H hL le_rfl le_rfl _ hS (by linarith) (by linarith)

end FourierSchur.GridCost

end
end

-- Twist Tree Comb Base
section

/-! # Lemma 6.3. The defining comb and the reversed dual comb -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open PrefixCoordinates HilbertConnection MixedConnection

inductive Sibling {S : Type*} (a b : S) : Site S → Prop where
  | here : Sibling a b (.node (.leaf a) (.leaf b))
  | left {l r} (h : Sibling a b l) : Sibling a b (.node l r)
  | right {l r} (h : Sibling a b r) : Sibling a b (.node l r)

variable {S α : Type*}

def attach (b : Bool) (t : Site S) (x : S) : Site S :=
  if b then .node (.leaf x) t else .node t (.leaf x)

def arm (b : Bool) (xs : List S) (t : Site S) := xs.foldl (attach b) t
def half (b : Bool) (xs : List S) : Site S := arm b xs .empty

theorem arm_append (b : Bool) (xs ys : List S) (t : Site S) :
    arm b (xs ++ ys) t = arm b ys (arm b xs t) := List.foldl_append

theorem half_append (b : Bool) (xs ys : List S) :
    half b (xs ++ ys) = arm b ys (half b xs) := arm_append b xs ys _

theorem arm_leaves (b : Bool) (xs : List S) (t : Site S) :
    (arm b xs t).leaves = if b then xs.reverse ++ t.leaves else t.leaves ++ xs := by
  induction xs generalizing t with
  | nil => simp [arm]
  | cons x xs ih =>
    change (arm b xs (attach b t x)).leaves = _
    rw [ih]
    cases b <;> simp [attach,Site.leaves]

theorem half_leaves (b : Bool) (xs : List S) :
    (half b xs).leaves = if b then xs.reverse else xs := by
  simp [half,arm_leaves,Site.leaves]

theorem half_valid (b : Bool) {xs : List S} (hx : xs.Nodup) : (half b xs).Valid := by
  rw [Site.Valid,half_leaves]
  cases b <;> simp [hx]

theorem Sibling.arm {x y : S} {t : Site S} (hs : Sibling x y t) (b : Bool) (xs : List S) :
    Sibling x y (TwistTree.arm b xs t) := by
  induction xs generalizing t with
  | nil => exact hs
  | cons z xs ih =>
    apply ih (t:=attach b t z)
    cases b
    · exact .left hs
    · exact .right hs

variable [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]

theorem Move.arm {d : S → Bool} {I : Finset α} {h : ℝ} {X : Op (Space S α)}
    {s t : Site S} (hm : Move d I h s t X) (b : Bool) (xs : List S) :
    Move d I h (TwistTree.arm b xs s) (TwistTree.arm b xs t) X := by
  induction xs generalizing s t with
  | nil => exact hm
  | cons z xs ih =>
    apply ih (s:=attach b s z) (t:=attach b t z)
    cases b
    · exact hm.left _
    · exact hm.right _

def word (k : ℕ) (b : Bool) : List (Sites k) := (List.finRange k).map (Prod.mk b)

def comb (k : ℕ) : Site (Sites k) :=
  .node (half false (word k false)) (half true (word k true))

theorem comb_leaves (k : ℕ) : (comb k).leaves =
    ((List.finRange k).map (Prod.mk false)) ++ ((List.finRange k).reverse.map (Prod.mk true)) := by
  simp [comb,Site.leaves,half_leaves,word,List.map_reverse]

theorem word_nodup (k : ℕ) (b : Bool) : (word k b).Nodup :=
  (List.nodup_finRange k).map (fun _ _ e => (Prod.mk.inj e).2)

theorem comb_valid (k : ℕ) : (comb k).Valid := by
  rw [comb,Site.valid_node]
  refine ⟨half_valid _ (word_nodup _ _),half_valid _ (word_nodup _ _),?_⟩
  rw [Finset.disjoint_left]
  rintro ⟨b,i⟩
  cases b <;> simp [Site.support,half_leaves,word]

theorem comb_support (k : ℕ) : (comb k).support = Finset.univ := by
  ext ⟨b,i⟩
  cases b <;> simp [Site.support,comb_leaves]

end FourierSchur.TwistTree

end
end

-- Query Capacity Mask
section

/-! # Lemma 6.1. Masks in the two kinds of reassociation pulses

These are the actual masks of DyadicPrefix.regroup. The disjointness
arguments tolerate arbitrary signs, blank positions and empty blocks.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacity
open Finset DyadicPrefix

variable {S α J : Type} [Fintype S] [DecidableEq S] {n : ℕ}

def mask (I : Finset α) (p q : J → S → ℂ) (j : J) : Rect S α :=
  ⟨univ.filter (fun i => p j i ≠ 0),univ.filter (fun i => q j i ≠ 0),I⟩

theorem mask_pulse (I : Finset α) (p q : J → S → ℂ)
    (hp : ∀ i j s, p i s ≠ 0 → p j s ≠ 0 → i = j)
    (hq : ∀ i j s, q i s ≠ 0 → q j s ≠ 0 → i = j)
    (hd : ∀ i j s, p i s * q j s = 0) : Pulse (mask I p q) := by
  have he (i j : J) (s : S) (ha : p i s ≠ 0) (hb : q j s ≠ 0) : False :=
    mul_ne_zero ha hb (hd i j s)
  constructor
  · intro i
    exact disjoint_left.mpr fun s hs hs' => he i i s (mem_filter.mp hs).2 (mem_filter.mp hs').2
  · intro i j hij
    refine .inl (disjoint_left.mpr ?_)
    intro s hs ht
    simp only [Rect.sites,mask,mem_union,mem_filter,mem_univ,true_and] at hs ht
    rcases hs with a|a <;> rcases ht with b|b
    · exact hij (hp i j s a b)
    · exact he i j s a b
    · exact he j i s b a
    · exact hij (hq i j s a b)

theorem siblings (I : Finset α) (f : S → Fin (2^n)) (x y : S → ℂ)
    (hd : ∀ i, x i * y i = 0) :
    Pulse (mask I (oneBlock f x) (oneBlock f y)) := by
  have hu (z : S → ℂ) (i j) (s : S) (hi : oneBlock f z i s ≠ 0)
      (hj : oneBlock f z j s ≠ 0) : i = j := by
    have hi' : f s = i := by by_contra h; simp [oneBlock,h] at hi
    have hj' : f s = j := by by_contra h; simp [oneBlock,h] at hj
    exact hi'.symm.trans hj'
  apply mask_pulse _ _ _ (hu x) (hu y)
  intro i j s
  unfold oneBlock
  split_ifs <;> simp [hd]

theorem dyadic (I : Finset α) (f : S → Fin (2^n)) (u x : S → ℂ) (l : Fin n) :
    Pulse (mask I (leftHalf f u l) (rightHalf f x l)) := by
  apply mask_pulse
  · intro i j s hi hj
    exact Dyadic.left_unique n l i j (f s) (left_ne_zero_of_mul hi) (left_ne_zero_of_mul hj)
  · intro i j s hi hj
    exact Dyadic.right_unique n l i j (f s) (left_ne_zero_of_mul hi) (left_ne_zero_of_mul hj)
  · intro i j s
    rw [leftHalf,rightHalf,mul_mul_mul_comm,Dyadic.disjoint,zero_mul]

end FourierSchur.QueryCapacity

end
end

-- Query Segments Tail
section

/-! # Exponential truncation budgets from the site and letter dimensions -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegmentsTail
open QueryCapacity TwoGroupsBounds MixedConnection Connection Finset

variable {S α ι : Type*} [Fintype S] [Fintype α] [Fintype ι]
  [DecidableEq S] [DecidableEq α]

omit [DecidableEq α] in
theorem pulse_card (z : ι → Rect S α) (hp : Pulse z)
    (hl : ∀ i, (z i).sites.Nonempty ∧ (z i).I.Nonempty) :
    Fintype.card ι ≤ Fintype.card α * Fintype.card S := by
  choose x hx using fun i => (hl i).1
  choose a ha using fun i => (hl i).2
  have hi : Function.Injective (fun i => (a i,x i)) := by
    intro i j he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    by_contra h
    rcases hp.2 h with hs|hs
    · exact disjoint_left.mp hs (hx i) (h₂.symm ▸ hx j)
    · exact disjoint_left.mp hs (ha i) (h₁.symm ▸ ha j)
  simpa using Fintype.card_le_of_injective _ hi

def volume (S α : Type*) [Fintype S] [Fintype α] :=
  (Fintype.card α:ℝ) * Fintype.card S

theorem nonnegative (S α : Type*) [Fintype S] [Fintype α] : 0 ≤ volume S α := by
  unfold volume
  positivity

theorem pole_bound (o : S → Bool) (A B : ι → Finset S) (I : Finset α) {h : ℝ}
    (hh : |h| ≤ 1) (hn : (Fintype.card ι:ℝ) ≤ volume S α) :
    ‖∑ i, TwistSites.pole o (A i) (B i) I h‖ ≤ volume S α ^ 3 := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, volume S α ^ 2 := by
      refine sum_le_sum fun i _ => ?_
      rw [TwistSites.pole,residue_norm]
      exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans (coupling_le _ _ _ _)
    _ = (Fintype.card ι:ℝ)*volume S α ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ volume S α * volume S α ^ 2 := mul_le_mul_of_nonneg_right hn (sq_nonneg _)
    _ = _ := by ring

theorem split_bound {R : Type*} [CStarAlgebra R] {B P Q : R} {p : ℝ}
    (hp : 1 ≤ p) (hb : ∀ t, ‖Infinity.field B P Q t‖ ≤ p^3) :
    twistCost B P Q ≤ 14*p^6 := by
  obtain ⟨hb,hp',hq⟩ := ModeDecomposition.field_bounds B P Q _ hb
  have hm : 1 ≤ p^3 := one_le_pow₀ hp
  unfold twistCost
  have hl : ‖P‖+‖Q‖ ≤ 2*p^3 := by linarith
  calc
    _ ≤ 2*p^3 + 2*p^3 * (6*p^3) := by
      exact add_le_add hl (mul_le_mul hl (by linarith) (by positivity) (by linarith))
    _ ≤ _ := by nlinarith [pow_le_pow_right₀ hp (by decide : (3:ℕ) ≤ 6)]

omit [DecidableEq S] [DecidableEq α] in
theorem budget {C : ℝ} {L : ℕ} (hC : 0 ≤ C) (hL : 4 ≤ L)
    (hs : (Fintype.card S:ℝ) ≤ Real.exp (C*L))
    (ha : (Fintype.card α:ℝ) ≤ Real.exp (C*L)) :
    volume S α ≤ Real.exp (2*C*L) ∧ 1 ≤ Real.exp (2*C*L) ∧
      14 * (Real.exp (2*C*L))^6 ≤ Real.exp ((1 + 12*C)*L) := by
  refine ⟨?_,Real.one_le_exp (by positivity),?_⟩
  · rw [show 2*C*L = C*L + C*L by ring,Real.exp_add]
    exact mul_le_mul ha hs (by positivity) (by positivity)
  · rw [← Real.exp_nat_mul,show (1+12*C)*L = (L:ℝ) + (6:ℕ)*(2*C*L) by push_cast; ring,
      Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h4 : (4:ℝ) ≤ L := by exact_mod_cast hL
    have hh : 14 ≤ Real.exp (4:ℝ) := by
      rw [show (4:ℝ) = 1+1+1+1 by norm_num,Real.exp_add,Real.exp_add,Real.exp_add]
      have hh : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hh 4]
    exact hh.trans (Real.exp_le_exp.mpr h4)

end FourierSchur.QuerySegmentsTail

end
end

-- Transport Count
section

/-! Counting non-empty disjoint rectangles and converting the explicit
norm bound to the exponential/polynomial form of (G.2). -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TransportCount
open TransportEstimate TransportRectangles TransportBlocks
variable {A Z : Type} [Fintype Z] {k d L : ℕ}

theorem count {T : A → Finset (Fin k)} {P : Z → Finset A} {X : Z → Set (Fin d)}
    (hT : Separate T) (hp : partitioned P X)
    (hne : ∀ z, ∃ a ∈ P z, (T a).Nonempty ∧ (X z).Nonempty) :
    Fintype.card Z ≤ k*d := by
  choose a ha ht hx using hne
  choose t h₁ using ht
  choose x h₂ using hx
  let f : Z → Fin k × Fin d := fun z => (t z, x z)
  have hi : Function.Injective f := by
    intro u v e
    obtain ⟨et,ex⟩ := Prod.mk.inj e
    have he : a u = a v := by
      by_contra h
      exact Finset.disjoint_left.mp (hT _ _ h) (h₁ u) (et.symm ▸ h₁ v)
    by_contra h
    refine Set.disjoint_left.mp (hp u v h) (show (a u,x u) ∈ ((P u : Set A) ×ˢ X u) from ⟨ha u,h₂ u⟩) ?_
    exact ⟨he.symm ▸ ha v,ex.symm ▸ h₂ v⟩
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective f hi

theorem coefficient {D C : ℝ} (hL : 4 ≤ L) (hD : 1 ≤ D) (hC : D ≤ Real.exp (C*L))
    {a : ℝ} (ha : a ≤ 2*D^5) :
    a ≤ Real.exp ((5*C+1)*L) := by
  have he : (2 : ℝ) ≤ Real.exp L := by
    have hl : (4 : ℝ) ≤ L := by exact_mod_cast hL
    linarith [Real.add_one_le_exp L]
  have hp : 0 ≤ D := by linarith
  refine ha.trans ?_
  rw [show (5*C+1)*L = (L : ℝ) + 5*(C*L) by ring,Real.exp_add]
  have hn : Real.exp (5*(C*L)) = Real.exp (C*L)^5 := by
    simpa only [Nat.cast_ofNat] using Real.exp_nat_mul (C*L) 5
  rw [hn]
  gcongr

theorem reassociation {D C : ℝ} (hL : 4 ≤ L) (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D)
    (hC : D ≤ Real.exp (C*L)) (n : ℕ) :
    bound d D L n ≤ Real.exp ((5*C+1)*L) * (L : ℝ)^(9*(n+1)) := by
  refine mul_le_mul_of_nonneg_right (coefficient hL hD hC ?_) (by positivity)
  have h : D^2 ≤ D^5 := pow_le_pow_right₀ hD (by decide)
  nlinarith [show 0 ≤ D^5 from by positivity]

theorem alphabet {D C : ℝ} (hL : 4 ≤ L) (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D)
    (hC : D ≤ Real.exp (C*L)) (hk : (k : ℝ) ≤ 2*D^2)
    {z : ℕ} (hz : z ≤ k*d) (n : ℕ) :
    z * bound d D L n ≤ Real.exp ((5*C+1)*L) * (L : ℝ)^(9*(n+1)) := by
  rw [bound,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (coefficient hL hD hC ?_) (by positivity)
  have h : (z : ℝ) ≤ k*(d : ℝ) := by exact_mod_cast hz
  have hp : 0 ≤ D := by linarith
  calc
    _ ≤ (2*D^2 * D) * (D*D) := by gcongr; exact h.trans (by gcongr)
    _ = _ := by ring

end FourierSchur.TransportCount

end
end

-- Transport Reference
section

/-! The reference space can have any orthonormal index set. A joint
state is a square-summable family of word vectors. The same nested
bracket acts on every component. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TransportReference

open TransportWords TransportNorm TransportBracket WordCasimir TransportEstimate

variable {k d : ℕ} {J : Type}

def sqSum (u : J → V k d) : Prop := Summable (fun i => word k d (u i) ^ 2)

def length (u : J → V k d) : ℝ := Real.sqrt (∑' i, word k d (u i) ^ 2)

def lift (J : Type) (x : Op (V k d)) : Op (J → V k d) where
  toFun v i := x (v i)
  map_add' v w := by funext i; simp
  map_smul' a v := by funext i; simp

theorem lift_bracket (x y : Op (V k d)) :
    Collective.bracket (lift J x) (lift J y) = lift J (Collective.bracket x y) := by
  apply LinearMap.ext
  intro v
  funext i
  rfl

theorem lift_nested (J : Type) (x : Op (V k d)) (l : List (Op (V k d))) :
    nested (lift J x) (l.map (lift J)) = lift J (nested x l) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    change Collective.bracket (lift J y) (nested (lift J x) (l.map (lift J))) = _
    rw [ih,lift_bracket]
    rfl

theorem amplify {u v : J → V k d} (hu : sqSum u) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, word k d (v i) ≤ B * word k d (u i)) :
    sqSum v ∧ length v ≤ B * length u := by
  have hv₁ (i : J) : word k d (v i) ^ 2 ≤ B^2 * word k d (u i)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (apply_nonneg _ _) (h i) _
  have hu' := Summable.mul_left (B^2) hu
  have hv : sqSum v := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hv₁ hu'
  refine ⟨hv, ?_⟩
  have ht := Real.sqrt_le_sqrt (Summable.tsum_le_tsum hv₁ hv hu')
  rw [tsum_mul_left,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hB] at ht
  exact ht

theorem lift_estimate (x : Op (V k d)) (l : List (Op (V k d))) {u : J → V k d}
    (hu : sqSum u) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, word k d (nested x l (u i)) ≤ B * word k d (u i)) :
    sqSum (nested (lift J x) (l.map (lift J)) u) ∧
    length (nested (lift J x) (l.map (lift J)) u) ≤ B * length u := by
  rw [lift_nested]
  exact amplify hu hB h

theorem two_words_reference {b : Fin k → Bool} {D : ℝ} {w L : ℕ} (hL : 4 ≤ L)
    (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D) (hw : (w : ℝ) ≤ D)
    {x : Op (V k d)} (hx : Generator (letters b) (D : ℂ)⁻¹ x)
    (l : List (Op (V k d))) (hl : ∀ y ∈ l, Generator (letters b) (D : ℂ)⁻¹ y)
    (hn : l.length ≤ L) {u : J → V k d} (hu : sqSum u) {s : Finset (Fin k)}
    (hs : ∀ i, BlockWidth.Bound s w (u i)) (ht : ∀ i, BlockWidth.Bound sᶜ w (u i)) :
    sqSum (nested (lift J x) (l.map (lift J)) u) ∧
    length (nested (lift J x) (l.map (lift J)) u) ≤
      bound d D L l.length * length u := by
  have hp : 0 ≤ D := by linarith
  exact lift_estimate _ _ hu (by unfold bound; positivity)
    (fun i => two_words hL hD hd hw hx l hl hn (hs i) (ht i))

open TransportRectangles TransportBlocks

theorem alphabet_reference {A Z : Type} [Fintype A] [Fintype Z] {T : A → Finset (Fin k)}
    {b : A → Bool} {P : Z → Finset A} {X : Z → Set (Fin d)} {w : ℕ} (hT : Separate T)
    (hp : partitioned P X) (hP : ∀ j, (P j).card ≤ 4) {D : ℝ} {L : ℕ} (hL : 4 ≤ L)
    (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D) (hw : (w : ℝ) ≤ D)
    {x : Op (V k d)} (hx : TransportRectangles.Group (parts T b) (D : ℂ)⁻¹ P X x)
    (l : List (Op (V k d)))
    (hl : ∀ y ∈ l, TransportRectangles.Group (parts T b) (D : ℂ)⁻¹ P X y)
    (hn : l.length ≤ L) {u : J → V k d} (hu : sqSum u)
    (hs : ∀ i, u i ∈ familySpace T d w) :
    sqSum (nested (lift J x) (l.map (lift J)) u) ∧
    length (nested (lift J x) (l.map (lift J)) u) ≤
      (Fintype.card Z * bound d D L l.length) * length u := by
  have hp₀ : 0 ≤ D := by linarith
  refine lift_estimate _ _ hu (by unfold bound; positivity) ?_
  intro i
  rw [mul_assoc]
  exact TransportAlphabet.level hT hp hP hL hD hd hw hx l hl hn (hs i)

end FourierSchur.TransportReference

end
end

-- Grid Short Linear
section

/-! # Theorem G.1, the time-dependent linear case

The declared pulse word is in execution order. The interval hypothesis
is exactly a bound on the sum of coordinate derivative norms over the
three modes. The theorem simultaneously proves the pulse count, total
unscaled duration, and strong vector error.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.GridSymbol

open FreeWords Pulse Duhamel DuhamelTangent DuhamelPower DuhamelComparison Set

variable {ι : Type} {L p D H : ℕ} {ν P : ℝ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] {X : ι → End E}

theorem linear_cost (H : ℕ) (hL : 4 ≤ L) (hν : 0 ≤ ν)
    (l : List ι) (hl : (l.length:ℝ) ≤ (L:ℝ)^p) (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hs : ∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 →
      ContDiffOn ℝ (4*L:ℕ) (f i m) (Icc (-1) 1))
    (hc : ∀ i, ∀ t ∈ Icc (-1:ℝ) 1, ∀ θ, (c i t θ:ℂ) =
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * f i m t)
    (hb : ∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ j ≤ 4*L, ∀ t ∈ Icc (-1:ℝ) 1,
      ‖iteratedDerivWithin j (f i m) (Icc (-1) 1) t‖ ≤ P^(j+1)) :
    let w := (pulseWord (linearSeed (GridCutoff.g L) c l) L 1 ν ((L:ℝ)^H)⁻¹).reverse
    w.length ≤ L^(5*H+2*p+18) ∧ charge id w ≤ (L:ℝ)^(5*H+2*p+18) ∧
    ∀ t ∈ Ico (0:ℝ) 1, charge id (linearWord l c ν t) ≤ (L:ℝ)^(5*H+2*p+18) := by
  obtain ⟨c',f',he,_,hc',hb'⟩ := GridSeed.extend_modes c f hs hc hb
  have heq : SameSeed (linearSeed (GridCutoff.g L) c' l) (linearSeed (GridCutoff.g L) c l) := by
    intro t ht
    funext θ x w
    simp only [linearSeed,he _ _ ht]
  obtain ⟨hw,hc₀,ht⟩ := GridCost.linear H hL hν l hl hP hp c' f' hc' hb'
  dsimp only
  rw [← heq.word hν (by positivity)]
  refine ⟨hw,hc₀,fun t h => ?_⟩
  have he' : t ∈ Icc (-1:ℝ) 1 := ⟨le_trans (by norm_num) h.1,h.2.le⟩
  simpa only [linearWord,he _ _ he'] using ht t h

/-- The same fixed schedule exponent works uniformly for all nonnegative
frequencies. The list l gives the generator ordering of the pulse seed. -/
theorem short_linear [Fintype ι] (F : Flow X) (hL : 4 ≤ L) (hν : 0 ≤ ν)
    (hD : 2*(2*p+25)+12 ≤ D) (hH : D+5 ≤ H) (hH' : 4*(2*p+25)+41 ≤ H)
    (l : List ι) (hl : (l.length:ℝ) ≤ (L:ℝ)^p) (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hs : ∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 →
      ContDiffOn ℝ (4*L:ℕ) (f i m) (Icc (-1) 1))
    (hc : ∀ i, ∀ t ∈ Icc (-1:ℝ) 1, ∀ θ, (c i t θ:ℂ) =
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * f i m t)
    (hb : ∀ j ≤ 4*L, ∀ t ∈ Icc (-1:ℝ) 1,
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, ∑ i, ‖iteratedDerivWithin j (f i m) (Icc (-1) 1) t‖ ≤ P^(j+1))
    (m : ℕ) (A Z s : ℝ)
    (ha : |s| ≤ ((L:ℝ)^(DuhamelAllL.exponent (5*H+2*p+18) m D A Z))⁻¹)
    (y : ℝ → E) (cy : ContinuousOn y (Icc 0 1))
    (hy : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt y (s • linear X (linearWord l c ν t) (y t)) t)
    (hv : ‖y 0‖ = 1) (h : Uniform X L (Real.exp (Z*L)) ((L:ℝ)^m)) :
    let w := (pulseWord (linearSeed (GridCutoff.g L) c l) L 1 ν ((L:ℝ)^H)⁻¹).reverse
    w.length ≤ L^(5*H+2*p+18) ∧ charge id w ≤ (L:ℝ)^(5*H+2*p+18) ∧
      ‖evolve F w s (y 0) - y 1‖ ≤ Real.exp (-A*L) := by
  have h₁ := GridSeed.pointwise_modes f hb
  obtain ⟨hw,hd,ht⟩ := linear_cost H hL hν l hl hP hp c f hs hc h₁
  obtain ⟨hρ,⟨U,hU⟩,hu⟩ := linear_on_interval hL hν hD hH hH' l hl hP hp c f hs hc h₁

  have hl' : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hr : 0 < ((L:ℝ)^(5*H+2*p+18+D+3))⁻¹ := by positivity
  have hle : ((L:ℝ)^(5*H+2*p+18+D+3))⁻¹ ≤ ((L:ℝ)^D)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hl' (by omega))
  have hf := (hU.restrict hr hle).formal
  have he := (hu U hU).2
  rw [← jetMass_cut,map_sub] at he
  exact ⟨hw,hd,DuhamelAllL.lemma_G_4_linear F _ m D hL ha _ hd _ ht y cy hy _ hf he hv h⟩

end FourierSchur.GridSymbol

end
end

-- Grid Short Quartic
section

/-! # Theorem G.1, constant sums of four-generator commutators -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.GridSymbol

open FreeWords Pulse Duhamel DuhamelTangent DuhamelPower DuhamelRemainder
universe v
variable {ι : Type} {L p D H : ℕ} {P : ℝ} {E : Type v} [NormedAddCommGroup E]
  [NormedSpace ℂ E] {X : ι → End E}

/-- Four-leaf trees may have either bracketing and may use repeated
letters. The continuation condition is imposed only on the ideal
orbit and on the inverse pulse continuations used by the remainder. -/
theorem short_quartic (F : Flow X) (hL : 4 ≤ L)
    (hD : 2*(4*p+31)+12 ≤ D) (hH : D+5 ≤ H) (hH' : 4*(4*p+31)+41 ≤ H)
    (l : List (ℝ × Pulse.Tree ι)) (hl : (l.length:ℝ) ≤ (L:ℝ)^p)
    (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (ht : ∀ r ∈ l, GridSeed.leaves r.2 = 4) (hb : ∀ r ∈ l, |r.1| ≤ P)
    (m : ℕ) (A Z s : ℝ)
    (ha : |s| ≤ ((L:ℝ)^(DuhamelAllL.exponent (5*H+2*p+18) m D A Z))⁻¹)
    (y : ℝ → E) (hy : ∀ u, |u| ≤ |s| → HasDerivAt y (quarticEval l X (y (u^4))) (u^4))
    (h : ∀ u, |u| ≤ |s| → Moment F L (L^(5*H+2*p+18)) ((L:ℝ)^m)⁻¹
      (Real.exp (Z*L)) ((L:ℝ)^m) u (y (u^4))) :
    let w := (pulseWord (bracketSeed (GridCutoff.g L) l) L 4 0 ((L:ℝ)^H)⁻¹).reverse
    w.length ≤ L^(5*H+2*p+18) ∧ charge id w ≤ (L:ℝ)^(5*H+2*p+18) ∧
      ‖evolve F w s (y 0) - y (s^4)‖ ≤ Real.exp (-A*L) := by
  obtain ⟨hw,hd⟩ := GridCost.quartic H hL l hl hP hp ht hb
  dsimp only
  refine ⟨hw,hd,?_⟩
  obtain ⟨hρ,_,hu⟩ := quartic_expansion hL hD hH hH' l hl hP hp ht hb
  obtain ⟨U,hU,hU'⟩ := quartic_dyson l hρ L
  have he := (hu U hU).2
  rw [hU'] at he
  have hm := quartic_mass hL l ht hl (fun r hr => (hb r hr).trans hp)
  have hq' : mass (GridSeed.quarticY l) ≤ (L:ℝ)^(5*H+2*p+18) := by
    exact hm.trans (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L by omega)) (by omega))
  exact quartic_operator F _ m D hL ha _ hw hd l ht hq' he y hy h

end FourierSchur.GridSymbol

end
end

-- Twist Tree Layer
section

/-! # Lemma 6.3. Simultaneous site rotations

An earlier rotation acts on a subset of the prefix used by the next
rotation. It commutes with that prefix's total matrix units, and with
the units on the two remaining blocks. This applies to the reflected
schedule as well.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open HilbertConnection MixedConnection TwistSites SiteConnection ConnectionCommute Finset
variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {d : S → Bool} {I : Finset α} {h : ℝ} {A B D E : Finset S}
  {X Y : Op (Space S α)}

theorem Motion.external (hm : Motion d I h E X) (hd : Disjoint E A) (i j : α) :
    Commute X (block d A i j) :=
  hm.commutes fun _ _ _ hs hf => phi_outside hf (hd.mono_left hs) i j

theorem Motion.pole_commute (hm : Motion d I h E X)
    (ha : E ⊆ A ∨ Disjoint E A) (hb : E ⊆ B ∨ Disjoint E B) :
    Commute X (pole d A B I h) := by
  have hc {Z : Finset S} (hz : E ⊆ Z ∨ Disjoint E Z) {i j : α} (hi : i ∈ I) (hj : j ∈ I) :
      Commute X (block d Z i j) :=
    hz.elim (fun s => hm.total s hi hj) (fun r => hm.external r _ _)
  unfold pole Connection.residue coupling omega
  refine Commute.smul_right (Commute.smul_right (Commute.sum_right _ _ _ fun i hi =>
    Commute.sum_right _ _ _ fun j hj => ?_) _) _
  exact (hc ha hi hj).mul_right (hc hb hj hi)

theorem Motion.phi_commute (hm : Motion d I h E X)
    (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D)
    (hs : E ⊆ A ∨ E ⊆ D) (hf : reassociate d A B D I h Y) : Commute X Y := by
  have ha : E ⊆ A ∨ Disjoint E A := hs.imp_right fun s => had.symm.mono_left s
  have hd : E ⊆ D ∨ Disjoint E D := hs.symm.imp_right fun s => had.mono_left s
  have hb : Disjoint E B := hs.elim (fun s => hab.mono_left s) (fun s => hbd.symm.mono_left s)
  exact (Phi.invariant hf (hm.pole_commute ha (.inr hb)).symm
    (hm.pole_commute (.inr hb) hd).symm).symm

/-- The rotation is the actual associator of three disjoint site blocks
or its inverse. The path witness will specify their exact locations. -/
def Rotation (d : S → Bool) (I : Finset α) (h : ℝ) (X : Op (Space S α)) : Prop :=
  ∃ A B D : Finset S, Disjoint A B ∧ Disjoint A D ∧ Disjoint B D ∧
    (reassociate d A B D I h X ∨ reassociate d A B D I h (star X))

def Layer (d : S → Bool) (I : Finset α) (h : ℝ) (xs : List (Op (Space S α))) : Prop :=
  (∀ X ∈ xs, Rotation d I h X) ∧ xs.Pairwise Commute

def Schedule (d : S → Bool) (I : Finset α) (h : ℝ) (n : ℕ) (s t : Site S) : Prop :=
  ∃ layers : List (List (Op (Space S α))), layers.length ≤ n ∧
    (∀ l ∈ layers, Layer d I h l) ∧ Move d I h s t layers.flatten.reverse.prod

variable {s u t : Site S} {n m : ℕ}

theorem Schedule.refl (s : Site S) : Schedule d I h n s s :=
  ⟨[],Nat.zero_le _,by simp,.refl _⟩

theorem Schedule.single {xs : List (Op (Space S α))}
    (hx : Layer d I h xs) (hm : Move d I h s t xs.reverse.prod) :
    Schedule d I h 1 s t :=
  ⟨[xs],le_rfl,by simpa only [List.mem_singleton,forall_eq] using hx,by simpa using hm⟩

theorem Schedule.trans (h₁ : Schedule d I h n s u) (h₂ : Schedule d I h m u t) :
    Schedule d I h (n+m) s t := by
  obtain ⟨xs,hx,hl,hu⟩ := h₁
  obtain ⟨ys,hy,hr,hv⟩ := h₂
  refine ⟨xs ++ ys,by rw [List.length_append]; omega,?_,?_⟩
  · intro l h
    exact (List.mem_append.mp h).elim (hl l) (hr l)
  · rw [List.flatten_append,List.reverse_append,List.prod_append]
    exact hu.trans hv

theorem Schedule.left (hs : Schedule d I h n s t) (u : Site S) :
    Schedule d I h n (s.node u) (t.node u) := by
  obtain ⟨xs,hx,hl,hm⟩ := hs
  exact ⟨xs,hx,hl,hm.left u⟩

theorem Schedule.right (hs : Schedule d I h n s t) (u : Site S) :
    Schedule d I h n (u.node s) (u.node t) := by
  obtain ⟨xs,hx,hl,hm⟩ := hs
  exact ⟨xs,hx,hl,hm.right u⟩

theorem Schedule.valid (hs : Schedule d I h n s t) (hv : s.Valid) : t.Valid := by
  obtain ⟨_,_,_,hm⟩ := hs
  exact hm.valid hv

theorem Schedule.leaves (hs : Schedule d I h n s t) : s.leaves = t.leaves := by
  obtain ⟨_,_,_,hm⟩ := hs
  exact hm.leaves

end FourierSchur.TwistTree

end
end

-- Transport G2
section

/-! Lemma F.6 in the precise form of condition (G.2). The exponent in
the polynomial factor is 9 per letter. The leading exponential is
uniform in the bracket length, the input and the reference dimension. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TransportG2
open TransportWords TransportNorm TransportBlocks TransportBracket TransportRectangles
open WordCasimir TransportReference

variable {k d w L : ℕ} {D C : ℝ} {J : Type}

def G2 (C : ℝ) (L : ℕ) (x : Op (V k d)) (l : List (Op (V k d))) (u : J → V k d) : Prop :=
  sqSum (nested (lift J x) (l.map (lift J)) u) ∧
  length (nested (lift J x) (l.map (lift J)) u) ≤
    Real.exp ((5*C+1)*L) * (L : ℝ)^(9*(l.length+1))

theorem lemma_F_6_rotations {b : Fin k → Bool} (hL : 4 ≤ L)
    (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D) (hw : (w : ℝ) ≤ D)
    (hC : D ≤ Real.exp (C*L))
    {x : Op (V k d)} (hx : Generator (letters b) (D : ℂ)⁻¹ x)
    (l : List (Op (V k d))) (hl : ∀ y ∈ l, Generator (letters b) (D : ℂ)⁻¹ y)
    (hn : l.length ≤ L) {u : J → V k d} (hu : sqSum u) (hu₁ : length u = 1)
    {s : Finset (Fin k)} (hs : ∀ i, BlockWidth.Bound s w (u i))
    (ht : ∀ i, BlockWidth.Bound sᶜ w (u i)) :
    G2 C L x l u := by
  obtain ⟨ha,hb⟩ := two_words_reference hL hD hd hw hx l hl hn hu hs ht
  rw [hu₁,mul_one] at hb
  exact ⟨ha,hb.trans (TransportCount.reassociation hL hD hd hC _)⟩

theorem lemma_F_6_alphabet {A Z : Type} [Fintype A] [Fintype Z] {T : A → Finset (Fin k)}
    {b : A → Bool} {P : Z → Finset A} {X : Z → Set (Fin d)} (hT : Separate T)
    (hp : partitioned P X) (hP : ∀ z, (P z).card ≤ 4)
    (hne : ∀ z, ∃ a ∈ P z, (T a).Nonempty ∧ (X z).Nonempty)
    (hL : 4 ≤ L) (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D) (hw : (w : ℝ) ≤ D)
    (hC : D ≤ Real.exp (C*L)) (hk : (k : ℝ) ≤ 2*D^2)
    {x : Op (V k d)} (hx : TransportRectangles.Group (parts T b) (D : ℂ)⁻¹ P X x)
    (l : List (Op (V k d)))
    (hl : ∀ y ∈ l, TransportRectangles.Group (parts T b) (D : ℂ)⁻¹ P X y)
    (hn : l.length ≤ L) {u : J → V k d} (hu : sqSum u) (hu₁ : length u = 1)
    (hs : ∀ i, u i ∈ familySpace T d w) :
    G2 C L x l u ∧ (∀ v : V k d, v ∈ familySpace T d w → x v ∈ familySpace T d w) := by
  obtain ⟨ha,hb⟩ := alphabet_reference hT hp hP hL hD hd hw hx l hl hn hu hs
  rw [hu₁,mul_one] at hb
  exact ⟨⟨ha,hb.trans (TransportCount.alphabet hL hD hd hC hk
    (TransportCount.count hT hp hne) _)⟩,fun _ => TransportAlphabet.level_invariant hT hx⟩

end FourierSchur.TransportG2

end
end

-- Grid Evolution
section

/-!
# Theorem G.1. Explicit choices in the two short-evolution theorems

The polynomial exponent p bounds the input data. The grid and pulse
exponents below depend only on p. The moment exponent m and desired
accuracy A enter exclusively through the final amplitude restriction.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.GridSymbol

open FreeWords Pulse Duhamel DuhamelTangent DuhamelPower DuhamelComparison
  DuhamelRemainder Set

variable {ι : Type} {L p : ℕ} {ν P : ℝ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] {X : ι → End E}

def radiusExponent (p : ℕ) := 8*p+74
def gridExponent (p : ℕ) := 16*p+165
def pulseExponent (p : ℕ) := 5*gridExponent p + 2*p + 18

def indices (q : ℕ) := List.ofFn (id : Fin q → Fin q)

theorem theorem_G_1_linear {q : ℕ} {Y : Fin q → End E} (F : Flow Y) (hL : 4 ≤ L) (hν : 0 ≤ ν)
    (hq : (q:ℝ) ≤ (L:ℝ)^p) (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (c : Fin q → ℝ → ℝ → ℝ) (f : Fin q → ℤ → ℝ → ℂ)
    (hs : ∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 →
      ContDiffOn ℝ (4*L:ℕ) (f i m) (Icc (-1) 1))
    (hc : ∀ i, ∀ t ∈ Icc (-1:ℝ) 1, ∀ θ, (c i t θ:ℂ) =
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * f i m t)
    (hb : ∀ j ≤ 4*L, ∀ t ∈ Icc (-1:ℝ) 1,
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, ∑ i, ‖iteratedDerivWithin j (f i m) (Icc (-1) 1) t‖ ≤ P^(j+1))
    (m : ℕ) (A Z s : ℝ)
    (ha : |s| ≤ ((L:ℝ)^(DuhamelAllL.exponent (pulseExponent p) m (radiusExponent p) A Z))⁻¹)
    (y : ℝ → E) (cy : ContinuousOn y (Icc 0 1))
    (hy : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt y (s • linear Y (linearWord (indices q) c ν t) (y t)) t)
    (hv : ‖y 0‖ = 1) (h : Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m)) :
    let w := (pulseWord (linearSeed (GridCutoff.g L) c (indices q)) L 1 ν ((L:ℝ)^(gridExponent p))⁻¹).reverse
    w.length ≤ L^(pulseExponent p) ∧ charge id w ≤ (L:ℝ)^(pulseExponent p) ∧
      ‖evolve F w s (y 0) - y 1‖ ≤ Real.exp (-A*L) := by
  have hl : ((indices q).length:ℝ) ≤ (L:ℝ)^p := by simpa [indices] using hq
  exact short_linear F hL hν (D := radiusExponent p) (H := gridExponent p)
    (by unfold radiusExponent; omega) (by unfold radiusExponent gridExponent; omega)
    (by unfold gridExponent; omega) (indices q) hl hP hp c f hs hc hb m A Z s ha y cy hy hv h

theorem theorem_G_1_quartic (F : Flow X) (hL : 4 ≤ L)
    (l : List (ℝ × Pulse.Tree ι)) (hl : (l.length:ℝ) ≤ (L:ℝ)^p)
    (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (ht : ∀ r ∈ l, GridSeed.leaves r.2 = 4) (hb : ∀ r ∈ l, |r.1| ≤ P)
    (m : ℕ) (A Z s : ℝ)
    (ha : |s| ≤ ((L:ℝ)^(DuhamelAllL.exponent (pulseExponent p) m (radiusExponent p) A Z))⁻¹)
    (y : ℝ → E) (hy : ∀ u, |u| ≤ |s| → HasDerivAt y (quarticEval l X (y (u^4))) (u^4))
    (h : ∀ u, |u| ≤ |s| → Moment F L (L^(pulseExponent p)) ((L:ℝ)^m)⁻¹
      (Real.exp (Z*L)) ((L:ℝ)^m) u (y (u^4))) :
    let w := (pulseWord (bracketSeed (GridCutoff.g L) l) L 4 0 ((L:ℝ)^(gridExponent p))⁻¹).reverse
    w.length ≤ L^(pulseExponent p) ∧ charge id w ≤ (L:ℝ)^(pulseExponent p) ∧
      ‖evolve F w s (y 0) - y (s^4)‖ ≤ Real.exp (-A*L) := by
  exact short_quartic F hL (D := radiusExponent p) (H := gridExponent p)
    (by unfold radiusExponent; omega) (by unfold radiusExponent gridExponent; omega)
    (by unfold gridExponent; omega) l hl hP hp ht hb m A Z s ha y hy h

end FourierSchur.GridSymbol

end
end

-- Twist Tree Balance
section

/-! # Lemma 6.3. Pairing successive chunks of either site comb -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open HilbertConnection MixedConnection

variable {S α : Type*}

def height : Site S → ℕ
  | .empty | .leaf _ => 0
  | .node l r => max (height l) (height r) + 1

def joinSide (b : Bool) (p x : Site S) := if b then x.node p else p.node x

def stem (b : Bool) (xs : List (Site S)) (p : Site S) := xs.foldl (joinSide b) p

def pairSites (b : Bool) : List (Site S) → List (Site S)
  | [] => []
  | [x] => [x]
  | x :: y :: xs => joinSide b x y :: pairSites b xs

theorem stem_leaves (b : Bool) (xs : List S) (p : Site S) :
    stem b (xs.map Site.leaf) p = arm b xs p := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => exact ih (attach b p x)

theorem pair_count (b : Bool) (xs : List (Site S)) :
    (pairSites b xs).length = (xs.length + 1) / 2 := by
  induction xs using List.twoStepInduction with
  | nil | singleton => simp [pairSites]
  | cons_cons x y xs ih _ =>
    rw [pairSites,List.length_cons,ih,List.length_cons,List.length_cons]
    omega

theorem join_height (b : Bool) (p x : Site S) :
    height (joinSide b p x) = max (height p) (height x) + 1 := by
  cases b <;> simp [joinSide,height,max_comm]

theorem pair_height (b : Bool) {xs : List (Site S)} {n : ℕ}
    (hh : ∀ x ∈ xs, height x ≤ n) : ∀ x ∈ pairSites b xs, height x ≤ n + 1 := by
  induction xs using List.twoStepInduction with
  | nil => simp [pairSites]
  | singleton x =>
    intro y hy
    exact (hh y hy).trans (Nat.le_succ _)
  | cons_cons x y xs ih _ =>
    intro z hz
    rw [pairSites,List.mem_cons] at hz
    rcases hz with rfl|hz
    · rw [join_height]
      exact Nat.succ_le_succ (max_le (hh x (by simp)) (hh y (by simp)))
    · exact ih (fun i h => hh i (by simp [h])) z hz

variable [DecidableEq S]

theorem stem_valid (b : Bool) (xs : List (Site S)) (p : Site S)
    (hv : (stem b xs p).Valid) : p.Valid := by
  induction xs generalizing p with
  | nil => exact hv
  | cons x xs ih =>
    have hx := ih (joinSide b p x) hv
    cases b
    · exact (Site.valid_node.mp hx).1
    · exact (Site.valid_node.mp hx).2.1

theorem join_support (b : Bool) (p x : Site S) :
    p.support ⊆ (joinSide b p x).support := by
  cases b
  · exact Site.support_node p x ▸ Finset.subset_union_left
  · exact Site.support_node x p ▸ Finset.subset_union_right

variable [Fintype S] [Fintype α] [DecidableEq α]

theorem Move.stem {d : S → Bool} {I : Finset α} {h : ℝ} {X : Op (Space S α)}
    {s t : Site S} (hm : Move d I h s t X) (b : Bool) (xs : List (Site S)) :
    Move d I h (TwistTree.stem b xs s) (TwistTree.stem b xs t) X := by
  induction xs generalizing s t with
  | nil => exact hm
  | cons z xs ih =>
    apply ih (s:=joinSide b s z) (t:=joinSide b t z)
    cases b
    · exact hm.left z
    · exact hm.right z

end FourierSchur.TwistTree
end

/-! # Lemma 6.3. A full round of commuting rotations -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.TwistTree
open HilbertConnection MixedConnection TwistSites ConnectionCommute Finset

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  [Nonempty α] (d : S → Bool) (I : Finset α) (h : ℝ)

theorem pair_one (b : Bool) (p x y : Site S)
    (hv : (joinSide b (joinSide b p x) y).Valid) :
    ∃ F, Move d I h (joinSide b (joinSide b p x) y) (joinSide b p (joinSide b x y)) F ∧
      Rotation d I h F ∧ ∀ Y, Motion d I h p.support Y → Commute Y F := by
  cases b
  · change ((p.node x).node y).Valid at hv
    rw [Site.valid_node,Site.valid_node,Site.support_node,disjoint_union_left] at hv
    obtain ⟨⟨_,_,hab⟩,_,had,hbd⟩ := hv
    obtain ⟨F,hf⟩ := exists_reassociate d hab hbd I h
    refine ⟨F,.rotate hf,⟨_,_,_,hab,had,hbd,.inl hf⟩,?_⟩
    exact fun _ hm => hm.phi_commute hab had hbd (.inl (Subset.refl _)) hf
  · change (y.node (x.node p)).Valid at hv
    rw [Site.valid_node,Site.valid_node,Site.support_node,disjoint_union_right] at hv
    obtain ⟨_,⟨_,_,hbd⟩,hab,had⟩ := hv
    obtain ⟨F,hf⟩ := exists_reassociate d hab hbd I h
    refine ⟨star F,(Move.rotate hf).rev,⟨_,_,_,hab,had,hbd,.inr (by rw [star_star]; exact hf)⟩,?_⟩
    intro Y hm
    have hc := hm.phi_commute hab had hbd (.inr (Subset.refl _)) hf
    exact (commute_inverse hc.symm hf.2.2.1).symm

theorem pair_round (b : Bool) (xs : List (Site S)) (p : Site S) (hv : (stem b xs p).Valid) :
    ∃ fs : List (Op (Space S α)), fs.length = xs.length / 2 ∧
      Move d I h (stem b xs p) (stem b (pairSites b xs) p) fs.reverse.prod ∧
      Layer d I h fs ∧ ∀ F ∈ fs, ∀ Y, Motion d I h p.support Y → Commute Y F := by
  induction xs using List.twoStepInduction generalizing p with
  | nil | singleton =>
    rw [pairSites]
    exact ⟨[],by simp,.refl _,by simp [Layer],by simp⟩
  | cons_cons x y xs ih _ =>
    let u := joinSide b (joinSide b p x) y
    let v := joinSide b p (joinSide b x y)
    have hu : u.Valid := stem_valid b xs u hv
    obtain ⟨F,hf,hr,hc⟩ := pair_one d I h b p x y hu
    have hm := hf.stem b xs
    obtain ⟨fs,hlen,hfs,⟨hl,hpw⟩,hp⟩ := ih v (hm.valid hv)
    refine ⟨F :: fs,?_,?_,⟨?_,?_⟩,?_⟩
    · simp only [List.length_cons,hlen]; omega
    · rw [pairSites,List.reverse_cons,List.prod_append,List.prod_singleton]
      exact hm.trans hfs
    · intro Z hz
      exact (List.mem_cons.mp hz).elim (fun e => e.symm ▸ hr) (hl Z)
    · rw [List.pairwise_cons]
      exact ⟨fun Z hz => hp Z hz F ((hf.motion hu).mono hf.support.subset),hpw⟩
    · intro Z hz Y hy
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hc Y hy
      · exact hp Z hz Y (hy.mono (join_support b p (joinSide b x y)))

theorem pair_layer (b : Bool) (xs : List (Site S)) (p : Site S) (hv : (stem b xs p).Valid) :
    Schedule d I h 1 (stem b xs p) (stem b (pairSites b xs) p) := by
  obtain ⟨_,_,hm,hl,_⟩ := pair_round d I h b xs p hv
  exact Schedule.single hl hm

end FourierSchur.TwistTree
end

/-! # Lemma 6.3. Logarithmically many commuting rotation levels

Pairing successive chunks halves the number of chunks up to a ceiling.
An unpaired last chunk advances unchanged. The argument applies to
both orientations, including empty words and lengths off powers of two.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open PrefixCoordinates HilbertConnection MixedConnection

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  [Nonempty α] (d : S → Bool) (I : Finset α) (h : ℝ)

theorem balance_stem (b : Bool) (n : ℕ) {xs : List (Site S)} {u : ℕ}
    (hl : xs.length ≤ 2^n) (hx : ∀ x ∈ xs, height x ≤ u)
    (hv : (stem b xs .empty).Valid) :
    ∃ s, Schedule d I h n (stem b xs .empty) s ∧ height s ≤ u+n+1 := by
  induction n generalizing xs u with
  | zero =>
    refine ⟨_,Schedule.refl _,?_⟩
    rw [pow_zero] at hl
    match xs with
    | [] => exact Nat.zero_le _
    | [x] =>
      change height (joinSide b .empty x) ≤ _
      rw [join_height,height]
      have := hx x (by simp)
      omega
    | _ :: _ :: _ => simp at hl
  | succ n ih =>
    have hs := pair_layer d I h b xs .empty hv
    have hp : (pairSites b xs).length ≤ 2^n := by
      rw [pow_succ] at hl
      rw [pair_count]
      omega
    obtain ⟨s,hm,he⟩ := ih hp (pair_height b hx) (hs.valid hv)
    exact ⟨s,by rw [Nat.add_comm n 1]; exact hs.trans hm,by omega⟩

theorem balance_half (b : Bool) {xs : List S} (hv : (half b xs).Valid)
    (n : ℕ) (hn : xs.length ≤ 2^n) :
    ∃ s, Schedule d I h n (half b xs) s ∧ height s ≤ n+1 := by
  have hl : (xs.map Site.leaf).length ≤ 2^n := by rwa [List.length_map]
  have hx : ∀ x ∈ xs.map Site.leaf, height x ≤ 0 := by
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    exact le_rfl
  have hs : stem b (xs.map Site.leaf) .empty = half b xs := stem_leaves _ _ _
  obtain ⟨s,hm,he⟩ := balance_stem d I h b n hl hx (hs.symm ▸ hv)
  rw [hs] at hm
  exact ⟨s,hm,by omega⟩

theorem balance_comb (k : ℕ) (I : Finset α) (h : ℝ) :
    ∃ s, Schedule Prod.fst I h (2 * Nat.clog 2 k) (comb k) s ∧
      height s ≤ Nat.clog 2 k + 2 := by
  let n := Nat.clog 2 k
  have hl (b : Bool) : (word k b).length ≤ 2^n := by
    simpa only [word,List.length_map,List.length_finRange] using
      Nat.le_pow_clog (by decide : 1 < 2) k
  have hw (b : Bool) := balance_half Prod.fst I h b (half_valid b (word_nodup k b)) n (hl b)
  obtain ⟨l,sl,hel⟩ := hw false
  obtain ⟨r,sr,her⟩ := hw true
  refine ⟨l.node r,?_,?_⟩
  · rw [two_mul]
    exact (sl.left _).trans (sr.right _)
  · rw [height]
    exact Nat.succ_le_succ (max_le hel her)

theorem balanced_action (k : ℕ) (I : Finset α) (h : ℝ) :
    ∃ (s : Site (Sites k)) (layers : List (List (Op (Space (Sites k) α)))),
      s.Valid ∧ s.leaves = (comb k).leaves ∧ height s ≤ Nat.clog 2 k + 2 ∧
      layers.length ≤ 2 * Nat.clog 2 k ∧ (∀ l ∈ layers, Layer Prod.fst I h l) ∧
      ∀ t : Tree I, eval Prod.fst h t s * layers.flatten.reverse.prod =
        eval Prod.fst h t (comb k) := by
  obtain ⟨s,⟨ls,hn,hl,hm⟩,hs⟩ := balance_comb k I h
  exact ⟨s,ls,hm.valid (comb_valid k),hm.leaves.symm,hs,hn,hl,fun t => hm.correct t (comb_valid k)⟩

end FourierSchur.TwistTree

end
end

-- Query Flow Space
section

/-! # Lemma 6.1. The Hilbert realization of a physical word sector -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.QueryFlow
open WordCasimir TransportWords TransportAdjoint TransportNorm
open scoped InnerProductSpace
variable {k d : ℕ}

abbrev Sector (S : Submodule ℂ (V k d)) := ↥(S.map (wordMap k d))

theorem complete (S : Submodule ℂ (V k d)) : CompleteSpace (Sector S) :=
  FiniteDimensional.complete ℂ _

theorem injective (k d : ℕ) : Function.Injective (wordMap k d) := by
  intro v u h
  exact (vec k d).injective (congrArg WithLp.ofLp h)

def chart (S : Submodule ℂ (V k d)) : S ≃ₗ[ℂ] Sector S :=
  Submodule.equivMapOfInjective (wordMap k d) (injective k d) S

variable {S : Submodule ℂ (V k d)}

def coord (S : Submodule ℂ (V k d)) : Sector S →ₗ[ℂ] V k d :=
  S.subtype.comp (chart S).symm.toLinearMap

theorem coord_mem (v : Sector S) : coord S v ∈ S := ((chart S).symm v).property

theorem coord_chart (v : S) : coord S (chart S v) = v.val :=
  congrArg Subtype.val ((chart S).symm_apply_apply v)

theorem coord_norm (v : Sector S) : word k d (coord S v) = ‖v‖ := by
  obtain ⟨v,rfl⟩ := (chart S).surjective v
  rw [coord_chart]
  rfl

theorem coord_inner (v u : Sector S) : form (coord S v) (coord S u) = ⟪v,u⟫_ℂ := by
  obtain ⟨v,rfl⟩ := (chart S).surjective v
  obtain ⟨u,rfl⟩ := (chart S).surjective u
  rw [coord_chart,coord_chart]
  change form v.val u.val = ⟪wordMap k d v.val,wordMap k d u.val⟫_ℂ
  simp only [PiLp.inner_apply,RCLike.inner_apply']
  rfl

def Preserves (S : Submodule ℂ (V k d)) (H : Op (V k d)) : Prop :=
  ∀ v, v ∈ S → H v ∈ S

def skewOp (H : Op (V k d)) (h : Preserves S H) : Sector S →L[ℂ] Sector S :=
  LinearMap.toContinuousLinearMap (Complex.I •
    ((chart S).toLinearMap.comp ((H.restrict h).comp (chart S).symm.toLinearMap)))

theorem coord_skew (H : Op (V k d)) (h : Preserves S H) (v : Sector S) :
    coord S (skewOp H h v) = Complex.I • H (coord S v) := by
  change coord S (Complex.I • chart S ((H.restrict h) ((chart S).symm v))) = _
  rw [map_smul,coord_chart]
  rfl

theorem skew_inner (H : Op (V k d)) (h : Preserves S H) (ha : Adj H H)
    (v u : Sector S) : ⟪v,skewOp H h u⟫_ℂ = ⟪-(skewOp H h v),u⟫_ℂ := by
  rw [← coord_inner,← coord_inner,map_neg,coord_skew,coord_skew]
  have he := (skew ha).neg (coord S v) (coord S u)
  simp only [LinearMap.neg_apply,neg_neg,LinearMap.smul_apply] at he
  exact he.symm

end FourierSchur.QueryFlow

end
end

-- Transport Level
section

/-! Concrete fixed generators for the two kinds of levels in Lemma F.6.
The two rotation residues share n+1 generators for 2^n padded pairs.
The bisection generators are phase conjugates supported on rectangles. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TransportLevel
open WordCasimir TransportBracket TransportWords TransportBlocks TransportNorm TransportAdjoint
open DyadicPrefix BlockWidth

variable {k d n : ℕ} {J : Type} [Fintype J]
  {s : Finset (Fin k)} {b : Fin k → Bool} {δ : ℂ}

def pairSpace (s : Finset (Fin k)) (d w : ℕ) :=
  localSpace s d w ⊓ localSpace sᶜ d w

def Fixed (s : Finset (Fin k)) (b : Fin k → Bool) (δ : ℂ) (X : Op (V k d)) : Prop :=
  Adj X X ∧ Adj (Complex.I • X) (-(Complex.I • X)) ∧
  Generator (letters b) δ (Complex.I • X) ∧
  ∀ w v, v ∈ pairSpace s d w → (Complex.I • X) v ∈ pairSpace s d w

theorem fixed_sum (hδ : star δ = δ) (hb : ∀ i ∈ s, ∀ j ∈ s, b i = b j)
    (p q : J → Fin k → ℂ) (hp : ∀ j, Signed (p j)) (hq : ∀ j, Signed (q j))
    (hd : ∀ j i, p j i * q j i = 0)
    (hs : ∀ j i, p j i ≠ 0 → i ∈ s) (ht : ∀ j i, q j i ≠ 0 → i ∈ s)
    (hg : Generator (letters (d := d) b) δ (∑ j, ham (letters b) δ (p j) (q j) 1 1)) :
    Fixed s b δ (∑ j, ham (letters (d := d) b) δ (p j) (q j) 1 1) := by
  have ha (j : J) : Adj (ham (letters (d := d) b) δ (p j) (q j) 1 1)
      (ham (letters b) δ (p j) (q j) 1 1) := by
    simpa only [star_one] using letters_hermitian b hδ (hp j) (hq j) (hd j) (1 : Fin d → ℂ)
  have h := hermitian_sum ha
  refine ⟨h, skew h, CombLayer.generator_skew hg, ?_⟩
  intro w v hv
  rw [LinearMap.smul_apply, LinearMap.sum_apply]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro j _
  exact Reassociate.pair_width (s := s) (v := v) (w := w) (w' := w)
    b δ (p j) (q j) (hd j) hb (hs j) (ht j) hv.1 hv.2

theorem one_small (d : ℕ) : Small (1 : Fin d → ℂ) := fun _ => by simp

set_option maxHeartbeats 1200000 in
theorem rotations (hδ : star δ = δ) (hb : ∀ i ∈ s, ∀ j ∈ s, b i = b j)
    (d : ℕ) (f : Fin k → Fin (2^n)) {u x y : Fin k → ℂ}
    (hu : Signed u) (hx : Signed x) (hy : Signed y) (hd : ∀ i, x i * y i = 0)
    (hu' : ∀ i, u i ≠ 0 → i ∈ s) (hx' : ∀ i, x i ≠ 0 → i ∈ s)
    (hy' : ∀ i, y i ≠ 0 → i ∈ s) :
    ∃ H : Fin (n+1) → Op (V k d), (∀ j, Fixed s b δ (H j)) ∧
      (∑ j, ham (letters b) δ (preceding f u j) (oneBlock f x j) 1 1) =
        ∑ l : Fin n, H l.succ ∧
      (∑ j, ham (letters b) δ (oneBlock f x j) (oneBlock f y j) 1 1) = H 0 := by
  let E := letters (d := d) b
  let S := ∑ j, ham E δ (oneBlock f x j) (oneBlock f y j) 1 1
  refine ⟨Fin.cases S (layer E δ 1 1 f u x), ?_, ?_, rfl⟩
  · intro j
    cases j using Fin.cases with
    | zero =>
      change Fixed s b δ S
      refine fixed_sum (d := d) hδ hb (oneBlock f x) (oneBlock f y) (oneBlock_signed f hx) (oneBlock_signed f hy)
        ?_ ?_ ?_ (sibling_generator E δ (one_small d) (one_small d) f hx hy hd)
      · intro j i; unfold oneBlock; split <;> simp [hd]
      · intro j i h; apply hx'; intro e; simp [oneBlock,e] at h
      · intro j i h; apply hy'; intro e; simp [oneBlock,e] at h
    | succ l =>
      change Fixed s b δ (layer E δ 1 1 f u x l)
      refine fixed_sum (d := d) hδ hb (leftHalf f u l) (rightHalf f x l) ?_ ?_ ?_ ?_ ?_
        (layer_generator E δ (one_small d) (one_small d) f hu hx l)
      · intro j
        have h : Signed (fun i => Dyadic.p n l j (f i)) :=
          fun i => (Dyadic.p_binary n l j (f i)).imp_right Or.inl
        exact h.mul hu
      · intro j
        have h : Signed (fun i => Dyadic.q n l j (f i)) :=
          fun i => (Dyadic.q_binary n l j (f i)).imp_right Or.inl
        exact h.mul hx
      · intro j i
        rw [leftHalf,rightHalf,mul_mul_mul_comm,Dyadic.disjoint,zero_mul]
      · exact fun j i h => hu' i (right_ne_zero_of_mul h)
      · exact fun j i h => hx' i (right_ne_zero_of_mul h)
  · simpa using regroup E δ 1 1 f u x

theorem bisections {A : Type} [Fintype A] {T : A → Finset (Fin k)} (hT : Separate T)
    (b : A → Bool) (P : J → Finset A) (X : J → Set (Fin d))
    (hδ : star δ = δ) (p q : J → A → ℂ) (a : J → Fin d → ℂ)
    (hp : ∀ j, Signed (p j)) (hq : ∀ j, Signed (q j)) (ha : ∀ j, Small (a j))
    (hd : ∀ j i, p j i * q j i = 0)
    (hs : ∀ j i, i ∉ P j → p j i = 0 ∧ q j i = 0)
    (ht : ∀ j i, i ∉ X j → a j i = 0) :
    let H := ∑ j, ham (parts T b) δ (p j) (q j) (a j) (star (a j))
    Adj H H ∧ Adj (Complex.I • H) (-(Complex.I • H)) ∧
    TransportRectangles.Group (parts T b) δ P X (Complex.I • H) := by
  have h := hermitian_sum fun j =>
    parts_hermitian hT b hδ (hp j) (hq j) (hd j) (a j)
  refine ⟨h, skew h, fun j => Complex.I • ham (parts T b) δ (p j) (q j) (a j) (star (a j)),
    ?_, Finset.smul_sum⟩
  intro j
  refine ⟨p j,q j,a j,star (a j),Complex.I,hp j,hq j,hd j,ha j,?_,by simp,hs j,?_,rfl⟩
  · intro i; simpa using ha j i
  · intro i hi; simp [ht j i hi]

end FourierSchur.TransportLevel

end
end

-- Query Pulse Core
section

/-!
# Lemma 6.1. Pulse programs for a single regularized segment

All controls share the same list of generator indices. A short segment
is compiled in execution order, with its scale absorbed in the angles.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.QueryPulse

open GridSymbol QueryCoefficients Pulse Duhamel DuhamelTangent Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q L p m : ℕ}
  {Y : Fin q → End E} {A Z ν s : ℝ}

def expn (p : ℕ) := pulseExponent (p+4)

def small (p m : ℕ) (A Z : ℝ) := DuhamelAllL.exponent (expn p) m (radiusExponent (p+4)) A Z

def signal (g : Fin q → QueryCoefficients.Profile) (α : Fin q → ℝ) (i : Fin q) (t θ : ℝ) :=
  α i * value (g i) t θ

def velocity (Y : Fin q → End E) (g : Fin q → QueryCoefficients.Profile) (α : Fin q → ℝ)
    (ν t : ℝ) : End E :=
  ∑ i, ((α i * value (g i) t (ν*t) : ℝ) : ℂ) • Y i

def word (L p : ℕ) (g : Fin q → QueryCoefficients.Profile) (α : Fin q → ℝ) (ν s : ℝ) :
    Pulse.Word (Fin q) :=
  scaled s (pulseWord (linearSeed (GridCutoff.g L) (signal g α) (indices q))
    L 1 ν ((L:ℝ)^(gridExponent (p+4)))⁻¹).reverse

theorem velocity_eq (Y : Fin q → End E) (g : Fin q → QueryCoefficients.Profile)
    (α : Fin q → ℝ) (ν t : ℝ) :
    linear Y (linearWord (indices q) (signal g α) ν t) = velocity Y g α ν t := by
  have aux (l : List (Fin q)) :
      linear Y (linearWord l (signal g α) ν t) =
        (l.map fun i => (signal g α i t (ν*t):ℂ) • Y i).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change linear Y (linearWord l (signal g α) ν t) + _ =
        (signal g α i t (ν*t):ℂ) • Y i + _
      rw [ih, add_comm]
      rfl
  rw [aux, indices, List.map_ofFn, List.sum_ofFn]
  rfl

theorem angle_le {ι : Type*} (v : Pulse.Word ι) (a : ι × ℝ) (ha : a ∈ v) :
    |a.2| ≤ charge id v := by
  induction v with
  | nil => simp at ha
  | cons b v ih =>
    change |a.2| ≤ |b.2| + charge id v
    rcases List.mem_cons.mp ha with rfl | ha
    · exact le_add_of_nonneg_right (DuhamelRemainder.cost_nonneg _)
    · exact (ih ha).trans (le_add_of_nonneg_left (abs_nonneg _))

theorem short_angles {ι : Type*} (hL : 4 ≤ L) (hs : |s| ≤ ((L:ℝ)^small p m A Z)⁻¹)
    (v : Pulse.Word ι) (hc : charge id v ≤ (L:ℝ)^expn p) :
    ∀ a ∈ scaled s v, |a.2| ≤ 1 := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hb : expn p ≤ small p m A Z := by unfold small DuhamelAllL.exponent; omega
  intro a ha
  refine (angle_le _ _ ha).trans ?_
  rw [cost_scaled]
  refine (mul_le_mul (hc.trans (pow_le_pow_right₀ hl hb)) hs (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_inv_cancel₀ (by positivity)]

/-- The same positions and generator labels work coherently for every choice of
the retained amplitude, shifts, profile and oscillation frequency. -/
theorem schedule (L p : ℕ) (g g' : Fin q → QueryCoefficients.Profile)
    (α α' : Fin q → ℝ) (ν ν' s s' : ℝ) :
    (word L p g α ν s).map Prod.fst = (word L p g' α' ν' s').map Prod.fst := by
  simp only [word, scaled, List.map_map, Function.comp_def, List.map_reverse,
    pulseWord, List.map_flatMap, apply_ite (List.map Prod.fst), reverseWord,
    ratioWord, List.map_append, gridWord, linearSeed, List.map_id_fun']

end FourierSchur.QueryPulse

end
end

-- Query Capacity Pairs
section

/-! # Lemma 6.1. The disjoint pairs underlying one comb rotation level

Recording just the unitaries would lose the difference between the
prefix and the fresh pair. This proof keeps the two sides separately
and identifies the prefix at every step of the rotation list.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.QueryCapacity
open Finset TwistTree TwistSites HilbertConnection MixedConnection ConnectionCommute

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {d : S → Bool} {I : Finset α} {h : ℝ} {b : Bool} {n : ℕ} {E P : Finset S}

def before (P : Finset S) (A B : Fin n → Finset S) (i : Fin n) : Finset S :=
  univ.filter fun s => s ∈ P ∨ ∃ j, j < i ∧ s ∈ A j ∪ B j

theorem before_zero (P U V : Finset S) (A B : Fin n → Finset S) :
    before P (Fin.cons U A) (Fin.cons V B) 0 = P := by
  ext i
  simp [before]

theorem before_succ (P U V : Finset S) (A B : Fin n → Finset S) (i : Fin n) :
    before P (Fin.cons U A) (Fin.cons V B) i.succ = before (P ∪ (U ∪ V)) A B i := by
  ext s
  simp [before,Fin.exists_fin_succ,or_assoc]

def Rot (d : S → Bool) (I : Finset α) (h : ℝ) (b : Bool)
    (P U V : Finset S) (F : Op (Space S α)) : Prop :=
  if b then reassociate d V U P I h (star F) else reassociate d P U V I h F

def Steps (d : S → Bool) (I : Finset α) (h : ℝ) (b : Bool) (E P : Finset S)
    (fs : List (Op (Space S α))) : Prop :=
  ∃ A B : Fin fs.length → Finset S,
    (∀ i, Disjoint (A i) (B i)) ∧ (∀ i, Disjoint P (A i ∪ B i)) ∧
    (∀ i, A i ∪ B i ⊆ E) ∧ Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j)) ∧
    ∀ i, Rot d I h b (before P A B i) (A i) (B i) (fs.get i)

theorem steps_nil (d : S → Bool) (I : Finset α) (h : ℝ) (b : Bool) (E P : Finset S) :
    Steps d I h b E P [] := by
  exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun ⦃i⦄ => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem steps_cons {U V : Finset S} {F : Op (Space S α)} {fs : List (Op (Space S α))}
    (hd : Disjoint U V) (hp : Disjoint P (U ∪ V)) (he : U ∪ V ⊆ E)
    (hf : Rot d I h b P U V F) (hs : Steps d I h b E (P ∪ (U ∪ V)) fs) :
    Steps d I h b E P (F :: fs) := by
  obtain ⟨A,B,hab,hp',he',hs',hr⟩ := hs
  refine ⟨Fin.cons U A,Fin.cons V B,?_,?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hd
    | succ i => exact hab i
  · intro i
    cases i using Fin.cases with
    | zero => exact hp
    | succ i => exact (disjoint_union_left.mp (hp' i)).1
  · intro i
    cases i using Fin.cases with
    | zero => exact he
    | succ i => exact he' i
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · exact (disjoint_union_left.mp (hp' _)).2
    · exact (disjoint_union_left.mp (hp' _)).2.symm
    · exact hs' (fun e => hij (congrArg Fin.succ e))
  · intro i
    cases i using Fin.cases with
    | zero => rw [before_zero]; exact hf
    | succ i => rw [before_succ]; exact hr i

theorem stem_cover (b : Bool) (xs : List (Site S)) (p : Site S) :
    p.support ⊆ (stem b xs p).support := by
  induction xs generalizing p with
  | nil => exact Subset.refl _
  | cons x xs ih => exact (join_support b p x).trans (ih _)

theorem join_union (b : Bool) (x y : Site S) :
    (joinSide b x y).support = x.support ∪ y.support := by
  cases b <;> simp [joinSide,union_comm]

variable [Nonempty α] (d : S → Bool) (I : Finset α) (h : ℝ)

theorem step_one (b : Bool) (p x y : Site S)
    (hv : (joinSide b (joinSide b p x) y).Valid) :
    Disjoint x.support y.support ∧ Disjoint p.support (x.support ∪ y.support) ∧
    ∃ F, Move d I h (joinSide b (joinSide b p x) y) (joinSide b p (joinSide b x y)) F ∧
      Rotation d I h F ∧ Rot d I h b p.support x.support y.support F ∧
      ∀ Y, Motion d I h p.support Y → Commute Y F := by
  cases b
  · change ((p.node x).node y).Valid at hv
    rw [Site.valid_node,Site.valid_node,Site.support_node,disjoint_union_left] at hv
    obtain ⟨⟨_,_,hab⟩,_,had,hbd⟩ := hv
    obtain ⟨F,hf⟩ := exists_reassociate d hab hbd I h
    refine ⟨hbd,disjoint_union_right.mpr ⟨hab,had⟩,F,.rotate hf,
      ⟨_,_,_,hab,had,hbd,.inl hf⟩,hf,?_⟩
    exact fun _ hm => hm.phi_commute hab had hbd (.inl (Subset.refl _)) hf
  · change (y.node (x.node p)).Valid at hv
    rw [Site.valid_node,Site.valid_node,Site.support_node,disjoint_union_right] at hv
    obtain ⟨_,⟨_,_,hbd⟩,hab,had⟩ := hv
    obtain ⟨F,hf⟩ := exists_reassociate d hab hbd I h
    refine ⟨hab.symm,disjoint_union_right.mpr ⟨hbd.symm,had.symm⟩,star F,(Move.rotate hf).rev,
      ⟨_,_,_,hab,had,hbd,.inr (by rw [star_star]; exact hf)⟩,by simpa [Rot] using hf,?_⟩
    intro Y hm
    exact (commute_inverse (hm.phi_commute hab had hbd (.inr (Subset.refl _)) hf).symm hf.2.2.1).symm

theorem step_round (b : Bool) (xs : List (Site S)) (p : Site S) (hv : (stem b xs p).Valid)
    (he : (stem b xs p).support ⊆ E) :
    ∃ fs : List (Op (Space S α)), fs.length = xs.length / 2 ∧
      Move d I h (stem b xs p) (stem b (pairSites b xs) p) fs.reverse.prod ∧
      Layer d I h fs ∧ Steps d I h b E p.support fs ∧
      ∀ F ∈ fs, ∀ Y, Motion d I h p.support Y → Commute Y F := by
  induction xs using List.twoStepInduction generalizing p with
  | nil | singleton =>
    rw [pairSites]
    exact ⟨[],by simp,.refl _,by simp [Layer],steps_nil ..,by simp⟩
  | cons_cons x y xs ih _ =>
    let u := joinSide b (joinSide b p x) y
    let v := joinSide b p (joinSide b x y)
    have hu : u.Valid := stem_valid b xs u hv
    obtain ⟨hd,hj,F,hf,hr,hr',hc⟩ := step_one d I h b p x y hu
    have hm := hf.stem b xs
    have ht : (stem b xs v).support ⊆ E := hm.support.symm.subset.trans he
    obtain ⟨fs,hlen,hfs,⟨hl,hpw⟩,hts,hp⟩ := ih v (hm.valid hv) ht
    refine ⟨F :: fs,?_,?_,⟨?_,?_⟩,?_,?_⟩
    · simp only [List.length_cons,hlen]; omega
    · rw [pairSites,List.reverse_cons,List.prod_append,List.prod_singleton]
      exact hm.trans hfs
    · intro Z hz
      exact (List.mem_cons.mp hz).elim (fun e => e.symm ▸ hr) (hl Z)
    · rw [List.pairwise_cons]
      exact ⟨fun Z hz => hp Z hz F ((hf.motion hu).mono hf.support.subset),hpw⟩
    · have hs : v.support ⊆ E := (stem_cover b xs v).trans ht
      have hv' : v.support = p.support ∪ (x.support ∪ y.support) := by
        unfold v
        rw [join_union,join_union]
      rw [hv'] at hs hts
      exact steps_cons hd hj (subset_union_right.trans hs) hr' hts
    · intro Z hz Y hy
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hc Y hy
      · exact hp Z hz Y (hy.mono (join_support b p (joinSide b x y)))

end FourierSchur.QueryCapacity

end
end

-- Query Flow Moment
section

/-! # Lemma 6.1. Transporting (G.2) to the unit sphere of a word sector

Every nested bracket acquires exactly one factor of i per generator.
The reference estimate specializes to a single coordinate without any
change of its constant.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.QueryFlow
open WordCasimir TransportWords TransportNorm TransportBracket TransportReference
  TransportG2 Duhamel DuhamelComparison

variable {k d L : ℕ} {ι : Type} {C : ℝ} {S : Submodule ℂ (V k d)}
  (H : ι → Op (V k d)) (hi : ∀ i, Preserves S (H i))

def Y : ι → End (Sector S) := fun i => (skewOp (H i) (hi i)).toLinearMap

theorem coord_bracket (p : List ι) (j : ι) (v : Sector S) :
    coord S (nest (Y H hi) p j v) =
      Complex.I^(p.length+1) • nested (H j) (p.map H) (coord S v) := by
  induction p generalizing v with
  | nil =>
    rw [List.length_nil,pow_one]
    exact coord_skew _ _ _
  | cons i p ih =>
    let N := nested (H j) (p.map H)
    let T := nest (Y H hi) p j
    let a := Complex.I^(p.length+1)
    change coord S (skewOp (H i) (hi i) (T v) - T (skewOp (H i) (hi i) v)) =
      Complex.I^((p.length+1)+1) • (H i (N (coord S v)) - N (H i (coord S v)))
    have hh (u : Sector S) : coord S (T u) = a • N (coord S u) := ih u
    rw [map_sub,coord_skew,hh,hh,coord_skew,map_smul,map_smul,smul_smul,smul_smul,
      mul_comm Complex.I a,pow_succ,smul_sub]

theorem nest_norm (p : List ι) (j : ι) (v : Sector S) :
    ‖nest (Y H hi) p j v‖ = word k d (nested (H j) (p.map H) (coord S v)) := by
  rw [← coord_norm,coord_bracket,map_smul_eq_mul,norm_pow,Complex.norm_I,one_pow,one_mul]

theorem singleton_length (v : V k d) :
    TransportReference.length (fun _ : Unit => v) = word k d v := by
  rw [TransportReference.length,tsum_fintype,Fintype.sum_unique,
    Real.sqrt_sq (apply_nonneg _ _)]

theorem uniform_of_g2
    (h : ∀ v, v ∈ S → word k d v = 1 → ∀ j l, (l : List ι).length ≤ L →
      G2 C L (H j) (l.map H) (fun _ : Unit => v)) :
    Uniform (Y H hi) L (Real.exp ((5*C+1)*L)) ((L:ℝ)^9) := by
  intro v hv p j hp
  have hb := (h _ (coord_mem v) ((coord_norm v).trans hv) j p hp).2
  rw [lift_nested,List.length_map] at hb
  rw [nest_norm,← pow_mul]
  exact (singleton_length _).symm.le.trans hb

end FourierSchur.QueryFlow

end
end

-- Query Pulse
section

/-! # Lemma 6.1. Applying Theorem G.1 to a transport segment -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.QueryPulse

open GridSymbol QueryCoefficients Pulse Duhamel DuhamelTangent Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q L p m : ℕ}
  {Y : Fin q → End E} {A Z ν s : ℝ}

theorem word_bounds (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (g : Fin q → QueryCoefficients.Profile) (hg : ∀ i, Valid (g i))
    (α : Fin q → ℝ) (ha : ∀ i, |α i| ≤ 1)
    (hν : 0 ≤ ν) (hs : |s| ≤ ((L:ℝ)^small p m A Z)⁻¹) :
    (word L p g α ν s).length ≤ L^expn p ∧ ∀ a ∈ word L p g α ν s, |a.2| ≤ 1 := by
  obtain ⟨f,hf,hc,hb⟩ := QueryCoefficients.coefficients g hg α ha hL hq
  have h₁ : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hq' := hq.trans (pow_le_pow_right₀ h₁ (Nat.le_add_right p 4))
  have hP := one_le_pow₀ (n := p+4) h₁
  have hl : ((indices q).length:ℝ) ≤ (L:ℝ)^(p+4) := by simpa [indices] using hq'
  obtain ⟨hw,hd,_⟩ := GridSymbol.linear_cost (gridExponent (p+4)) hL hν (indices q) hl hP
    le_rfl (signal g α) f hf hc (GridSeed.pointwise_modes f hb)
  refine ⟨?_,short_angles hL hs _ hd⟩
  rw [word, scaled, List.length_map]
  exact hw

theorem piece (F : Flow Y) (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (g : Fin q → QueryCoefficients.Profile) (hg : ∀ i, Valid (g i))
    (α : Fin q → ℝ) (ha : ∀ i, |α i| ≤ 1)
    (hν : 0 ≤ ν) (hs : |s| ≤ ((L:ℝ)^small p m A Z)⁻¹)
    (y : ℝ → E) (cy : ContinuousOn y (Icc 0 1))
    (hy : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt y (s • velocity Y g α ν t (y t)) t)
    (hv : ‖y 0‖ = 1) (h : DuhamelComparison.Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m)) :
    let w := word L p g α ν s
    w.length ≤ L^(expn p) ∧ (∀ a ∈ w, |a.2| ≤ 1) ∧
      ‖evolve F w 1 (y 0) - y 1‖ ≤ Real.exp (-A*L) := by
  obtain ⟨f,hf,hc,hb⟩ := QueryCoefficients.coefficients g hg α ha hL hq
  have h₁ : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hq' := hq.trans (pow_le_pow_right₀ h₁ (Nat.le_add_right p 4))
  have hP := one_le_pow₀ (n := p+4) h₁
  obtain ⟨hl,hc',he⟩ := theorem_G_1_linear F hL hν hq' hP le_rfl (signal g α) f
    hf hc hb m A Z s hs y cy (fun t ht => by rw [velocity_eq]; exact hy t ht) hv h
  refine ⟨?_, short_angles hL hs _ hc', ?_⟩
  · rw [word, scaled, List.length_map]
    exact hl
  · change ‖evolve F (scaled s _) 1 (y 0) - y 1‖ ≤ _
    rw [evolve_scaled, one_mul]
    exact he

end FourierSchur.QueryPulse

end
end

-- Query Pulse Digital
section

/-! # Lemma 6.1. Uniform angle stability and the inverse pulse list -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.QueryPulse

open GridSymbol QueryCoefficients Pulse Duhamel DuhamelTangent Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q L p m : ℕ}
  {Y : Fin q → End E} {A Z ν s : ℝ}

open QueryPrecision

theorem one_lipschitz {W M : ℝ} (F : Flow Y) (h : DuhamelComparison.Uniform Y L W M)
    (i : Fin q) (v : E) (hv : ‖v‖ = 1) (a b : ℝ) :
    ‖F.P i b v - F.P i a v‖ ≤ W*M*|b-a| := by
  have hd (x : ℝ) (_ : x ∈ (univ : Set ℝ)) :=
    (Duhamel.derivative F i v x).hasDerivWithinAt (s := univ)
  have hb (x : ℝ) (_ : x ∈ (univ : Set ℝ)) : ‖Y i (F.P i x v)‖ ≤ W*M := by
    simpa only [Duhamel.nest, List.length_nil, zero_add, pow_one] using
      h (F.P i x v) ((F.norm ..).trans hv) [] i (Nat.zero_le _)
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun t => Y i (F.P i t v)) hd hb (mem_univ a) (mem_univ b)

def quantize (b : ℕ) (w : Pulse.Word (Fin q)) : Pulse.Word (Fin q) :=
  w.map fun a => (a.1, time b a.2)

theorem quantize_schedule (b : ℕ) (w : Pulse.Word (Fin q)) :
    (quantize b w).map Prod.fst = w.map Prod.fst := by
  simp [quantize, Function.comp_def]

theorem quantize_angles (b : ℕ) (w : Pulse.Word (Fin q)) (hw : ∀ a ∈ w, |a.2| ≤ 1) :
    ∀ a ∈ quantize b w, |a.2| ≤ 1 := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  exact time_bound _ (hw _ hx)

theorem quantize_error (F : Flow Y)
    (h : DuhamelComparison.Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m))
    (w : Pulse.Word (Fin q)) (hw : ∀ a ∈ w, |a.2| ≤ 1) (B : ℝ) (v : E) (hv : ‖v‖ = 1) :
    ‖evolve F (quantize (bits B L) w) 1 v - evolve F w 1 v‖ ≤
      w.length * (Real.exp (Z*L) * (L:ℝ)^m * Real.exp (-B*L)) := by
  induction w generalizing v with
  | nil => simp [quantize,evolve]
  | cons x w ih =>
    obtain ⟨i,a⟩ := x
    let b := time (bits B L) a
    have ha : |a| ≤ 1 := hw _ List.mem_cons_self
    have ht := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      (F.P i b v) ((F.norm ..).trans hv)
    have hh : ‖F.P i b v - F.P i a v‖ ≤ Real.exp (Z*L) * (L:ℝ)^m * Real.exp (-B*L) :=
      (one_lipschitz F h i v hv a b).trans (mul_le_mul_of_nonneg_left
        ((time_error _ ha).trans (precision B L)) (by positivity))
    simp only [quantize, List.map_cons, evolve, mul_one, Module.End.mul_apply, List.length_cons,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (evolve F w 1 (F.P i b v)) _).trans
      (add_le_add ht ?_)
    rw [← map_sub,evolve_norm]
    exact hh

theorem power_cost (L d : ℕ) :
    (L:ℝ)^d ≤ Real.exp ((d:ℝ)*L) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (L:ℝ)]) _

def angleBits (L d m : ℕ) (A Z : ℝ) := bits (A + Z + m + d) L

theorem digital_error (F : Flow Y)
    (h : DuhamelComparison.Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m))
    (w : Pulse.Word (Fin q)) (hw : ∀ a ∈ w, |a.2| ≤ 1)
    (d : ℕ) (hl : w.length ≤ L^d) (A : ℝ) (v : E) (hv : ‖v‖ = 1) :
    ‖evolve F (quantize (angleBits L d m A Z) w) 1 v - evolve F w 1 v‖ ≤
      Real.exp (-A*L) := by
  have hc : (w.length:ℝ) ≤ (L:ℝ)^d := by exact_mod_cast hl
  refine (quantize_error F h w hw (A + Z + m + d) v hv).trans ?_
  refine (mul_le_mul (hc.trans (power_cost L d)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (power_cost L m) (Real.exp_pos _).le)
    (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem inverse_angles (w : Pulse.Word (Fin q)) (hw : ∀ a ∈ w, |a.2| ≤ 1) :
    ∀ a ∈ reverseWord w, |a.2| ≤ 1 := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  simpa only [abs_neg] using hw x (List.mem_reverse.mp hx)

theorem inverse_evolve (F : Flow Y) (w : Pulse.Word (Fin q)) :
    evolve F (reverseWord w) 1 = pull F w 1 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨i,a⟩ := x
    have he : reverseWord ((i,a)::w) = reverseWord w ++ [(i,-a)] := by
      simp [reverseWord]
    rw [he,evolve_append,ih,evolve,evolve,pull,one_mul,neg_mul]

end FourierSchur.QueryPulse

end
end

-- Query Pulse Restrict
section

/-! # Lemma 6.1. Restricting a unitary segment to the promised subspace -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.QueryPulse

open GridSymbol QueryCoefficients Pulse Duhamel DuhamelTangent Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {q L p m : ℕ}
  {Y : Fin q → End E} {A Z ν s : ℝ}

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {R : Type*}
  [CStarAlgebra R] (ρ : R →ₐ[ℂ] (U →L[ℂ] U)) (e : E →ₗᵢ[ℂ] U)

def ok (Y : Fin q → End E) (L p m : ℕ) (A Z : ℝ) (H : ℝ → R) : Prop :=
  ∃ (g : Fin q → QueryCoefficients.Profile) (α : Fin q → ℝ) (ν s : ℝ),
    (∀ i, Valid (g i)) ∧ (∀ i, |α i| ≤ 1) ∧ 0 ≤ ν ∧
    |s| ≤ ((L:ℝ)^small p m A Z)⁻¹ ∧
    ∀ t ∈ Icc (0:ℝ) 1, ∀ v : E, ρ (H t) (e v) = e (s • velocity Y g α ν t v)

open scoped InnerProductSpace
open QuerySegments
local instance realActionInner : InnerProductSpace ℝ U := InnerProductSpace.rclikeToReal ℂ U

variable {H V : ℝ → R} {t : ℝ}

theorem action_deriv (hρ : Continuous ρ)
    (hd : HasDerivAt V (H t * V t) t) (x : U) :
    HasDerivAt (fun u => ρ (V u) x) (ρ (H t) (ρ (V t) x)) t := by
  let B : R →L[ℂ] (U →L[ℂ] U) := ⟨ρ.toLinearMap, hρ⟩
  let f := ((ContinuousLinearMap.apply ℂ U x).comp B).restrictScalars ℝ
  rw [← mul_apply_eq_comp, ← map_mul]
  exact f.hasFDerivAt.comp_hasDerivAt t hd

theorem action_skew (hρ : Continuous ρ)
    (hn : ∀ W ∈ unitary R, ∀ x : U, ‖ρ W x‖ = ‖x‖)
    (hu : ∀ u ∈ Icc (0:ℝ) 1, V u ∈ unitary R) (ht : t ∈ Icc (0:ℝ) 1)
    (hd : HasDerivAt V (H t * V t) t) (x : U) :
    2 * inner ℝ x (ρ (H t) x) = 0 := by
  let y := ρ (star (V t)) x
  have he : ρ (V t) y = x := by
    unfold y
    rw [← mul_apply_eq_comp, ← map_mul, Unitary.mul_star_self_of_mem (hu t ht),
      map_one, one_apply_eq_self]
  have hd' := (action_deriv ρ hρ hd y).norm_sq
  rw [he] at hd'
  have hc : HasDerivWithinAt (fun u => ‖ρ (V u) y‖^2) 0 (Icc 0 1) t :=
    (hasDerivWithinAt_const t _ (‖y‖^2)).congr
      (fun u h => by rw [hn _ (hu u h)]) (by rw [hn _ (hu t ht)])
  have hu' := uniqueDiffOn_Icc zero_lt_one t ht
  exact (hd'.hasDerivWithinAt.derivWithin hu').symm.trans (hc.derivWithin hu')

variable [CompleteSpace U] [CompleteSpace E]

def pin : U →L[ℂ] E := e.toContinuousLinearMap.adjoint

theorem pin_left (v : E) : pin e (e v) = v := by
  apply ext_inner_right ℂ
  intro w
  exact (e.toContinuousLinearMap.adjoint_inner_left w (e v)).trans (e.inner_map_map v w)

theorem pin_perp (x : U) (v : E) :
    inner ℝ (x - e (pin e x)) (e v) = 0 := by
  change (inner ℂ (x - e (pin e x)) (e v)).re = 0
  rw [inner_sub_left, e.inner_map_map]
  rw [show ⟪pin e x, v⟫_ℂ = ⟪x,e v⟫_ℂ from e.toContinuousLinearMap.adjoint_inner_left v x,
    sub_self, Complex.zero_re]

theorem restricted_orbit (hρ : Continuous ρ)
    (hn : ∀ W ∈ unitary R, ∀ x : U, ‖ρ W x‖ = ‖x‖)
    (h0 : V 0 = 1) (hu : ∀ t ∈ Icc (0:ℝ) 1, V t ∈ unitary R)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt V (H t * V t) t)
    {B : ℝ → End E} (hi : ∀ t ∈ Icc (0:ℝ) 1, ∀ v, ρ (H t) (e v) = e (B t v))
    (v : E) :
    let y := fun t => pin e (ρ (V t) (e v))
    y 0 = v ∧ (∀ t ∈ Icc (0:ℝ) 1, e (y t) = ρ (V t) (e v)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt y (B t (y t)) t) := by
  let x := fun t => ρ (V t) (e v)
  let y := fun t => pin e (x t)
  let r := fun t => x t - e (y t)
  have hx : x 0 = e v := by simp [x,h0]
  have hy : y 0 = v := by rw [show y 0 = pin e (x 0) from rfl, hx, pin_left]
  have hr : r 0 = 0 := sub_eq_zero.mpr (hx.trans (congrArg e hy.symm))

  have hxd (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt x (ρ (H t) (x t)) t := action_deriv ρ hρ (hd t ht) (e v)
  have hyd (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt y (pin e (ρ (H t) (x t))) t :=
    ((pin e).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hxd t ht)
  have hr' (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivWithinAt (fun u => ‖r u‖^2) 0 (Icc 0 1) t := by
    let z := ρ (H t) (x t)
    have hr₁ : HasDerivAt r (z - e (pin e z)) t := (hxd t ht).sub
      ((e.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hyd t ht))
    have hr₂ := action_skew ρ hρ hn hu ht (hd t ht) (r t)
    have hr₃ (u : E) : inner ℝ (r t) (e u) = 0 := pin_perp e _ _
    have hr₄ : ρ (H t) (r t) = z - e (B t (y t)) := by
      unfold r z
      rw [map_sub,hi t ht]
    rw [hr₄,inner_sub_right,hr₃,sub_zero] at hr₂
    have hh := hr₁.norm_sq
    rw [inner_sub_right,hr₃,sub_zero,hr₂] at hh
    exact hh.hasDerivWithinAt

  have he (t) (ht : t ∈ Icc (0:ℝ) 1) : e (y t) = x t := by
    have hb := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => (0:ℝ)) hr' (fun _ _ => (norm_zero).le)
      (left_mem_Icc.mpr zero_le_one) ht
    simp only [hr,norm_zero, zero_pow (by decide : 2 ≠ 0),sub_zero,zero_mul] at hb
    have hr₀ : r t = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))))
    exact (sub_eq_zero.mp hr₀).symm
  refine ⟨hy,he,fun t ht => ?_⟩
  have h := hyd t ht
  rw [← he t ht,hi t ht,pin_left] at h
  exact h

end FourierSchur.QueryPulse

end
end

-- Query Segments Cost
section

/-! # Uniform polynomial mesh depth and endpoint tolerance for Lemma 6.1 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegments
open QueryPulse

def depth (p m r : ℕ) (A C : ℝ) := small p m (A+1) C + r + 1
def meshSize (L p m r : ℕ) (A C : ℝ) := L^(depth p m r A C + 2)
def stepSize (L p m r : ℕ) (A C : ℝ) := ((L:ℝ)^depth p m r A C)⁻¹
def horizon (L : ℕ) (A K : ℝ) := (A + 1 + K)*L

variable {p m r L : ℕ} {A C K b : ℝ}

theorem mesh (p m r : ℕ) (C : ℝ) (hL : 4 ≤ L) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hl : 2*(A + 1 + K) ≤ L) :
    Mesh (horizon L A K) (stepSize L p m r A C) (meshSize L p m r A C) := by
  have h4 : (4:ℝ) ≤ L := by exact_mod_cast hL
  have hp : 0 < L := by omega
  refine ⟨?_,by unfold stepSize; positivity,?_,by unfold meshSize; positivity,?_⟩
  · unfold horizon
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  · rw [stepSize,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    refine (show (2:ℝ) ≤ L by linarith).trans ?_
    exact le_self_pow₀ (by linarith) (by unfold depth; omega)
  · rw [meshSize,stepSize,horizon,Nat.cast_pow,pow_add,mul_right_comm,
      mul_inv_cancel₀ (by positivity),one_mul,sq]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hl (by positivity)

theorem scaled (hL : 4 ≤ L) (hb : |b| ≤ (L:ℝ)^r) (p m : ℕ) (A C : ℝ) :
    stepSize L p m r A C * |b| ≤ ((L:ℝ)^small p m (A+1) C)⁻¹ := by
  have h4 : (4:ℝ) ≤ L := by exact_mod_cast hL
  have hp : 0 < L := by omega
  rw [stepSize,depth,pow_succ,pow_add,inv_mul_le_iff₀ (by positivity)]
  rw [mul_comm _ (_⁻¹),← mul_assoc,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  exact hb.trans (le_mul_of_one_le_right (by positivity) (by linarith))

theorem tail_error {x : ℝ} (hx : x ≤ Real.exp (K*L)) (A : ℝ) :
    x * cutoff (horizon L A K) ≤ Real.exp (-(A+1)*L) := by
  unfold cutoff horizon
  refine (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem count (p m r : ℕ) (A C : ℝ) (hL : 4 ≤ L) {j : ℕ} (hj : j ≤ 4) :
    j * meshSize L p m r A C ≤ L^(depth p m r A C + 3) := by
  rw [meshSize, mul_comm j,pow_succ _ (_+2)]
  exact Nat.mul_le_mul_left _ (hj.trans hL)

end FourierSchur.QuerySegments

end
end
