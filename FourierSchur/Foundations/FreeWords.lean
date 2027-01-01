import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.RepresentationTheory.YoungClassification
import FourierSchur.Fourier.CosetCircuits
import FourierSchur.Discretization.GridGroverInput
import FourierSchur.CircuitPrimitives.ElementarySeries
import FourierSchur.HarmonicAnalysis.HaarDesign
import FourierSchur.Foundations.CircuitModel
import Mathlib.Analysis.CStarAlgebra.Matrix

-- Free Words Homogeneous
section

/-!
# Appendix G. Homogeneous representatives of the actual pulse expansions

The derivative argument keeps central amplitude coefficients separate.
Every actual pulse series is homogeneous in word length at each order.
Summing its coefficients up to L therefore realizes the same element
of A_L and the same weighted norm as the amplitude jet.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

open Finset PowerSeries Pulse DuhamelDynkin DuhamelSeries DuhamelPower

variable {ι : Type*} {L : ℕ} {ρ : ℝ}

def Homogeneous (u : Series ι) : Prop := ∀ n, DuhamelDynkin.Pure n (coeff n u)

theorem Homogeneous.mul {u v : Series ι} (hu : Homogeneous u) (hv : Homogeneous v) :
    Homogeneous (u*v) := by
  intro n
  rw [coeff_mul]
  apply DuhamelDynkin.Pure.sum
  intro p hp
  rw [← mem_antidiagonal.mp hp]
  exact (hu p.1).mul (hv p.2)

theorem homogeneous_one : Homogeneous (1 : Series ι) := by
  intro n
  rw [coeff_one]
  split
  · subst n
    rw [MonoidAlgebra.one_def]
    exact DuhamelDynkin.Pure.single _ _ rfl
  · simp [DuhamelDynkin.Pure]

theorem homogeneous_pulse (i : ι) (b : ℝ) : Homogeneous (pulseSeries i b) := by
  intro n
  rw [pulseSeries, coeff_mk]
  apply DuhamelDynkin.Pure.smul
  induction n with
  | zero =>
    rw [pow_zero, MonoidAlgebra.one_def]
    exact DuhamelDynkin.Pure.single _ _ rfl
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul (DuhamelDynkin.Pure.single _ _ rfl)

theorem homogeneous_series (v : Word ι) : Homogeneous (series v) := by
  induction v with
  | nil => exact homogeneous_one
  | cons p v ih =>
    obtain ⟨i,b⟩ := p
    rw [series]
    exact ih.mul (homogeneous_pulse _ _)

def representative (L : ℕ) (u : Series ι) : Poly ι :=
  ∑ i ∈ range (L+1), coeff i u

theorem Homogeneous.representative_eq {u : Series ι} (hu : Homogeneous u) :
    project L (representative L u) = cut L u := by
  change cut L (grade (representative L u)) = _
  rw [cut_eq]
  intro i hi
  apply MonoidAlgebra.coeff_injective
  ext w
  rw [coeff_grade, representative, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hw (n : ℕ) (hn : w.length ≠ n) : (coeff n u).coeff w = 0 := by
    exact Finsupp.notMem_support_iff.mp (fun h => hn (hu n w h))
  split
  · rename_i he
    exact sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le hi))
      (fun j _ hj => hw j (by omega))
  · exact (hw i (Ne.symm (by assumption))).symm

theorem series_wordNorm (v : Word ι) :
    wordNorm L ρ (representative L (series v)) = weight L ρ (series v) := by
  rw [← project_mass, (homogeneous_series v).representative_eq, jetMass_cut]

theorem series_difference (v : Word ι) {u : Series ι} (hu : Homogeneous u) :
    wordNorm L ρ (representative L (series v) - representative L u) =
      weight L ρ (series v-u) := by
  rw [← project_mass, map_sub, hu.representative_eq, (homogeneous_series v).representative_eq,
    ← map_sub, jetMass_cut]

end FourierSchur.FreeWords

end
end

-- Free Words Grid
section

/-!
# Appendix G. Signed grid extrapolation in the truncated algebra

The hypotheses for the endpoints are uniform aggregate coefficient bounds
by central and word degree. A separate error controls the values from the
actual grid at each of the sample points. The conclusion separates the
Cauchy tail from the propagated grid errors. It needs no analytic continuation
or bound on inverse series beyond the initial coefficient estimate.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

open Finset PowerSeries Pulse

variable {ι : Type*} {L N : ℕ} {ρ δ M : ℝ}

def sampled (L : ℕ) (z : ℂ) (i : ℕ) : ℂ := z * node L (i+1)

theorem sampled_norm {z : ℂ} (hz : ‖z‖ ≤ ρ) (i : ℕ) :
    ‖sampled L z i‖ ≤ ρ := by
  rw [sampled, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (node_norm _ _)).trans hz

theorem sampled_scale (z : ℝ) (i : ℕ) : sampled L z i = (scale L (i+1) z : ℂ) := by
  rw [sampled, scale_node, Nat.cast_add, Nat.cast_one]

/-- Signed endpoint quotient sampled on the sine-squared grid of G.1.
Indices start at zero, so i denotes the (i+1)st node. -/
def signedGrid (G Gi : ℕ → Jet ι L) : Jet ι L :=
  ordered (fun i => if (i+1)%2 = 0 then Gi i else G i) (2*L-1)

/-- The two error terms in the proof of Theorem G.1 with explicit constants. -/
def extrapolationError (L : ℕ) (ρ : ℝ) (z : ℂ) (δ : ℝ) : ℝ :=
  (‖z‖ / ρ)^L * (3^(2*L-1)+3) + ((2*L-1 : ℕ) : ℝ) * 6^(2*L-1) * (18*δ)

theorem grid_extrapolation (hL : 0 < L) (hρ : 0 < ρ) {z : ℂ} (hz : ‖z‖ ≤ ρ)
    (hM : 0 ≤ M) (hs : ρ*M ≤ 1/8) {a b : PowerSeries (Jet ι L)}
    (h₁ : Bounded N a) (h₀ : Bounded N b)
    (hA : ∀ j ≤ N, Majorized M j (coeff j (1-a)))
    (hB : ∀ j ≤ N, Majorized M j (coeff j (1-b)))
    (G Gi : ℕ → Jet ι L) (hGi : ∀ i < 2*L-1, G i * Gi i = 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/6)
    (hG : ∀ i < 2*L-1, jetMass ρ (G i -
      eval (N+L*N) (sampled L z i) (a*geometric L b)) ≤ δ) :
    jetMass ρ (signedGrid G Gi - constantCoeff (a*geometric L b)) ≤
      extrapolationError L ρ z δ := by
  let _ := jetNormedRing ι L hρ
  let _ := jetNormOne ι L hρ
  let _ := jetNormedAlgebra ι L hρ
  obtain ⟨ha,hA'⟩ := endpoint_majorant hM hρ.le hρ.le hs (by linarith) h₁ hA
  obtain ⟨hb,hB'⟩ := endpoint_majorant hM hρ.le hρ.le hs (by linarith) h₀ hB
  let q := ratioUnit a b ha hb
  let D := N+L*N
  let u := constantUnit q
  let Q := fun i => eval D (sampled L z i) (q : PowerSeries (Jet ι L))
  let Qi := fun i => eval D (sampled L z i) (invOfUnit (q : PowerSeries (Jet ι L)) u)
  have h₁' : ‖signedGrid G Gi - signedGrid Q Qi‖ ≤
      ((2*L-1 : ℕ) : ℝ) * 6^(2*L-1) * (18*δ) := by
    apply signed_ordered_error Q Qi G Gi _ hδ hδ'
    intro i hi
    obtain ⟨he,_,hq,hi'⟩ := endpoint_values hρ hρ (sampled_norm (L := L) hz i)
      ha hb h₁ h₀ hA' hB'
    exact ⟨he,hGi i hi,hq,hi',hG i hi⟩
  have h₂' : ‖signedGrid Q Qi - constantCoeff (a*geometric L b)‖ ≤
      (‖z‖ / ρ)^L * (3^(2*L-1)+3) := by
    have he : signedGrid Q Qi = ordered (fun j => eval D (z * node L (j+1))
        (if (j+1)%2 = 0 then invOfUnit (q : PowerSeries (Jet ι L)) u else ↑q)) (2*L-1) := by
      unfold signedGrid
      congr 1
      funext i
      split <;> rfl
    rw [he]
    exact endpoint_extrapolate hL hρ hρ hz ha hb h₁ h₀ hA' hB'
  unfold extrapolationError
  rw [add_comm]
  have ht := (norm_add_le _ _).trans (add_le_add h₁' h₂')
  rw [sub_add_sub_cancel] at ht
  exact ht

end FourierSchur.FreeWords

end
end

-- Grid Endpoint Polynomial
section

/-! # G.3. A common polynomial at an endpoint of the grid

First evaluate the profile and the Fourier character of each atom.
Collect the coefficients separately at each word length. The largest
degree over the retained lengths is a common truncation index.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridSymbol
open FreeWords Finset PowerSeries
variable {ι : Type*} {N n L : ℕ} {B C r M t : ℝ} {flat : Prop} {f : Field ι}

theorem unit_phase (m : ℤ) (θ : ℝ) : ‖phase m θ‖ = 1 := by
  simp [phase,Complex.norm_exp,Complex.mul_re]

theorem Expansion.coefficients (h : Expansion N B r n flat C f)
    (hr : 0 < r) (ht : t ≤ 1) (θ : ℝ) :
    ∃ (d : ℕ) (a : ℕ → Poly ι), (∀ j, mass (a j)*r^j ≤ C) ∧
      ∀ k ≥ d, ∀ w : ℂ, ∑ j ∈ range (k+1), w^j • a j = f t θ w := by
  induction h with
  | zero =>
    refine ⟨0,0,?_,?_⟩
    · simp [mass_zero]
    · simp
  | @one b m i u D hu hm hb =>
    refine ⟨i,fun j => if j = i then (phase m θ * b t) • u else 0,?_,?_⟩
    · intro j
      have hD := hb.nonneg
      by_cases hji : j = i
      · subst j
        simp only [if_true,mass_smul,norm_mul,unit_phase,one_mul]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_right (norm_nonneg _) hu).trans (hb.norm t ht)) (by positivity)
      · simp only [if_neg hji,mass_zero,zero_mul]
        positivity
    · intro k hk w
      rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))]
      · simp only [if_true,smul_smul,atom,mul_assoc]
      · intro j _ hj
        simp only [if_neg hj,smul_zero]
  | @add D E f g hf hg ih ig =>
    obtain ⟨d,a,ha,ea⟩ := ih
    obtain ⟨e,b,hb,eb⟩ := ig
    refine ⟨max d e,fun j => a j + b j,?_,?_⟩
    · intro j
      refine (mul_le_mul_of_nonneg_right (mass_add _ _) (pow_nonneg hr.le j)).trans ?_
      rw [add_mul]
      exact add_le_add (ha j) (hb j)
    · intro k hk w
      simp only [smul_add,sum_add_distrib,ea k (le_trans (le_max_left _ _) hk) w,
        eb k (le_trans (le_max_right _ _) hk) w,Pi.add_apply]
  | weaken hf he ih =>
    obtain ⟨d,a,ha,ea⟩ := ih
    exact ⟨d,a,fun j => (ha j).trans he,ea⟩

theorem unweight (hr : 0 < r) (hrM : 1 ≤ r*M) (j n : ℕ) {u : Poly ι}
    (h : mass u*r^j ≤ M^n) : mass u ≤ M^(j+n) := by
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ r*M) hr
  apply le_of_mul_le_mul_right _ (pow_pos hr j)
  calc
    _ ≤ M^n := h
    _ ≤ M^n * (r*M)^j := le_mul_of_one_le_right (pow_nonneg hM n) (one_le_pow₀ hrM)
    _ = M^(j+n) * r^j := by rw [mul_pow,pow_add]; ring

theorem endpoint {E : ℕ → Field ι} (hr : 0 < r) (hrM : 1 ≤ r*M) (h0 : E 0 = 1)
    (h : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (E n))
    (ht : t ≤ 1) (θ : ℝ) :
    ∃ (N : ℕ) (a : PowerSeries (Jet ι L)), Bounded N a ∧
      (∀ j ≤ N, Majorized M j (coeff j (1-a))) ∧
      ∀ w : ℂ, FreeWords.eval N w a = cut L (PowerSeries.mk fun n => E n t θ w) := by
  have blocks (n : ℕ) :
      ∃ (d : ℕ) (a : ℕ → Poly ι), 0 < n → n ≤ L →
        (∀ j, mass (a j)*r^j ≤ M^n) ∧
        ∀ k ≥ d, ∀ w : ℂ, ∑ j ∈ range (k+1), w^j • a j = E n t θ w := by
    by_cases hh : 0 < n ∧ n ≤ L
    · obtain ⟨d,a,ha⟩ := (h n hh.1 hh.2).coefficients hr ht θ
      exact ⟨d,a,fun _ _ => ha⟩
    exact ⟨0,0,fun hn hl => (hh ⟨hn,hl⟩).elim⟩
  choose d a ha using blocks
  let N := (range (L+1)).sup d
  let D : ℕ → Series ι := fun j => PowerSeries.mk fun n => if n = 0 then 0 else a n j
  let F : PowerSeries (Jet ι L) := PowerSeries.mk fun j => if j ≤ N then cut L (D j) else 0
  have hc (j : ℕ) (hj : j ≤ N) : coeff j F = cut L (D j) := by
    unfold F
    rw [coeff_mk,if_pos hj]
  refine ⟨N,1+F,?_,?_,?_⟩
  · intro j hj
    rw [map_add,bounded_one j hj]
    unfold F
    rw [coeff_mk,if_neg (not_le.mpr hj),zero_add]
  · intro j hj
    rw [show (1:PowerSeries (Jet ι L)) - (1+F) = -F by abel,map_neg,hc j hj]
    refine ⟨-D j,map_neg _ _,?_,?_⟩
    · simp [D]
    intro n hn hl
    rw [map_neg,mass_neg]
    unfold D
    rw [coeff_mk,if_neg hn.ne']
    exact unweight hr hrM j n ((ha n hn hl).1 j)
  · intro w
    have he : FreeWords.eval N w F = cut L (∑ j ∈ range (N+1), w^j • D j) := by
      rw [FreeWords.eval,map_sum]
      apply sum_congr rfl
      intro j hj
      rw [hc j (by simpa using hj),map_smul]
    have he' : FreeWords.eval N w (1+F) = 1 + FreeWords.eval N w F := by
      conv_rhs => lhs; rw [← FreeWords.eval_one (N:=N) w]
      simp only [FreeWords.eval,map_add,smul_add,sum_add_distrib]
    rw [he',he,← map_one (cut L),← map_add,cut_eq]
    intro n hn
    rw [map_add,coeff_one,map_sum,coeff_mk]
    by_cases hn0 : n = 0
    · subst n
      simp [D,h0]
    have hd : d n ≤ N := le_sup (f:=d) (mem_range.mpr (by omega))
    simp only [if_neg hn0,zero_add,coeff_smul,D,coeff_mk]
    exact (ha n (by omega) hn).2 N hd w

end FourierSchur.GridSymbol

end
end

-- Grid Cutoff Global
section

/-! # G.1. Derivative bounds for globally smooth representatives

Only the interval from −1 to 1 enters the estimates. The restriction of the
extension to [0,1] agrees with the original function and all its one-sided jets.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridCutoff
open Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : ℝ → E} {L p : ℕ} {P t : ℝ}

def globalExt (L : ℕ) (P : ℝ) (f : ℝ → E) := GridSeed.globalRep (4*L) (extend L P f)

theorem global_eq (L : ℕ) (P : ℝ) (f : ℝ → E) : EqOn (globalExt L P f) f (Icc 0 1) := by
  intro t ht
  exact (GridSeed.global_eq (4*L) _ (show t ∈ Icc (-1:ℝ) 1 from
    ⟨(by norm_num : (-1:ℝ) ≤ 0).trans ht.1,ht.2⟩)).trans (extend_eq L P f ht.1)

theorem global_smooth (hP : 0 < P) (hf : ContDiffOn ℝ (4*L:ℕ) f (Icc 0 1)) :
    ContDiff ℝ (4*L:ℕ) (globalExt L P f) :=
  GridSeed.global_smooth (extend_smooth hP hf)

theorem global_derivative (hp : p ≤ 4*L) (hP : 0 < P) (ht : t ∈ Icc 0 1)
    (hf : ContDiffOn ℝ (4*L:ℕ) f (Icc 0 1)) :
    iteratedDeriv p (globalExt L P f) t = iteratedDerivWithin p f (Icc 0 1) t := by
  have hd : ContDiff ℝ p (globalExt L P f) := (global_smooth hP hf).of_le (by exact_mod_cast hp)
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) hd.contDiffAt ht]
  exact iteratedDerivWithin_congr (global_eq L P f) ht

theorem global_bound (hL : 4 ≤ L) (hp : p ≤ 4*L) (hP : 0 < P) (ht : t ∈ Icc (-1) 1)
    (hf : ContDiffOn ℝ (4*L:ℕ) f (Icc 0 1))
    (hb : ∀ j ≤ 4*L, ∀ x ∈ Icc (0:ℝ) 1, ‖iteratedDerivWithin j f (Icc 0 1) x‖ ≤ P^(j+1)) :
    ‖iteratedDeriv p (globalExt L P f) t‖ ≤ (P*(L:ℝ)^8)^(p+1) := by
  rw [globalExt, GridSeed.global_derivative (extend_smooth hP hf) hp ht]
  exact extended_power hL hp hP ht hf hb

end FourierSchur.GridCutoff

end
end

-- Grid Scalar
section

/-!
# Taylor solution by inversion of one-step averaging

The forward mean is solved by the truncated Fourier primitive.
Repeated differentiation of the normalized remainder functional
implements χ(hD) and simultaneously bounds the final error.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.GridSymbol

open GridPrimitive FreeWords Finset

variable {ι : Type*} {B C ν r : ℝ} {L n j k d : ℕ} {m : ℤ} {f : ℝ → ℂ}
  {u : Poly ι}

theorem Expansion.sum {α : Type*} {N : ℕ} (s : Finset α) (F : α → Field ι) (D : α → ℝ)
    (h : ∀ i ∈ s, Expansion N B r n True (D i) (F i)) :
    Expansion N B r n True (∑ i ∈ s, D i) (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Params.small' (h : Params L k ν B r) (j : ℕ) :
    24 * (↑(4*L-2*j:ℕ)*B)^2 * r ≤ 1 := by
  have hr := h.radius
  have hb := h.base
  have hb' : 0 ≤ B := by linarith
  refine le_trans ?_ h.small
  gcongr <;> norm_num

theorem primitive_expansion (h : Params L k ν B r) (hd : j+d ≤ 2*L)
    (hf : Profile (4*L-2*j) B True C f) (hm : m.natAbs ≤ n) (hu : mass u ≤ 1) :
    Expansion (4*L) B r n True (24*(C*r^j))
      (fun t θ w => (w^j * (phase m θ * partialSum ν m d f w t)) • u) := by
  let T := 12 * (↑(4*L-2*j:ℕ)*B)^2 * r
  let F := fun i => atom (GridPrimitive.J ν m i f) m (j+i) u
  let D := fun i : ℕ => 12*(C*r^j)*T^i
  have hc := hf.nonneg
  have hr := h.radius
  have he : (fun t θ w => (w^j * (phase m θ * partialSum ν m d f w t)) • u) =
      ∑ i ∈ range d, F i := by
    funext t θ w
    simp only [partialSum,mul_sum,sum_smul,Finset.sum_apply,F,atom,pow_add]
    exact sum_congr rfl fun i _ => by congr 1; ring
  rw [he]
  refine (Expansion.sum _ F D ?_).weaken ?_
  · intro i hi
    have hi' := mem_range.mp hi
    have hp := hf.J h.base h.freq m i (by omega)
    rw [show 4*L-2*j-2*i = 4*L-2*(j+i) by omega] at hp
    refine (Expansion.one hu hm hp).weaken ?_
    exact le_of_eq (by unfold D T; rw [pow_succ,pow_add,pow_mul]; simp only [mul_pow]; ring)
  · unfold D
    rw [← Finset.mul_sum]
    have hT : T ≤ 1/2 := by unfold T; linarith [h.small' j]
    exact (mul_le_mul_of_nonneg_left (half_geometric _ (by unfold T; positivity) hT d)
      (by positivity)).trans_eq (by ring)

theorem solve_mean (h : Params L k ν B r) (hj : j < 2*L)
    (hf : Profile (4*L-2*j) B True C f) (hm : m.natAbs ≤ n) (hu : mass u ≤ 1) :
    ScalarSolve L k n ν B r (24*(C*r^j)) (C*r^j) u (observe Probe.mean ν k m j f) := by
  let d := 2*L-j
  have hd : 0 < d := by unfold d; omega
  have hd' : j+d = 2*L := by unfold d; omega
  have hc := hf.nonneg
  have hr := h.radius
  have hsm := hf.smooth.continuous
  refine ⟨fun t θ w => w^j * (phase m θ * partialSum ν m d f w t),
    primitive_expansion h hd'.le hf hm hu, ?_, ?_⟩
  · intro t
    rw [observe_mean hsm]
    simpa only [Complex.ofReal_zero,zero_pow h.pos.ne',mul_zero,zero_mul,add_zero,
      intervalIntegral.integral_const, sub_zero,one_smul,phase]
      using (partial_along h.freq m hd f hsm t).const_mul ((0:ℂ)^j)
  intro t θ w hw hw' ht
  have hx := mean h.freq h.base hd (by omega) hf m t θ (w^k) hw.le
    (by positivity) (pow_le_one₀ hw.le (hw'.trans h.le_one)) ht
  rw [observe_mean hsm,mul_left_comm _ ((w:ℂ)^j),← mul_sub,← mul_sub,
    norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hw.le]
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  let q := 24 * (↑(4*L-2*j:ℕ)*B)^2
  have hq : q*r ≤ 1 := h.small' j
  calc
    _ = C*r^j*(w/r)^(2*L)*(q*r)^d := by
      rw [← hd',pow_add,mul_pow,div_pow,div_pow]
      unfold q
      field_simp
      simp only [mul_pow]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by unfold q; positivity) hq)

theorem Params.charge (h : Params L k ν B r) (hc : 0 ≤ C) (j : ℕ) :
    16*(2*(↑(4*L:ℕ)*B)*C*r^(j+k) + (↑(4*L:ℕ)*B)*C*r^(j+k+1)) ≤ C*r^j := by
  let W := ↑(4*L:ℕ)*B
  have hw : 1 ≤ W := h.W
  have hw' : 0 ≤ W := by linarith
  have hr := h.radius
  have hk : r^k ≤ r := pow_le_of_le_one hr.le h.le_one h.pos.ne'
  have hk' : r^k*r ≤ r := (mul_le_of_le_one_right (by positivity) h.le_one).trans hk
  have hs : 16*(2*W*r^k+W*(r^k*r)) ≤ 1 := by
    calc
      _ ≤ 16*(2*W*r+W*r) := by gcongr
      _ ≤ 64 * W^2 * r := by
        rw [show 16*(2*W*r+W*r) = 48*W*r by ring]
        exact mul_le_mul_of_nonneg_right (by nlinarith) hr.le
      _ ≤ _ := h.small
  rw [pow_succ,pow_add]
  calc
    _ = 16*(2*W*r^k+W*(r^k*r))*(C*r^j) := by unfold W; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hs

theorem solve_observation {j : ℕ} {C : ℝ} {f : ℝ → ℂ} (h : Params L k ν B r) (hn : n ≤ L)
    (hm : m.natAbs ≤ n) (hu : mass u ≤ 1) (P : Probe)
    (hf : Profile (4*L-2*j) B True C f) :
    ScalarSolve L k n ν B r (48*(C*r^j)) (4*(C*r^j)) u (observe P ν k m j f) := by
  by_cases hj : 2*L ≤ j
  · exact solve_high h P hj hf _ _ _
  have hk := h.pos
  have hb : 0 ≤ B := zero_le_one.trans h.base
  have hp := hf.direction h.base (show 4*L-2*(j+k)+1 ≤ 4*L-2*j by omega)
    (Nat.sub_le _ _) h.freq (hm.trans hn)
  have hq := hf.differentiate hb (show 4*L-2*(j+k+1)+1 ≤ 4*L-2*j by omega)
    (Nat.sub_le _ _)
  have hs := solve_observation (j := j+k) h hn hm hu P.nextProbe hp
  have ht := solve_observation (j := j+k+1) h hn hm hu P.nextProbe hq
  have hu' := (solve_mean h (lt_of_not_ge hj) hf hm hu).smul P.c
  have hv := (hs.add ht).smul (2:ℂ)
  rw [Complex.norm_ofNat] at hv
  rw [observe_eq P (hf.smooth.of_le (by
    exact_mod_cast (show 1 ≤ 4*L-2*j by omega)))]
  have hc := hf.nonneg
  have hr := h.radius
  have hcharge := h.charge hc j
  have hp' := mul_le_of_le_one_left (by positivity : 0 ≤ 24*(C*r^j)) P.c_norm
  have hq' := mul_le_of_le_one_left (by positivity : 0 ≤ C*r^j) P.c_norm
  have hc' : 0 ≤ C*r^j := by positivity
  exact (hu'.add hv).weaken (by linarith only [hcharge,hp',hc'])
    (by linarith only [hcharge,hq',hc'])
termination_by 2*L-j
decreasing_by all_goals omega

end FourierSchur.GridSymbol

end
end

-- Shear Cells
section

/-! # Appendix E.3, modular cells in many complex coordinates -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.ShearCells

open MeasureTheory Finset Grid ShearDisplacement ShearTranslation CellPermutation
open scoped Real

variable {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]

abbrev Code (N : ℕ) (I : Type*) := I → ZMod N × ZMod N
abbrev Delta (I : Type*) := I → ℤ × ℤ

def boxC (k : Code N I) : Set (I → ℂ) := Set.univ.pi fun i => {z | inCell (k i) z}

def tile (k : Code N I × Code N I) : Set (Pair I) := boxC k.1 ×ˢ boxC k.2

omit [Fintype I] [DecidableEq I] [NeZero N] in
theorem mem_box {k : Code N I} {z : I → ℂ} : z ∈ boxC k ↔ ∀ i, inCell (k i) (z i) := by
  simp [boxC, Set.mem_pi]

omit [DecidableEq I] [NeZero N] in
theorem measurable_box (k : Code N I) : MeasurableSet (boxC k) := by
  refine (measurableSet_pi (Set.to_countable _)).mpr (Or.inl fun i _ => ?_)
  exact (measurableSet_Ioc.preimage Complex.measurable_re).inter
    (measurableSet_Ioc.preimage Complex.measurable_im)

omit [NeZero N] in
theorem volume_coordinate (k : ZMod N × ZMod N) :
    volume {z | inCell k z} = ENNReal.ofReal (spacing N) ^ 2 := by
  let Y := cell (spacing N) (signed k.1) ×ˢ cell (spacing N) (signed k.2)
  change volume (Complex.measurableEquivRealProd ⁻¹' Y) = _
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
    (show MeasurableSet Y from measurableSet_Ioc.prod measurableSet_Ioc).nullMeasurableSet]
  unfold Y cell
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
    add_sub_cancel_left, add_sub_cancel_left, sq]

omit [DecidableEq I] [NeZero N] in
theorem volume_box (k : Code N I) :
    volume (boxC k) = (ENNReal.ofReal (spacing N) ^ 2) ^ Fintype.card I := by
  unfold boxC
  rw [volume_pi_pi]
  simp only [volume_coordinate, prod_const, card_univ]

omit [DecidableEq I] [NeZero N] in
theorem tile_finite (k : Code N I × Code N I) : volume (tile k) ≠ ⊤ := by
  rw [tile, Measure.volume_eq_prod, Measure.prod_prod, volume_box, volume_box]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    (ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))

omit [DecidableEq I] in
theorem tile_volume (k : Code N I × Code N I) :
    volume.real (tile k) = ((spacing N ^ 2) ^ Fintype.card I) ^ 2 := by
  rw [Measure.real, tile, Measure.volume_eq_prod, Measure.prod_prod, volume_box, volume_box,
    ← sq]
  simp [ENNReal.toReal_ofReal (spacing_pos N).le]

omit [Fintype I] [DecidableEq I] in
theorem box_unique {k l : Code N I} {z : I → ℂ} (hk : z ∈ boxC k) (hl : z ∈ boxC l) : k = l := by
  have h {i j : ZMod N} {x : ℝ} (hi : x ∈ cell (spacing N) (signed i))
      (hj : x ∈ cell (spacing N) (signed j)) : i = j := by
    have he : signed i = signed j := by
      by_contra hne
      exact Set.disjoint_left.mp (cells_disjoint (spacing_pos N) hne) hi hj
    simpa only [signed_cast] using congrArg (fun t : ℤ => (t : ZMod N)) he
  funext i
  have hx := mem_box.mp hk i
  have hy := mem_box.mp hl i
  exact Prod.ext (h hx.1 hy.1) (h hx.2 hy.2)

omit [Fintype I] [DecidableEq I] in
theorem tile_disjoint :
    Pairwise (Function.onFun Disjoint (tile (I := I) (N := N))) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun p hp hq => hij ?_
  exact Prod.ext (box_unique hp.1 hq.1) (box_unique hp.2 hq.2)

def encodeDelta (N : ℕ) (d : Delta I) : Code N I :=
  fun i => ((d i).1, (d i).2)

def liftDelta (h : ℝ) (d : Delta I) : I → ℂ :=
  fun i => Complex.mk ((d i).1 * h) ((d i).2 * h)

def Good (k : Code N I) (d : Delta I) : Prop :=
  ∀ i, signed (k i).1 = signed ((k i).1 + ((d i).1 : ZMod N)) - (d i).1 ∧
    signed (k i).2 = signed ((k i).2 + ((d i).2 : ZMod N)) - (d i).2

theorem translate_cell (h : ℝ) (k d : ℤ) (x : ℝ) :
    x + d * h ∈ cell h (k + d) ↔ x ∈ cell h k := by
  simp only [cell, Set.mem_Ioc, Int.cast_add]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

omit [Fintype I] [DecidableEq I] [NeZero N] in
theorem good_shift {k : Code N I} {d : Delta I} (hg : Good k d) (z : I → ℂ) :
    z + liftDelta (spacing N) d ∈ boxC (k + encodeDelta N d) ↔ z ∈ boxC k := by
  rw [mem_box, mem_box]
  refine forall_congr' fun i => ?_
  have hx := (eq_sub_iff_add_eq.mp (hg i).1).symm
  have hy := (eq_sub_iff_add_eq.mp (hg i).2).symm
  change (inCell ((k i).1 + ((d i).1 : ZMod N), (k i).2 + ((d i).2 : ZMod N))
    (z i + Complex.mk ((d i).1 * spacing N) ((d i).2 * spacing N))) ↔ _
  simp only [inCell, Complex.add_re, Complex.add_im, hx, hy, translate_cell]

def size (z : I → ℂ) : ℝ := ∑ i, ‖z i‖ ^ 2

omit [DecidableEq I] in
theorem size_nonneg (z : I → ℂ) : 0 ≤ size z := by unfold size; positivity

omit [DecidableEq I] in
theorem size_sub (z w : I → ℂ) :
    size (z - w) ≤ 2 * (size z + size w) := by
  have h := sum_le_sum (s := univ) fun i _ => square_difference (z i) (w i)
  rw [← mul_sum, sum_add_distrib] at h
  exact h

theorem tail_coordinate (hN : 4 ≤ N) (k : ℤ) (hk : (N:ℝ) / 2 ≤ |(k:ℝ)|)
    {x : ℝ} (hx : x ∈ cell (spacing N) k) : 1 ≤ spacing N * |x| := by
  have hh := spacing_pos N
  have hs : spacing N ^ 2 * N = 2 * π := by
    rw [spacing, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hk' : |(k:ℝ)| * spacing N ≤ |x| + spacing N := by
    rw [← abs_of_pos hh, ← abs_mul]
    rw [abs_le]
    rcases hx with ⟨ha,hb⟩
    constructor <;> linarith [le_abs_self x, neg_le_abs x, le_abs_self (spacing N)]
  have he := (mul_le_mul_of_nonneg_right hk hh.le).trans hk'
  nlinarith [Real.two_le_pi, mul_le_mul_of_nonneg_right hn (sq_nonneg (spacing N)),
    mul_le_mul_of_nonneg_left he hh.le]

theorem pair_outside (hn : 4 ≤ N) (he : Even N)
    (k : ZMod N) (d : ℤ) {x y : ℝ}
    (hx : x ∈ cell (spacing N) (signed k))
    (hy : y ∈ cell (spacing N) (signed (k + (d:ZMod N))))
    (hb : signed k ≠ signed (k + (d:ZMod N)) - d) :
    1 ≤ spacing N * |x + d * spacing N| ∧ 1 ≤ spacing N * |y - d * spacing N| := by
  obtain ⟨h₁,h₂⟩ := wrap_positions he k d hb
  refine ⟨tail_coordinate hn _ h₁ ((translate_cell _ _ _ _).mpr hx), tail_coordinate hn _ h₂ ?_⟩
  rw [← translate_cell _ _ d, sub_add_cancel, sub_add_cancel]
  exact hy

omit [DecidableEq I] in
theorem bad_outside (hn : 4 ≤ N) (he : Even N) {k : Code N I} {d : Delta I}
    (hb : ¬Good k d) {z w : I → ℂ} (hz : z ∈ boxC k)
    (hw : w ∈ boxC (k + encodeDelta N d)) :
    1 ≤ spacing N ^ 2 * size (z + liftDelta (spacing N) d) ∧
    1 ≤ spacing N ^ 2 * size (w - liftDelta (spacing N) d) := by
  unfold Good at hb
  obtain ⟨i,hi⟩ := not_forall.mp hb
  have hs (y : I → ℂ) (h : 1 ≤ spacing N * ‖y i‖) :
      1 ≤ spacing N ^ 2 * size y := by
    have hsq := pow_le_pow_left₀ zero_le_one h 2
    rw [one_pow, mul_pow] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))
      (sq_nonneg _))
  have hx := mem_box.mp hz i
  have hy := mem_box.mp hw i
  have hh := (spacing_pos N).le
  by_cases hr : signed (k i).1 = signed ((k i).1 + ((d i).1 : ZMod N)) - (d i).1
  · have him := fun h => hi ⟨hr,h⟩
    obtain ⟨hp,hq⟩ := pair_outside hn he (k i).2 (d i).2 hx.2 hy.2 him
    exact ⟨hs _ (hp.trans (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm ((z + liftDelta (spacing N) d) i)) hh)),
      hs _ (hq.trans (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm ((w - liftDelta (spacing N) d) i)) hh))⟩
  · obtain ⟨hp,hq⟩ := pair_outside hn he (k i).1 (d i).1 hx.1 hy.1 hr
    exact ⟨hs _ (hp.trans (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm ((z + liftDelta (spacing N) d) i)) hh)),
      hs _ (hq.trans (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm ((w - liftDelta (spacing N) d) i)) hh))⟩

def moment (δ : ℝ) (p : Pair I) := δ + size p.1 + size p.2

omit [DecidableEq I] in
theorem size_add (z w : I → ℂ) : size (z + w) ≤ 2 * (size z + size w) := by
  have hn : size (-w) = size w := by simp [size]
  simpa only [sub_neg_eq_add, hn] using size_sub z (-w)

omit [DecidableEq I] in
theorem bad_source (hn : 4 ≤ N) (he : Even N) {k : Code N I} {d : Delta I}
    (hb : ¬Good k d) (y : I → ℂ) {δ : ℝ}
    (hd : size (liftDelta (spacing N) d) ≤ 2 * (δ + size y))
    {z w : I → ℂ} (hz : z ∈ boxC k) (hw : w ∈ boxC (k + encodeDelta N d)) :
    1 ≤ 4 * spacing N ^ 2 * moment δ (y,z) ∧
    1 ≤ 4 * spacing N ^ 2 * moment δ (y,w) := by
  have h := bad_outside hn he hb hz hw
  have hm (x : I → ℂ) :
      2 * (size x + size (liftDelta (spacing N) d)) ≤ 4 * moment δ (y,x) := by
    change _ ≤ 4 * (δ + size y + size x)
    linarith [size_nonneg x]
  rw [mul_comm 4, mul_assoc, mul_assoc]
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_left ((size_add _ _).trans (hm z)) (sq_nonneg _)),
    h.2.trans (mul_le_mul_of_nonneg_left ((size_sub _ _).trans (hm w)) (sq_nonneg _))⟩

omit [Fintype I] [DecidableEq I] in
theorem center_in_box (k : Code N I) : position ∘ k ∈ boxC k := by
  have h (j : ZMod N) : center j ∈ cell (spacing N) (signed j) := by
    rw [cell, center, Set.mem_Ioc]
    constructor <;> linarith [spacing_pos N]
  exact mem_box.mpr fun i => ⟨h _, h _⟩

def realShear (B : (I → ℂ) → I → ℂ) (hB : Measurable B) : Pair I ≃ᵐ Pair I where
  toFun p := (p.1, p.2 + B p.1)
  invFun p := (p.1, p.2 - B p.1)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.add (hB.comp measurable_fst))
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (hB.comp measurable_fst))

omit [DecidableEq I] in
theorem realShear_volume {B : (I → ℂ) → I → ℂ} (hB : Measurable B) :
    MeasurePreserving (realShear B hB) volume volume := by
  exact (MeasurePreserving.id volume).skew_product (g := fun x y => y + B x)
    (measurable_snd.add (hB.comp measurable_fst))
    (ae_of_all _ fun x => (measurePreserving_add_right volume (B x)).map_eq)

def permute (d : Code N I → Delta I) : Equiv.Perm (Code N I × Code N I) :=
  Grid.shear fun k => encodeDelta N (d k)

omit [DecidableEq I] in
theorem cell_dichotomy (hn : 4 ≤ N) (he : Even N)
    (d : Code N I → Delta I) {B : (I → ℂ) → I → ℂ} (hB : Measurable B)
    (ht : ∀ k, ∀ y ∈ boxC k, B y = liftDelta (spacing N) (d k)) {δ : ℝ}
    (hd : ∀ y, size (B y) ≤ 2 * (δ + size y)) (p : Code N I × Code N I) :
    (realShear B hB) ⁻¹' tile (permute d p) = tile p ∨
      ((∀ x ∈ tile p, 1 ≤ 4 * spacing N ^ 2 * moment δ x) ∧
       (∀ x ∈ tile (permute d p), 1 ≤ 4 * spacing N ^ 2 * moment δ x)) := by
  by_cases hg : Good p.2 (d p.1)
  · left
    ext q
    change (q.1 ∈ boxC p.1 ∧ q.2 + B q.1 ∈ boxC (p.2 + encodeDelta N (d p.1))) ↔
      (q.1 ∈ boxC p.1 ∧ q.2 ∈ boxC p.2)
    exact and_congr_right fun h => by rw [ht _ _ h, good_shift hg]
  · right
    have hb (y : I → ℂ) (hy : y ∈ boxC p.1) :
        size (liftDelta (spacing N) (d p.1)) ≤ 2 * (δ + size y) := by
      rw [← ht p.1 y hy]
      exact hd y
    constructor
    · intro q hq
      exact (bad_source hn he hg q.1 (hb _ hq.1) hq.2 (center_in_box _)).1
    · intro q hq
      exact (bad_source hn he hg q.1 (hb _ hq.1) (center_in_box _) hq.2).2

def amplitude (k : Code N I × Code N I) (f : Pair I → ℂ) :=
  sample ((spacing N ^ 2) ^ Fintype.card I) (tile k) f

theorem finite_bound (hn : 4 ≤ N) (he : Even N)
    (d : Code N I → Delta I) {B : (I → ℂ) → I → ℂ} (hB : Measurable B)
    (ht : ∀ k, ∀ y ∈ boxC k, B y = liftDelta (spacing N) (d k)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ y, size (B y) ≤ 2 * (δ + size y))
    {f g : Pair I → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hf' : Integrable (weighted (moment δ) f)) (hg' : Integrable (weighted (moment δ) g)) :
    ∑ p, ‖amplitude (permute d p) f - amplitude p g‖ ^ 2 ≤
    (∫ x, energy (f ∘ realShear B hB - g) x) + 2 * (4 * spacing N ^ 2) *
      ((∫ x, weighted (moment δ) f x) + ∫ x, weighted (moment δ) g x) := by
  have hh := spacing_pos N
  exact permutation_error (tile (N := N) (I := I)) (v := (spacing N ^ 2) ^ Fintype.card I)
    (w := moment δ) (M := 4 * spacing N ^ 2) (by positivity)
    (fun k => (measurable_box k.1).prod (measurable_box k.2)) tile_finite tile_volume tile_disjoint
    (permute d) _ (realShear_volume hB) hf hg
    (fun x => add_nonneg (add_nonneg hδ (size_nonneg _)) (size_nonneg _))
    (by positivity) hf' hg' (cell_dichotomy hn he d hB ht hd)

open scoped Classical in
def extend (d : Code N I → Delta I) (A : (I → ℂ) → I → ℂ) (y : I → ℂ) : I → ℂ :=
  A y + ∑ k, (boxC k).indicator (fun w => liftDelta (spacing N) (d k) - A w) y

theorem extend_cell (d : Code N I → Delta I) (A : (I → ℂ) → I → ℂ)
    (k : Code N I) {y : I → ℂ} (hy : y ∈ boxC k) :
    extend d A y = liftDelta (spacing N) (d k) := by
  rw [extend, sum_eq_single_of_mem k (mem_univ _)]
  · rw [Set.indicator_of_mem hy]
    exact add_sub_cancel _ _
  · intro j _ hj
    exact Set.indicator_of_notMem (fun hm => hj (box_unique hm hy)) _

theorem extend_measurable (d : Code N I → Delta I)
    {A : (I → ℂ) → I → ℂ} (ha : Measurable A) : Measurable (extend d A) := by
  refine ha.add (Finset.measurable_sum _ fun k _ => ?_)
  exact (measurable_const.sub ha).indicator (measurable_box k)

theorem extend_bound (d : Code N I → Delta I) {A : (I → ℂ) → I → ℂ}
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ k, ∀ y ∈ boxC k, size (liftDelta (spacing N) (d k) - A y) ≤ δ)
    (y : I → ℂ) : size (extend d A y - A y) ≤ δ := by
  by_cases hy : ∃ k : Code N I, y ∈ boxC k
  · obtain ⟨k,hk⟩ := hy
    rw [extend_cell d A k hk]
    exact h k y hk
  · push Not at hy
    have he : extend d A y = A y := by
      unfold extend
      rw [sum_eq_zero fun k _ => Set.indicator_of_notMem (hy k) _, add_zero]
    simpa [he, size] using hδ

end FourierSchur.ShearCells

end
end

-- Grid Deficit
section

/-! # Norm deficit for the occupation state on the finite grid, Appendix E.1. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Finset
open scoped Real
namespace FourierSchur.GridDeficit
open FourierSchur.Grid FourierSchur.GridWindow FourierSchur.GridAverages
open FourierSchur.GridVariance FourierSchur.GridGaussian FourierSchur.WaveDerivative

def square (m : ℕ) (h : ℝ) : Set (ℝ × ℝ) :=
  ⋃ ij ∈ (univ : Finset (Fin (2*m) × Fin (2*m))), rectangle m h ij.1 ij.2

theorem square_measurable (m : ℕ) (h : ℝ) : MeasurableSet (square m h) :=
  MeasurableSet.biUnion univ.countable_toSet (fun _ _ => rect_measurable _ _ _ _)

theorem square_exterior (m : ℕ) {h : ℝ} (hh : 0 < h) {p : ℝ × ℝ} (hp : p ∉ square m h) :
    ((m:ℝ) * h)^2 ≤ p.1^2 + p.2^2 := by
  have hc (x : ℝ) (hx : x ∈ box h (Finset.Ico (-(m:ℤ)) (m:ℤ))) :
      ∃ i : Fin (2*m), x ∈ cell h (index m i) := by
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
    rw [Finset.mem_Ico] at hi
    refine ⟨⟨(i+m).toNat, by omega⟩, ?_⟩
    change x ∈ cell h (index m (i+m).toNat)
    rw [show index m (i+m).toNat = i by unfold index; omega]
    exact hx
  have h₁ (x : ℝ) (hx : x ∉ box h (Finset.Ico (-(m:ℤ)) (m:ℤ))) :
      ((m:ℝ) * h)^2 ≤ x^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) (centered_exterior hh m hx) 2
  by_cases hx : p.1 ∈ box h (Finset.Ico (-(m:ℤ)) (m:ℤ))
  · by_cases hy : p.2 ∈ box h (Finset.Ico (-(m:ℤ)) (m:ℤ))
    · obtain ⟨i,hi⟩ := hc _ hx
      obtain ⟨j,hj⟩ := hc _ hy
      exact False.elim (hp (Set.mem_iUnion₂.mpr ⟨(i,j), mem_univ _, hi,hj⟩))
    · exact le_add_of_nonneg_of_le (sq_nonneg _) (h₁ _ hy)
  · exact le_add_of_le_of_nonneg (h₁ _ hx) (sq_nonneg _)

theorem plane_integrable (u : ℕ) : Integrable (fun p => ‖wave u p‖^2) :=
  Integrable.of_integral_ne_zero (by rw [wave_integral]; exact one_ne_zero)

theorem discarded_mass (m u : ℕ) {h : ℝ} (hh : 0 < h) (hπ : (m:ℝ)*h = π/h) :
    (∫ p in (square m h)ᶜ, ‖wave u p‖^2) ≤ h^2 * ((u:ℝ)+1) := by
  let w := fun p : ℝ × ℝ => (p.1^2+p.2^2)*‖wave u p‖^2
  have hi : Integrable w := wave_moment_integrable u
  have h₁ : (∫ p in (square m h)ᶜ, w p) ≤ (u:ℝ)+1 :=
    (setIntegral_le_integral hi (ae_of_all _ (fun p => by unfold w; positivity))).trans_eq
      (wave_moment u)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (sq_nonneg h))
  rw [← integral_const_mul]
  refine setIntegral_mono_on (plane_integrable u).integrableOn (hi.const_mul _).integrableOn
    (square_measurable _ _).compl ?_
  intro p hp
  have h₂ := square_exterior m hh (show p ∉ square m h from hp)
  rw [hπ, div_pow, div_le_iff₀ (by positivity)] at h₂
  have h₃ : 1 ≤ h^2 * (p.1^2+p.2^2) := by nlinarith [Real.two_le_pi]
  unfold w
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) h₃

theorem inside_mass (m u : ℕ) {h : ℝ} (hh : 0 < h) :
    (∫ p in square m h, ‖wave u p‖^2) ≤
      (∑ ij : Fin (2*m) × Fin (2*m), ‖planeSample u m h ij.1 ij.2‖^2) +
      32*h^2 * ((u:ℝ)+1) := by
  obtain ⟨dx, dy, cx, cy, hdx, hdy, ix, iy, hg⟩ := wave_derivative u
  let S := fun ij : Fin (2*m) × Fin (2*m) => rectangle m h ij.1 ij.2
  have hs : ∀ ij, MeasurableSet (S ij) := fun _ => rect_measurable _ _ _ _
  have hd : Pairwise (Function.onFun Disjoint S) := rect_pairwise _ m hh
  have hx := sum_cells hs hd ix (fun _ => sq_nonneg _)
  have hy := sum_cells hs hd iy (fun _ => sq_nonneg _)
  change (∫ p in ⋃ ij ∈ univ, S ij, ‖wave u p‖^2) ≤ _
  rw [integral_biUnion_finset univ (s := S) (fun ij _ => hs ij)
    (fun _ _ _ _ hne => hd hne) (fun _ _ => (plane_integrable u).integrableOn)]
  have hc (ij : Fin (2*m) × Fin (2*m)) :
      (∫ p in S ij, ‖wave u p‖^2) ≤ ‖planeSample u m h ij.1 ij.2‖^2 +
        2*h^2 * ((∫ p in S ij, ‖dx p‖^2) + (∫ p in S ij, ‖dy p‖^2)) := by
    rw [add_comm, ← sub_le_iff_le_add, planeSample]
    unfold S
    rw [← variance_identity hh (wave_cont u) m ij.1 ij.2]
    exact fluctuation hh (wave_cont u) cx cy hdx hdy _ _ _
  refine (sum_le_sum (fun ij _ => hc ij)).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum, sum_add_distrib]
  refine add_le_add le_rfl ?_
  exact (mul_le_mul_of_nonneg_left ((add_le_add hx hy).trans hg)
    (by positivity : 0 ≤ 2*h^2)).trans_eq (by ring)

theorem plane_contraction (N m u : ℕ) {h : ℝ} (hh : 0 < h) :
    (∑ ij : Fin N × Fin N, ‖planeSample u m h ij.1 ij.2‖^2) ≤ 1 := by
  refine le_trans ?_ ((sum_cells (fun _ => rect_measurable _ _ _ _) (rect_pairwise N m hh)
    (plane_integrable u) (fun _ => sq_nonneg _)).trans_eq (wave_integral u))
  apply sum_le_sum
  intro ij _
  have ht := variance_identity hh (wave_cont u) m ij.1 ij.2
  have hn : 0 ≤ ∫ p in rectangle m h ij.1 ij.2, ‖wave u p - rectMean m h ij.1 ij.2 (wave u)‖^2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  exact sub_nonneg.mp (hn.trans_eq ht)

theorem plane_deficit (m u : ℕ) {h : ℝ} (hh : 0 < h) (hπ : (m:ℝ)*h = π/h) :
    |1 - Real.sqrt (∑ ij : Fin (2*m) × Fin (2*m), ‖planeSample u m h ij.1 ij.2‖^2)| ≤
      40*h^2*((u:ℝ)+1) := by
  let s := ∑ ij : Fin (2*m) × Fin (2*m), ‖planeSample u m h ij.1 ij.2‖^2
  have hs : 0 ≤ s := sum_nonneg (fun _ _ => sq_nonneg _)
  have hu : s ≤ 1 := plane_contraction _ _ _ hh
  have h₁ : √s ≤ 1 := by simpa using Real.sqrt_le_sqrt hu
  have h₂ : s ≤ √s := by nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg s]
  have h₃ : 1 ≤ s + 32*h^2*((u:ℝ)+1) + h^2*((u:ℝ)+1) := by
    refine (wave_integral u).symm.le.trans ?_
    rw [← integral_add_compl (square_measurable m h) (plane_integrable u)]
    exact add_le_add (inside_mass m u hh) (discarded_mass m u hh hπ)
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  change 1 - √s ≤ _
  linarith only [h₂,h₃,show 0 ≤ h^2*((u:ℝ)+1) by positivity]

end FourierSchur.GridDeficit

end
end

-- Design Walk Matrix
section

/-! # Lemma 7.3. The balanced tensor representation and its matrix elements -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.DesignWalk
open Haar (Word balanced power)
open scoped InnerProductSpace Matrix.Norms.L2Operator Classical

abbrev Ind (t d : ℕ) := Word t d × Word t d
abbrev Space (t d : ℕ) := EuclideanSpace ℂ (Ind t d)

def matrixEquiv (J : Type) [Fintype J] [DecidableEq J] :
    unitary (Matrix J J ℂ) ≃* (EuclideanSpace ℂ J ≃ₗᵢ[ℂ] EuclideanSpace ℂ J) :=
  let e := Matrix.toEuclideanCLM (n:=J) (𝕜:=ℂ)
  let m : Matrix J J ℂ ≃⋆* (EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ J) :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_mul' := map_mul e
      map_star' := map_star e }
  (Unitary.mapEquiv m).toMulEquiv.trans Unitary.linearIsometryEquiv

variable {t d : ℕ}

def matrix (t : ℕ) (U : Haar.Group d) : Matrix (Ind t d) (Ind t d) ℂ :=
  Matrix.of fun i j => balanced i.1 i.2 j.1 j.2 U

theorem matrix_one (t d : ℕ) : matrix t (1 : Haar.Group d) = 1 := by
  ext i j
  simp only [matrix,Matrix.of_apply,Haar.balanced_eq,Submonoid.coe_one,star_one,Haar.power_one,
    Matrix.one_apply,Prod.ext_iff]
  split_ifs <;> simp_all

theorem matrix_mul (t : ℕ) (U V : Haar.Group d) :
    matrix t (U*V) = matrix t U * matrix t V := by
  ext i j
  simp only [matrix,Matrix.of_apply,Haar.balanced_eq,Submonoid.coe_mul,star_mul,Haar.power_mul,
    Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem matrix_inv (t : ℕ) (U : Haar.Group d) :
    matrix t U⁻¹ = star (matrix t U) := by
  ext i j
  have h : (U⁻¹).val = star U.val := rfl
  simp only [matrix,Matrix.of_apply,balanced,h,Matrix.star_apply,star_prod,star_mul,star_star]
  exact Finset.prod_congr rfl fun _ _ => mul_comm _ _

theorem matrix_unitary (t : ℕ) (U : Haar.Group d) :
    matrix t U ∈ unitary (Matrix (Ind t d) (Ind t d) ℂ) := by
  constructor
  · rw [← matrix_inv,← matrix_mul,inv_mul_cancel,matrix_one]
  · rw [← matrix_inv,← matrix_mul,mul_inv_cancel,matrix_one]

def matrixRep (t d : ℕ) : Haar.Group d →* unitary (Matrix (Ind t d) (Ind t d) ℂ) where
  toFun U := ⟨matrix t U,matrix_unitary _ _⟩
  map_one' := Subtype.ext (matrix_one _ _)
  map_mul' _ _ := Subtype.ext (matrix_mul _ _ _)

def rep (t d : ℕ) : Haar.Group d →* (Space t d ≃ₗᵢ[ℂ] Space t d) :=
  (matrixEquiv (Ind t d)).toMonoidHom.comp (matrixRep t d)

theorem rep_apply (U : Haar.Group d) (x : Space t d) (i : Ind t d) :
    rep t d U x i = ∑ j, balanced i.1 i.2 j.1 j.2 U * x j := rfl

def basis (i : Ind t d) : Space t d := EuclideanSpace.single i 1

theorem norm_basis (i : Ind t d) : ‖basis i‖ = 1 := by
  simp [basis]

theorem coeff (U : Haar.Group d) (i j : Ind t d) :
    ⟪basis i,rep t d U (basis j)⟫_ℂ = balanced i.1 i.2 j.1 j.2 U := by
  rw [basis,EuclideanSpace.inner_single_left,map_one,one_mul,rep_apply]
  simp [basis,PiLp.single_apply]

end FourierSchur.DesignWalk

end
end
