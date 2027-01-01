import FourierSchur.Interactions.TwoGroupLaplacian
import FourierSchur.CircuitPrimitives.ElementarySeries
import FourierSchur.Interactions.PhaseLogCalls
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import FourierSchur.Uniformity.ReversibleEvaluation
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import FourierSchur.Synthesis.DenseLibrary
import FourierSchur.Foundations.ErrorBounds
import FourierSchur.HarmonicAnalysis.PulseGridBoxes
import FourierSchur.HarmonicAnalysis.HermiteState
import FourierSchur.Fourier.BinaryTransform
import FourierSchur.CircuitPrimitives.CFourBlocks

-- Phase Log Bounds
section

/-!
# Local polynomial approximation from an analytic eigenvalue

The local Borel–Carathéodory estimate on the disk shrunk by 5/6
costs a factor 10 in the bound. This leaves a Taylor ratio of 4/5
on the segment. For the final bound we use the real-part Fourier
coefficients to obtain the sharper ratio 2/3 on the original disk.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PhaseLogBounds
open Transport PhaseLog Set Metric
open scoped ComplexConjugate

variable {K M : ℝ} {f L : ℂ → ℂ}

structure Branch (K M : ℝ) (f L : ℂ → ℂ) : Prop where
  zero : L 0 = 0
  diff : DifferentiableOn ℂ L (Ω K)
  value : ∀ z ∈ Ω K, Complex.exp (L z) = f z
  bound : ∀ z ∈ Ω K, |(L z).re| ≤ M
  real : ∀ a ∈ Icc (-1:ℝ) 0, (L a).re = 0

theorem branch (hK : 0 < K) (hf : DifferentiableOn ℂ f (Ω K)) (h0 : f 0 = 1)
    (hu : ∀ a ∈ Icc (-1:ℝ) 0, ‖f a‖ = 1) (hb : ∀ z ∈ Ω K, ‖f z‖ ≤ Real.exp M) :
    ∃ L, Branch K M f L := by
  obtain ⟨L,hz,hd,he⟩ := global_log hK hf h0 hu
  have hn (z : ℂ) (h : z ∈ Ω K) : Real.exp (L z).re = ‖f z‖ := by
    rw [← Complex.norm_exp, he _ h]
  have hle (z : ℂ) (h : z ∈ Ω K) : (L z).re ≤ M :=
    Real.exp_le_exp.mp ((hn _ h).trans_le (hb _ h))
  refine ⟨L,hz,hd,he,?_,?_⟩
  · intro z h
    have hs : (L z).re + (L (conj z)).re = 0 := by
      apply Real.exp_injective
      rw [Real.exp_add, hn z h, hn _ (omega_conj h), Real.exp_zero]
      simpa only [norm_mul, RCLike.norm_conj, norm_one] using
        congrArg norm (reflect hK hf hu z h)
    exact abs_le.mpr ⟨by linarith [hle _ (omega_conj h)],hle _ h⟩
  · intro a ha
    apply Real.exp_injective
    rw [hn _ (omega_real hK ha), hu _ ha,Real.exp_zero]

theorem Branch.derivative (h : Branch K M f L) (hf : DifferentiableOn ℂ f (Ω K))
    (z : ℂ) (hz : z ∈ Ω K) : HasDerivAt L (deriv f z / f z) z := by
  have ho := (omega_open K).mem_nhds hz
  have hd := (h.diff.differentiableAt ho).hasDerivAt
  have hh : HasDerivAt f (Complex.exp (L z) * deriv L z) z := by
    apply hd.cexp.congr_of_eventuallyEq
    exact Filter.eventually_of_mem ho fun w hw => (h.value w hw).symm
  refine hd.congr_deriv ?_
  have hn : f z ≠ 0 := by rw [← h.value z hz]; exact Complex.exp_ne_zero _
  rw [hh.unique (hf.differentiableAt ho).hasDerivAt |>.symm, h.value _ hz]
  exact (eq_div_iff hn).mpr (mul_comm _ _)

def phase (L : ℂ → ℂ) (x : ℝ) : ℝ := (L x).im/2

theorem Branch.phase_zero (h : Branch K M f L) : phase L 0 = 0 := by simp [phase,h.zero]

theorem Branch.phase_continuous (h : Branch K M f L) (hK : 0 < K) :
    ContinuousOn (phase L) (Icc (-1:ℝ) 0) := by
  have hc : ContinuousOn (fun t : ℝ => L t) (Icc (-1:ℝ) 0) :=
    h.diff.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun _ ht => omega_real hK ht)
  exact (Complex.continuous_im.comp_continuousOn hc).div_const 2

theorem Branch.phase_value (h : Branch K M f L) (hK : 0 < K)
    (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 0) : cis (phase L x)^2 = f x := by
  rw [sq,← cis_add, cis, ← h.value _ (omega_real hK hx)]
  congr 1
  apply Complex.ext <;> simp [phase, h.real _ hx]

theorem translated_bound {R : ℝ} (hR : 0 < R) (hM : 0 < M) {c : ℂ}
    (hd : DifferentiableOn ℂ L (ball c R)) (hr : (L c).re = 0)
    (hb : ∀ w ∈ ball c R, |(L w).re| ≤ M) (z : ℂ) (hz : z ∈ ball c (5/6*R)) :
    ‖L z - L c‖ ≤ 10*M := by
  let F := fun w => L (w+c) - L c
  have hmem {w : ℂ} (hw : w ∈ ball 0 R) : w+c ∈ ball c R := by
    simpa [mem_ball,dist_eq_norm] using hw
  have hd' : DifferentiableOn ℂ F (ball 0 R) := by
    refine DifferentiableOn.sub ?_ (differentiableOn_const _)
    exact hd.comp (differentiableOn_id.add_const _) fun _ hw => hmem hw
  have hu : MapsTo F (ball 0 R) {w | w.re ≤ M} := by
    intro w hw
    change (L (w+c) - L c).re ≤ M
    rw [Complex.sub_re,hr,sub_zero]
    exact (abs_le.mp (hb _ (hmem hw))).2
  rw [mem_ball,dist_eq_norm] at hz
  have hlt : ‖z-c‖ < R := by linarith
  have h := Complex.borelCaratheodory_zero hM hd' hu hR (mem_ball_zero_iff.mpr hlt)
    (by simp [F])
  rw [show F (z-c) = L z - L c by simp [F]] at h
  exact h.trans ((div_le_iff₀ (sub_pos.mpr hlt)).mpr (by nlinarith))

theorem Branch.local_approx (h : Branch K M f L) (hM : 0 < M)
    {R c a b : ℝ} (hR : 0 < R) (hc : c ∈ Icc (-1:ℝ) 0)
    (hd : ball (c : ℂ) R ⊆ Ω K) (ha : |a-c| ≤ (2/3)*R) (hb : |b-c| ≤ (2/3)*R)
    (p : ℕ) (hp : 0 < p) : LocalApprox (phase L) p (5*(10*M)*(4/5)^p) a b := by
  let G := fun z => L z - L c
  have he : phase L = (fun x : ℝ => phase L c + (G x).im / 2) := by
    funext x
    simp only [phase,G,Complex.sub_im]
    ring
  rw [he]
  have hs : ball (c:ℂ) (5/6*R) ⊆ ball (c:ℂ) R := ball_subset_ball (by linarith)
  refine PhaseTaylor.taylor_phase (c := c) (R := 5/6*R) (by positivity) (by positivity) ?_ ?_
    (by linarith) (by linarith) p hp
  · exact (h.diff.mono (hs.trans hd)).sub (differentiableOn_const _)
  · exact translated_bound hR hM (h.diff.mono hd) (h.real c hc) (fun z hz => h.bound z (hd hz))

/-- Positive-frequency control from the real part, with no loss in radius. -/
theorem Branch.sharp (h : Branch K M f L) (hM : 0 ≤ M)
    {R c a b : ℝ} (hR : 0 < R) (hd : ball (c : ℂ) R ⊆ Ω K)
    (ha : |a-c| ≤ (2/3)*R) (hb : |b-c| ≤ (2/3)*R)
    (p : ℕ) (hp : 0 < p) : LocalApprox (phase L) p (3*M*(2/3)^p) a b := by
  change LocalApprox (fun x : ℝ => (L x).im / 2) _ _ _ _
  simpa only [zero_add] using PhaseTaylorReal.taylor_phase_re (θ := 0) hR hM
    (h.diff.mono hd) (fun z hz => h.bound z (hd hz)) ha hb p hp

theorem Branch.piece (h : Branch K M f L) (hK : 0 < K) (hM : 0 ≤ M)
    {x y a : ℝ} (ha : a < 0)
    (hs : (x = 0 ∧ y = a ∧ |a| ≤ 1/(32*K)) ∨ (x = a ∧ y = 2*a ∧ |a| ≤ 1/2))
    (p : ℕ) (hp : 0 < p) : LocalApprox (phase L) p (3*M*(2/3)^p) x y := by
  have hr : 0 < 3*|a|/4 := by have : a ≠ 0 := ha.ne; positivity
  rcases hs with ⟨rfl,rfl,hs⟩ | ⟨rfl,rfl,hs⟩
  · refine h.sharp hM hr (c := y/2) ?_ ?_ ?_ p hp
    · intro z hz
      exact final_disk hK hs (by rwa [mem_ball,dist_eq_norm] at hz)
    · rw [abs_of_nonpos ha.le,abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith),abs_of_nonpos ha.le]
      linarith
  · refine h.sharp hM hr (c := 3*x/2) ?_ ?_ ?_ p hp
    · intro z hz
      exact dyadic_disk hs (by rwa [mem_ball,dist_eq_norm] at hz)
    · rw [abs_of_nonpos ha.le,abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith),abs_of_nonpos ha.le]
      linarith

end FourierSchur.PhaseLogBounds

end
end

-- Phase Log Retained
section

/-!
# Fixed query layout for a retained parameter

Every angle is a fixed multiple of the input h, even at h = 0. The two
Boolean flags are independent of h. Each individual matrix and the entire
list act unitarily provided S does so on the real segment.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PhaseLogRetained
open Transport PhaseLogCalls PhaseTaylorSchedule Set Matrix

def scale (u : ℝ) (q : Query) : Query := ⟨u*q.parameter,q.conjugate,q.inverse⟩

theorem scale_pair (u a : ℝ) (j : ℕ) :
    (pair j a).map (scale u) = pair j (u*a) := by
  unfold pair
  split <;> rfl

theorem scale_node (u a b : ℝ) (p j : ℕ) : u * node a b p j = node (u*a) (u*b) p j := by
  unfold node
  ring

theorem map_series (u : ℝ) (f g : ℕ → List Query) (h : ∀ i, (f i).map (scale u) = g i)
    (n : ℕ) : (series f n).map (scale u) = series g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [series,List.map_append,ih,h,series]

theorem scale_segment (u a b : ℝ) (p : ℕ) :
    (PhaseLogCalls.segment a b p).map (scale u) = PhaseLogCalls.segment (u*a) (u*b) p := by
  unfold PhaseLogCalls.segment
  exact map_series _ _ _ (fun j => by rw [scale_pair,scale_node]) _

theorem scale_script (u : ℝ) (t : ℕ → ℝ) (m p : ℕ) :
    (script t m p).map (scale u) = script (fun i => u*t i) m p := by
  rw [script,List.map_append,script]
  congr 1
  exact map_series _ _ _ (fun i => scale_segment _ _ _ _) _

theorem scale_cuts (h : ℝ) (n : ℕ) :
    (fun i => -h * cuts (-1) n i) = cuts h n := by
  funext i
  cases i with
  | zero => simp [cuts]
  | succ i => rw [cuts,cuts,← mul_div_assoc]; ring

theorem retained (h : ℝ) (n p : ℕ) :
    (script (cuts (-1) n) (n+1) p).map (scale (-h)) = script (cuts h n) (n+1) p := by
  rw [scale_script,scale_cuts]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ℝ → Matrix ι ι ℂ} {h : ℝ}

theorem conjugate_unitary {X : Matrix ι ι ℂ} (hx : Xᴴ * X = 1) :
    (X.map star)ᴴ * X.map star = 1 := by
  rw [transpose_query,← Matrix.conjTranspose_transpose,← Matrix.transpose_mul,hx,Matrix.transpose_one]

theorem gate_unitary (hs : ∀ a ∈ Icc h 0, (S a)ᴴ * S a = 1) (q : Query)
    (hq : q.parameter ∈ Icc h 0) : (gate S q)ᴴ * gate S q = 1 := by
  let T := if q.conjugate then (S q.parameter).map star else S q.parameter
  have ht : Tᴴ * T = 1 := by
    unfold T
    split
    · exact conjugate_unitary (hs _ hq)
    · exact hs _ hq
  have hu : T * Tᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp ht
  unfold gate
  dsimp only
  split
  · rw [Matrix.conjTranspose_conjTranspose]
    exact hu
  · exact ht

theorem run_unitary (hs : ∀ a ∈ Icc h 0, (S a)ᴴ * S a = 1)
    {l : List Query} (hl : Inside h l) : (run S l)ᴴ * run S l = 1 := by
  induction l with
  | nil => simp [run]
  | cons q l ih =>
    have hi := ih (fun r hr => hl r (List.mem_cons_of_mem q hr))
    rw [run,Matrix.conjTranspose_mul,mul_assoc,← mul_assoc _ (run S l),hi,one_mul]
    exact gate_unitary hs q (hl q (List.mem_cons_self ..))

end FourierSchur.PhaseLogRetained

end
end

-- Phase Taylor Pieces
section

/-!
# The paper's Taylor bound on the actual dyadic pieces

The same oriented partition works for every holomorphic function obeying
the given bound on its real part. This gives a uniform phase estimate over
all labels without selecting different interpolation nodes.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PhaseTaylorPieces

open Set Metric Transport PhaseTaylorSchedule PhaseTaylorReal

theorem piece {L : ℂ → ℂ} {K M : ℝ} (hK : 0 < K) (hM : 0 ≤ M)
    (hL : DifferentiableOn ℂ L (Ω K)) (hb : ∀ z ∈ Ω K, |(L z).re| ≤ M)
    {x y a : ℝ} (ha : a < 0)
    (hs : (x = 0 ∧ y = a ∧ |a| ≤ 1/(32*K)) ∨ (x = a ∧ y = 2*a ∧ |a| ≤ 1/2))
    (p : ℕ) (hp : 0 < p) :
    LocalApprox (fun x : ℝ => (L x).im/2) p (3*M*(2/3)^p) x y := by
  have hr : 0 < 3*|a|/4 := by rw [abs_of_neg ha]; linarith
  have hh (c : ℝ) (hd : ball (c:ℂ) (3*|a|/4) ⊆ Ω K)
      (hx : |x-c| ≤ (2/3)*(3*|a|/4)) (hy : |y-c| ≤ (2/3)*(3*|a|/4)) :
      LocalApprox (fun x : ℝ => (L x).im/2) p (3*M*(2/3)^p) x y := by
    simpa only [zero_add] using taylor_phase_re (θ:=0) hr hM (hL.mono hd)
      (fun z hz => hb z (hd hz)) hx hy p hp
  rcases hs with ⟨rfl,rfl,hs⟩ | ⟨rfl,rfl,hs⟩
  · refine hh (y/2) ?_ ?_ ?_
    · intro z hz
      exact final_disk hK hs (by rwa [mem_ball_iff_norm] at hz)
    · rw [abs_of_nonpos ha.le,abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith),abs_of_nonpos ha.le]
      linarith
  · refine hh (3*x/2) ?_ ?_ ?_
    · intro z hz
      exact dyadic_disk hs (by rwa [mem_ball_iff_norm] at hz)
    · rw [abs_of_nonpos ha.le,abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith),abs_of_nonpos ha.le]
      linarith

theorem partition {h K : ℝ} (hh : h ∈ Icc (-1:ℝ) 0) (hK : 2 ≤ K) :
    ∃ m : ℕ, ∃ t : ℕ → ℝ, t 0 = 0 ∧ t m = h ∧ (∀ i, t i ∈ Icc h 0) ∧
      (m:ℝ) ≤ 10 + 2*Real.log K ∧
      ∀ (L : ℂ → ℂ) (M : ℝ), 0 ≤ M → DifferentiableOn ℂ L (Ω K) →
        (∀ z ∈ Ω K, |(L z).re| ≤ M) → L 0 = 0 → ∀ p : ℕ, Odd p →
          |(L h).im/2 + ∑ i ∈ Finset.range m,
            increment (fun x : ℝ => (L x).im/2) (t i) (t (i+1)) p| ≤
              m * (2*p*(3*M*(2/3)^p)) := by
  rcases hh.2.eq_or_lt with h0|hn
  · subst h
    refine ⟨0,fun _ => 0,rfl,rfl,fun _ => ⟨le_rfl,le_rfl⟩,?_,?_⟩
    · have := Real.log_nonneg (by linarith : 1 ≤ K)
      simp only [Nat.cast_zero]
      positivity
    · intro L M _ _ _ h0 p _
      simp [h0]
  obtain ⟨m,t,ht,ht',hin,hcount,hpieces⟩ := dyadic hh hn hK
  refine ⟨m,t,ht,ht',hin,hcount,?_⟩
  intro L M hm hL hb h0 p hp
  have hi (i : ℕ) (hi : i < m) :
      LocalApprox (fun x : ℝ => (L x).im/2) p (3*M*(2/3)^p) (t i) (t (i+1)) := by
    obtain ⟨a,ha,hx⟩ := hpieces i hi
    exact piece (by linarith) hm hL hb ha hx p hp.pos
  simpa only [ht'] using total_error (fun x : ℝ => (L x).im/2) t hp (by simp [ht,h0]) hi

theorem uniform_approx {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L → ∃ p : ℕ, Odd p ∧ (p:ℝ) ≤ B*L ∧
      ∀ (h K : ℝ), h ∈ Icc (-1:ℝ) 0 → 2 ≤ K → K ≤ Real.exp (C*L) →
        ∃ m : ℕ, ∃ t : ℕ → ℝ, t 0 = 0 ∧ t m = h ∧ (∀ i, t i ∈ Icc h 0) ∧
          2*m*(p:ℝ)+1 ≤ B*L^2 ∧
          ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (Ω K) →
            (∀ z ∈ Ω K, |(F z).re| ≤ Real.exp (C*L)) → F 0 = 0 →
              |(F h).im/2 + ∑ i ∈ Finset.range m,
                increment (fun x : ℝ => (F x).im/2) (t i) (t (i+1)) p| ≤
                  Real.exp (-A*L) := by
  obtain ⟨B,hB,h⟩ := choose_budget hA hC
  refine ⟨B,hB,fun L hL => ?_⟩
  obtain ⟨p,hp,hp',hpc⟩ := h L hL
  refine ⟨p,hp,hp',fun x K hx hK hK' => ?_⟩
  obtain ⟨m,t,ht,ht',hts,hm,he⟩ := partition hx hK
  obtain ⟨hcost,herr⟩ := hpc m K (Real.exp (C*L)) hm hK hK' (by positivity) le_rfl
  refine ⟨m,t,ht,ht',hts,hcost,fun F hd hb hzero => ?_⟩
  refine (he F _ (by positivity) hd hb hzero p hp).trans (le_trans ?_ herr)
  have hs : 3*Real.exp (C*L)*(2/3)^p ≤ 5*(10*Real.exp (C*L))*(4/5)^p := by
    exact mul_le_mul (by linarith [Real.exp_pos (C*L)])
      (pow_le_pow_left₀ (by norm_num) (by norm_num) p) (by positivity) (by positivity)
  calc
    _ = 2 * (m:ℝ) * p * (3 * Real.exp (C*L) * (2/3)^p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

end FourierSchur.PhaseTaylorPieces

end
end

-- SK Embed
section

/-! A.6. Approximate balanced commutators on any two spectral coordinates. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKEmbed
open Model SKEmbedPair

theorem balanced {n m : ℕ} (b : OrthonormalBasis (Fin m) ℂ (Space n))
    (i j : Fin m) (hij : i ≠ j) (z : ℂ) (hz : ‖z‖ = 1) (δ : ℝ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (he : ‖z - 1‖ ≤ δ^2) :
    ∃ A B : UnitaryOn n, LinearMap.det A.toLinearEquiv.toLinearMap = 1 ∧
      LinearMap.det B.toLinearEquiv.toLinearMap = 1 ∧
      (∀ x : Space n, ‖x‖ = 1 → ‖A x - x‖ ≤ 4*δ) ∧
      (∀ x : Space n, ‖x‖ = 1 → ‖B x - x‖ ≤ 4*δ) ∧
      ∀ x : Space n, ‖x‖ = 1 → ‖A (B (A.symm (B.symm x))) -
        b.repr.symm (WithLp.toLp 2 (fun k : Fin m =>
          (if k = i then z else if k = j then z⁻¹ else 1) * b.repr x k))‖ ≤ 100*δ^3 := by
  obtain ⟨A,B,hA,hB,ha,hb,h⟩ := SKTwo.balanced z hz δ hd hd' he
  exact ⟨lift b i j hij A, lift b i j hij B, (det_lift b i j hij A).trans hA,
    (det_lift b i j hij B).trans hB, lift_close b i j hij A (by positivity) ha,
    lift_close b i j hij B (by positivity) hb, lift_commutator b i j hij A B z (by positivity) h⟩

end FourierSchur.SKEmbed

end
end

-- Bit Circuit
section

/-! Finite Boolean circuits on encoded values. Composition preserves sharing,
and all variable lookup in the construction is static wire addressing. -/
set_option autoImplicit false
noncomputable section
open FourierSchur.Model FourierSchur.NandCompiler FourierSchur.FanInTwo
namespace FourierSchur.BitCircuit

class Encoding (A : Type) where
  width : ℕ
  code : A → Bits width
  inj : Function.Injective code

abbrev width (A : Type) [Encoding A] := Encoding.width A
abbrev code {A : Type} [Encoding A] (x : A) := Encoding.code x

instance : Encoding Bool where
  width := 1
  code b _ := b
  inj := fun _ _ h => congrFun h 0

instance (w : ℕ) : Encoding (BitVec w) where
  width := w
  code x i := x.getLsbD i.val
  inj := fun _ _ h => BitVec.eq_of_getLsbD_eq (fun i hi => congrFun h ⟨i,hi⟩)

variable {A B C : Type} [Encoding A] [Encoding B] [Encoding C]
  {ι : Type} [Fintype ι] {n m k t s u w : ℕ}

instance : Encoding (A × B) where
  width := width A + width B
  code x := Fin.append (code x.1) (code x.2)
  inj := by
    intro x y h
    apply Prod.ext
    · apply Encoding.inj
      funext i
      simpa only [Fin.append_left] using congrFun h (Fin.castAdd (width B) i)
    · apply Encoding.inj
      funext i
      simpa only [Fin.append_right] using congrFun h (Fin.natAdd (width A) i)

def loc (ι : Type) [Fintype ι] (n : ℕ) : ι × Fin n ≃ Fin (Fintype.card ι * n) :=
  Fintype.equivFinOfCardEq (by simp)

instance : Encoding (ι → B) where
  width := Fintype.card ι * width B
  code f j := code (f ((loc ι (width B)).symm j).1) ((loc ι (width B)).symm j).2
  inj := by
    intro x y h
    funext i
    apply Encoding.inj
    funext j
    simpa only [Equiv.symm_apply_apply] using congrFun h (loc ι (width B) (i,j))

@[simp] theorem width_bitvec (w : ℕ) : width (BitVec w) = w := rfl
@[simp] theorem width_product (A B : Type) [Encoding A] [Encoding B] :
    width (A × B) = width A + width B := rfl
@[simp] theorem width_function (ι B : Type) [Fintype ι] [Encoding B] :
    width (ι → B) = Fintype.card ι * width B := rfl

theorem code_loc (f : ι → B) (i : ι) (j : Fin (width B)) :
    code f (loc ι (width B) (i,j)) = code (f i) j := by
  change code (f ((loc ι (width B)).symm (loc ι (width B) (i,j))).1)
    ((loc ι (width B)).symm (loc ι (width B) (i,j))).2 = _
  rw [Equiv.symm_apply_apply]

/-- A bound on the actual number of nodes in a single fan-in two DAG. -/
def HasCost (f : A → B) (s : ℕ) : Prop :=
  ∃ t, t ≤ s ∧ ∃ p : CircuitDAG (width A) (width B) t, ∀ x, p.eval (code x) = code (f x)

def renameGate (a : Wires n k) : Local n → Local k
  | .const b => .const b
  | .gate f i j => .gate f (a i) (a j)

theorem renameGate_eval (a : Wires n k) (g : Local n) (x : Bits k) :
    (renameGate a g).eval x = g.eval (x ∘ a) := by
  cases g <;> rfl

def pull : {n k m t : ℕ} → Wires n k → CircuitDAG n m t → CircuitDAG k m t
  | _,_,_,_, a, .outputs addr => .outputs (a ∘ addr)
  | _,_,_,_, a, .step g q => .step (renameGate a g) (pull (liftAddr a) q)

theorem pull_eval (a : Wires n k) (p : CircuitDAG n m t) (x : Bits k) :
    (pull a p).eval x = p.eval (x ∘ a) := by
  induction p generalizing k with
  | outputs => rfl
  | step g p ih =>
    rw [pull, CircuitDAG.eval, CircuitDAG.eval, ih, renameGate_eval]
    apply congrArg p.eval
    funext i
    cases i using Fin.cases <;> simp [liftAddr]

theorem cascade (p : CircuitDAG n m t) (q : CircuitDAG m k u) :
    ∃ r : CircuitDAG n k (u+t), ∀ x, r.eval x = q.eval (p.eval x) := by
  induction p with
  | outputs addr => exact ⟨pull addr q,pull_eval _ _⟩
  | step g p ih =>
    obtain ⟨r,h⟩ := ih q
    exact ⟨.step g r, fun x => h _⟩

theorem retain (a : Wires m n) (q : CircuitDAG n k t) :
    ∃ r : CircuitDAG n (m+k) t, ∀ x, r.eval x = Fin.append (x ∘ a) (q.eval x) := by
  induction q with
  | outputs b =>
    refine ⟨.outputs (Fin.append a b), fun x => ?_⟩
    funext i
    cases i using Fin.addCases <;> simp [CircuitDAG.eval]
  | step g q ih =>
    obtain ⟨r,h⟩ := ih (Fin.succ ∘ a)
    refine ⟨.step g r,fun x => ?_⟩
    have hx : (Fin.cons (g.eval x) x : Bits _) ∘ (Fin.succ ∘ a) = x ∘ a := by
      funext i
      simp
    rw [CircuitDAG.eval,h,hx,CircuitDAG.eval]

theorem parallel (p : CircuitDAG n m t) (q : CircuitDAG n k u) :
    ∃ r : CircuitDAG n (m+k) (u+t), ∀ x, r.eval x = Fin.append (p.eval x) (q.eval x) := by
  induction p with
  | outputs a => exact retain a q
  | step g p ih =>
    obtain ⟨r,h⟩ := ih (pull Fin.succ q)
    refine ⟨.step g r,fun x => ?_⟩
    have hx : (Fin.cons (g.eval x) x : Bits _) ∘ Fin.succ = x := by
      funext i
      simp
    rw [CircuitDAG.eval,h,pull_eval,hx,CircuitDAG.eval]

theorem HasCost.mono {f : A → B} (hf : HasCost f s) (h : s ≤ t) : HasCost f t := by
  obtain ⟨k,hk,p,hp⟩ := hf
  exact ⟨k,hk.trans h,p,hp⟩

theorem HasCost.rewire {f : A → B} (a : Wires (width B) (width A))
    (h : ∀ x, code x ∘ a = code (f x)) : HasCost f 0 :=
  ⟨0,le_rfl,.outputs a,h⟩

theorem HasCost.id (A : Type) [Encoding A] : HasCost (fun x : A => x) 0 :=
  HasCost.rewire (fun i => i) (fun _ => rfl)

theorem HasCost.fst (A B : Type) [Encoding A] [Encoding B] :
    HasCost (fun x : A × B => x.1) 0 := by
  apply HasCost.rewire (Fin.castAdd (width B))
  intro x
  funext i
  exact Fin.append_left (code x.1) (code x.2) i

theorem HasCost.snd (A B : Type) [Encoding A] [Encoding B] :
    HasCost (fun x : A × B => x.2) 0 := by
  apply HasCost.rewire (Fin.natAdd (width A))
  intro x
  funext i
  exact Fin.append_right (code x.1) (code x.2) i

theorem HasCost.comp {f : A → B} {g : B → C} (hg : HasCost g t) (hf : HasCost f s) :
    HasCost (fun x => g (f x)) (s+t) := by
  obtain ⟨a,ha,p,hp⟩ := hf
  obtain ⟨b,hb,q,hq⟩ := hg
  obtain ⟨r,hr⟩ := cascade p q
  exact ⟨b+a,by omega,r,fun x => by rw [hr,hp,hq]⟩

theorem HasCost.pair {f : A → B} {g : A → C} (hf : HasCost f s) (hg : HasCost g t) :
    HasCost (fun x => (f x,g x)) (s+t) := by
  obtain ⟨a,ha,p,hp⟩ := hf
  obtain ⟨b,hb,q,hq⟩ := hg
  obtain ⟨r,hr⟩ := parallel p q
  exact ⟨b+a,by omega,r,fun x => by rw [hr,hp,hq]; rfl⟩

theorem HasCost.bind {f : A → B} {g : A × B → C} (hf : HasCost f s) (hg : HasCost g t) :
    HasCost (fun x => g (x,f x)) (s+t) := by
  simpa only [Nat.zero_add] using hg.comp ((HasCost.id A).pair hf)

theorem HasCost.const (A : Type) [Encoding A] (v : B) : HasCost (fun _ : A => v) 2 := by
  let addr : Wires (width B) (width A+2) := fun i => if code v i then 0 else Fin.succ 0
  refine ⟨2,le_rfl,.step (.const false) (.step (.const true) (.outputs addr)),fun x => ?_⟩
  funext i
  cases h : code v i <;> simp [CircuitDAG.eval, Local.eval, addr, h]

theorem HasCost.binary (o : Bool → Bool → Bool) :
    HasCost (fun z : Bool × Bool => o z.1 z.2) 1 := by
  let i : Fin (width (Bool × Bool)) := Fin.castAdd 1 (0 : Fin 1)
  let j : Fin (width (Bool × Bool)) := Fin.natAdd 1 (0 : Fin 1)
  refine ⟨1,le_rfl,.step (.gate o i j) (.outputs (fun _ => 0)),fun z => ?_⟩
  funext a
  change (Fin.cons (o (code z i) (code z j)) (code z) : Bits (width (Bool × Bool)+1)) 0 = o z.1 z.2
  rw [Fin.cons_zero]
  rfl

theorem HasCost.bit {f : A → BitVec w} (hf : HasCost f s) (i : Fin w) :
    HasCost (fun x => (f x).getLsbD i.val) s := by
  have h : HasCost (fun x : BitVec w => x.getLsbD i.val) 0 :=
    HasCost.rewire (fun _ => i) (fun _ => rfl)
  exact h.comp hf

theorem HasCost.get {f : A → ι → B} (hf : HasCost f s) (i : ι) :
    HasCost (fun x => f x i) s := by
  have h : HasCost (fun x : ι → B => x i) 0 :=
    HasCost.rewire (fun j => loc ι (width B) (i,j)) (fun x => funext (code_loc x i))
  exact h.comp hf

omit [Fintype ι] in
/-- Accumulate the outputs of circuits for a finite subset of indices. The
returned addresses allow arbitrary fixed reordering of the resulting wires. -/
theorem gather {f : ι → A → B} (hf : ∀ i, HasCost (f i) s) (S : Finset ι) :
    ∃ m t, t ≤ S.card * s ∧ ∃ p : CircuitDAG (width A) m t,
      ∀ i ∈ S, ∃ a : Wires (width B) m, ∀ x, p.eval (code x) ∘ a = code (f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0,0,Nat.zero_le _,.outputs Fin.elim0,fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert i S hi ih =>
    obtain ⟨m,t,ht,p,hp⟩ := ih
    obtain ⟨u,hu,q,hq⟩ := hf i
    obtain ⟨r,hr⟩ := parallel p q
    refine ⟨m+width B,u+t,by rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]; omega,r,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with h|h
    · subst j
      refine ⟨Fin.natAdd m, fun x => ?_⟩
      rw [hr,hq]
      exact funext (fun i => Fin.append_right _ _ i)
    · obtain ⟨a,ha⟩ := hp j h
      refine ⟨Fin.castAdd (width B) ∘ a, fun x => ?_⟩
      rw [hr,← ha]
      funext l
      exact Fin.append_left _ _ _

theorem HasCost.tabulate {f : ι → A → B} (hf : ∀ i, HasCost (f i) s) :
    HasCost (fun x i => f i x) (Fintype.card ι * s) := by
  obtain ⟨m,t,ht,p,hp⟩ := gather hf Finset.univ
  choose a ha using fun i => hp i (Finset.mem_univ i)
  let addr : Wires (width (ι → B)) m :=
    fun j => a ((loc ι (width B)).symm j).1 ((loc ι (width B)).symm j).2
  obtain ⟨r,hr⟩ := cascade p (CircuitDAG.outputs addr)
  refine ⟨0+t,by simpa using ht,r,fun x => ?_⟩
  rw [hr,CircuitDAG.eval]
  funext j
  exact congrFun (ha ((loc ι (width B)).symm j).1 x) ((loc ι (width B)).symm j).2

theorem HasCost.ofBits {f : A → BitVec w}
    (h : ∀ i : Fin w, HasCost (fun x => (f x).getLsbD i.val) s) : HasCost f (w*s) := by
  have hh : HasCost (fun x : A => fun i : Fin w => (f x).getLsbD i.val) (Fintype.card (Fin w)*s) :=
    HasCost.tabulate (f := fun (i : Fin w) x => (f x).getLsbD i.val) h
  obtain ⟨t,ht,p,hp⟩ := hh
  let addr : Wires (width (BitVec w)) (width (Fin w → Bool)) :=
    fun i => loc (Fin w) (width Bool) (i,⟨0,by exact Nat.zero_lt_one⟩)
  obtain ⟨r,hr⟩ := cascade p (CircuitDAG.outputs addr)
  refine ⟨0+t,by simpa using ht,r,fun x => ?_⟩
  rw [hr,CircuitDAG.eval,hp]
  funext i
  exact code_loc (fun j : Fin w => (f x).getLsbD j.val) i ⟨0,by exact Nat.zero_lt_one⟩

theorem HasCost.physical {f : A → B} (hf : HasCost f s) :
    ∃ u, u ≤ 16*s ∧ ∃ c : Circuit (width A+width B+u),
      c.length ≤ 192*s + width B ∧
      ∀ x : A, ∀ y : Bits (width B),
        run c (ket (join (join (code x) y) (zeros u))) =
        ket (join (join (code x) (fun i => y i ^^ code (f x) i)) (zeros u)) := by
  obtain ⟨t,ht,d,hd⟩ := hf
  obtain ⟨u,hu,p,hp⟩ := lower d
  obtain ⟨c,hc,h⟩ := Bennett.xor_on_registers p
  refine ⟨u,by omega,c,by omega,fun x y => ?_⟩
  rw [h,hp,hd]

theorem HasCost.extract {f : A → BitVec w} (hf : HasCost f s) {shift p : ℕ}
    (h : shift+p ≤ w) : HasCost (fun a => BitVec.extractLsb' shift p (f a)) s := by
  have h₀ : HasCost (fun x : BitVec w => BitVec.extractLsb' shift p x) 0 := by
    refine HasCost.rewire (fun i : Fin p => (⟨shift+i.val,by omega⟩ : Fin w)) ?_
    intro x
    funext i
    change x.getLsbD (shift+i.val) = (BitVec.extractLsb' shift p x).getLsbD i.val
    simp [show i.val < p from i.isLt]
  exact h₀.comp hf

theorem HasCost.coherent {f : A → B} (hf : HasCost f s) :
    ∃ g : Bits (width A) → Bits (width B), (∀ x, g (code x) = code (f x)) ∧
    ∃ u, u ≤ 16*s ∧ ∃ c : Circuit (width A+width B+u),
      c.length ≤ 192*s + width B ∧ Bennett.BothWays c (xorPerm g) ∧
      ∀ C : Submodule ℂ (Space (width A+width B)),
        CleanImplements c C ((quantum (xorPerm g)).toLinearIsometry.comp C.subtypeₗᵢ) 0 := by
  obtain ⟨t,ht,d,hd⟩ := hf
  obtain ⟨u,hu,c,hc,e⟩ := FanInTwo.reversible d
  exact ⟨d.eval,hd,u,by omega,c,by omega,e⟩

theorem HasCost.signExtend {p w : ℕ} {f : A → BitVec p} (hp : 1 ≤ p)
    (hf : HasCost f s) : HasCost (fun a => (f a).signExtend w) s := by
  have h₀ : HasCost (fun x : BitVec p => x.signExtend w) 0 := by
    refine HasCost.rewire (fun i : Fin w => (⟨min i.val (p-1),by omega⟩ : Fin p)) ?_
    intro x
    funext i
    change x.getLsbD (min i.val (p-1)) = (x.signExtend w).getLsbD i.val
    rw [BitVec.getLsbD_signExtend, decide_eq_true (show i.val < w from i.isLt),
      Bool.true_and, BitVec.msb_eq_getLsbD_last]
    split
    · rw [min_eq_left (by omega)]
    · rw [min_eq_right (by omega)]
  exact h₀.comp hf

end FourierSchur.BitCircuit

end
end

-- MPS Thin
section

/-!
# Binary matricization ranks of interval-truncated polynomial samples

For any cut of the binary digits, translation of the low coordinate preserves
polynomial degree. A contiguous mask has only two possible partial blocks in
addition to its constant blocks. At a cut inside the high coordinate of a
square grid, we also keep the powers of the entire low coordinate.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.MPSThin
open FourierSchur.Model FourierSchur.MPSCore Polynomial

def clip (lower upper x : ℕ) : ℂ :=
  if lower ≤ x ∧ x < upper then 1 else 0

def mask (lower upper B : ℕ) (k : Fin 3) (x : ℕ) : ℂ :=
  if k = 0 then 1 else
  clip lower upper (x + B * (if k = 1 then lower/B else upper/B))

theorem mask_choice (lower upper B j : ℕ) (hB : 0 < B) :
    ∃ (k : Fin 3) (c : ℂ), ∀ x < B,
      clip lower upper (x + B * j) = c * mask lower upper B k x := by
  by_cases hlo : j = lower / B
  · exact ⟨1,1,fun x _ => by simp [mask,hlo]⟩
  by_cases hhi : j = upper / B
  · exact ⟨2,1,fun x _ => by simp [mask,hhi]⟩
  rcases lt_or_gt_of_ne hlo with h | h
  · refine ⟨0,0,?_⟩
    intro x hx
    have hh := (Nat.le_div_iff_mul_le hB).mp (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul,Nat.mul_comm j B] at hh
    simp [clip,show ¬ lower ≤ x+B*j by omega]
  have hl := (Nat.div_lt_iff_lt_mul hB).mp h
  rw [Nat.mul_comm j B] at hl
  rcases lt_or_gt_of_ne hhi with g | g
  · refine ⟨0,1,?_⟩
    intro x hx
    have hh := (Nat.le_div_iff_mul_le hB).mp (Nat.succ_le_of_lt g)
    rw [Nat.succ_mul,Nat.mul_comm j B] at hh
    simp [mask,clip,show lower ≤ x+B*j by omega,show x+B*j < upper by omega]
  · refine ⟨0,0,?_⟩
    intro x _
    have hh := (Nat.div_lt_iff_lt_mul hB).mp g
    rw [Nat.mul_comm j B] at hh
    simp [clip,show ¬ x+B*j < upper by omega]

theorem eval_fin {R : Type} [Semiring R] {d : ℕ} (P : R[X]) (hP : P.natDegree ≤ d)
    (x : R) : P.eval x = ∑ i : Fin (d+1), P.coeff i * x ^ (i : ℕ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP),Fin.sum_univ_eq_sum_range (fun i => P.coeff i * x ^ i)]

theorem eval_shift {d : ℕ} (P : ℂ[X]) (hP : P.natDegree ≤ d) (t x : ℕ) :
    P.eval ((x+t : ℕ) : ℂ) =
      ∑ i : Fin (d+1), (P.comp (X+C (t:ℂ))).coeff i * (x : ℂ) ^ (i : ℕ) := by
  have hd : (P.comp (X+C (t:ℂ))).natDegree ≤ d := by
    rw [natDegree_comp,natDegree_X_add_C,mul_one]
    exact hP
  rw [← eval_fin _ hd,eval_comp,eval_add,eval_X,eval_C,Nat.cast_add]

variable {s : ℕ} {ι : Type} [Fintype ι]

def frame (lower upper B d : ℕ) (z : Bits s → ℕ) (w : ι → Bits s → ℂ)
    (i : (Fin 3 × Fin (d+1)) × ι) : Space s :=
  WithLp.toLp 2 fun x =>
    mask lower upper B i.1.1 (z x) * (z x : ℂ) ^ (i.1.2:ℕ) * w i.2 x

/-- The same subspace works for every translated collection of polynomials. -/
theorem block_space (lower upper B d : ℕ) (hB : 0 < B)
    (z : Bits s → ℕ) (hz : ∀ x, z x < B) (w : ι → Bits s → ℂ) :
    ∃ K : Submodule ℂ (Space s), Module.finrank ℂ K ≤ 3*(d+1)*Fintype.card ι ∧
      ∀ (j : ℕ) (P : ι → ℂ[X]), (∀ i, (P i).natDegree ≤ d) →
      ∀ v : Space s, (∀ x, v x = clip lower upper (z x+B*j) *
        (∑ i, (P i).eval ((z x+B*j : ℕ) : ℂ) * w i x)) → v ∈ K := by
  let F := frame lower upper B d z w
  let K := Submodule.span ℂ (Set.range F)
  refine ⟨K,?_,?_⟩
  · exact (finrank_range_le_card (R := ℂ) F).trans (by simp)
  intro j P hP v hv
  obtain ⟨k,c,hc⟩ := mask_choice lower upper B j hB
  let a : ι → Fin (d+1) → ℂ := fun i l => c * ((P i).comp (X + C ((B*j:ℕ):ℂ))).coeff l
  have he : v = ∑ i : ι, ∑ l : Fin (d+1), a i l • F ((k,l),i) := by
    apply PiLp.ext
    intro x
    rw [hv,hc _ (hz x),Finset.mul_sum,BinaryQFT.sum_at]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_shift _ (hP i),Finset.sum_mul,Finset.mul_sum,BinaryQFT.sum_at]
    apply Finset.sum_congr rfl
    intro l _
    simp only [PiLp.smul_apply,smul_eq_mul,F,frame,a]
    ring
  rw [he]
  exact K.sum_mem fun i _ => K.sum_mem fun l _ =>
    K.smul_mem _ (Submodule.subset_span ⟨((k,l),i), rfl⟩)

theorem thin_polynomial (lower upper p d : ℕ) (P : ℂ[X]) (hP : P.natDegree ≤ d) :
    Thin (fun j : ℕ => if lower ≤ j ∧ j < upper then P.eval (j:ℂ) else 0) p (3*(d+1)) := by
  intro s _
  obtain ⟨K,hK,h⟩ := block_space lower upper (2^s) d (by positivity)
    BinaryQFT.number BinaryQFT.number_lt (fun (_ : Unit) _ => 1)
  refine ⟨K,by simpa using hK,?_⟩
  intro j _
  apply h j (fun _ => P) (fun _ => hP)
  intro x
  simp [cell_apply,clip,ite_mul]

/-- Split the row and column labels when a binary cut separates some
of the low bits of the first coordinate. -/
theorem digits_low (s p j x : ℕ) (hs : s ≤ p) (hx : x < 2^s) :
    (x+2^s*j) % (2^p) = x+2^s*(j % (2^(p-s))) ∧
    (x+2^s*j) / (2^p) = j / (2^(p-s)) := by
  let B := 2^s
  let Q := 2^(p-s)
  have hB : 0 < B := by unfold B; positivity
  have hQ : 0 < Q := by unfold Q; positivity
  have he : 2^p = B*Q := by unfold B Q; rw [← pow_add,Nat.add_sub_of_le hs]
  have he' : x+B*j = (x+B*(j%Q))+(B*Q)*(j/Q) := by
    calc
      _ = x+B*(j%Q + Q*(j/Q)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have hlt : x+B*(j%Q) < B*Q := by
    have ht := Nat.mul_le_mul_left B (Nat.succ_le_of_lt (Nat.mod_lt j hQ))
    rw [Nat.mul_succ] at ht
    change x < B at hx
    omega
  change (x+B*j)%(2^p) = _ ∧ (x+B*j)/(2^p) = _
  rw [he,he',Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt,
    Nat.add_mul_div_left _ _ (Nat.mul_pos hB hQ),Nat.div_eq_of_lt hlt,zero_add]
  exact ⟨rfl,rfl⟩

theorem digits_high (s p j x : ℕ) (hs : p ≤ s) :
    (x+2^s*j) % (2^p) = x % (2^p) ∧
    (x+2^s*j) / (2^p) = x/(2^p)+2^(s-p)*j := by
  have he : 2^s*j = 2^p*(2^(s-p)*j) := by
    rw [← Nat.mul_assoc,← pow_add,Nat.add_sub_of_le hs]
  rw [he,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by positivity : 0 < 2^p)]
  exact ⟨rfl,rfl⟩

theorem eval_slice (P : (ℂ[X])[X]) (x y : ℂ) :
    (P.eval (C x)).eval y = (P.map (evalRingHom y)).eval x := by
  have h := eval_map_apply (p := P) (evalRingHom y) (C x)
  simpa using h.symm

theorem eval_bivariate {d : ℕ} (P : (ℂ[X])[X]) (hP : P.natDegree ≤ d) (x y : ℂ) :
    (P.eval (C x)).eval y = ∑ i : Fin (d+1), (P.coeff i).eval y * x ^ (i:ℕ) := by
  rw [eval_slice,eval_fin _ (natDegree_map_le.trans hP)]
  simp [coeff_map]

def sample (lower upper p : ℕ) (P : (ℂ[X])[X]) (m : ℕ) : ℂ :=
  let j := m % (2^p)
  let k := m / (2^p)
  if lower ≤ j ∧ j < upper ∧ lower ≤ k ∧ k < upper then
    (P.eval (C (j:ℂ))).eval (k:ℂ) else 0

theorem first_cut (lower upper p d s : ℕ) (P : (ℂ[X])[X]) (hP : P.natDegree ≤ d)
    (hs : s ≤ p) :
    ∃ K : Submodule ℂ (Space s), Module.finrank ℂ K ≤ 3*(d+1) ∧
      ∀ j, cell (sample lower upper p P) s j ∈ K := by
  obtain ⟨K,hK,h⟩ := block_space lower upper (2^s) d (by positivity)
    BinaryQFT.number BinaryQFT.number_lt (fun (_ : Unit) _ => 1)
  refine ⟨K,by simpa using hK,?_⟩
  intro j
  let k := j / (2^(p-s))
  by_cases hk : lower ≤ k ∧ k < upper
  · apply h (j % (2^(p-s))) (fun _ => P.map (evalRingHom (k : ℂ)))
      (fun _ => natDegree_map_le.trans hP)
    intro x
    obtain ⟨h1,h2⟩ := digits_low s p j _ hs (BinaryQFT.number_lt x)
    change _ = k at h2
    simp only [cell_apply,sample,h1,h2,hk,and_true,eval_slice]
    simp [clip,ite_mul]
  · have h0 : cell (sample lower upper p P) s j = 0 := by
      apply PiLp.ext
      intro x
      have h2 : (BinaryQFT.number x+2^s*j) / (2^p) = k :=
        (digits_low s p j _ hs (BinaryQFT.number_lt x)).2
      simp [cell_apply,sample,h2,hk]
    rw [h0]
    exact K.zero_mem

theorem second_value (lower upper x y d : ℕ) (P : (ℂ[X])[X]) (hP : P.natDegree ≤ d) :
    (if lower ≤ x ∧ x < upper ∧ lower ≤ y ∧ y < upper then
      (P.eval (C (x:ℂ))).eval (y:ℂ) else 0) =
      clip lower upper y * ∑ i : Fin (d+1),
        (P.coeff i).eval (y:ℂ) * (clip lower upper x * (x:ℂ)^(i:ℕ)) := by
  rw [eval_bivariate _ hP]
  by_cases hx : lower ≤ x ∧ x < upper
  · simp [clip,hx.1,hx.2,ite_mul]
  · have hf : ¬ (lower ≤ x ∧ x < upper ∧ lower ≤ y ∧ y < upper) :=
      fun h => hx ⟨h.1,h.2.1⟩
    rw [if_neg hf]
    simp [clip,hx]

theorem second_cut (lower upper p d s : ℕ) (P : (ℂ[X])[X]) (hP : P.natDegree ≤ d)
    (hQ : ∀ i, (P.coeff i).natDegree ≤ d) (hs : p ≤ s) :
    ∃ K : Submodule ℂ (Space s), Module.finrank ℂ K ≤ 3*(d+1)^2 ∧
      ∀ j, cell (sample lower upper p P) s j ∈ K := by
  let z := fun x : Bits s => BinaryQFT.number x / (2^p)
  let u := fun x : Bits s => BinaryQFT.number x % (2^p)
  have hz : ∀ x, z x < 2^(s-p) := by
    intro x
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^p)).mpr
    rw [← pow_add,Nat.sub_add_cancel hs]
    exact BinaryQFT.number_lt x
  let w := fun (i : Fin (d+1)) (x : Bits s) =>
    clip lower upper (u x) * (u x:ℂ)^(i:ℕ)
  obtain ⟨K,hK,h⟩ := block_space lower upper (2^(s-p)) d (by positivity) z hz w
  refine ⟨K,by simpa [sq,mul_assoc] using hK,?_⟩
  intro j
  apply h j (fun i => P.coeff i) (fun i => hQ i)
  intro x
  obtain ⟨h1,h2⟩ := digits_high s p j (BinaryQFT.number x) hs
  simp only [cell_apply,sample,h1,h2]
  exact second_value lower upper (u x) (z x+2^(s-p)*j) d P hP

theorem thin_bivariate (lower upper p d : ℕ) (P : (ℂ[X])[X]) (hP : P.natDegree ≤ d)
    (hQ : ∀ i, (P.coeff i).natDegree ≤ d) :
    Thin (fun m : ℕ =>
      let j := m % (2^p)
      let k := m / (2^p)
      if lower ≤ j ∧ j < upper ∧ lower ≤ k ∧ k < upper then
        (P.eval (C (j:ℂ))).eval (k:ℂ) else 0) (p+p) (3*(d+1)^2) := by
  intro s _
  rcases le_total s p with hs | hs
  · obtain ⟨K,hK,h⟩ := first_cut lower upper p d s P hP hs
    refine ⟨K,hK.trans ?_,fun j _ => h j⟩
    exact Nat.mul_le_mul_left _ (by nlinarith)
  · obtain ⟨K,hK,h⟩ := second_cut lower upper p d s P hP hQ hs
    exact ⟨K,hK,fun j _ => h j⟩

end FourierSchur.MPSThin

end
end

-- Grid Grover Circuit
section

/-!
# Physical reflections and blockwise amplitude amplification

All address wires are spectators of both reflections. The input reflection
is positive at zero and negative elsewhere, with the global sign supplied
by a one-qubit gate.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridGroverCircuit
open Model Control ExactThree Errors

variable {n t a k : ℕ}

theorem negative_identity (hk : 0 < k) :
    ∃ c : Circuit k, c.length = 1 ∧ ∀ ψ : Space k, run c ψ = -ψ := by
  let e := bitLayout (⟨0,hk⟩ : Fin k)
  let V : UnitaryOn 1 := LinearIsometryEquiv.piLpCongrRight 2
    (fun _ : Bits 1 => scalar (-1) (by simp))
  obtain ⟨d,hd,hV⟩ := elementary (.inl rfl) V
  refine ⟨place e d, (place_length _ _).trans hd, ?_⟩
  intro ψ
  apply (split e).injective
  apply PiLp.ext
  intro i
  rw [place_run,hV,map_neg,PiLp.neg_apply]
  apply PiLp.ext
  intro j
  change (-1:ℂ) * split e ψ i j = _
  rw [neg_one_mul,PiLp.neg_apply]

theorem input_reflection (hk : 0 < k) :
    ∃ c : Circuit k, c.length ≤ 4*k^4 + 1 ∧
      ∀ ψ : Space k, run c ψ = rayReflection (ket (zeroBits k)) ψ := by
  obtain ⟨c,hc,hc'⟩ := MultiPhase.point_phase k hk (zeroBits k) (-1) (by simp)
  obtain ⟨d,hd,hd'⟩ := negative_identity hk
  refine ⟨c ++ d, by rw [List.length_append,hd]; omega, ?_⟩
  intro ψ
  rw [run_append,hd',rayReflection,ket_inner]
  apply PiLp.ext
  intro i
  rw [PiLp.neg_apply,hc',PiLp.sub_apply,PiLp.smul_apply,ket,PiLp.single_apply]
  split_ifs <;> simp_all only [smul_eq_mul] <;> subst_vars <;> ring

/-- The designated success flag is the entire all-zero workspace. -/
def Marks (n t : ℕ) (S : UnitaryOn (n+t)) : Prop :=
  ∀ (ψ : Space (n+t)) (r : Bits t), split (flat n t) (S ψ) r =
    if r = zeroBits t then -split (flat n t) ψ r else split (flat n t) ψ r

theorem success_reflection (n : ℕ) (ht : 0 < t) :
    ∃ c : Circuit (n+t), c.length ≤ 4*t^4 ∧ Marks n t (run c) := by
  let e : Layout (n+t) t n := (Equiv.sumComm _ _).trans (flat n t)
  obtain ⟨c,hc,hc'⟩ := MultiPhase.point_phase t ht (zeroBits t) (-1) (by simp)
  refine ⟨place e c, (place_length e c).trans_le hc, ?_⟩
  intro ψ r
  apply PiLp.ext
  intro i
  rw [split_pack,← MultiPhase.pack_swap i r,← split_pack e,place_run,hc',split_pack,
    show pack e i r = pack (flat n t) r i from MultiPhase.pack_swap i r]
  split_ifs <;> simp only [PiLp.neg_apply,neg_one_mul,split_pack]

def program (A : Circuit (k+a)) (S D : Circuit k) : ℕ → Circuit (k+a)
  | 0 => A
  | m+1 => program A S D m ++ place (flat k a) S ++ dagger A ++ place (flat k a) D ++ A

def dynamics (U S D : UnitaryOn k) : ℕ → UnitaryOn k
  | 0 => U
  | m+1 => (((dynamics U S D m).trans S).trans U.symm).trans (D.trans U)

theorem program_length (A : Circuit (k+a)) (S D : Circuit k) (m : ℕ) :
    (program A S D m).length = (2*m+1)*A.length + m*(S.length + D.length) := by
  induction m with
  | zero => simp [program]
  | succ m ih =>
    rw [program]
    simp only [List.length_append,place_length,dagger_cost,ih]
    ring

theorem program_bound (A : Circuit (n+t+a)) (S D : Circuit (n+t)) (m : ℕ)
    (ht : 0 < t) (hs : S.length ≤ 4*t^4) (hd : D.length ≤ 4*(n+t)^4+1) :
    (program A S D m).length ≤ (2*m+1)*(A.length+9*(n+t)^4) := by
  have ht' : t^4 ≤ (n+t)^4 := Nat.pow_le_pow_left (Nat.le_add_left _ _) _
  have hp : 0 < (n+t)^4 := by positivity
  rw [program_length,mul_add (2*m+1) A.length]
  exact Nat.add_le_add_left (Nat.mul_le_mul (show m ≤ 2*m+1 by omega)
    (show S.length + D.length ≤ 9*(n+t)^4 by omega)) _

theorem block_dagger (A : Circuit (k+a)) (U : Bits a → UnitaryOn k)
    (hA : run A = multiplex (flat k a) U) (ψ : Space (k+a)) (i : Bits a) :
    split (flat k a) (run (dagger A) ψ) i = (U i).symm (split (flat k a) ψ i) := by
  rw [run_dagger,hA]
  apply (U i).injective
  rw [← multiplex_block,LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]

theorem program_run (A : Circuit (k+a)) (U : Bits a → UnitaryOn k)
    (hA : run A = multiplex (flat k a) U) (S D : Circuit k) (m : ℕ) :
    run (program A S D m) =
      multiplex (flat k a) (fun i => dynamics (U i) (run S) (run D) m) := by
  induction m with
  | zero => exact hA
  | succ m ih =>
    apply LinearIsometryEquiv.ext
    intro ψ
    apply (split (flat k a)).injective
    apply PiLp.ext
    intro i
    rw [program,run_append,run_append,run_append,run_append,hA,multiplex_block,place_run,
      block_dagger A U hA,place_run,ih,multiplex_block,multiplex_block]
    rfl

theorem dynamics_run (U S D : UnitaryOn k)
    (hD : ∀ ψ, D ψ = rayReflection (ket (zeroBits k)) ψ)
    (x y : Space k) (θ : ℝ) (hU : U (ket (zeroBits k)) = superposition x y θ) (m : ℕ) :
    dynamics U S D m (ket (zeroBits k)) =
      (amplificationRound x y θ S.toLinearEquiv.toLinearMap)^[m] (superposition x y θ) := by
  induction m with
  | zero => exact hU
  | succ m ih =>
    rw [dynamics, Function.iterate_succ_apply']
    simp only [LinearIsometryEquiv.trans_apply,ih,hD,conjugate_reflection,hU]
    rfl

end FourierSchur.GridGroverCircuit

end
end

-- Multiplex Linear
section

/-!
# Multiplexing with quasi-linear cost in the number of branches

Select one address at a time. Spectral decomposition reduces a local gate
to at most four selected phases, up to two changes of basis.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.MultiplexLinear
open FourierSchur.Model FourierSchur.Control FourierSchur.MultiPhase

variable {n k a K : ℕ}

theorem phases (hk : 0 < k) (u : Bits a) (s : Finset (Bits k))
    (z : Bits k → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    ∃ c : Circuit (k+a), c.length ≤ 4*(k+a)^4*s.card ∧
      ∀ (ψ : Space (k+a)) (t : Bits a) (x : Bits k),
        split (flat k a) (run c ψ) t x =
          if t = u ∧ x ∈ s then z x * split (flat k a) ψ t x else split (flat k a) ψ t x := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨[],by simp,?_⟩
    intro ψ t x
    simp
    rfl
  | @insert i s hi ih =>
    obtain ⟨c,hc,h⟩ := ih
    obtain ⟨d,hd,h'⟩ := point_phase (k+a) (by omega) (pack (flat k a) u i) (z i) (hz i)
    refine ⟨c ++ d,?_,?_⟩
    · rw [List.length_append,Finset.card_insert_of_notMem hi,Nat.mul_add,Nat.mul_one]
      exact Nat.add_le_add hc hd
    · intro ψ t x
      rw [run_append,split_pack,h',← split_pack (flat k a) (run c _),h]
      simp only [pack_inj]
      by_cases ht : t = u <;> by_cases hx : x = i <;> simp [ht,hx,hi]

theorem spectral (U : UnitaryOn k) :
    ∃ (V : UnitaryOn k) (z : Bits k → ℂ), (∀ i, ‖z i‖ = 1) ∧
      ∀ (ψ : Space k) (x : Bits k), V (U ψ) x = z x * V ψ x := by
  have hdim : Module.finrank ℂ (Space k) = Fintype.card (Bits k) := finrank_euclideanSpace
  obtain ⟨B,z,hz,h⟩ := Primitives.unitary_coordinates U hdim
  let f := Fintype.equivFin (Bits k)
  let V : UnitaryOn k := B.repr.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ f.symm)
  exact ⟨V,z ∘ f,fun i => hz _,fun ψ i => h ψ (f i)⟩

theorem card_bits (k : ℕ) : Fintype.card (Bits k) = 2^k := by
  simp [Bits]

theorem select_local (u : Bits a) (U : UnitaryOn k) (hk : k = 1 ∨ k = 2) :
    ∃ c : Circuit (k+a), c.length ≤ 18*(a+2)^4 ∧
      ∀ (ψ : Space (k+a)) (t : Bits a), split (flat k a) (run c ψ) t =
        if t = u then U (split (flat k a) ψ t) else split (flat k a) ψ t := by
  obtain ⟨V,z,hz,h⟩ := spectral U
  obtain ⟨c,hc,h'⟩ := phases (by omega : 0 < k) u Finset.univ z hz
  let g : Gate (k+a) := ⟨k,hk,a,flat k a,V⟩
  refine ⟨[g] ++ c ++ [g.dagger], ?_, ?_⟩
  · rw [List.length_append,List.length_append]
    change 1 + c.length + 1 ≤ _
    rw [Finset.card_univ,card_bits] at hc
    have h₁ : 2^k ≤ 4 := by rcases hk with rfl | rfl <;> decide
    have h₂ := Nat.pow_le_pow_left (by omega : k+a ≤ a+2) 4
    have h₃ : 1 ≤ (a+2)^4 := Nat.one_le_pow _ _ (by omega)
    have h₄ := hc.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 4 h₂) h₁)
    omega
  · intro ψ t
    rw [run_append,run_append]
    change split (flat k a) (g.dagger.act (run c (g.act ψ))) t = _
    rw [Gate.act_dagger]
    change split (flat k a) ((extend (flat k a) V).symm (run c (extend (flat k a) V ψ))) t = _
    rw [← extend_symm,extend_block]
    apply V.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    apply PiLp.ext
    intro x
    rw [h',extend_block]
    by_cases ht : t = u <;> simp [ht,h]

theorem select_gate (u : Bits a) (g : Gate n) :
    ∃ c : Circuit (n+a), c.length ≤ 18*(a+2)^4 ∧
      ∀ (ψ : Space (n+a)) (t : Bits a), split (flat n a) (run c ψ) t =
        if t = u then g.act (split (flat n a) ψ t) else split (flat n a) ψ t := by
  obtain ⟨c,hc,h⟩ := select_local u g.U g.arity
  let e := nest (flat n a) g.wires
  let s : Layout (g.inactive + a) a g.inactive :=
    (Equiv.sumComm _ _).trans (flat g.inactive a)
  refine ⟨place (promote e s) c,by rw [place_length]; exact hc,?_⟩
  intro ψ t
  apply (split g.wires).injective
  apply PiLp.ext
  intro v
  have hs : pack (flat g.inactive a) t v = pack s v t := (pack_swap _ _).symm
  rw [← split_nest,hs,← split_promote,place_run,h,split_promote,← hs,split_nest]
  split_ifs
  · exact (extend_block g.wires g.U _ v).symm
  · rfl

theorem select_circuit (u : Bits a) (c : Circuit n) :
    ∃ d : Circuit (n+a), d.length ≤ 18*(a+2)^4*c.length ∧
      ∀ (ψ : Space (n+a)) (t : Bits a), split (flat n a) (run d ψ) t =
        if t = u then run c (split (flat n a) ψ t) else split (flat n a) ψ t := by
  induction c with
  | nil =>
    refine ⟨[],by simp,?_⟩
    intro ψ t
    split_ifs <;> rfl
  | cons g c ih =>
    obtain ⟨d,hd,h⟩ := ih
    obtain ⟨p,hp,h'⟩ := select_gate u g
    refine ⟨p ++ d, ?_, ?_⟩
    · rw [List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    · intro ψ t
      rw [run_append,h,h']
      split_ifs <;> rfl

theorem compile_on (c : Bits a → Circuit n) (hc : ∀ i, (c i).length ≤ K)
    (s : Finset (Bits a)) :
    ∃ d : Circuit (n+a), d.length ≤ s.card * (18*(a+2)^4*K) ∧
      ∀ (ψ : Space (n+a)) (t : Bits a), split (flat n a) (run d ψ) t =
        if t ∈ s then run (c t) (split (flat n a) ψ t) else split (flat n a) ψ t := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨[],by simp,?_⟩
    intro ψ t
    rw [if_neg (Finset.notMem_empty t)]
    rfl
  | @insert i s hi ih =>
    obtain ⟨d,hd,h⟩ := ih
    obtain ⟨p,hp,h'⟩ := select_circuit i (c i)
    refine ⟨d ++ p,?_,?_⟩
    · rw [List.length_append,Finset.card_insert_of_notMem hi,Nat.add_mul,Nat.one_mul]
      exact Nat.add_le_add hd (hp.trans (Nat.mul_le_mul_left _ (hc i)))
    · intro ψ t
      rw [run_append,h',h]
      by_cases ht : t = i <;> simp [ht,hi]

/-- Coherent selection of arbitrary gate lists, with no work bits. -/
theorem compile (c : Bits a → Circuit n) (hc : ∀ i, (c i).length ≤ K) :
    ∃ d : Circuit (n+a), d.length ≤ 2^a * (18*(a+2)^4*K) ∧
      run d = multiplex (flat n a) (fun i => run (c i)) := by
  obtain ⟨d,hd,h⟩ := compile_on c hc Finset.univ
  rw [Finset.card_univ,card_bits] at hd
  refine ⟨d,hd,?_⟩
  apply LinearIsometryEquiv.ext
  intro ψ
  apply (split (flat n a)).injective
  apply PiLp.ext
  intro t
  rw [h,if_pos (Finset.mem_univ _),multiplex_block]

end FourierSchur.MultiplexLinear

end
end

-- Pulse Average
section

/-! # Appendix H.1. Averaging an actual wire comparison over the grid
One measurable bad region may cut across arbitrarily many cells. The
circuits are constant on each cell. Neither the comparison point nor its
good/bad bit appears on the input wires.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.PulseAverage
open MeasureTheory hiding average
open PulseGrid PulseCoordinate Finset
open scoped Classical
variable {M E F : Type} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {N : ℕ} [NeZero N]

omit [DecidableEq M] in
theorem avg_map (A : E →L[ℂ] F) (v : Field M E) (z : M → ZMod N) :
    A (average v z) = average (fun x => A (v x)) z := by
  rw [average,average,← Complex.coe_smul,← Complex.coe_smul,map_smul,
    A.integral_comp_comm (on_cube (Lp.memLp v) z)]

omit [DecidableEq M] in
theorem cell_cost (A B : E →L[ℂ] F) (v w : Field M E) (z : M → ZMod N)
    {f : (M → ℝ) → ℝ} (hf : Integrable f volume)
    (hb : ∀ᵐ x ∂volume, x ∈ cube z → ‖A (v x) - B (w x)‖^2 ≤ f x) :
    ‖A (average v z) - B (average w z)‖^2 ≤ ∫ x in cube z, f x := by
  have hv := (Lp.memLp v).continuousLinearMap_comp A
  have hw := (Lp.memLp w).continuousLinearMap_comp B
  have he : MemLp (fun x => A (v x) - B (w x)) 2 volume := hv.sub hw
  have hi : Integrable (fun x => ‖A (v x) - B (w x)‖^2) volume := by
    apply MemLp.integrable_norm_pow (p:=2) _ (by decide)
    simpa using he
  have hu : A (average v z) - B (average w z) =
      average (fun x => A (v x) - B (w x)) z := by
    rw [avg_map,avg_map,average,average,average,integral_sub (on_cube hv z) (on_cube hw z),
      smul_sub]
  rw [hu]
  refine (cube_bound he z).trans (integral_mono_ae hi.integrableOn hf.integrableOn ?_)
  exact (ae_restrict_iff' (cube_measurable z)).mpr hb

theorem average_bound (A B : (M → ZMod N) → E →L[ℂ] F) (v w : Field M E)
    {S : Set (M → ℝ)} (hs : MeasurableSet S) (δ : ℝ)
    (ha : ∀ z x, ‖A z x‖ = ‖x‖) (hb : ∀ z x, ‖B z x‖ = ‖x‖)
    (he : ∀ᵐ x ∂volume, ‖w x‖ = ‖v x‖)
    (hgood : ∀ z, ∀ᵐ x ∂volume, x ∈ cube z → x ∉ S →
      ‖A z (v x) - B z (w x)‖^2 ≤ ‖v x‖^2 * δ^2) :
    ∑ z, ‖A z (average v z) - B z (average w z)‖^2 ≤
      ‖v‖^2 * δ^2 + 4 * ‖cutMap hs v‖^2 := by
  let y := cutMap hs v
  let f := fun x => ‖v x‖^2 * δ^2 + 4 * ‖y x‖^2
  have hi (u : Field M E) : Integrable (fun x => ‖u x‖^2) volume := by
    apply MemLp.integrable_norm_pow (p:=2) _ (by decide)
    simpa using Lp.memLp u
  have hf : Integrable f volume := ((hi v).mul_const _).add ((hi y).const_mul _)
  have hcost (z : M → ZMod N) : ‖A z (average v z) - B z (average w z)‖^2 ≤
      ∫ x in cube z, f x := by
    apply cell_cost _ _ _ _ _ hf
    filter_upwards [he,cut_ae hs v,hgood z] with x hx hy hg hc
    by_cases hm : x ∈ S
    · have ht := norm_sub_le (A z (v x)) (B z (w x))
      rw [ha,hb,hx,← two_mul] at ht
      change _ ≤ ‖v x‖^2 * δ^2 + 4 * ‖cutMap hs v x‖^2
      rw [hy,Set.indicator_of_mem hm]
      refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
      nlinarith [mul_nonneg (sq_nonneg ‖v x‖) (sq_nonneg δ)]
    · exact (hg hc hm).trans (le_add_of_nonneg_right (by positivity))
  refine (sum_le_sum (fun z _ => hcost z)).trans ?_
  rw [← integral_biUnion_finset univ (s:=cube) (fun _ _ => cube_measurable _)
    (fun _ _ _ _ => cube_disjoint) (fun _ _ => hf.integrableOn)]
  refine (setIntegral_le_integral hf (ae_of_all _ fun x => by unfold f; positivity)).trans_eq ?_
  unfold f
  rw [integral_add ((hi v).mul_const _) ((hi y).const_mul _),integral_mul_const,
    integral_const_mul,field_energy,field_energy]

end FourierSchur.PulseAverage

end
end

-- C Build Blank Pad
section

/-! Identity sites, including intervals with zero active variables.
We permit any finite number of lanes per site. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildBlank
open Interpolation CFourRoute Matrix Finset
variable {m n : ℕ}

variable {X Y : Type} {B : ℝ}

def pad (M : Matrix X X ℝ) (Y : Type) [DecidableEq Y] : Matrix (X ⊕ Y) (X ⊕ Y) ℝ :=
  fromBlocks M 0 0 1

theorem pad_mulVec [Fintype X] (M : Matrix X X ℝ) (Y : Type) [Fintype Y] [DecidableEq Y]
    (v : X ⊕ Y → ℝ) :
    pad M Y *ᵥ v = Sum.elim (M *ᵥ (v ∘ Sum.inl)) (v ∘ Sum.inr) := by
  rw [pad,fromBlocks_mulVec,zero_mulVec,zero_mulVec,one_mulVec,add_zero,zero_add]

theorem pad_bound [Fintype X] {M : Matrix X X ℝ} (hB : 1 ≤ B)
    (h : EuclideanLE M B) (Y : Type) [Fintype Y] [DecidableEq Y] :
    EuclideanLE (pad M Y) B := by
  refine ⟨h.1,fun v => ?_⟩
  rw [pad_mulVec,Fintype.sum_sum_type,Fintype.sum_sum_type,mul_add]
  refine add_le_add (h.2 (v ∘ Sum.inl)) ?_
  exact le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _) (one_le_pow₀ hB)

theorem pad_inverse [Fintype X] [DecidableEq X] {M : Matrix X X ℝ}
    (h : IsUnit M.det) (Y : Type) [Fintype Y] [DecidableEq Y] :
    pad M Y * pad M⁻¹ Y = 1 := by
  rw [pad,pad,fromBlocks_multiply,mul_nonsing_inv _ h]
  simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,add_zero,zero_add,fromBlocks_one]

theorem pad_bounds [Fintype X] [DecidableEq X] {M : Matrix X X ℝ}
    (hB : 1 ≤ B) (h : Bounds M B) (Y : Type) [Fintype Y] [DecidableEq Y] :
    Bounds (pad M Y) B := by
  have hI := pad_inverse h.1 Y
  refine ⟨isUnit_det_of_right_inverse hI,pad_bound hB h.2.1 Y,?_⟩
  rw [inv_eq_right_inv hI]
  exact pad_bound hB h.2.2 Y

variable {ι : Type} (e : Fin m → Fin n)

def active (J : Finset (Fin n)) := univ.filter (fun i => e i ∈ J)

def blanks (J : Finset (Fin n)) := J.filter (fun i => i ∉ Set.range e)

theorem active_mem (J : Finset (Fin n)) (i : Fin m) :
    i ∈ active e J ↔ e i ∈ J := by simp [active]

theorem active_interval (he : StrictMono e) {J : Finset (Fin n)} (hJ : Interval J) :
    Interval (active e J) := by
  intro i hi k hk j h₁ h₂
  rw [active_mem] at hi hk ⊢
  exact hJ _ hi _ hk _ (he.monotone h₁) (he.monotone h₂)

def locate (i : Fin n) : Option (Fin m) :=
  if h : i ∈ Set.range e then some h.choose else none

theorem locate_hit (he : Function.Injective e) (i : Fin m) : locate e (e i) = some i := by
  have h : e i ∈ Set.range e := Set.mem_range_self _
  rw [locate,dif_pos h,he h.choose_spec]

theorem locate_miss (J : Finset (Fin n)) (i : blanks e J) : locate e i.val = none :=
  dif_neg (mem_filter.mp i.property).2

def restrict (M : Matrix (Fin m × ι) (Fin m × ι) ℝ) (J : Finset (Fin m)) :
    Matrix (J × ι) (J × ι) ℝ :=
  M.submatrix (fun x => (x.1.val,x.2)) (fun x => (x.1.val,x.2))

def enlarged [DecidableEq ι] (M : Matrix (Fin m × ι) (Fin m × ι) ℝ) :
    Matrix (Fin n × ι) (Fin n × ι) ℝ :=
  Matrix.of fun x y =>
    match locate e x.1,locate e y.1 with
    | some i,some j => M (i,x.2) (j,y.2)
    | none,none => if x = y then 1 else 0
    | _,_ => 0

abbrev PadIndex (J : Finset (Fin n)) (ι : Type) :=
  (↥(active e J) × ι) ⊕ (↥(blanks e J) × ι)

def placePad (J : Finset (Fin n)) : PadIndex e J ι → J × ι
  | .inl x => (⟨e x.1.val,(active_mem e J _).mp x.1.property⟩,x.2)
  | .inr x => (⟨x.1.val,(mem_filter.mp x.1.property).1⟩,x.2)

theorem placePad_bijective (he : Function.Injective e) (J : Finset (Fin n)) :
    Function.Bijective (placePad (ι := ι) e J) := by
  constructor
  · rintro (⟨i,u⟩|⟨i,u⟩) (⟨j,v⟩|⟨j,v⟩) h
    · have h₁ : e i.val = e j.val := congrArg (fun x => x.1.val) h
      exact congrArg Sum.inl (Prod.ext (Subtype.ext (he h₁)) (congrArg (fun x : J × ι => x.2) h))
    · exact ((mem_filter.mp j.property).2 ⟨i.val,congrArg (fun x => x.1.val) h⟩).elim
    · exact ((mem_filter.mp i.property).2 ⟨j.val,congrArg (fun x => x.1.val) h.symm⟩).elim
    · have h₁ : i.val = j.val := congrArg (fun x => x.1.val) h
      exact congrArg Sum.inr (Prod.ext (Subtype.ext h₁) (congrArg (fun x : J × ι => x.2) h))
  · rintro ⟨⟨i,hi⟩,u⟩
    by_cases h : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := h
      exact ⟨.inl (⟨j,(active_mem e J j).mpr hi⟩,u),rfl⟩
    · exact ⟨.inr (⟨i,mem_filter.mpr ⟨hi,h⟩⟩,u),rfl⟩

def paddedLayout (he : Function.Injective e) (J : Finset (Fin n)) (ι : Type) :
    PadIndex e J ι ≃ J × ι :=
  Equiv.ofBijective _ (placePad_bijective e he J)

theorem padded_restrict [DecidableEq ι] (he : Function.Injective e)
    (M : Matrix (Fin m × ι) (Fin m × ι) ℝ) (J : Finset (Fin n)) :
    (restrict (enlarged e M) J).submatrix (paddedLayout e he J ι) (paddedLayout e he J ι) =
      pad (restrict M (active e J)) (↥(blanks e J) × ι) := by
  change (restrict _ _).submatrix (placePad e J) (placePad e J) = _
  ext x y
  rcases x with (⟨i,u⟩|⟨i,u⟩) <;> rcases y with (⟨j,v⟩|⟨j,v⟩) <;>
    simp [restrict,placePad,enlarged,locate_hit e he,locate_miss,pad,
      Matrix.one_apply,Prod.ext_iff]

end FourierSchur.CBuildBlank

end
end

-- C Build Blank Sum
section

/-! Independent lists can have different lengths, including empty
intersections with a selected interval. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildBlank
open Interpolation CFourRoute Matrix Finset
variable {m n : ℕ}

variable {K Y : Type} {V : K → Type} {B : ℝ}
variable [Fintype K] [DecidableEq K] [∀ k, Fintype (V k)]

theorem diagonal_action (A : ∀ k, Matrix (V k) (V k) ℝ) (v : (Σ k, V k) → ℝ)
    (k : K) (i : V k) :
    (blockDiagonal' A *ᵥ v) ⟨k,i⟩ = (A k *ᵥ (fun j => v ⟨k,j⟩)) i := by
  simp only [mulVec,dotProduct,← Finset.univ_sigma_univ,Finset.sum_sigma]
  rw [sum_eq_single k]
  · simp [blockDiagonal'_apply_eq]
  · intro j _ hj
    simp [blockDiagonal'_apply_ne _ _ _ hj.symm]
  · simp

theorem diagonal_bound (A : ∀ k, Matrix (V k) (V k) ℝ) (hB : 0 ≤ B)
    (h : ∀ k, EuclideanLE (A k) B) : EuclideanLE (blockDiagonal' A) B := by
  refine ⟨hB,fun v => ?_⟩
  simp only [← Finset.univ_sigma_univ,Finset.sum_sigma,diagonal_action]
  rw [Finset.mul_sum]
  exact sum_le_sum fun k _ => (h k).2 (fun j => v ⟨k,j⟩)

omit [Fintype K] [∀ k, Fintype (V k)] in
theorem diagonal_pointwise (A : ∀ k, Matrix (V k) (V k) ℝ) (hB : 0 ≤ B)
    (h : ∀ k i j, |A k i j| ≤ B) (i j : Σ k, V k) : |blockDiagonal' A i j| ≤ B := by
  obtain ⟨k,i⟩ := i
  obtain ⟨l,j⟩ := j
  by_cases hk : k = l
  · subst l
    rw [blockDiagonal'_apply_eq]
    exact h _ _ _
  · rw [blockDiagonal'_apply_ne _ _ _ hk,abs_zero]
    exact hB

variable [∀ k, DecidableEq (V k)] [Fintype Y] [DecidableEq Y]

theorem diagonal_inv (A : ∀ k, Matrix (V k) (V k) ℝ) (h : ∀ k, IsUnit (A k).det) :
    IsUnit (blockDiagonal' A).det ∧
    (blockDiagonal' A)⁻¹ = blockDiagonal' (fun k => (A k)⁻¹) := by
  have he : blockDiagonal' A * blockDiagonal' (fun k => (A k)⁻¹) = 1 := by
    rw [← blockDiagonal'_mul]
    simp only [fun k => mul_nonsing_inv (A k) (h k)]
    exact blockDiagonal'_one
  exact ⟨isUnit_det_of_right_inverse he,inv_eq_right_inv he⟩

theorem assembled_inv (A : ∀ k, Matrix (V k) (V k) ℝ) (M : Matrix Y Y ℝ)
    (e : (Σ k, V k) ≃ Y) (he : M.submatrix e e = blockDiagonal' A)
    (h : ∀ k, IsUnit (A k).det) :
    IsUnit M.det ∧ (M⁻¹).submatrix e e = blockDiagonal' (fun k => (A k)⁻¹) := by
  obtain ⟨hu,hD⟩ := diagonal_inv A h
  obtain ⟨hm,hi⟩ := unlayout e he hu
  exact ⟨hm,hi.trans hD⟩

theorem assembled_bounds (A : ∀ k, Matrix (V k) (V k) ℝ) (M : Matrix Y Y ℝ)
    (e : (Σ k, V k) ≃ Y) (he : M.submatrix e e = blockDiagonal' A)
    (hB : 0 ≤ B) (h : ∀ k, Bounds (A k) B) : Bounds M B := by
  obtain ⟨hu,hD⟩ := assembled_inv A M e he (fun k => (h k).1)
  exact ⟨hu,unbound e he (diagonal_bound A hB fun k => (h k).2.1),
    unbound e hD (diagonal_bound _ hB fun k => (h k).2.2)⟩

end FourierSchur.CBuildBlank

end
end

-- C Four Log
section

/-! Evaluating the truncated logarithms from the same dyadic grouping
at unit input. The expansion uses no power higher than degree 100L. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourLog
open Interpolation CFourKernel CFourSlots CFourNumeric Finset

variable {m L : ℕ} (A : Sites m L)

def key (i j : Fin m) : Bool × Code L := (dir i j,slot A (dir i j) i j)

def members (i : Fin m) (p : Bool × Code L) :=
  (univ.erase i).filter fun j => key A i j = p

def unit (i : Fin m) (p : Bool × Code L) (a : ℕ) :=
  moment (fun j => (A.tick p.1 j:ℝ)) (fun _ => 1) (members A i p) a

def evaluate (i : Fin m) (s : ℝ) (p : Bool × Code L) :=
  let j := rep A p.1 i p.2
  let d := gap A p.1 i j s
  let l := lower A p.1 i j
  Real.log d * unit A i p 0 -
    ∑ k ∈ range (degree L), (∑ a ∈ range (k+2),
      ((-l)^(k+1-a)*((k+1).choose a:ℝ)/d^(k+1))*unit A i p a)/(k+1)

theorem location (i : Fin m) (p : Bool × Code L) {j : Fin m} (hj : j ∈ members A i p) :
    p.1 = dir i j ∧ lower A p.1 i (rep A p.1 i p.2) = lower A p.1 i j := by
  obtain ⟨h,hp⟩ := mem_filter.mp hj
  subst p
  exact ⟨rfl,rep_lower A (rank_lt.mpr ⟨(mem_erase.mp h).1,rfl⟩)⟩

theorem bucket_sum (i : Fin m) (s : ℝ) (p : Bool × Code L) :
    evaluate A i s p = ∑ j ∈ members A i p, logarithm A i s j := by
  let l := lower A p.1 i (rep A p.1 i p.2)
  let d := gap A p.1 i (rep A p.1 i p.2) s
  let t := fun j => (A.tick p.1 j:ℝ)
  have hm (k : ℕ) :
      (∑ a ∈ range (k+2),
        ((-l)^(k+1-a)*((k+1).choose a:ℝ)/d^(k+1))*unit A i p a) =
      ∑ j ∈ members A i p, ((t j-l)/d)^(k+1) := by
    simpa only [mul_one,unit] using! (local_power t (fun _ => 1) (members A i p) l d (k+1)).symm
  have h₀ : unit A i p 0 = (members A i p).card := by simp [unit,moment]
  change Real.log d * unit A i p 0 -
    (∑ k ∈ range (degree L), (∑ a ∈ range (k+2),
      ((-l)^(k+1-a)*((k+1).choose a:ℝ)/d^(k+1))*unit A i p a)/(k+1)) = _
  simp_rw [hm,div_eq_mul_inv,Finset.sum_mul]
  rw [sum_comm,h₀,mul_comm,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hb,hl⟩ := location A i p hj
  unfold t l d gap
  rw [hl,hb]
  simp only [logarithm,fraction,gap,degree,div_eq_mul_inv]

theorem grouped (i : Fin m) (s : ℝ) :
    (∑ p, (evaluate A i s p - evaluate A i 0 p)) = logSum A i s := by
  unfold logSum
  rw [← sum_fiberwise (univ.erase i) (key A i)]
  apply sum_congr rfl
  intro p _
  rw [bucket_sum,bucket_sum,← sum_sub_distrib]
  rfl

theorem degree_bound {k a : ℕ} (hk : k ∈ range (degree L)) (ha : a ∈ range (k+2)) :
    a ≤ degree L := by
  simp only [mem_range] at hk ha
  omega

theorem unit_bound (i : Fin m) (p : Bool × Code L) {a : ℕ} (ha : a ≤ degree L) :
    |unit A i p a| ≤ size L^(degree L+1) := by
  have h := one_size L
  unfold unit moment
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ members A i p, size L^(degree L) := by
      apply sum_le_sum
      intro j _
      have h₀ : (A.tick p.1 j:ℝ) ≤ size L := by unfold size; exact_mod_cast A.cap p.1 j
      rw [mul_one,abs_of_nonneg (by positivity)]
      exact (pow_le_pow_left₀ (by positivity) h₀ _).trans (pow_le_pow_right₀ h ha)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,pow_succ']
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hc : ((members A i p).card:ℝ) ≤ m := by
        exact_mod_cast (show (members A i p).card ≤ m by simpa using (members A i p).card_le_univ)
      linarith [A.count]

end FourierSchur.CFourLog

end
end

-- C Build Blank Band
section

/-! Packing consecutive independent lists in a single tridiagonal
system. The two outer coefficients of each list are set to zero. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildBlank
open Interpolation CFourRoute Matrix Finset
variable {m n : ℕ}

open COneLaw CTwoSystem
variable {ι : Type} (s : Lists m n)

abbrev Bands (ι : Type) := ∀ b, Band (s.len b) ι

def cut (J : Finset (Fin m)) (b : Fin s.count) :=
  univ.filter (fun i : Fin (s.len b) => s.ix ⟨b,i⟩ ∈ J)

theorem cut_mem (J : Finset (Fin m)) (b : Fin s.count) (i : Fin (s.len b)) :
    i ∈ cut s J b ↔ s.ix ⟨b,i⟩ ∈ J := by simp [cut]

theorem cut_interval {J : Finset (Fin m)} (hJ : Interval J) (b : Fin s.count) :
    Interval (cut s J b) := by
  intro i hi k hk j h₁ h₂
  rw [cut_mem] at hi hk ⊢
  exact hJ _ hi _ hk _ ((s.ix_mono b).monotone h₁) ((s.ix_mono b).monotone h₂)

theorem cut_univ (b : Fin s.count) : cut s univ b = univ := by
  ext i
  simp [cut]

theorem cut_Ici (b : Fin s.count) (i : Fin (s.len b)) :
    cut s (Ici (s.ix ⟨b,i⟩)) b = Ici i := by
  ext j
  rw [cut_mem,mem_Ici,mem_Ici]
  exact (s.ix_mono b).le_iff_le

variable (A : Bands s ι)

def fuse : Band m ι where
  diag i := (A (s.ix.symm i).1).diag (s.ix.symm i).2
  lo i := if (s.ix.symm i).2.val = 0 then 0 else (A (s.ix.symm i).1).lo (s.ix.symm i).2
  hi i := if (s.ix.symm i).2.val+1 = s.len (s.ix.symm i).1 then 0
    else (A (s.ix.symm i).1).hi (s.ix.symm i).2

theorem fuse_diag (b : Fin s.count) (i : Fin (s.len b)) (h : Option Bool) :
    (fuse s A).diag (s.ix ⟨b,i⟩) h = (A b).diag i h :=
  congrArg (fun x : (Σ b, Fin (s.len b)) => (A x.1).diag x.2 h)
    (s.ix.symm_apply_apply ⟨b,i⟩)

theorem fuse_lo (b : Fin s.count) (i : Fin (s.len b)) :
    (fuse s A).lo (s.ix ⟨b,i⟩) = if i.val = 0 then 0 else (A b).lo i :=
  congrArg (fun x : (Σ b, Fin (s.len b)) => if x.2.val = 0 then 0 else (A x.1).lo x.2)
    (s.ix.symm_apply_apply ⟨b,i⟩)

theorem fuse_hi (b : Fin s.count) (i : Fin (s.len b)) :
    (fuse s A).hi (s.ix ⟨b,i⟩) = if i.val+1 = s.len b then 0 else (A b).hi i :=
  congrArg (fun x : (Σ b, Fin (s.len b)) => if x.2.val+1 = s.len x.1 then 0 else (A x.1).hi x.2)
    (s.ix.symm_apply_apply ⟨b,i⟩)

theorem entry_same (p : Bits m) (U : Finset (Fin m)) (b : Fin s.count) (i j : Fin (s.len b)) :
    entry (fuse s A) p U (s.ix ⟨b,i⟩) (s.ix ⟨b,j⟩) =
      entry (A b) (s.read p b) (cut s U b) i j := by
  have he : s.ix ⟨b,i⟩ = s.ix ⟨b,j⟩ ↔ i = j := (s.ix_mono b).injective.eq_iff
  simp only [entry,he]
  split
  · simp only [CTwoSystem.diagonal,fuse_diag,cut_mem,Lists.read_ix]
  · rw [s.ix_order,s.ix_order,fuse_lo,fuse_hi]
    split_ifs <;> first | rfl | omega

theorem entry_diff (p : Bits m) (U : Finset (Fin m)) {b c : Fin s.count} (h : b ≠ c)
    (i : Fin (s.len b)) (j : Fin (s.len c)) :
    entry (fuse s A) p U (s.ix ⟨b,i⟩) (s.ix ⟨c,j⟩) = 0 := by
  have hn (x : Fin (s.len b)) : s.ix ⟨b,x⟩ ≠ s.ix ⟨c,j⟩ :=
    fun he => h (congrArg Sigma.fst (s.ix.injective he))
  rw [entry,if_neg (hn i),fuse_lo,fuse_hi]
  split
  · rename_i he
    by_cases hi : i.val = 0
    · exact if_pos hi
    exfalso
    let x : Fin (s.len b) := ⟨i.val-1,by omega⟩
    apply hn x
    apply Fin.ext
    rw [s.ix_order]
    rw [s.ix_order b i] at he
    change _ + (i.val-1) = _
    omega
  · split
    · rename_i he
      by_cases hi : i.val+1 = s.len b
      · exact if_pos hi
      exfalso
      let x : Fin (s.len b) := ⟨i.val+1,by omega⟩
      apply hn x
      apply Fin.ext
      rw [s.ix_order]
      rw [s.ix_order b i] at he
      change _ + (i.val+1) = _
      omega
    · rfl

end FourierSchur.CBuildBlank

end
end

-- C Four Transfer
section

/-! C.4. Injection, transport, and local evaluation of the dyadic interpolation system.
All matrices retain the original site coordinates on restriction. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourTransfer
open Interpolation CFourKernel CFourPrincipal CFourPolynomial CFourNumeric Matrix Finset
open CFourCoeff CFourSlots CFourRoute CFourBlocks CFourSystem
variable {m L : ℕ}

abbrev Memory (J : Finset (Fin m)) (L : ℕ) := State J (Code L × Deg L)

variable (A : Sites m L) (J : Finset (Fin m))

def inject : Matrix (Memory J L) J ℝ :=
  of fun t j => if t.1 = j ∧ t.2.2.1 = none then power A t.2.1 j.val t.2.2.2 else 0

def direct : Matrix (Out J) J ℝ :=
  of fun i j => if j = i.1 then CFourCoeff.diagonal A i.1.val i.2 else 0

def read (i : Fin m) (c b : Bool) (s : Code L) (a : Deg L) : ℝ :=
  let j := rep A b i s
  if rank b j < rank b i then coeff A i c b j a else 0

def collect : Matrix (Out J) (Memory J L) ℝ :=
  of fun i t => if i.1 = t.1 then read A i.1.val i.2 t.2.1 t.2.2.1 t.2.2.2 else 0

theorem read_own (i : Fin m) (c b : Bool) (a : Deg L) :
    read A i c b none a = 0 := by
  have e := rep_slot A (b := b) (i := i) (j := i) le_rfl
  rw [own] at e
  have h : ¬rank b (rep A b i none) < rank b i := by
    rw [← CFourSlots.before A (rep_le A b i none)]
    exact not_not_intro e
  simp [read,h]

theorem read_previous (i : Fin m) (c b : Bool) {j : Fin m}
    (h : rank b j < rank b i) (a : Deg L) :
    read A i c b (slot A b i j) a = coeff A i c b j a := by
  simp only [read,if_pos (rep_before A h),coeff,raw,factor,gap,rep_lower A h]

theorem transported (i j : J) (b : Bool) (s : Code L) (a : Deg L) :
    (P (plan A (Deg L)) J * inject A J) (i,b,s,a) j =
      if rank b j.val ≤ rank b i.val ∧ s = slot A b i.val j.val
      then power A b j.val a else 0 := by
  rw [Matrix.mul_apply,sum_eq_single (j,b,none,a)]
  · have e : send A b i.val j.val none = slot A b i.val j.val ∨
        ¬rank b j.val ≤ rank b i.val := by
      by_cases h : rank b j.val ≤ rank b i.val
      · left
        simpa only [own] using send_slot A (k := j.val) le_rfl h
      · exact Or.inr h
    rcases e with he|hn
    · simp [P,CFourRoute.Path,inject,plan,he]
    · simp [P,CFourRoute.Path,inject,plan,hn]
  · rintro ⟨k,c,t,x⟩ _ hn
    by_cases h : k = j ∧ t = none
    · obtain ⟨rfl,rfl⟩ := h
      have hp : ¬CFourRoute.Path (plan A (Deg L)) (i,b,s,a) (k,c,none,x) := by
        rintro ⟨e,_,e'⟩
        have hb : b = c := e
        have hx : a = x := congrArg Prod.snd e'
        exact hn (by rw [hb,hx])
      simp [P,hp]
    · simp [inject,h]
  · simp

theorem contribution (i : J) (c : Bool) (j : J) (b : Bool) :
    (∑ s : Code L, ∑ a : Deg L, collect A J (i,c) (i,b,s,a) *
      (P (plan A (Deg L)) J * inject A J) (i,b,s,a) j) =
      if rank b j.val < rank b i.val then
        ∑ a, coeff A i.val c b j.val a * power A b j.val a else 0 := by
  simp_rw [transported]
  rw [sum_eq_single (slot A b i.val j.val)]
  · rcases lt_trichotomy (rank b j.val) (rank b i.val) with h|h|h
    · simp [collect,read_previous A _ _ _ h,h,h.le]
    · have e : i = j := Subtype.ext (rank_eq.mp h).symm
      subst i
      simp [collect,own,read_own]
    · simp [h.not_ge,h.not_gt]
  · intro s _ hs
    simp [hs]
  · simp

theorem shortened (i : J) (c : Bool) (j : J) :
    (collect A J * P (plan A (Deg L)) J * inject A J) (i,c) j =
      if j = i then 0 else
        ∑ a, coeff A i.val c (dir i.val j.val) j.val a * power A (dir i.val j.val) j.val a := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single i]
  · simp_rw [Fintype.sum_prod_type,contribution,rank_lt]
    by_cases he : j = i
    · subst j
      simp
    · have hn : j.val ≠ i.val := fun e => he (Subtype.ext e)
      simp [he,hn]
  · intro k _ hk
    simp [collect,Ne.symm hk]
  · simp

theorem response : direct A J + collect A J * P (plan A (Deg L)) J * inject A J =
    rowsOn J (rounded A) := by
  ext ⟨i,c⟩ j
  rw [Matrix.add_apply,shortened]
  by_cases h : j = i
  · subst i; simp [direct,rowsOn,rounded]
  · simp [direct,rowsOn,rounded,h]

end FourierSchur.CFourTransfer

end
end

-- C Two Stability
section

/-! # Backward error of the two rounded sweeps

A receiving diagonal block incurs at most two entrywise perturbations.
The operator norm here is the maximum absolute row sum. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.Operator Ring
namespace FourierSchur.CTwoStability
open CTwoSystem CFourPrincipal Interpolation Matrix
variable {m L : ℕ} {ι : Type} [Fintype ι]

structure Size (m : ℕ) (ι : Type) [Fintype ι] (L : ℕ) : Prop where
  pos : 0 < L
  card : ((m * Fintype.card ι : ℕ) : ℝ) ≤ scale L

theorem scale_ge (hL : 0 < L) : 2 ≤ scale L := by
  exact le_self_pow₀ (by norm_num) (by positivity : 7500*L^2 ≠ 0)

theorem precision_ge (L : ℕ) : scale L ^ 13 ≤ (2:ℝ) ^ precision L := by
  unfold scale precision
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem card_interval (hs : Size m ι L) (J : Finset (Fin m)) :
    (Fintype.card (J × ι) : ℝ) ≤ scale L := by
  rw [Fintype.card_prod,Fintype.card_coe]
  refine le_trans ?_ hs.card
  exact_mod_cast Nat.mul_le_mul_right (Fintype.card ι) (show J.card ≤ m by simpa using J.card_le_univ)

theorem card_lanes (hs : Size m ι L) (i : Fin m) :
    (Fintype.card ι : ℝ) ≤ scale L := by
  refine le_trans ?_ hs.card
  exact_mod_cast Nat.le_mul_of_pos_left (Fintype.card ι) (Nat.zero_lt_of_lt i.isLt)

theorem perturb_budget (hL : 0 < L) :
    scale L * (2 * ((2:ℝ)^precision L)⁻¹) ≤ 2/(scale L ^ 2)^6 := by
  have hp : 0 < scale L := by linarith [scale_ge hL]
  rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = 2 * scale L ^ 13 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (precision_ge L) (by norm_num)

variable [DecidableEq ι]

def adjust (J : Finset (Fin m)) (E : Fin m → Block ι) : Matrix (J × ι) (J × ι) ℝ :=
  Matrix.of fun i j => if i.1 = j.1 then E i.1.val i.2 j.2 else 0

def Small (L : ℕ) (E : Fin m → Block ι) (J : Finset (Fin m)) : Prop :=
  ∀ i ∈ J, ∀ a b, |E i a b| ≤ 2*((2:ℝ)^precision L)⁻¹

def perturbed (A : Band m ι) (p : Fin m → Bool) (U J : Finset (Fin m))
    (E : Fin m → Block ι) : Matrix (J × ι) (J × ι) ℝ :=
  full A p U J + adjust J E

theorem invertible {A : Band m ι} (h : Stable A L) (hs : Size m ι L) (p : Fin m → Bool)
    (U J : Finset (Fin m)) (hJ : CFourRoute.Interval J) {E : Fin m → Block ι} (he : Small L E J) :
    let H := perturbed A p U J E
    IsUnit H.det ∧ (∀ i j, |H⁻¹ i j| ≤ 2*(scale L)^2) ∧
    ∀ i j, |H⁻¹ i j - (full A p U J)⁻¹ i j| ≤ 4/((scale L)^2)^4 := by
  have hp := scale_ge hs.pos
  have hn : 0 ≤ scale L := by linarith
  have hB : 2 ≤ scale L^2 := by nlinarith
  obtain ⟨hu,_,hb⟩ := h.bound p U J hJ
  have hu' := (isUnit_iff_isUnit_det _).mpr hu
  have hb' : ‖(full A p U J)⁻¹ʳ‖ ≤ scale L^2 := by
    rw [← nonsing_inv_eq_ringInverse,sq]
    exact norm_bound hn hn (card_interval hs J) hb
  have hd : ‖adjust J E‖ ≤ 2/(scale L^2)^6 := by
    refine le_trans (norm_bound hn (by positivity) (card_interval hs J) ?_)
      (perturb_budget hs.pos)
    rintro ⟨i,a⟩ ⟨j,b⟩
    simp only [adjust,of_apply]
    split
    · exact he _ i.property _ _
    · rw [abs_zero]
      positivity
  obtain ⟨hu'',hb'',herr⟩ := rounding_resolvent hu' hb' hB hd
  rw [← nonsing_inv_eq_ringInverse] at hb''
  rw [← nonsing_inv_eq_ringInverse,← nonsing_inv_eq_ringInverse] at herr
  exact ⟨(isUnit_iff_isUnit_det _).mp hu'',entry_bound _ hb'',entry_bound _ herr⟩

theorem product_bound (hs : Size m ι L) (i : Fin m) {A P B : Block ι}
    (ha : ∀ u v, |A u v| ≤ scale L)
    (hp : ∀ u v, |P u v| ≤ 2*(scale L)^2)
    (hb : ∀ u v, |B u v| ≤ scale L) (u v : ι) :
    |(A * P * B) u v| ≤ (2:ℝ)^precision L := by
  have h := scale_ge hs.pos
  have hn : 0 ≤ scale L := by linarith
  have hc := card_lanes hs i
  have h₁ := CFourResolvent.mul_entry hc hn (by positivity) ha hp
  refine (CFourResolvent.mul_entry hc (by positivity) hn h₁ hb u v).trans ?_
  calc
    _ = 2 * (scale L)^6 := by ring
    _ ≤ (scale L)^7 := by rw [pow_succ' _ 6]; exact mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ (scale L)^13 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ _ := precision_ge L

end FourierSchur.CTwoStability

end
end
