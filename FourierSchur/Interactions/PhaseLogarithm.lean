import FourierSchur.CircuitPrimitives.CapacityInput
import FourierSchur.Hecke.InitialState
import FourierSchur.Hecke.SuccessiveMeasurements
import FourierSchur.QueryCircuits.QueryCapacityPackBase
import FourierSchur.Fourier.RestrictedTransform
import Mathlib.Analysis.Complex.Trigonometric
import FourierSchur.Interactions.TwoGroupCoupling
import Mathlib.LinearAlgebra.Matrix.Reindex
import FourierSchur.HarmonicAnalysis.PieriSpectrum
import FourierSchur.Uniformity.ReversibleEvaluation
import FourierSchur.CircuitPrimitives.TwistFlatChart

-- Phase Log Basis
section

/-!
# Lemma 6.3, identification of individual basis lines

Once the wrapping-tree vector and the prefix-invariance statements are
available, the identification of the real normalized columns with the
transported basis, up to phases, follows. No assumption on continuity
of the selected phases is made.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.PhaseLogBasis
open HeckeEncoding HeckeTensor PhaseLogHecke PhaseLogImage PhaseLogRigidity PhaseLogPrefix
open Transport Matrix Set

variable {k d : ℕ} {T : Realization k d}
  {S : ℂ → Matrix (Register k d) (Register k d) ℂ}

def transition (T : Realization k d) (S : ℂ → Matrix (Register k d) (Register k d) ℂ)
    (a : ℝ) := (atParameter T a)ᴴ * (S a * atParameter T 0)

theorem transition_zero (T : Realization k d) (hs : S 0 = 1) : transition T S 0 = 1 := by
  rw [transition,Complex.ofReal_zero,hs,Matrix.one_mul]
  exact PhaseLogHecke.isometry T 0

theorem transition_cont (T : Realization k d)
    (hs : ContinuousOn (fun a : ℝ => S a) (Icc (-1:ℝ) 0)) :
    ContinuousOn (transition T S) (Icc (-1:ℝ) 0) := by
  have hw : Continuous (fun a : Icc (-1:ℝ) 0 => atParameter T a) := by
    apply continuous_matrix
    intro i x
    have hu := continuousOn_iff_continuous_domRestrict.mp (PhaseTaylorHecke.W_continuous T x)
    exact (continuous_apply i).comp hu
  have hu : Continuous (fun a : Icc (-1:ℝ) 0 => S a.val) :=
    continuousOn_iff_continuous_domRestrict.mp hs
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact hw.matrix_conjTranspose.matrix_mul (hu.matrix_mul continuous_const)

theorem phase {α : Type*} [Fintype α] [DecidableEq α] (V : Matrix α α ℂ)
    (hu : Vᴴ * V = 1) (hd : ∀ x y, x ≠ y → V x y = 0) (y : α) :
    cis (Complex.arg (V y y)) = V y y := by
  have hh := congrArg (fun M => M y y) hu
  change (Vᴴ * V) y y = (1 : Matrix α α ℂ) y y at hh
  rw [Matrix.mul_apply,Finset.sum_eq_single y,Matrix.one_apply_eq,Matrix.conjTranspose_apply] at hh
  · have he := congrArg norm hh
    rw [norm_mul,norm_star,norm_one] at he
    have hn : ‖V y y‖ = 1 := by nlinarith [norm_nonneg (V y y)]
    simpa [cis,hn] using Complex.norm_mul_exp_arg_mul_I (V y y)
  · intro x _ hn
    rw [hd x y hn,mul_zero]
  · simp

/-- The wrapped seed, adjacent-generator stability and preservation of
    classical prefix types are the input from the geometric construction. -/
theorem identify (hs : ContinuousOn (fun a : ℝ => S a) (Icc (-1:ℝ) 0)) (h0 : S 0 = 1)
    (hu : ∀ a ∈ Icc (-1:ℝ) 0, (S a)ᴴ * S a = 1)
    (hw : ∀ a ∈ Icc (-1:ℝ) 0, Seed (Real.exp (-Real.pi*a)) (S a * atParameter T 0))
    (hg : ∀ a ∈ Icc (-1:ℝ) 0, Stable (Real.exp (-Real.pi*a)) (S a * atParameter T 0))
    (hp : ∀ a ∈ Icc (-1:ℝ) 0, PreservesPrefix T (Real.exp (-Real.pi*a)) (S a)) :
    CarriesLines T S := by
  have he (a : ℝ) (ha : a ∈ Icc (-1:ℝ) 0) :
      (transition T S a)ᴴ * transition T S a = 1 ∧
      atParameter T a * transition T S a = S a * atParameter T 0 :=
    image_identification T (Real.exp_pos _) (hg a ha) (hw a ha)
  have hd (a : ℝ) (ha : a ∈ Icc (-1:ℝ) 0) (x y : Labels k d) (hn : x ≠ y) :
      transition T S a x y = 0 :=
    diagonality (transition_cont T hs) (transition_zero T h0) (fun z hz => (he z hz).1)
      (fun b n c z hz => prefix_commutes (Real.exp_pos _) (hu z hz) (hp z hz) b n c)
      a ha hn
  intro a ha y
  refine ⟨Complex.arg (transition T S a y y),?_⟩
  rw [phase _ (he a ha).1 (hd a ha)]
  funext i
  change (S a * atParameter T 0) i y = transition T S a y y * atParameter T a i y
  rw [← (he a ha).2,Matrix.mul_apply,Finset.sum_eq_single y,mul_comm]
  · intro x _ hn
    rw [hd a ha x y hn,mul_zero]
  · simp

end FourierSchur.PhaseLogBasis

end
end

-- Grid Seed Power
section

/-! # G.3. Explicit uniform exponents for the seed estimates -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridSeed
open Pulse
variable {ι : Type*} {L c : ℕ} {D P M : ℝ}

theorem seedBase_power (hL : 4 ≤ L) (hD : 1 ≤ D) (hP : 1 ≤ P)
    (hd : D ≤ (L:ℝ)^c) (hp : P ≤ (L:ℝ)^c) :
    seedBase L D P ≤ (L:ℝ)^(2*c+21) := by
  have h₀ : (4:ℝ) ≤ L := by exact_mod_cast hL
  have h₁ : (1:ℝ) ≤ L := by linarith
  have h₂ : (6:ℝ) ≤ (L:ℝ)^2 := by nlinarith
  have h₃ : ((4*L:ℕ)+1:ℝ) ≤ (L:ℝ)^3 := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (L:ℝ))]
  refine max_le (max_le (pow_le_pow_right₀ h₁ (by omega))
    (hp.trans (pow_le_pow_right₀ h₁ (by omega)))) ?_
  unfold budget leafCost markedCost
  calc
    _ = 6 * ((4*L:ℕ)+1:ℝ)^5 * (L:ℝ)^4 * D * P := by ring
    _ ≤ (L:ℝ)^2 * ((L:ℝ)^3)^5 * (L:ℝ)^4 * (L:ℝ)^c * (L:ℝ)^c := by gcongr
    _ = (L:ℝ)^(2*c+21) := by
      rw [← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add]
      congr 1
      omega

theorem linear_D_power (hL : 4 ≤ L) (l : List ι) (hl : (l.length:ℝ) ≤ (L:ℝ)^c) :
    8*l.length+1 ≤ (L:ℝ)^(c+2) := by
  have h₀ : (4:ℝ) ≤ L := by exact_mod_cast hL
  have h₁ : (1:ℝ) ≤ (L:ℝ)^c := one_le_pow₀ (by linarith)
  rw [pow_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (show (9:ℝ) ≤ (L:ℝ)^2 by nlinarith)
    (by positivity))
  linarith

theorem quartic_D_power (hL : 4 ≤ L) (l : List (ℝ × Pulse.Tree ι))
    (hl : (l.length:ℝ) ≤ (L:ℝ)^c) (hM : 1 ≤ M) (hm : M ≤ (L:ℝ)^c) :
    512*l.length*M+1 ≤ (L:ℝ)^(2*c+5) := by
  have h₀ : (4:ℝ) ≤ L := by exact_mod_cast hL
  have h₁ : (1:ℝ) ≤ (L:ℝ)^c := hM.trans hm
  have h₂ : (513:ℝ) ≤ (L:ℝ)^5 :=
    le_trans (by norm_num : (513:ℝ) ≤ (4:ℝ)^5) (pow_le_pow_left₀ (by norm_num) h₀ _)
  rw [pow_add,two_mul,pow_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have hp := mul_le_mul hl hm (by linarith) (by positivity)
  linarith [one_le_mul_of_one_le_of_one_le h₁ h₁]

theorem linear_base (hL : 4 ≤ L) (l : List ι) (hl : (l.length:ℝ) ≤ (L:ℝ)^c)
    (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^c) :
    seedBase L (8*l.length+1) P ≤ (L:ℝ)^(2*c+25) := by
  rw [show 2*c+25 = 2*(c+2)+21 by omega]
  exact seedBase_power hL (by simp) hP (linear_D_power hL l hl)
    (hp.trans (pow_le_pow_right₀ (by exact_mod_cast show 1 ≤ L by omega) (by omega)))

theorem quartic_base (hL : 4 ≤ L) (l : List (ℝ × Pulse.Tree ι))
    (hl : (l.length:ℝ) ≤ (L:ℝ)^c) (hM : 1 ≤ M) (hm : M ≤ (L:ℝ)^c) :
    seedBase L (512*l.length*M+1) 1 ≤ (L:ℝ)^(4*c+31) := by
  rw [show 4*c+31 = 2*(2*c+5)+21 by omega]
  exact seedBase_power hL (by simpa using (by positivity : 0 ≤ 512*l.length*M)) le_rfl
    (quartic_D_power hL l hl hM hm) (one_le_pow₀ (by exact_mod_cast show 1 ≤ L by omega))

end FourierSchur.GridSeed

end
end

-- Twist Tree Rotate
section

/-! # Lemma 6.3. Intertwining at a site rotation

The alphabet identity treats the two affected internal nodes.
Invariance under total matrix units moves the associator through every
ancestor, while disjointness handles all sibling subtrees.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.TwistTree
open Finset HilbertConnection MixedConnection TwistSites ConnectionCommute

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α] [Nonempty α]
  {d : S → Bool} {h : ℝ} {I : Finset α} {A B E : Finset S}
  {a b c : Site S} {X Y : Op (Space S α)} (t : Tree I)

theorem product_eval (hab : Disjoint A B) (hu : Product d A B h t X)
    (hc : c.Valid) (hs : Disjoint (A ∪ B) c.support) : Commute X (eval d h t c) := by
  induction c with
  | leaf | empty => exact Commute.one_right _
  | node l r il ir =>
    rw [Site.support_node,disjoint_union_right] at hs
    rw [Site.valid_node] at hc
    rw [eval]
    exact ((ir hc.2.1 hs.2).mul_right (il hc.1 hs.1)).mul_right
      (product_disjoint hab hc.2.2 hu (cut_product d h t hc.2.2)
        (.inr (disjoint_union_right.mpr hs)))

theorem rotation_formula {M : Type*} [Monoid M] {x y z u v w q f : M}
    (hx : Commute v x) (hf : v * w * f = u * q) :
    z * y * v * x * w * f = z * (y * x * u) * q := by
  rw [mul_assoc (z*y) v x,hx.eq]
  simp only [mul_assoc] at hf ⊢
  rw [hf]

theorem rotate (ha : ((a.node b).node c).Valid)
    (hf : reassociate d a.support b.support c.support I h X) :
    eval d h t (a.node (b.node c)) * X = eval d h t ((a.node b).node c) := by
  rw [Site.valid_node,Site.valid_node,Site.support_node,disjoint_union_left] at ha
  obtain ⟨⟨ha,hb,hab⟩,hc,hac,hbc⟩ := ha
  have hw := cut_product d h t (disjoint_union_right.mpr ⟨hab,hac⟩)
  have ht := cut_product d h t (disjoint_union_left.mpr ⟨hac,hbc⟩)
  have hu := cut_product d h t hab
  have hv := cut_product d h t hbc
  rw [eval,eval,eval,eval,Site.support_node,Site.support_node]
  exact rotation_formula (product_eval t hbc hv ha (disjoint_union_left.mpr ⟨hab.symm,hac.symm⟩))
    (alphabet hab hac hbc hf hu hv hw ht)

theorem motion_cut (hm : Motion d I h E X) (hab : Disjoint A B)
    (hs : E ⊆ A ∨ E ⊆ B) : Commute (cut d h t A B) X := by
  refine Commute.symm (hm.commutes fun huv _ hvr he hf => ?_)
  exact (ancestor huv hvr hab hf (cut_product d h t hab)
    (hs.imp (fun e => he.trans e) (fun e => he.trans e)) (Subset.refl _)).symm

theorem motion_eval (hm : Motion d I h E X) (hc : c.Valid) (hs : Disjoint c.support E) :
    Commute (eval d h t c) X := by
  induction c with
  | leaf | empty => exact Commute.one_left _
  | node l r il ir =>
    rw [Site.valid_node] at hc
    rw [Site.support_node] at hs
    have hroot : Commute (cut d h t l.support r.support) X := by
      refine Commute.symm (hm.commutes fun _ _ _ he hf => ?_)
      exact (product_phi hc.2.2 (cut_product d h t hc.2.2) hf (.inr (hs.mono_right he))).symm
    rw [disjoint_union_left] at hs
    rw [eval]
    exact ((ir hc.2.1 hs.2).mul_left (il hc.1 hs.1)).mul_left hroot

theorem lift_left_eq {M : Type*} [Monoid M] {a b x w : M} (y : M)
    (hw : Commute w x) (hb : b*x = a) : y*b*w*x = y*a*w := by
  rw [mul_assoc (y*b) w x,hw.eq,← mul_assoc (y*b) x w,mul_assoc y b x,hb]

theorem lift_right_eq {M : Type*} [Monoid M] {a b x w y : M}
    (hw : Commute w x) (hy : Commute y x) (hb : b*x = a) : b*y*w*x = a*y*w := by
  rw [mul_assoc (b*y) w x,hw.eq,← mul_assoc (b*y) x w,mul_assoc b y x,hy.eq,← mul_assoc b x y,hb]

theorem Move.correct (hm : Move d I h a b X) (ha : a.Valid) :
    eval d h t b * X = eval d h t a := by
  induction hm with
  | refl => exact mul_one _
  | blankL => rw [mul_one,eval_empty_left]
  | blankR => rw [mul_one,eval_empty_right]
  | rotate hf => exact TwistTree.rotate t ha hf
  | rev m ih =>
    have hv := m.rev.valid ha
    rw [← ih hv,mul_assoc,Unitary.mul_star_self_of_mem (m.motion hv).unitary,mul_one]
  | trans m _ ih jh =>
    rw [← mul_assoc,jh (m.valid ha),ih ha]
  | left m c ih =>
    rw [Site.valid_node] at ha
    have hw := motion_cut t (m.motion ha.1) ha.2.2 (.inl (Subset.refl _))
    rw [eval,eval,← m.support]
    exact lift_left_eq _ hw (ih ha.1)
  | right m c ih =>
    rw [Site.valid_node] at ha
    have hw := motion_cut t (m.motion ha.2.1) ha.2.2 (.inr (Subset.refl _))
    have hc := motion_eval t (m.motion ha.2.1) ha.1 ha.2.2
    rw [eval,eval,← m.support]
    exact lift_right_eq hw hc (ih ha.2.1)

end FourierSchur.TwistTree

end
end

-- Phase Log Sectors
section

/-!
# From classical prefix shapes to individual phase lines

Only preservation of the classical shape of each prefix is needed.
The condition is on adjacent Hecke generators, before selecting any
individual basis lines, and implies the full-image stability as well.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.PhaseLogSectors
open HeckeTensor HeckeEncoding PhaseLogHecke PhaseLogImage PhaseLogRigidity PhaseLogJucys
open PhaseLogPrefix Matrix Set

variable {k d : ℕ} {t : ℝ} {T : Realization k d}

def diagram (b : Bool) (n : ℕ) (x : Labels k d) : Finset (Fin k × Fin k) :=
  (Finset.univ.filter (fun i : Fin k => i.val < n)).image
    (fun i => ((tableau b x).val.symm i).val)

theorem sum_content (b : Bool) (n : ℕ) (x : Labels k d) :
    statistic b n x = ∑ c ∈ diagram b n x, ((c.2.val : ℤ) - c.1.val) := by
  unfold statistic diagram
  rw [Finset.sum_image,Finset.sum_filter]
  · rfl
  · intro i _ j _ he
    exact (tableau b x).val.symm.injective (Subtype.ext he)

def Sectors (t : ℝ) (A : Matrix (Register k d) (Labels k d) ℂ) : Prop :=
  ∀ b n, ∀ u : ℕ, u+1 < n → ∃ C : Matrix (Labels k d) (Labels k d) ℂ,
    side b (family t k d u) * A = A * C ∧
    ∀ x y, diagram b n x ≠ diagram b n y → C x y = 0

theorem stable {A : Matrix (Register k d) (Labels k d) ℂ} (hu : Aᴴ * A = 1)
    (hg : Sectors t A) : Stable t A := by
  intro u x hx
  obtain ⟨C,he,_⟩ := hg false (u+2) u (by omega)
  change left (family t k d u) * A = A * C at he
  have h (z : Labels k d → ℂ) : Belongs A (A *ᵥ z) := by
    rw [Belongs,Matrix.mulVec_mulVec z Aᴴ A,hu,Matrix.one_mulVec]
  change A *ᵥ (Aᴴ *ᵥ x) = x at hx
  rw [← hx,Matrix.mulVec_mulVec,he,← Matrix.mulVec_mulVec]
  exact h _

theorem preserves {A : Matrix (Register k d) (Labels k d) ℂ} (hu : Aᴴ * A = 1)
    (hg : Sectors t A) (b : Bool) (n : ℕ) (c : ℤ) (u : ℕ) (hn : u+1 < n) :
    Commute (A * proj k d b n c * Aᴴ) (side b (family t k d u)) := by
  let G := side b (family t k d u)
  let P := proj k d b n c
  obtain ⟨C,he,hc⟩ := hg b n u hn
  change G * A = A * C at he
  have hs : Gᴴ = G := side_star _ _ (family_star _ _ _ _)
  have hadj : Aᴴ * G = Cᴴ * Aᴴ := by
    have h := congrArg Matrix.conjTranspose he
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hs] at h
    exact h
  have hc' : Cᴴ = C := by
    have h := congrArg (Aᴴ * ·) he
    change Aᴴ * (G * A) = Aᴴ * (A * C) at h
    rw [← Matrix.mul_assoc,hadj,Matrix.mul_assoc,hu,Matrix.mul_one,← Matrix.mul_assoc,
      hu,Matrix.one_mul] at h
    exact h
  have hpc : P * C = C * P := by
    ext x y
    rw [show P = diagonal (indicator b n c) from rfl,Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases h : diagram b n x = diagram b n y
    · simp only [PhaseLogRigidity.indicator,sum_content,h,mul_comm]
    · rw [hc x y h,mul_zero,zero_mul]
  change A * P * Aᴴ * G = G * (A * P * Aᴴ)
  rw [Matrix.mul_assoc,hadj,hc',← Matrix.mul_assoc,Matrix.mul_assoc A P,hpc,
    ← Matrix.mul_assoc A C,← he]
  simp only [Matrix.mul_assoc]

theorem pullback {ι : Type*} [Fintype ι] [DecidableEq ι] {P S G : Matrix ι ι ℂ}
    (hu : Sᴴ * S = 1) (hp : Commute (S * P * Sᴴ) G) : Commute P (Sᴴ * G * S) := by
  have he := congrArg (fun M => Sᴴ * M * S) hp.eq
  change Sᴴ * (S * P * Sᴴ * G) * S = Sᴴ * (G * (S * P * Sᴴ)) * S at he
  rw [← Matrix.mul_assoc Sᴴ (S * P * Sᴴ),← Matrix.mul_assoc Sᴴ (S * P),
    ← Matrix.mul_assoc Sᴴ S,hu,Matrix.one_mul] at he
  change P * (Sᴴ * G * S) = (Sᴴ * G * S) * P
  simpa only [Matrix.mul_assoc,hu,Matrix.mul_one] using he

set_option maxHeartbeats 700000 in
theorem identify {S : ℂ → Matrix (Register k d) (Register k d) ℂ}
    (hs : ContinuousOn (fun a : ℝ => S a) (Icc (-1:ℝ) 0)) (h0 : S 0 = 1)
    (hu : ∀ a ∈ Icc (-1:ℝ) 0, (S a)ᴴ * S a = 1)
    (hw : ∀ a ∈ Icc (-1:ℝ) 0, Seed (Real.exp (-Real.pi*a)) (S a * atParameter T 0))
    (hg : ∀ a ∈ Icc (-1:ℝ) 0, Sectors (Real.exp (-Real.pi*a)) (S a * atParameter T 0)) :
    CarriesLines T S := by
  have hi (a : ℝ) (ha : a ∈ Icc (-1:ℝ) 0) :
      (S a * atParameter T 0)ᴴ * (S a * atParameter T 0) = 1 := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (S a)ᴴ,hu _ ha,Matrix.one_mul]
    exact PhaseLogHecke.isometry T 0
  refine PhaseLogBasis.identify hs h0 hu hw (fun a ha => stable (hi a ha) (hg a ha)) ?_
  intro a ha b n c u hn
  apply pullback (hu a ha)
  simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using
    preserves (hi a ha) (hg a ha) b n c u hn

open PhaseLogCalls PhaseLogInverse PhaseLogClean Transport
open scoped Matrix.Norms.L2Operator

/-- The analytic hypotheses of F.4 give continuity. The two geometric
    inputs replace all uses of the phase-line assertion in both directions. -/
theorem clean_change {A C K L h : ℝ} {r : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : ℂ → Matrix (Register k d) (Register k d) ℂ}
    {E : Matrix κ (Register k d) ℂ} {V : Query → Matrix κ κ ℂ}
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 1 ≤ L) (hk : 2 ≤ K) (hk' : K ≤ Real.exp (C*L))
    (hh : h ∈ Icc (-1:ℝ) 0)
    (hs : DifferentiableOn ℂ S (Ω K)) (hb : ∀ z ∈ Ω K, ‖S z‖ ≤ Real.exp (C*K^r))
    (hu : ∀ a ∈ Icc (-1:ℝ) 0, (S a)ᴴ * S a = 1) (hz : S 0 = 1)
    (hw : ∀ a ∈ Icc (-1:ℝ) 0, Seed (Real.exp (-Real.pi*a)) (S a * atParameter T 0))
    (hg : ∀ a ∈ Icc (-1:ℝ) 0, Sectors (Real.exp (-Real.pi*a)) (S a * atParameter T 0))
    (hj : Eᴴ * E = 1)
    (hp : Local (fun a : ℝ => S a) E V (Real.exp (-(A+countFactor A C r+3)*L))
      (schedule A C r L h) (atParameter T 0)) :
    let l := schedule A C r L h
    let X := E * atParameter T 0
    let Y := E * atParameter T h
    ‖(Matrix.toEuclideanLin (circuit V l * X - Y)).toContinuousLinearMap‖ ≤ Real.exp (-A*L) ∧
    ‖(Matrix.toEuclideanLin (circuit (reverseGate V) (backwards l) * Y - X)
      ).toContinuousLinearMap‖ ≤ Real.exp (-A*L) := by
  have hs' : ContinuousOn (fun a : ℝ => S a) (Icc (-1:ℝ) 0) :=
    hs.continuousOn.comp Complex.continuous_ofReal.continuousOn
      (fun _ ha => PhaseLog.omega_real (by linarith : 0 < K) ha)
  exact basis_change ha hc hl hk hk' hh hs hb hu hz (identify hs' hz hu hw hg) hj hp

end FourierSchur.PhaseLogSectors

end
end

-- Grid Seed Bridge
section

/-! # G.3. From the input data of (G.1) to the grid recursion and the Dyson equation -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridSeed
open Pulse FreeWords PowerSeries GridPrimitive
variable {ι : Type} {L d : ℕ} {ν B M P : ℝ}

theorem parameter_bounds (hν : 0 ≤ ν) : 0 < a ν ∧ |a ν| ≤ 1 := by
  have h : 0 < a ν := by unfold a; positivity
  rw [abs_of_pos h]
  exact ⟨h,div_le_one_of_le₀ (by linarith) (by positivity)⟩

def linearCoeffs (L : ℕ) (ν : ℝ) (c : ι → ℝ → ℝ → ℝ) (l : List ι)
    (n : ℕ) : GridSymbol.Field ι :=
  coeff n (linearA (a ν) (GridCutoff.g L) c l)

def quarticCoeffs (L : ℕ) (l : List (ℝ × Pulse.Tree ι)) (n : ℕ) : GridSymbol.Field ι :=
  coeff n (quarticA (a 0) (GridCutoff.g L) l)

theorem linear_spec (hL : 4 ≤ L) (hν : 0 ≤ ν)
    (l : List ι) (hl : (l.length:ℝ) ≤ (L:ℝ)^d)
    (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^d) (hB : (L:ℝ)^(2*d+25) ≤ B)
    (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hs : ∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 → ContDiff ℝ (4*L:ℕ) (f i m))
    (hc : ∀ i t θ, (c i t θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, GridSymbol.phase m θ * f i m t)
    (hb : ∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ p ≤ 4*L, ∀ t ∈ Set.Icc (-1:ℝ) 1,
      ‖iteratedDeriv p (f i m) t‖ ≤ P^(p+1)) :
    GridSymbol.SeedBounds L B (linearCoeffs L ν c l) ∧
    GridSymbol.Origin L ν (linearCoeffs L ν c l)
      (fun t => C (linearY l (fun i => c i t (ν*t))) * X^1) ∧
    ∀ t θ w : ℝ, (↑(run (pulseUnit L) (linearSeed (GridCutoff.g L) c l t θ
      (a ν+w) w)) : Jet ι L) = 1 + ((w^1*(a ν+w):ℝ):ℂ) •
        GridSymbol.total L (linearCoeffs L ν c l) t θ w := by
  obtain ⟨ha,ha'⟩ := parameter_bounds hν
  refine ⟨⟨amplitude_positive _ _ _ _ (by decide : 0 < 1),fun n hn _ =>
    linear_bound hL ha' l hP ((linear_base hL l hl hP hp).trans hB) c f hs hc hb n hn⟩,?_,?_⟩
  · intro t ht
    have hh := linear_constant (a ν) (GridCutoff.g L) c l ha t (ν*t)
    rw [GridCutoff.right L ht.1,Complex.ofReal_one,one_smul] at hh
    exact congrArg (cut L) hh
  · intro t θ w
    rw [mul_comm (w^1)]
    exact linear_expansion _ _ _ _ _ _ _ _

theorem quartic_spec (hL : 4 ≤ L) (l : List (ℝ × Pulse.Tree ι))
    (hl : (l.length:ℝ) ≤ (L:ℝ)^d) (hM : 1 ≤ M) (hm : M ≤ (L:ℝ)^d)
    (hB : (L:ℝ)^(4*d+31) ≤ B)
    (ht : ∀ r ∈ l, leaves r.2 = 4) (hb : ∀ r ∈ l, |r.1| ≤ M) :
    GridSymbol.SeedBounds L B (quarticCoeffs L l) ∧
    GridSymbol.Origin L 0 (quarticCoeffs L l) (fun _ => C (quarticY l) * X^4) ∧
    ∀ t θ w : ℝ, (↑(run (pulseUnit L) (bracketSeed (GridCutoff.g L) l t θ
      (a 0+w) w)) : Jet ι L) = 1 + ((w^4*(a 0+w):ℝ):ℂ) •
        GridSymbol.total L (quarticCoeffs L l) t θ w := by
  obtain ⟨ha,ha'⟩ := parameter_bounds (le_rfl : (0:ℝ) ≤ 0)
  refine ⟨⟨amplitude_positive _ _ _ _ (by decide : 0 < 4),fun n hn _ =>
    quartic_bound hL ha' l ht hM hb ((quartic_base hL l hl hM hm).trans hB) n hn⟩,?_,?_⟩
  · intro t h
    have hh := quartic_constant (a 0) (GridCutoff.g L) l ht ha t (0*t)
    rw [GridCutoff.right L h.1,Complex.ofReal_one,one_smul] at hh
    exact congrArg (cut L) hh
  · intro t θ w
    rw [mul_comm (w^4)]
    exact quartic_expansion _ _ _ ht _ _ _ _

end FourierSchur.GridSeed

end
end

-- Grid Seed Cost
section

/-! # Algorithm G.1. Both resource bounds for the actual pulses -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridSeed
open Pulse FreeWords
variable {ι : Type*} {P M w : ℝ} {L : ℕ}

theorem count_charge (v : Word ι) : charge (fun _ => 1) v = (v.length:ℝ) := by
  induction v with
  | nil => simp [charge]
  | cons p v ih =>
    simp only [charge,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
    rw [ih,add_comm]

theorem charge_realize (v : Word (Tag ι)) (b : ι → ℝ) (hP : 1 ≤ P)
    (hb : ∀ i, |b i| ≤ P) (hw : |w| ≤ 1) :
    charge id (realize v b w) ≤ charge id v * P := by
  induction v with
  | nil => simp [charge,realize]
  | cons p v ih =>
    have ht : |active b p.1| ≤ P := by
      unfold active
      split
      · exact hb _
      · rwa [abs_one]
    have h : |p.2 * active b p.1 * w| ≤ |p.2| * P := by
      rw [abs_mul,abs_mul]
      exact (mul_le_of_le_one_right (by positivity) hw).trans
        (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
    change |p.2 * active b p.1 * w| + charge id (realize v b w) ≤ (|p.2| + charge id v)*P
    rw [add_mul]
    exact add_le_add h ih

theorem cutoff_scale {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) (t : ℝ) :
    |x * GridCutoff.g L t| ≤ 2 := by
  rw [abs_mul,abs_of_nonneg hx,abs_of_nonneg (GridCutoff.nonneg _ _)]
  exact (mul_le_of_le_one_right hx (GridCutoff.le_one _ _)).trans hx'

theorem linear_cost (L : ℕ) (l : List ι) (c : ι → ℝ → ℝ → ℝ) (hP : 1 ≤ P)
    (hc : ∀ i, ∀ t ∈ Set.Icc (-1:ℝ) 1, ∀ θ, |c i t θ| ≤ P) :
    SeedBound (fun _ => 1) (linearSeed (GridCutoff.g L) c l) l.length ∧
    SeedBound id (linearSeed (GridCutoff.g L) c l) (l.length*(2*P)) := by
  constructor
  · intro t θ x w _ _ _ _ _ _
    simp [count_charge,linearSeed]
  · intro t θ x w ht ht' hx hx' hw hw'
    rw [← linear_realize,← linear_charge l]
    refine charge_realize _ _ (by linarith) ?_ (by rwa [abs_of_nonneg hw])
    intro i
    rw [abs_mul]
    exact mul_le_mul (cutoff_scale hx hx' t) (hc i t ⟨ht,ht'⟩ θ) (abs_nonneg _) (by norm_num)

theorem quartic_cost (L : ℕ) (l : List (ℝ × Pulse.Tree ι)) (hl : ∀ r ∈ l, leaves r.2 = 4)
    (hM : 1 ≤ M) (hb : ∀ r ∈ l, |r.1| ≤ M) :
    SeedBound (fun _ => 1) (bracketSeed (GridCutoff.g L) l) (64*l.length) ∧
    SeedBound id (bracketSeed (GridCutoff.g L) l) (64*l.length*M*2) := by
  constructor
  · intro t θ x w _ _ _ _ _ _
    rw [← quartic_realize,count_charge,realize,List.length_map]
    exact_mod_cast quartic_length l hl
  · intro t θ x w _ _ hx hx' hw hw'
    rw [← quartic_realize]
    refine (charge_realize _ _ (show (1:ℝ) ≤ 2 by norm_num) ?_
      (by rwa [abs_of_nonneg hw])).trans (mul_le_mul_of_nonneg_right
        (quartic_charge l hl hM hb) (by norm_num))
    intro _
    rw [mul_one]
    exact cutoff_scale hx hx' t

theorem mode_abs (m : ℤ) (θ : ℝ) : ‖GridSymbol.phase m θ‖ = 1 := by
  rw [GridSymbol.phase,Complex.norm_exp]
  simp [Complex.mul_re]

theorem linear_value (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hc : ∀ i, ∀ t ∈ Set.Icc (-1:ℝ) 1, ∀ θ,
      (c i t θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, GridSymbol.phase m θ * f i m t)
    (hb : ∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ t ∈ Set.Icc (-1:ℝ) 1, ‖f i m t‖ ≤ P) :
    ∀ i, ∀ t ∈ Set.Icc (-1:ℝ) 1, ∀ θ, |c i t θ| ≤ 3*P := by
  intro i t ht θ
  rw [← Real.norm_eq_abs,← Complex.norm_real,hc i t ht θ]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := ∑ _m ∈ Finset.Icc (-1:ℤ) 1, P)
  · refine Finset.sum_le_sum fun m hm => ?_
    rw [norm_mul,mode_abs,one_mul]
    exact hb i m hm t ht
  rw [Finset.sum_const,nsmul_eq_mul,show (Finset.Icc (-1:ℤ) 1).card = 3 by decide]
  norm_num

theorem pulse_cost (S : Seed ι) {A B : ℝ}
    (hS : SeedBound (fun _ => 1) S A ∧ SeedBound id S B)
    (L k : ℕ) {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 < z) (hz' : z ≤ 1) :
    ((pulseWord S L k ν z).length:ℝ) ≤ ((2*L-1:ℕ):ℝ) * (2 * (steps L k z * A)) ∧
    charge id (pulseWord S L k ν z) ≤ ((2*L-1:ℕ):ℝ) * (2 * (steps L k z * B)) := by
  rw [← count_charge]
  exact ⟨charge_schedule _ _ hS.1 L k hν hz hz',charge_schedule _ _ hS.2 L k hν hz hz'⟩

end FourierSchur.GridSeed

end
end

-- Twist Tree
section

/-! # Lemma 6.3. Independence of the site tree

All valid parenthesizations of the same ordered list are joined by
rotations of consecutive subtrees. Their connecting operator is unique,
is independent of the alphabet tree, and preserves all vectors annihilated
by the total matrix units. Thus the transported invariant space is the
same for every parenthesization.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open HilbertConnection MixedConnection TwistSites

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {d : S → Bool} {I : Finset α} {h : ℝ} {E Z : Finset S}
  {a b : Site S} {X Y : Op (Space S α)}

def invariants (d : S → Bool) (Z : Finset S) (I : Finset α) : Set (Space S α) :=
  {v | ∀ i ∈ I, ∀ j ∈ I, block d Z i j v = 0}

theorem Motion.total (hm : Motion d I h E X) (hz : E ⊆ Z) {i j : α}
    (hi : i ∈ I) (hj : j ∈ I) : Commute X (block d Z i j) :=
  hm.commutes fun hab _ hbd hs hf => phi_inside hab hbd hf (hs.trans hz) hi hj

theorem Motion.preserves (hm : Motion d I h E X) (hz : E ⊆ Z)
    {v : Space S α} (hv : v ∈ invariants d Z I) : X v ∈ invariants d Z I := by
  intro i hi j hj
  change (block d Z i j * X) v = 0
  rw [(hm.total hz hi hj).symm.eq]
  change X (block d Z i j v) = 0
  rw [hv i hi j hj,map_zero]

variable [Nonempty α]

theorem Move.unique (t : Tree I) (ha : a.Valid) (hx : Move d I h a b X)
    (hy : Move d I h a b Y) : X = Y := by
  have he := (hx.correct t ha).trans (hy.correct t ha).symm
  have hu := Unitary.star_mul_self_of_mem (eval_unitary d h t b)
  have hh := congrArg (star (eval d h t b) * ·) he
  rwa [← mul_assoc,← mul_assoc,hu,one_mul,one_mul] at hh

theorem site_independence (d : S → Bool) (h : ℝ) (t : Tree I)
    (ha : a.Valid) (he : a.leaves = b.leaves) :
    ∃ X, Motion d I h a.support X ∧ eval d h t b * X = eval d h t a := by
  obtain ⟨X,hX⟩ := connected d I h ha he
  exact ⟨X,hX.motion ha,hX.correct t ha⟩

theorem coherent_moves (d : S → Bool) (h : ℝ) (I : Finset α)
    (ha : a.Valid) (he : a.leaves = b.leaves) :
    ∃ X, Move d I h a b X ∧ X ∈ unitary _ ∧
      ∀ t : Tree I, eval d h t b * X = eval d h t a := by
  obtain ⟨X,hX⟩ := connected d I h ha he
  exact ⟨X,hX,(hX.motion ha).unitary,fun t => hX.correct t ha⟩

theorem tree_image (d : S → Bool) (h : ℝ) (t : Tree I)
    (ha : a.Valid) (he : a.leaves = b.leaves) (hz : a.support ⊆ Z) :
    (eval d h t a) '' invariants d Z I = (eval d h t b) '' invariants d Z I := by
  obtain ⟨X,hm,hx⟩ := site_independence d h t ha he
  apply Set.Subset.antisymm
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨X v,hm.preserves hz hv,?_⟩
    change (eval d h t b * X) v = _
    rw [hx]
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨star X v,hm.rev.preserves hz hv,?_⟩
    change (eval d h t a * star X) v = _
    rw [← hx,mul_assoc,Unitary.mul_star_self_of_mem hm.unitary,mul_one]

end FourierSchur.TwistTree

end
end

-- Prefix Coordinates
section

/-! # Lemma 6.3. Coordinates for the two words and the generators of (D.2) -/
set_option autoImplicit false
noncomputable section
open scoped Classical Kronecker
namespace FourierSchur.PrefixCoordinates

open HeckeTensor PhaseLogHecke PhaseLogImage PhaseLogJucys Matrix
open HilbertConnection MixedConnection

abbrev Sites (k : ℕ) := Bool × Fin k
abbrev O (k d : ℕ) := Op (Space (Sites k) (Fin d))

def β (k d : ℕ) : (Sites k → Fin d) ≃ Register k d where
  toFun f := (fun i => f (false,i),fun i => f (true,i))
  invFun w := fun i => if i.1 then w.2 i.2 else w.1 i.2
  left_inv f := by funext ⟨b,i⟩; cases b <;> rfl
  right_inv w := by rfl

def reindexWords (k d : ℕ) :
    Matrix (Register k d) (Register k d) ℂ ≃⋆ₐ[ℂ] Matrix (Sites k → Fin d) (Sites k → Fin d) ℂ :=
  { Matrix.reindexAlgEquiv ℂ ℂ (β k d).symm with
    map_star' := fun _ => rfl
    map_smul' := fun _ _ => rfl }

def op (k d : ℕ) : Matrix (Register k d) (Register k d) ℂ ≃⋆ₐ[ℂ] O k d :=
  (reindexWords k d).trans (Matrix.toEuclideanCLM (n:=Sites k → Fin d) (𝕜:=ℂ))

def G (t : ℝ) (k d : ℕ) (b : Bool) (u : ℕ) : O k d := op k d (side b (family t k d u))

variable {k d : ℕ}

theorem op_apply (M : Matrix (Register k d) (Register k d) ℂ)
    (f : Space (Sites k) (Fin d)) (x : Sites k → Fin d) :
    op k d M f x = (M *ᵥ (fun w => f ((β k d).symm w))) (β k d x) := by
  change ∑ y : Sites k → Fin d, M (β k d x) (β k d y) * f y =
    ∑ w : Register k d, M (β k d x) w * f ((β k d).symm w)
  exact Fintype.sum_equiv (β k d) _ _ fun i => by simp

theorem transpose (t : ℝ) (k d u : ℕ) : (family t k d u)ᵀ = family t k d u := by
  apply Eq.trans _ (family_star t k d u)
  ext x y
  exact (congrArg (fun M => M y x) (PhaseTaylorHecke.generator_real t k d u)).symm

theorem side_left (M : Mat k d) (f : Register k d → ℂ) (x y : Tableaux.Word k d) :
    (side false M *ᵥ f) (x,y) = (M *ᵥ (fun w => f (w,y))) x := by
  simp [side,left,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply]

theorem side_right (M : Mat k d) (f : Register k d → ℂ) (x y : Tableaux.Word k d) :
    (side true M *ᵥ f) (x,y) = (Mᵀ *ᵥ (fun w => f (x,w))) y := by
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_comm]
  simp [side,right,Matrix.mulVec,dotProduct,Matrix.one_apply]

theorem sliced (x : Sites k → Fin d) (b : Bool) (i j : Fin k) :
    Hecke.exchange (b,i) (b,j) x =
      fun s => if s.1 = b then x (b,Equiv.swap i j s.2) else x s := by
  funext ⟨c,l⟩
  by_cases h : c = b
  · subst c
    simp [Hecke.exchange,Equiv.swap_apply_def,apply_ite (fun a => (b,a))]
  · simp [Hecke.exchange,Equiv.swap_apply_def,h]

theorem G_apply (t : ℝ) (b : Bool) {i j : Fin k} (hij : i.val+1 = j.val)
    (f : Space (Sites k) (Fin d)) (x : Sites k → Fin d) :
    G t k d b i.val f x = f (Hecke.exchange (b,i) (b,j) x) +
      Hecke.diagonal t (x (b,i)) (x (b,j)) * f x := by
  rw [G,op_apply]
  change (side b (family t k d i.val) *ᵥ (fun w => f ((β k d).symm w)))
    ((β k d x).1,(β k d x).2) = _
  cases b
  · rw [side_left,family_adj t d hij,LinearMap.toMatrix'_mulVec,Hecke.tensor_apply,
      Prod.mk.eta,Equiv.symm_apply_apply]
    refine congrArg (fun z => f z + _) ?_
    rw [sliced]
    funext ⟨b,l⟩
    cases b <;> rfl
  · rw [side_right,transpose,family_adj t d hij,LinearMap.toMatrix'_mulVec,Hecke.tensor_apply,
      Prod.mk.eta,Equiv.symm_apply_apply]
    refine congrArg (fun z => f z + _) ?_
    rw [sliced]
    funext ⟨b,l⟩
    cases b <;> rfl

theorem G_single (t : ℝ) (b : Bool) {i j : Fin k} (hij : i.val+1 = j.val)
    (w : Sites k → Fin d) :
    G t k d b i.val (EuclideanSpace.single w 1) =
      EuclideanSpace.single (w ∘ Equiv.swap (b,i) (b,j)) 1 +
        Hecke.diagonal t (w (b,i)) (w (b,j)) • EuclideanSpace.single w 1 := by
  apply PiLp.ext
  intro x
  have he : Hecke.exchange (b,i) (b,j) x = w ↔ x = w ∘ Equiv.swap (b,i) (b,j) := by
    change _ ↔ x = Hecke.exchange (b,i) (b,j) w
    constructor
    · intro h
      rw [← h,Hecke.exchange_twice]
    · intro h
      rw [h,Hecke.exchange_twice]
  rw [G_apply t b hij]
  by_cases h : x = w
  · subst x
    simp [he]
  · simp [h,he]

theorem G_star (t : ℝ) (k d : ℕ) (b : Bool) (u : ℕ) : star (G t k d b u) = G t k d b u := by
  rw [G,← map_star,Matrix.star_eq_conjTranspose,side_star _ _ (family_star _ _ _ _)]

end FourierSchur.PrefixCoordinates

end
end

-- Reassociate
section

/-! # Reassociation Hamiltonians preserve the width cut

After expansion in site masks, each nonzero pair of equal variances is a
slot transposition. Its restriction to a preserved parent is another
permutation of that parent's positions. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.Reassociate
open Tableaux hiding letters
open WordCasimir SiteWidth SiteRestriction BlockWidth SlotBlocks
open TransportBracket TransportWords Collective
open scoped Classical

variable {k d w : ℕ} {s : Finset (Fin k)} {v : V k d}

def permute (g : Perm k) : Module.End ℂ (V k d) where
  toFun v := (vec k d).symm (slots g (vec k d v))
  map_add' x y := by
    apply (vec k d).injective
    rw [map_add,map_add,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    rfl
  map_smul' c x := by
    apply (vec k d).injective
    rw [map_smul,RingHom.id_apply,map_smul,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    rfl

theorem permute_coeff (g : Perm k) (v : V k d) (y : Word k d) :
    vec k d (permute g v) y = vec k d v (y ∘ g) := by
  exact congrFun ((vec k d).apply_symm_apply (slots g (vec k d v))) y

theorem block_permute (hv : Bound s w v) (g : Perm k) (hg : ∀ a, a ∈ s ↔ g a ∈ s) :
    Bound s w (permute g v) := by
  intro x
  let m : Equiv.Perm ↥s := g.subtypeEquiv hg
  let e := (s.orderIsoOfFin rfl).toEquiv
  let f := e.trans (m.trans e.symm)
  let y : Outside s d := fun a =>
    x ⟨g a.val,Finset.mem_compl.mpr (fun h => Finset.mem_compl.mp a.property ((hg _).mpr h))⟩
  have he (a : Fin s.card) : (e (f a)).val = g (e a).val := by
    change (e (e.symm (m (e a)))).val = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hx (z : Word s.card d) :
      ((wordEquiv s).symm (x,z)) ∘ g = (wordEquiv s).symm (y,z ∘ f) := by
    apply (wordEquiv s).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · funext a
      exact outside s x z ⟨g a.val,Finset.mem_compl.mpr
        (fun h => Finset.mem_compl.mp a.property ((hg _).mpr h))⟩
    · funext a
      change (wordEquiv s).symm (x,z) (g (e a).val) = z (f a)
      rw [← he]
      exact selected s x z (f a)
  have hp : subword s (permute g v) x = permute f (subword s v y) := by
    apply (vec _ _).injective
    funext z
    rw [subword_apply,permute_coeff,hx,permute_coeff,subword_apply]
  rw [hp]
  exact slot_width (hv y) f

theorem swap_action {a c : Fin k} (h : a ≠ c) :
    swapSum (site (I := Fin d) a) (site c) = permute (Equiv.swap a c) := by
  apply ket_ext
  intro x
  rw [swap_site_ket h]
  have hu : Function.update (Function.update x c (x a)) a (x c) = x ∘ Equiv.swap a c := by
    funext b
    by_cases ha : b = a
    · simp [ha]
    by_cases hc : b = c
    · simp [hc,h.symm]
    · simp [Function.update_of_ne ha,Function.update_of_ne hc,Equiv.swap_apply_of_ne_of_ne ha hc]
  rw [hu]
  apply (vec _ _).injective
  funext y
  rw [permute_coeff]
  have he : x ∘ Equiv.swap a c = y ↔ x = y ∘ Equiv.swap a c := by
    constructor
    · rintro rfl
      funext i; simp
    · rintro rfl
      funext i; simp
  simp [ket,vec,Finsupp.single_apply,he]

theorem swap_preserves (a c : Fin k) (h : a ∈ s ↔ c ∈ s) :
    ∀ i, i ∈ s ↔ Equiv.swap a c i ∈ s := by
  intro i
  by_cases ha : i = a
  · simpa [ha] using h
  by_cases hc : i = c
  · simpa [hc] using h.symm
  · rw [Equiv.swap_apply_of_ne_of_ne ha hc]

theorem dual_pair {I R : Type} [Fintype I] [Ring R] (X Y : I → I → R) :
    swapSum (dual X) (dual Y) = swapSum X Y := by
  simp only [swapSum,dual,neg_mul_neg]
  exact Finset.sum_comm

theorem exchange_pair (b : Fin k → Bool) {a c : Fin k} (h : a ≠ c) (hb : b a = b c) :
    swapSum (letters (d := d) b a) (letters b c) = permute (Equiv.swap a c) := by
  rw [← swap_action h]
  by_cases hc : b c = true
  · rw [show letters (d := d) b a = dual (site a) by funext i j; simp [letters,hb,hc,dual],
      show letters (d := d) b c = dual (site c) by funext i j; simp [letters,hc,dual]]
    exact dual_pair _ _
  · rw [show letters (d := d) b a = site a by funext i j; simp [letters,hb,hc],
      show letters (d := d) b c = site c by funext i j; simp [letters,hc]]

theorem shuffle {I J M : Type} [Fintype I] [Fintype J] [AddCommMonoid M]
    (F : I → I → J → J → M) :
    (∑ i, ∑ j, ∑ a, ∑ c, F i j a c) = ∑ a, ∑ c, ∑ i, ∑ j, F i j a c := by
  have h := Finset.sum_comm (f := fun u : I × I => fun v : J × J => F u.1 u.2 v.1 v.2)
    (s := Finset.univ) (t := Finset.univ)
  simpa only [Fintype.sum_prod_type] using h

theorem expand {I R : Type} [Fintype I] [Ring R] [Algebra ℂ R]
    (E : Fin k → I → I → R) (δ : ℂ) (p q : Fin k → ℂ) :
    ham E δ p q (fun _ => 1) (fun _ => 1) =
      ∑ a, ∑ c, (δ * (p a * q c)) • swapSum (E a) (E c) := by
  simp only [ham,coupled,mask,one_mul,Finset.sum_mul,Finset.mul_sum,
    smul_mul_assoc,mul_smul_comm,smul_smul,Finset.smul_sum,swapSum]
  refine Eq.trans ?_ (shuffle (I := I) (J := Fin k) (M := R) (fun i j a c => (δ * (p a * q c)) •
    (E a j i * E c i j)))
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [mul_comm (q c)]

theorem ham_permutations (b : Fin k → Bool) (δ : ℂ) (p q : Fin k → ℂ)
    (hd : ∀ i, p i * q i = 0) (hb : ∀ a c, p a * q c ≠ 0 → b a = b c) :
    ham (letters (d := d) b) δ p q (fun _ => 1) (fun _ => 1) =
      ∑ a, ∑ c, (δ * (p a * q c)) • permute (Equiv.swap a c) := by
  rw [expand]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  by_cases h : p a * q c = 0
  · simp [h]
  · have hne : a ≠ c := by rintro rfl; exact h (hd a)
    rw [exchange_pair b hne (hb a c h)]

theorem ham_width (b : Fin k → Bool) (δ : ℂ) (p q : Fin k → ℂ)
    (hd : ∀ i, p i * q i = 0) (hb : ∀ a c, p a * q c ≠ 0 → b a = b c) (hv : Width w v) :
    Width w (ham (letters b) δ p q (fun _ => 1) (fun _ => 1) v) := by
  rw [ham_permutations b δ p q hd hb]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply]
  have hh (a : Fin k) : Width w (∑ c, (δ * (p a * q c)) •
      permute (Equiv.swap a c) v) :=
    width_sum _ _ _ fun c _ => slot_width hv (Equiv.swap a c)
  simpa only [one_smul] using width_sum Finset.univ (fun _ : Fin k => (1:ℂ)) _
    (fun a _ => hh a)

theorem constant_width (b : Fin k → Bool) (δ : ℂ) (p q : Fin k → ℂ)
    (hd : ∀ i, p i * q i = 0) (hb : ∀ a c, b a = b c) (hv : Width w v) :
    Width w (ham (letters b) δ p q (fun _ => 1) (fun _ => 1) v) := by
  exact ham_width b δ p q hd (fun a c _ => hb a c) hv

theorem ham_block (b : Fin k → Bool) (δ : ℂ) (p q : Fin k → ℂ)
    (hd : ∀ i, p i * q i = 0) (hb : ∀ a c, p a * q c ≠ 0 → b a = b c)
    (hs : ∀ a c, p a * q c ≠ 0 → (a ∈ s ↔ c ∈ s)) (hv : Bound s w v) :
    Bound s w (ham (letters b) δ p q (fun _ => 1) (fun _ => 1) v) := by
  intro x
  rw [ham_permutations b δ p q hd hb]
  change Width w (slice s x ((∑ a, ∑ c, (δ * (p a * q c)) • permute (Equiv.swap a c)) v))
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  let term (a c : Fin k) := (δ * (p a * q c)) • slice s x (permute (Equiv.swap a c) v)
  have ht (a c : Fin k) : Width w (term a c) := by
    by_cases h : p a * q c = 0
    · simp only [term,h,mul_zero,zero_smul]
      exact width_zero
    · have he := block_permute hv (Equiv.swap a c) (swap_preserves a c (hs a c h)) x
      exact (filtration _ _ w 0).smul_mem (δ * (p a * q c)) he
  have hh (a : Fin k) : Width w (∑ c, term a c) := by
    simpa only [one_smul] using width_sum Finset.univ (fun _ => (1:ℂ)) (term a)
      (fun c _ => ht a c)
  simpa only [one_smul] using width_sum Finset.univ (fun _ : Fin k => (1:ℂ))
    (fun a => ∑ c, term a c) (fun a _ => hh a)

theorem pair_width {w' : ℕ} (b : Fin k → Bool) (δ : ℂ) (p q : Fin k → ℂ)
    (hd : ∀ i, p i * q i = 0) (hb : ∀ a ∈ s, ∀ c ∈ s, b a = b c)
    (hp : ∀ i, p i ≠ 0 → i ∈ s) (hq : ∀ i, q i ≠ 0 → i ∈ s)
    (hv : Bound s w v) (hv' : Bound sᶜ w' v) :
    Bound s w (ham (letters b) δ p q (fun _ => 1) (fun _ => 1) v) ∧
      Bound sᶜ w' (ham (letters b) δ p q (fun _ => 1) (fun _ => 1) v) := by
  have hs (a c : Fin k) (h : p a * q c ≠ 0) : a ∈ s ∧ c ∈ s :=
    ⟨hp a (left_ne_zero_of_mul h),hq c (right_ne_zero_of_mul h)⟩
  have he (a c : Fin k) (h : p a * q c ≠ 0) : b a = b c :=
    hb a (hs a c h).1 c (hs a c h).2
  exact ⟨ham_block b δ p q hd he (fun a c h => by simp [(hs a c h).1,(hs a c h).2]) hv,
    ham_block b δ p q hd he (fun a c h => by simp [(hs a c h).1,(hs a c h).2]) hv'⟩

end FourierSchur.Reassociate

end
end

-- Transport Estimate
section

/-!
# Nested commutator estimate for a defining and dual pair

The four subsums separate the two signs and the two kinds of letter.
The resulting bound has no unverified norm or commutator hypotheses.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TransportEstimate
open WordCasimir WordNorm Collective TransportBracket TransportNorm TransportWords
open scoped Classical
variable {k d : ℕ}

def part (b : Fin k → Bool) (p : Fin k → ℂ) (c : Bool) (z : ℂ) :=
  Finset.univ.filter fun i => b i = c ∧ p i = z

theorem mask_split (b : Fin k → Bool) {p : Fin k → ℂ} (hp : Signed p) (i j : Fin d) :
    mask (letters b) Finset.univ p i j =
      (units (part b p false 1) j i - units (part b p false (-1)) j i) -
      (units (part b p true 1) i j - units (part b p true (-1)) i j) := by
  apply LinearMap.ext
  intro v
  simp only [mask,part,units,Finset.sum_filter, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases h : b a <;> rcases hp a with e|e|e <;> simp [letters,h,e] <;> norm_num

theorem act_split (b : Fin k → Bool) {p : Fin k → ℂ} (hp : Signed p) (δ : ℂ) (v : X k d) :
    act (factor (letters b) δ p) v =
      δ • ((SiteNorm.op (part b p false 1) 1 v - SiteNorm.op (part b p false (-1)) 1 v) -
        (SiteNorm.op (part b p true 1) (-1) v - SiteNorm.op (part b p true (-1)) (-1) v)) := by
  funext i
  simp only [act,factor,Matrix.of_apply,LinearMap.smul_apply,mask_split b hp,LinearMap.sub_apply,
    ← Finset.smul_sum,Finset.sum_sub_distrib,Pi.smul_apply,Pi.sub_apply,SiteNorm.op]
  norm_num

theorem combine (δ : ℂ) (x y z t : X k d) {B : ℝ}
    (hx : block k d x ≤ B) (hy : block k d y ≤ B)
    (hz : block k d z ≤ B) (ht : block k d t ≤ B) :
    block k d (δ • ((x-y)-(z-t))) ≤ ‖δ‖ * (4*B) := by
  rw [map_smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (map_sub_le_add _ _ _).trans ?_
  have hxy := (map_sub_le_add (block k d) x y).trans (add_le_add hx hy)
  have hzt := (map_sub_le_add (block k d) z t).trans (add_le_add hz ht)
  linarith

theorem bound_of_width (b : Fin k → Bool) (δ : ℂ) {p : Fin k → ℂ} (hp : Signed p)
    {v : X k d} {w : ℕ} (hv : Width v w) :
    block k d (act (factor (letters b) δ p) v) ≤
      ‖δ‖ * (4 * (((d : ℝ) + w) * block k d v)) := by
  have ht (s : Finset (Fin k)) :
      block k d (SiteNorm.op s 1 v) ≤ ((d : ℝ)+w) * block k d v := by
    rw [block_eq,block_eq]
    refine (SiteNorm.norm_transpose s v w hv).trans ?_
    exact mul_le_mul_of_nonneg_right
      (max_le (by linarith [Nat.cast_nonneg (α := ℝ) w]) (by simp)) (Real.sqrt_nonneg _)
  have hd (s : Finset (Fin k)) :
      block k d (SiteNorm.op s (-1) v) ≤ ((d : ℝ)+w) * block k d v := by
    rw [block_eq,block_eq]
    exact SiteNorm.norm_direct s v w hv
  rw [act_split b hp]
  exact combine _ _ _ _ _ (ht _) (ht _) (hd _) (hd _)

theorem controls (b : Fin k → Bool) (δ : ℂ) (d w K : ℕ) :
    Controls (letters b) δ (filtration k d w) (block k d)
      (‖δ‖ * (4 * ((d : ℝ) + w + K))) K := by
  refine ⟨by positivity, phase_bound, ?_⟩
  intro p hp n hn v hv
  refine ⟨grows b p δ w n v hv, (bound_of_width b δ hp (w := w+n) hv).trans ?_⟩
  rw [Nat.cast_add, ← add_assoc, mul_assoc ‖δ‖, mul_assoc (4 : ℝ)]
  have h₀ := apply_nonneg (block k d) v
  gcongr

def bound (d : ℕ) (D : ℝ) (L n : ℕ) := D * d * (L : ℝ) ^ (9*(n+1))

theorem numerical {B D u v : ℝ} {n L d : ℕ} (hL : 4 ≤ L) (hn : n ≤ L)
    (hD : 1 ≤ D) (hB : 0 ≤ B) (hb : B ≤ 12 * L) (hv : 0 ≤ v)
    (hu : D⁻¹ * u ≤ (d : ℝ) * (4^n * (n+1).factorial * B^(n+2) * v)) :
    u ≤ bound d D L n * v := by
  have h := TransportGrowth.growth hL hn hB hb
  have hp : 0 < D := by linarith
  rw [inv_mul_le_iff₀ hp] at hu
  refine hu.trans ?_
  rw [bound, ← mul_assoc, ← mul_assoc]
  gcongr

theorem estimate {b : Fin k → Bool} {D : ℝ} {w L : ℕ} (hL : 4 ≤ L)
    (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D) (hw : (w : ℝ) ≤ 2*D)
    {x : Op (V k d)} (hx : Generator (letters b) (D : ℂ)⁻¹ x)
    (l : List (Op (V k d))) (hl : ∀ y ∈ l, Generator (letters b) (D : ℂ)⁻¹ y)
    (hn : l.length ≤ L) {v : V k d} (hv : SiteWidth.Width w v) :
    word k d (nested x l v) ≤ bound d D L l.length * word k d v := by
  have h := nested_bound (laws d b) (controls b _ d w (l.length+2)) (coordinates k d)
    hx l hl le_rfl (v := v) hv
  have he : ‖(D : ℂ)⁻¹‖ = D⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [Fintype.card_fin,he] at h
  exact numerical hL hn hD (by positivity)
    (TransportGrowth.growth_factor (δ := (D : ℂ)⁻¹) hL (by omega : l.length+2 ≤ L+2)
      hD hd hw he) (apply_nonneg _ _) (by rwa [he])

theorem two_words {b : Fin k → Bool} {D : ℝ} {w L : ℕ} (hL : 4 ≤ L)
    (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D) (hw : (w : ℝ) ≤ D)
    {x : Op (V k d)} (hx : Generator (letters b) (D : ℂ)⁻¹ x)
    (l : List (Op (V k d))) (hl : ∀ y ∈ l, Generator (letters b) (D : ℂ)⁻¹ y)
    (hn : l.length ≤ L) {v : V k d} {s : Finset (Fin k)}
    (hs : BlockWidth.Bound s w v) (ht : BlockWidth.Bound sᶜ w v) :
    word k d (nested x l v) ≤ bound d D L l.length * word k d v := by
  exact estimate hL hD hd (w := w+w) (by push_cast; linarith) hx l hl hn
    (BlockWidth.combined_width hs ht)

end FourierSchur.TransportEstimate

end
end

-- Grid Actual
section

/-!
# Lemma G.3 with both actual pulse seeds

The linear and degree-four cases use the specified generator Y and
the literal schedule of Algorithm G.1. The result includes existence
of a solution and the estimate for every solution of the truncated
Dyson equation.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.GridSymbol

open Pulse FreeWords PowerSeries
variable {ι : Type} {L p D H : ℕ} {ν P : ℝ}

def linearGenerator (l : List ι) (c : ι → ℝ → ℝ → ℝ) (ν t : ℝ) : Series ι :=
  C (GridSeed.linearY l fun i => c i t (ν*t)) * X^1

def quarticGenerator (l : List (ℝ × Pulse.Tree ι)) (_t : ℝ) : Series ι :=
  C (GridSeed.quarticY l) * X^4

theorem linear_expansion (hL : 4 ≤ L) (hν : 0 ≤ ν)
    (hD : 2*(2*p+25)+12 ≤ D) (hH : D+5 ≤ H) (hH' : 4*(2*p+25)+41 ≤ H)
    (l : List ι) (hl : (l.length:ℝ) ≤ (L:ℝ)^p) (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hs : ∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 → ContDiff ℝ (4*L:ℕ) (f i m))
    (hc : ∀ i t θ, (c i t θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * f i m t)
    (hb : ∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ j ≤ 4*L, ∀ t ∈ Set.Icc (-1:ℝ) 1,
      ‖iteratedDeriv j (f i m) t‖ ≤ P^(j+1)) :
    Result L 1 (2*p+25) D H ν (linearGenerator l c ν) (linearSeed (GridCutoff.g L) c l) := by
  obtain ⟨ha,ho,he⟩ := GridSeed.linear_spec hL hν l hl hP hp le_rfl c f hs hc hb
  exact expansion hL (Or.inl rfl) hν hD hH hH' ha he ho

theorem quartic_expansion (hL : 4 ≤ L)
    (hD : 2*(4*p+31)+12 ≤ D) (hH : D+5 ≤ H) (hH' : 4*(4*p+31)+41 ≤ H)
    (l : List (ℝ × Pulse.Tree ι)) (hl : (l.length:ℝ) ≤ (L:ℝ)^p) (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (ht : ∀ r ∈ l, GridSeed.leaves r.2 = 4) (hb : ∀ r ∈ l, |r.1| ≤ P) :
    Result L 4 (4*p+31) D H 0 (quarticGenerator l) (bracketSeed (GridCutoff.g L) l) := by
  obtain ⟨ha,ho,he⟩ := GridSeed.quartic_spec hL l hl hP hp le_rfl ht hb
  exact expansion hL (Or.inr ⟨rfl,rfl⟩) le_rfl hD hH hH' ha he ho

end FourierSchur.GridSymbol

end
end

-- Grid Seed Signal
section

/-! # G.1. Real Fourier inputs on the given time interval -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSeed
open GridSymbol Set
variable {ι : Type*} {L : ℕ} {P : ℝ}

theorem extend_modes (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hs : ∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 →
      ContDiffOn ℝ (4*L:ℕ) (f i m) (Icc (-1) 1))
    (hc : ∀ i, ∀ t ∈ Icc (-1:ℝ) 1, ∀ θ, (c i t θ:ℂ) =
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * f i m t)
    (hb : ∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ p ≤ 4*L, ∀ t ∈ Icc (-1:ℝ) 1,
      ‖iteratedDerivWithin p (f i m) (Icc (-1) 1) t‖ ≤ P^(p+1)) :
    ∃ (c' : ι → ℝ → ℝ → ℝ) (f' : ι → ℤ → ℝ → ℂ),
      (∀ i, ∀ t ∈ Icc (-1:ℝ) 1, ∀ θ, c' i t θ = c i t θ) ∧
      (∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 → ContDiff ℝ (4*L:ℕ) (f' i m)) ∧
      (∀ i t θ, (c' i t θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * f' i m t) ∧
      (∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ p ≤ 4*L, ∀ t ∈ Icc (-1:ℝ) 1,
        ‖iteratedDeriv p (f' i m) t‖ ≤ P^(p+1)) := by
  let b := fun i m => globalRep (4*L) (f i m)
  refine ⟨fun i => GridCutoff.signal (b i), b, ?_,
    fun i m hm => global_smooth (hs i m hm), ?_, ?_⟩
  · exact fun i _ ht θ => congrFun ((GridCutoff.signal_rep (hs i) (hc i)).1 ht) θ
  · exact fun i => (GridCutoff.signal_rep (hs i) (hc i)).2
  · intro i m hm p hp t ht
    rw [show b i m = globalRep (4*L) (f i m) by rfl, global_derivative (hs i m hm) hp ht]
    exact hb i m hm p hp t ht

theorem pointwise_modes [Fintype ι] (f : ι → ℤ → ℝ → ℂ)
    (hb : ∀ p ≤ 4*L, ∀ t ∈ Icc (-1:ℝ) 1,
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, ∑ i, ‖iteratedDerivWithin p (f i m) (Icc (-1) 1) t‖ ≤ P^(p+1)) :
    ∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ p ≤ 4*L, ∀ t ∈ Icc (-1:ℝ) 1,
      ‖iteratedDerivWithin p (f i m) (Icc (-1) 1) t‖ ≤ P^(p+1) := by
  intro i m hm p hp t ht
  apply le_trans _ (hb p hp t ht)
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg
    (fun _ _ => norm_nonneg _)) hm)
  exact Finset.single_le_sum (f := fun j => ‖iteratedDerivWithin p (f j m) (Icc (-1) 1) t‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

end FourierSchur.GridSeed

end
end

-- Grid Cost Base
section

/-! # Algorithm G.1. Polynomial cost of the literal extrapolation schedule -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridCost
open Pulse GridSeed FreeWords
variable {ι : Type*} {k L p : ℕ} {ν P : ℝ}

theorem steps_power (H : ℕ) (hL : 4 ≤ L) (hk : k ≤ 4) :
    (steps L k ((L:ℝ)^H)⁻¹ : ℝ) ≤ (L:ℝ)^(5*H+11) := by
  have h : 1 ≤ (L:ℝ) := by exact_mod_cast show 1 ≤ L by omega
  have hf : 2 ≤ (L:ℝ) := by exact_mod_cast show 2 ≤ L by omega
  suffices steps L k ((L:ℝ)^H)⁻¹ ≤ L^(5*H+11) by exact_mod_cast this
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow,div_inv_eq_mul,← pow_add,← pow_mul]
  calc
    _ ≤ (L:ℝ) * (L:ℝ)^((2+H)*5) := by
      exact mul_le_mul hf (pow_le_pow_right₀ h
        (Nat.mul_le_mul_left _ (by omega))) (by positivity) (by positivity)
    _ = (L:ℝ)^(5*H+11) := by
      rw [← pow_succ',show (2+H)*5+1 = 5*H+11 by omega]

theorem price_power (H : ℕ) (hL : 4 ≤ L) (hk : k ≤ 4)
    (h : P ≤ (L:ℝ)^(2*p+5)) :
    ((2*L-1:ℕ):ℝ) * (2 * (steps L k ((L:ℝ)^H)⁻¹ * P)) ≤ (L:ℝ)^(5*H + 2*p + 18) := by
  have hf : 4 ≤ (L:ℝ) := by exact_mod_cast hL
  have h₂ : ((2*L-1:ℕ):ℝ) ≤ 2*L := by exact_mod_cast Nat.sub_le (2*L) 1
  calc
    _ ≤ ((2*L-1:ℕ):ℝ) * (2 * (steps L k ((L:ℝ)^H)⁻¹ * (L:ℝ)^(2*p+5))) := by gcongr
    _ ≤ 2*L * (2 * ((L:ℝ)^(5*H+11) * (L:ℝ)^(2*p+5))) := by
      have hs := steps_power H hL hk
      gcongr
    _ = 4 * (L:ℝ) * ((L:ℝ)^(5*H+11) * (L:ℝ)^(2*p+5)) := by ring
    _ ≤ (L:ℝ) * L * ((L:ℝ)^(5*H+11) * (L:ℝ)^(2*p+5)) := by gcongr
    _ = (L:ℝ)^(5*H + 2*p + 18) := by
      rw [← sq,← pow_add,← pow_add]
      congr 1
      omega

theorem bounds (H : ℕ) (hL : 4 ≤ L) (hk : k ≤ 4) (hν : 0 ≤ ν) (S : Seed ι)
    {A B : ℝ} (hS : SeedBound (fun _ => 1) S A ∧ SeedBound id S B)
    (ha : A ≤ (L:ℝ)^(2*p+5)) (hb : B ≤ (L:ℝ)^(2*p+5)) :
    let w := (pulseWord S L k ν ((L:ℝ)^H)⁻¹).reverse
    w.length ≤ L^(5*H + 2*p + 18) ∧ charge id w ≤ (L:ℝ)^(5*H + 2*p + 18) := by
  have hf : 1 ≤ (L:ℝ) := by exact_mod_cast show 1 ≤ L by omega
  have hz := one_le_pow₀ hf (n := H)
  have hz' : 0 < (L:ℝ)^H := zero_lt_one.trans_le hz
  obtain ⟨hu,hv⟩ := pulse_cost S hS L k hν (inv_pos.mpr hz') (inv_le_one_of_one_le₀ hz)
  dsimp only
  rw [List.length_reverse, charge_flip]
  have h₁ := hu.trans (price_power H hL hk ha)
  exact ⟨by exact_mod_cast h₁,hv.trans (price_power H hL hk hb)⟩

theorem coefficient_charge (l : List ι) (b : ι → ℝ) (h : ∀ i, |b i| ≤ P) :
    charge id (l.map fun i => (i,b i)) ≤ (l.length:ℝ)*P := by
  induction l with
  | nil => simp [charge]
  | cons i l ih =>
    simp only [charge,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,
      Nat.cast_one,id_eq] at ih ⊢
    rw [add_mul,one_mul,add_comm ((l.length:ℝ)*P)]
    exact add_le_add (h i) ih

end FourierSchur.GridCost

end
end

-- Prefix Words
section

/-! # Lemma 6.3. The prefix permutation algebra and the classical site couplings -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.PrefixWords

open PrefixCoordinates MixedConnection TwistSites SiteConnection Finset

variable {k d n u : ℕ} {b : Bool} {i j : Fin k}

def algebra (b : Bool) (n : ℕ) : Subalgebra ℂ (O k d) :=
  Subalgebra.centralizer ℂ
    {R : O k d | ∀ u : ℕ, u+1 < n → Commute (G 1 k d b u) R}

theorem mem {M : O k d} : M ∈ algebra b n ↔
    ∀ R : O k d, (∀ u : ℕ, u+1 < n → Commute (G 1 k d b u) R) → Commute M R := by
  rw [algebra,Subalgebra.mem_centralizer_iff]
  exact ⟨fun h R hr => (h R hr).symm,fun h R hr => (h R hr).eq.symm⟩

theorem adjacent (k d : ℕ) (b : Bool) {u n : ℕ} (hu : u+1 < n) :
    G 1 k d b u ∈ algebra b n := by
  exact mem.mpr fun _ hr => hr u hu

theorem star_mem {M : O k d} (hm : M ∈ algebra b n) : star M ∈ algebra b n := by
  refine mem.mpr fun R hr => commute_star_comm.mpr ((mem.mp hm) _ ?_)
  intro u hu
  rw [← commute_star_comm,G_star]
  exact hr u hu

def Acts (d : ℕ) (b : Bool) (n : ℕ) (i j : Fin k) : Prop :=
  ∃ M : O k d, M ∈ algebra b n ∧
    ∀ f x, M f x = f (Hecke.exchange (b,i) (b,j) x)

theorem step (d : ℕ) (b : Bool) (hij : i.val+1 = j.val) (hj : j.val < n) :
    Acts d b n i j := by
  refine ⟨_,adjacent k d b (u:=i.val) (by omega),fun f x => ?_⟩
  simp [G_apply 1 b hij,Hecke.diagonal]

theorem sandwich {p : Fin k} (hi : i ≠ p) (hj : i ≠ j)
    (hp : Acts d b n p j) (hm : Acts d b n i p) : Acts d b n i j := by
  obtain ⟨P,hP,hp⟩ := hp
  obtain ⟨M,hM,hm⟩ := hm
  refine ⟨P*M*P,mul_mem (mul_mem hP hM) hP,fun f x => ?_⟩
  change P (M (P f)) x = _
  rw [hp,hm,hp]
  apply congrArg (fun x => f x)
  have he := Equiv.symm_trans_swap_trans (b,i) (b,p) (Equiv.swap (b,p) (b,j))
  rw [Equiv.symm_swap,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne
    (show (b,i) ≠ (b,p) by simp [hi]) (show (b,i) ≠ (b,j) by simp [hj])] at he
  exact congrArg (fun e : Equiv.Perm (Sites k) => x ∘ e) he

theorem ascending (d : ℕ) (b : Bool) {j : Fin k} (hij : i.val < j.val) (hj : j.val < n) :
    Acts d b n i j := by
  by_cases h : i.val + 1 = j.val
  · exact step d b h hj
  let p : Fin k := ⟨j.val - 1,by omega⟩
  have hip : i.val < p.val := by dsimp [p]; omega
  have hpj : p.val + 1 = j.val := by dsimp [p]; omega
  exact sandwich (ne_of_lt hip) (ne_of_lt hij) (step d b hpj hj)
    (ascending d b (j:=p) hip (by omega))
termination_by j.val

theorem exchange (d : ℕ) (b : Bool) (hi : i.val < n) (hj : j.val < n) (hne : i ≠ j) :
    Acts d b n i j := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact ascending d b h hj
  obtain ⟨M,hM,hm⟩ := ascending d b h hi
  refine ⟨M,hM,fun f x => ?_⟩
  rw [hm,Hecke.exchange,Hecke.exchange,Equiv.swap_comm]

theorem letter_sum (d : ℕ) {r s : Sites k} (hrs : r ≠ s)
    (f : Space (Sites k) (Fin d)) (x : Sites k → Fin d) :
    (∑ u : Fin d, ∑ v : Fin d, letter r u v * letter s v u) f x =
      f (Hecke.exchange r s x) := by
  simp only [_root_.sum_apply,WithLp.ofLp_sum,Finset.sum_apply,
    mul_apply_eq_comp,letter_apply,Function.update_of_ne hrs.symm]
  rw [Finset.sum_eq_single (x r)]
  · simp [Hecke.exchange,Equiv.comp_swap_eq_update,Function.update_comm hrs]
  · intro u _ hu
    simp [Ne.symm hu]
  · simp

theorem same_side (d : ℕ) (b : Bool) (hne : i ≠ j)
    (f : Space (Sites k) (Fin d)) (x : Sites k → Fin d) :
    omega (oriented Prod.fst (b,i)) (oriented Prod.fst (b,j)) univ f x =
      f (Hecke.exchange (b,i) (b,j) x) := by
  have hh : (b,i) ≠ (b,j) := by simp [hne]
  cases b
  · exact letter_sum d hh f x
  · simp only [omega,oriented,if_true,Collective.dual,neg_mul_neg]
    rw [Finset.sum_comm]
    exact letter_sum d hh f x

def positions (k : ℕ) (b : Bool) (n : ℕ) : Finset (Sites k) :=
  univ.filter fun r => r.1 = b ∧ r.2.val < n

theorem pair {r s : Sites k} (d : ℕ) (hr : r ∈ positions k b n)
    (hs : s ∈ positions k b n) (hne : r ≠ s) :
    omega (oriented Prod.fst r) (oriented Prod.fst s) (univ : Finset (Fin d)) ∈ algebra b n := by
  obtain ⟨c,i⟩ := r
  obtain ⟨e,j⟩ := s
  simp only [positions,mem_filter,mem_univ,true_and] at hr hs
  obtain ⟨rfl,hi⟩ := hr
  obtain ⟨he,hj⟩ := hs
  subst e
  have hij : i ≠ j := by simpa using hne
  obtain ⟨M,hm,h⟩ := exchange d c hi hj hij
  refine (show omega (oriented Prod.fst (c,i)) (oriented Prod.fst (c,j))
    (univ : Finset (Fin d)) = M from ?_).symm ▸ hm
  apply ContinuousLinearMap.ext
  intro f
  apply PiLp.ext
  intro x
  rw [same_side d c hij,h]

theorem reorder {α ι V : Type*} [Fintype α] [AddCommMonoid V]
    (A B : Finset ι) (f : α → α → ι → ι → V) :
    (∑ u, ∑ v, ∑ i ∈ A, ∑ j ∈ B, f u v i j) =
      ∑ i ∈ A, ∑ j ∈ B, ∑ u, ∑ v, f u v i j := by
  rw [← sum_product' univ univ,← sum_product' A B]
  simp_rw [← sum_product' A B,← sum_product' univ univ]
  rw [Finset.sum_comm]

variable {A B D : Finset (Sites k)}

theorem pole_mem (d : ℕ) (hA : A ⊆ positions k b n) (hB : B ⊆ positions k b n)
    (hab : Disjoint A B) (h : ℝ) :
    pole Prod.fst A B (univ : Finset (Fin d)) h ∈ algebra b n := by
  rw [pole,Connection.residue]
  refine Subalgebra.smul_mem _ ?_ _
  rw [← Complex.coe_smul]
  refine Subalgebra.smul_mem _ ?_ _
  simp only [coupling,omega,block,Finset.sum_mul,Finset.mul_sum]
  rw [reorder B A]
  exact sum_mem fun s hs => sum_mem fun r hr =>
    pair d (hA hr) (hB hs) (fun he => Finset.disjoint_left.mp hab (he ▸ hr) hs)

theorem phi {W : O k d} {h : ℝ}
    (hA : A ⊆ positions k b n) (hB : B ⊆ positions k b n) (hD : D ⊆ positions k b n)
    (hab : Disjoint A B) (hbd : Disjoint B D)
    (hw : reassociate Prod.fst A B D univ h W) : W ∈ algebra b n := by
  refine mem.mpr fun R hr => ConnectionCommute.Phi.invariant hw ?_ ?_
  · exact mem.mp (pole_mem d hA hB hab h) R hr
  · exact mem.mp (pole_mem d hB hD hbd h) R hr

end FourierSchur.PrefixWords

end
end

-- Query Capacity Pulse
section

/-! # Lemma 6.1. Occupancy of a simultaneous pulse

A rectangle labels two sets of sites and an interval of letters. The
sign of each of its sides specifies a defining or a dual word. Keeping
these choices fixed gives one kind of interaction. A site is charged
at most once, even if many disjoint intervals use the same sites.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacity
open Finset PrefixCoordinates

structure Rect (S α : Type*) where
  A : Finset S
  B : Finset S
  I : Finset α

variable {S α ι : Type*} [DecidableEq S] {k M : ℕ}

def Rect.sites (z : Rect S α) := z.A ∪ z.B

def Apart (z w : Rect S α) : Prop := Disjoint z.sites w.sites ∨ Disjoint z.I w.I

theorem Apart.symm {z w : Rect S α} (h : Apart z w) : Apart w z :=
  h.imp (fun h => h.symm) (fun h => h.symm)

def Pulse (p : ι → Rect S α) : Prop :=
  (∀ i, Disjoint (p i).A (p i).B) ∧ Pairwise (fun i j => Apart (p i) (p j))

theorem pulse_list {p : List (Rect S α)} (h : ∀ r ∈ p, Disjoint r.A r.B)
    (hs : p.Pairwise Apart) : Pulse p.get := by
  refine ⟨fun i => h _ (List.get_mem _ _),?_⟩
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim (List.pairwise_iff_get.mp hs i j)
    (fun hh => (List.pairwise_iff_get.mp hs j i hh).symm)

variable [DecidableEq α]

def support (x : S → α) (z : Rect S α) :=
  z.sites.filter (fun i => x i ∈ z.I)

theorem Apart.disjoint {z w : Rect S α} (h : Apart z w) (x : S → α) :
    Disjoint (support x z) (support x w) := by
  refine disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨hs,ht⟩ := mem_filter.mp hi
  obtain ⟨hs',ht'⟩ := mem_filter.mp hj
  exact h.elim (fun he => disjoint_left.mp he hs hs') (fun he => disjoint_left.mp he ht ht')

def side (x : Sites k → α) (b : Bool) (I : Finset α) (T : Finset (Sites k)) :=
  T.filter fun i => i.1 = b ∧ x i ∈ I

theorem side_bound (x : Sites k → α) (b : Bool) (I : Finset α) (T : Finset (Sites k)) :
    (side x b I T).card ≤ k := by
  have hi : Set.InjOn Prod.snd (side x b I T : Set (Sites k)) := by
    intro i hi j hj he
    exact Prod.ext ((mem_filter.mp hi).2.1.trans (mem_filter.mp hj).2.1.symm) he
  rw [← card_image_of_injOn hi]
  simpa using card_le_univ ((side x b I T).image Prod.snd)

def occupied (x : Sites k → α) (a b : Bool) (z : Rect (Sites k) α) :=
  max (side x a z.I z.A).card (side x b z.I z.B).card

theorem occupied_le (x : Sites k → α) (a b : Bool) (z : Rect (Sites k) α) :
    occupied x a b z ≤ k :=
  max_le (side_bound ..) (side_bound ..)

theorem occupied_support (x : Sites k → α) (a b : Bool) (z : Rect (Sites k) α) :
    occupied x a b z ≤ (support x z).card := by
  apply max_le <;> apply card_le_card <;> intro i hi <;>
    obtain ⟨hm,_,hc⟩ := mem_filter.mp hi
  · exact mem_filter.mpr ⟨mem_union.mpr (.inl hm),hc⟩
  · exact mem_filter.mpr ⟨mem_union.mpr (.inr hm),hc⟩

variable [Fintype ι] {p : ι → Rect (Sites k) α}

theorem Pulse.total (hp : Pulse p) (x : Sites k → α) (a b : Bool) (hk : k ≤ M) :
    ∑ i, occupied x a b (p i) ≤ 2*M := by
  have hd : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint (fun i => support x (p i)) :=
    fun i _ j _ hij => (hp.2 hij).disjoint x
  calc
    _ ≤ ∑ i, (support x (p i)).card := sum_le_sum fun _ _ => occupied_support ..
    _ = (univ.biUnion fun i => support x (p i)).card := (card_biUnion hd).symm
    _ ≤ Fintype.card (Sites k) := card_le_univ _
    _ ≤ 2*M := by simpa [Sites] using Nat.mul_le_mul_left 2 hk

theorem Pulse.bound (hp : Pulse p) (x : Sites k → α) (a b : Bool) (hk : k ≤ M) (K : ℕ) :
    (bucket M (fun i => occupied x a b (p i)) K).card ≤ 4*M/K :=
  slots _ (fun _ => (occupied_le ..).trans hk) (hp.total x a b hk) K

end FourierSchur.QueryCapacity

end
end
