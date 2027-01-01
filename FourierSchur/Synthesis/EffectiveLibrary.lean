import FourierSchur.RepresentationTheory.YoungClassification
import FourierSchur.Interactions.TwistSites
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.CStarAlgebra.Matrix
import FourierSchur.Interactions.PhaseLogCalls
import FourierSchur.CircuitPrimitives.ElementarySeries
import FourierSchur.RepresentationTheory.CharacterIsomorphism
import FourierSchur.MainResults.TransformDefinitions
import FourierSchur.Synthesis.DenseLibrary
import FourierSchur.Interactions.PhaseLogBounds
import FourierSchur.HarmonicAnalysis.PulseGridBoxes

-- Exterior Power Moment Vacuum
section

/-! Vacuum boundary on either end of an ordered word of exterior entries. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.ExteriorPowerMoment
open Transfer Finset
open scoped Classical
variable {κ G : Type} [DecidableEq κ] [DecidableEq G] {N r : ℕ}

def ket (κ : Type) (I : Finset (Fin N)) : States κ N :=
  fun x => if x = (fun _ => I) then 1 else 0

theorem site_ket (i : κ) (I : Finset (Fin N)) {u : Fin N} (hu : u ∉ I) (v : Fin N) :
    site i (E u v) (ket κ I) = 0 := by
  funext x
  have h : Function.update x i (insert u ((x i).erase v)) ≠ (fun _ => I) := by
    intro he
    apply hu
    have hh : insert u ((x i).erase v) = I := by
      simpa only [Function.update_self] using congrFun he i
    rw [← hh]
    exact mem_insert_self _ _
  rw [site_E]
  simp [ket,h]

theorem entry_ket (r : ℕ) (g : G) (I : Finset (Fin N)) {u : Fin N} (hu : u ∉ I)
    (v : Fin N) : entry r g u v (ket _ I) = 0 := by
  simp [entry,total,LinearMap.sum_apply,site_ket _ I hu]

theorem site_bra (i : κ) (I : Finset (Fin N)) {u v : Fin N} (h : v ∉ I ∨ u ∈ I)
    (f : States κ N) :
    site i (E u v) f (fun _ => I) = if u = v ∧ v ∈ I then f (fun _ => I) else 0 := by
  rw [site_E]
  by_cases hv : v ∈ I
  · have hu := h.resolve_left (not_not.mpr hv)
    by_cases he : u = v
    · subst u
      simp only [hv,if_true,notMem_erase,if_false,signAt_erase hv,lt_self_iff_false,
        insert_erase hv,← mul_assoc,signAt_sq,one_mul,and_self]
      rw [Function.update_eq_self i (fun _ => I)]
    · simp [he,hv,hu]
  · simp [hv]

theorem entry_bra (hr : 0 < r) (g : G) (I : Finset (Fin N)) {u v : Fin N}
    (h : v ∉ I ∨ u ∈ I) (f : States (G × Fin r) N) :
    entry r g u v f (fun _ => I) = if u = v ∧ v ∈ I then f (fun _ => I) else 0 := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  simp only [entry,total,LinearMap.smul_apply,Pi.smul_apply,LinearMap.sum_apply,
    Finset.sum_apply,site_bra _ I h,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,smul_eq_mul,← mul_assoc,inv_mul_cancel₀ hr',one_mul]

end FourierSchur.ExteriorPowerMoment

end
end

-- Connection Scalar
section

/-!
# Triviality on commuting residues and same-level commutation

This includes the singleton-alphabet base case of Lemma 6.3. The
solution stripped of both endpoint factors is constant whenever the
two residues commute.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.ConnectionScalar
open Set Filter Connection ConnectionCommute NormedSpace
open scoped Topology

variable {A : Type*} [CStarAlgebra A]

def folded (X Y : A) (U : ℝ → A) : ℝ → A :=
  stripped Y (fun t => stripped X U (1-t))

theorem folded_deriv {X Y : A} (hc : Commute X Y) {U : ℝ → A}
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt U (phi X Y t * U t) t)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt (folded X Y U) 0 t := by
  have h : 1-t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hx := stripped_deriv X ((1-t-1)⁻¹ • Y) U h.1 (hd _ h)
  have hr : HasDerivAt (fun r : ℝ => 1-r) (-1) t := (hasDerivAt_id' t).const_sub 1
  have hg : HasDerivAt (fun r => stripped X U (1-r))
      ((t⁻¹ • Y + 0) * stripped X U (1-t)) t := by
    refine (hx.scomp (h := fun r => 1-r) t hr).congr_deriv ?_
    rw [neg_one_smul,show 1-t-1 = -t by ring,inv_neg,neg_smul _ Y,neg_mul,mul_neg,neg_neg,
      add_zero,stripped,← mul_assoc, ((hc.smul_left (-Real.log (1-t))).exp_left.smul_right (t⁻¹)).eq,mul_assoc]
  have hh := stripped_deriv Y 0 _ ht.1 hg
  rw [zero_mul,mul_zero] at hh
  exact hh

theorem reflected_frame (X : A) :
    Tendsto (fun t : ℝ => exp ((-Real.log (1-t)) • X)) (𝓝[>] 0) (𝓝 1) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hc : ContinuousAt (fun t : ℝ => exp ((-Real.log (1-t)) • X)) 0 := by
    exact exp_continuous.continuousAt.comp
      (((continuousAt_const.sub continuousAt_id).log (by simp)).neg.smul continuousAt_const)
  simpa using hc.continuousWithinAt (s := Ioi 0) |>.tendsto

theorem trivial_phi {X Y W : A} (hc : Commute X Y) (h : Phi X Y W) : W = 1 := by
  obtain ⟨hX,hY,_,U,h0,hd,ht⟩ := h
  have hsk (t : ℝ) (_ : t ∈ Ioo (0:ℝ) 1) : star (phi X Y t) = -phi X Y t := by
    simp [phi, star_smul,hX,hY,add_comm]
  have hu := propagator_unitary isOpen_Ioo isPreconnected_Ioo hsk hd
    (by norm_num : (1/2:ℝ) ∈ Ioo (0:ℝ) 1) h0
  obtain ⟨u,hu',hf,_⟩ := phi_finite X Y U hX hu hd
  obtain ⟨v,_,hg,_⟩ := phi_finite Y X (fun t => U (1-t)) hY
    (fun t h => hu (1-t) ⟨by linarith [h.2],by linarith [h.1]⟩) (reflected_phi X Y U hd)
  have hv : u = v := by
    have h₁ := (reflected_frame Y).mul hf
    have h₂ := (reflected_frame X).mul hg
    rw [one_mul] at h₁ h₂
    refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t h
    have h' : 1-t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [h.2],by linarith [h.1]⟩
    have he := isOpen_Ioo.is_const_of_deriv_eq_zero (f := folded X Y U) isPreconnected_Ioo
      (fun t h => (folded_deriv hc hd t h).differentiableAt.differentiableWithinAt)
      (fun t h => (folded_deriv hc hd t h).deriv) h h'
    simp only [folded,stripped,sub_sub_cancel] at he
    rw [← mul_assoc, ← ((hc.smul_left (-Real.log (1-t))).smul_right (-Real.log t)).exp.eq,mul_assoc] at he
    exact he
  subst v
  have hw : W = u * star u := tendsto_nhds_unique ht (hg.mul hf.star)
  exact hw.trans (Unitary.mul_star_self_of_mem hu')

open CombCommute TransportBracket

/-- Exact commutation of the two regularized rotations, including the
    endpoint counterterms and the common real deformation. -/
theorem rotations_commute {S I : Type} [Fintype S] [Fintype I] [DecidableEq I]
    {R : Type} [CStarAlgebra R] {E : S → I → I → R} (hE : Laws E) {n : ℕ}
    (f : S → Fin (2^n)) {x y : S → ℂ} (hd : ∀ s, x s * y s = 0)
    {i j : Fin (2^n)} (hij : i < j) (δ : ℂ) (h : ℝ) {V W : R}
    (hv : Phi (residue h (ham E δ (left f x i false) (right f x y i false) 1 1))
      (residue h (ham E δ (left f x i true) (right f x y i true) 1 1)) V)
    (hw : Phi (residue h (ham E δ (left f x j false) (right f x y j false) 1 1))
      (residue h (ham E δ (left f x j true) (right f x y j true) 1 1)) W) :
    Commute V W := by
  apply hv.commute hw <;>
    exact ((((rotations hE f hd hij _ _).smul_left h).smul_left (-Complex.I)).smul_right h).smul_right
      (-Complex.I)

end FourierSchur.ConnectionScalar

end
end

-- Query Segments
section

/-! # Chaining short unitary propagation segments in the proof of Lemma 6.1 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegments
open Set NormedSpace Filter Topology Connection ConnectionCommute
variable {A : Type*} [CStarAlgebra A]

inductive Uses (ok : (ℝ → A) → Prop) : ℕ → A → Prop
| empty : Uses ok 0 1
| one (H V : ℝ → A) (hk : ok H) (h0 : V 0 = 1)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, V t ∈ unitary A)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt V (H t * V t) t) :
    Uses ok 1 (V 1)
| join {n m : ℕ} {U V : A} (hu : Uses ok n U) (hv : Uses ok m V) : Uses ok (n+m) (U*V)

variable {ok : (ℝ → A) → Prop} {n : ℕ} {X Y W : A}

theorem Uses.unit (h : Uses ok n W) : W ∈ unitary A := by
  induction h with
  | empty => exact (unitary A).one_mem
  | one _ _ _ _ hu _ => exact hu 1 ⟨zero_le_one,le_rfl⟩
  | join _ _ ih ik => exact (unitary A).mul_mem ih ik

theorem Uses.mono {ok' : (ℝ → A) → Prop} (h : Uses ok n W)
    (hk : ∀ H, ok H → ok' H) : Uses ok' n W := by
  induction h with
  | empty => exact .empty
  | one H V hp h0 hu hd => exact .one H V (hk H hp) h0 hu hd
  | join _ _ ih ik => exact ih.join ik

theorem Uses.orbit {U H : ℝ → A} (hk : ok H)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, U t ∈ unitary A)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt U (H t * U t) t) :
    Uses ok 1 (U 1 * star (U 0)) := by
  have h0 := hu 0 ⟨le_rfl,zero_le_one⟩
  refine .one H (fun t => U t * star (U 0)) hk (Unitary.mul_star_self_of_mem h0)
    (fun t ht => (unitary A).mul_mem (hu t ht) (Unitary.star_mem h0)) ?_
  intro t ht
  simpa only [mul_assoc] using (hd t ht).mul_const (star (U 0))

theorem Uses.subdivision (U : ℕ → ℝ → A) (H : ℕ → ℝ → A)
    (hk : ∀ i < n, ok (H i))
    (hu : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, U i t ∈ unitary A)
    (hd : ∀ i < n, ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (U i) (H i t * U i t) t)
    (hc : ∀ i, U i 1 = U (i+1) 0) :
    Uses ok n (U n 0 * star (U 0 0)) := by
  induction n with
  | zero =>
    rw [Unitary.mul_star_self_of_mem (hu 0 0 ⟨le_rfl,zero_le_one⟩)]
    exact .empty
  | succ n ih =>
    have step := Uses.orbit (hk n (Nat.lt_succ_self _)) (hu n) (hd n (Nat.lt_succ_self _))
    have j := step.join (ih (fun i hi => hk i (Nat.lt_succ_of_lt hi))
      (fun i hi => hd i (Nat.lt_succ_of_lt hi)))
    rw [hc, mul_assoc, ← mul_assoc (star (U n 0)),
      Unitary.star_mul_self_of_mem (hu n 0 ⟨le_rfl,zero_le_one⟩), one_mul, Nat.add_comm] at j
    exact j

theorem Uses.constant (hX : star X = -X) (hk : ok (fun _ => X)) :
    Uses ok 1 (exp X) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have h0 : exp ((0:ℝ) • X) = 1 := by rw [zero_smul,exp_zero]
  have h1 : exp ((1:ℝ) • X) = exp X := by rw [one_smul]
  rw [← h1]
  refine .one _ (fun t : ℝ => exp (t • X)) hk h0 ?_ (fun t _ => hasDerivAt_exp_smul_const' X t)
  intro t _
  apply exp_mem_unitary_of_mem_skewAdjoint
  change star (t • X) = -(t • X)
  rw [star_smul,star_trivial,hX,smul_neg]

theorem Uses.repeat_frame (hX : star X = -X) {r : ℝ} (hk : ok (fun _ => r • X))
    (n : ℕ) : Uses ok n (exp (((n:ℝ)*r) • X)) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul,zero_smul,exp_zero]; exact .empty
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_smul,
      exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)]
    exact ih.join (Uses.constant (by rw [star_smul,star_trivial,hX,smul_neg]) hk)

theorem Uses.frame (hn : 0 < n) (hX : star X = -X) {r : ℝ}
    (hk : ok (fun _ => (r / n) • X)) : Uses ok n (exp (r • X)) := by
  simpa only [mul_div_cancel₀ _ (show (n : ℝ) ≠ 0 by positivity)] using Uses.repeat_frame hX hk n

theorem strip_star (hX : star X = -X) (U : ℝ → A) (x : ℝ) :
    star (stripped X U x) = star (U x) * exp (Real.log x • X) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [stripped,star_mul,star_exp,star_smul,star_trivial (-Real.log x),hX,smul_neg,neg_smul,neg_neg]

theorem regularized_value {F G : ℝ → A} {K t : ℝ} (hr : Regularized F G K)
    (hl : Tendsto (transport F G) (𝓝[>] 0) (𝓝 W)) (ht : t ∈ Ioc (0:ℝ) (1/2)) :
    ‖transport F G t - W‖ ≤ K*t := by
  obtain ⟨V,_,hv,hb⟩ := hr
  rw [tendsto_nhds_unique hl hv]
  exact hb t ht

end FourierSchur.QuerySegments

end
end

-- Twist Flat
section

/-! # F.2. A unitary parallel frame for a flat connection on an open rectangle -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistFlat
open Set Filter Connection
open scoped Topology

variable {A : Type*} [CStarAlgebra A]
variable {I J : Set ℝ} {x y t s : ℝ}
variable {F G H U : ℝ → ℝ → A}

/-- Compare the exact transverse evolution at y with the linearized step
from x, after pulling both back to the initial point. -/
def variation (U G : ℝ → ℝ → A) (x y t : ℝ) : A :=
  star (U y t) * (U x t + (y-x) • (G x t * U x t))

theorem variation_norm (h : U y t ∈ unitary A) :
    ‖U y t - U x t - (y-x) • (G x t * U x t)‖ = ‖variation U G x y t - 1‖ := by
  rw [show U y t - U x t - (y-x) • (G x t * U x t) =
    U y t - (U x t + (y-x) • (G x t * U x t)) by abel,norm_sub_rev,← CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem h),
    mul_sub,(Unitary.mem_iff.mp h).1]
  rfl

theorem variation_deriv
    (hux : HasDerivAt (U x) (F x t * U x t) t)
    (huy : HasDerivAt (U y) (F y t * U y t) t)
    (hg : HasDerivAt (G x) (H x t) t)
    (hs : star (F y t) = -F y t)
    (hc : Commute (F x t) (G x t)) :
    HasDerivAt (variation U G x y) (star (U y t) * (defect F G H x y t * U x t)) t := by
  have he := huy.star.mul (hux.add ((hg.mul hux).const_smul (y-x)))
  rw [star_mul,hs] at he
  have hgf : G x t * (F x t * U x t) = F x t * (G x t * U x t) := by
    rw [← mul_assoc,← hc.eq,mul_assoc]
  convert he using 1
  · rfl
  simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,defect,mul_neg,neg_mul,add_mul,mul_add,sub_mul,mul_sub,smul_mul_assoc,
    mul_smul_comm,smul_add,smul_sub,smul_neg,mul_assoc,hgf]
  abel

theorem variation_bound (hJ : IsPreconnected J) (hs : s ∈ J) (ht : t ∈ J)
    (hux : ∀ u ∈ J, U x u ∈ unitary A ∧ HasDerivAt (U x) (F x u * U x u) u)
    (huy : ∀ u ∈ J, U y u ∈ unitary A ∧ HasDerivAt (U y) (F y u * U y u) u)
    (hg : ∀ u ∈ J, HasDerivAt (G x) (H x u) u)
    (hsk : ∀ u ∈ J, star (F y u) = -F y u)
    (hc : ∀ u ∈ J, Commute (F x u) (G x u))
    {M : ℝ} (hm : ∀ u ∈ uIcc s t, ‖defect F G H x y u‖ ≤ M) :
    ‖U y t - U x t - (y-x) • (G x t * U x t)‖ ≤
      M * ‖t-s‖ + ‖U y s - U x s - (y-x) • (G x s * U x s)‖ := by
  have hj : uIcc s t ⊆ J := (isPreconnected_iff_ordConnected.mp hJ).uIcc_subset hs ht
  let D := fun u => star (U y u) * (defect F G H x y u * U x u)
  have hd (u : ℝ) (hu : u ∈ uIcc s t) : HasDerivAt (variation U G x y) (D u) u :=
    variation_deriv (hux u (hj hu)).2 (huy u (hj hu)).2 (hg u (hj hu))
      (hsk u (hj hu)) (hc u (hj hu))
  have he (u : ℝ) (hu : u ∈ uIcc s t) : ‖D u‖ ≤ M := by
    rw [show D u = star (U y u) * (defect F G H x y u * U x u) from rfl,
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (huy u (hj hu)).1),
      CStarRing.norm_mul_mem_unitary _ (hux u (hj hu)).1]
    exact hm u hu
  have h₁ := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hd z hz).hasDerivWithinAt) he left_mem_uIcc right_mem_uIcc
  rw [variation_norm (huy t ht).1,variation_norm (huy s hs).1]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (variation U G x y s) _).trans
    (add_le_add h₁ le_rfl)

theorem exchange (hoi : IsOpen I) (hoj : IsOpen J) (hcj : IsPreconnected J)
    (hx : x ∈ I) (hs : s ∈ J) (ht : t ∈ J)
    (hf : ContinuousOn (Function.uncurry F) (I ×ˢ J))
    (hg : ContinuousOn (Function.uncurry G) (I ×ˢ J))
    (hh : ContinuousOn (Function.uncurry H) (I ×ˢ J))
    (h : ∀ y ∈ I, ∀ u ∈ J, star (F y u) = -F y u ∧ star (G y u) = -G y u ∧
      Commute (F y u) (G y u) ∧ HasDerivAt (fun r => F r u) (H y u) y ∧
      HasDerivAt (G y) (H y u) u)
    (hu : ∀ y ∈ I, ∀ u ∈ J, U y u ∈ unitary A ∧ HasDerivAt (U y) (F y u * U y u) u)
    (h0 : HasDerivAt (fun r => U r s) (G x s * U x s) x) :
    HasDerivAt (fun r => U r t) (G x t * U x t) x := by
  apply HasDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  let c := ε / (‖t-s‖ + 1)
  have hp : 0 < c := by unfold c; positivity
  have hj : uIcc s t ⊆ J := (isPreconnected_iff_ordConnected.mp hcj).uIcc_subset hs ht
  have hd := defect_small hoi hoj hx isCompact_uIcc hj hf hg hh
    (fun y hy u hu => (h y hy u hu).2.2.2.1) hp
  filter_upwards [hd,h0.isLittleO.bound hp,hoi.mem_nhds hx] with y hdy h0y hy
  have hle := variation_bound hcj hs ht (hu x hx) (hu y hy)
    (fun u hu => (h x hx u hu).2.2.2.2)
    (fun u hu => (h y hy u hu).1) (fun u hu => (h x hx u hu).2.2.1) hdy
  refine hle.trans ((add_le_add le_rfl h0y).trans (le_of_eq ?_))
  change c * ‖y-x‖ * ‖t-s‖ + c * ‖y-x‖ = ε * ‖y-x‖
  unfold c
  field_simp

theorem cover (ho : IsOpen I) (hc : IsPreconnected I) (hs : s ∈ I) (ht : t ∈ I) :
    ∃ a b, s ∈ Ioo a b ∧ t ∈ Ioo a b ∧ Icc a b ⊆ I := by
  have hj : uIcc s t ⊆ I := (isPreconnected_iff_ordConnected.mp hc).uIcc_subset hs ht
  have hmin : min s t ∈ I := hj ⟨le_rfl,min_le_max⟩
  have hmax : max s t ∈ I := hj ⟨min_le_max,le_rfl⟩
  obtain ⟨a,b,hm,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hmin)
  obtain ⟨c,d,hM,hcd⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hmax)
  obtain ⟨l,hl,hl'⟩ := exists_between hm.1
  obtain ⟨u,hu,hu'⟩ := exists_between hM.2
  exact ⟨l,u,⟨lt_of_lt_of_le hl' (min_le_left _ _),lt_of_le_of_lt (le_max_left _ _) hu⟩,
    ⟨lt_of_lt_of_le hl' (min_le_right _ _),lt_of_le_of_lt (le_max_right _ _) hu⟩,
    hc.Icc_subset (hab ⟨hl,hl'.trans hm.2⟩) (hcd ⟨hM.1.trans hu,hu'⟩)⟩

theorem flat [Nontrivial A] (hoi : IsOpen I) (hoj : IsOpen J)
    (hci : IsPreconnected I) (hcj : IsPreconnected J)
    {x₀ t₀ : ℝ} (hx : x₀ ∈ I) (ht : t₀ ∈ J) (F G H : ℝ → ℝ → A)
    (hf : ContinuousOn (Function.uncurry F) (I ×ˢ J))
    (hg : ContinuousOn (Function.uncurry G) (I ×ˢ J))
    (hh : ContinuousOn (Function.uncurry H) (I ×ˢ J))
    (h : ∀ x ∈ I, ∀ t ∈ J, star (F x t) = -F x t ∧ star (G x t) = -G x t ∧
      Commute (F x t) (G x t) ∧ HasDerivAt (fun r => F r t) (H x t) x ∧
      HasDerivAt (G x) (H x t) t) :
    ∃ U : ℝ → ℝ → A, ∀ x ∈ I, ∀ t ∈ J, U x t ∈ unitary A ∧
      HasDerivAt (U x) (F x t * U x t) t ∧ HasDerivAt (fun r => U r t) (G x t * U x t) x := by
  have hg0 : ContinuousOn (fun x => G x t₀) I :=
    hg.comp (f := fun x => (x,t₀)) (s := I) (Continuous.prodMk_left t₀).continuousOn
      (fun _ h => ⟨h,ht⟩)
  obtain ⟨V,_,hv,dv⟩ := propagator I x₀ hx _ hg0 (fun x hx => (h x hx t₀ ht).2.1)
    (fun _ ht => cover hoi hci hx ht)
  have hF (x : ℝ) (hx : x ∈ I) : ContinuousOn (F x) J :=
    hf.comp (f := fun t => (x,t)) (s := J) (Continuous.prodMk_right x).continuousOn
      (fun _ h => ⟨hx,h⟩)
  choose! W hW hw dw using fun x (hx : x ∈ I) =>
    propagator J t₀ ht _ (hF x hx) (fun t ht => (h x hx t ht).1) (fun _ hs => cover hoj hcj ht hs)
  let U := fun x t => W x t * V x
  have hu (x : ℝ) (hx : x ∈ I) (t : ℝ) (ht : t ∈ J) :
      U x t ∈ unitary A ∧ HasDerivAt (U x) (F x t * U x t) t := by
    refine ⟨(unitary A).mul_mem (hw x hx t ht) (hv x hx),?_⟩
    have e := (dw x hx t ht).mul_const (V x)
    rw [mul_assoc] at e
    exact e
  have h0 (x : ℝ) (hx : x ∈ I) : U x t₀ = V x := by simp only [U,hW x hx,one_mul]
  refine ⟨U,fun x hx t ht' => ⟨(hu x hx t ht').1,(hu x hx t ht').2,?_⟩⟩
  apply exchange hoi hoj hcj hx ht ht' hf hg hh h hu
  rw [h0 x hx]
  exact (dv x hx).congr_of_eventuallyEq (Filter.eventually_of_mem (hoi.mem_nhds hx) h0)

end FourierSchur.TwistFlat

end
end

-- Twist Flow
section

/-! # Lemma F.2. Comparison of unitary evolutions on a compact segment -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistFlow
open Set FourierSchur.TwistNear FourierSchur.Connection

variable {A : Type*} [CStarAlgebra A] {U V F G : ℝ → A} {a b C : ℝ} {S : Set ℝ}

structure Flow (S : Set ℝ) (F U : ℝ → A) : Prop where
  unit : ∀ x ∈ S, U x ∈ unitary A
  ode : ∀ x ∈ S, HasDerivAt U (F x * U x) x
  skew : ∀ x ∈ S, star (F x) = -F x

theorem Flow.restrict {T : Set ℝ} (h : Flow S F U) (ht : T ⊆ S) : Flow T F U :=
  ⟨fun x hx => h.unit x (ht hx),fun x hx => h.ode x (ht hx),fun x hx => h.skew x (ht hx)⟩

theorem Flow.seg (h : Flow S F U) (ha : a ∈ S) (hb : b ∈ S) : TwistNear.seg U a b ∈ unitary A :=
  seg_unit (h.unit a ha) (h.unit b hb)

theorem Flow.gram (hu : Flow S F U) (hv : Flow S G V) (x : ℝ) (hx : x ∈ S) :
    HasDerivAt (fun t => star (V t)*U t) (star (V x)*(F x - G x)*U x) x := by
  refine ((hv.ode x hx).star.mul (hu.ode x hx)).congr_deriv ?_
  simp only [star_mul,hv.skew x hx,mul_neg,neg_mul,sub_mul,mul_sub,mul_assoc]
  abel

theorem Flow.compare (hu : Flow (Icc a b) F U) (hv : Flow (Icc a b) G V)
    (hab : a ≤ b) (he : ∀ x ∈ Icc a b, ‖F x-G x‖ ≤ C) :
    ‖TwistNear.seg U a b - TwistNear.seg V a b‖ ≤ C*(b-a) := by
  let f := fun t => star (V t) * U t
  have hd (x : ℝ) (hx : x ∈ Icc a b) : DifferentiableAt ℝ f x :=
    (hu.gram hv x hx).differentiableAt
  have hb (x : ℝ) (hx : x ∈ Icc a b) : ‖deriv f x‖ ≤ C := by
    rw [show deriv f x = _ from (hu.gram hv x hx).deriv,
      CStarRing.norm_mul_mem_unitary _ (hu.unit x hx),
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hv.unit x hx))]
    exact he x hx
  have ht := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hd hb
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hab)] at ht
  rw [seg_dist (hu.unit a (left_mem_Icc.mpr hab)) (hv.unit b (right_mem_Icc.mpr hab))]
  exact ht

theorem Flow.reverse (hu : Flow S F U) (r : ℝ) {T : Set ℝ}
    (h : ∀ x ∈ T, r-x ∈ S) : Flow T (fun x => -F (r-x)) (fun x => U (r-x)) := by
  refine ⟨fun t ht => hu.unit _ (h t ht),fun t ht => ?_,fun t ht => ?_⟩
  · have hd : HasDerivAt (fun x => r-x) (-1) t := (hasDerivAt_id' t).const_sub r
    refine ((hu.ode _ (h t ht)).scomp (h:=fun x => r-x) t hd).congr_deriv ?_
    rw [neg_one_smul,neg_mul]
  · rw [star_neg,hu.skew _ (h t ht)]

theorem Flow.conjugate (hu : Flow S F U) {X : A} (hx : X ∈ unitary A) :
    Flow S (fun x => star X * F x * X) (fun x => star X * U x) := by
  refine ⟨fun t ht => (unitary A).mul_mem (Unitary.star_mem hx) (hu.unit t ht),
    fun t ht => ?_,fun t ht => ?_⟩
  · refine ((hu.ode t ht).const_mul (star X)).congr_deriv ?_
    rw [mul_assoc,← mul_assoc X,(Unitary.mem_iff.mp hx).2,one_mul,mul_assoc]
  · rw [star_mul,star_mul,star_star,hu.skew t ht,neg_mul,mul_neg,mul_assoc]

theorem conjugate_seg (U : ℝ → A) (X : A) (a b : ℝ) :
    seg (fun x => star X * U x) a b = star X * seg U a b * X := by
  simp [seg,star_mul,mul_assoc]

theorem conjugate_distance {X G F : A} (hx : X ∈ unitary A) (hg : Commute G X) :
    ‖star X * F * X - G‖ = ‖F-G‖ := by
  have h : star X * G * X = G := by
    rw [mul_assoc,hg.eq,← mul_assoc,(Unitary.mem_iff.mp hx).1,one_mul]
  exact (show star X * F * X - G = star X * (F-G) * X by
    rw [mul_sub,sub_mul,h]) ▸ by
      rw [CStarRing.norm_mul_mem_unitary _ hx,CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hx)]

end FourierSchur.TwistFlow

end
end

-- Phase Log Derivative
section

/-!
# Quantitative phase differentiation on real interpolation centers

The logarithmic derivative controls the velocity of the actual phase.
The bounds use only the real-part estimate, so no a priori bound on the
winding number enters.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PhaseLogDerivative
open PhaseLogBounds PhaseLog PhaseTaylor PhaseTaylorReal Transport Set Metric

variable {K M R c : ℝ} {f L : ℂ → ℂ}

theorem complex_derivative_bound (h : Branch K M f L) (hr : 0 < R)
    (hd : ball (c:ℂ) R ⊆ Ω K) : ‖deriv L (c:ℂ)‖ * R ≤ 2*M := by
  have hc := coefficient_bound_re hr (h.diff.mono hd) (fun z hz => h.bound z (hd hz))
    (by decide : 0 < 1)
  simpa [coefficient] using hc

theorem logarithmic_derivative (h : Branch K M f L) (hf : DifferentiableOn ℂ f (Ω K))
    (hr : 0 < R) (hd : ball (c:ℂ) R ⊆ Ω K) :
    ‖deriv f (c:ℂ) / f c‖ ≤ 2*M/R := by
  rw [← (h.derivative hf c (hd (mem_ball_self hr))).deriv]
  exact (le_div_iff₀ hr).mpr (complex_derivative_bound h hr hd)

theorem imaginary_on_interval (h : Branch K M f L) (hf : DifferentiableOn ℂ f (Ω K))
    (hk : 0 < K) (hc : c ∈ Ioo (-1:ℝ) 0) : (deriv f (c:ℂ) / f c).re = 0 := by
  have hr := (h.derivative hf c (omega_real hk (Ioo_subset_Icc_self hc))).real_of_complex
  refine hr.unique ((hasDerivAt_const c (0:ℝ)).congr_of_eventuallyEq ?_)
  exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hc)
    fun t ht => h.real t (Ioo_subset_Icc_self ht)

theorem real_phase_derivative (h : Branch K M f L) (hf : DifferentiableOn ℂ f (Ω K))
    (hc : (c:ℂ) ∈ Ω K) : HasDerivAt (phase L) ((deriv f (c:ℂ) / f c).im / 2) c := by
  have he := (((h.derivative hf c hc).const_mul (-Complex.I)).real_of_complex).div_const 2
  unfold phase
  simpa [Complex.mul_re] using he

theorem real_phase_bound (h : Branch K M f L) (hf : DifferentiableOn ℂ f (Ω K))
    (hr : 0 < R) (hd : ball (c:ℂ) R ⊆ Ω K) : |deriv (phase L) c| ≤ M/R := by
  rw [(real_phase_derivative h hf (hd (mem_ball_self hr))).deriv,abs_div,abs_of_pos
    (by norm_num : (0:ℝ)<2)]
  have hh := (Complex.abs_im_le_norm _).trans (logarithmic_derivative h hf hr hd)
  rw [mul_div_assoc] at hh
  linarith

open Matrix PhaseLogLine
variable {ι : Type*} [Fintype ι]
  {S : ℂ → Matrix ι ι ℂ} {v : ι → ℂ} {w : ℝ → ι → ℂ}

/-- The scalar quadratic is exactly v-transpose times Q times v.
    The form is bilinear so it preserves holomorphic dependence. -/
theorem bilinear (S : ℂ → Matrix ι ι ℂ) (v : ι → ℂ) (z : ℂ) :
    quadratic S v z = v ⬝ᵥ (Q (S z) *ᵥ v) := by
  rw [Q,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
  simp only [quadratic,dotProduct,sq]

variable [DecidableEq ι]

theorem eigenvalue (hK : 0 < K) (hs : AnalyticPath K M S) (g : Line S v w)
    (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 0) : Q (S x) *ᵥ v = quadratic S v x • v := by
  obtain ⟨L,hL,hf⟩ := line_phase hK hs g
  rw [Q_on_line (hs.isometry _ hx) g.base_real (g.real _ hx) (hf x hx),
    ← hL.phase_value hK x hx, two_mul, cis_add, sq]

end FourierSchur.PhaseLogDerivative

end
end

-- Phase Log Operator
section

/-!
# Passing from the operator norm in F.4 to the scalar bound in 6.4
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PhaseLogOperator
open Transport PhaseLogLine Set Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K M : ℝ} {S : ℂ → Matrix ι ι ℂ}

/-- The entrywise analytic assumptions and sum-of-squares estimate follow
    from holomorphy and the ordinary Hilbert-space operator norm bound. -/
theorem from_operator (hs : DifferentiableOn ℂ S (Ω K))
    (hb : ∀ z ∈ Ω K, ‖S z‖ ≤ Real.exp M)
    (hu : ∀ a ∈ Icc (-1:ℝ) 0, (S a)ᴴ * S a = 1) (h₀ : S 0 = 1) :
    AnalyticPath K (2*M) S := by
  refine ⟨?_,?_,hu,h₀⟩
  · intro i j
    let P := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
    exact P.differentiable.comp_differentiableOn hs
  · intro z hz u h
    let x := (EuclideanSpace.equiv ι ℂ).symm u
    have hx : ‖x‖ ^ 2 = 1 := (EuclideanSpace.norm_sq_eq x).trans h
    have hle := pow_le_pow_left₀ (norm_nonneg _) ((S z).l2_opNorm_mulVec x) 2
    rw [mul_pow,hx,mul_one,EuclideanSpace.norm_sq_eq] at hle
    refine hle.trans ?_
    rw [two_mul,Real.exp_add,← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb z hz) 2

/-- Absorb the doubling of the growth exponent in the fixed large-L
    constant. -/
theorem twice_growth {C L : ℝ} (hL : 1 ≤ L) (hm : M ≤ Real.exp (C*L)) :
    2*M ≤ Real.exp ((C+1)*L) := by
  rw [add_mul,one_mul,Real.exp_add,mul_comm (Real.exp (C*L))]
  have ht : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)).trans
    (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le)

end FourierSchur.PhaseLogOperator

end
end

-- Phase Log Result
section

/-!
# Uniform phase correction from the hypotheses of Lemmas 6.3 and F.4

The degree is independent of the phase and the retained real parameter.
The cut depth depends only on K. In particular the zero-length interval
uses the same list structure, with all query times set to zero.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PhaseLogResult
open Transport PhaseLogBounds PhaseLogLine PhaseLogCalls PhaseTaylorSchedule
open Set Finset Matrix
variable {K M h : ℝ} {p n : ℕ}

def program (n p : ℕ) (h : ℝ) : List Query := script (cuts h n) (n+1) p

theorem end_cut (h : ℝ) (n : ℕ) : cuts h n (n+1) = h := by simp [cuts]

theorem cut_interval (hh : h ≤ 0) (n i : ℕ) : cuts h n i ∈ Icc h 0 := by
  rcases hh.eq_or_lt with e|h'
  · cases i <;> simp [cuts,e]
  · exact cut_mem h' n i

theorem parameters (hh : h ≤ 0) (n p : ℕ) : Inside h (program n p h) := by
  exact script_inside (cut_interval hh n) _ _

theorem cut_domain (hh : h ∈ Icc (-1:ℝ) 0) (n i : ℕ) : cuts h n i ∈ Icc (-1:ℝ) 0 := by
  have he := cut_interval hh.2 n i
  exact ⟨hh.1.trans he.1,he.2⟩

theorem local_all {f L : ℂ → ℂ} (g : Branch K M f L) (hk : 0 < K) (hm : 0 ≤ M)
    (hh : h ∈ Icc (-1:ℝ) 0) (hn : 32*K ≤ (2:ℝ)^n) (hp : 0 < p) :
    ∀ i < n+1, LocalApprox (phase L) p (3*M*(2/3)^p) (cuts h n i) (cuts h n (i+1)) := by
  intro i hi
  rcases hh.2.eq_or_lt with e|h'
  · have hzero (j : ℕ) : cuts h n j = 0 := by cases j <;> simp [e,cuts]
    rw [hzero,hzero]
    refine ⟨0,by simpa using hp,?_⟩
    intro t _
    simp only [sub_zero,zero_mul,zero_add,g.phase_zero,Polynomial.eval_zero,abs_zero]
    positivity
  have ha (j : ℕ) : cuts h n (j+1) < 0 := div_neg_of_neg_of_pos h' (by positivity)
  cases i with
  | zero =>
    refine g.piece hk hm (ha 0) (Or.inl ⟨rfl,rfl,?_⟩) p hp
    rw [cuts, Nat.sub_zero, abs_div, abs_of_pos (by positivity : (0:ℝ)<2^n)]
    exact div_le_div₀ zero_le_one (by rw [abs_of_neg h']; linarith [hh.1]) (by positivity) hn
  | succ i =>
    have he := next_cut (Nat.lt_of_succ_lt_succ hi) h
    refine g.piece hk hm (ha i) (Or.inr ⟨rfl,he,?_⟩) p hp
    rw [abs_of_neg (ha i)]
    linarith [(cut_domain hh n (i+1+1)).1]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {S : ℂ → Matrix ι ι ℂ} {v : ι → ℂ} {w : ℝ → ι → ℂ}

/-- Interval version of (6.5). The line identities are only used at
    the interpolation nodes and the terminal point. -/
theorem action (hh : h ∈ Icc (-1:ℝ) 0) (hs : AnalyticPath K M S) (g : Line S v w)
    {f : ℝ → ℝ} (hf : ∀ a ∈ Icc (-1:ℝ) 0, S a *ᵥ v = cis (f a) • w a) (n p : ℕ) :
    run (fun a : ℝ => S a) (program n p h) *ᵥ v =
      cis (f (cuts h n (n+1)) +
        ∑ i ∈ range (n+1), increment f (cuts h n i) (cuts h n (i+1)) p) • w h := by
  let t := cuts h n
  let U := fun a : ℝ => S a
  have hp (i : ℕ) : piece U (t i) (t (i+1)) p *ᵥ v =
      cis (increment f (t i) (t (i+1)) p) • v := by
    rw [piece,increment,Finset.mul_sum]
    apply sequence_on_line
    intro j
    have hx := node_mem (cut_domain hh n i) (cut_domain hh n (i+1)) p (j+1)
    exact signedQ_on_line j (hs.isometry _ hx) g.base_real (g.real _ hx) (hf _ hx)
  rw [program,run_script,corrected,← mulVec_mulVec,
    sequence_on_line _ _ _ hp,mulVec_smul,hf _ (cut_domain hh n _),smul_smul,mul_comm,cis_add]
  simp only [end_cut,t]

theorem error (hk : 0 < K) (hm : 0 ≤ M) (hh : h ∈ Icc (-1:ℝ) 0)
    (hn : 32*K ≤ (2:ℝ)^n) (hp : Odd p) (hs : AnalyticPath K M S) (g : Line S v w) :
    ∃ z : ℂ, run (fun a : ℝ => S a) (program n p h) *ᵥ v = z • w h ∧
      ‖z - 1‖ ≤ 2 * ((n+1:ℕ):ℝ) * p * (3*M*(2/3)^p) := by
  obtain ⟨L,hL,hf⟩ := line_phase hk hs g
  refine ⟨_,action hh hs g hf n p,?_⟩
  have he := total_error (phase L) (cuts h n) hp hL.phase_zero (local_all hL hk hm hh hn hp.pos)
  rw [cis,mul_comm _ Complex.I]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs]
  linarith

theorem tail_budget (m p : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    2 * (m:ℝ) * p * (3*M*(2/3)^p) ≤ 2 * (m:ℝ) * p * (5*(10*M)*(4/5)^p) := by
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity)) (by positivity)
  · linarith
  · exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- A single depth and order work for every column of every family
    meeting these bounds. The list itself is independent of the input. -/
theorem uniform {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ p : ℕ, Odd p ∧ (p:ℝ) ≤ B*L ∧ ∀ K : ℝ, 2 ≤ K → K ≤ Real.exp (C*L) →
        ∃ n : ℕ, ∀ h ∈ Icc (-1:ℝ) 0,
          Inside h (program n p h) ∧ ((program n p h).length : ℝ) ≤ B*L^2 ∧
          ∀ M : ℝ, 0 ≤ M → M ≤ Real.exp (C*L) →
          ∀ (J : Type) [Fintype J] [DecidableEq J] (S : ℂ → Matrix J J ℂ), AnalyticPath K M S →
          ∀ v w, Line S v w → ∃ z : ℂ,
            run (fun a : ℝ => S a) (program n p h) *ᵥ v = z • w h ∧
            ‖z - 1‖ ≤ Real.exp (-A*L) := by
  obtain ⟨B,hB,h⟩ := choose_budget ha hc
  refine ⟨B,hB,fun L hL => ?_⟩
  obtain ⟨p,hp,hpl,he⟩ := h L hL
  refine ⟨p,hp,hpl,fun K hk hk' => ?_⟩
  obtain ⟨n,hn,hn'⟩ := depth hk
  refine ⟨n,fun t ht => ⟨parameters ht.2 n p,?_,?_⟩⟩
  · exact (queries_bound _ _ _).trans
      (he _ K 0 hn' hk hk' le_rfl (Real.exp_pos _).le).1
  · intro M hm hm' J _ _ S hs v w g
    obtain ⟨z,hz,herr⟩ := error (by linarith : 0 < K) hm ht hn hp hs g
    exact ⟨z,hz,herr.trans ((tail_budget _ _ hm).trans (he _ K M hn' hk hk' hm hm').2)⟩

end FourierSchur.PhaseLogResult

end
end

-- Routing Circuit
section

/-! A.5. Fan-in two circuits for a comparison and an arbitrary controlled
record selection. The domain X below is only a parameter for specifying a
relation on encoded inputs, so its values need not be finite or encoded. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.BitCircuit
namespace FourierSchur.RoutingCircuit

variable {A B C X Y ι : Type} [Encoding A] [Encoding B] [Encoding C] [Fintype ι]
  {n m k w s t : ℕ}

/-- A circuit computing a specified output from an input register on all
states indexed by X. In particular, there is one shared circuit for all x. -/
def From (a : X → A) (b : X → B) (s : ℕ) : Prop :=
  ∃ f : A → B, HasCost f s ∧ ∀ x, f (a x) = b x

variable {a : X → A} {b : X → B} {c : X → C}

theorem From.self (a : X → A) : From a a 0 :=
  ⟨_, HasCost.id A, fun _ => rfl⟩

theorem From.weaken (h : From a b s) (hle : s ≤ t) : From a b t := by
  obtain ⟨f,hf,e⟩ := h
  exact ⟨f,hf.mono hle,e⟩

theorem From.restrict (h : From a b s) (e : Y → X) :
    From (fun y => a (e y)) (fun y => b (e y)) s := by
  obtain ⟨f,hf,r⟩ := h
  exact ⟨f,hf,fun y => r (e y)⟩

theorem From.map (h : From a b s) {g : B → C} (hg : HasCost g t) :
    From a (fun x => g (b x)) (s+t) := by
  obtain ⟨f,hf,e⟩ := h
  exact ⟨_,hg.comp hf,fun x => congrArg g (e x)⟩

theorem From.trans (h : From a b s) (h' : From b c t) : From a c (s+t) := by
  obtain ⟨g,hg,e⟩ := h'
  rw [← funext e]
  exact h.map hg

theorem From.pair (h : From a b s) (h' : From a c t) :
    From a (fun x => (b x, c x)) (s+t) := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,d⟩ := h'
  exact ⟨_,hf.pair hg,fun x => Prod.ext (e x) (d x)⟩

theorem From.fst {z : X → B × C} (h : From a z s) :
    From a (fun x => (z x).1) s := h.map (HasCost.fst B C)

theorem From.snd {z : X → B × C} (h : From a z s) :
    From a (fun x => (z x).2) s := h.map (HasCost.snd B C)

theorem From.get {z : X → ι → B} (h : From a z s) (i : ι) :
    From a (fun x => z x i) s := h.map ((HasCost.id _).get i)

theorem From.tab {z : X → Fin n → B} (h : ∀ i, From a (fun x => z x i) s) :
    From a z (n*s) := by
  unfold From at h
  choose f hf e using h
  exact ⟨_, (HasCost.tabulate hf).mono (by simp), fun x => funext (fun i => e i x)⟩

theorem From.wires {z : X → Fin n → B} (h : ∀ i, From a (fun x => z x i) 0) :
    From a z 0 := (From.tab h).weaken (by simp)

theorem From.bit (h : From a b s) (i : Fin (width B)) :
    From a (fun x => code (b x) i) s := by
  have get_bit : HasCost (fun y : B => code y i) 0 :=
    HasCost.rewire (fun _ => i) (fun _ => rfl)
  exact h.map get_bit

/-- Assemble a coded value from circuits for its individual bits. -/
theorem ofCode {f : A → B}
    (h : ∀ i, HasCost (fun x => code (f x) i) s) : HasCost f (width B*s) := by
  have hh := HasCost.tabulate (f := fun i x => code (f x) i) h
  obtain ⟨t,ht,p,hp⟩ := hh
  let addr : NandCompiler.Wires (width B) (width (Fin (width B) → Bool)) :=
    fun i => loc (Fin (width B)) (width Bool) (i,⟨0,by exact Nat.zero_lt_one⟩)
  obtain ⟨r,hr⟩ := cascade p (FanInTwo.CircuitDAG.outputs addr)
  refine ⟨0+t,by simpa using ht,r,fun x => ?_⟩
  rw [hr,FanInTwo.CircuitDAG.eval,hp]
  funext i
  exact code_loc (code (f x)) i ⟨0,by exact Nat.zero_lt_one⟩

theorem select (B : Type) [Encoding B] :
    HasCost (fun z : Bool × B × B => if z.1 then z.2.1 else z.2.2) (width B * 3) := by
  refine ofCode (s := 3) ?_
  intro i
  have read_bit : HasCost (fun y : B => code y i) 0 :=
    HasCost.rewire (fun _ => i) (fun _ => rfl)
  have f := HasCost.fst Bool (B × B)
  have r := HasCost.snd Bool (B × B)
  have h := BitArithmetic.gate (· || ·)
    (BitArithmetic.gate (· && ·) f (read_bit.comp ((HasCost.fst B B).comp r)))
    (BitArithmetic.gate (fun c y => !c && y) f (read_bit.comp ((HasCost.snd B B).comp r)))
  have e : (fun z : Bool × B × B => code (if z.1 then z.2.1 else z.2.2) i) =
      fun z => ((z.1 && code z.2.1 i) || (!z.1 && code z.2.2 i)) := by
    funext z
    cases z.1 <;> simp
  rw [e]
  exact h

theorem From.select {flag : X → Bool} {d : X → B}
    (h : From a flag s) (hx : From a b 0) (hy : From a d 0) :
    From a (fun x => if flag x then b x else d x) (s + width B * 3) :=
  (h.pair (hx.pair hy)).map (RoutingCircuit.select B)

section Ordered
variable [LinearOrder B]

def Compare (B : Type) [Encoding B] [LinearOrder B] (k : ℕ) : Prop :=
  HasCost (fun z : B × B => decide (z.2 < z.1)) k

theorem From.compare {d : X → B} (hb : From a b 0) (hd : From a d 0) (h : Compare B k) :
    From a (fun x => decide (d x < b x)) k := by
  simpa only [Nat.zero_add] using (hb.pair hd).map (show HasCost _ k from h)

theorem From.min {d : X → B} (hb : From a b 0) (hd : From a d 0) (h : Compare B k) :
    From a (fun x => Min.min (b x) (d x)) (k + width B * 3) := by
  have e : (fun x => Min.min (b x) (d x)) = fun x => if decide (d x < b x) then d x else b x := by
    funext x
    simp only [decide_eq_true_eq]
    split
    · exact min_eq_right (le_of_lt ‹_›)
    · exact min_eq_left (le_of_not_gt ‹_›)
  rw [e]
  exact (hb.compare hd h).select hd hb

theorem From.max {d : X → B} (hb : From a b 0) (hd : From a d 0) (h : Compare B k) :
    From a (fun x => Max.max (b x) (d x)) (k + width B * 3) := by
  have e : (fun x => Max.max (b x) (d x)) = fun x => if decide (d x < b x) then b x else d x := by
    funext x
    simp only [decide_eq_true_eq]
    split
    · exact max_eq_left (le_of_lt ‹_›)
    · exact max_eq_right (le_of_not_gt ‹_›)
  rw [e]
  exact (hb.compare hd h).select hb hd

end Ordered

theorem carry (w i : ℕ) (hi : i ≤ w) :
    HasCost (fun z : BitVec w × BitVec w => BitVec.carry i z.2 (~~~z.1) true) (4*i+2) := by
  induction i with
  | zero =>
    simp only [BitVec.carry_zero]
    exact HasCost.const _ true
  | succ i ih =>
    simp only [BitVec.carry_succ, BitArithmetic.majority, BitVec.getLsbD_not,
      decide_eq_true (show i < w from hi), Bool.true_and]
    have x := (HasCost.snd (BitVec w) (BitVec w)).bit ⟨i,hi⟩
    have y := (HasCost.fst (BitVec w) (BitVec w)).bit ⟨i,hi⟩
    exact (BitArithmetic.gate (· || ·) (BitArithmetic.gate (fun a b => a && !b) x y)
      (BitArithmetic.gate (· && ·) (BitArithmetic.gate (fun a b => a ^^ !b) x y)
        (ih (by omega)))).mono (by omega)

theorem unsigned (w : ℕ) :
    HasCost (fun z : BitVec w × BitVec w => z.2.ult z.1) (4*w+5) := by
  simp only [BitVec.ult_eq_not_carry]
  exact (BitArithmetic.gate (fun a _ => !a) (carry w w le_rfl)
    (HasCost.const _ false)).mono (by omega)

def toBits (i : Fin n) : BitVec (Nat.clog 2 n) := BitVec.ofNat _ i.val

theorem toBits_val (i : Fin n) : (toBits i).toNat = i.val := by
  simp only [toBits, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (i.isLt.trans_le (Nat.le_pow_clog (by decide) n))

instance (n : ℕ) : Encoding (Fin n) where
  width := Nat.clog 2 n
  code i := code (toBits i)
  inj := by
    intro i j h
    have he : toBits i = toBits j := Encoding.inj h
    exact Fin.ext (by rw [← toBits_val i,he,toBits_val])

theorem fin_compare (n : ℕ) : Compare (Fin n) (4*Nat.clog 2 n+5) := by
  have h : HasCost (fun i : Fin n => toBits i) 0 :=
    HasCost.rewire (fun i => i) (fun _ => rfl)
  have hc := (unsigned _).comp ((h.comp (HasCost.fst _ _)).pair (h.comp (HasCost.snd _ _)))
  have e : (fun z : Fin n × Fin n => (toBits z.2).ult (toBits z.1)) =
      (fun z => decide (z.2 < z.1)) := by
    funext z
    rw [BitVec.ult_eq_decide, toBits_val, toBits_val]
    rfl
  unfold Compare
  rw [← e]
  exact hc.mono (by omega)

end FourierSchur.RoutingCircuit

end
end

-- Integer Gates
section

/-!
# Lemma 8.2. Exact reversible matrix multiplication

All costs here refer to circuits. The size estimate includes the input and
output wires of the Boolean circuit. The reversible statement bounds the
length of an explicit gate list and the number of ancillas.
-/
set_option autoImplicit false
namespace FourierSchur.IntegerGates

open FourierSchur.Rank FourierSchur.ModularProduct FourierSchur.MatrixCircuit
open FourierSchur.BitCircuit FourierSchur.FanInTwo FourierSchur.NandCompiler FourierSchur.Model

def wordCost (w : ℕ) := 16*(w+1)^3

theorem arithmetic_gates (w : ℕ) : Arithmetic w (wordCost w) := by
  unfold wordCost
  refine ⟨show 0 < 16*(w+1)^3 by positivity, (BitArithmetic.add w).mono ?_, BitArithmetic.mul w⟩
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))

theorem word_le (w : ℕ) : w ≤ wordCost w := by
  unfold wordCost
  calc
    w ≤ (w+1)^1 := by simp
    _ ≤ (w+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

theorem width_words (n p : ℕ) : width (Words n p) = n^2*p := by
  simp [Words, pow_two, mul_assoc]

theorem width_inputs (n p : ℕ) : width (Inputs n p) = n^2*p + n^2*p := by
  simp only [Inputs, width_product, width_words]

theorem charge {v R n p : ℕ} (d : ℕ) (hv : 2 ≤ v) (hr : v^2 ≤ R) :
    width (Inputs n p) + width (Words n (outWidth n p)) +
      192*(8 * arithmetic v R (extra v R) (Nat.clog v n) * wordCost (fullWidth v d n p)) ≤
        1539 * arithmetic v R (extra v R) (Nat.clog v n) * wordCost (fullWidth v d n p) := by
  have ha := (Nat.pow_le_pow_left (Nat.le_pow_clog hv n) 2).trans
    (square_le_arithmetic hr (extra v R) (Nat.clog v n))
  have hw := (Nat.le_add_right (outWidth n p) (d * Nat.clog v n)).trans
    (word_le (fullWidth v d n p))
  have hp := Nat.mul_le_mul ha ((show p ≤ outWidth n p by unfold outWidth; omega).trans hw)
  have ho := Nat.mul_le_mul ha hw
  rw [width_inputs, width_words]
  nlinarith

theorem charge_real {v R d n p : ℕ} {C τ : ℝ} (hv : 2 ≤ v) (hp : 1 ≤ p)
    (ha : (arithmetic v R (extra v R) (Nat.clog v n) : ℝ) ≤ C * (n:ℝ)^τ) :
    ((1539 * arithmetic v R (extra v R) (Nat.clog v n) * wordCost (fullWidth v d n p) : ℕ) : ℝ)
      ≤ (1539 * C * 16 * (5 + (d:ℝ))^3) * (n:ℝ)^τ * ((p:ℝ) + (Nat.clog 2 n:ℝ))^3 := by
  have hw : (wordCost (fullWidth v d n p) : ℝ) ≤
      16 * ((5+(d:ℝ))*((p:ℝ)+(Nat.clog 2 n:ℝ)))^3 := by
    unfold wordCost
    exact_mod_cast Nat.mul_le_mul_left 16
      (Nat.pow_le_pow_left (MatrixCircuit.width_bound hv hp d n) 3)
  rw [Nat.cast_mul, Nat.cast_mul]
  norm_num only [Nat.cast_ofNat]
  calc
    _ ≤ (1539 * (C*(n:ℝ)^τ)) * (16*((5+(d:ℝ))*((p:ℝ)+(Nat.clog 2 n:ℝ)))^3) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hw (by positivity)
        (mul_nonneg (by norm_num) ((Nat.cast_nonneg _).trans ha))
    _ = _ := by ring

theorem boolean_bound {τ : ℝ} (hτ : omega < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n p : ℕ, 1 ≤ n → 1 ≤ p →
      ∃ s : ℕ, HasCost (product (n:=n) (p:=p)) s ∧
        ((width (Inputs n p) + width (Words n (outWidth n p)) + 192*s : ℕ) : ℝ) ≤
          C * (n:ℝ)^τ * ((p:ℝ) + (Nat.clog 2 n:ℝ))^3 := by
  obtain ⟨v,R,hv,halg,_,ha⟩ := arithmetic_bound hτ
  obtain ⟨C,hC,hA⟩ := ha (extra v R)
  obtain ⟨d,hd,a,b,c,hid⟩ := integer_identity halg
  have hr := square_le_rank halg
  refine ⟨1539*C*16*(5+(d:ℝ))^3,by positivity,fun n p hn hp => ?_⟩
  refine ⟨_,product_cost (arithmetic_gates _) hv hp hr hd (a:=a) (b:=b) (c:=c) hid,?_⟩
  exact (Nat.cast_le.mpr (charge d hv hr)).trans (charge_real hv hp (hA n hn))

theorem reversible_matrix_products {τ : ℝ} (hτ : omega < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n p : ℕ, 1 ≤ n → 1 ≤ p →
      ∃ t, ∃ dag : CircuitDAG (width (Inputs n p)) (width (Words n (outWidth n p))) t,
        (∀ x : Inputs n p, dag.eval (code x) = code (product x) ∧
          signed (product x) = signed x.1 * signed x.2) ∧
        ∃ u, u ≤ 16*t ∧
          ∃ c : Circuit (width (Inputs n p) + width (Words n (outWidth n p)) + u),
            (c.length : ℝ) ≤ C * (n:ℝ)^τ * ((p:ℝ) + (Nat.clog 2 n:ℝ))^3 ∧
            Bennett.BothWays c (xorPerm dag.eval) ∧
            ∀ S : Submodule ℂ (Space (width (Inputs n p) + width (Words n (outWidth n p)))),
              CleanImplements c S ((quantum (xorPerm dag.eval)).toLinearIsometry.comp S.subtypeₗᵢ) 0 := by
  obtain ⟨C,hC,hc⟩ := boolean_bound hτ
  refine ⟨C,hC,fun n p hn hp => ?_⟩
  obtain ⟨s,⟨t,ht,dag,he⟩,hs⟩ := hc n p hn hp
  obtain ⟨u,hu,c,hl,hb,hq⟩ := reversible dag
  refine ⟨t,dag,fun x => ⟨he x, product_exact x⟩,u,hu,c,?_,hb,hq⟩
  exact (Nat.cast_le.mpr (by omega)).trans hs

theorem fresh_result {τ : ℝ} (hτ : omega < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n p : ℕ, 1 ≤ n → 1 ≤ p →
      ∃ u : ℕ, ∃ c : Circuit (width (Inputs n p) + width (Words n (outWidth n p)) + u),
        (c.length : ℝ) ≤ C * (n:ℝ)^τ * ((p:ℝ) + (Nat.clog 2 n:ℝ))^3 ∧
        ∀ x : Inputs n p,
          run c (ket (join (join (code x) (zeros (width (Words n (outWidth n p))))) (zeros u))) =
          ket (join (join (code x) (code (product x))) (zeros u)) ∧
          signed (product x) = signed x.1 * signed x.2 := by
  obtain ⟨C,hC,hc⟩ := reversible_matrix_products hτ
  refine ⟨C,hC,fun n p hn hp => ?_⟩
  obtain ⟨t,dag,he,u,_,c,hl,hb,_⟩ := hc n p hn hp
  refine ⟨u,c,hl,fun x => ⟨?_,(he x).2⟩⟩
  have hx := (hb (ket (join (code x) (zeros (width (Words n (outWidth n p))))))).1
  rw [quantum_ket, clean_ket, clean_ket, xorPerm_join, (he x).1] at hx
  simpa only [zeros, Bool.false_xor] using hx

end FourierSchur.IntegerGates

end

-- Effective Library
section

/-!
# A.6 with a hypothesis of efficient access to the fixed gate matrices

The request contains an encoded problem instance and a binary integer r.
The desired error is 1/(r+3). The independent precision argument p of
Generation.Uniform specifies the number of fractional bits in every
output matrix entry.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.EffectiveLibrary
open Model Library Computability

def canonical {k : ℕ} (hk : k = 1 ∨ k = 2) (U : UnitaryOn k) : Gate k :=
  ⟨k,hk,0,Equiv.sumEmpty (Fin k) (Fin 0),U⟩

/-- One polynomial-time Turing machine for each constant library matrix. -/
def Efficient (G : Alphabet) : Prop :=
  ∀ (k : ℕ) (hk : k = 1 ∨ k = 2) (U : UnitaryOn k), U ∈ G k →
    Generation.Uniform FlipTM.unitParams (fun _ => k) (fun _ => [canonical hk U])

def Good (G : Alphabet) : Prop :=
  SynthesisFailure.Supported G ∧ Closed G ∧ Universal G ∧ Efficient G

/-- Tag each instance bit with zero, insert a one delimiter, then write r in binary. -/
def pairBits : List Bool → List Bool → List Bool
  | [], ys => true :: ys
  | x :: xs, ys => false :: x :: pairBits xs ys

def readBits : List Bool → List Bool × List Bool
  | true :: ys => ([],ys)
  | false :: x :: xs => (x :: (readBits xs).1, (readBits xs).2)
  | _ => ([],[])

theorem read_pair (xs ys : List Bool) : readBits (pairBits xs ys) = (xs,ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [pairBits,readBits,ih]

theorem pair_length (xs ys : List Bool) :
    (pairBits xs ys).length = 2 * xs.length + 1 + ys.length := by
  induction xs with
  | nil => simp [pairBits,Nat.add_comm]
  | cons x xs ih => simp [pairBits,ih]; omega

def requests {ι : Type} (params : Encoding ι Bool) : Encoding (ι × ℕ) Bool where
  encode t := pairBits (params.encode t.1) (encodeNat t.2)
  decode bs := (params.decode (readBits bs).1).map (fun x => (x, decodeNat (readBits bs).2))
  decode_encode t := by simp [read_pair]

def Witness {n : ℕ} (G : Alphabet) (c d r : ℕ) (C : Circuit n) (D : Circuit (n+1)) : Prop :=
  Allowed G D ∧ C.length ≤ D.length ∧
  D.length ≤ C.length * (c * (1 + Nat.log 2 (C.length * (r+3)))^d) ∧
  Model.Implements D (clean n 1) ((clean n 1).comp (run C).toLinearIsometry) (1 / ((r:ℝ)+3))

/-- The individual existence and length part of the assertion. -/
def GateBound (G : Alphabet) : Prop :=
  ∃ c d : ℕ, ∀ (n r : ℕ) (C : Circuit n), ∃ D : Circuit (n+1), Witness G c d r C D

/-- Constants independent of the target family and the requested accuracy. -/
def RevisedA6 (G : Alphabet) : Prop :=
  ∃ c d : ℕ, ∀ (ι : Type) (params : Encoding ι Bool) (width : ι → ℕ)
    (C : ∀ i, Circuit (width i)), Generation.Uniform params width C →
    ∃ D : ∀ t : ι × ℕ, Circuit (width t.1 + 1),
      Generation.Uniform (requests params) (fun t => width t.1 + 1) D ∧
      ∀ t, Witness G c d t.2 (C t.1) (D t)

/-- The full revised statement of Lemma A.6. -/
def Claim : Prop := ∀ G : Alphabet, Good G → RevisedA6 G

end FourierSchur.EffectiveLibrary

end
end

-- C Build Blank
section

/-! The global system for independent lists, including exact
correspondence of the inverse entries queried by C.2. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildBlank
open Interpolation CFourRoute Matrix Finset
variable {m n : ℕ}
open COneLaw CTwoSystem
variable {ι : Type} (s : Lists m n)

variable [Fintype ι] [DecidableEq ι] (A : Bands s ι) {L : ℕ}

theorem full_bounds {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ b p U J, Interval J → Bounds (full (A b) p U J) B)
    (p : Bits m) (U J : Finset (Fin m)) (hJ : Interval J) :
    Bounds (full (fuse s A) p U J) B :=
  assembled_bounds (segment s A p U J) _ (layout s J ι) (direct_sum s A p U J)
    hB (fun b => h b _ _ _ (cut_interval s hJ b))

theorem full_inverse (h : ∀ b, Stable (A b) L)
    (p : Bits m) (U J : Finset (Fin m)) (hJ : Interval J) :
    IsUnit (full (fuse s A) p U J).det ∧
      ((full (fuse s A) p U J)⁻¹).submatrix (layout s J ι) (layout s J ι) =
        blockDiagonal' (fun b => (segment s A p U J b)⁻¹) :=
  assembled_inv (segment s A p U J) _ (layout s J ι) (direct_sum s A p U J)
    (fun b => ((h b).bound _ _ _ (cut_interval s hJ b)).1)

theorem stable (h : ∀ b, Stable (A b) L) : Stable (fuse s A) L := by
  constructor
  intro p U J hJ
  obtain ⟨hu,hi⟩ := full_inverse s A h p U J hJ
  have hs : 0 ≤ scale L := by unfold scale; positivity
  have h₁ (b : Fin s.count) : ∀ i j, |segment s A p U J b i j| ≤ scale L :=
    ((h b).bound _ _ _ (cut_interval s hJ b)).2.1
  have h₂ (b : Fin s.count) : ∀ i j, |(segment s A p U J b)⁻¹ i j| ≤ scale L :=
    ((h b).bound _ _ _ (cut_interval s hJ b)).2.2
  refine ⟨hu,?_,?_⟩ <;> intro i j <;>
    obtain ⟨x,rfl⟩ := (layout s J ι).surjective i <;>
    obtain ⟨y,rfl⟩ := (layout s J ι).surjective j
  · have hh := diagonal_pointwise _ hs h₁ x y
    rw [← direct_sum] at hh
    exact hh
  · have hh := diagonal_pointwise (fun b => (segment s A p U J b)⁻¹) hs h₂ x y
    rw [← hi] at hh
    exact hh

def corner (M : Band m ι) (p : Bits m) (U J : Finset (Fin m)) (i : Fin m)
    (hi : i ∈ J) (u v : ι) :=
  (full M p U J)⁻¹ (⟨i,hi⟩,u) (⟨i,hi⟩,v)

theorem corner_eq (h : ∀ b, Stable (A b) L) (p : Bits m) (U J : Finset (Fin m))
    (hJ : Interval J) (b : Fin s.count) (i : Fin (s.len b)) (hi : s.ix ⟨b,i⟩ ∈ J)
    (u v : ι) :
    corner (fuse s A) p U J (s.ix ⟨b,i⟩) hi u v =
      corner (A b) (s.read p b) (cut s U b) (cut s J b) i ((cut_mem s J b i).mpr hi) u v := by
  let j : cut s J b := ⟨i,(cut_mem s J b i).mpr hi⟩
  have he := (full_inverse s A h p U J hJ).2
  exact (congrArg (fun M : Matrix (Σ c, Local s J ι c) (Σ c, Local s J ι c) ℝ => M ⟨b,j,u⟩ ⟨b,j,v⟩) he).trans
    (blockDiagonal'_apply_eq (fun c => (segment s A p U J c)⁻¹) b (j,u) (j,v))

theorem output_eq (h : ∀ b, Stable (A b) L) (p : Bits m)
    (b : Fin s.count) (i : Fin (s.len b)) (u v : ι) :
    CTwoSystem.output (fuse s A) p (s.ix ⟨b,i⟩) u v =
      CTwoSystem.output (A b) (s.read p b) i u v := by
  have he := corner_eq s A h p (Ici (s.ix ⟨b,i⟩)) univ
    (fun _ _ _ _ _ _ _ => mem_univ _) b i (mem_univ _) u v
  simp only [cut_Ici,cut_univ] at he
  exact congrArg (· / 2) he

end FourierSchur.CBuildBlank

end
end

-- C Four Bits
section

/-! C.4. A common dyadic denominator and bit bounds for every coefficient
of every interval system. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourBits
open Interpolation CFourKernel CFourPrincipal CFourPolynomial CFourNumeric Matrix Finset
open CFourCoeff CFourSlots CFourRoute CFourBlocks CFourSystem CFourTransfer CFour

variable {m L : ℕ} {x : ℝ}

def Dyadic (L : ℕ) (x : ℝ) :=
  ∃ z : ℤ, |(z:ℝ)| ≤ budget L^2 ∧ x = (z:ℝ)/budget L

theorem budget_eq (L : ℕ) : budget L = (2:ℝ)^(500*L^2) := by
  unfold budget size
  rw [← pow_mul]
  congr 1
  ring

theorem neg (h : Dyadic L x) : Dyadic L (-x) := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨-z,by simpa using hz,by simp [neg_div]⟩

theorem basic (hN : 32 ≤ size L) (x : ℝ) (h : |x| ≤ budget L)
    (hi : ∃ z : ℤ, (z:ℝ) = 2*x) : Dyadic L x := by
  have ht : 0 < budget L := by linarith [budget_two hN]
  have he : ∃ a : ℤ, (a:ℝ)*2 = budget L := by
    have := L_pos hN
    refine ⟨2^(500*L^2-1),?_⟩
    push_cast
    have hL : 0 < L := by omega
    have he : 0 < 500*L^2 := by positivity
    rw [budget_eq,← pow_succ,Nat.sub_add_cancel he]
  obtain ⟨a,ha⟩ := he
  obtain ⟨z,hz⟩ := hi
  have e : ((a*z:ℤ):ℝ) = budget L*x := by rw [Int.cast_mul,hz,← mul_assoc,ha]
  refine ⟨a*z,?_,?_⟩
  · rw [e,abs_mul,abs_of_pos ht,sq]
    exact mul_le_mul_of_nonneg_left h ht.le
  · rw [e,mul_div_cancel_left₀ _ ht.ne']

theorem power_bits (A : Sites m L) (b : Bool) (i : Fin m) (a : Deg L) :
    Dyadic L (power A b i a) :=
  basic A.large _ (power_budget A b i a) ⟨2*(A.tick b i:ℤ)^a.val,by simp [power]⟩

theorem diagonal_bits (A : Sites m L) (i : Fin m) (c : Bool) :
    Dyadic L (CFourCoeff.diagonal A i c) :=
  quantize_bits (budget_two A.large) (exp_budget A i c)

theorem read_bits (A : Sites m L) (i : Fin m) (c b : Bool) (s : Code L) (a : Deg L) :
    Dyadic L (CFourTransfer.read A i c b s a) := by
  simp only [CFourTransfer.read]
  split
  · next h => exact quantize_bits (budget_two A.large) (raw_bound A i c b h a)
  · exact ⟨0,by simpa using sq_nonneg (budget L),by simp⟩

theorem all_bits (A : Sites m L) (J : Finset (Fin m)) (p : Bits m) (U : Finset (Fin m))
    (i j : Vars J L) : Dyadic L (matrix A J p U i j) := by
  have hb := budget_two A.large
  have h0 : Dyadic L 0 := ⟨0,by simpa using sq_nonneg (budget L),by simp⟩
  have h1 : Dyadic L 1 := basic A.large _ (by norm_num; linarith) ⟨2,by norm_num⟩
  have h2 : Dyadic L (1/2) := basic A.large _ (by norm_num; linarith) ⟨1,by norm_num⟩
  rcases i with (i|i|i) <;> rcases j with (j|j|j) <;>
    simp [matrix,system,H,aux,CFourSystem.choose,direct,collect,inject,
      Z,R,Matrix.one_apply]
  all_goals try split_ifs
  all_goals try simp only [zero_sub,sub_zero,sub_self,neg_zero]
  all_goals
    first
    | exact h0
    | exact h1
    | exact h2
    | simpa only [one_div] using h2
    | exact neg h1
    | exact neg (power_bits _ _ _ _)
    | exact neg (diagonal_bits _ _ _)
    | exact neg (read_bits _ _ _ _ _ _)

theorem coefficient_bits (A : Sites m L) (J : Finset (Fin m)) (p : Bits m)
    (U : Finset (Fin m)) (i j : Vars J L) :
    ∃ z : ℤ, |(z:ℝ)| ≤ 2^(1000*L^2) ∧ matrix A J p U i j = (z:ℝ)/2^(500*L^2) := by
  have h := all_bits A J p U i j
  unfold Dyadic at h
  rw [budget_eq,← pow_mul,show 500*L^2*2 = 1000*L^2 by ring] at h
  exact h

end FourierSchur.CFourBits

namespace FourierSchur.CFourBits
open Interpolation CFourKernel CFourPrincipal CFourPolynomial CFourNumeric Matrix Finset
open CFourCoeff CFourSlots CFourRoute CFourBlocks CFourSystem CFourTransfer CFour

local instance {m : ℕ} (J : Finset (Fin m)) (L : ℕ) : DecidableEq (Vars J L) :=
  blockDecEq J (Memory J L)

/-- The size, coefficient and norm claims of C.4 on every whole-site interval.
The matrix is obtained by actual restriction from the same full system. -/
theorem lemma_C_4_numeric {m L : ℕ} (A : Sites m L) (p : Bits m) (U J : Finset (Fin m))
    (h : Interval J) :
    Fintype.card (Vars J L) = J.card * width L ∧
    EuclideanLE (rounded A - E A.x (shiftScale (size L))) (1/size L^80) ∧
    matrix A J p U = (matrix A univ p U).submatrix (embed J) (embed J) ∧
    (∀ i j, ∃ z : ℤ, |(z:ℝ)| ≤ 2^(1000*L^2) ∧ matrix A J p U i j = (z:ℝ)/2^(500*L^2)) ∧
    IsUnit (matrix A J p U).det ∧
    EuclideanLE (matrix A J p U) ((2:ℝ)^(7500*L^2)) ∧
    EuclideanLE (matrix A J p U)⁻¹ ((2:ℝ)^(7500*L^2)) :=
  ⟨variable_count J,approximation A,restriction A J p U,coefficient_bits A J p U,
    interval_bound A J h p U⟩

end FourierSchur.CFourBits

end
end

-- Fock Polynomial
section

/-! # The polynomial times Gaussian domain of §7.1
Finite occupation vectors have precisely the wavefunctions in the
complex linear span of data basis vectors times coordinate monomials
times the Gaussian vacuum.  Both directions use the position action.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockPolynomial

open FourierSchur.HermiteState FourierSchur.Fock FourierSchur.FockCoordinate
open FourierSchur.Oscillator FourierSchur.FockFields
open scoped Real Classical

abbrev Coordinate (X M : Type*) := X → (M → ℝ) → ℂ

variable {X M : Type*} [Fintype M]

def transform (X M : Type*) [Fintype M] : Vec (Joint X M) →ₗ[ℂ] Coordinate X M where
  toFun v x q := readout x q v
  map_add' a b := by funext x q; exact map_add (readout x q) a b
  map_smul' c a := by funext x q; exact map_smul (readout x q) c a

theorem transform_apply (v : Vec (Joint X M)) (x : X) (q : M → ℝ) :
    transform X M v x q = readout x q v := rfl

def vacuumFunction (q : M → ℝ) : ℂ :=
  ∏ i, ((Real.pi ^ (-(1:ℝ)/4) * Real.exp (-(q i ^ 2)/2) : ℝ) : ℂ)

def monomial (x : X) (n : M → ℕ) : Coordinate X M :=
  fun y q => if y = x then (∏ i, (q i : ℂ) ^ n i) * vacuumFunction q else 0

def domain (X M : Type*) [Fintype M] : Submodule ℂ (Coordinate X M) :=
  Submodule.span ℂ (Set.range fun z : Joint X M => monomial z.1 z.2)

theorem monomial_mem (x : X) (n : M → ℕ) : monomial x n ∈ domain X M :=
  Submodule.subset_span ⟨(x,n),rfl⟩

theorem vacuum_transform (x : X) :
    transform X M (basis (x,0)) = monomial x 0 := by
  funext y q
  simp [transform_apply, readout_basis, monomial, wave_zero, gaussian, vacuumFunction]

def multiply (m : M) : Module.End ℂ (Coordinate X M) where
  toFun f x q := (q m : ℂ) * f x q
  map_add' f g := by funext x q; exact mul_add _ _ _
  map_smul' c f := by funext x q; exact mul_left_comm _ _ _

omit [Fintype M] in
theorem multiply_apply (m : M) (f : Coordinate X M) (x : X) (q : M → ℝ) :
    multiply m f x q = (q m : ℂ) * f x q := rfl

variable [DecidableEq M]

theorem transform_position (v : Vec (Joint X M)) (m : M) :
    transform X M (act (position m) v) = multiply m (transform X M v) := by
  funext x q
  exact position_action x q v m

theorem multiply_monomial (x : X) (n : M → ℕ) (m : M) :
    multiply m (monomial x n) = monomial x (up m n) := by
  funext y q
  by_cases h : y = x
  · rw [multiply_apply, monomial, monomial, if_pos h, if_pos h]
    rw [← Finset.mul_prod_erase _ (fun i => (q i : ℂ) ^ n i) (Finset.mem_univ m),
        ← Finset.mul_prod_erase _ (fun i => (q i : ℂ) ^ up m n i) (Finset.mem_univ m)]
    have he : (∏ i ∈ Finset.univ.erase m, (q i : ℂ) ^ up m n i) =
        ∏ i ∈ Finset.univ.erase m, (q i : ℂ) ^ n i := by
      exact Finset.prod_congr rfl fun i hi => by
        rw [up, Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [he,up,Function.update_self,pow_succ']
    simp only [mul_assoc]
  · simp [multiply_apply,monomial,h]

theorem domain_multiply (m : M) (f : Coordinate X M) (h : f ∈ domain X M) :
    multiply m f ∈ domain X M := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨x,n⟩,rfl⟩ := hy
    rw [multiply_monomial]
    exact monomial_mem _ _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

omit [Fintype M] in
theorem lower_le (m : M) (n : M → ℕ) (i : M) : down m n i ≤ n i := by
  by_cases h : i = m <;> simp [down,h]

theorem lower_sum (m : M) (n : M → ℕ) (hn : n m ≠ 0) :
    (∑ i, down m n i) < ∑ i, n i := by
  refine Finset.sum_lt_sum (fun i _ => lower_le m n i) ⟨m,Finset.mem_univ _,?_⟩
  rw [down,Function.update_self]
  omega

/-- Raising an occupation may use both the previous state and its
lowering. No nonempty-mode assumption is needed. -/
theorem level_induction (P : (M → ℕ) → Prop) (hz : P 0)
    (hs : ∀ n m, P n → P (down m n) → P (up m n)) (n : M → ℕ) : P n := by
  suffices ∀ t : ℕ, ∀ v : M → ℕ, (∑ i, v i) ≤ t → P v from this _ n le_rfl
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro v hv
    by_cases h : v = 0
    · exact h.symm ▸ hz
    obtain ⟨m,hm⟩ : ∃ m, v m ≠ 0 := by
      by_contra! he
      exact h (funext he)
    have hlt := (lower_sum m v hm).trans_le hv
    rw [← raise_down m v hm]
    exact hs _ m (ih _ hlt _ le_rfl)
      (ih _ hlt _ (Finset.sum_le_sum (fun i _ => lower_le m _ i)))

theorem monomial_range (x : X) (n : M → ℕ) :
    monomial x n ∈ LinearMap.range (transform X M) := by
  apply level_induction (fun a => monomial x a ∈ LinearMap.range (transform X M)) _ _ n
  · exact ⟨_,vacuum_transform _⟩
  · rintro a m ⟨v,hv⟩ _
    exact ⟨act (position m) v,by rw [transform_position,hv,multiply_monomial]⟩

theorem transform_raise (x : X) (n : M → ℕ) (m : M)
    (hn : transform X M (basis (x,n)) ∈ domain X M)
    (hd : transform X M (basis (x,down m n)) ∈ domain X M) :
    transform X M (basis (x,up m n)) ∈ domain X M := by
  have h := domain_multiply m _ hn
  rw [← transform_position,position,act_smul,act_add,create_basis,annihilate_basis,
    map_smul,map_add,map_smul,map_smul] at h
  have h₀ : normFactor 1 ≠ 0 := by
    unfold normFactor
    exact inv_ne_zero (by norm_cast; positivity)
  have h₁ : (↑(√((n m : ℝ)+1)) : ℂ) ≠ 0 := by norm_cast; positivity
  have hi := (domain X M).smul_mem (normFactor 1)⁻¹ h
  rw [inv_smul_smul₀ h₀] at hi
  have hj := (domain X M).sub_mem hi ((domain X M).smul_mem (↑(√(n m : ℝ)) : ℂ) hd)
  rw [add_sub_cancel_right] at hj
  have hk := (domain X M).smul_mem (↑(√((n m : ℝ)+1)) : ℂ)⁻¹ hj
  rwa [inv_smul_smul₀ h₁] at hk

theorem basis_domain (x : X) (n : M → ℕ) :
    transform X M (basis (x,n)) ∈ domain X M := by
  apply level_induction (fun a => transform X M (basis (x,a)) ∈ domain X M) _ (transform_raise x) n
  rw [vacuum_transform]
  exact monomial_mem _ _

theorem transform_mem (v : Vec (Joint X M)) : transform X M v ∈ domain X M := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | single z c =>
    obtain ⟨x,n⟩ := z
    rw [← Finsupp.smul_single_one, map_smul]
    exact Submodule.smul_mem _ _ (basis_domain x n)

omit [DecidableEq M] in
/-- Exact characterization of the finite occupation domain in coordinates. -/
theorem range_transform (X M : Type*) [Fintype M] :
    LinearMap.range (transform X M) = domain X M := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact transform_mem v
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,n⟩,rfl⟩
    exact monomial_range x n

omit [DecidableEq M] in
theorem transform_injective (X M : Type*) [Fintype M] :
    Function.Injective (transform X M) :=
  fun v w h => FockFaithful.readout_ext v w (fun x q => congrFun (congrFun h x) q)

/-- The same transformation with codomain restricted to polynomial
times Gaussian functions is a linear equivalence. -/
def coordinateEquiv (X M : Type*) [Fintype M] :
    Vec (Joint X M) ≃ₗ[ℂ] domain X M :=
  LinearEquiv.ofBijective ((transform X M).codRestrict (domain X M) transform_mem) (by
    constructor
    · exact fun v w h => transform_injective X M (congrArg Subtype.val h)
    · intro f
      have h : f.val ∈ LinearMap.range (transform X M) := by
        rw [range_transform]
        exact f.property
      obtain ⟨v,hv⟩ := h
      exact ⟨v,Subtype.ext hv⟩)

omit [DecidableEq M] in
theorem coordinateEquiv_apply (v : Vec (Joint X M)) (x : X) (q : M → ℝ) :
    (coordinateEquiv X M v).val x q = readout x q v := rfl

/-- The coordinate momentum operator also preserves the polynomial domain. -/
theorem domain_momentum (m : M) (f : Coordinate X M) (hf : f ∈ domain X M) :
    (fun x q => -Complex.I * deriv (fun t => f x (Function.update q m t)) (q m)) ∈
      domain X M := by
  rw [← range_transform] at hf ⊢
  obtain ⟨v,rfl⟩ := hf
  exact ⟨act (momentum m) v,funext fun x => funext fun q => momentum_action x q v m⟩

end FourierSchur.FockPolynomial

end
end
