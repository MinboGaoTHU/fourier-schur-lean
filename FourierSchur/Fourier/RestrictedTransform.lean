import FourierSchur.CircuitPrimitives.DyadicFlag
import FourierSchur.Foundations.GateBounds
import FourierSchur.Interactions.PhaseLogBounds
import FourierSchur.Discretization.GridGroverInput
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.CircuitPrimitives.SmallAmplify
import FourierSchur.Arithmetic.ModularOperations
import FourierSchur.CircuitPrimitives.CountPhase
import Mathlib.Analysis.Complex.ExponentialBounds
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.CircuitPrimitives.UniformDigitPhase
import FourierSchur.Foundations.FreeWords
import FourierSchur.Interactions.TwoGroupCoupling
import FourierSchur.Uniformity.ReversibleEvaluation
import FourierSchur.CircuitPrimitives.TwistFlatChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import FourierSchur.Interactions.CollectiveOperators

-- Small Fourier Branch
section

/-! Lemma A.7. Synchronous extension of the two tableau labels and left action.
We keep the branches indexed by the original label and the larger shape, so
there is no assumed inverse of a partial encoding. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallFourier
open Tableaux Finset YoungForm
open scoped Classical
variable {k : ℕ} {μ : Shape k} {s : Shape (k+1)}

abbrev Step (k : ℕ) := Σ L : FourierLabel k, Up L.1

def pair (p : Step k) : FourierLabel (k+1) :=
  ⟨p.2.val,grow p.2.property p.1.2.1,grow p.2.property p.1.2.2⟩

theorem pair_eq (h : Covers μ s) (P : SYT s) (Q : SYT μ) (p : Step k)
    (he : pair p = ⟨s,P,grow h Q⟩) :
    ∃ T : SYT μ, p = ⟨⟨μ,T,Q⟩,s,h⟩ ∧ P = grow h T := by
  rcases p with ⟨⟨ν,U,V⟩,t,ht⟩
  have e : t = s := congrArg Sigma.fst he
  subst t
  have e' : (grow ht U, grow ht V) = (P, grow h Q) := eq_of_heq (Sigma.mk.inj he).2
  obtain ⟨eP,eQ⟩ := Prod.mk.inj e'
  have eμ : ν = μ := (prefix_grow ht V).symm.trans
    ((congrArg (YoungPrefix.shape (Nat.le_succ k)) eQ).trans (prefix_grow h Q))
  subst ν
  have eV := grow_injective h eQ
  subst V
  exact ⟨U,rfl,eP.symm⟩

theorem pair_injective (k : ℕ) : Function.Injective (pair (k := k)) := by
  rintro p ⟨⟨μ,U,V⟩,s,h⟩ he
  obtain ⟨T,rfl,e⟩ := pair_eq h (grow h U) V p he
  obtain rfl := grow_injective h e
  rfl

def branch (z : FourierLabel k → ℂ) (L : FourierLabel (k+1)) : ℂ :=
  ∑ p : Step k, if pair p = L then (coefficient p.1.1 p.2.val : ℂ) * z p.1 else 0

theorem branch_pair (z : FourierLabel k → ℂ) (p : Step k) :
    branch z (pair p) = (coefficient p.1.1 p.2.val : ℂ) * z p.1 := by
  simp [branch, (pair_injective k).eq_iff]

theorem branch_at (h : Covers μ s) (z : FourierLabel k → ℂ) (T Q : SYT μ) :
    branch z ⟨s,grow h T,grow h Q⟩ = (coefficient μ s : ℂ) * z ⟨μ,T,Q⟩ :=
  branch_pair z ⟨⟨μ,T,Q⟩,s,h⟩

theorem branch_off (h : Covers μ s) (z : FourierLabel k → ℂ) (P : SYT s) (Q : SYT μ)
    (hp : ∀ T, P ≠ grow h T) : branch z ⟨s,P,grow h Q⟩ = 0 := by
  refine sum_eq_zero (fun p _ => if_neg ?_)
  intro he
  obtain ⟨T,_,e⟩ := pair_eq h P Q p he
  exact hp T e

def action (r : Perm k) (z : FourierLabel k → ℂ) (L : FourierLabel k) : ℂ :=
  ∑ T : SYT L.1, ((young k).rho L.1 r L.2.1 T : ℂ) * z ⟨L.1,T,L.2.2⟩

theorem action_one (z : FourierLabel k → ℂ) (L : FourierLabel k) : action 1 z L = z L := by
  simp [action, Matrix.one_apply, apply_ite Complex.ofReal]

theorem action_branch (h : Covers μ s) (r : Perm (k+1)) (z : FourierLabel k → ℂ)
    (P : SYT s) (Q : SYT μ) :
    action r (branch z) ⟨s,P,grow h Q⟩ =
      ∑ T : SYT μ, ((young (k+1)).rho s r P (grow h T) : ℂ) *
        ((coefficient μ s : ℂ) * z ⟨μ,T,Q⟩) := by
  unfold action
  rw [sum_along (grow_injective h)]
  · simp only [branch_at]
  · intro T ht
    rw [branch_off h z T Q ht, mul_zero]

theorem coefficient_scale (μ : Shape k) (s : Shape (k+1)) :
    coefficient μ s * Real.sqrt (Fintype.card (SYT μ) / (k.factorial : ℝ)) =
      Real.sqrt (Fintype.card (SYT s) / ((k+1).factorial : ℝ)) := by
  rw [coefficient, ← Real.sqrt_mul (probability_nonneg μ s), probability, Nat.factorial_succ]
  have hd : 0 < (Fintype.card (SYT μ) : ℝ) := by exact_mod_cast dim_pos μ
  push_cast
  congr 1
  field_simp

end FourierSchur.SmallFourier

end
end

-- Grid Grover
section

/-!
# Physical, coherently controlled Grover amplification on a grid

The only preparation data used are the circuit itself, its block structure,
and its projected success amplitudes. No assumption about nonzero success or
failure is needed. The error estimate measures all workspace wires.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridGrover
open Model Control ExactThree GridGroverCircuit GridGroverAngle
open scoped InnerProductSpace

variable {n t a p : ℕ}

theorem clean_split (v : Space n) (r : Bits t) :
    split (flat n t) (clean n t v) r = if r = zeroBits t then v else 0 :=
  clean_block v r

theorem success {S : UnitaryOn (n+t)} (hs : Marks n t S) (v : Space n) :
    S (clean n t v) = -clean n t v := by
  apply (split (flat n t)).injective
  apply PiLp.ext
  intro i
  rw [hs _ i,map_neg,PiLp.neg_apply,clean_split]
  split_ifs <;> simp

theorem failure {S : UnitaryOn (n+t)} (hs : Marks n t S)
    (ψ : Space (n+t)) (hψ : split (flat n t) ψ (zeroBits t) = 0) :
    S ψ = ψ := by
  apply (split (flat n t)).injective
  apply PiLp.ext
  intro i
  rw [hs _ i]
  split_ifs with h
  · rw [h,hψ,neg_zero]
  · rfl

theorem failures_exist (ht : 0 < t) {S : UnitaryOn (n+t)} (hs : Marks n t S) :
    ∃ b : Space (n+t), ‖b‖ = 1 ∧ S b = b := by
  let j : Bits t := fun _ => true
  have hj : zeroBits t ≠ j := fun h => Bool.false_ne_true (congrFun h ⟨0,ht⟩)
  let φ : Blocks n t := PiLp.single 2 j (ket (zeroBits n))
  refine ⟨(split (flat n t)).symm φ,?_,failure hs _ ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    simp only [φ,PiLp.norm_single,ket_norm]
  · rw [LinearIsometryEquiv.apply_symm_apply]
    simp [φ,hj]

theorem block_error (ht : 0 < t) (hp : 1 ≤ p)
    (U S D : UnitaryOn (n+t)) (hS : Marks n t S)
    (hD : ∀ ψ, D ψ = Errors.rayReflection (ket (zeroBits (n+t))) ψ)
    (v z : Space n) (δ : ℝ)
    (hs : split (flat n t) (U (ket (zeroBits (n+t)))) (zeroBits t) =
      (Real.sin (GridAmplification.angle p):ℂ) • v)
    (hd : ‖v - z‖ ≤ δ) :
    ‖dynamics U S D p (ket (zeroBits (n+t))) - clean n t z‖ ≤
      (4*Real.pi+1)*(δ+|1-‖z‖|)+δ := by
  let ψ := U (ket (zeroBits (n+t)))
  have hψ : ‖ψ‖ = 1 := (U.norm_map _).trans (ket_norm _)
  have hg : ∃ b : Space (n+t), ‖b‖ = 1 ∧ S b = -b :=
    ⟨clean n t (ket (zeroBits n)), ((clean n t).norm_map _).trans (ket_norm _),
      success hS _⟩
  have hw : split (flat n t)
      (ψ - (Real.sin (GridAmplification.angle p):ℂ) • clean n t v) (zeroBits t) = 0 := by
    unfold ψ
    rw [map_sub,PiLp.sub_apply,hs,map_smul,PiLp.smul_apply,clean_split,if_pos rfl,sub_self]
  obtain ⟨x,y,θ,ha,hθ,hx,hy,hxy,h₁,h₂,hv,hU⟩ := from_projection hp S hg
    (failures_exist ht hS) ψ (clean n t v) hψ (success hS _) (failure hS _ hw)
  rw [dynamics_run U S D hD x y θ hU]
  have herr : ‖(‖clean n t v‖:ℂ) • x - clean n t z‖ ≤ δ := by
    rw [hv,← map_sub,LinearIsometry.norm_map]
    exact hd
  have hb := GridAmplification.amplification_to_target hp ha hθ hx hy hxy
    S.toLinearEquiv.toLinearMap h₁ h₂ (norm_nonneg _) herr
  rwa [LinearIsometry.norm_map (clean n t) z] at hb

theorem physical (ht : 0 < t) (hp : 1 ≤ p) (A : Circuit (n+t+a))
    (U : Bits a → UnitaryOn (n+t)) (P : Bits a → Prop) (v z : Bits a → Space n)
    (δ : Bits a → ℝ) (hA : run A = multiplex (flat (n+t) a) U)
    (hs : ∀ i, P i → split (flat n t) (U i (ket (zeroBits (n+t)))) (zeroBits t) =
      (Real.sin (GridAmplification.angle p):ℂ) • v i)
    (hd : ∀ i, P i → ‖v i - z i‖ ≤ δ i) :
    ∃ (G : Circuit (n+t+a)) (R : Bits a → UnitaryOn (n+t)),
      G.length ≤ (2*p+1)*(A.length+9*(n+t)^4) ∧
      run G = multiplex (flat (n+t) a) R ∧
      ∀ i, P i → ‖R i (ket (zeroBits (n+t))) - clean n t (z i)‖ ≤
        (4*Real.pi+1)*(δ i+|1-‖z i‖|)+δ i := by
  obtain ⟨S,hS,hS'⟩ := success_reflection n ht
  obtain ⟨D,hD,hD'⟩ := input_reflection (show 0 < n+t by omega)
  refine ⟨program A S D p, fun i => dynamics (U i) (run S) (run D) p,
    program_bound A S D p ht hS hD, program_run A U hA S D p, ?_⟩
  intro i hi
  exact block_error ht hp _ _ _ hS' hD' _ _ _ (hs i hi) (hd i hi)

theorem uniform (A : Circuit (n+t+a)) (U : Bits a → UnitaryOn (n+t))
    (c : Circuit n) (ψ : Space n) (P : Bits a → Prop) (v : Bits a → Space n)
    (lam : ℂ) (f : Bits a → Bits n → ℂ) (hA : run A = multiplex (flat (n+t) a) U)
    (hc : run c (ket (zeroBits n)) = ψ)
    (h : ∀ i, P i → ∀ x : Bits n, split (flat n t)
      (U i (ket (pack (flat n t) (zeroBits t) x))) (zeroBits t) = f i x • ket x)
    (hv : ∀ i, P i → ∀ x, ψ x * f i x = lam * v i x) :
    ∃ (d : Circuit (n+t+a)) (R : Bits a → UnitaryOn (n+t)),
      d.length ≤ c.length + A.length ∧ run d = multiplex (flat (n+t) a) R ∧
      ∀ i, P i → split (flat n t) (R i (ket (zeroBits (n+t)))) (zeroBits t) = lam • v i := by
  refine ⟨place (flat (n+t) a) (place (flat n t) c) ++ A,
    fun i => (extend (flat n t) (run c)).trans (U i),
    by rw [List.length_append,place_length,place_length],
    GridGroverInput.prepend A U c hA, ?_⟩
  intro i hi
  rw [LinearIsometryEquiv.trans_apply,← GridGroverInput.padded_zero n t,
    show extend (flat n t) (run c) (clean n t (ket (zeroBits n))) =
      clean n t (run c (ket (zeroBits n))) from extend_clean _ _,hc]
  exact GridGroverInput.projected _ _ _ _ _ (h i hi) (hv i hi)

end FourierSchur.GridGrover

end
end

-- Linear Occupation Error
section

/-! Fixed precision bookkeeping for the two bounded-base powers. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped ComplexConjugate
namespace FourierSchur.LinearOccupationError
open FourierSchur.ElementaryFixed FourierSchur.ElementaryPower

def err (B : ℝ) (k : ℕ) := (B^k)⁻¹

def Near {p : ℕ} (B : ℝ) (k : ℕ) (x : C p) (z : ℂ) : Prop :=
  ‖cv x - z‖ ≤ err B k

structure Sized (B : ℝ) (p : ℕ) : Prop where
  lower : 16 ≤ B
  enough : 4 ≤ p
  scale : B^256 = 2^p

def round (p : ℕ) (z : ℂ) : C p := (quant p z.re, quant p z.im)
def csub {p : ℕ} (x y : C p) : C p := (x.1 - y.1, x.2 - y.2)
def starWord {p : ℕ} (x : C p) : C p := (x.1, 0 - x.2)

variable {p k l n : ℕ} {B : ℝ} {x y : C p} {z w : ℂ}

theorem Sized.one (s : Sized B p) : 1 ≤ B := by linarith [s.lower]
theorem Sized.pos (s : Sized B p) : 0 < B := by linarith [s.lower]
theorem Sized.pow (s : Sized B p) (a b : ℕ) (h : a ≤ b) : B^a ≤ B^b :=
  pow_le_pow_right₀ s.one h

theorem Sized.anti (s : Sized B p) (h : k ≤ l) : err B l ≤ err B k :=
  inv_anti₀ (pow_pos s.pos _) (s.pow _ _ h)

theorem Sized.spend (s : Sized B p) (k l : ℕ) : B^l * err B (k+l) = err B k := by
  have := s.pos
  rw [err,err,pow_add]
  field_simp

theorem Near.weaken (s : Sized B p) (h : Near B l x z) (hle : k ≤ l) : Near B k x z :=
  le_trans h (s.anti hle)

theorem Near.bound (s : Sized B p) (h : Near B k x z) (hz : ‖z‖ ≤ B^2) :
    ‖cv x‖ ≤ 2*B^2 := by
  have he : ‖cv x - z‖ ≤ 1 := by
    simpa [Near,err] using h.weaken s (Nat.zero_le k)
  linarith [norm_sub_norm_le (cv x) z,show 1 ≤ B^2 from one_le_pow₀ s.one]

theorem Sized.cap (s : Sized B p) : B^6 ≤ 2^p :=
  (s.pow _ _ (by decide : 6 ≤ 256)).trans_eq s.scale

theorem Sized.big (s : Sized B p) : B^2 ≤ 2^p :=
  (s.pow _ _ (by decide : 2 ≤ 6)).trans s.cap

theorem Sized.round (s : Sized B p) (hz : ‖z‖ ≤ B^2) :
    Near B 255 (LinearOccupationError.round p z) z := by
  have hr := val_quant p ((Complex.abs_re_le_norm z).trans (hz.trans s.big))
  have hi := val_quant p ((Complex.abs_im_le_norm z).trans (hz.trans s.big))
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,cv_re,cv_im]
  refine (add_le_add hr hi).trans ?_
  rw [← s.scale]
  refine le_trans ?_ (s.spend 255 1).le
  rw [pow_one]
  exact (two_mul _).symm.le.trans (mul_le_mul_of_nonneg_right
    (by linarith [s.lower]) (inv_nonneg.mpr (pow_nonneg s.pos.le _)))

theorem Near.star (s : Sized B p) (h : Near B k x z) (hz : ‖z‖ ≤ B^2) :
    Near B k (starWord x) (conj z) := by
  have hv : val (0 : W p) = 0 := by simp [val]
  have hc : |val (0 : W p) - val x.2| ≤ 4*2^p := by
    rw [hv,zero_sub,abs_neg,← cv_im]
    exact (Complex.abs_im_le_norm _).trans ((h.bound s hz).trans (by linarith [s.big,sq_nonneg B]))
  have he : cv (starWord x) = conj (cv x) := by
    apply Complex.ext
    · rfl
    · rw [cv_im,starWord,val_sub hc,hv,zero_sub,Complex.conj_im,cv_im]
  unfold Near
  rw [he,← map_sub,Complex.norm_conj]
  exact h

theorem Near.mul (s : Sized B p) (h : Near B (k+3) x z) (g : Near B (k+3) y w)
    (hz : ‖z‖ ≤ B^2) (hw : ‖w‖ ≤ B^2) (hk : k+3 ≤ 256) :
    Near B k (cmul x y) (z*w) := by
  have hx := h.bound s hz
  have hy := g.bound s hw
  have hm : ‖cv x‖ * ‖cv y‖ ≤ 2^p := by
    refine (mul_le_mul hx hy (norm_nonneg _) (by positivity)).trans (le_trans ?_ s.cap)
    have hs : 4 ≤ B^2 := by nlinarith [s.lower]
    exact (show 2*B^2*(2*B^2) = 4*B^4 by ring).trans_le
      ((mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ B^4)).trans_eq (by ring))
  have he := cv_cmul hm
  have hu : ((2:ℝ)^p)⁻¹ ≤ err B (k+3) := by rw [← s.scale]; exact s.anti hk
  have h₁ : 4 + 2*B^2 + B^2 ≤ B^3 := by
    linarith [mul_le_mul_of_nonneg_right s.lower (sq_nonneg B),
      show 1 ≤ B^2 from one_le_pow₀ s.one]
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (cv (cmul x y)) (cv x * cv y) (z*w)
  rw [show cv x * cv y - z*w = cv x * (cv y-w) + (cv x-z)*w by ring] at h₂
  have he' : 0 ≤ err B (k+3) := (norm_nonneg _).trans h
  refine h₂.trans (le_trans ?_ ((mul_le_mul_of_nonneg_right h₁ he').trans_eq (s.spend k 3)))
  rw [add_mul,add_mul,add_assoc]
  refine add_le_add (he.trans (mul_le_mul_of_nonneg_left hu (by norm_num)))
    ((norm_add_le _ _).trans ?_)
  rw [norm_mul,norm_mul,mul_comm ‖cv x-z‖]
  exact add_le_add (mul_le_mul hx g (norm_nonneg _) (by positivity))
    (mul_le_mul hw h (norm_nonneg _) (sq_nonneg _))

theorem Near.one_sub (s : Sized B p) (h : Near B k x z) (hz : ‖z‖ ≤ B^2) :
    Near B k (csub (one p) x) (1 - z) := by
  have ht : ‖cv (one p) - cv x‖ ≤ 4 * 2^p := by
    refine (norm_sub_le _ _).trans ?_
    rw [cv_one,norm_one]
    linarith [s.big,h.bound s hz,show 1 ≤ B^2 from one_le_pow₀ s.one]
  have he : cv (csub (one p) x) = cv (one p) - cv x := by
    apply Complex.ext
    · exact val_sub ((Complex.abs_re_le_norm _).trans ht)
    · exact val_sub ((Complex.abs_im_le_norm _).trans ht)
  unfold Near
  rw [he,cv_one,sub_sub_sub_cancel_left,norm_sub_rev]
  exact h

theorem Near.power (s : Sized B p) (u : BitVec n) (hz : ‖z‖ ≤ 1)
    (h : Near B (k+(l+1)) x z) (hu : (2:ℝ)^(4*n) ≤ B^l)
    (hk : k+(l+1) ≤ 256) : Near B k (cpow x u) (z^u.toNat) := by
  have h₁ : ((2:ℝ)^p)⁻¹ ≤ err B (k+(l+1)) := by rw [← s.scale]; exact s.anti hk
  have hd : (err B (k+(l+1))+4*((2:ℝ)^p)⁻¹)*2^(4*n) ≤ err B k := by
    have ht : 0 ≤ err B (k+(l+1)) := (norm_nonneg _).trans h
    rw [mul_comm]
    refine le_trans ?_ (s.spend k (l+1)).le
    rw [pow_succ,mul_assoc]
    apply mul_le_mul hu _ (by positivity) (pow_nonneg s.pos.le _)
    linarith [mul_le_mul_of_nonneg_right s.lower ht]
  have hs : err B k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ s.one)
  exact (cpow_error x u s.enough hz h (hd.trans hs)).trans hd

end FourierSchur.LinearOccupationError

end
end

-- Linear Occupation Uniform
section

/-! Uniform square preparation and its exact amplitude. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.LinearOccupationUniform
open FourierSchur.Model FourierSchur.MPSCoordinates FourierSchur.MPS
open FourierSchur.GridCenters
open FourierSchur.ExactThree (ket zeroBits)

def indicator (w m j : ℕ) : ℝ := if kept w m j then 1 else 0

def mask (w m j k : ℕ) : ℂ := if kept w m j ∧ kept w m k then 1 else 0

def uniform (n w m : ℕ) : Space (n+n) :=
  plane n (fun j k => ((2*(w:ℂ))⁻¹) * mask w m j k)

theorem cardinal (N w m : ℕ) (hw : w ≤ m) (hm : m+w ≤ N) :
    ∑ i : Fin N, indicator w m i = 2*(w:ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (indicator w m)]
  have hs : (Finset.range N).filter (fun i => kept w m i) = Finset.Ico (m-w) (m+w) := by
    apply Finset.ext
    intro i
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    unfold kept
    omega
  unfold indicator
  rw [← Finset.sum_filter,hs,Finset.sum_const, nsmul_eq_mul,Nat.card_Ico,mul_one]
  exact_mod_cast (show m+w-(m-w) = 2*w by omega)

theorem mask_sq (w m j k : ℕ) : ‖mask w m j k‖^2 = indicator w m j * indicator w m k := by
  by_cases hx : kept w m j <;> by_cases hy : kept w m k <;> simp [indicator,mask,hx,hy]

theorem norm_mask (n w m : ℕ) (hw : w ≤ m) (hm : m+w ≤ 2^n) :
    ‖plane n (mask w m)‖ = 2*(w:ℝ) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [plane_norm_sq,Fintype.sum_prod_type]
  simp_rw [mask_sq,← Finset.mul_sum]
  rw [← Finset.sum_mul,cardinal _ _ _ hw hm,sq]

theorem prepare (n w m : ℕ) (hn : 0 < n) (hw : w ≤ m) (hm : m+w ≤ 2^n) (hp : 0 < w) :
    ∃ c : Circuit (n+n), c.length ≤ planeCost n 0 ∧
      run c (ket (zeroBits (n+n))) = uniform n w m := by
  have he : planePoly (m-w) (m+w) 1 = mask w m := by
    funext j k
    simp only [planePoly,Polynomial.eval_one,mask,kept,and_assoc]
  have hne : plane n (planePoly (m-w) (m+w) 1) ≠ 0 := by
    rw [he,← norm_ne_zero_iff,norm_mask n w m hw hm]
    positivity
  obtain ⟨c,hc,h⟩ := prepare_plane n 0 (m-w) (m+w) hn 1 (by simp) (by
    intro i
    simp [Polynomial.coeff_one]
    split <;> simp) hne
  refine ⟨c,hc,?_⟩
  rw [h,he,norm_mask n w m hw hm]
  apply PiLp.ext
  intro x
  obtain ⟨⟨y,z⟩,hx⟩ := (splitBits (Control.flat n n)).symm.surjective x
  change Control.pack (Control.flat n n) y z = x at hx
  subst x
  rw [PiLp.smul_apply,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_natCast,uniform,plane_at,plane_at]

end FourierSchur.LinearOccupationUniform

end
end

-- Small Amplify Block
section

/-! # Appendix A.7. Amplifying a coherent induction isometry with local error -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallAmplify
open Model Real GridAmplification
open scoped InnerProductSpace
variable {n : ℕ} {E : Type} {p : ℕ}

def Reflects (D : UnitaryOn n) (X : E → Space n) : Prop :=
  (∀ x, D (X x) = X x) ∧ ∀ z, (∀ x, ⟪X x,z⟫_ℂ = 0) → D z = -z

def Marks (S : UnitaryOn n) (Y : E → Space n) : Prop :=
  (∀ y, S (Y y) = -Y y) ∧ ∀ z, (∀ y, ⟪Y y,z⟫_ℂ = 0) → S z = z

def Block (U : UnitaryOn n) (X Y : E → Space n) (p : ℕ) : Prop :=
  ∀ x y, ⟪Y x,U (X y)⟫_ℂ = (sin (angle p):ℂ) * ⟪Y x,Y y⟫_ℂ

theorem amplify (X Y : E → Space n) (h : ∀ x y, ⟪X x,X y⟫_ℂ = ⟪Y x,Y y⟫_ℂ)
    (U S D : UnitaryOn n) (hD : Reflects D X) (hS : Marks S Y)
    (hp : 1 ≤ p) (hU : Block U X Y p) (x : E) :
    (step U S D)^[p] (U (X x)) = Y x := by
  refine SmallAmplify.exact U S D (X x) (Y x) hp ?_ (hS.1 x) (hD.1 x) ?_
  · have ht := hS.2 (U (X x) - (sin (angle p):ℂ) • Y x)
      (fun y => by rw [inner_sub_right,inner_smul_right,hU,sub_self])
    rw [map_sub,map_smul,hS.1,sub_eq_iff_eq_add] at ht
    rw [ht]
    module
  · have hz (v : E) : ⟪X v,U.symm (Y x) - (sin (angle p):ℂ) • X x⟫_ℂ = 0 := by
      rw [inner_sub_right,inner_smul_right,h,← U.inner_map_map (X v) (U.symm _),
        LinearIsometryEquiv.apply_symm_apply,← inner_conj_symm,hU,map_mul,
        Complex.conj_ofReal,inner_conj_symm,sub_self]
    have ht := hD.2 _ hz
    rw [map_sub,map_smul,hD.1,sub_eq_iff_eq_add] at ht
    rw [ht]
    module

variable {δ : ℝ} {A U : UnitaryOn n}

def Near (A U : UnitaryOn n) (δ : ℝ) := ∀ x, ‖A x - U x‖ ≤ δ*‖x‖

theorem Near.inverse (h : Near A U δ) : Near A.symm U.symm δ := by
  intro x
  rw [← A.norm_map (A.symm x - U.symm x),map_sub,LinearIsometryEquiv.apply_symm_apply,
    norm_sub_rev]
  simpa only [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.norm_map] using
    h (U.symm x)

theorem Near.next (h : Near A U δ) (x y : Space n) :
    ‖A x - U y‖ ≤ ‖x-y‖ + δ*‖y‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (A y) _).trans
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact add_le_add le_rfl (h y)

theorem Near.step_bound (h : Near A U δ) (S D : UnitaryOn n) (x y : Space n) :
    ‖step A S D x - step U S D y‖ ≤ ‖x-y‖ + 2*δ*‖y‖ := by
  simp only [step,LinearIsometryEquiv.trans_apply]
  apply (h.next _ _).trans
  rw [← map_sub,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  have hb := h.inverse.next (S x) (S y)
  rw [← map_sub,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map] at hb
  linarith

theorem Near.stability (h : Near A U δ) (S D : UnitaryOn n) (x : Space n) (k : ℕ) :
    ‖(step A S D)^[k] (A x) - (step U S D)^[k] (U x)‖ ≤ (2*k+1)*δ*‖x‖ := by
  induction k with
  | zero => simpa using h x
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    apply (h.step_bound _ _ _ _).trans
    have hi (j : ℕ) : ‖(step U S D)^[j] (U x)‖ = ‖x‖ := by
      induction j with
      | zero => exact U.norm_map _
      | succ j hj => rw [Function.iterate_succ_apply',LinearIsometryEquiv.norm_map,hj]
    rw [hi]
    push_cast
    linarith

theorem circuit (X Y : E → Space n) (h : ∀ x y, ⟪X x,X y⟫_ℂ = ⟪Y x,Y y⟫_ℂ)
    (a s d : Circuit n) (hD : Reflects (run d) X) (hS : Marks (run s) Y)
    (hp : 1 ≤ p) (hU : Block U X Y p) (ha : Near (run a) U δ) :
    ∃ c : Circuit n, c.length = (2*p+1)*a.length+p*(s.length+d.length) ∧
      ∀ x, ‖run c (X x) - Y x‖ ≤ (2*p+1)*δ*‖X x‖ := by
  refine ⟨program a s d p,cost _ _ _ _,fun x => ?_⟩
  rw [run_program]
  have ht := ha.stability (run s) (run d) (X x) p
  rwa [amplify X Y h U (run s) (run d) hD hS hp hU x] at ht

end FourierSchur.SmallAmplify

end
end

-- C One Program
section

/-! C.1. Lowering a causal plan to one- and two-qubit gates. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneProgram
open Model NandCompiler BitCircuit COneFlow COneAddress COneMachine COneTree

variable {X I B S : Type} [Encoding I] [Encoding B] [Encoding S] {m L s t : ℕ}
  {input : X → I} {out : X → Bits m → Fin m → Prob L}
  (p : Plan input out s t B S) (a : ℕ)

def coin (i : Fin m) : Fin (width (Prob L)+1+a) → Addr p a :=
  Fin.append (Fin.append (pr p a) (fun _ : Fin 1 => dst p a i)) (aux p a)

theorem coin_inj (i : Fin m) : Function.Injective (coin p a i) := by
  apply append_inj
  · apply append_inj
    · intro j k h; simpa [pr] using h
    · exact fun _ _ _ => Subsingleton.elim _ _
    · intro j k; simp [pr,dst]
  · intro j k h; simpa [aux] using h
  · rw [sep_append]
    constructor <;> intro j k <;> simp [pr,dst,aux]

theorem read_join {r u : ℕ} (x : Bits r) (y : Bits u) :
    Fin.append x y = join x y := by
  apply bits_ext
  · intro i; rw [join_left]; exact Fin.append_left _ _ _
  · intro i; rw [join_right]; exact Fin.append_right _ _ _

theorem coin_read (i : Fin m) (x : X) (z : Bits m) :
    mark p a x z i ∘ coin p a i =
      join (join (code (out x z i)) (fun _ : Fin 1 => z i)) (zeros a) := by
  rw [coin,read_append,read_append,read_join,read_join]
  rfl

theorem coin_frame (i : Fin m) (x : X) (z : Bits m) (b : Bool)
    (l : Addr p a) (hl : ∀ j, coin p a i j ≠ l) :
    mark p a x (Function.update z i b) i l = mark p a x z i l := by
  rcases l with ((j|j)|j|⟨j,k⟩|j|j|j) <;> try rfl
  · by_cases he : j = i
    · subst j
      exact (hl (Fin.castAdd a (Fin.natAdd (width (Prob L)) (0 : Fin 1)))
        (by simp [coin,dst])).elim
    exact Function.update_of_ne he _ _
  · simp only [mark,tape]
    split
    · rename_i hj
      rw [causal_state p x (Function.update z i b) z j.val (by omega)
        (fun l h => Function.update_of_ne (by intro e; subst l; omega) _ _)]
    · rfl
  · exact (hl (Fin.castAdd a (Fin.castAdd 1 j)) (by simp [coin,pr])).elim

variable (r : Circuit (width (Prob L)+1+a)) (f : Prob L → Bool → ℂ)

def Rotates : Prop := ∀ v, run r (ket (join (join (code v) (zeros 1)) (zeros a))) =
  ∑ b : Bool, f v b • ket (join (join (code v) (fun _ : Fin 1 => b)) (zeros a))

theorem turn (hr : Rotates a r f) (i : Fin m) :
    ∃ c : Circuit (width I + m + scratch p a), c.length = r.length ∧
      ∀ x z, z i = false → run c (ket (view (layout p a) (mark p a x z i))) =
        ∑ b : Bool, f (out x z i) b •
          ket (view (layout p a) (mark p a x (Function.update z i b) i)) := by
  obtain ⟨c,hc,h⟩ := rotate (layout p a) _ (coin_inj p a i) r
  refine ⟨c,hc,?_⟩
  intro x z hz
  apply h _ _ _ _ (coin_frame p a i x z)
  rw [coin_read,hz]
  refine (hr (out x z i)).trans ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coin_read,Function.update_self,causal_out p x (Function.update z i b) z i
    (fun j hj => Function.update_of_ne hj.ne _ _)]

theorem step (hr : Rotates a r f) (i : Fin m) :
    ∃ c : Circuit (width I + m + scratch p a),
      c.length ≤ 2*(192*t+width (Prob L))+r.length+(192*t+width S) ∧
      ∀ x z, z i = false → run c (ket (view (layout p a) (stage p a x z i.val))) =
        ∑ b : Bool, f (out x z i) b •
          ket (view (layout p a) (stage p a x (Function.update z i b) (i.val+1))) := by
  obtain ⟨d,hd,h⟩ := evaluate p a i
  obtain ⟨c,hc,hc'⟩ := turn p a r f hr i
  obtain ⟨e,he,he'⟩ := advance p a i
  refine ⟨d ++ c ++ dagger d ++ e,by simp only [List.length_append,dagger_cost]; omega,?_⟩
  intro x z hz
  rw [run_append,run_append,run_append,h,hc' x z hz,run_dagger,map_sum,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul,map_smul,← h,LinearIsometryEquiv.symm_apply_apply,he']

theorem history (k : ℕ) (hk : k ≤ m) :
    ∃ c : Circuit (width I + m + scratch p a),
      c.length ≤ (192*s+width B+width S)+k*(192*t+width S) ∧
      ∀ x z, run c (ket (view (layout p a) (blank p a x z))) =
        ket (view (layout p a) (stage p a x z k)) := by
  induction k with
  | zero =>
    rw [zero_mul,add_zero]
    exact start p a
  | succ k ih =>
    obtain ⟨c,hc,h⟩ := ih (by omega)
    obtain ⟨d,hd,g⟩ := advance p a ⟨k,hk⟩
    refine ⟨c ++ d,by rw [List.length_append,Nat.succ_mul k,← add_assoc]; exact Nat.add_le_add hc hd,?_⟩
    intro x z
    rw [run_append,h]
    exact g _ _

theorem forward (hr : Rotates a r f) (k : ℕ) (hk : k ≤ m) :
    ∃ c : Circuit (width I + m + scratch p a),
      c.length ≤ (192*s+width B+width S)+
        k*(2*(192*t+width (Prob L))+r.length+(192*t+width S)) ∧
      ∀ x, run c (ket (view (layout p a) (blank p a x (zeros m)))) =
        ∑ z : Bits k, branch (fun y i => f (out x y i)) k z •
          ket (view (layout p a) (stage p a x (extend z) k)) := by
  induction k with
  | zero =>
    obtain ⟨c,hc,h⟩ := start p a
    refine ⟨c,by simpa only [zero_mul,add_zero] using hc,?_⟩
    intro x
    simp [branch,extend_empty,h]
  | succ k ih =>
    obtain ⟨c,hc,h⟩ := ih (by omega)
    obtain ⟨d,hd,g⟩ := step p a r f hr ⟨k,hk⟩
    refine ⟨c ++ d,by rw [List.length_append,Nat.succ_mul k,← add_assoc]; exact Nat.add_le_add hc hd,?_⟩
    intro x
    rw [run_append,h,map_sum,← Equiv.sum_comp (snoc k),Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul,g _ _ (extend_last z hk),Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [branch_snoc _ _ _ hk,extend_snoc z b hk,mul_smul]

theorem compile (hr : Rotates a r f) :
    ∃ c : Circuit (width I + m + scratch p a),
      c.length ≤ 2*(192*s+width B+width S)+
        m*(2*(192*t+width (Prob L))+r.length+2*(192*t+width S)) ∧
      ∀ x, run c (ket (join (join (code (input x)) (zeros m)) (zeros (scratch p a)))) =
        ∑ z : Bits m, branch (fun y i => f (out x y i)) m z •
          ket (join (join (code (input x)) z) (zeros (scratch p a))) := by
  obtain ⟨c,hc,h⟩ := forward p a r f hr m le_rfl
  obtain ⟨d,hd,g⟩ := history p a m le_rfl
  refine ⟨c ++ dagger d,?_,?_⟩
  · rw [List.length_append,dagger_cost]
    exact (Nat.add_le_add hc hd).trans (le_of_eq (by ring))
  intro x
  rw [run_append,← blank_eq,h,run_dagger,map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul,extend_full,← g,LinearIsometryEquiv.symm_apply_apply,blank_eq]

end FourierSchur.COneProgram

end
end

-- C Two Circuit
section

/-! # Unrolling the causal computation into one circuit with shared gates -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoCircuit
open BitCircuit RoutingCircuit COneFlow Model
variable {X I B S : Type} [Encoding I] [Encoding B] [Encoding S] {m L s t G : ℕ}
  {input : X → I} {out : X → Bits m → Fin m → Prob L}

include B S in
theorem unroll (p : Plan input out s t B S) :
    From (fun z : X × Bits m => (input z.1,z.2))
      (fun z => out z.1 z.2) (s+m*t+m*t) := by
  let a := fun z : X × Bits m => (input z.1,z.2)
  let b := fun z : X × Bits m => ((p.base z.1,p.state z.1 z.2 0),z.2)
  let r := fun z : X × Bits m => p.state z.1 z.2
  have h := From.self a
  have hb : From a b s := (h.fst.trans p.init).pair h.snd |>.weaken (by omega)
  have hr : From b (fun z => RoutingNetwork.take (m+1) (r z)) (0+m*t) := by
    apply PrefixCircuit.scan r ((From.self b).fst.snd)
    intro i hi
    have q := From.self (fun z => (b z,r z i))
    exact ((q.fst.fst.fst.pair (q.snd.pair (q.fst.snd.get ⟨i,hi⟩))).trans (p.next ⟨i,hi⟩)).weaken
      (by omega)
  have hh := hb.trans ((From.self b).fst.fst.pair hr)
  refine (hh.trans (t:=m*t) ?_).weaken (by omega)
  apply From.tab
  intro i
  have q := From.self (fun z : X × Bits m => (p.base z.1,RoutingNetwork.take (m+1) (r z)))
  exact ((q.fst.pair (q.snd.get i.castSucc)).trans (p.current i)).weaken (by omega)

theorem fixed {cond : X → Bits m → Fin m → ℝ} (h : CTwoResult input cond L G) :
    ∃ f : (I × Bits m) → Fin m → Prob L,
      HasCost f ((m+1)*(3*G)) ∧
      (∀ x (z z' : Bits m) (i : Fin m), (∀ j, j < i → z j = z' j) → f (input x,z) i = f (input x,z') i) ∧
      ∀ x z i, |val (f (input x,z) i) - cond x z i| ≤ ((2:ℝ)^L)⁻¹ ^ 12 := by
  obtain ⟨B,S,_,_,out,s,t,⟨p⟩,hs,ht,_,_,ha⟩ := h
  obtain ⟨f,hf,he⟩ := unroll p
  refine ⟨f,hf.mono ?_,?_,?_⟩
  · have h₁ := Nat.mul_le_mul_left m ht
    nlinarith
  · intro x z z' i h'
    rw [show f (input x,z) = out x z from he (x,z),
      show f (input x,z') = out x z' from he (x,z')]
    exact COneMachine.causal_out p x z z' i h'
  · intro x z i
    rw [show f (input x,z) = out x z from he (x,z)]
    exact ha x z i

end FourierSchur.CTwoCircuit

end
end

-- Count Layout
section

/-! Inserting a subcircuit with local zero scratch into any chosen
layout with a sufficient number of extra wires. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CountLayout
open Model Control
open ExactThree (zeroBits)

variable {N n a k b : ℕ}

def embed (e : Layout N n b) : Space n →ₗᵢ[ℂ] Space N :=
  (split e).symm.toLinearIsometry.comp (zeroBlock n b)

theorem block (e : Layout N n b) (v : Space n) (t : Bits b) :
    split e (embed e v) t = if t = zeroBits b then v else 0 := by
  change split e ((split e).symm (zeroBlock n b v)) t = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change (PiLp.single 2 (zeroBits b) v : Blocks n b) t = _
  simp only [PiLp.single_apply]

theorem promote_block {d : ℕ} (e : Layout N n b) (s : Layout b a d)
    (v : Space n) (y : Bits d) :
    split (promote e s) (embed e v) y =
      if y = zeroBits d then clean n a v else 0 := by
  apply (split (flat n a)).injective
  apply PiLp.ext
  intro x
  rw [split_promote,block]
  have hz : split (flat n a) (clean n a v) x =
      if x = zeroBits a then v else 0 := clean_block v x
  have he : pack s y x = zeroBits b ↔ y = zeroBits d ∧ x = zeroBits a := by
    rw [← show pack s (zeroBits d) (zeroBits a) = zeroBits b from GridFlagAux.pack_zero s]
    exact GridFlagAux.pack_eq _ _ _ _ _
  simp only [he]
  by_cases h : y = zeroBits d <;> simp [h,hz]

theorem pad (U : UnitaryOn n) (c : Circuit (n+a))
    (h : ∀ v : Space n, run c (clean n a v) = clean n a (U v))
    (e : Layout N n b) (hab : a ≤ b) :
    ∃ d : Circuit N, d.length = c.length ∧ ∀ v : Space n,
      run d (embed e v) = embed e (U v) := by
  let s : Layout b a (b-a) := (flat a (b-a)).trans (finCongr (Nat.add_sub_of_le hab))
  refine ⟨place (promote e s) c,place_length _ _,?_⟩
  intro v
  apply (split (promote e s)).injective
  apply PiLp.ext
  intro y
  rw [place_run,promote_block,promote_block]
  split <;> simp [h]

theorem active (e : Layout N n b) (c : Circuit n) (v : Space n) :
    run (place e c) (embed e v) = embed e (run c v) := by
  apply (split e).injective
  apply PiLp.ext
  intro t
  rw [place_run,block,block]
  split <;> simp

def append (n k b : ℕ) : Layout (n+(k+b)) (n+k) b :=
  promote (flat n (k+b)) (flat k b)

theorem regroup (v : Space n) (k b : ℕ) :
    clean n (k+b) v = embed (append n k b) (clean n k v) := by
  apply (split (append n k b)).injective
  apply PiLp.ext
  intro y
  rw [block]
  exact CountVacuum.pad_block v k b y

theorem sandwich {z : ℂ} (hz : ‖z‖ = 1)
    (U : UnitaryOn (n+k)) (c : Circuit (n+(k+b)))
    (h : ∀ v : Space (n+k), run c (embed (append n k b) v) = embed (append n k b) (U v))
    (d : Circuit k) (v : Space n) (w : Space k)
    (hv : ‖v‖ ≤ 1) {δ ε : ℝ} (hd : ‖run d (ExactThree.ket (zeroBits k)) - w‖ ≤ ε)
    (he : ‖U (CountVacuum.tensor v w) - z • CountVacuum.tensor v w‖ ≤ δ) :
    let f := place (append n k b) (CountErase.high n d)
    ‖run (f ++ c ++ dagger f) (clean n (k+b) v) -
      z • clean n (k+b) v‖ ≤ ε + δ + ε := by
  intro f
  rw [run_append,run_append,run_dagger,← (run f).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,map_smul,regroup]
  unfold f
  rw [active,h,← map_smul,← map_sub,LinearIsometry.norm_map]
  exact CountVacuum.transfer U v w hv hz he d hd

end FourierSchur.CountLayout

end
end

-- Grid Dyson
section

/-! # Initial-value normalization in Lemma G.3

The shifted characteristic gives a solution with data at −1. Right
multiplication by its value at zero inverted gives an actual solution
of the truncated Dyson equation. The approximation theorems can also
be applied to any independently constructed solution.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace FourierSchur.GridSymbol

open FreeWords GridPrimitive PowerSeries Set

variable {ι : Type} {A E : ℕ → Field ι} {U Y : ℝ → Series ι}
  {L k : ℕ} {B M ν r ρ : ℝ}

/-- The truncated Dyson equation for an amplitude generator Y. -/
structure Dyson (L : ℕ) (hρ : 0 < ρ) (Y U : ℝ → Series ι) : Prop where
  initial : U 0 = 1
  derivative : let _ := jetNormedRing ι L hρ
               let _ := jetNormedAlgebra ι L hρ
               ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt (fun x => cut L (U x))
                 (cut L (Y t) * cut L (U t)) t
  continuous : let _ := jetNormedRing ι L hρ
               ContinuousOn (fun x => cut L (U x)) (Icc 0 1)

def Origin (L : ℕ) (ν : ℝ) (A : ℕ → Field ι) (Y : ℝ → Series ι) : Prop :=
  ∀ t ∈ Ico (0:ℝ) 1, specialize L A t (ν*t) 0 = cut L (Y t)

theorem Constructed.trajectory (he : Constructed L L k ν B r M A E)
    (hρ : 0 < ρ) (t : ℝ) :
    let _ := jetNormedRing ι L hρ
    let _ := jetNormedAlgebra ι L hρ
    HasDerivAt (fun x => specialize L E x (ν*x) 0)
      (specialize L A t (ν*t) 0 * specialize L E t (ν*t) 0) t :=
  total_tangent E A hρ he.ode t

theorem Constructed.exists_dyson (he : Constructed L L k ν B r M A E)
    (hρ : 0 < ρ) (ho : Origin L ν A Y) : ∃ U, Dyson L hρ Y U := by
  let _ := jetNormedRing ι L hρ
  let _ := jetNormedAlgebra ι L hρ
  let V := fun x => specialize L E x (ν*x) 0
  let W := geometric L (V 0)
  have hin : Order 1 (1 - V 0) := by
    apply order_one_of_constant
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk,he.initial]
    rfl
  have h0 : V 0 * W = 1 := (geometric_inverse _ hin.nilpotent).2
  choose f hf using cut_surjective (ι := ι) L
  let U := fun t : ℝ => if t = 0 then (1:Series ι) else f (V t * W)
  have hu : (fun t => cut L (U t)) = fun t => V t * W := by
    funext t
    unfold U
    split
    · rename_i h; rw [h,map_one,h0]
    · exact hf _

  refine ⟨U, by simp [U], ?_, ?_⟩
  · refine fun t ht => ?_
    rw [hu,show cut L (U t) = V t * W from congrFun hu t, ← ho t ht, ← mul_assoc]
    exact (he.trajectory hρ t).mul_const W
  · rw [hu]
    exact (continuous_iff_continuousAt.mpr
      (fun t => ((he.trajectory hρ t).mul_const W).continuousAt)).continuousOn

theorem SeedBounds.control (ha : SeedBounds L B A) (h : Params L k ν B r)
    (hm : B ≤ M) (n : ℕ) (hn : 0 < n) (hn' : n ≤ L) :
    Expansion (4*L) B r n True (M^n) (A n) := by
  have hb := zero_le_one.trans h.base
  exact (Expansion.radius (ha.estimate n hn hn') h.radius.le h.le_one).weaken
    (pow_le_pow_left₀ hb hm _)

theorem Constructed.dynamics (he : Constructed L L k ν B r M A E)
    (ha : SeedBounds L B A) (h : Params L k ν B r) (hm : B ≤ M)
    {hρ : 0 < ρ} (hs : ρ*M ≤ 1/8) (ho : Origin L ν A Y) (hu : Dyson L hρ Y U) :
    Dynamics hρ L ν E A U := by
  let _ := jetNormedRing ι L hρ
  let _ := jetNormedAlgebra ι L hρ
  refine ⟨hu.initial,fun t _ => he.trajectory hρ t,?_,?_,hu.continuous,2,?_⟩
  · refine fun t ht => ?_
    rw [ho t ht]
    exact hu.derivative t ht
  · exact (continuous_iff_continuousAt.mpr
      (fun t => (he.trajectory hρ t).continuousAt)).continuousOn
  · intro t ht
    exact slope_mass hρ (h.base.trans hm) hs h.radius.le ha.constant
      (ha.control h hm) _ ht.2.le

end FourierSchur.GridSymbol

end
end

-- Grid Parameters
section

/-! # Explicit polynomial scales for the grid estimate

For seed bound L^c the auxiliary radius is L^(-(2c+10)).
All bounds are independent of the oscillation frequency.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridSymbol

variable {L k c D H : ℕ} {ν : ℝ}

def growth (L c : ℕ) : ℝ := (L:ℝ)^(2*c+10)

theorem growth_base (hL : 4 ≤ L) (c : ℕ) :
    (1024:ℝ) * L^2 * ((L:ℝ)^c)^2 ≤ growth L c := by
  have hl : 4 ≤ (L:ℝ) := by exact_mod_cast hL
  have h : (1024:ℝ) ≤ (L:ℝ)^8 := by
    exact le_trans (b := (4:ℝ)^8) (by norm_num) (by gcongr)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ (L:ℝ)^2)) (by positivity : 0 ≤ ((L:ℝ)^c)^2)).trans_eq ?_
  rw [← pow_add,← pow_mul,← pow_add,growth,show 8+2+c*2 = 2*c+10 by omega]

theorem growth_dominates (hL : 4 ≤ L) (c : ℕ) :
    (L:ℝ)^c ≤ growth L c :=
  pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ L)) (by omega)

theorem growth_bound (hL : 4 ≤ L) (c : ℕ) :
    48*((L:ℝ)+1)*(↑(4*L:ℕ)+1)*(L:ℝ)^c ≤ growth L c := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have h : (L:ℝ)^c ≤ ((L:ℝ)^c)^2 := by
    rw [sq]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)
  refine le_trans ?_ (growth_base hL c)
  calc
    _ ≤ 48 * (2*(L:ℝ)) * (5*L) * ((L:ℝ)^c)^2 := by
      push_cast
      gcongr <;> linarith
    _ = 480 * (L:ℝ)^2 * ((L:ℝ)^c)^2 := by ring
    _ ≤ _ := by gcongr; norm_num

theorem growth_params (hL : 4 ≤ L) (hk : 0 < k) (hν : 0 ≤ ν) (c : ℕ) :
    Params L k ν ((L:ℝ)^c) (growth L c)⁻¹ := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hm : 0 < growth L c := by unfold growth; positivity
  refine ⟨hL,hk,hν,one_le_pow₀ hl,by positivity,?_⟩
  rw [← div_eq_mul_inv,div_le_one hm]
  push_cast
  exact le_trans (le_of_eq (by ring)) (growth_base hL c)

theorem growth_small (hL : 4 ≤ L) (hD : 2*c+12 ≤ D) :
    ((L:ℝ)^D)⁻¹ * growth L c ≤ 1/8 := by
  have hl : 4 ≤ (L:ℝ) := by exact_mod_cast hL
  have hl' : (1:ℝ) ≤ L := by linarith
  rw [inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,growth]
  calc
    _ ≤ (L:ℝ)^(2*c+10) * (L:ℝ)^2 := by gcongr; nlinarith
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hl' (by omega)

theorem growth_grid (hL : 4 ≤ L) (c : ℕ) :
    4*Real.exp (4*2) * (2*((growth L c)⁻¹)⁻¹^(2*L)) ≤ (L:ℝ)^((4*c+28)*L) := by
  have hl : 4 ≤ (L:ℝ) := by exact_mod_cast hL
  have hl' : (1:ℝ) ≤ L := by linarith
  have h₁ : Real.exp (4*2) ≤ (3:ℝ)^8 := by
    rw [show (4:ℝ)*2 = ↑(8:ℕ) * (1:ℝ) by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have h₂ : 4*Real.exp (4*2)*2 ≤ (L:ℝ)^8 := by
    refine le_trans (b := (4:ℝ)^8) ?_ (by gcongr)
    linarith
  rw [inv_inv,← mul_assoc,growth,← pow_mul]
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (L:ℝ)^((2*c+10)*(2*L)))).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hl' (by nlinarith)

theorem growth_order (hL : 4 ≤ L) (hD : 2*c+12 ≤ D) (hH : D+5 ≤ H) :
    ((L:ℝ)^H)⁻¹ ≤ (growth L c)⁻¹ := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  unfold growth
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hl (by omega))

end FourierSchur.GridSymbol

end
end

-- Grid Seed Modes
section

/-! # G.3. Cut off input modes before applying the coefficient calculus

Only values of the input derivatives in the interval of (G.1) enter the estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridSeed
open GridSymbol FreeWords Finset
variable {ι : Type*} {L : ℕ} {B P : ℝ}

def clipped (L : ℕ) (f : ℝ → ℂ) := (fun t => (GridCutoff.g L t : ℂ)) * f

theorem clipped_profile (hL : 4 ≤ L) (hP : 0 ≤ P) (hB : max ((L:ℝ)^4) P ≤ B)
    (f : ℝ → ℂ) (hs : ContDiff ℝ (4*L:ℕ) f)
    (hb : ∀ p ≤ 4*L, ∀ t ∈ Set.Icc (-1:ℝ) 1, ‖iteratedDeriv p f t‖ ≤ P^(p+1)) :
    Profile (4*L) B True (((4*L:ℕ)+1:ℝ)*(L:ℝ)^4*P) (clipped L f) := by
  have hg : ContDiff ℝ (4*L:ℕ) (fun t => (GridCutoff.g L t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (GridCutoff.smooth hL)
  have h₁ := (le_max_left _ _).trans hB
  have h₂ := (le_max_right _ _).trans hB
  have hB₀ := hP.trans h₂
  refine ⟨hg.mul hs,fun _ t ht => by simp [clipped, GridCutoff.left L ht],by positivity,?_⟩
  intro p hp t ht
  have hG : ContDiffAt ℝ p (fun r => (GridCutoff.g L r : ℂ)) t :=
    (hg.of_le (by exact_mod_cast hp)).contDiffAt
  have hF : ContDiffAt ℝ p f t := (hs.of_le (by exact_mod_cast hp)).contDiffAt
  rw [clipped,iteratedDeriv_mul hG hF]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := ∑ _i ∈ range (p+1), (L:ℝ)^4*P*p.factorial*B^p)
  · refine sum_le_sum fun i hi => ?_
    have hip : i ≤ p := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [scalar_derivative (GridCutoff.smooth hL) (hip.trans hp)]
    by_cases ht₀ : -1 ≤ t
    · have hi' := GridCutoff.derivative_bound hL (hip.trans hp) t
      rw [pow_mul] at hi'
      have hm := hi'.trans (derivative_price (by positivity) h₁ i)
      have hn := (hb (p-i) (by omega) t ⟨ht₀,ht⟩).trans (derivative_price hP h₂ (p-i))
      rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))
        hn (norm_nonneg _) (by positivity)).trans ?_
      have hfact : (p.choose i:ℝ) * i.factorial * (p-i).factorial = p.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hip
      have he : B^i * B^(p-i) = B^p := by rw [← pow_add,Nat.add_sub_of_le hip]
      exact le_of_eq (by
        calc
          _ = (L:ℝ)^4*P*((p.choose i:ℝ)*i.factorial*(p-i).factorial)*(B^i * B^(p-i)) := by ring
          _ = _ := by rw [hfact,he])
    · have hid : i ≤ GridCutoff.degree L := by unfold GridCutoff.degree; omega
      simp only [GridCutoff.flat_left hid (le_of_not_ge ht₀),Complex.ofReal_zero,
        mul_zero,zero_mul,norm_zero]
      positivity
  · rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hp) (1:ℝ))
      (by positivity : 0 ≤ (L:ℝ)^4*P*p.factorial*B^p)).trans (le_of_eq (by ring))

theorem marked_modes (hL : 4 ≤ L) (hP : 0 ≤ P) (hB : max ((L:ℝ)^4) P ≤ B)
    (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hs : ∀ i m, m ∈ Icc (-1:ℤ) 1 → ContDiff ℝ (4*L:ℕ) (f i m))
    (hc : ∀ i t θ, (c i t θ:ℂ) = ∑ m ∈ Icc (-1:ℤ) 1, phase m θ * f i m t)
    (hb : ∀ i, ∀ m ∈ Icc (-1:ℤ) 1, ∀ p ≤ 4*L, ∀ t ∈ Set.Icc (-1:ℝ) 1,
      ‖iteratedDeriv p (f i m) t‖ ≤ P^(p+1)) (i : ι) :
    Bound (4*L) B 1 True (markedCost (4*L) ((L:ℝ)^4) (3*P))
      (fun t θ _ => factor (GridCutoff.g L) c t θ i • letter i) := by
  let s := Icc (-1:ℤ) 1
  let F := fun m : ℤ => atom (clipped L (f i m)) m 0 (letter i)
  let K := ((4*L:ℕ)+1:ℝ)*(L:ℝ)^4*P
  have hm : ∀ m ∈ s, Bound (4*L) B 1 True K (F m) := by
    intro m hm
    have hn : m.natAbs ≤ 1 := by
      obtain ⟨_,_⟩ := mem_Icc.mp hm
      omega
    have hp := clipped_profile hL hP hB (f i m) (hs i m hm) (hb i m hm)
    exact Bound.single _ m 0 (letter i) (mass_letter _).le hn hp.smooth hp.zero hp.nonneg hp.bound
  have he : (∑ m ∈ s, F m) = fun t θ (_ : ℂ) =>
      factor (GridCutoff.g L) c t θ i • letter i := by
    funext t θ w
    simp only [Finset.sum_apply,F,atom,clipped,Pi.mul_apply,factor,Complex.ofReal_mul,
      pow_zero,one_mul,hc,mul_sum,sum_smul]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_left_comm]
  have hw : ∑ _m ∈ s, K ≤ markedCost (4*L) ((L:ℝ)^4) (3*P) := by
    rw [sum_const,nsmul_eq_mul,show s.card = 3 by decide]
    unfold markedCost K
    norm_num
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (by simp : 1 ≤ (4:ℝ)*L+1))
    exact le_of_eq (by ring)
  rw [← he]
  exact (Bound.sum s F (fun _ => K) hm).mono le_rfl id hw

end FourierSchur.GridSeed

end
end

-- Grid Seed Monomial
section

/-! # G.3. Multiplicative cost of a word with the first marked factor removed -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace FourierSchur.GridSeed
open GridSymbol FreeWords
variable {ι : Type*} {N n : ℕ} {B C G a : ℝ} {f g₁ : GridSymbol.Field ι}

def budget (N : ℕ) (G C : ℝ) := ((N:ℝ)+1)*leafCost N G C

theorem budget_pos (N : ℕ) (hg : 1 ≤ G) (hc : 1 ≤ C) : 0 < budget N G C := by
  obtain ⟨h1,h2⟩ := costs N hg hc
  have h : 0 < leafCost N G C := zero_lt_one.trans_le (h1.trans h2)
  unfold budget
  positivity

theorem bound_cons {p q r : Prop} (hB : 0 ≤ B)
    (hf : Bound N B 1 p (leafCost N G C) f)
    (hg : Bound N B n q (budget N G C ^ n) g₁) (hr : r → p ∨ q) :
    Bound N B (n+1) r (budget N G C ^ (n+1)) (f*g₁) := by
  refine (hf.mul hg hB).mono (by omega) hr ?_
  rw [pow_succ']
  exact le_rfl

variable (g : ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ)
    (ha : |a| ≤ 1) (hB : 0 ≤ B) (hG : 1 ≤ G) (hC : 1 ≤ C)
    (hm : ∀ i, Bound N B 1 True (markedCost N G C)
      (fun t θ _ => factor g c t θ i • letter i))

include ha hB hm in
theorem bound_full_marked (i : ι) :
    Bound N B 1 False (leafCost N G C)
      (fun t θ w => (((a:ℂ)+w)*factor g c t θ i) • letter i) := by
  have h := (bound_scale ι N hB ha).mul (hm i) hB
  have he : ((fun _ _ w => ((a:ℂ)+w) • (1:Poly ι)) *
      (fun t θ _ => factor g c t θ i • letter i) : GridSymbol.Field ι) =
      fun t θ w => (((a:ℂ)+w)*factor g c t θ i) • letter i := by
    funext t θ w
    simp only [Pi.mul_apply,one_mul,smul_mul_assoc,smul_smul]
  rw [he] at h
  exact h.mono le_rfl (by simp) le_rfl

include ha hB hG hC hm

theorem bound_body (l : List (Tag ι)) :
    Bound N B l.length False (budget N G C ^ l.length)
      (fun t θ w => body (fun j => ((a:ℂ)+w)*factor g c t θ j) l) := by
  induction l with
  | nil =>
    simpa [body] using bound_power N hB 0 (1:Poly ι) mass_one.le
  | cons i l ih =>
    cases h : i.2
    · obtain ⟨h1,h2⟩ := costs N hG hC
      have hs := (bound_letter N hB i.1).mono (by decide : 0 ≤ 1) id (h1.trans h2)
      simp only [List.length_cons,body,h,Bool.false_eq_true,if_false]
      exact bound_cons hB hs ih (by simp)
    · simp only [List.length_cons,body,h,if_true]
      exact bound_cons hB (bound_full_marked g c ha hB hm i.1) ih (by simp)

theorem bound_delta (l : List (Tag ι)) :
    Bound N B l.length True (budget N G C ^ l.length)
      (fun t θ w => delta (factor g c t θ) ((a:ℂ)+w) l) := by
  induction l with
  | nil =>
    exact (Bound.zero N B 0 True).mono le_rfl id (by simp)
  | cons i l ih =>
    obtain ⟨h1,h2⟩ := costs N hG hC
    cases h : i.2
    · have hs := (bound_letter N hB i.1).mono (by decide : 0 ≤ 1) id (h1.trans h2)
      simp only [List.length_cons,delta,h,Bool.false_eq_true,if_false]
      exact bound_cons hB hs ih (by simp)
    · have hs := (hm i.1).mono le_rfl id h2
      simp only [List.length_cons,delta,h,if_true]
      exact bound_cons hB hs (bound_body g c ha hB hG hC hm l) (by simp)

end FourierSchur.GridSeed

end
end

-- Grid Quartic Operator
section

/-! # Appendix G. Direct operator estimate for quartic trees, including an empty alphabet -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.GridSymbol
open GridSeed Pulse FreeWords Duhamel DuhamelAllL DuhamelRemainder DuhamelQuartic DuhamelPower Set
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Y : ι → End E} (F : Flow Y) {L p : ℕ} {s A Z : ℝ}

theorem empty_quartic [IsEmpty ι] (l : List (ℝ × Pulse.Tree ι)) (w : Word ι)
    (y : ℝ → E) (hy : ∀ u, |u| ≤ |s| → HasDerivAt y (quarticEval l Y (y (u^4))) (u^4)) :
    evolve F w s (y 0) = y (s^4) := by
  have hl : l = [] := by
    cases l with
    | nil => rfl
    | cons r _ => exact (tree_nonempty r.2).elim fun i => isEmptyElim i
  have hw : w = [] := by
    cases w with
    | nil => rfl
    | cons r _ => exact isEmptyElim r.1
  subst l w
  simp only [quarticEval,List.map_nil,List.sum_nil,LinearMap.zero_apply] at hy
  let I := Icc (-|s|) |s|
  let f := fun u : ℝ => y (u^4)
  have hd : ∀ u ∈ I, HasDerivWithinAt f ((fun _ => (0 : E)) u) I u := by
    intro u hu
    apply HasDerivAt.hasDerivWithinAt
    simpa [f,Function.comp_def] using!
      (hy u (abs_le.mpr hu)).scomp (h := fun t : ℝ => t^4) u ((hasDerivAt_id' u).pow 4)
  have h0 : (0:ℝ) ∈ I := abs_le.mp (by simp)
  have hs : s ∈ I := abs_le.mp le_rfl
  have he := (convex_Icc (-|s|) |s|).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun _ _ => norm_zero.le) hs h0
  simpa [f,evolve,sub_eq_zero] using he

theorem quartic_operator (b m d : ℕ) (hL : 4 ≤ L)
    (hs : |s| ≤ ((L:ℝ)^(exponent b m d A Z))⁻¹)
    (w : Word ι) (hw : w.length ≤ L^b) (hc : charge id w ≤ (L:ℝ)^b)
    (l : List (ℝ × Pulse.Tree ι)) (ht : ∀ r ∈ l, leaves r.2 = 4)
    (hm : mass (quarticY l) ≤ (L:ℝ)^b)
    (he : weight L ((L:ℝ)^d)⁻¹ (series w - ideal (quarticY l)) ≤ ((L:ℝ)^(2*L))⁻¹)
    (y : ℝ → E) (hy : ∀ u, |u| ≤ |s| → HasDerivAt y (quarticEval l Y (y (u^4))) (u^4))
    (h : ∀ u, |u| ≤ |s| → Moment F L (L^b) ((L:ℝ)^m)⁻¹
      (Real.exp (Z*L)) ((L:ℝ)^m) u (y (u^4))) :
    ‖evolve F w s (y 0) - y (s^4)‖ ≤ Real.exp (-A*L) := by
  cases isEmpty_or_nonempty ι with
  | inl hi =>
    rw [empty_quartic F l w y hy,sub_self,norm_zero]
    exact (Real.exp_pos _).le
  | inr hi =>
    obtain ⟨P,hP,hX⟩ := quartic_form l ht
    refine lemma_G_4_quartic F b m d hL hs w hw hc P ?_ ?_ y ?_ h
    · rwa [hP]
    · rwa [hP]
    · rwa [hX Y]

end FourierSchur.GridSymbol

end
end

-- Grid Seed Degree
section

/-! # G.3. Actual word degree of the seed quotient, including at x = 0 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSeed
open FreeWords Pulse DuhamelPower PowerSeries
variable {ι : Type*}

theorem body_degree (b : ι → ℂ) (l : List (Tag ι)) :
    DuhamelDynkin.Pure l.length (body b l) := by
  induction l with
  | nil =>
    rw [body,MonoidAlgebra.one_def]
    exact .single _ _ rfl
  | cons i l ih =>
    have h : DuhamelDynkin.Pure 1 (letter i.1) := .single _ _ rfl
    rw [List.length_cons,add_comm,body]
    split
    · exact (h.smul _).mul ih
    · exact h.mul ih

theorem delta_degree (b : ι → ℂ) (x : ℂ) (l : List (Tag ι)) :
    DuhamelDynkin.Pure l.length (delta b x l) := by
  induction l with
  | nil => simp [delta,DuhamelDynkin.Pure]
  | cons i l ih =>
    have h : DuhamelDynkin.Pure 1 (letter i.1) := .single _ _ rfl
    rw [List.length_cons,add_comm,delta]
    split
    · exact (h.smul _).mul (body_degree _ _)
    · exact h.mul ih

theorem reduced_degree (b : ι → ℂ) (x : ℂ) {n : ℕ} {P : Poly (Tag ι)}
    (h : DuhamelDynkin.Pure n P) : DuhamelDynkin.Pure n (reduced b x P) := by
  apply DuhamelDynkin.Pure.sum
  intro u hu
  rw [← h u hu]
  exact (delta_degree _ _ _).smul _

theorem amplitude_degree (k : ℕ) (a : ℝ) (g : ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ)
    (v : Word (Tag ι)) (t θ : ℝ) (w : ℂ) :
    Homogeneous (specialize (amplitude k a g c v) t θ w) := by
  intro n
  rw [specialize,coeff_mk,amplitude,coeff_mk]
  split
  · change DuhamelDynkin.Pure n (0 : Poly ι)
    simp [DuhamelDynkin.Pure]
  · exact (reduced_degree _ _ (homogeneous_series _ n)).smul _

end FourierSchur.GridSeed

end
end

-- Grid Seed Exact
section

/-! # G.3. The actual seeds have the prescribed constant and exact expansion -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSeed
open Pulse FreeWords DuhamelPower PowerSeries

variable {ι : Type*} (a : ℝ) (g : ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ)

def linearA (l : List ι) := amplitude 1 a g c (linear l)

def quarticA (l : List (ℝ × Pulse.Tree ι)) := amplitude 4 a g (fun _ _ _ => 1) (quartic l)

theorem linear_expansion (l : List ι) (L : ℕ) (t θ w : ℝ) :
    (↑(run (pulseUnit L) (linearSeed g c l t θ (a+w) w)) : Jet ι L) =
      1 + (((a+w)*w^1:ℝ):ℂ) • cut L (specialize (linearA a g c l) t θ w) := by
  obtain ⟨P,hp,_⟩ := linear_lead l
  rw [← linear_realize]
  exact expansion_cut a g c _ (by decide : 0 < 1) hp (linear_erase _) _ _ _ _

theorem quartic_expansion (l : List (ℝ × Pulse.Tree ι)) (hl : ∀ r ∈ l, leaves r.2 = 4)
    (L : ℕ) (t θ w : ℝ) :
    (↑(run (pulseUnit L) (bracketSeed g l t θ (a+w) w)) : Jet ι L) =
      1 + (((a+w)*w^4:ℝ):ℂ) • cut L (specialize (quarticA a g l) t θ w) := by
  obtain ⟨P,hp,_⟩ := quartic_lead l hl
  rw [← quartic_realize]
  exact expansion_cut a g (fun _ _ _ => 1) _ (by decide : 0 < 4) hp (quartic_erase _) _ _ _ _

theorem linearY_smul (x : ℝ) (b : ι → ℝ) (l : List ι) :
    linearY l (fun i => x*b i) = (x:ℂ) • linearY l b := by
  unfold linearY
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [Complex.ofReal_mul,smul_add,smul_smul]

theorem linear_constant (l : List ι) (ha : 0 < a) (t θ : ℝ) :
    specialize (linearA a g c l) t θ 0 =
      C ((g t:ℂ) • linearY l (fun i => c i t θ)) * X^1 := by
  obtain ⟨P,hp,hb⟩ := linear_lead l
  refine GridSeed.constant a g c _ (by decide : 0 < 1) hp ha (linear_erase _) t θ _ ?_
  rw [hb,linearY_smul (a*g t) (fun i => c i t θ),Complex.ofReal_mul,mul_smul]

theorem quartic_constant (l : List (ℝ × Pulse.Tree ι)) (hl : ∀ r ∈ l, leaves r.2 = 4)
    (ha : 0 < a) (t θ : ℝ) :
    specialize (quarticA a g l) t θ 0 = C ((g t:ℂ) • quarticY l) * X^4 := by
  obtain ⟨P,hp,hb⟩ := quartic_lead l hl
  refine GridSeed.constant a g (fun _ _ _ => 1) _ (by decide : 0 < 4) hp ha
    (quartic_erase _) t θ _ ?_
  simp only [mul_one,hb,Complex.ofReal_mul,mul_smul]

end FourierSchur.GridSeed

end
end

-- Count Quant
section

/-! E.2. A fixed scalar is addressed by two compile-time words.
The square-grid shear estimate is monotone in its matrix dimension. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CountQuant
open ShearGatesWords ShearGatesNumbers ShearGatesDigits CountScalar
open ElementaryFixed FiniteShears
open scoped Matrix.Norms.L2Operator

def words (q : ℕ) (z : ℂ) : Block 1 (2*q+4) :=
  (fun _ _ => quant q z.re, fun _ _ => quant q z.im)

def rounded (q : ℕ) (z : ℂ) := decode q (words q z)

theorem words_value (q : ℕ) (z : ℂ) :
    rounded q z = cv (quant q z.re,quant q z.im) • (1 : Mat 1) := by
  ext i j
  rw [Subsingleton.elim j i]
  simp only [rounded,decode,scaled,Matrix.smul_apply,smul_eq_mul,gauss,Matrix.of_apply,
    Matrix.one_apply_eq,mul_one,complexInteger,words,ShearGatesWords.read,ModularProduct.signed]
  have he : ((2:ℂ)^q)⁻¹ = (↑(((2:ℝ)^q)⁻¹):ℂ) := by push_cast; rfl
  rw [he]
  apply Complex.ext
  · rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    simp [cv,val,div_eq_mul_inv,mul_comm]
  · rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    simp [cv,val,div_eq_mul_inv,mul_comm]

theorem error (q : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖rounded q z - op z‖ ≤ Grid.spacing (2^q) ^ 2 := by
  have h : ‖z‖ ≤ (2:ℝ)^q := hz.trans_le (one_le_pow₀ (by norm_num))
  rw [words_value,op,← sub_smul,norm_smul,norm_one,mul_one]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  refine (add_le_add (val_quant q ((Complex.abs_re_le_norm z).trans h))
    (val_quant q ((Complex.abs_im_le_norm z).trans h))).trans ?_
  rw [Grid.spacing,Real.sq_sqrt (by positivity), Nat.cast_pow,Nat.cast_ofNat,
    div_eq_mul_inv,← two_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.two_le_pi]) (by positivity)

theorem mono {n l : ℕ} {h : ℝ} (hh : 0 ≤ h) (hn : 1 ≤ n) :
    squaredBound 1 l h ≤ squaredBound n l h := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold squaredBound ThreeModular.total ModularShear.error deviation
  push_cast
  gcongr

def bound (κ l : ℕ) := (2000:ℝ)*((l:ℝ)+1)^2 / 2^κ

theorem decay (κ l : ℕ) :
    squaredBound 1 l (Grid.spacing (2^(2*κ))) ≤ bound κ l ^ 2 := by
  refine (mono (Grid.spacing_pos _).le (show 1 ≤ l+1 by omega)).trans ?_
  simpa only [bound,Nat.cast_add,Nat.cast_one] using
    (ShearGatesDecay.binary (n:=l+1) (l:=l) (by omega) (by nlinarith) κ)

end FourierSchur.CountQuant

end
end

-- Shear Gates Physical
section

/-! # Exact in-place execution with the control retained

An arbitrary fixed-width control preparation is computed inside both
Boolean DAGs. Bennett's in-place construction runs and uncomputes the
DAGs. The whole ambient bit space is addressed bijectively.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.ShearGatesPhysical

open BitCircuit ShearGatesNumbers ShearGatesWords ShearGatesCost FiniteShears
open NandCompiler Model

variable {n q p w b s u t : ℕ}

abbrev Plane (n q : ℕ) := Block n q × Block n q
abbrev Label (n q : ℕ) := GridCode n q × GridCode n q

def identify (n q : ℕ) : Plane n q ≃ Label n q :=
  Equiv.prodCongr (grid n q).toEquiv (grid n q).toEquiv

def relative (F : Block n p → Mat n) (q : ℕ) : Equiv.Perm (Reg n p q) where
  toFun z := (z.1, (identify n q).symm (finitePermutation (2^q) (F z.1) (identify n q z.2)))
  invFun z := (z.1, (identify n q).symm ((finitePermutation (2^q) (F z.1)).symm (identify n q z.2)))
  left_inv z := by simp
  right_inv z := by simp

theorem one_inverse (hq : 1 ≤ q) (hw : b+1+q ≤ w) (t : Bool)
    (a : Block n p) (z : Plane n q) :
    identify n q (pull w b t (a,z)).2 =
      ThreeModular.rotate (displacement (2^q) (operator t (decode b a))) (identify n q z) := by
  change (grid n q z.2,grid n q (z.1 + shiftWords w b t a z.2)) = _
  rw [map_add, shift_exact hq hw]
  rfl

theorem execute_eq (hq : 1 ≤ q) (hw : b+1+q ≤ w) :
    execute (n:=n) (p:=p) (q:=q) w b = relative (decode b) q := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro z
  obtain ⟨a,P⟩ := z
  apply Prod.ext
  · rfl
  · apply (identify n q).injective
    let P₁ := (pull w b false (a,P)).2
    let P₂ := (pull w b true (a,P₁)).2
    change identify n q (pull w b false (a,P₂)).2 =
      identify n q ((identify n q).symm ((finitePermutation (2^q) (decode b a)).symm (identify n q P)))
    rw [Equiv.apply_symm_apply, one_inverse hq hw]
    unfold P₂
    rw [one_inverse hq hw]
    unfold P₁
    rw [one_inverse hq hw]
    rfl

def retain (g : Block n p → Block n u) (f : Reg n u q → Reg n u q) (z : Reg n p q) :
    Reg n p q := (z.1,(f (g z.1,z.2)).2)

theorem retain_cost {g : Block n p → Block n u} {f : Reg n u q → Reg n u q}
    (hg : HasCost g t) (hf : HasCost f s) :
    HasCost (retain g f) (t + s) := by
  have hc := HasCost.fst (Block n p) (Plane n q)
  have hk := HasCost.snd (Block n p) (Plane n q)
  have hr := hf.comp ((hg.comp hc).pair hk)
  exact (hc.pair ((HasCost.snd _ _).comp hr)).mono (by omega)

theorem forward_retained (g : Block n p → Block n u) (F : Block n u → Mat n) :
    (relative (F ∘ g) q : Reg n p q → Reg n p q) = retain g (relative F q) := by
  funext z
  rfl

theorem backward_retained (g : Block n p → Block n u) (F : Block n u → Mat n) :
    ((relative (F ∘ g) q).symm : Reg n p q → Reg n p q) = retain g (relative F q).symm := by
  funext z
  rfl

theorem relative_cost (hu : 1 ≤ u) (hq : 1 ≤ q) (hw : b+1+q ≤ w)
    (hm : HasCost (ModularProduct.product (n:=n) (p:=w)) s)
    {g : Block n p → Block n u} (hg : HasCost g t) :
    HasCost (relative (decode b ∘ g) q) (t + 57 * unitCost n w s) ∧
    HasCost (relative (decode b ∘ g) q).symm (t + 57 * unitCost n w s) := by
  obtain ⟨hf,hr⟩ := execute_cost hu hq hw hm
  rw [execute_eq hq hw] at hf hr
  rw [forward_retained, backward_retained]
  exact ⟨retain_cost hg hf,retain_cost hg hr⟩

scoped instance finiteBits (w : ℕ) : Fintype (BitVec w) :=
  Fintype.ofEquiv _ (BitVec.equivFin (m:=w)).toEquiv.symm

theorem card_block (n w : ℕ) :
    Fintype.card (Block n w) = 2^width (Block n w) := by
  have hb : Fintype.card (BitVec w) = 2^w := by
    simpa using Fintype.card_congr (BitVec.equivFin (m:=w)).toEquiv
  simp only [Block, ModularProduct.Inputs, ModularProduct.Words, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fin, width_product, width_function, width_bitvec,
    hb, pow_add, ← pow_mul]
  ring_nf

def codes (n p q : ℕ) : Reg n p q ≃ Bits (width (Reg n p q)) :=
  Equiv.ofBijective code (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨Encoding.inj, ?_⟩
    change Fintype.card (Block n p × (Block n q × Block n q)) =
      Fintype.card (Fin (width (Block n p) + (width (Block n q) + width (Block n q))) → Bool)
    rw [Fintype.card_prod, show Fintype.card (Block n q × Block n q) =
        Fintype.card (Block n q) * Fintype.card (Block n q) from Fintype.card_prod _ _,
      card_block n p, card_block n q, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      pow_add, pow_add])

def bitPerm (F : Block n p → Mat n) (q : ℕ) : Equiv.Perm (Bits (width (Reg n p q))) :=
  ((codes n p q).symm.trans (relative F q)).trans (codes n p q)

theorem bitPerm_code (F : Block n p → Mat n) (x : Reg n p q) :
    bitPerm F q (code x) = code (relative F q x) := by
  change codes n p q (relative F q ((codes n p q).symm (codes n p q x))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem bitPerm_inverse (F : Block n p → Mat n) (x : Reg n p q) :
    (bitPerm F q).symm (code x) = code ((relative F q).symm x) := by
  apply (bitPerm F q).injective
  rw [Equiv.apply_symm_apply, bitPerm_code, Equiv.apply_symm_apply]

def Physical (q : ℕ) (F : Block n p → Mat n) (B : ℝ) : Prop :=
  ∃ a : ℕ, (a:ℝ) ≤ B ∧ ∃ c : Circuit (width (Reg n p q) + a),
    (c.length:ℝ) ≤ B ∧ ((dagger c).length:ℝ) ≤ B ∧
    Bennett.BothWays c (bitPerm F q) ∧
    ∀ S : Submodule ℂ (Space (width (Reg n p q))),
      CleanImplements c S ((quantum (bitPerm F q)).toLinearIsometry.comp S.subtypeₗᵢ) 0

theorem compile {F : Block n p → Mat n}
    (h₁ : HasCost (relative F q) t) (h₂ : HasCost (relative F q).symm t)
    {B : ℝ} (h : ((384*t + 4*width (Reg n p q) : ℕ) : ℝ) ≤ B) :
    Physical q F B := by
  obtain ⟨r,hr,d,hd⟩ := h₁
  obtain ⟨u,hu,e,he⟩ := h₂
  have hd' : ∀ y, d.eval y = bitPerm F q y := by
    intro y
    obtain ⟨x,rfl⟩ := (codes n p q).surjective y
    exact (hd x).trans (bitPerm_code F x).symm
  have he' : ∀ y, e.eval y = (bitPerm F q).symm y := by
    intro y
    obtain ⟨x,rfl⟩ := (codes n p q).surjective y
    exact (he x).trans (bitPerm_inverse F x).symm
  obtain ⟨a,ha,c,hc,hb,hq⟩ := FanInTwo.bijective (bitPerm F q) d e hd' he'
  have hc' : (c.length:ℝ) ≤ B := (Nat.cast_le.mpr (by omega)).trans h
  exact ⟨a,(Nat.cast_le.mpr (by omega)).trans h,c,hc',by rw [dagger_cost]; exact hc',hb,hq⟩

end FourierSchur.ShearGatesPhysical

end
end

-- Shear Gates Accuracy
section

/-! # Correctness of the fixed-width control computation

No range promise is imposed on intermediate integer arithmetic. On
promised inputs the final signed word fits, so decoding recovers the
dyadic polynomial approximation to the controlled unitary.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.ShearGatesAccuracy

open Finset NormedSpace ShearGatesDigits ShearGatesWords ShearGatesNumbers ShearGatesHorner
open ShearGatesTaylor
open scoped Matrix.Norms.L2Operator

variable {n w p b d κ : ℕ}

theorem entry_norm (A : Mat n) (i j : Fin n) : ‖A i j‖ ≤ ‖A‖ := by
  have h := ShearDisplacement.square_sum A (Pi.single j 1)
  rw [Matrix.mulVec_single_one] at h
  have ht : ∑ k, ‖(Pi.single j 1 : Fin n → ℂ) k‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj]
    · simp
  rw [ht, mul_one] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (single_le_sum (f:=fun k => ‖Matrix.col A j k‖ ^ 2) (fun _ _ => sq_nonneg _)
    (mem_univ i)).trans h

theorem integer_bound (X : ZPair n) (h : ‖scaled b X‖ ≤ 2) (i j : Fin n) :
    ‖gauss X i j‖ ≤ (2:ℝ)^b * 2 := by
  have he : gauss X = (2:ℂ)^b • scaled b X := by
    rw [scaled, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (two_ne_zero : (2:ℂ) ≠ 0)), one_smul]
  apply (entry_norm _ i j).trans
  rw [he, norm_smul, norm_pow, Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem word_exact (hw : b+3 ≤ w) (z : ℤ) (h : |(z:ℝ)| ≤ (2:ℝ)^b * 2) :
    (BitVec.ofInt w z).toInt = z := by
  have hlt : |z| < (2:ℤ)^(w-1) := by
    have h' : |z| ≤ (2:ℤ)^b * 2 := by exact_mod_cast h
    apply lt_of_le_of_lt h'
    rw [← pow_succ]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  exact BitVec.toInt_ofInt_eq_self (by omega) (abs_lt.mp hlt).1.le (abs_lt.mp hlt).2

theorem no_wrap (hw : b+3 ≤ w) (X : ZPair n) (h : ‖scaled b X‖ ≤ 2) :
    decode b (pack w X) = scaled b X := by
  apply congrArg (scaled b)
  apply Prod.ext
  · ext i j
    apply word_exact hw
    have ht := (Complex.abs_re_le_norm _).trans (integer_bound X h i j)
    simpa [gauss, complexInteger] using ht
  · ext i j
    apply word_exact hw
    have ht := (Complex.abs_im_le_norm _).trans (integer_bound X h i j)
    simpa [gauss, complexInteger] using ht

def target (d : ℕ) (x : Block n p) : Mat n := exp (Complex.I • decode d x)

theorem control_error [NeZero n] (hw : precision κ d + 3 ≤ w) (x : Block n p)
    (hh : IsSelfAdjoint (decode d x)) (hm : ‖decode d x‖ ≤ 1) :
    target d x ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
    ‖control κ d w x - target d x‖ ≤ ((2:ℝ)⁻¹ ^ κ)^2 := by
  have hu : target d x ∈ Matrix.unitaryGroup (Fin n) ℂ := (Shears.taylor_control _ hh hm κ).1
  let P := horner κ d (read x) (depth κ) 0
  have ha : ‖scaled (precision κ d) P - target d x‖ ≤ ((2:ℝ)⁻¹ ^ κ)^2 := by
    unfold P
    rw [scaled_horner]
    apply approximation
    rw [norm_smul, Complex.norm_I, one_mul]
    exact hm
  have hb : ‖scaled (precision κ d) P‖ ≤ 2 := by
    have hu' : ‖target d x‖ = 1 := CStarRing.norm_of_mem_unitary hu
    have hk : ((2:ℝ)⁻¹ ^ κ)^2 ≤ 1 :=
      pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    linarith [norm_le_norm_sub_add (scaled (precision κ d) P) (target d x)]
  refine ⟨hu,?_⟩
  change ‖decode (precision κ d) (pack w P) - target d x‖ ≤ _
  rw [no_wrap hw P hb]
  exact ha

end FourierSchur.ShearGatesAccuracy

end
end

-- Twist Fixed Asymptotic
section

/-! # The transverse limits following (F.5)
An explicit endpoint estimate compares the regularized E(x) to the
truncated transports used in the two comparison arguments.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistFixed

open Set Filter Topology FourierSchur.Connection FourierSchur.Infinity
open FourierSchur.TwistData FourierSchur.TwistSignal FourierSchur.TwistFrame
open FourierSchur.TwistFlow FourierSchur.TwistNear FourierSchur.TwistRectangle
open FourierSchur.TwistScale FourierSchur.ConnectionCommute

variable {A : Type*} [CStarAlgebra A] {X Y : Signal A}
  {x u : ℝ} {V : ℝ → A} {D F G H : A} {E : ℝ → A}

theorem cut_error (hx : 0 < x) (h : Flow (Ioo 0 x) (across X Y x) V)
    (he : Tendsto (cut X Y V x) (𝓝[>] 0) (𝓝 D)) (hu : u ∈ Ioc 0 (x/2)) :
    ‖cut X Y V x u - D‖ ≤ (cost X+cost Y)*(u + 2*(u/x)) := by
  obtain ⟨f,hf,lf,ef⟩ := cross_endpoint hx h
  obtain ⟨g,_,lg,eg⟩ := cross_endpoint hx (reflected h)
  have hl : Tendsto (cut X Y V x) (𝓝[>] 0) (𝓝 (g * star f)) := by
    simp only [show cut X Y V x = _ from funext (cut_formula X Y V x)]
    exact lg.mul lf.star
  let P := stripped X.value V u
  let Q := stripped Y.value (fun t => V (x-t)) u
  have hq : Q ∈ unitary A := stripped_unitary Y.value _ (value_skew Y)
    ((reflected h).unit u ⟨hu.1,by linarith [hu.2]⟩)
  rw [tendsto_nhds_unique he hl,cut_formula]
  change ‖Q * star P - g * star f‖ ≤ _
  rw [show Q * star P - g * star f = Q * star (P-f) + (Q-g) * star f by
    rw [star_sub,mul_sub,sub_mul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mem_unitary_mul _ hq,norm_star,
    CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hf)]
  refine (add_le_add (ef u hu) (eg u hu)).trans_eq ?_
  field_simp
  ring

theorem track (hE : ∀ x > (0:ℝ), Transverse X Y x (E x)) (s : ℝ → ℝ)
    (hs : ∀ t ≥ (4:ℝ), a t ≤ s t) :
    ∃ U : ℝ → ℝ → A, (∀ᶠ t in atTop, Flow (Icc (b t) (s t-b t)) (across X Y (s t)) (U t)) ∧
      Near (fun t => cut X Y (U t) (s t) (b t)) (fun t => E (s t)) := by
  have hp (t : ℝ) (ht : 4 ≤ t) : 0 < s t := (TwistEdges.a_pos ht).trans_le (hs t ht)
  have hv (t : ℝ) (ht : 4 ≤ t) := (hE (s t) (hp t ht)).2
  choose! U hU hL using hv
  have hflow : ∀ᶠ t in atTop,
      Flow (Icc (b t) (s t-b t)) (across X Y (s t)) (U t) := by
    filter_upwards [eventually_ge_atTop (4:ℝ)] with t ht
    have hb := (bounds ht).1
    exact (hU t ht).restrict (fun _ hy => ⟨hb.trans_le hy.1,hy.2.trans_lt (sub_lt_self _ hb)⟩)
  refine ⟨U,hflow,?_,?_,?_⟩
  · filter_upwards [eventually_ge_atTop (4:ℝ),hflow] with t ht h
    have hl : b t ≤ s t - b t := by linarith [(bounds ht).2.1,hs t ht]
    exact trim_unit (value_skew X) (value_skew Y)
      (h.seg (left_mem_Icc.mpr hl) (right_mem_Icc.mpr hl)) _
  · exact (eventually_ge_atTop (4:ℝ)).mono fun t ht => (hE _ (hp t ht)).1
  · have h₁ : Tendsto b atTop (𝓝 0) := b_small.mono_right nhdsWithin_le_nhds
    have h₂ : Tendsto (fun t => b t / a t) atTop (𝓝 0) := ba_small.mono_right nhdsWithin_le_nhds
    have h₃ : Tendsto (fun t => (cost X+cost Y)*(b t + 2*(b t / a t))) atTop (𝓝 0) := by
      simpa using (h₁.add (h₂.const_mul 2)).const_mul (cost X+cost Y)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h₃
    filter_upwards [eventually_ge_atTop (4:ℝ)] with t ht
    have hb := (bounds ht).1
    refine (cut_error (hp t ht) (hU t ht) (hL t ht)
      (u:=b t) ⟨hb,by linarith [(bounds ht).2.1,hs t ht]⟩).trans ?_
    apply mul_le_mul_of_nonneg_left _ (add_nonneg (nonneg X) (nonneg Y))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hb.le (TwistEdges.a_pos ht) (hs t ht)) (by norm_num))

theorem small_limit (hE : ∀ x > (0:ℝ), Transverse X Y x (E x)) (hf : Phi X.value Y.value F) :
    Tendsto (fun x => E x - trim X.value Y.value F x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨U,hU,h⟩ := track hE a (fun _ _ => le_rfl)
  have ht := (h.symm.trans (TwistEdges.small hf hU)).small
  have hi : Tendsto (fun t : ℝ => t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  simpa only [Function.comp_def,a,inv_inv] using ht.comp hi

theorem large_limit (hE : ∀ x > (0:ℝ), Transverse X Y x (E x))
    (hf : X.limit F) (hh : Y.limit H) (hg : Phi X.b Y.b G) :
    Tendsto (fun x => E x - star H * trim X.b Y.b G x * F) atTop (𝓝 0) := by
  obtain ⟨U,hU,h⟩ := track hE r (fun _ ht => (bounds ht).2.2.1)
  have ht := (h.symm.trans (TwistFar.far hf hh hg hU)).small
  refine (ht.comp Real.tendsto_sqrt_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht'
  simp only [Function.comp_apply,r,Real.sq_sqrt ht']

end FourierSchur.TwistFixed

end
end

-- Holomorphic Continuation
section

/-!
# Lemma F.4. Holomorphic extension of each connection

Both kinds of regularized transport have the same real-axis orientation:
the outgoing frame times the adjoint of the incoming frame.  On the complex
domain the second factor is the adjoint of the reflected continuation.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicContinuation

open Set Filter Topology
open scoped ComplexConjugate
open FourierSchur.ModeDecomposition FourierSchur.Connection FourierSchur.Infinity
open FourierSchur.HolomorphicGauge FourierSchur.HolomorphicLimit
open FourierSchur.HolomorphicSeries FourierSchur.HolomorphicConnection
open FourierSchur.HolomorphicEndpoint FourierSchur.HolomorphicModes
open FourierSchur.Transport (Ω)

variable {A ι : Type*} [CStarAlgebra A] [Fintype ι] {F G : ℝ → A}
variable {K C M : ℝ} {B H D N : A} {E : ι → A} {n : ι → ℤ}

structure Extends (K M : ℝ) (F : ℝ → A) : Prop where
  continuation : ∃ S : ℂ → A, Bounded K M S ∧ ∀ h ∈ Ioo (-2:ℝ) 2, S h = F h
  unit : ∀ h ∈ Ioo (-2:ℝ) 2, F h ∈ unitary A
  zero : F 0 = 1

theorem Extends.mono (hf : Extends K C F) (h : C ≤ M) : Extends K M F := by
  obtain ⟨S,hs,hf'⟩ := hf.continuation
  exact ⟨⟨S,hs.mono h,hf'⟩,hf.unit,hf.zero⟩

theorem Extends.mul (hf : Extends K C F) (hg : Extends K M G) :
    Extends K (C+M) (fun h => F h * G h) := by
  obtain ⟨S,hs,hf'⟩ := hf.continuation
  obtain ⟨T,ht,hg'⟩ := hg.continuation
  refine ⟨⟨_,hs.mul ht,fun h hh => ?_⟩,fun h hh =>
    (unitary A).mul_mem (hf.unit h hh) (hg.unit h hh),?_⟩
  · rw [hf' h hh,hg' h hh]
  · rw [hf.zero,hg.zero,one_mul]

theorem Extends.adjoint (hf : Extends K C F) : Extends K C (fun h => star (F h)) := by
  obtain ⟨S,hs,hf'⟩ := hf.continuation
  refine ⟨⟨_,hs.reflection,fun h hh => ?_⟩,fun h hh => Unitary.star_mem (hf.unit h hh),?_⟩
  · rw [Complex.conj_ofReal,hf' h hh]
  · rw [hf.zero,star_one]

theorem finish {U V : ℂ → A} {R T : ℝ → ℝ → A} {q : ℝ → ℝ}
    (hu : Bounded K M U) (hv : Bounded K M V) (hq : Tendsto q atTop (𝓝[>] 0))
    (hf : ∀ h ∈ Ioo (-2:ℝ) 2, Tendsto (transport (R h) (T h)) (𝓝[>] 0) (𝓝 (F h)))
    (hr : ∀ h ∈ Ioo (-2:ℝ) 2, Tendsto (fun s => R h (q s)) atTop (𝓝 (U h)))
    (ht : ∀ h ∈ Ioo (-2:ℝ) 2, Tendsto (fun s => T h (q s)) atTop (𝓝 (V h)))
    (hunit : ∀ h ∈ Ioo (-2:ℝ) 2, F h ∈ unitary A) (h0 : F 0 = 1) :
    Extends K (M+M) F := by
  refine ⟨⟨_,hv.mul hu.reflection,fun h hh => ?_⟩,hunit,h0⟩
  rw [Complex.conj_ofReal]
  exact tendsto_nhds_unique ((ht h hh).mul (hr h hh).star) ((hf h hh).comp hq)

variable [Nontrivial A]

theorem full_endpoint {G R U : ℝ → ℂ → A} (hK : 2 ≤ K) (hB : IsSelfAdjoint B) (hb : ‖B‖ ≤ K)
    (hr : Expansion K C B G R) (hu : Radial K G U) :
    ∃ F : ℂ → A, Bounded K (C+8*K+1) F ∧ ∀ h ∈ Ioo (-2:ℝ) 2, (∀ s > 0, U s h ∈ unitary A) →
      Tendsto (fun s => anchor B s h * U s h) atTop (𝓝 (F h)) := by
  obtain ⟨F,hf,ht⟩ := (hr.fast hK hb hu).exists_limit
  refine ⟨F,hf,fun h hh hunit => ?_⟩
  have hz : (h:ℂ) ∈ Ω K := by
    by_cases he : h = 0
    · simpa only [he,Complex.ofReal_zero] using PhaseLog.omega_zero (by linarith : 0 < K)
    left
    rw [Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_im,abs_zero,Complex.ofReal_re]
    exact ⟨abs_lt.mpr hh,abs_pos.mpr he⟩
  have hv : Tendsto (fun s => anchor B s h * R s h * U s h - anchor B s h * U s h)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine ((tendsto_iff_norm_sub_tendsto_zero.mp (hr.vanish h hz))).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    change ‖R s h - 1‖ = _
    rw [← sub_mul, ← mul_sub_one, CStarRing.norm_mul_mem_unitary _ (hunit s hs),
      CStarRing.norm_mem_unitary_mul _ (anchor_unit hB s h)]
  simpa using (ht h hz).sub hv

variable [FiniteDimensional ℂ A]

theorem phi_end (hK : 2 ≤ K) (hH : IsSelfAdjoint H) (hD : IsSelfAdjoint D)
    (hnH : ‖H‖ ≤ K) (hnD : ‖D‖ ≤ K) :
    ∃ S : ℂ → A, Bounded K (2*K+(budget K+8*K+1)) S ∧
      ∀ h ∈ Ioo (-2:ℝ) 2, ∀ V, PhiODE H D h V →
        Tendsto (fun s => stripped (residue h H) V (Real.exp (-s)/2)) atTop (𝓝 (S h)) := by
  have hn : ‖-H‖ ≤ K := by rwa [norm_neg]
  obtain ⟨U,hu,hreal⟩ := HolomorphicRadial.phi_full hK hH hD hnH hnD
  have hb (z : ℂ) (hz : z ∈ Ω K) : ‖(-1/2:ℝ) • Z D z‖ ≤ 2*K := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (Zbound hK hnD hz)
  obtain ⟨R,hr⟩ := HolomorphicFinite.expansion hK (show (1/2:ℝ) ∈ Icc (0:ℝ) (1/2) by norm_num)
    hH.neg hn ((Zdiff D).differentiableOn.const_smul (-1/2:ℝ)) hb
  obtain ⟨T,ht,hlim⟩ := full_endpoint hK hH.neg hn hr hu
  refine ⟨_,(normalize_bound hK hn).mul ht,fun h hh V hv => ?_⟩
  have he := hreal h hh V hv.center hv.unit hv.equation
  refine phi_limit (hlim h hh ?_) he
  intro s hs
  rw [he s hs]
  exact hv.unit _ ⟨by positivity,by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)]⟩

theorem extend_phi (hK : 2 ≤ K) (hH : IsSelfAdjoint H) (hD : IsSelfAdjoint D)
    (hnH : ‖H‖ ≤ K) (hnD : ‖D‖ ≤ K) (hf : Phi H D F) : Extends K (3000*K^2) F := by
  obtain ⟨U,hu,hr⟩ := phi_end hK hH hD hnH hnD
  obtain ⟨W,hw,ht⟩ := phi_end hK hD hH hnD hnH
  have hf' := hf
  choose! V hv hlim using hf'
  apply Extends.mono (finish (R:=fun h => stripped (residue h H) (V h))
    (T:=fun h => stripped (residue h D) (fun t => V h (1-t))) hu hw half_time hlim
    (fun h hh => hr h hh _ (hv h hh)) (fun h hh => ht h hh _ (hv h hh).reflected)
    (fun _ hh => hf.unit hH hD hh) hf.zero)
  unfold budget
  nlinarith

theorem extend_twist (hK : 2 ≤ K) (hE : Resolution E) (hc : (Fintype.card ι:ℝ) ≤ Real.exp K)
    (hH : IsSelfAdjoint H) (hnH : ‖H‖ ≤ K) (hnN : ‖number E n‖ ≤ K) (hnB : ‖mode E n H 0‖ ≤ K)
    (hf : Twist H (number E n) (mode E n H 0) F) : Extends K (3000*K^2) F := by
  have hN : IsSelfAdjoint (number E n) := number_self hE n
  have hB : IsSelfAdjoint (mode E n H 0) := by
    change star _ = _
    rw [← P_mode,P_star hE,hH.star_eq]
  have hn : ‖-H‖ ≤ K := by rwa [norm_neg]
  obtain ⟨U,W,hu,hw,hreal⟩ := HolomorphicRadial.twist_full hK hH hN hnH hnN
  have hb (z : ℂ) (_ : z ∈ Ω K) : ‖Complex.I • number E n‖ ≤ 2*K := by
    rw [norm_smul,Complex.norm_I,one_mul]
    linarith
  obtain ⟨R,hr⟩ := HolomorphicFinite.expansion hK (show (0:ℝ) ∈ Icc (0:ℝ) (1/2) by norm_num)
    hH.neg hn (differentiableOn_const _) hb
  obtain ⟨T,ht⟩ := HolomorphicInfinity.expansion hK hE hc hB (P_mode E n H) hnB hnH
  obtain ⟨X,hx,hxr⟩ := full_endpoint hK hH.neg hn hr hu
  obtain ⟨Y,hy,hyr⟩ := full_endpoint hK hB hnB ht hw
  have hf' := hf
  choose! V hv hlim using hf'
  have hval (h : ℝ) (hh : h ∈ Ioo (-2:ℝ) 2) :=
    hreal h hh (V h) (hv h hh).center (hv h hh).unit (hv h hh).equation
  have hux (h : ℝ) (hh : h ∈ Ioo (-2:ℝ) 2) (s : ℝ) (hs : 0 < s) : U s h ∈ unitary A := by
    rw [(hval h hh s hs).1]
    exact (unitary A).mul_mem (rotation_unitary _ hN _) ((hv h hh).unit _ (Real.exp_pos _))
  have hwy (h : ℝ) (hh : h ∈ Ioo (-2:ℝ) 2) (s : ℝ) (hs : 0 < s) : W s h ∈ unitary A := by
    rw [(hval h hh s hs).2]
    exact (hv h hh).unit _ (Real.exp_pos _)
  apply Extends.mono (finish (R:=fun h => stripped (residue h H) (V h))
    (T:=fun h => framed (residue h (mode E n H 0)) (V h)) hx hy small_time hlim
    (fun h hh => twist_incoming hH (hv h hh) (hxr h hh (hux h hh)) (fun s hs => (hval h hh s hs).1))
    (fun h hh => twist_outgoing (hyr h hh (hwy h hh)) (fun s hs => (hval h hh s hs).2))
    (fun _ hh => hf.unit hH hB hh) hf.zero)
  unfold budget
  nlinarith

end FourierSchur.HolomorphicContinuation

end
end

-- Twist Tree Sites
section

/-! # Lemma 6.3. Site trees on a fixed mixed word space

The support is computed from the ordered leaves. A blank has no site,
and a valid tree uses each nonblank site at most once.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open Finset HilbertConnection MixedConnection TwistSites

inductive Site (S : Type*) where
  | empty
  | leaf (a : S)
  | node (l r : Site S)

variable {S α : Type*}

def Site.leaves : Site S → List S
  | .empty => []
  | .leaf a => [a]
  | .node l r => l.leaves ++ r.leaves

def Site.Valid (t : Site S) := t.leaves.Nodup

variable [DecidableEq S]

def Site.support (t : Site S) : Finset S := t.leaves.toFinset

@[simp] theorem Site.support_node (a b : Site S) :
    (a.node b).support = a.support ∪ b.support := by
  simp [support,leaves]

@[simp] theorem Site.support_empty : (Site.empty : Site S).support = ∅ := rfl

@[simp] theorem Site.valid_node {a b : Site S} :
    (a.node b).Valid ↔ a.Valid ∧ b.Valid ∧ Disjoint a.support b.support := by
  rw [Valid,leaves,List.nodup_append]
  simp only [Valid,support,disjoint_left,List.mem_toFinset]
  grind

def Site.comb : List S → Site S
  | [] => .empty
  | a :: xs => .node (.leaf a) (comb xs)

omit [DecidableEq S] in
@[simp] theorem Site.leaves_comb (l : List S) : (Site.comb l).leaves = l := by
  induction l <;> simp_all [comb,leaves]

variable [Fintype S] [Fintype α] [DecidableEq α] [Nonempty α]
  {I : Finset α} (d : S → Bool) (h : ℝ) (t : Tree I)

def cut (A B : Finset S) : Op (Space S α) :=
  if hab : Disjoint A B then (exists_product d hab h t).choose else 1

theorem cut_product {A B : Finset S} (hab : Disjoint A B) :
    Product d A B h t (cut d h t A B) := by
  rw [cut,dif_pos hab]
  exact (exists_product d hab h t).choose_spec

theorem cut_unique {A B : Finset S} {U : Op (Space S α)} (hab : Disjoint A B)
    (hu : Product d A B h t U) : cut d h t A B = U :=
  product_unique hab (cut_product d h t hab) hu

theorem cut_unitary (A B : Finset S) : cut d h t A B ∈ unitary _ := by
  by_cases hab : Disjoint A B
  · exact product_unitary (cut_product d h t hab)
  · rw [cut,dif_neg hab]
    exact (unitary _).one_mem

def eval : Site S → Op (Space S α)
  | .empty => 1
  | .leaf _ => 1
  | .node l r => eval r * eval l * cut d h t l.support r.support

theorem eval_unitary (a : Site S) : eval d h t a ∈ unitary _ := by
  induction a with
  | empty | leaf => exact (unitary _).one_mem
  | node l r hl hr => exact (unitary _).mul_mem ((unitary _).mul_mem hr hl) (cut_unitary d h t _ _)

theorem eval_empty_left (a : Site S) : eval d h t (.node .empty a) = eval d h t a := by
  have hu := empty_product (.inl rfl) (cut_product d h t (disjoint_empty_left a.support))
  rw [eval,eval,Site.support_empty,hu,mul_one,mul_one]

theorem eval_empty_right (a : Site S) : eval d h t (.node a .empty) = eval d h t a := by
  have hu := empty_product (.inr rfl) (cut_product d h t (disjoint_empty_right a.support))
  rw [eval,eval,Site.support_empty,hu,one_mul,mul_one]

end FourierSchur.TwistTree

end
end

-- Two Groups Nested
section

/-!
# Total invariance and nested bisections

A simultaneous rotation in either child alphabet commutes with the
signed number and the coupling. The convergence argument uses the
zeroth Fourier mode obtained by averaging two opposite phases.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open HilbertConnection MixedConnection TwistSites SiteConnection ModeDecomposition
open Connection ConnectionCommute TwistData TwistCommute TwistSignal Finset Filter Topology

theorem wave_invariant {R : Type*} [CStarAlgebra R] {X : Signal R} {U D : R}
    (hx : X.limit U) (hw : ∀ x, Commute (X.wave x) D) : Commute U D := by
  have hZ := halve (hw 0) (hw (0 + Real.pi)) (average X 0)
  obtain ⟨hb,hp,_,V,h0,hd,ht⟩ := hx
  have hs (t : ℝ) (_ : t ∈ Set.Ioi (0:ℝ)) := twist_skew X.b X.p X.q hb hp t
  have hc (t : ℝ) (_ : t ∈ Set.Ioi (0:ℝ)) : Commute (X.coeff t) D :=
    (hw t).smul_left _
  have hi : (1:ℝ) ∈ Set.Ioi 0 := by norm_num
  have hV := ConnectionCommute.flow isOpen_Ioi isPreconnected_Ioi hs hd hi h0 hc
  apply limit_closed ht
  filter_upwards [self_mem_nhdsWithin] with t hmem
  have hu := propagator_unitary isOpen_Ioi isPreconnected_Ioi hs hd hi h0 t hmem
  have hx' := hw 0
  rw [wave_zero] at hx'
  exact ((hZ.smul_left (Real.log t)).exp_left.mul_left (hV _ (inv_pos.mpr (show 0 < t from hmem)))).mul_left
    (commute_inverse ((hx'.smul_left (-Real.log t)).exp_left.mul_left (hV t hmem))
      (stripped_unitary _ _ (value_skew X) hu))

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {d : S → Bool} {A B A' B' : Finset S} {I J I' J' : Finset α} {h h' : ℝ}
  {U V : Op (Space S α)}

theorem C_pole_number (hab : Disjoint A B) (hu : C d A B I J h U)
    (hp : Commute (pole d A B I h) V) (hn : Commute (numberOp d B J) V) :
    Commute U V := by
  obtain ⟨X,hx⟩ := models_exist d hab I J h
  apply wave_invariant (X:=X) (hx.limit_iff.mpr hu)
  intro x
  rw [hx.rotated,turn,ModeDecomposition.rotation,ModeDecomposition.rotation]
  exact (((hn.smul_left _).exp_left).mul_left hp).mul_left ((hn.smul_left _).exp_left)

theorem C_block_far (hab : Disjoint A B) (hu : C d A B I J h U)
    (ha : Disjoint (A ∪ B) A') (i j : α) :
    Commute U (block d A' i j) := by
  rw [disjoint_union_left] at ha
  exact C_invariant hab hu fun a _ b _ =>
    (block_commute d ha.1 a b i j).mul_left (block_commute d ha.2 b a i j)

theorem C_block (hab : Disjoint A B) (hu : C d A B I J h U)
    (hs : A ∪ B ⊆ A') (hc : I' ⊆ left I J ∨ I' ⊆ right I J)
    {i j : α} (hi : i ∈ I') (hj : j ∈ I') :
    Commute U (block d A' i j) := by
  have hm : (i ∈ I ↔ j ∈ I) ∧ (i ∈ J ↔ j ∈ J) := by
    rcases hc with ht|ht
    · obtain ⟨hu,hv⟩ := mem_filter.mp (ht hi)
      obtain ⟨hw,hx⟩ := mem_filter.mp (ht hj)
      exact ⟨iff_of_true hu hw,iff_of_false hv hx⟩
    · obtain ⟨hu,hv⟩ := mem_filter.mp (ht hi)
      obtain ⟨hw,hx⟩ := mem_filter.mp (ht hj)
      exact ⟨iff_of_true hu hw,iff_of_true hv hx⟩
  have he : block d A' i j = block d A i j + block d B i j + block d (A' \ (A ∪ B)) i j := by
    unfold block
    rw [← sum_union hab,← sum_union Finset.disjoint_sdiff,union_sdiff_of_subset hs]
  rw [he]
  refine Commute.add_right ?_ (C_block_far hab hu Finset.disjoint_sdiff i j)
  apply C_pole_number hab hu
  · unfold pole residue coupling
    refine Commute.smul_left (Commute.smul_left ?_ _) _
    exact matrix_invariant (block_law d A) (block_law d B) (block_commute d hab)
      I i j hm.1
  · refine Commute.add_right ?_ ?_
    · exact Commute.sum_left _ _ _ fun a _ => block_commute d hab.symm a a i j
    · apply sub_eq_zero.mp
      change Collective.bracket (SiteConnection.count (block d B) J) (block d B i j) = 0
      rw [number_bracket (block_law d B)]
      simp [charge,hm.2]

theorem cc_nested (hab : Disjoint A B) (hab' : Disjoint A' B')
    (hu : C d A B I J h U) (hv : C d A' B' I' J' h' V)
    (hs : A ∪ B ⊆ A' ∨ A ∪ B ⊆ B') (hi : I' ⊆ left I J ∨ I' ⊆ right I J) :
    Commute U V := by
  refine Commute.symm (C_invariant hab' hv fun i hm j hn => Commute.symm ?_)
  rcases hs with hs|hs
  · exact (C_block hab hu hs hi hm hn).mul_right
      (C_block_far hab hu (hab'.mono_left hs) j i)
  · exact (C_block_far hab hu (hab'.symm.mono_left hs) i j).mul_right
      (C_block hab hu hs hi hn hm)

end FourierSchur.TwistTree

end
end

-- Two Groups Cup
section

/-!
# The invariant defining and dual pair

The nonzero matrix of the pole on the matched pair has every entry
equal to ih. We keep the absolute Gamma ratios here, so they cancel
literally at the next alphabet division.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsCup
open Finset TwistSites HilbertConnection MixedConnection
open FourierSchur.Connection TwoGroupsFrameSites TwoGroups TwoGroupsFactor
open TwoGroupsAsymptotic TwoGroupsAbel TwoGroupsExchange Complex

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {o : S → Bool} {A D : Finset S} {X : α → α → Space S α}
  {K J : Finset α} {h : ℝ} {W : Op (Space S α)}

def cup (X : α → α → Space S α) (K : Finset α) := ∑ j ∈ K, X j j

def amp (h : ℝ) (p m : ℕ) (c : ℝ) :=
  gamma (p*h) / gamma (m*h) * Complex.exp ((Real.pi:ℂ)*h/2*c)

def piece (K J : Finset α) (h : ℝ) (i : α) : ℂ :=
  if i ∈ J then amp h K.card (right K J).card (left K J).card
  else amp h K.card (left K J).card (-(right K J).card : ℝ)

theorem nat_filter {β : Type*} (p : β → Prop) [DecidablePred p] (K : Finset β) :
    (K.filter p).card = ∑ j ∈ K, if p j then 1 else 0 := by
  rw [Finset.sum_boole,Nat.cast_id]

omit [Fintype α] in
theorem count_piece (K J : Finset α) (i : K) :
    mult (fun l : K => freq true J l.val) i =
      if i.val ∈ J then (right K J).card else (left K J).card := by
  unfold mult
  rw [nat_filter]
  rw [← Finset.sum_subtype K (p:=fun l => l ∈ K) (fun _ => Iff.rfl)
    (fun l => if freq true J l = freq true J i.val then (1:ℕ) else 0)]
  by_cases hi : i.val ∈ J
  · rw [if_pos hi,right,nat_filter]
    refine sum_congr rfl fun l _ => ?_
    by_cases hl : l ∈ J <;> simp [freq,hl,hi]
  · rw [if_neg hi,left,nat_filter]
    refine sum_congr rfl fun l _ => ?_
    by_cases hl : l ∈ J <;> simp [freq,hl,hi]

omit [Fintype α] in
theorem balance_piece (K J : Finset α) (i : K) :
    balance (fun l : K => freq true J l.val) i =
      if i.val ∈ J then ((left K J).card:ℝ) else -((right K J).card:ℝ) := by
  unfold balance
  rw [← Finset.sum_subtype K (p:=fun l => l ∈ K) (fun _ => Iff.rfl)
    (fun l => ((freq true J i.val - freq true J l : ℤ):ℝ))]
  by_cases hi : i.val ∈ J
  · rw [if_pos hi,left,← sum_boole]
    refine sum_congr rfl fun l _ => ?_
    by_cases hl : l ∈ J <;> simp [freq,hl,hi]
  · rw [if_neg hi,right,← sum_boole,← Finset.sum_neg_distrib]
    refine sum_congr rfl fun l _ => ?_
    by_cases hl : l ∈ J <;> simp [freq,hl,hi]

omit [Fintype α] in
theorem coefficient_piece (K J : Finset α) (h : ℝ) (i : K) :
    coefficient (fun l : K => freq true J l.val) h i = piece K J h i.val := by
  rw [coefficient,count_piece,balance_piece,Fintype.card_coe]
  by_cases hi : i.val ∈ J <;> simp [hi,piece,amp]

theorem outside (hx : Frame o A D false true X) (had : Disjoint A D)
    (hc : C o A D K J h W) {j : α} (hj : j ∉ K) : W (X j j) = X j j := by
  apply fixed (v:=0) had hc (hx.number J j j)
  simp [pole,residue,hx.contract,hj]

theorem act (hx : Frame o A D false true X) (had : Disjoint A D)
    (hc : C o A D K J h W) : W (cup X K) =
      amp h K.card (left K J).card (-(right K J).card : ℝ) • cup X (left K J) +
      amp h K.card (right K J).card (left K J).card • cup X (right K J) := by
  have hd : Adjacent (fun j : K => freq true J j.val) := by
    intro i j
    simp only [freq,↓reduceIte]
    split_ifs <;> norm_num
  have hh (j : K) : pole o A D K h (X j j) =
      (I*(0:ℝ)) • X j j + (I*h) • (∑ i : K, X i i) := by
    rw [pole,residue,_root_.smul_apply,_root_.smul_apply,hx.contract,if_pos j.property,
      ← Finset.sum_subtype K (p:=fun l => l ∈ K) (fun _ => Iff.rfl) (fun l => X l l),
      ofReal_zero,mul_zero,zero_smul,zero_add,smul_neg,smul_neg,neg_smul,neg_neg,
      ← Complex.coe_smul,smul_smul]
  have ht := TwoGroupsTurn.split (u:=h) (v:=0) (X:=fun i : K => X i i)
    had hc hd (fun i => hx.number J i i) hh
  simp only [coefficient_piece] at ht
  rw [← Finset.sum_subtype K (p:=fun l => l ∈ K) (fun _ => Iff.rfl) (fun l => X l l),
    ← Finset.sum_subtype K (p:=fun l => l ∈ K) (fun _ => Iff.rfl)
      (fun l => piece K J h l • X l l)] at ht
  rw [cup,ht,cup,cup,left,right,Finset.smul_sum,Finset.smul_sum,
    Finset.sum_filter,Finset.sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ J <;> simp [piece,hi,left,right]

end FourierSchur.TwoGroupsCup

end
end

-- Two Groups Sibling
section

/-! # Complete alphabet descent at same-kind sibling sites -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsSibling
open Finset TwistSites HilbertConnection MixedConnection TwistTree
open TwoGroupsFrameSites TwoGroupsExchange

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [LinearOrder α]
  {o : S → Bool} {A D : Finset S} {b : Bool} {X : α → α → Space S α}
  {K J : Finset α} {h : ℝ} {W : Op (Space S α)}

def Ordered {I : Finset α} : TwistTree.Tree I → Prop
  | .leaf _ => True
  | .branch J l r => (∀ i ∈ left I J, ∀ j ∈ right I J, i < j) ∧ Ordered l ∧ Ordered r

theorem outside (hx : Frame o A D b b X) (had : Disjoint A D) {t : TwistTree.Tree K}
    (hw : Product o A D h t W) {i j : α} (hn : ¬(i ∈ K ∧ j ∈ K)) :
    W (X i j) = X i j := by
  induction t generalizing W with
  | leaf =>
    rw [Product] at hw
    rw [hw]
    rfl
  | @branch K J l r hl hr =>
    rw [Product] at hw
    obtain ⟨R,L,Z,hR,hL,hZ,rfl⟩ := hw
    rw [mul_apply_eq_comp,mul_apply_eq_comp,off hx had hZ hn]
    rw [hl hL (fun h' => hn ⟨(mem_filter.mp h'.1).1,(mem_filter.mp h'.2).1⟩)]
    exact hr hR (fun h' => hn ⟨(mem_filter.mp h'.1).1,(mem_filter.mp h'.2).1⟩)

theorem diagonal (hx : Frame o A D b b X) (had : Disjoint A D) {t : TwistTree.Tree K}
    (hw : Product o A D h t W) (i : α) : W (X i i) = X i i := by
  induction t generalizing W with
  | leaf =>
    rw [Product] at hw
    rw [hw]
    rfl
  | branch J l r hl hr =>
    rw [Product] at hw
    obtain ⟨R,L,Z,hR,hL,hZ,rfl⟩ := hw
    rw [mul_apply_eq_comp,mul_apply_eq_comp,equal hx had hZ i,hl hL,hr hR]

theorem same (hx : Frame o A D b b X) (had : Disjoint A D) (hc : C o A D K J h W)
    {i j : α} (hi : i ∈ K) (hj : j ∈ K) (he : i ∈ J ↔ j ∈ J) :
    W (X i j + X j i) = X i j + X j i := by
  have hm : ∀ c e, pair b J i j c = pair b J i j e := by
    intro c e
    simp [pair,freq,he]
  rw [pair_action hx had hc hi hj,coefficient_constant _ _ hm,coefficient_constant _ _ hm,
    one_smul,one_smul]

theorem spectrum (hx : Frame o A D b b X) (had : Disjoint A D)
    {t : TwistTree.Tree K} (hw : Product o A D h t W) (ht : Ordered t)
    {i j : α} (hi : i ∈ K) (hj : j ∈ K) (hij : if b then j < i else i < j) :
    W (X i j + X j i) =
      factor h • (X i j + (Real.exp (-Real.pi*h) : ℂ) • X j i) := by
  induction t generalizing W with
  | leaf hk =>
    have he := card_le_one.mp hk i hi j hj
    subst j
    simp at hij
  | @branch K J l r hl hr =>
    rw [Product] at hw
    rw [Ordered] at ht
    obtain ⟨R,L,Z,hR,hL,hZ,rfl⟩ := hw
    rw [mul_apply_eq_comp,mul_apply_eq_comp]
    by_cases he : i ∈ J ↔ j ∈ J
    · rw [same hx had hZ hi hj he]
      by_cases hi' : i ∈ J
      · have hn : i ∉ left K J := fun hh => (mem_filter.mp hh).2 hi'
        rw [map_add,outside hx had hL (fun e => hn e.1),outside hx had hL (fun e => hn e.2)]
        exact hr hR ht.2.2 (mem_filter.mpr ⟨hi,hi'⟩) (mem_filter.mpr ⟨hj,he.mp hi'⟩)
      · have hn : i ∉ right K J := fun hh => hi' (mem_filter.mp hh).2
        rw [hl hL ht.2.1 (mem_filter.mpr ⟨hi,hi'⟩) (mem_filter.mpr ⟨hj,mt he.mpr hi'⟩)]
        rw [map_smul,map_add,map_smul,outside hx had hR (fun e => hn e.1),
          outside hx had hR (fun e => hn e.2)]
    · have hl' : ¬ (i ∈ left K J ∧ j ∈ left K J) :=
        fun e => he (iff_of_false (mem_filter.mp e.1).2 (mem_filter.mp e.2).2)
      have hr' : ¬ (i ∈ right K J ∧ j ∈ right K J) :=
        fun e => he (iff_of_true (mem_filter.mp e.1).2 (mem_filter.mp e.2).2)
      have hd : pair b J i j false = pair b J i j true + 1 := by
        by_cases hi' : i ∈ J
        · have hj' : j ∉ J := fun h => he (iff_of_true hi' h)
          have hjl := ht.1 j (mem_filter.mpr ⟨hj,hj'⟩) i (mem_filter.mpr ⟨hi,hi'⟩)
          cases b
          · exact False.elim ((not_lt_of_gt hjl) (by simpa using hij))
          · simp [pair,freq,hi',hj']
        · have hj' : j ∈ J := by by_contra hn; exact he (iff_of_false hi' hn)
          have hil := ht.1 i (mem_filter.mpr ⟨hi,hi'⟩) j (mem_filter.mpr ⟨hj,hj'⟩)
          cases b
          · simp [pair,freq,hi',hj']
          · exact False.elim ((not_lt_of_gt hil) (by simpa using hij))
      obtain ⟨h1,h2⟩ := two_levels hd h
      rw [pair_action hx had hZ hi hj,h1,h2]
      simp only [map_add,map_smul,outside hx had hL hl',outside hx had hL (mt And.symm hl'),
        outside hx had hR hr',outside hx had hR (mt And.symm hr'),smul_add,smul_smul]

end FourierSchur.TwoGroupsSibling

end
end

-- C Two Flow
section

/-! # A fixed causal Boolean circuit for Algorithm C.1 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoFlow
open BitCircuit RoutingCircuit COneFlow CTwoBase
open CTwoRound (Kernel M cost)
variable {m w L : ℕ} {ι X I : Type} [Fintype ι] [DecidableEq ι] [Encoding I]

abbrev Base (m : ℕ) (ι : Type) (w : ℕ) := Data m ι w × (Fin (m+1) → M ι w)

def step (r w L : ℕ) := cost r w 0 + cost r w L + 3*(r*(r*(2*w+4))) + 2
def init (m r w s : ℕ) := s + (2+m*(cost r w 0+2) + 2)

theorem word_width (ι : Type) [Fintype ι] (w : ℕ) :
    width (M ι w) = Fintype.card ι * (Fintype.card ι * (2*w+4)) := by
  simp only [M, width_function]
  rfl

theorem base_width (m : ℕ) (ι : Type) [Fintype ι] (w : ℕ) :
    width (Base m ι w) = (6*m+1)*(Fintype.card ι * (Fintype.card ι * (2*w+4))) := by
  have hw : width (CTwoRound.W w) = 2*w+4 := rfl
  simp only [Base,Data,width_function,Fintype.card_fin,width_product,hw]
  ring

variable (K : Kernel ι w)

def right (T : Data m ι w) : Fin (m+1) → M ι w :=
  RoutingNetwork.take (m+1) (CTwoBase.run K T (fun _ => false) true)

theorem right_independent (T : Data m ι w) (p : Fin m → Bool) (j : ℕ) :
    CTwoBase.run K T p true j = CTwoBase.run K T (fun _ => false) true j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [CTwoBase.run,ih,CTwoBase.select,if_true]

theorem right_cost (m : ℕ) :
    From (fun T : Data m ι w => T) (right K) (2+m*(cost (Fintype.card ι) w 0+2)) := by
  let f := fun T : Data m ι w => CTwoBase.run K T (fun _ => false) true
  have h₀ : From (fun T => T) (fun T => f T 0) 2 :=
    ⟨_, HasCost.const _ (CTwoBase.zero ι w), fun _ => rfl⟩
  refine PrefixCircuit.scan f h₀ (t:=cost (Fintype.card ι) w 0+2) ?_
  intro k hk
  let u := fun T : Data m ι w => (T,f T k)
  have hu := From.self u
  by_cases h : k+1 < m
  · let i := pos true (⟨k+1,h⟩ : Fin m)
    let j := pos true (⟨k,hk⟩ : Fin m)
    have ha := hu.fst.get i
    have hb := hu.fst.get j
    have hs := (hb.fst.pair (hu.snd.pair
      (ha.snd.snd.snd.snd.pair hb.snd.snd.snd.fst))).map K.product_cost
    simp only [f,CTwoBase.run,dif_pos h]
    exact hs.weaken (by omega)
  · refine From.weaken (s:=2) ?_ (by omega)
    refine ⟨_,HasCost.const _ (CTwoBase.zero ι w),fun T => ?_⟩
    simp only [f,CTwoBase.run,dif_neg h]

def setup (T : Data m ι w) : Base m ι w := (T,right K T)

def memory (T : Data m ι w) (p : Fin m → Bool) (i : ℕ) := CTwoBase.run K T p false i

variable (D : X → Data m ι w)

theorem start {input : X → I} {s : ℕ} (hD : From input D s) :
    From (fun z : X × (Fin m → Bool) => input z.1)
      (fun z => (setup K (D z.1),memory K (D z.1) z.2 0)) (init m (Fintype.card ι) w s) := by
  let f := fun z : X × (Fin m → Bool) => D z.1
  have h := ((From.self f).pair ((right_cost K m).restrict f)).pair
    (show From f (fun _ => CTwoBase.zero ι w) 2 from ⟨_,HasCost.const _ _,fun _ => rfl⟩)
  exact ((hD.restrict (fun z : X × (Fin m → Bool) => z.1)).trans h).weaken (by unfold init; omega)

theorem read (L : ℕ) (a b : ι) (i : Fin m) :
    From (fun z : X × (Fin m → Bool) => (setup K (D z.1),memory K (D z.1) z.2 i.val))
      (fun z => guess K (D z.1) z.2 L a b i) (step (Fintype.card ι) w L) := by
  let f := fun z : X × (Fin m → Bool) => (setup K (D z.1),memory K (D z.1) z.2 i.val)
  have h := From.self f
  have hR := h.fst.snd.get (pos true i).castSucc
  have hs := ((h.fst.fst.get i).fst.pair (h.snd.pair hR)).map (K.finish_cost L a b)
  have he (z : X × (Fin m → Bool)) :
      corr K (D z.1) z.2 true i = (f z).1.2 (pos true i).castSucc :=
    right_independent K (D z.1) z.2 _
  simp only [guess,he]
  exact hs.weaken (by unfold step; omega)

theorem next (L : ℕ) (i : Fin m) :
    From (fun z : X × (Fin m → Bool) =>
      (setup K (D z.1),memory K (D z.1) z.2 i.val,z.2 i))
      (fun z => memory K (D z.1) z.2 (i.val+1)) (step (Fintype.card ι) w L) := by
  let f := fun z : X × (Fin m → Bool) =>
    (setup K (D z.1),memory K (D z.1) z.2 i.val,z.2 i)
  have h := From.self f
  by_cases hi : i.val+1 < m
  · let j : Fin m := ⟨i.val+1,hi⟩
    have hd := h.fst.fst.get i
    have hb := h.fst.fst.get j
    have hp := h.snd.snd.select hd.snd.snd.fst hd.snd.fst
    have hs := (hp.pair (h.snd.fst.pair
      (hb.snd.snd.snd.fst.pair hd.snd.snd.snd.snd))).map K.product_cost
    have he (z : X × (Fin m → Bool)) :
        diag (D z.1) i (some (z.2 i)) =
        if z.2 i then (D z.1 i).2.2.1 else (D z.1 i).2.1 := by
      cases e : z.2 i <;> rfl
    simp only [memory, CTwoBase.run,dif_pos hi,pos, CTwoBase.select, Bool.false_eq_true,
      if_false,Fin.eta,he]
    exact hs.weaken (by rw [word_width]; unfold step; omega)
  · refine From.weaken (s:=2) ?_ (by unfold step; omega)
    refine ⟨_,HasCost.const _ (CTwoBase.zero ι w),fun z => ?_⟩
    simp only [memory,CTwoBase.run,dif_neg hi]

def plan (L : ℕ) (a b : ι) {input : X → I} {s : ℕ} (hD : From input D s) :
    Plan input (fun x p => guess K (D x) p L a b) (init m (Fintype.card ι) w s)
      (step (Fintype.card ι) w L) (Base m ι w) (M ι w) where
  base x := setup K (D x)
  state x := memory K (D x)
  init := start K D hD
  current := read K D L a b
  next := next K D L

end FourierSchur.CTwoFlow

end
end

-- C Two Row
section

/-! # Row equations of an interval inverse in Algorithm C.1 -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CTwoRow
open CTwoBase CTwoStability CTwoSystem Finset
open CTwoRound (decode)
variable {m w : ℕ} {ι : Type} [Fintype ι]
variable (T : Data m ι w) (p : Fin m → Bool) (U J : Finset (Fin m))

def link (d : Bool) (i : Fin m) (X : Fin m → Block ι) : Block ι :=
  if h : 0 < (pos d i).val then decode (side T d i) * X (prev d i h) else 0

theorem link_adj (d : Bool) {i j : Fin m} (h : (pos d j).val+1 = (pos d i).val)
    (X : Fin m → Block ι) : link T d i X = decode (side T d i) * X j := by
  have hp : 0 < (pos d i).val := by omega
  have he : prev d i hp = j := pos_inj d (Fin.ext
    (Nat.add_right_cancel ((prev_eq d i hp).trans h.symm)))
  rw [link,dif_pos hp,he]

theorem link_sum (d : Bool) (i : Fin m) (X : Fin m → Block ι) :
    (∑ j : Fin m, (if (pos d j).val + 1 = (pos d i).val then decode (side T d i) else 0)
       * X j) = link T d i X := by
  by_cases h : 0 < (pos d i).val
  · rw [Finset.sum_eq_single (prev d i h)]
    · rw [if_pos (prev_eq d i h),link,dif_pos h]
    · intro j _ hj
      have hn : (pos d j).val + 1 ≠ (pos d i).val := fun e =>
        hj (pos_inj d (Fin.ext (Nat.add_right_cancel (e.trans (prev_eq d i h).symm))))
      rw [if_neg hn,Matrix.zero_mul]
    · simp
  · rw [link,dif_neg h]
    apply sum_eq_zero
    intro j _
    rw [if_neg (by omega : (pos d j).val + 1 ≠ (pos d i).val),Matrix.zero_mul]

def pert (E : Fin m → Block ι) (i j : Fin m) : Block ι :=
  entry (band T) p U i j + if i = j then E i else 0

omit [Fintype ι] in
theorem decomposition (E : Fin m → Block ι) (i j : Fin m) :
    pert T p U E i j =
    (if i = j then CTwoSystem.diagonal (band T) p U i + E i else 0) +
    (if (pos false j).val+1 = (pos false i).val then decode (side T false i) else 0) +
    (if (pos true j).val+1 = (pos true i).val then decode (side T true i) else 0) := by
  simp only [show ((pos true j).val+1 = (pos true i).val) ↔ i.val+1 = j.val from rev_rel false j i]
  simp only [pert,entry,pos,Bool.false_eq_true,if_false]
  split_ifs <;> first | omega | simp [band]

theorem row (E : Fin m → Block ι) (i : Fin m) (X : Fin m → Block ι) :
    ∑ j, pert T p U E i j * X j =
      (CTwoSystem.diagonal (band T) p U i + E i) * X i + link T false i X + link T true i X := by
  simp only [decomposition, Matrix.add_mul, Finset.sum_add_distrib, link_sum]
  simp [ite_mul,Matrix.add_mul]

variable [DecidableEq ι]
variable (E : Fin m → Block ι)

def column (i : J) (k : Fin m) : Block ι :=
  if h : k ∈ J then Matrix.of fun a b =>
    (perturbed (band T) p U J E)⁻¹ ((⟨k,h⟩ : J),a) (i,b) else 0

theorem column_mem (i j : J) (a b : ι) :
    column T p U J E i j.val a b = (perturbed (band T) p U J E)⁻¹ (j,a) (i,b) := by
  rw [column,dif_pos j.property]
  rfl

theorem column_out (i : J) (k : Fin m) (hk : k ∉ J) : column T p U J E i k = 0 := by
  rw [column,dif_neg hk]

omit [Fintype ι] [DecidableEq ι] in
theorem pert_entry (i j : J) (a b : ι) :
    pert T p U E i.val j.val a b = perturbed (band T) p U J E (i,a) (j,b) := by
  simp only [pert,perturbed,full,adjust,Matrix.add_apply,Matrix.of_apply,Subtype.val_inj]
  by_cases h : i = j <;> simp [h]

theorem column_equation (hu : IsUnit (perturbed (band T) p U J E).det) (i : J)
    (j : Fin m) (hj : j ∈ J) :
    let X := column T p U J E i
    (CTwoSystem.diagonal (band T) p U j + E j) * X j + link T false j X + link T true j X =
      if j = i.val then 1 else 0 := by
  let H := perturbed (band T) p U J E
  let X := column T p U J E i
  let y : J := ⟨j,hj⟩
  have h : ∑ k : J, pert T p U E j k.val * X k.val =
      if j = i.val then 1 else 0 := by
    ext a b
    have he := congrArg (fun M : Matrix (J × ι) (J × ι) ℝ => M (y,a) (i,b))
      (Matrix.mul_nonsing_inv H hu)
    change (H*H⁻¹) (y,a) (i,b) = (1 : Matrix (J × ι) (J × ι) ℝ) (y,a) (i,b) at he
    rw [Matrix.mul_apply,Fintype.sum_prod_type] at he
    rw [Matrix.sum_apply]
    refine Eq.trans (b:=∑ k : J, ∑ c, H (y,a) (k,c) * H⁻¹ (k,c) (i,b)) ?_ ?_
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      exact congrArg₂ (· * ·) (pert_entry T p U J E y k a c) (column_mem T p U J E i k c b)
    · rw [he]
      have hy : y = i ↔ j = i.val := Subtype.ext_iff
      by_cases hji : j = i.val <;> simp [Matrix.one_apply,Prod.ext_iff,hy,hji]
  rw [← Finset.sum_subtype J (p:=fun k => k ∈ J) (fun _ => Iff.rfl)
    (fun k => pert T p U E j k * X k)] at h
  rw [Finset.sum_subset (Finset.subset_univ J) (fun k _ hk => by
    rw [show X k = 0 from column_out T p U J E i k hk, Matrix.mul_zero]),row] at h
  exact h

end FourierSchur.CTwoRow

end
end

-- C Two Round Words
section

/-! # C.2. Exact formation of every numerator and denominator on bounded words -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.CTwoRoundWords
open BitCircuit CTwoRound CTwoRoundMatrix
open CTwoDet (Words)
open ElementaryBits (abs_word exact_cast)

variable {I : Type} [Fintype I] {w r s : ℕ}

abbrev bits (I : Type) [Fintype I] (w : ℕ) := determinantBits (Fintype.card I) w
abbrev size (I : Type) [Fintype I] (w : ℕ) := full (Fintype.card I) w
abbrev Inv (I : Type) [Fintype I] (w : ℕ) := Words I (bits I w) × BitVec (bits I w)
abbrev State (I : Type) [Fintype I] (w : ℕ) := Data I w × Inv I w

def scale (v : ℕ) (c : ℤ) (d : BitVec s) := BitVec.ofInt v (d.toInt*c)

def term (i j : I) (k : I × I) (z : State I w) : ℤ :=
  (z.1.2.2.1 i k.2).toInt * (z.2.1 k.2 k.1).toInt * (z.1.2.2.2 k.1 j).toInt

def num (i j : I) (z : State I w) : BitVec (size I w) :=
  BitVec.ofInt _ (∑ k, term i j k z)

def ratio (i j : I) (z : State I w) : ElementaryRatio.Pair (size I w) :=
  (num i j z,scale _ (2^w) z.2.2)

def half (i j : I) (z : Inv I w) : ElementaryRatio.Pair (size I w) :=
  (scale _ (2^w) (z.1 i j),scale _ 2 z.2)

theorem det_pos (r w : ℕ) : 1 ≤ determinantBits r w := by unfold determinantBits; omega

theorem size_pos (r w : ℕ) : 1 ≤ full r w := by unfold full; omega

theorem scale_exact (x : BitVec (determinantBits r w)) {c : ℤ} (hc : |c| ≤ 2^(w+1)) :
    (scale (full r w) c x).toInt = x.toInt*c := by
  apply exact_cast (size_pos r w)
  rw [abs_mul]
  refine (mul_le_mul (abs_word x) hc (abs_nonneg _) (by positivity)).trans_lt ?_
  rw [← pow_add]
  exact pow_lt_pow_right₀ (by norm_num) (by unfold full; omega)

theorem scale_pow (x : BitVec (determinantBits r w)) :
    (scale (full r w) (2^w) x).toInt = x.toInt * (2:ℤ)^w := by
  apply scale_exact
  rw [abs_of_pos (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem scale_two (x : BitVec (determinantBits r w)) :
    (scale (full r w) 2 x).toInt = x.toInt*2 := by
  apply scale_exact
  rw [abs_of_pos (by norm_num : (0:ℤ) < 2)]
  exact (show (2:ℤ) ≤ 2^1 by norm_num).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))

theorem term_bound (i j : I) (k : I × I) (z : State I w) :
    |term i j k z| ≤ (2:ℤ)^(2*(2*w+4)+bits I w) := by
  unfold term
  rw [abs_mul,abs_mul]
  apply le_trans (mul_le_mul (mul_le_mul (abs_word _) (abs_word _) (abs_nonneg _)
    (by positivity)) (abs_word _) (abs_nonneg _) (by positivity))
  rw [← pow_add,← pow_add,
    show 2*w+4+bits I w+(2*w+4) = 2*(2*w+4)+bits I w by omega]

theorem num_exact (i j : I) (z : State I w) :
    (num i j z).toInt = ∑ k, term i j k z := by
  apply exact_cast (size_pos _ _)
  let r := Fintype.card I
  let e := 2*(2*w+4)+bits I w
  have h₁ : (r:ℤ) ≤ 2^r := by exact_mod_cast (Nat.lt_two_pow_self (n:=r)).le
  calc
    _ ≤ ∑ k, |term i j k z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : I × I, (2:ℤ)^e := Finset.sum_le_sum fun k _ => term_bound _ _ k _
    _ = (r:ℤ)*r * 2^e := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]
    _ ≤ ((2:ℤ)^r * 2^r) * 2^e := by gcongr
    _ < _ := by
      rw [← pow_add,← pow_add]
      exact pow_lt_pow_right₀ (by norm_num) (by unfold e bits full r; omega)

theorem ratio_nonzero (i j : I) (z : State I w) (hd : z.2.2.toInt ≠ 0) :
    (ratio i j z).2.toInt ≠ 0 := by
  simp only [ratio,scale_pow]
  exact mul_ne_zero hd (by positivity)

theorem half_nonzero (i j : I) (z : Inv I w) (hd : z.2.toInt ≠ 0) :
    (half i j z).2.toInt ≠ 0 := by
  simp only [half,scale_two]
  exact mul_ne_zero hd (by norm_num)

theorem ratio_value (i j : I) (z : State I w) (hd : z.2.2.toInt ≠ 0) :
    ((ratio i j z).1.toInt:ℝ)/(ratio i j z).2.toInt =
      (decode z.1.2.2.1 * (((2:ℝ)^w/z.2.2.toInt) • realWords z.2.1) * decode z.1.2.2.2) i j := by
  have hd' : (z.2.2.toInt:ℝ) ≠ 0 := by exact_mod_cast hd
  simp only [ratio,num_exact,scale_pow,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,
    decode,ElementaryFixed.val,realWords,Matrix.of_apply,Int.cast_mul,Int.cast_sum,
    Int.cast_pow,Int.cast_ofNat]
  rw [Fintype.sum_prod_type,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_div,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  simp only [term,Int.cast_mul]
  field_simp

theorem half_value (i j : I) (z : Inv I w) :
    ((half i j z).1.toInt:ℝ)/(half i j z).2.toInt =
      (((2:ℝ)^w/z.2.toInt) • realWords z.1) i j / 2 := by
  simp only [half,scale_pow,scale_two,Matrix.smul_apply,smul_eq_mul,realWords,Matrix.of_apply,
    Int.cast_mul,Int.cast_pow,Int.cast_ofNat,div_eq_mul_inv,mul_inv_rev]
  ring

theorem scale_cost (v : ℕ) (c : ℤ) (hs : 1 ≤ s) :
    HasCost (fun d : BitVec s => scale v c d) (mulCost v) := by
  have h := (HasCost.id (BitVec s)).signExtend (w:=v) hs
  have hc := (BitArithmetic.mul v).comp (h.pair (HasCost.const _ (BitVec.ofInt v c)))
  simp only [scale,BitVec.ofInt_mul]
  exact hc

theorem term_cost (w : ℕ) (i j : I) (k : I × I) :
    HasCost (fun z : State I w => BitVec.ofInt (size I w) (term i j k z))
      (2*(16*(size I w+1)^3)) := by
  let v := size I w
  have h := HasCost.fst (Data I w) (Inv I w)
  have ht := (HasCost.snd (M I w) (Last I w)).comp h
  have ht' := (HasCost.snd _ _).comp ht
  have ha := ((((HasCost.fst _ _).comp ht').get i).get k.2).signExtend (w:=v) (by omega)
  have hb := ((((HasCost.snd _ _).comp ht').get k.1).get j).signExtend (w:=v) (by omega)
  have hp := (HasCost.fst _ _).comp (HasCost.snd (Data I w) (Inv I w))
  have hy := ((hp.get k.2).get k.1).signExtend (w:=v) (det_pos (Fintype.card I) w)
  have hc := (BitArithmetic.mul v).comp ((((BitArithmetic.mul v).comp (ha.pair hy))).pair hb)
  simp only [term,BitVec.ofInt_mul]
  exact hc.mono (by unfold v; omega)

theorem sum_cost {X J : Type} [Encoding X] {k v : ℕ}
    (f : J → X → ℤ) (h : ∀ j, HasCost (fun x => BitVec.ofInt v (f j x)) k) (S : Finset J) :
    HasCost (fun x => BitVec.ofInt v (∑ j ∈ S, f j x)) (2+S.card*(k+16*(v+1)^3)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using HasCost.const X (0 : BitVec v)
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,BitVec.ofInt_add]
    have hle : (v+1)^2 ≤ (v+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
    exact ((BitArithmetic.add v).comp ((h i).pair ih)).mono (by rw [Nat.add_mul S.card 1,one_mul]; omega)

theorem num_cost (w : ℕ) (i j : I) :
    HasCost (num (w:=w) i j) (numCost (Fintype.card I) (size I w)) := by
  have h := sum_cost (term (w:=w) i j) (term_cost w i j) Finset.univ
  rw [Finset.card_univ,Fintype.card_prod] at h
  exact h

theorem ratio_cost (w : ℕ) (i j : I) :
    HasCost (ratio (w:=w) i j) (numCost (Fintype.card I) (size I w)+mulCost (size I w)) := by
  have h := (HasCost.snd _ _).comp (HasCost.snd (Data I w) (Inv I w))
  have hd := (scale_cost (size I w) (2^w) (det_pos (Fintype.card I) w)).comp h
  exact ((num_cost w i j).pair hd).mono (by omega)

theorem half_cost (w : ℕ) (i j : I) :
    HasCost (half (w:=w) i j) (2*mulCost (size I w)) := by
  have h := ((HasCost.fst (Words I (bits I w)) (BitVec (bits I w))).get i).get j
  have hb := HasCost.snd (Words I (bits I w)) (BitVec (bits I w))
  have hp := (scale_cost (size I w) (2^w) (det_pos (Fintype.card I) w)).comp h
  have hq := (scale_cost (size I w) 2 (det_pos (Fintype.card I) w)).comp hb
  exact (hp.pair hq).mono (by omega)

end FourierSchur.CTwoRoundWords

end
end

-- A2 TM Log
section

/-! # A.2. A logarithm circuit with rational coefficients

Range reduction introduces a multiple of log 2. Its finite rational
series and the reduced logarithm each consume a quarter of the total
error budget. The coefficient quantization uses the remaining half.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.A2TMLog
open Polynomial Finset BitCircuit
open ElementaryFixed (W val)
open ElementaryPolynomial
open ElementaryFunctions (input rescale rescale_value rescale_degree threshold_cost log_magnitude)

variable {w : ℕ}

def two (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ((2:ℝ)⁻¹)^(i+1) / ((i:ℝ)+1)

theorem two_error (n : ℕ) : |two n - Real.log 2| ≤ ((2:ℝ)^n)⁻¹ := by
  have h := Real.abs_log_sub_add_sum_range_le (show |(2:ℝ)⁻¹| < 1 by norm_num) n
  rw [abs_of_pos (show 0 < (2:ℝ)⁻¹ by positivity),show 1-(2:ℝ)⁻¹=(2:ℝ)⁻¹ by norm_num,
    Real.log_inv,pow_succ,mul_div_cancel_right₀ _ (by positivity),inv_pow] at h
  exact h

theorem scale_error (p d k : ℕ) :
    |((k:ℝ)+1-d) * two (p+k+d+5) - Real.log ((2:ℝ)^(k+1)/2^d)| ≤
      ((2:ℝ)^(p+2))⁻¹ := by
  have h : |(k:ℝ)+1-d| ≤ 2^(k+d+3) := by
    have ht : (↑(k+d+3:ℕ):ℝ) ≤ 2^(k+d+3) := by
      exact_mod_cast (Nat.lt_two_pow_self (n:=k+d+3)).le
    push_cast at ht
    rw [abs_le]
    constructor <;> linarith
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Nat.cast_add,Nat.cast_one,← sub_mul,← mul_sub,abs_mul]
  refine (mul_le_mul h (two_error _) (abs_nonneg _) (by positivity)).trans ?_
  rw [show p+k+d+5 = (p+2)+(k+d+3) by omega,pow_add (2:ℝ) (p+2) (k+d+3)]
  exact le_of_eq (by field_simp)

def logPoly (p d k : ℕ) : ℝ[X] :=
  C (((k:ℝ)+1-d) * two (p+k+d+5)) -
    ∑ i ∈ range (p+2), C (((i:ℝ)+1)⁻¹) * (1 - C ((2:ℝ)^(k+1)/2^d)⁻¹ * X)^(i+1)

theorem degree_log (p d k : ℕ) : (logPoly p d k).natDegree < p+3 := by
  apply Nat.lt_succ_of_le
  refine (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _) ?_)
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_pow]
  have ht : (1 - C ((2:ℝ)^(k+1)/2^d)⁻¹ * X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  exact (Nat.mul_le_mul_left (i+1) ht).trans (by rw [mul_one]; exact mem_range.mp hi)

theorem log_error (p d k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc ((2^(k+1)/2^d)/2) (2^(k+1)/2^d)) :
    |(logPoly p d k).eval x - Real.log x| ≤ ((2:ℝ)^(p+1))⁻¹ := by
  let L := (2:ℝ)^(k+1)/2^d
  have he : (logPoly p d k).eval x - (ElementarySeries.logPoly (p+2) L).eval x =
      ((k:ℝ)+1-d) * two (p+k+d+5) - Real.log L := by
    rw [logPoly,ElementarySeries.logPoly,eval_sub,eval_sub,eval_C,eval_C]
    unfold L
    ring
  apply (abs_sub_le _ ((ElementarySeries.logPoly (p+2) L).eval x) _).trans
  rw [he]
  refine (add_le_add (scale_error _ _ _)
    (ElementarySeries.log_error (p+1) (L:=L) (by unfold L; positivity) hx)).trans_eq ?_
  rw [pow_succ (2:ℝ) (p+1)]
  field_simp
  ring

def logTable (w d p : ℕ) : ℕ → BitVec w → W (precision w (p+3) p (w+d))
  | 0, _ => 0
  | k+1, x => if x.toInt < 2^k then logTable w d p k x else
      evaluate w (p+3) p (w+d) (rescale d (logPoly p d k)) x

def logNode (w d p : ℕ) :=
  2+(4*(w+2)+7) + gates w (p+3) p (w+d) + (2*precision w (p+3) p (w+d)+4)*3

theorem log_cost (w d p k : ℕ) (hw : 1 ≤ w) (hk : k ≤ w) :
    HasCost (logTable w d p k) (2+k*logNode w d p) := by
  induction k with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero]
    exact HasCost.const _ _
  | succ k ih =>
    have h₀ := threshold_cost (k:=k) (w:=w) (by omega)
    have h₁ := eval_cost w (p+3) p (w+d) hw
      (rescale d (logPoly p d k))
    have hc := (RoutingCircuit.select _).comp (h₀.pair ((ih (by omega)).pair h₁))
    simp only [decide_eq_true_eq] at hc
    rw [show logTable w d p (k+1) = (fun x => if x.toInt < 2^k then logTable w d p k x
      else evaluate w (p+3) p (w+d) (rescale d (logPoly p d k)) x) from rfl]
    exact hc.mono (by rw [Nat.succ_mul k]; simp only [W, width_bitvec, logNode]; omega)

theorem log_zero {k : ℕ} (d p : ℕ) (x : BitVec w) (hx : x.toInt ≤ 0) :
    logTable w d p k x = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [logTable, if_pos (hx.trans_lt (by positivity))]
    exact ih

theorem log_accuracy (d p k : ℕ) (x : BitVec w)
    (hx : 0 < x.toInt) (hu : x.toInt < 2^k) :
    |val (logTable w d p k x) - Real.log (input d x)| ≤ ((2:ℝ)^p)⁻¹ := by
  induction k with
  | zero => rw [pow_zero] at hu; omega
  | succ k ih =>
    rw [logTable]
    split
    · exact ih ‹_›
    · rename_i hh
      let L := (2:ℝ)^(k+1) / 2^d
      have hl : (2:ℝ)^k ≤ x.toInt := by exact_mod_cast le_of_not_gt hh
      have hr : (x.toInt:ℝ) < 2^(k+1) := by exact_mod_cast hu
      have hI : input d x ∈ Set.Icc (L/2) L := by
        unfold L input
        refine ⟨?_, div_le_div_of_nonneg_right hr.le (by positivity)⟩
        rw [pow_succ, div_right_comm, mul_div_cancel_right₀ _ (by norm_num)]
        exact div_le_div_of_nonneg_right hl (by positivity)
      refine eval_error p (w+d)
        ((rescale_degree _ _).trans_lt (degree_log p d k)) x (log_magnitude d x hx) ?_
      rw [rescale_value]
      exact log_error p d k hI

theorem logarithm (w d p : ℕ) (hw : 1 ≤ w) :
    ∃ c : BitVec w → W (precision w (p+3) p (w+d)),
      HasCost c (2+w*logNode w d p) ∧
      (∀ x, 0 < input d x → |val (c x) - Real.log (input d x)| ≤ ((2:ℝ)^p)⁻¹) ∧
      (∀ x, input d x ≤ 0 → c x = 0) := by
  refine ⟨_, log_cost w d p w hw le_rfl, ?_, ?_⟩
  · intro x hx
    rw [input, lt_div_iff₀ (by positivity), zero_mul] at hx
    have hu : x.toInt < (2:ℤ)^w :=
      BitVec.toInt_lt.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.sub_le ..))
    exact log_accuracy d p w x (by exact_mod_cast hx) hu
  · intro x hx
    rw [input, div_le_iff₀ (by positivity), zero_mul] at hx
    exact log_zero d p x (by exact_mod_cast hx)

open Elementary (Computes compile)
open ElementaryArithmetic (shorten_cost shorten_error)

theorem compiled_logarithm (w d p : ℕ) (hw : 1 ≤ w) :
    Computes (val (p:=p+(w+d)+1)) (fun x : BitVec w => Real.log (input d x))
      (fun x => 0 < input d x) (2+w*logNode w d (p+1)) p := by
  obtain ⟨c,hc,he,ho⟩ := logarithm w d (p+1) hw
  refine ⟨_, compile ((shorten_cost _ (p+(w+d)+1)).comp hc), fun x hx => ?_, ?_⟩
  · have hp : 0 < x.toInt := by
      change 0 < input d x at hx
      rw [input, lt_div_iff₀ (by positivity), zero_mul] at hx
      exact_mod_cast hx
    exact shorten_error (by unfold precision; omega) (ElementaryFunctions.log_magnitude d x hp)
      (he x hx)
  · intro x y hx hy
    rw [ho x (le_of_not_gt hx), ho y (le_of_not_gt hy)]

open ElementarySize (IsPolynomial const gates_size precision_size)

theorem log_size {w d p : ℕ → ℕ} (hw : IsPolynomial w) (hd : IsPolynomial d) (hp : IsPolynomial p) :
    IsPolynomial (fun i => 2+w i * logNode (w i) (d i) (p i+1)) := by
  have hp' := hp.add (const 1)
  have hn := hp'.add (const 3)
  have hq := hw.add hd
  have h₁ := (const 2).add (((const 4).mul (hw.add (const 2))).add (const 7))
  have h₂ := gates_size hw hn hp' hq
  have h₃ := (((const 2).mul (precision_size hw hn hp' hq)).add (const 4)).mul (const 3)
  exact (const 2).add (hw.mul ((h₁.add h₂).add h₃))

end FourierSchur.A2TMLog

end
end

-- C Build Fixed Input
section

/-! # C.4. Common fixed-point data format for the grouped rows -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildFixed
open ElementaryFixed CFourCoeff

def p (L : ℕ) := 5000*L^2

abbrev Word (L : ℕ) := W (p L)

abbrev evalInput (L : ℕ) := Word L × Word L × (Deg L → Word L)

abbrev rawInput (L : ℕ) := Word L × Word L × Word L × Word L

end FourierSchur.CBuildFixed

end
end

-- C One Masked
section

/-! C.1. For an offline mask, force a zero output at inactive sites
without introducing additional history or per-step scans. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneMasked
open Model BitCircuit RoutingCircuit COneFlow ElementarySize

variable {X Y I B S : Type} [Encoding I] [Encoding B] [Encoding S] {m L s t G : ℕ}
  {input : X → I} {out : X → Bits m → Fin m → Prob L}
  (p : Plan input out s t B S) (key : Y → X) (mask : Y → Bits m)

def sure (L : ℕ) : Prob L := BitVec.ofNat _ (2^(12*L+1))

theorem sure_toNat (L : ℕ) : (sure L).toNat = 2^(12*L+1) := by
  rw [sure,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem sure_val (L : ℕ) : val (sure L) = 1 := by
  rw [val,sure_toNat]
  push_cast
  exact div_self (by positivity)

def bound (G L : ℕ) := 2*G + 2 + (12*L+2)*3

theorem bound_poly {g : ℕ → ℕ} (h : IsPolynomial g) :
    IsPolynomial (fun L => bound (g L) L) :=
  (((const 2).mul h).add (const 2)).add ((((const 12).mul index).add (const 2)).mul (const 3))

def applyMask (out : X → Bits m → Fin m → Prob L) (y : Y) (z : Bits m) (i : Fin m) : Prob L :=
  if mask y i then out (key y) z i else sure L

def masked : Plan (fun y => (input (key y),mask y)) (applyMask key mask out) (s+s)
    (t+2+width (Prob L)*3) (B × Bits m) S where
  base y := (p.base (key y),mask y)
  state y := p.state (key y)
  init := by
    let q := From.self (fun z : Y × Bits m => (input (key z.1),mask z.1))
    have h := q.fst.trans (p.init.restrict (fun z : Y × Bits m => (key z.1,z.2)))
    exact ((h.fst.pair q.snd).pair h.snd).weaken (by omega)
  current i := by
    let q := From.self (fun z : Y × Bits m =>
      ((p.base (key z.1),mask z.1),p.state (key z.1) z.2 i.val))
    have h := (q.fst.fst.pair q.snd).trans ((p.current i).restrict (fun z : Y × Bits m => (key z.1,z.2)))
    have g := q.map (HasCost.const _ (sure L))
    exact (((q.fst.snd.get i).pair (h.pair g)).map (RoutingCircuit.select _)).weaken (by omega)
  next i := by
    let q := From.self (fun z : Y × Bits m =>
      ((p.base (key z.1),mask z.1),p.state (key z.1) z.2 i.val,z.2 i))
    have h := (q.fst.fst.pair q.snd).trans ((p.next i).restrict (fun z : Y × Bits m => (key z.1,z.2)))
    exact h.weaken (by omega)

theorem estimates (hs : s ≤ (m+1)*G) (ht : t ≤ G)
    (hb : width B ≤ (m+1)*G) (hw : width S ≤ G) :
    s+s ≤ (m+1)*bound G L ∧ t+2+width (Prob L)*3 ≤ bound G L ∧
    width (B × Bits m) ≤ (m+1)*bound G L ∧ width S ≤ bound G L := by
  have he : width (B × Bits m) = width B + m := by
    rw [width_product,width_function,Fintype.card_fin]
    change width B + m*1 = _
    rw [mul_one]
  rw [he]
  change _ ∧ t+2+(12*L+2)*3 ≤ _ ∧ _
  unfold bound
  have := Nat.zero_le (m*L)
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

end FourierSchur.COneMasked

end
end

-- C One Rotation Angle
section

/-! # A half-angle formula for C.1
The quotient always has denominator at least one. Its approximation
therefore stays in a constant interval, including both endpoints. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneRotation
open Real

def slope (u : ℝ) := √(1-u) / (1+√u)

theorem slope_range {u : ℝ} (hu : 0 ≤ u) : slope u ∈ Set.Icc (0:ℝ) 1 := by
  have ht : √(1-u) ≤ 1 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
  exact ⟨div_nonneg (sqrt_nonneg _) (by positivity),
    (div_le_iff₀ (by positivity : (0:ℝ) < 1+√u)).mpr (by linarith [sqrt_nonneg u])⟩

theorem slope_exact {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    cos (2*arctan (slope u)) = √u ∧ sin (2*arctan (slope u)) = √(1-u) := by
  have hd : 0 < 1 + √u := by positivity
  have he : 1 + slope u ^ 2 = 2/(1+√u) := by
    rw [slope,div_pow,sq_sqrt (by linarith : 0 ≤ 1-u)]
    field_simp
    nlinarith [sq_sqrt hu]
  constructor
  · rw [cos_two_mul,cos_sq_arctan,he]
    field_simp
    ring
  · rw [sin_two_mul,sin_arctan,cos_arctan,mul_assoc,div_mul_div_comm,
      ← sq,sq_sqrt (by positivity : 0 ≤ 1+slope u^2),he,slope]
    field_simp

theorem arc_lip (x y : ℝ) : |arctan x - arctan y| ≤ |x-y| := by
  rw [← integral_inv_one_add_sq,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1) ?_).trans_eq (one_mul _)
  intro t _
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_le_one₀ (by positivity)]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem slope_error {u a b z e : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a)
    (ea : |a - √u| ≤ e) (eb : |b - √(1-u)| ≤ e)
    (ez : |z - b/(1+a)| ≤ e) : |z - slope u| ≤ 3*e := by
  have ht := slope_range hu
  have he : b - slope u*(1+a) = b - √(1-u) - slope u*(a-√u) := by
    have hh : slope u*(1+√u) = √(1-u) := div_mul_cancel₀ _ (by positivity : (1:ℝ)+√u ≠ 0)
    linarith
  have hb : |b - slope u*(1+a)| ≤ 2*e := by
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg ht.1]
    linarith [(mul_le_of_le_one_left (abs_nonneg (a-√u)) ht.2)]
  have h : |b/(1+a)-slope u| ≤ 2*e := by
    rw [div_sub' (by positivity : (1:ℝ)+a ≠ 0),mul_comm (1+a),abs_div,abs_of_pos (by positivity : (0:ℝ)<1+a)]
    exact (div_le_self (abs_nonneg _) (le_add_of_nonneg_right ha)).trans hb
  exact (abs_sub_le z (b/(1+a)) (slope u)).trans (by linarith)

def prec (L : ℕ) := 6*L+4

theorem angle_error {L : ℕ} {u t : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (ht : |t - arctan (slope u)| ≤ 4*((2:ℝ)^prec L)⁻¹) :
    (cos (2*t)-√u)^2 + (sin (2*t)-√(1-u))^2 ≤ ((2:ℝ)^L)⁻¹^12 := by
  obtain ⟨hc,hs⟩ := slope_exact hu hu'
  rw [← hc,← hs]
  have hd : |2*t-2*arctan (slope u)| ≤ 8*((2:ℝ)^prec L)⁻¹ := by
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have h₁ := (abs_cos_sub_cos_le _ _).trans hd
  have h₂ := (abs_sin_sub_sin_le _ _).trans hd
  have h := add_le_add (pow_le_pow_left₀ (abs_nonneg _) h₁ 2)
    (pow_le_pow_left₀ (abs_nonneg _) h₂ 2)
  rw [sq_abs,sq_abs] at h
  refine h.trans ?_
  rw [prec,pow_add,mul_comm (6:ℕ) L,pow_mul,mul_inv,← inv_pow ((2:ℝ)^L) 6]
  nlinarith only [show 0 ≤ (((2:ℝ)^L)⁻¹^6)^2 from sq_nonneg _]

end FourierSchur.COneRotation

end
end

-- Capacity Cost
section

/-! A.5. Gate and workspace bounds for the complete dyadic schedule. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.Capacity FourierSchur.CapacityOrder FourierSchur.CapacityCircuit
open FourierSchur.CapacityRouting FourierSchur.StableRouting FourierSchur.RoutingRecord
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingNetwork
open FourierSchur.PhysicalRouting
namespace FourierSchur.CapacityCost

def bound (m b : ℕ) := 1000000*m*(b+Nat.clog 2 (2*m))*(Nat.clog 2 (2*m))^3

theorem one_scale (n q w b m D T : ℕ) (hm : m ≤ D) (hn : n ≤ 4*D) (hq : q ≤ 4*D)
    (hw : w ≤ 2*T) (hb : b ≤ T) (hT : 1 ≤ T) :
    192 * ((n*(24*w+3*b+55)+q*(5*((16*w+4*b+33)+(1+2*w+b)*3))) +
      (q*(4*((1+2*w+b)*3))+m*(3+b*3))) +
      m*(4*w+b) + (m*(4*w)+(n*(1+2*w+b)+q)) ≤ 480000*D*T := by
  have h₀ : D ≤ D*T := Nat.le_mul_of_pos_right _ hT
  have h₁ := Nat.mul_le_mul hn hw
  have h₂ := Nat.mul_le_mul hn hb
  have h₃ := Nat.mul_le_mul hq hw
  have h₄ := Nat.mul_le_mul hq hb
  have h₅ := Nat.mul_le_mul hm hw
  have h₆ := Nat.mul_le_mul hm hb
  nlinarith only [hm,hn,hq,h₀,h₁,h₂,h₃,h₄,h₅,h₆,Nat.zero_le (D*T)]

theorem scale_bill (s f r m b w v : ℕ) (hs : 0 < s) :
    192 * (s*f+(s*r+m*(s*1+(2+s*(b*3))))) + m*(4*w+b) + (m*(4*w)+s*v) ≤
      s*(192*(f+(r+m*(3+b*3)))+m*(4*w+b)+(m*(4*w)+v)) := by
  have h₁ := Nat.le_mul_of_pos_left m hs
  have h₂ := Nat.le_mul_of_pos_left (m*w) hs
  have h₃ := Nat.le_mul_of_pos_left (m*b) hs
  nlinarith only [h₁,h₂,h₃]

theorem size_bound (m b : ℕ) (hm : 0 < m) :
    192 * (scales m * forwardCost m b + (scales m * reverseCost m b + m*collectCost m b)) +
      m*(4*bits m+b) + (m*(4*bits m)+scales m*(N m*(1+2*bits m+b)+Q m)) ≤ bound m b := by
  let L := Nat.clog 2 (2*m)
  let D := m*L^2
  let T := b+L
  have hL : 1 ≤ L := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hT : 1 ≤ T := by unfold T; omega
  have hD : m ≤ D := Nat.le_mul_of_pos_right _ (pow_pos hL _)
  have hn : N m ≤ 4*D := by
    have h : N m < 2*(2*m) := Primitives.width_clog_lt _ (by omega)
    omega
  have hq : Q m ≤ 4*D := by
    refine (Primitives.sorting_network (α := ℕ) (2*m) (by omega)).1.trans ?_
    unfold D L
    exact le_of_eq (by ring)
  have hw : bits m ≤ 2*T := by
    have h : bits m ≤ L+1 := by
      apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      rw [pow_succ]
      have hp : 2*m ≤ 2^L := Nat.le_pow_clog (by decide) _
      omega
    unfold T
    omega
  have hs : scales m ≤ 2*L := by
    have h : Nat.clog 2 m ≤ L := Nat.clog_mono_right 2 (by omega)
    unfold scales
    omega
  have hscale := one_scale (N m) (Q m) (bits m) b m D T hD hn hq hw
    (by unfold T; omega) hT
  refine (scale_bill (scales m) (forwardCost m b) (reverseCost m b) m b (bits m)
    (N m*(1+2*bits m+b)+Q m) (Nat.succ_pos _)).trans ?_
  refine (Nat.mul_le_mul hs hscale).trans ?_
  unfold bound D T L
  calc
    _ = 960000*m*(b+Nat.clog 2 (2*m))*(Nat.clog 2 (2*m))^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

/-- One circuit per capacity and payload width, with arbitrary coherent
lengths and contents. The register 'routing' contains only the carrier
headers, the routed lists in fixed slots, and the comparison traces. -/
theorem physical (m b : ℕ) (hm : 0 < m) :
    Reversible (packed (m := m) (b := b)) routing (bound m b) := by
  refine realize (route_cost m b) (restore m b) _ ?_
  simp only [width_function,width_product,Fintype.card_fin,word_width,token_width]
  rw [show width (Index m)+(width (Index m)+(width (Index m)+width (Index m))) = 4*bits m from
    header_width _]
  change 192 * _ + _ + (_ + _ * (_ + Q m * 1)) ≤ _
  rw [Nat.mul_one (Q m)]
  exact size_bound m b hm

end FourierSchur.CapacityCost

end
end

-- Query Capacity
section

/-! # Lemma 6.1. Capped dyadic buckets for one simultaneous pulse

The last bucket may have non-power-of-two capacity. Its scale is
still determined uniquely by its capacity. Zero-length pairs use no
bucket and need no slot, even when the ambient length is zero.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacity
open Finset
variable {M m k K D r : ℕ} {ι : Type*} [Fintype ι]

def scale (M k : ℕ) : ℕ := min M (2^k)
def cap (M m : ℕ) : ℕ := scale M (Nat.clog 2 m)
def buckets (M : ℕ) : Finset ℕ := (range (Nat.clog 2 M+1)).image (scale M)
def bucket (M : ℕ) (m : ι → ℕ) (K : ℕ) : Finset ι :=
  univ.filter (fun i => 0 < m i ∧ cap M (m i) = K)

theorem scale_log (hk : k ≤ Nat.clog 2 M) : Nat.clog 2 (scale M k) = k := by
  have hi : Nat.clog 2 (scale M k) ≤ k := by
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (min_le_right _ _)
  refine le_antisymm hi ?_
  rcases le_total M (2^k) with h|h
  · rwa [scale,min_eq_left h]
  · rw [scale,min_eq_right h,Nat.clog_pow 2 k (by decide)]

theorem cap_log (hm : m ≤ M) : Nat.clog 2 (cap M m) = Nat.clog 2 m :=
  scale_log (Nat.clog_mono_right _ hm)

theorem cap_mem (hm : m ≤ M) : cap M m ∈ buckets M :=
  mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (Nat.clog_mono_right 2 hm)),rfl⟩

theorem bucket_spec (hK : K ∈ buckets M) :
    K ≤ M ∧ K ≤ 2^Nat.clog 2 K ∧ scale M (Nat.clog 2 K) = K := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hK
  exact ⟨min_le_left _ _,Nat.le_pow_clog (by decide) _,congrArg _ (scale_log
    (Nat.le_of_lt_succ (mem_range.mp hj)))⟩

theorem bucket_pos (hM : 0 < M) (hK : K ∈ buckets M) : 0 < K := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hK
  exact lt_min hM (pow_pos (by decide) _)

theorem bucket_card (M : ℕ) : (buckets M).card = Nat.clog 2 M + 1 := by
  rw [buckets,card_image_of_injOn,card_range]
  intro i hi j hj hij
  rw [← scale_log (M := M) (Nat.le_of_lt_succ (mem_range.mp hi)),
    ← scale_log (M := M) (Nat.le_of_lt_succ (mem_range.mp hj)),hij]

theorem cap_bounds (h : 0 < m) (hm : m ≤ M) :
    m ≤ cap M m ∧ cap M m < 2*m ∧ cap M m ≤ M := by
  have ha := (Primitives.assigned_bin m M h hm).1
  simp only [Primitives.inBin,decide_eq_true_eq] at ha
  exact ⟨le_min hm ha.2,lt_of_le_of_lt (min_le_right _ _) ha.1,min_le_left _ _⟩

theorem unique (m : ι → ℕ) (hm : ∀ i, m i ≤ M) (i : ι) (hi : 0 < m i) :
    ∃! K, K ∈ buckets M ∧ i ∈ bucket M m K := by
  refine ⟨cap M (m i),⟨cap_mem (hm i),mem_filter.mpr ⟨mem_univ _,hi,rfl⟩⟩,?_⟩
  intro K h
  exact (mem_filter.mp h.2).2.2.symm

theorem empty (m : ι → ℕ) (i : ι) (hi : m i = 0) (M K : ℕ) : i ∉ bucket M m K := by
  simp [bucket,hi]

theorem slots (m : ι → ℕ) (hm : ∀ i, m i ≤ M) (ht : ∑ i, m i ≤ 2*M) (K : ℕ) :
    (bucket M m K).card ≤ 4*M/K := by
  by_cases hK : 0 < K
  · have h : (bucket M m K).card * K ≤ 4*M := by
      calc
        _ = ∑ _i ∈ bucket M m K, K := by simp
        _ ≤ ∑ i ∈ bucket M m K, 2*m i := by
          apply sum_le_sum
          intro i hi
          obtain ⟨hp,he⟩ := (mem_filter.mp hi).2
          exact he ▸ (cap_bounds hp (hm i)).2.1.le
        _ ≤ ∑ i, 2*m i := sum_le_sum_of_subset (subset_univ _)
        _ ≤ 4*M := by rw [← mul_sum]; omega
    exact (Nat.le_div_iff_mul_le hK).mpr h
  have he : bucket M m K = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hp,he⟩ := (mem_filter.mp hi).2
    exact hK (he ▸ hp.trans_le (cap_bounds hp (hm i)).1)
  simp [he]

theorem bill (M : ℕ) : ∑ K ∈ buckets M, 4*M/K*K ≤ (Nat.clog 2 M + 1)*(4*M) := by
  calc
    _ ≤ ∑ _K ∈ buckets M, 4*M := sum_le_sum (fun _ _ => Nat.div_mul_le_self _ _)
    _ = _ := by simp [bucket_card]

theorem bill_two (M : ℕ) {sizes : Finset ℕ} (hs : sizes.card ≤ 2) :
    ∑ _i ∈ sizes, ∑ K ∈ buckets M, 4*M/K*K ≤ 2*((Nat.clog 2 M + 1)*(4*M)) := by
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul hs (bill M)

theorem ratio (hK : K ∈ buckets M) (hr : 0 < r) (hD : r ≤ D) :
    (K:ℝ) / D ≤ (M:ℝ) / r := by
  rw [div_le_div_iff₀ (by exact_mod_cast hr.trans_le hD) (by exact_mod_cast hr)]
  exact_mod_cast Transport.capacity_charge hD (bucket_spec hK).1

theorem charge (m : ι → ℕ) (hm : ∀ i, m i ≤ M) (ht : ∑ i, m i ≤ 2*M)
    (hr : 0 < r) (hD : r ≤ D) :
    (∀ i, 0 < m i → ∃! K, K ∈ buckets M ∧ i ∈ bucket M m K) ∧
    (∀ i, m i = 0 → ∀ K, i ∉ bucket M m K) ∧
    (∀ i, 0 < m i → m i ≤ cap M (m i) ∧ cap M (m i) < 2*m i ∧ cap M (m i) ≤ M) ∧
    (∀ K ∈ buckets M, (bucket M m K).card ≤ 4*M/K ∧ (K:ℝ) / D ≤ (M:ℝ) / r) ∧
    ∑ K ∈ buckets M, 4*M/K*K ≤ (Nat.clog 2 M+1)*(4*M) :=
  ⟨unique m hm,fun i hi => empty m i hi M,fun i hi => cap_bounds hi (hm i),
    fun K hK => ⟨slots m hm ht K,ratio hK hr hD⟩,bill M⟩

end FourierSchur.QueryCapacity

end
end

-- Refine Sort Front
section

/-! # Algorithm 4.2, final strip sorting and its inverse

A key is always routed together with the address of its cell. Therefore
the cell addresses restore the source even when several keys coincide.
-/
set_option autoImplicit false
set_option maxHeartbeats 150000
noncomputable section
namespace FourierSchur.RefineSort
open RefineCode BitCircuit RoutingCircuit
open GateBounds (bits)
open RoutingRecord (asLex lex_compare)
variable {n d h : ℕ} {X : Type}

abbrev Packet (n h : ℕ) := Fin (2^h) × (Fin n × Fin n)

theorem packet_width (n h : ℕ) : width (Packet n h) = h+2*bits n := by
  change Nat.clog 2 (2^h)+(bits n+bits n) = _
  rw [Nat.clog_pow 2 h (by decide),two_mul]

def cells (l : Label n d) (q : Keys n h) : Tab n :=
  Prod.fst ∘ data l ∘ order (sites l) q

theorem restore (l : Label n d) (q : Keys n h) :
    Tuple.sort (fun i => toLex (cells l q i)) = (order (sites l) q).symm := by
  symm
  have ht : StrictMono ((fun i => toLex (cells l q i)) ∘ (order (sites l) q).symm) := by
    simpa only [Function.comp_def,cells,Equiv.apply_symm_apply,data] using
      SchurCode.rowMajor_order l.1
  exact Tuple.eq_sort_iff.mpr ⟨ht.monotone,fun i j hij he => ((ht hij).ne he).elim⟩

def src (l : X → Label n d) (q : X → Keys n h) := fun x => (data (l x),q x)

def dst (l : X → Label n d) (q : X → Keys n h) := fun x =>
  (data (l x),q x ∘ order (sites (l x)) (q x),cells (l x) (q x))

theorem prepend {P T R : Type} [Encoding P] [Encoding T] [Encoding R]
    {x : X → P} {y : X → T} {z : X → R} {s : ℕ} (hy : From x y 0)
    (hz : From y z s) : From x z s := by
  have h := hy.trans hz
  rw [Nat.zero_add] at h
  exact h

theorem retain {P T R : Type} [Encoding P] [Encoding T] [Encoding R]
    {x : X → P} {y : X → T} {z : X → R} {s : ℕ} (hy : From x y 0)
    (hz : From x z s) : From x (fun i => (y i,z i)) s := by
  have h := hy.pair hz
  rw [Nat.zero_add] at h
  exact h

def bundle (l : X → Label n d) (q : X → Keys n h) : X → Fin n → Packet n h :=
  fun x i => (q x i,(data (l x) i).1)

def sortedBundle (l : X → Label n d) (q : X → Keys n h) : X → Fin n → Packet n h :=
  fun x => bundle l q x ∘ order (sites (l x)) (q x)

theorem wire_in (l : X → Label n d) (q : X → Keys n h) :
    From (src l q) (input (sites ∘ l) q (bundle l q)) 0 := by
  have u := From.self (src l q)
  have hl : From (src l q) (fun x => (sites (l x)).letter) 0 :=
    From.wires (fun i => (u.fst.get i).snd)
  have hc : From (src l q) (fun x => (sites (l x)).col) 0 :=
    From.wires (fun i => (u.fst.get i).fst.snd)
  have hp : From (src l q) (bundle l q) 0 := From.wires (fun i =>
    (u.snd.get i).pair (u.fst.get i).fst)
  exact hl.pair (hc.pair (u.snd.pair hp))

theorem wire_out (l : X → Label n d) (q : X → Keys n h) {s : ℕ}
    (hv : From (src l q) (sortedBundle l q) s) : From (src l q) (dst l q) s := by
  have t := From.self (sortedBundle l q)
  have hk : From (sortedBundle l q) (fun x => q x ∘ order (sites (l x)) (q x)) 0 :=
    From.wires (fun i => (t.get i).fst)
  have hc : From (sortedBundle l q) (fun x => cells (l x) (q x)) 0 :=
    From.wires (fun i => (t.get i).snd)
  exact retain (From.self (src l q)).fst (hv.trans (hk.pair hc))

theorem forward (l : X → Label n d) (q : X → Keys n h) :
    From (fun x => (data (l x),q x)) (fun x =>
      (data (l x),q x ∘ order (sites (l x)) (q x),
        Prod.fst ∘ data (l x) ∘ order (sites (l x)) (q x))) (cost n d h (h+2*bits n)) := by
  have r := sort (sites ∘ l) q (bundle l q)
  rw [packet_width] at r
  exact wire_out l q (prepend (wire_in l q) r)

end FourierSchur.RefineSort

end
end
