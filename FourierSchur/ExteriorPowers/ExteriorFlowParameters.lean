import FourierSchur.ExteriorPowers.ExteriorHaarOpen
import FourierSchur.HarmonicAnalysis.HaarGramBound
import FourierSchur.HarmonicAnalysis.FockUnitaryFlow
import FourierSchur.RowOperations.RowHalvingPaidAssembly
import FourierSchur.HarmonicAnalysis.HaarFinalTraceGroup

-- Exterior Flow Parameters
section

/-! The same m, ρ and duration as in H.3 suffice for the exterior
conjugations. We use HaarFinalParam.weak_decay without changing the
degree or duration exponents. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarFinalParam
open HaarFlow (factor err err_nonneg)
variable {g r h d c L n : ℕ} {a M : ℝ}

def crude (g r : ℕ) : ℝ := 2*((g*r:ℕ):ℝ)*(3*((g*r:ℕ):ℝ))

theorem crude_nonneg (g r : ℕ) : 0 ≤ crude g r := by unfold crude; positivity

theorem time_small (hL : 240 ≤ L) (hh : h ≤ cap L c) :
    h * (2*duration L c * (1 + 8*radius L c^2)) ≤ 1/2 := by
  have hl : (240:ℝ) ≤ L := by exact_mod_cast hL
  have hl₁ : (1:ℝ) ≤ L := by linarith
  have hp : (0:ℝ) < L := by linarith
  have hr : 1 ≤ radius L c ^ 2 := one_le_pow₀ (one_le_radius hL c)
  have hc : (h:ℝ) ≤ (L:ℝ)^c := by unfold cap at hh; exact_mod_cast hh
  have he : c + power c * 2 + 1 ≤ degree c := by unfold degree power; omega
  have hb : (h:ℝ) * ((1+8*radius L c^2)*4) ≤ (L:ℝ)^(degree c) := by
    refine le_trans ?_ (pow_le_pow_right₀ hl₁ he)
    rw [pow_succ (L:ℝ) (c + power c * 2),pow_add (L:ℝ) c,
      pow_mul (L:ℝ) (power c),mul_assoc ((L:ℝ)^c)]
    apply mul_le_mul hc _ (by positivity) (by positivity)
    change _ ≤ radius L c ^ 2 * (L:ℝ)
    nlinarith
  rw [duration,show (h:ℝ) * (2*((L:ℝ)^degree c)⁻¹ * (1 + 8*radius L c^2)) =
      ((h:ℝ)*((1+8*radius L c^2)*4))/(2*(L:ℝ)^degree c) by field_simp; ring,
    div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem charge_room {T ρ : ℝ} (hT : 0 ≤ T) (hρ : 1 ≤ ρ) :
    crude g r ≤ loss g r h d ρ T ∧ (g:ℝ) ≤ loss g r h d ρ T ∧
    g*(2*ρ^2) ≤ loss g r h d ρ T := by
  let s := ((g*r:ℕ):ℝ)
  have hs : 0 ≤ s := by unfold s; positivity
  have hl : 1 ≤ (1+2*s)^4 := one_le_pow₀ (by linarith)
  have hx : 3*s ≤ (1+2*s)^2 := by nlinarith
  have hm : 2*s*(3*s) ≤ (1+2*s)^4 := by
    refine le_trans ?_ ((pow_le_pow_left₀ (by positivity) hx 2).trans_eq (pow_mul _ 2 2).symm)
    nlinarith
  let y : ℝ := 1 + 2*ρ^2*g + 2*((2*d:ℕ):ℝ) + h*(((2*d:ℕ):ℝ)*(3*s)*T)
  have hy : 1 + 2*ρ^2*g ≤ y :=
    (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 2*((2*d:ℕ):ℝ))).trans
      (le_add_of_nonneg_right (by unfold s; positivity))
  have hy₁ : 1 ≤ y := (le_add_of_nonneg_right (by positivity)).trans hy
  have hv : g*(2*ρ^2) ≤ y := by linarith
  have hg : (g:ℝ) ≤ g*(2*ρ^2) := le_mul_of_one_le_right (by positivity) (by nlinarith)
  have h' := (le_mul_of_one_le_left (zero_le_one.trans hy₁) hl)
  exact ⟨hm.trans (le_mul_of_one_le_right (by positivity) hy₁),hg.trans (hv.trans h'),hv.trans h'⟩

theorem trace_error [NeZero g] [NeZero r] (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hl : 80*a+1 ≤ L) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (hd : d ≤ 2*L+2) (hn : n ≤ 2*d) :
    let ρ := radius L c
    let B := loss g r h d ρ (duration L c)
    let δ := factor g (crude g r)^h * err (cut L c) g r ρ
    (2*((g*r:ℕ):ℝ))^2*(d*B^n*δ) ≤ Real.exp (-(L:ℝ)) := by
  intro ρ B δ
  have hM := crude_nonneg g r
  have hf : 0 ≤ factor g (crude g r) := by unfold factor; positivity
  have hδ : 0 ≤ δ := mul_nonneg (pow_nonneg hf _) (err_nonneg _ _ _ (one_le_radius hL c))
  have hb : 1 ≤ B := (group_ge g).trans (charge_room (duration_range hL c).1.le
    (one_le_radius hL c)).2.1
  have hF : factor g (crude g r) ≤ Real.exp (a*L)^9 := factor_exp (exp_ge hL ha) hs
  refine le_trans ?_ (weak_decay hL ha hl hs hh hd hf hF)
  change _ ≤ (2*((g*r:ℕ):ℝ))^2 * (B^d)^2 * d * δ
  rw [← pow_mul,mul_comm d 2]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hn)
      (Nat.cast_nonneg d)) hδ) (sq_nonneg _)).trans_eq (by ring)

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Bound
section

/-! Uniform exterior second moment, with the extra matching multiplicity absorbed. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}

variable [NeZero g] [NeZero r] {D : Design (g*r)}

theorem sandwich_bound (P : OpenProduct b c g r n) (A B : Numerical g r)
    (hR : FullRegime m D) (hd : 0 < d) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ 3*d) (hb : b ≤ d) (hn : n ≤ u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    ‖evaluate P.dual D ψ (num A k l * matrix P k l * num B k l)‖ ^ 2 ≤
      2 * ((g*r:ℕ):ℝ) * (48*d:ℝ)^(48*d) * (g:ℝ)^(2*u) * 2^(c+c) := by
  obtain ⟨L,a,C,hL,hlog,hC,hD⟩ := hR.design
  rw [evaluate_energy]
  refine le_trans (le_of_eq ?_) ((Numerical.sandwich_bound A B (fun x y z => matrix P k l x y
    (seed P.dual D ψ z))).trans ?_)
  · apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro z _
    exact congrArg (fun v : W k l g r => ‖v‖ ^ 2)
      (sandwich_op A.matrix B.matrix (matrix P k l) x y (seed P.dual D ψ z))
  · rw [sum_rotate]
    exact physical_padded P resolved hd hR.hm hR.hs hdm hdeg hb hn hk hl hL hlog hC hD ψ hψ

theorem absorb (h : c ≤ 3*d) :
    (48*d:ℝ)^(48*d) * 2^(c+c) ≤ (60*d:ℝ)^(48*d) := by
  calc
    _ ≤ (48*d:ℝ)^(48*d) * 2^(6*d) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    _ = ((48:ℝ)^8 * 2)^(6*d) * (d:ℝ)^(48*d) := by
      rw [mul_pow,mul_pow,← pow_mul,show 8*(6*d) = 48*d by omega]
      ring
    _ ≤ ((60:ℝ)^8)^(6*d) * (d:ℝ)^(48*d) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by positivity)
    _ = _ := by rw [← pow_mul,show 8*(6*d) = 48*d by omega,mul_pow]

variable {dual : Bool} {X : Word k l g r}
theorem h_one (h : ExteriorFlow.Product (generators k l g r dual) d u X)
    (hR : FullRegime m D) (hdm : d ≤ m+1)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    ‖evaluate dual D ψ X‖ ^ 2 ≤ 2 * ((g*r:ℕ):ℝ) * (60*d:ℝ)^(48*d) * (g:ℝ)^(2*u) := by
  have hn := normalize h
  clear h
  induction hn with
  | mean F _ ih =>
    rw [evaluate_mean]
    exact mean_bound (E:=Total k l g r D) (fun σ => evaluate dual D ψ (F σ)) (by positivity) ih
  | base hx =>
    cases hx with
    | numerical A => simpa using evaluate_numerical dual D ψ hψ A
    | @indexed b c d u A P B hp hd hb ht =>
      subst dual
      apply (sandwich_bound P A B hR hd hdm (by omega) hb le_rfl hk hl ψ hψ).trans
      rw [mul_right_comm _ ((g:ℝ)^(2*u)),mul_assoc (2 * ((g*r:ℕ):ℝ))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (absorb (show c ≤ 3*d by omega)) (by positivity))
        (by positivity)

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Moments
section

/-! Analogue of H.3 for the exterior pulse prefix, with the original
powers of L and the original cutoff. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops HaarFinalParam
open HaarFlow (Bounded factor err err_nonneg)
variable {g r m d u n h c L : ℕ} {a : ℝ}
    {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {Ω : Seed (Op E) g r} {ψ : E} {X : Op E} {tr : E →ₗ[ℂ] V}

theorem Word.pull {U : unitary (Op E)} (hw : Word Ω (start Ω) d u n X) (hu : Fixed Ω U) :
    Word Ω (frame Ω U) d u n (pull U X) := by
  induction hw with
  | empty => rw [map_one]; exact .empty
  | num j => rw [hu j]; exact .num j
  | data j => exact .data j
  | aux j => exact .aux j
  | mul _ _ ih ih' => rw [map_mul]; exact ih.mul ih'
  | pin _ h ih => rw [pull_pin hu]; exact ih.pin h

structure Ready (Ω : Seed (Op E) g r) (ψ : E) (tr : E →ₗ[ℂ] V) (L c : ℕ) : Prop where
  initial : Initial Ω (cut L c) (radius L c) (observe ψ) tr
  num : ∀ j, Bounded 1 (Ω.num j).toLinearMap
  data : ∀ w, Bounded (crude g r) (Ω.data w).toLinearMap
  aux : ∀ q, Bounded (crude g r) (Ω.aux q).toLinearMap
  trace : ∀ x, ‖tr x‖ ≤ (2*((g*r:ℕ):ℝ))^2 * ‖x‖

variable [NeZero g] [NeZero r]

theorem trace_bound (p : ℕ → Pulse Ω (crude g r)) (t : ℕ → ℝ)
    (hi : Ready Ω ψ tr L c) (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hl : 80*a+1 ≤ L) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (ht : ∀ i < h, |t i| ≤ duration L c)
    (hd : d ≤ 2*L+2) (hn : n ≤ 2*d) (hw : Word Ω (start Ω) d u n X) :
    ‖tr (pull (prior p t h) X ψ)‖ ≤
      2*((g*r:ℕ):ℝ) * ((2*radius L c^2)^d * (g:ℝ)^u) + Real.exp (-(L:ℝ)) := by
  have hr := one_le_radius hL c
  have hT := (duration_range hL c).1.le
  have hm := crude_nonneg g r
  have he := err_nonneg (cut L c) g r hr
  have hf : 0 ≤ factor g (crude g r) := by unfold factor; positivity
  have hy := iterate p t hi.num (one_le_pow₀ hr) hm he hT ht (time_small hL hh)
    (initial_stage hi.initial)
  obtain ⟨hb,hg,hv⟩ := charge_room (h:=h) (d:=d) (g:=g) (r:=r) hT hr
  have h₀ := hw.pull (prior_fixed p t h)
  have hx (w) := pull_bound (prior p t h) (hi.data w)
  have hc (q) := pull_bound (prior p t h) (hi.aux q)
  have hd' := mul_nonneg (pow_nonneg hf h) he
  have hmatch := h₀.matched hi.num
    (fun w x => (hx w x).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
    (fun q x => (hc q x).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
    hy (sq_nonneg _) (by positivity) hd' hg hv
  exact (hmatch.trace hi.initial hi.trace).trans (add_le_add le_rfl
    (trace_error hL ha hl hs hh hd hn))

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Moment
section

/-! The initial hypothesis of H.3 for arbitrary exterior products, with the paper's radius. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}

open HaarFinalParam (cut cap)
variable {L : ℕ}
theorem cut_tight (hL : 240 ≤ L) (c : ℕ) :
    60*(cut L c + 1) ≤ L^(c+4) := by
  have h₁ : 1 ≤ L := by omega
  have h₂ : L^c ≤ L^(c+1) := Nat.pow_le_pow_right h₁ (by omega)
  have h₃ : L ≤ L^(c+1) := Nat.le_self_pow (by omega) _
  have h₄ : L^c + L + 2 ≤ 3 * L^(c+1) := by omega
  have h₅ : cut L c ≤ 3 * L^(c+3) := by
    apply (Nat.mul_le_mul_right (L^2) h₄).trans
    rw [mul_assoc, ← pow_add, show c+1+2 = c+3 by omega]
  have h₆ : 1 ≤ L^(c+3) := Nat.one_le_pow _ _ h₁
  calc
    _ ≤ 240 * L^(c+3) := by omega
    _ ≤ L * L^(c+3) := Nat.mul_le_mul_right _ hL
    _ = _ := by rw [← pow_succ']

theorem radius_bound (hL : 240 ≤ L) (hd : d ≤ cut L c+1) :
    (60*d:ℝ)^(48*d) ≤ (HaarFinalParam.radius L c ^ d) ^ 2 := by
  have h : 60*d ≤ L^(c+4) := (Nat.mul_le_mul_left 60 hd).trans (cut_tight hL c)
  rw [HaarFinalParam.radius,HaarFinalParam.power,mul_comm 24,pow_mul (L:ℝ)]
  change _ ≤ ((((L:ℝ)^(c+4))^24)^d)^2
  rw [← pow_mul (((L:ℝ)^(c+4))^24),← pow_mul ((L:ℝ)^(c+4)),
    show 24*(d*2) = 48*d by omega]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) _

variable [NeZero g] [NeZero r] {D : Design (g*r)}
theorem initial_moment (hL : 240 ≤ L) (hR : FullRegime (cut L c) D)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r) (dual : Bool)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) (d u : ℕ) (X : Word k l g r)
    (h : ExteriorFlow.Product (generators k l g r dual) d u X) (hd : d ≤ cut L c + 1) :
    Real.sqrt (∑ z, ∑ i, ∑ j, ‖X i j (seed dual D ψ z)‖^2) ≤
      Real.sqrt (2*((g*r:ℕ):ℝ)) * (HaarFinalParam.radius L c^d * g^u) := by
  have hr := HaarFinalParam.one_le_radius hL c
  have hr₀ : 0 ≤ HaarFinalParam.radius L c := zero_le_one.trans hr
  rw [← sum_rotate (fun i j z => ‖X i j (seed dual D ψ z)‖^2),← evaluate_energy]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  apply (h_one h hR hd hk hl ψ hψ).trans
  rw [mul_pow (HaarFinalParam.radius L c ^ d) ((g:ℝ)^u),← pow_mul (g:ℝ),
    mul_assoc (2 * ((g*r:ℕ):ℝ)),show 2*u = u*2 by omega]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (radius_bound hL hd) (by positivity)) (by positivity)

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Columns
section

/-! Column amplification with all design seeds retained. The action of a
monomial on the diagonal initial columns has precisely its matrix-entry
second moment, so that H.1 needs to provide only the latter estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.ExteriorFlow
open Finset HaarLoops
open HaarAction (Space)
variable {g r n d u m : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

def columns (φ : Fin n → W) : Space g r n W :=
  WithLp.toLp 2 fun z => WithLp.toLp 2 fun i => if i = z.2 then φ z.1 else 0

variable [FiniteDimensional ℂ W]

def lift (n : ℕ) : HaarAction.Mat g r W →ₐ[ℂ] Op (Space g r n W) where
  toFun X := LinearMap.toContinuousLinearMap (HaarAction.act n X)
  map_one' := by ext x : 1; change HaarAction.act n 1 x = _; rw [map_one]; rfl
  map_zero' := by ext x : 1; change HaarAction.act n 0 x = _; rw [map_zero]; rfl
  map_add' A B := by
    ext x : 1
    change HaarAction.act n (A+B) x = _
    rw [map_add]
    rfl
  map_mul' A B := by
    ext x : 1
    change HaarAction.act n (A*B) x = _
    rw [map_mul]
    rfl
  commutes' c := by
    ext x : 1
    change HaarAction.act n (algebraMap ℂ _ c) x = _
    rw [AlgHom.commutes]
    rfl

def Seed.lift (D : Seed (HaarAction.Mat g r W) g r) (n : ℕ) :
    Seed (Op (Space g r n W)) g r where
  data w := ExteriorFlow.lift (g:=g) (r:=r) (W:=W) n (D.data w)
  aux q := ExteriorFlow.lift (g:=g) (r:=r) (W:=W) n (D.aux q)
  num a := ExteriorFlow.lift (g:=g) (r:=r) (W:=W) n (D.num a)

variable {D : Seed (HaarAction.Mat g r W) g r}

theorem lift_pin (D : Seed (HaarAction.Mat g r W) g r)
    (n : ℕ) (X : HaarAction.Mat g r W) :
    lift (g:=g) (r:=r) (W:=W) n (D.pin X) = (D.lift n).pin (lift (g:=g) (r:=r) (W:=W) n X) := by
  simp only [Seed.pin,Seed.lift,map_sum,map_mul]

theorem Product.descend {X : Op (Space g r n W)} (h : Product (D.lift n) d u X) :
    ∃ Y, Product D d u Y ∧ lift (g:=g) (r:=r) (W:=W) n Y = X := by
  induction h with
  | empty => exact ⟨1,.empty,map_one _⟩
  | numerical a => exact ⟨D.num a,.numerical a,rfl⟩
  | data a => exact ⟨D.data a,.data a,rfl⟩
  | aux a => exact ⟨D.aux a,.aux a,rfl⟩
  | mul _ _ ih ih' =>
    obtain ⟨A,hA,rfl⟩ := ih
    obtain ⟨B,hB,rfl⟩ := ih'
    exact ⟨_,hA.mul hB,map_mul _ _ _⟩
  | pinch _ hu ih =>
    obtain ⟨A,hA,rfl⟩ := ih
    exact ⟨_,hA.pinch hu,lift_pin _ _ _⟩

theorem lift_entry (φ : Fin n → W) (X : HaarAction.Mat g r W)
    (z : Fin n × Alphabet g r) (i : Alphabet g r) :
    lift (g:=g) (r:=r) (W:=W) n X (columns φ) z i = X i z.2 (φ z.1) := by
  change HaarAction.act n X (columns φ) z i = _
  rw [HaarAction.act_entry,sum_eq_single_of_mem z.2 (mem_univ _)]
  · simp [columns]
  · intro y _ e
    simp [columns,e]

theorem lift_norm (φ : Fin n → W) (X : HaarAction.Mat g r W) :
    ‖lift (g:=g) (r:=r) (W:=W) n X (columns φ)‖ =
      Real.sqrt (∑ z, ∑ i, ∑ j, ‖X i j (φ z)‖^2) := by
  rw [← Real.sqrt_sq (norm_nonneg (lift (g:=g) (r:=r) (W:=W) n X (columns φ))),HaarAction.norm_sq,Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  simp only [lift_entry]

theorem lift_trace (φ : Fin n → W) (X : HaarAction.Mat g r W) (z : Fin n) :
    HaarAction.trace g r n W (lift (g:=g) (r:=r) (W:=W) n X (columns φ)) z = ∑ i, X i i (φ z) := by
  rw [HaarAction.trace_apply]
  exact sum_congr rfl fun i _ => lift_entry φ X _ _

end FourierSchur.ExteriorFlow

end
end

-- Exterior Flow Ready
section

/-! Converting the auxiliary/data moment estimates to the common
hypotheses of H.3. The diagonal trace estimate follows from the ordinary
matrix-entry estimate by Cauchy–Schwarz. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.ExteriorFlow
open Finset HaarLoops HaarFinalParam
open HaarAction (Space)
open HaarFlow (Bounded)
variable {g r n m L c : ℕ} {ρ : ℝ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {φ : Fin n → W} {D : Seed (HaarAction.Mat g r W) g r}

theorem lift_initial (hr : 1 ≤ ρ)
    (ha : ∀ d u X, Product D d u X → d ≤ m+1 →
      Real.sqrt (∑ z, ∑ i, ∑ j, ‖X i j (φ z)‖^2) ≤
        Real.sqrt (2*((g*r:ℕ):ℝ)) * (ρ^d * g^u)) :
    Initial (D.lift n) m ρ (observe (columns φ)) (HaarAction.trace g r n W) := by
  have h (p : Formula (D.lift n)) (hd : p.degree ≤ m+1) :
      ‖observe (columns φ) p.M‖ ≤ Real.sqrt (2*((g*r:ℕ):ℝ))*p.weight ρ := by
    obtain ⟨Y,hY,e⟩ := p.valid.descend
    rw [← e]
    exact (lift_norm φ Y).trans_le (ha _ _ Y hY hd)
  refine ⟨hr,h,fun p hd => ?_⟩
  refine (HaarAction.trace_bound _).trans ((mul_le_mul_of_nonneg_left
    (h p (by omega)) (Real.sqrt_nonneg _)).trans ?_)
  rw [← mul_assoc,← sq,Real.sq_sqrt (by positivity)]
  have hp : 0 ≤ ρ := zero_le_one.trans hr
  unfold Formula.weight
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp (le_self_pow₀ hr (by decide : 2 ≠ 0)) _)
      (by positivity)) (by positivity)

theorem lift_bound (n : ℕ) (X : HaarAction.Mat g r W)
    (hX : ∀ i j, Bounded (3*((g*r:ℕ):ℝ)) (X i j)) :
    Bounded (crude g r) (lift (g:=g) (r:=r) (W:=W) n X).toLinearMap := by
  intro x
  change ‖HaarAction.act n X x‖ ≤ _
  let A := Alphabet g r
  let M := 3*((g*r:ℕ):ℝ)
  have hm : 0 ≤ M := by unfold M; positivity
  have e : crude g r = Fintype.card A*M := by
    simp only [crude,A,Alphabet,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
      Nat.cast_ofNat,M]
  rw [e]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [HaarAction.norm_sq,mul_pow,HaarAction.norm_sq,mul_sum]
  refine sum_le_sum fun z _ => ?_
  calc
    _ ≤ ∑ _i : A, (Fintype.card A : ℝ) * (M^2 * ∑ j, ‖x z j‖^2) := by
      refine sum_le_sum fun i _ => ?_
      rw [HaarAction.act_entry]
      have hi : ‖∑ j, X i j (x z j)‖ ≤ ∑ j, M * ‖x z j‖ :=
        (norm_sum_le _ _).trans (sum_le_sum (fun j _ => hX i j _))
      refine (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans ?_
      have hs := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun j => M * ‖x z j‖)
      simpa only [card_univ,mul_pow,← mul_sum] using hs
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring

theorem lift_ready [NeZero g] [NeZero r] (hL : 240 ≤ L)
    (hn : D.num = HaarAction.num W)
    (hx : ∀ w i j, Bounded (3*((g*r:ℕ):ℝ)) (D.data w i j))
    (hc : ∀ q i j, Bounded (3*((g*r:ℕ):ℝ)) (D.aux q i j))
    (ha : ∀ d u X, Product D d u X → d ≤ cut L c + 1 →
      Real.sqrt (∑ z, ∑ i, ∑ j, ‖X i j (φ z)‖^2) ≤
        Real.sqrt (2*((g*r:ℕ):ℝ)) * (radius L c^d * g^u)) :
    Ready (D.lift n) (columns φ) (HaarAction.trace g r n W) L c := by
  refine ⟨lift_initial (one_le_radius hL c) ha,?_,fun w => lift_bound n _ (hx w),
    fun q => lift_bound n _ (hc q),?_⟩
  · intro a x
    change ‖HaarAction.act n (D.num a) x‖ ≤ _
    rw [hn,one_mul]
    exact HaarAction.num_bound n a x
  · intro x
    have h₀ : 1 ≤ 2*((g*r:ℕ):ℝ) := by
      have hp : 1 ≤ ((g*r:ℕ):ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ g*r)
      linarith
    refine (HaarAction.trace_bound _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (Real.sqrt_le_iff.mpr ⟨zero_le_one.trans h₀,le_self_pow₀ h₀ (by decide : 2 ≠ 0)⟩).trans (le_self_pow₀ h₀ (by decide : 2 ≠ 0))

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar On Data
section

/-! The data action on every alternating-register fiber. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}

variable {H X : Type} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem pair_right_one (D : Op H) (v : Fibers X H) (i : X) :
    pair D (1 : Fock.Op X) v i = D (v i) := by
  simp [pair_apply,Fock.act_one,Fock.basis,Finsupp.single_apply,ite_smul]

def onData (X H : Type) [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Op H →ₐ[ℂ] Module.End ℂ (Fibers X H) where
  toFun D := pair D 1
  map_one' := pair_one
  map_mul' D E := by rw [← pair_mul,one_mul]
  map_zero' := by
    apply LinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    simp [pair_right_one]
  map_add' D E := by
    apply LinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    simp [pair_right_one]
  commutes' z := by
    apply LinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    simp [Algebra.algebraMap_eq_smul_one,pair_right_one]

theorem onData_apply (D : Op H) (v : Fibers X H) (i : X) :
    onData X H D v i = D (v i) := pair_right_one D v i

theorem onData_bounded (D : Op H) {K : ℝ} (h : ‖D‖ ≤ K) (v : Fibers X H) :
    ‖onData X H D v‖ ≤ K * ‖v‖ := by
  have hk : 0 ≤ K := (norm_nonneg _).trans h
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,mul_sum]
  apply sum_le_sum
  intro i _
  rw [onData_apply,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) _

theorem onData_star [FiniteDimensional ℂ H] [CompleteSpace H] (D : Op H) :
    star (onData X H D) = onData X H (star D) := by
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_left,
    PiLp.inner_apply,PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by
    rw [onData_apply,onData_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow State
section

/-! Removing the extra alphabet and column indices in the physical
moment estimate. At each prefix the exact state sees exp(-itH) in
chronological order, including the retained seed register. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Finset
open HaarAction (Space)
variable {g r n : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [CompleteSpace W]
  {Ω : Seed (Op (Space g r n W)) g r} {M : ℝ}

def read (z : Fin n × Alphabet g r) (i : Alphabet g r) : Space g r n W →L[ℂ] W :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => x z i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

omit [CompleteSpace W] in
theorem scalar_action (K : Op W) (z : Fin n × Alphabet g r) (i : Alphabet g r)
    (x : Space g r n W) :
    lift (g:=g) (r:=r) (W:=W) n (Matrix.scalar _ K.toLinearMap) x z i = K (x z i) := by
  change HaarAction.act n _ x z i = _
  rw [HaarAction.act_entry,Matrix.scalar_apply,sum_eq_single_of_mem i (mem_univ _)]
  · rw [Matrix.diagonal_apply_eq]; rfl
  · intro j _ e
    rw [Matrix.diagonal_apply_ne _ e.symm,LinearMap.zero_apply]

theorem phase_action (K : Op W) (t : ℝ) (z : Fin n × Alphabet g r) (i : Alphabet g r)
    (x : Space g r n W) :
    phase (lift (g:=g) (r:=r) (W:=W) n (Matrix.scalar _ K.toLinearMap)) t x z i =
      phase K t (x z i) := by
  symm
  unfold phase
  refine OriginalAlphabet.exp_intertwine (read z i) _ _ ?_ x
  intro y
  rw [_root_.smul_apply,_root_.smul_apply,map_smul]
  exact congrArg ((t * Complex.I : ℂ) • ·) (scalar_action K z i y).symm

noncomputable def run (H : ℕ → Op W) (t : ℕ → ℝ) (x : W) : ℕ → W
  | 0 => x
  | i+1 => phase (H i) (-(t i)) (run H t x i)

def OnColumns (p : ℕ → Pulse Ω M) (H : ℕ → Op W) :=
  ∀ i, (p i).H = lift (g:=g) (r:=r) (W:=W) n (Matrix.scalar _ (H i).toLinearMap)

variable {p : ℕ → Pulse Ω M} {H : ℕ → Op W}

theorem prior_apply (hp : OnColumns p H) (t : ℕ → ℝ) (h : ℕ)
    (z : Fin n × Alphabet g r) (i : Alphabet g r) (x : Space g r n W) :
    star (prior p t h : Op (Space g r n W)) x z i = run H t (x z i) h := by
  induction h with
  | zero => rw [prior,Submonoid.coe_one,star_one,run]; rfl
  | succ j ih =>
    rw [prior,Submonoid.coe_mul,star_mul,mul_apply_eq_comp,run]
    change star (phase (p j).H (t j)) _ z i = _
    rw [phase_star (p j).self,hp j,phase_action,ih]

theorem prior_columns (hp : OnColumns p H) (t : ℕ → ℝ) (h : ℕ) (φ : Fin n → W) :
    star (prior p t h : Op (Space g r n W)) (columns φ) =
      columns (g:=g) (r:=r) (fun z => run H t (φ z) h) := by
  have hz : run H t 0 h = 0 := by
    induction h with
    | zero => rfl
    | succ j ih => rw [run,ih,map_zero]
  ext z i
  rw [prior_apply hp]
  by_cases e : i = z.2 <;> simp [columns,e,hz]

theorem trace_unitary (hp : OnColumns p H) (hh : ∀ i, IsSelfAdjoint (H i))
    (t : ℕ → ℝ) (h : ℕ) (x : Space g r n W) :
    ‖HaarAction.trace g r n W ((prior p t h : Op (Space g r n W)) x)‖ =
      ‖HaarAction.trace g r n W x‖ := by
  induction h generalizing x with
  | zero => rw [prior,Submonoid.coe_one]; rfl
  | succ j ih =>
    rw [prior,Submonoid.coe_mul,mul_apply_eq_comp,ih]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    refine sum_congr rfl fun z _ => ?_
    change ‖HaarAction.trace g r n W (phase (p j).H (t j) x) z‖^2 = _
    rw [hp j,HaarAction.trace_apply,HaarAction.trace_apply]
    simp only [phase_action,← map_sum,ContinuousLinearMap.norm_map_of_mem_unitary
      (phase_unitary _ (hh j) (t j))]

theorem actual_norm (hp : OnColumns p H) (hh : ∀ i, IsSelfAdjoint (H i))
    (t : ℕ → ℝ) (h : ℕ) (φ : Fin n → W) (X : HaarAction.Mat g r W) :
    ‖HaarAction.trace g r n W
      (pull (prior p t h) (lift (g:=g) (r:=r) (W:=W) n X) (columns φ))‖ =
      Real.sqrt (∑ z, ‖X.trace (run H t (φ z) h)‖^2) := by
  rw [pull,Unitary.conjStarAlgAut_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    trace_unitary hp hh,prior_columns hp]
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity),PiLp.norm_sq_eq_of_L2]
  exact sum_congr rfl fun z _ => by rw [lift_trace,Matrix.trace,LinearMap.sum_apply]; rfl

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Data
section

/-! Unscaled moved data units, the transposed normalized matrix and the common global bound. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}

open HaarPulse (collective collective_law collective_star moved moved_law moved_star)
open Collective (Independent UnitsLaw AdjointUnits bracket)

theorem data_entry (dual w : Bool) (i j : Alphabet g r) :
    dataWord k l g r dual w i j =
      onData (Register g r) (States k l g r)
        ((r:ℂ)⁻¹ • collective k l g r dual w (letterIndex j) (letterIndex i)) := by
  rw [dataWord,Matrix.of_apply,letter,rotated,Matrix.of_apply]
  have he := trivial_block (s:=g*r) (E:=Op (States k l g r))
    (HaarLoops.block k l (g*r) r dual w i.1 j.1) (finProdFinEquiv i.2) (finProdFinEquiv j.2)
  erw [he]
  simp only [HaarLoops.block,Matrix.of_apply,letters,Complex.ofReal_natCast]
  rfl

theorem data_bound [NeZero g] [NeZero r] (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (dual w : Bool) (i j : Alphabet g r) :
    HaarFlow.Bounded (3*((g*r:ℕ):ℝ)) ((generators k l g r dual).data w i j) := by
  change HaarFlow.Bounded _ (dataWord k l g r dual w i j)
  rw [data_entry]
  apply onData_bounded
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ r)
  have hn : (HaarPair.length k l w:ℝ) ≤ ((g*r:ℕ):ℝ)*r := by
    cases w
    · exact_mod_cast hk
    · exact_mod_cast hl
  have hh := (HaarPair.sectors k l (2*(g*r)) (g*r) w).full hr hn (w && dual)
  have he := block_entry (by positivity) hh.2.1 (letterIndex i) (letterIndex j)
  simpa only [collective,Complex.ofReal_natCast,Haar.wordMatrix,Matrix.transpose_apply,
    Matrix.of_apply] using reduce_scale (H:=States k l g r) he hr

scoped instance (priority := 1200) starEnd :
    StarRing (Module.End ℂ (W k l g r)) :=
  @LinearMap.instStarRingId ℂ (W k l g r) _ _ _ _

scoped instance (priority := 1200) starModuleEnd :
    StarModule ℂ (Module.End ℂ (W k l g r)) :=
  @LinearMap.instStarModuleId ℂ (W k l g r) _ _ _ _

variable (k l : ℕ) (dual w : Bool) (U : Haar.Group (2*(g*r)))

def movedData (i j : Alphabet g r) : Module.End ℂ (W k l g r) :=
  onData (Register g r) (States k l g r)
    (moved U (collective k l g r dual w) (letterIndex i) (letterIndex j))

theorem moved_law_data : UnitsLaw (movedData k l dual w U) := by
  intro i j x y
  have h := congrArg (onData (Register g r) (States k l g r))
    (moved_law U (collective_law k l g r dual w)
      (letterIndex i) (letterIndex j) (letterIndex x) (letterIndex y))
  have hi (a b : Alphabet g r) : letterIndex a = letterIndex b ↔ a = b := by
    simp [letterIndex,finProdFinEquiv.injective.eq_iff,Prod.ext_iff]
  by_cases hj : j = x <;> by_cases hy : y = i <;>
    simp only [movedData,bracket,hi,hj,hy,if_true,if_false,map_mul,map_sub,map_zero] at h ⊢ <;>
      exact h

theorem moved_adj_data : AdjointUnits (movedData k l dual w U) := by
  intro x y
  rw [movedData,movedData,onData_star,moved_star _ _ (collective_star k l dual w)]

theorem moved_other {w' : Bool} (h : w ≠ w') (i j x y : Alphabet g r) :
    Commute (movedData k l dual w U i j) ((generators k l g r dual).data w' x y) := by
  have hInd : Independent (collective k l g r dual w) (collective k l g r dual w') :=
    Haar.oriented_independent (HaarPair.different w w' h) _ _
  change Commute _ (dataWord k l g r dual w' x y)
  rw [data_entry,movedData]
  apply Commute.map
  apply Commute.smul_right
  unfold moved conjugateBlock
  apply Commute.sum_left
  intro a _
  apply Commute.smul_left
  apply Commute.sum_left
  intro b _
  exact (hInd _ _ _ _).smul_left _

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Expression
section

/-! Homogeneous trace expressions for Appendix I. The output of
one pinching may be reused as an unexposed auxiliary coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Collective
variable {g r d e u w : ℕ} {R : Type} [Ring R] [Algebra ℂ R]
variable {D : Seed (Mat g r R) g r} {X Y : Mat g r R}

/-- Numerical factors are free. Each pin removes one exposed letter. -/
inductive Expr (D : Seed (Mat g r R) g r) : ℕ → ℕ → Mat g r R → Prop
  | unit : Expr D 0 0 1
  | num (a : Numerical g r) : Expr D 0 0 (D.num a)
  | data (w : Bool) : Expr D 1 1 (D.data w)
  | aux (q : Bool) : Expr D 1 0 (D.aux q)
  | mul {d e u w : ℕ} {X Y : Mat g r R} :
      Expr D d u X → Expr D e w Y → Expr D (d+e) (u+w) (X*Y)
  | pin {d : ℕ} {X : Mat g r R} : Expr D d 1 X → Expr D d 0 (D.pin X)

theorem Expr.power (hx : Expr D 1 0 X) (i : ℕ) : Expr D i 0 (X^i) := by
  induction i with
  | zero => rw [pow_zero]; exact .unit
  | succ i ih => rw [pow_succ]; exact ih.mul hx

theorem Expr.allowed (h : Expr D d u X) : Product D d u X := by
  induction h with
  | unit => exact .empty
  | num a => exact .numerical a
  | data a => exact .data a
  | aux a => exact .aux a
  | mul _ _ ha hb => exact ha.mul hb
  | pin _ ha => exact ha.pinch le_rfl

theorem Expr.lifted {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {D : Seed (HaarAction.Mat g r W) g r}
    {X : HaarAction.Mat g r W} (h : Expr D d u X) (n : ℕ) :
    ∃ j, j+u ≤ 2*d ∧ Word (D.lift n) (start (D.lift n)) d u j
      (lift (g:=g) (r:=r) (W:=W) n X) := by
  induction h with
  | unit => rw [map_one]; exact ⟨0,le_rfl,.empty⟩
  | num b => exact ⟨0,le_rfl,.num b⟩
  | data w => exact ⟨1,le_rfl,.data w⟩
  | aux q => exact ⟨1,by decide,.aux q⟩
  | mul _ _ ha hb =>
    obtain ⟨i,hi,hx⟩ := ha
    obtain ⟨j,hj,hy⟩ := hb
    rw [map_mul]
    exact ⟨i+j,by omega,hx.mul hy⟩
  | pin _ ha =>
    obtain ⟨i,hi,hx⟩ := ha
    rw [lift_pin]
    exact ⟨i+1,by omega,hx.pin le_rfl⟩

/-- The coefficient bound is an l¹ sum over the displayed expression.
Identical terms do not have to be collected. -/
inductive Expansion (D : Seed (Mat g r R) g r) (d u : ℕ) : ℝ → Mat g r R → Prop
  | atom {X : Mat g r R} : Expr D d u X → Expansion D d u 1 X
  | zero : Expansion D d u 0 0
  | add {a b : ℝ} {X Y : Mat g r R} : Expansion D d u a X → Expansion D d u b Y →
      Expansion D d u (a+b) (X+Y)
  | neg {a : ℝ} {X : Mat g r R} : Expansion D d u a X → Expansion D d u a (-X)

variable {a b : ℝ}

theorem Expansion.sub (hx : Expansion D d u a X) (hy : Expansion D d u b Y) :
    Expansion D d u (a+b) (X-Y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem Expansion.right (hx : Expansion D d u a X) (hy : Expr D e w Y) :
    Expansion D (d+e) (u+w) a (X*Y) := by
  induction hx with
  | atom x => exact .atom (x.mul hy)
  | zero => rw [zero_mul]; exact .zero
  | add _ _ hx hy => rw [add_mul]; exact hx.add hy
  | neg _ h => rw [neg_mul]; exact h.neg

theorem Expansion.left (hy : Expansion D e w a Y) (hx : Expr D d u X) :
    Expansion D (d+e) (u+w) a (X*Y) := by
  induction hy with
  | atom y => exact .atom (hx.mul y)
  | zero => rw [mul_zero]; exact .zero
  | add _ _ hx hy => rw [mul_add]; exact hx.add hy
  | neg _ h => rw [mul_neg]; exact h.neg

theorem Expansion.pin (hx : Expansion D d 1 a X) :
    Expansion D d 0 a (D.pin X) := by
  induction hx with
  | atom x => exact .atom x.pin
  | zero => simp only [Seed.pin,mul_zero,zero_mul,Finset.sum_const_zero]; exact .zero
  | add _ _ hx hy =>
    have h := hx.add hy
    simpa only [Seed.pin,mul_add,add_mul,Finset.sum_add_distrib] using h
  | neg _ h => simpa only [Seed.pin,mul_neg,neg_mul,Finset.sum_neg_distrib] using h.neg

end FourierSchur.ExteriorFlow

end
end

-- Exterior Field Law
section

/-! Physical, unscaled group units have the adjoints and independence
needed for the two pulse channels. Their transpose divided by r is the
auxiliary matrix in the initial moment estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarTrace Finset Collective
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ}

open ExteriorFlow (group Blocks)

theorem field_adj (k l g r : ℕ) (q : Bool) : AdjointUnits (fieldUnits k l g r q) := by
  intro i j
  exact (fibersAux_star (H:=States k l g r) (rawFieldUnits q i j)).trans
    (congrArg (fibersAux _) (rawField_adj q i j))

theorem field_independent (k l g r : ℕ) {a b : Bool} (h : a ≠ b) :
    Independent (fieldUnits k l g r a) (fieldUnits k l g r b) :=
  fun i j u v => fibersAux_independent _ _ (rawField_independent h i j u v)

theorem field_commute (D : Op (States k l g r)) (q : Bool) (i j : Alphabet g r) :
    Commute (pair D 1) (fieldUnits k l g r q i j) := fibersAux_commute D _

theorem field_blocks (k l g r : ℕ) (q : Bool) : Blocks group (fieldUnits k l g r q) := by
  constructor
  · intro i j h
    rw [fieldUnits,(rawField_blocks q).outside _ _ h,map_zero]
  intro i j a b h
  have he := congrArg (fibersAux (States k l g r)) ((rawField_blocks q).law i j a b h)
  simpa only [bracket,fieldUnits,map_sub,map_mul,apply_ite (fibersAux _),map_zero] using he

theorem field_entry (k l g r : ℕ) (q : Bool) :
    ExteriorFlow.entry r (fieldUnits k l g r q) = fieldWord k l g r q := by
  apply Matrix.ext
  intro i j
  by_cases h : i.2.1 = j.2.1
  · simp only [ExteriorFlow.entry,Matrix.of_apply,HaarPulse.T,fieldUnits,rawFieldUnits,group,
      h,if_true,fieldWord,block,ExteriorSeed.slot,Bool.false_eq_true,if_false,ExteriorSeed.entry,
      ExteriorPulse.C,sectorUnits,rowOf]
    rw [← map_smul,fibersAux_apply]
  · simp [ExteriorFlow.entry,HaarPulse.T,fieldUnits,rawFieldUnits,group,fieldWord,h,Ne.symm h]

theorem field_moved (k l : ℕ) (dual w q : Bool) (U : Haar.Group (2*(g*r))) :
    Independent (movedData k l dual w U) (fieldUnits k l g r q) :=
  fun i j x y => field_commute
    (HaarPulse.moved U (HaarPulse.collective k l g r dual w) (letterIndex i) (letterIndex j)) q x y

theorem field_data (k l g r : ℕ) (dual w q : Bool) :
    Independent (fun i j => dataWord k l g r dual w i j) (fieldUnits k l g r q) :=
  fun i j x y => field_commute (letter k l 1 dual w i j) q x y

end FourierSchur.ExteriorHaar

end
end

-- Exterior Haar Regime
section

/-! The initial moment for rounded groups and promised capacities. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}

open HaarFinalParam (cut power bits)
variable {L K D j : ℕ} {a C : ℝ}

theorem grouped_sizes (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L)) :
    NeZero g ∧ NeZero r ∧ ((g*r:ℕ):ℝ) ≤ Real.exp ((a+1)*L) ∧
    (∀ m j : ℕ, j ≤ D → m ≤ K → m ≤ j*D → m ≤ g*r*r) := by
  obtain ⟨hm,hs,hcap⟩ := HaarDynamics.chosen_regime hL ha hD hg hr
  have hc := HaarFinalParam.cut_pos hL c
  exact ⟨⟨by intro hz; rw [hz,zero_mul] at hm; omega⟩,
    ⟨by intro hz; rw [hz,mul_zero] at hm; omega⟩,hs,hcap⟩

theorem grouped_regime [NeZero g] [NeZero r]
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    {dist : Haar.Design (g*r)} (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) :
    FullRegime (cut L c) dist := by
  obtain ⟨hm,hs,_⟩ := HaarDynamics.chosen_regime hL ha hD hg hr
  exact HaarFinalParam.full_regime hL hm hs hC hd

theorem grouped_initial (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D))
    {dist : Haar.Design (g*r)} (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero (g*r) := HaarDynamics.chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hj : j ≤ D) (hk : k ≤ K) (hl : l ≤ K) (hk' : k ≤ j*D) (hl' : l ≤ j*D)
    (dual : Bool) (ψ : States k l g r) (hψ : ‖ψ‖ = 1) (d u : ℕ) (X : Word k l g r)
    (h : ExteriorFlow.Product (generators k l g r dual) d u X) (hdm : d ≤ cut L c + 1) :
    Real.sqrt (∑ z, ∑ i, ∑ y, ‖X i y (seed dual dist ψ z)‖^2) ≤
      Real.sqrt (2*((g*r:ℕ):ℝ)) * (HaarFinalParam.radius L c^d * g^u) := by
  obtain ⟨hg₀,hr₀,_,hcap⟩ := grouped_sizes hg hr hL ha hD
  exact initial_moment hL (grouped_regime hg hr hL ha hD hC hd)
    (hcap k j hj hk hk') (hcap l j hj hl hl') dual ψ hψ d u X h hdm

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Physical
section

/-! Matrix expressions at a physical pulse in the moving basis. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Collective Finset
variable {g r : ℕ} {R : Type} [Ring R] [Algebra ℂ R] {D : Seed (Mat g r R) g r}

structure Physical (D : Seed (Mat g r R) g r) where
  w : Bool
  q : Bool
  a : Numerical g r
  b : Numerical g r
  A : Alphabet g r → Alphabet g r → R
  B : Alphabet g r → Alphabet g r → R
  law : UnitsLaw A
  blocks : Blocks group B
  independent : Independent A B
  undo : D.num b * D.num a = 1
  source : entry r A = D.num a * D.data w * D.num b
  auxiliaries : entry r B = D.aux q
  numerical : ∀ i, D.num i = num R i
  other : ∀ i, i ≠ w → Commute (Matrix.scalar _ (coupling r A B)) (D.data i)
  idle : ∀ i, i ≠ q → Commute (Matrix.scalar _ (coupling r A B)) (D.aux i)

namespace Physical
variable (p : Physical D)

def H := coupling r p.A p.B
def S : Mat g r R := Matrix.scalar _ p.H
def X := entry r p.A
def C := entry r p.B
def P := D.pin p.X

theorem lawX : Commute (p.S+p.C) p.X := on_data r p.law p.independent

theorem pinned_eq : pinch group p.X = p.P :=
  by simp only [diagonal_pin,P,Seed.pin,p.numerical,proj_matrix]

theorem lawP : Commute (p.S+p.C) p.P := by
  rw [← p.pinned_eq]
  exact pin_commute (auxiliary_support r p.blocks.outside) p.lawX

theorem lawC : Commute (p.S+p.P) p.C := by
  rw [← p.pinned_eq]
  exact on_auxiliary r p.blocks p.independent

theorem scalar (i : Numerical g r) : Commute p.S (D.num i) := by
  rw [p.numerical]
  exact scalar_num _ _

theorem exprX : Expr D 1 1 p.X := by
  rw [X,p.source]
  exact ((Expr.num p.a).mul (Expr.data _)).mul (Expr.num _)

theorem exprC : Expr D 1 0 p.C := by
  rw [C,p.auxiliaries]
  exact .aux _

theorem exprP : Expr D 1 0 p.P := p.exprX.pin

theorem moving : D.data p.w = D.num p.b * p.X * D.num p.a := by
  rw [X,p.source]
  simp only [mul_assoc,← mul_assoc (D.num p.b) (D.num p.a),p.undo,one_mul,mul_one]

theorem hamiltonian [NeZero r] : p.H = (r:ℂ) • (p.X*p.C).trace := by
  simp only [H,coupling,Collective.J,X,C,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    entry,Matrix.of_apply,HaarPulse.T,smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [smul_mul_assoc,smul_smul,mul_inv_cancel₀ (by exact_mod_cast NeZero.ne r),one_smul]

end Physical
end FourierSchur.ExteriorFlow

end
end

-- Exterior Field Ready
section

/-! Uniform full-space bound in the normalization of the moving frame. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarTrace Finset Collective
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ}

open HaarFlow (Bounded)

theorem field_bound_exact (k l g r : ℕ) [NeZero r] (q : Bool) (i j : Alphabet g r) :
    Bounded (E:=W k l g r) (r:ℝ) (fieldWord k l g r q i j) := by
  intro x
  rw [← field_entry,ExteriorFlow.entry,Matrix.of_apply,HaarPulse.T,LinearMap.smul_apply,
    norm_smul,norm_inv,Complex.norm_natCast]
  have h : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  apply (mul_le_mul_of_nonneg_left (field_unit_bound k l g r q j i x)
    (inv_nonneg.mpr (Nat.cast_nonneg r))).trans
  rw [← mul_assoc,← mul_assoc,inv_mul_cancel₀ h,one_mul]

theorem field_bound (k l : ℕ) [NeZero g] [NeZero r] (dual q : Bool) (i j : Alphabet g r) :
    Bounded (3*((g*r:ℕ):ℝ)) ((generators k l g r dual).aux q i j) := by
  intro x
  have hg : (1:ℝ) ≤ g := by exact_mod_cast (NeZero.one_le : 1 ≤ g)
  apply (field_bound_exact k l g r q i j x).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Nat.cast_mul,← mul_assoc]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Bracket
section

/-! All iterated brackets for the exterior coupling. Each active entry
splits into two signed products, preserving the exposed data count. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Collective Finset
variable {g r d u : ℕ} {R : Type} [Ring R] [Algebra ℂ R] {D : Seed (Mat g r R) g r}
  {X Y : Mat g r R}

omit [Algebra ℂ R] in
theorem comm_from_law {H X Y : R} (h : Commute (H+Y) X) :
    bracket H X = X*Y-Y*X := by
  have e := h.eq
  rw [add_mul,mul_add] at e
  rw [bracket,sub_eq_sub_iff_add_eq_add]
  exact e.trans (add_comm _ _)

omit [Algebra ℂ R] in
theorem bracket_sandwich {H A B : R} (ha : Commute H A) (hb : Commute H B) (X : R) :
    bracket H (A*X*B) = A*bracket H X*B := by
  rw [bracket,bracket,mul_sub,sub_mul]
  simp only [mul_assoc]
  rw [← mul_assoc H A,ha.eq,← hb.eq]
  simp only [mul_assoc]

theorem empty_two {H : Mat g r R} (hx : Expr D d u X) (h : Commute H X) :
    Expansion D (d+1) u (1+1) (bracket H X) := by
  have e := Expansion.atom (hx.mul (Expr.aux false))
  rw [show bracket H X = X * D.aux false - X * D.aux false by
    rw [bracket,h.eq,sub_self,sub_self]]
  exact e.sub e

namespace Physical
variable (p : Physical D)

theorem on_word (w : Bool) : Expansion D 2 1 (1+1) (bracket p.S (D.data w)) := by
  by_cases hw : w = p.w
  · subst w
    rw [p.moving,bracket_sandwich (p.scalar _) (p.scalar _),comm_from_law p.lawX]
    have e := (Expansion.atom (p.exprX.mul p.exprC)).sub (Expansion.atom (p.exprC.mul p.exprX))
    exact (e.left (.num _)).right (.num _)
  · exact empty_two (.data w) (p.other w hw)

theorem on_array (q : Bool) : Expansion D 2 0 (1+1) (bracket p.S (D.aux q)) := by
  by_cases hq : q = p.q
  · subst q
    rw [← p.auxiliaries,← show p.C = entry r p.B from rfl,comm_from_law p.lawC]
    exact (Expansion.atom (p.exprC.mul p.exprP)).sub (Expansion.atom (p.exprP.mul p.exprC))
  · exact empty_two (.aux q) (p.idle q hq)

theorem pin_comm (X : Mat g r R) : bracket p.S (D.pin X) = D.pin (bracket p.S X) := by
  rw [Seed.pin,Seed.pin,bracket_sum_right]
  exact sum_congr rfl fun i _ => bracket_sandwich (p.scalar _) (p.scalar _) X

theorem expand (hx : Expr D d u X) :
    Expansion D (d+1) u (2*d) (bracket p.S X) := by
  induction hx with
  | unit =>
    simp only [bracket,mul_one,one_mul,sub_self,Nat.cast_zero,mul_zero]
    exact .zero
  | num i =>
    rw [bracket,(p.scalar i).eq,sub_self,Nat.cast_zero,mul_zero]
    exact .zero
  | data w => rw [Nat.cast_one,mul_one,← one_add_one_eq_two]; exact p.on_word w
  | aux q => rw [Nat.cast_one,mul_one,← one_add_one_eq_two]; exact p.on_array q
  | @mul d e u w A B ha hb ia ib =>
    have hm : bracket p.S (A*B) = bracket p.S A * B + A * bracket p.S B := by
      unfold bracket
      noncomm_ring
    have h₁ := ia.right hb
    have h₂ := ib.left ha
    rw [show d+1+e=d+e+1 by omega] at h₁
    rw [← Nat.add_assoc] at h₂
    rw [hm,Nat.cast_add,mul_add]
    exact h₁.add h₂
  | pin _ ih => rw [pin_comm]; exact ih.pin

theorem expand_sum {a : ℝ} (h : Expansion D d u a X) :
    Expansion D (d+1) u (2*d*a) (bracket p.S X) := by
  induction h with
  | atom h => rw [mul_one]; exact p.expand h
  | zero => simp only [mul_zero,bracket,zero_mul,sub_self]; exact .zero
  | add _ _ ih ih' =>
    rw [mul_add]
    convert ih.add ih' using 1
    simp only [bracket,mul_add,add_mul]
    abel
  | neg _ ih =>
    convert ih.neg using 1
    simp only [bracket,mul_neg,neg_mul]
    abel

end Physical
end FourierSchur.ExteriorFlow

end
end

-- Exterior Field Groups
section

/-! Group decomposition in the very same space used for the moment bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarTrace Finset Collective
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ}

open ExteriorPulse (Row)
open ExteriorFlow (coupling group)

def lettersByGroup (g r : ℕ) : Fin g × Row r ≃ Alphabet g r where
  toFun e := Sum.elim (fun i => (0,e.1,i)) (fun i => (1,e.1,i)) e.2
  invFun x := (group x,rowOf x)
  left_inv := by rintro ⟨γ,i|i⟩ <;> rfl
  right_inv := by rintro ⟨z,γ,i⟩; fin_cases z <;> rfl

abbrev Family (k l g r : ℕ) :=
  Alphabet g r → Alphabet g r → Module.End ℂ (W k l g r)

def localData (A : Family k l g r) (γ : Fin g) (i j : Row r) :=
  A (lettersByGroup g r (γ,i)) (lettersByGroup g r (γ,j))

def localField (k l r : ℕ) (q : Bool) (γ : Fin g) (i j : Row r) :=
  fibersAux (States k l g r) (sectorUnits (q,γ) i j)

theorem group_letter (γ : Fin g) (i : Row r) :
    group (lettersByGroup g r (γ,i)) = γ :=
  congrArg Prod.fst ((lettersByGroup g r).symm_apply_apply (γ,i))

theorem row_letter (γ : Fin g) (i : Row r) :
    rowOf (lettersByGroup g r (γ,i)) = i :=
  congrArg Prod.snd ((lettersByGroup g r).symm_apply_apply (γ,i))

theorem in_group (k l : ℕ) (q : Bool) (γ η : Fin g) (i j : Row r) :
    fieldUnits k l g r q (lettersByGroup g r (γ,i)) (lettersByGroup g r (η,j)) =
      if γ = η then localField k l r q γ i j else 0 := by
  simp only [fieldUnits,rawFieldUnits,group_letter,row_letter,localField]
  split <;> simp

def groupTerm (A : Family k l g r) (q : Bool) (γ : Fin g) :=
  (r:ℂ)⁻¹ • swapSum (localData A γ) (localField k l r q γ)

theorem split_groups (A : Family k l g r) (q : Bool) :
    coupling r A (fieldUnits k l g r q) = ∑ γ, groupTerm A q γ := by
  unfold coupling J
  rw [← Equiv.sum_comp (lettersByGroup g r),Fintype.sum_prod_type]
  refine sum_congr rfl fun γ _ => ?_
  conv_rhs => rw [groupTerm,swapSum,sum_comm,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (lettersByGroup g r),Fintype.sum_prod_type,sum_eq_single_of_mem γ
    (mem_univ _)]
  · simp only [HaarPulse.T,in_group,if_true,localData,mul_smul_comm,smul_sum]
  intro η _ h
  simp [HaarPulse.T,in_group,h]

theorem split_dual_group (A : Family k l g r) (q : Bool) (γ : Fin g) :
    groupTerm (dual A) q γ =
      -(r:ℂ)⁻¹ • contractSum (localData A γ) (localField k l r q γ) := by
  simp only [groupTerm,swapSum,contractSum,localData,dual,neg_mul,neg_smul,
    sum_neg_distrib,smul_neg]
  rw [sum_comm]

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow List
section

/-! Trace expansion and absolute coefficient count for (7.7). -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Collective Finset
variable {g r : ℕ} {R : Type} [Ring R] [Algebra ℂ R] {D : Seed (Mat g r R) g r}

noncomputable def nested (q : Physical D) : List (Physical D) → R
  | [] => q.H
  | p::ps => bracket p.H (nested q ps)

noncomputable def terms (q : Physical D) : List (Physical D) → Mat g r R
  | [] => q.X*q.C
  | p::ps => bracket p.S (terms q ps)

theorem scalar_trace (H : R) (X : Mat g r R) :
    bracket H X.trace = (bracket (Matrix.scalar _ H) X).trace := by
  simp only [bracket,Matrix.trace,Matrix.diag_apply,Matrix.scalar_apply,Matrix.sub_apply,
    Matrix.mul_diagonal,Matrix.diagonal_mul,sum_sub_distrib,mul_sum,sum_mul]

theorem nested_trace [NeZero r] (q : Physical D) (ps : List (Physical D)) :
    nested q ps = (r:ℂ) • (terms q ps).trace := by
  induction ps with
  | nil => exact q.hamiltonian
  | cons p ps ih =>
    rw [nested,terms,ih,HaarQuadrature.br_scale,scalar_trace]
    rfl

theorem terms_estimate (q : Physical D) (ps : List (Physical D)) :
    Expansion D (ps.length+2) 1 ((2:ℝ)^ps.length * (ps.length+1).factorial) (terms q ps) := by
  induction ps with
  | nil =>
    rw [List.length_nil,pow_zero,Nat.zero_add,Nat.factorial_one,Nat.cast_one,one_mul,terms]
    exact .atom (q.exprX.mul q.exprC)
  | cons p ps ih =>
    rw [List.length_cons,terms]
    have hc : (2:ℝ)^(ps.length+1)*((ps.length+1+1).factorial:ℝ) =
        2*((ps.length+2:ℕ):ℝ) * (2^ps.length * (ps.length+1).factorial) := by
      rw [Nat.factorial_succ (ps.length+1),Nat.cast_mul,pow_succ]
      ring
    rw [hc]
    exact p.expand_sum ih

theorem terms_count (k : ℕ) :
    (2:ℝ)^k * (k+1).factorial ≤ (4:ℝ)^(k+1) * (k+1).factorial := by
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4) k).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))

end FourierSchur.ExteriorFlow

end
end

-- Exterior Field Groups Commute
section

/-! Different physical groups commute on arbitrary input states. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarTrace Finset Collective
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ}

open ExteriorPulse (Row)
open ExteriorFlow (group)
variable {γ η : Fin g} {A : Family k l g r} {q : Bool}

theorem local_data_independent (ha : UnitsLaw A) (h : γ ≠ η) :
    Independent (localData A γ) (localData A η) := by
  have hne (i j : Row r) : lettersByGroup g r (γ,i) ≠ lettersByGroup g r (η,j) :=
    fun he => h (congrArg Prod.fst ((lettersByGroup g r).injective he))
  intro i j u v
  apply sub_eq_zero.mp
  change bracket _ _ = 0
  unfold localData
  rw [ha _ _ _ _,if_neg (hne j u),if_neg (Ne.symm (hne i v)),sub_zero]

theorem local_field_independent (k l r : ℕ) (q : Bool) (h : γ ≠ η) :
    Independent (localField k l r q γ) (localField k l r q η) :=
  fun i j u v => fibersAux_independent _ _
    (sector_independent (fun he => h (congrArg Prod.snd he)) i j u v)

theorem cross_independent (hi : Independent A (fieldUnits k l g r q)) (γ η : Fin g) :
    Independent (localData A γ) (localField k l r q η) := by
  intro i j u v
  have h := hi (lettersByGroup g r (γ,i)) (lettersByGroup g r (γ,j))
    (lettersByGroup g r (η,u)) (lettersByGroup g r (η,v))
  rwa [in_group,if_pos rfl] at h

theorem group_commute (ha : UnitsLaw A) (hi : Independent A (fieldUnits k l g r q))
    (h : γ ≠ η) : Commute (groupTerm A q γ) (groupTerm A q η) := by
  unfold groupTerm swapSum
  refine Commute.smul_left ?_ _ |>.smul_right _
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ =>
    Commute.sum_right _ _ _ fun u _ => Commute.sum_right _ _ _ fun v _ => ?_
  exact ((local_data_independent ha h j i v u).mul_right
    (cross_independent hi γ η j i u v)).mul_left
    ((cross_independent hi η γ v u i j).symm.mul_right
      (local_field_independent k l r q h i j u v))

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Theorem
section

/-! Both H.3 moment bounds at a common physical exterior prefix.
The alternating initial estimate enters only through Ready. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Finset HaarFinalParam FockUnitary
variable {g r n d u h L c : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [CompleteSpace W]
  {D : Seed (HaarAction.Mat g r W) g r} {φ : Fin n → W}
  {p : ℕ → Pulse (D.lift n) (crude g r)} {H : ℕ → Op W} {t : ℕ → ℝ}
  {a b : ℝ} {X : HaarAction.Mat g r W}

def measured (H : ℕ → Op W) (t : ℕ → ℝ) (h : ℕ) (φ : Fin n → W) :
    Module.End ℂ W →ₗ[ℂ] Multi (Fin n) W where
  toFun Y := WithLp.toLp 2 fun z => Y (run H t (φ z) h)
  map_add' _ _ := by ext z; rfl
  map_smul' _ _ := by ext z; rfl

variable [NeZero g] [NeZero r]

theorem norm_expression (hp : OnColumns p H) (hH : ∀ i, IsSelfAdjoint (H i))
    (hi : Ready (D.lift n) (columns φ) (HaarAction.trace g r n W) L c)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hl : 80*a+1 ≤ L) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (ht : ∀ i < h, |t i| ≤ duration L c)
    (hd : d ≤ 2*L+2) (hw : Expr D d u X) :
    ‖measured H t h φ X.trace‖ ≤ 2*((g*r:ℕ):ℝ) * ((2*radius L c^2)^d * (g:ℝ)^u) + 1 := by
  obtain ⟨j,hj,hx⟩ := hw.lifted n
  have hy := trace_bound p t hi hL ha hl hs hh ht hd (show j ≤ 2*d by omega) hx
  rw [actual_norm hp hH] at hy
  rw [← Real.sqrt_sq (norm_nonneg (measured H t h φ X.trace)),PiLp.norm_sq_eq_of_L2]
  exact hy.trans (add_le_add le_rfl (Real.exp_le_one_iff.mpr (by simp)))

omit [FiniteDimensional ℂ W] [CompleteSpace W] [NeZero g] [NeZero r] in
theorem norm_expansion (M : ℝ) (Y : Module.End ℂ W →ₗ[ℂ] Multi (Fin n) W)
    (hw : ∀ Z, Expr D d u Z → ‖Y Z.trace‖ ≤ M)
    (hx : Expansion D d u b X) : ‖Y X.trace‖ ≤ b*M := by
  induction hx with
  | atom x => rw [one_mul]; exact hw _ x
  | zero => simp
  | add _ _ ih ih' =>
    rw [Matrix.trace_add,map_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add ih ih')
  | neg _ ih => rw [Matrix.trace_neg,map_neg,norm_neg]; exact ih

theorem bracket_moment (hp : OnColumns p H) (hH : ∀ i, IsSelfAdjoint (H i))
    (hi : Ready (D.lift n) (columns φ) (HaarAction.trace g r n W) L c)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hl : 80*a+1 ≤ L) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (ht : ∀ i < h, |t i| ≤ duration L c)
    (q : Physical D) (ps : List (Physical D)) (hj : ps.length+1 ≤ L+1) :
    ‖measured H t h φ (nested q ps)‖ ≤
      Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^(ps.length+1) := by
  rw [nested_trace,map_smul,norm_smul,Complex.norm_natCast]
  let B := 2*((g*r:ℕ):ℝ) * ((2*radius L c^2)^(ps.length+2) * (g:ℝ)^1) + 1
  have h := norm_expansion B (measured H t h φ)
    (fun Z hZ => norm_expression hp hH hi hL ha hl hs hh ht (by omega) hZ)
    (terms_estimate q ps)
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r)).trans ?_
  rw [← mul_assoc]
  refine le_trans ?_ (bracket_sum (j:=ps.length+1) hL ha hs (by omega) hj)
  rw [mul_assoc (r:ℝ) (4^(ps.length+1))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (terms_count ps.length) (Nat.cast_nonneg r)) (by unfold B; positivity)

theorem data_moment (hp : OnColumns p H) (hH : ∀ i, IsSelfAdjoint (H i))
    (hi : Ready (D.lift n) (columns φ) (HaarAction.trace g r n W) L c)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hl : 80*a+1 ≤ L) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (ht : ∀ i < h, |t i| ≤ duration L c)
    (q : Physical D) :
    ‖measured H t h φ ((pinch group q.X)^(2*L)).trace‖ ≤
      Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^L := by
  rw [q.pinned_eq]
  apply (norm_expression hp hH hi hL ha hl hs hh ht (by omega) (q.exprP.power (2*L))).trans
  simpa only [one_mul] using (even_sum hL ha hs).2

end FourierSchur.ExteriorFlow

end
end

-- Exterior Field Groups Dual
section

/-! The contragredient pulse uses the conjugate change of basis.
This accounts for the sign and transpose before reducing it to a swap. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarTrace Finset Collective
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ}

open ExteriorFlow (coupling)
open HaarPulse (moved collective)

theorem moved_dual {s : ℕ} {E : Type} [NormedRing E] [NormedAlgebra ℂ E]
    (U : Haar.Group s) (A : Fin s → Fin s → E) :
    moved U (dual A) = dual (moved (Matrix.UnitaryGroup.map_star U) A) := by
  funext i j
  simp only [moved,dual,conjugateBlock,Matrix.UnitaryGroup.map_star,Matrix.map_apply,
    star_star,smul_sum,smul_neg,sum_neg_distrib]
  rw [sum_comm]
  exact congrArg Neg.neg (sum_congr rfl fun x _ =>
    sum_congr rfl fun y _ => smul_comm _ _ _)

theorem moved_data_dual (k l : ℕ) (U : Haar.Group (2*(g*r))) :
    movedData k l true true U =
      dual (movedData k l false true (Matrix.UnitaryGroup.map_star U)) := by
  funext i j
  simp only [movedData,collective,oriented,Bool.true_and,if_true]
  rw [moved_dual,dual,dual,map_neg]
  rfl

def groupInteraction (k l : ℕ) (d w q : Bool) (U : Haar.Group (2*(g*r))) (γ : Fin g) :=
  if w && d then
    -(r:ℂ)⁻¹ • contractSum
      (localData (movedData k l false w (Matrix.UnitaryGroup.map_star U)) γ)
      (localField k l r q γ)
  else
    (r:ℂ)⁻¹ • swapSum (localData (movedData k l false w U) γ) (localField k l r q γ)

theorem groupInteraction_eq (k l : ℕ) (d w q : Bool) (U : Haar.Group (2*(g*r)))
    (γ : Fin g) :
    groupInteraction k l d w q U γ = groupTerm (movedData k l d w U) q γ := by
  cases w <;> cases d
  · rfl
  · rfl
  · rfl
  · rw [moved_data_dual,split_dual_group]
    rfl

theorem grouped_coupling (k l : ℕ) (d w q : Bool) (U : Haar.Group (2*(g*r))) :
    coupling r (movedData k l d w U) (fieldUnits k l g r q) =
      ∑ γ, groupInteraction k l d w q U γ := by
  simp only [split_groups,groupInteraction_eq]

theorem grouped_commute (k l : ℕ) (d w q : Bool) (U : Haar.Group (2*(g*r))) :
    Pairwise (fun γ η => Commute (groupInteraction k l d w q U γ)
      (groupInteraction k l d w q U η)) := by
  intro γ η h
  rw [groupInteraction_eq,groupInteraction_eq]
  exact group_commute (moved_law_data k l d w U) (field_moved k l d w q U) h

end FourierSchur.ExteriorHaar

end
end
