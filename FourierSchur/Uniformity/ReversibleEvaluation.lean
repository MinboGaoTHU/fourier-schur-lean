import FourierSchur.Interactions.PhaseLogCalls
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import FourierSchur.Fourier.BinaryTransform
import FourierSchur.Synthesis.DenseLibrary
import FourierSchur.HarmonicAnalysis.HermiteState
import FourierSchur.Fourier.DiscreteKernel
import Mathlib.Data.Matrix.Block
import FourierSchur.CircuitPrimitives.CFourBlocks
import Mathlib.Data.Finset.Sort
import FourierSchur.HarmonicAnalysis.Oscillator
import Mathlib.Data.Nat.Factorial.Basic
import FourierSchur.RepresentationTheory.TableauTransposition
import FourierSchur.Foundations.GateBounds
import FourierSchur.QueryCircuits.QueryKeyBase
import FourierSchur.Uniformity.GeneratedCircuits

-- Exterior Power Moment Array
section

/-! The logarithmic rewriting of the determinant moment generating
function. The trace-log is the sum of scalar logarithms with algebraic
multiplicity. Every principal minor is nonzero near the origin. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.ExteriorPowerMoment.Minor
open Matrix Finset Filter
open scoped Classical Matrix.Norms.L2Operator Topology
variable {r d : ℕ} {G : Type} [Fintype G] [DecidableEq G]

def traceLog (A : Mat r) : ℂ := (A.charpoly.roots.map Complex.log).sum

theorem exp_sum_logs (s : Multiset ℂ) (h : s.prod ≠ 0) :
    Complex.exp (s.map Complex.log).sum = s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons] at h
    rw [Multiset.map_cons,Multiset.sum_cons,Complex.exp_add,
      Complex.exp_log (left_ne_zero_of_mul h),ih (right_ne_zero_of_mul h),Multiset.prod_cons]

theorem exp_traceLog (A : Mat r) (h : A.det ≠ 0) : Complex.exp (traceLog A) = A.det := by
  rw [Matrix.det_eq_prod_roots_charpoly] at h ⊢
  exact exp_sum_logs _ h

def logarithmic (f : Fin r → Fin d) (U : G → Mat d) : ℂ :=
  Complex.exp ((r : ℂ) * ∑ g, traceLog ((U g).submatrix f f))

def Regular (f : Fin r → Fin d) (U : G → Mat d) : Prop :=
  ∀ g, ((U g).submatrix f f).det ≠ 0

omit [DecidableEq G] in
theorem logarithmic_eq (f : Fin r → Fin d) {U : G → Mat d} (h : Regular f U) :
    logarithmic f U = character f U := by
  rw [logarithmic,mul_sum,Complex.exp_sum]
  exact prod_congr rfl fun g _ => by rw [Complex.exp_nat_mul,exp_traceLog _ (h g)]

omit [Fintype G] [DecidableEq G] in
theorem one_regular (f : Fin r → Fin d) (hf : Function.Injective f) :
    Regular f (1 : G → Mat d) := by
  intro g
  have ho : (1 : Mat d).submatrix f f = 1 := by
    ext i j; simp [Matrix.one_apply,hf.eq_iff]
  rw [Pi.one_apply,ho,Matrix.det_one]
  exact one_ne_zero

theorem open_regular (f : Fin r → Fin d) {U : G → Mat d} (h : Regular f U)
    (w : ℂ) (e : Label G d) : ∀ᶠ t in 𝓝 (0:ℂ), Regular f (vary w e U t) := by
  unfold Regular
  apply eventually_all.mpr
  intro g
  by_cases hg : g = e.1
  · subst g
    have hc : Continuous (evolve w e.2.1 e.2.2 (U e.1)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact ((hasDerivAt_exp_smul_const
        (w • (Matrix.single e.2.1 e.2.2 1 : Mat d)) t).mul_const (U e.1)).continuousAt
    simp only [vary,Function.update_self]
    apply ((hc.matrix_submatrix f f).matrix_det.continuousAt).eventually_ne
    rw [initial]
    exact h _
  · exact Eventually.of_forall fun t => by rw [vary,Function.update_of_ne hg]; exact h _

theorem mixed_local (f : Fin r → Fin d) {U : G → Mat d} (h : Regular f U)
    (w : ℂ) (L : List (Label G d)) (F H : (G → Mat d) → ℂ)
    (he : ∀ V, Regular f V → F V = H V) : mixed w L F U = mixed w L H U := by
  induction L generalizing F H with
  | nil => exact he U h
  | cons e L ih =>
    rw [mixed,mixed]
    apply ih
    intro V hv
    exact EventuallyEq.deriv_eq ((open_regular f hv w e).mono fun t ht => he _ ht)

theorem logarithmic_coefficient (f : Fin r → Fin d) (hf : Function.Injective f)
    (w : ℂ) (L : List (Label G d)) :
    mixed w L (logarithmic f) 1 = mixed w L (character f) 1 :=
  mixed_local f (one_regular f hf) w L _ _ fun _ h => logarithmic_eq _ h

end FourierSchur.ExteriorPowerMoment.Minor

end
end

-- Exterior Power Moment Port
section

/-! Embedding a normalized auxiliary wavefunction on the word register
carrying both the data and the physical auxiliary sites. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.ExteriorPowerMoment.Port
open Finset
open scoped Classical
variable {G W : Type} [Fintype G] [DecidableEq G] [Fintype W] [DecidableEq W] {r : ℕ}

abbrev Addresses (W G : Type) (r : ℕ) := W ⊕ (G × Fin (r*r))
abbrev Letters (G : Type) (r : ℕ) := G × Fin (r+r)
abbrev Basis (G : Type) (r : ℕ) := G × Fin (r*r) → Fin (r+r)
abbrev H (G : Type) [Fintype G] [DecidableEq G] (r : ℕ) :=
  Minor.State G (r*r) (r+r)
abbrev Joint (W G : Type) [Fintype G] [DecidableEq G] [Fintype W] [DecidableEq W]
    (r : ℕ) := EuclideanSpace ℂ (Addresses W G r → Letters G r)
abbrev JointWord (W G : Type) (r : ℕ) := Addresses W G r → Letters G r

def tag (w : W → Letters G r) (x : Basis G r) : JointWord W G r :=
  Sum.elim w (fun gp => (gp.1,x gp))

def read (z : JointWord W G r) : Basis G r := fun gp => (z (.inr gp)).2

omit [Fintype G] [DecidableEq G] [Fintype W] [DecidableEq W] in
theorem read_tag (w : W → Letters G r) (x : Basis G r) : read (tag w x) = x := rfl

omit [Fintype G] [DecidableEq G] [Fintype W] [DecidableEq W] in
theorem tag_injective (w : W → Letters G r) : Function.Injective (tag w) :=
  Function.LeftInverse.injective (g:=read) (read_tag w)

omit [Fintype G] [Fintype W] in
theorem tag_update (w : W → Letters G r) (x : Basis G r) (g : G)
    (p : Fin (r*r)) (i : Fin (r+r)) :
    Function.update (tag w x) (.inr (g,p)) (g,i) =
      tag w (Function.update x (g,p) i) := by
  funext a
  cases a with
  | inl a => simp [tag]
  | inr a =>
    by_cases e : a = (g,p)
    · subst a; simp [tag]
    · simp [tag,e]

def inject (V : H G r) (w : W → Letters G r) : Joint W G r :=
  WithLp.toLp 2 fun z => if tag w (read z) = z then V (read z) else 0

def slice (w : W → Letters G r) (F : Joint W G r) : H G r :=
  WithLp.toLp 2 fun x => F (tag w x)

variable (V : H G r)

theorem slice_vacuum (w : W → Letters G r) : slice w (inject V w) = V := by
  apply PiLp.ext
  intro x
  simp [slice,inject,read_tag]

theorem inner_slice (w : W → Letters G r) (F : Joint W G r) :
    inner ℂ (inject V w) F = inner ℂ V (slice w F) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply]
  rw [← sum_subset (subset_univ (univ.image (tag w))) (fun z _ hn => ?_),
    sum_image (tag_injective w).injOn]
  · apply sum_congr rfl
    intro x _
    simp [slice,inject,read_tag]
  · have h : tag w (read z) ≠ z := fun e => hn (mem_image.mpr ⟨_,mem_univ _,e⟩)
    simp [inject,h]

theorem inject_norm (w : W → Letters G r) : ‖inject V w‖^2 = ‖V‖^2 := by
  have h := inner_slice V w (inject V w)
  rw [slice_vacuum,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow,← RCLike.ofReal_pow] at h
  exact RCLike.ofReal_injective (K:=ℂ) h

abbrev JointOp (W G : Type) [Fintype G] [DecidableEq G] [Fintype W] [DecidableEq W]
    (r : ℕ) := Joint W G r →L[ℂ] Joint W G r

def Entries (z : ℂ) (T : Minor.Label G (r+r) → JointOp W G r) : Prop :=
  ∀ (g : G) (i j : Fin (r+r)) (F : Joint W G r) (x : JointWord W G r),
    T (g,i,j) F x = z * ∑ p, if x (.inr (g,p)) = (g,i)
      then F (Function.update x (.inr (g,p)) (g,j)) else 0

variable {z : ℂ} {T : Minor.Label G (r+r) → Minor.Operator G (r*r) (r+r)}
    {U : Minor.Label G (r+r) → JointOp W G r}

theorem slice_gate (hT : Minor.Entries z T) (hU : Entries z U)
    (w : W → Letters G r) (e : Minor.Label G (r+r)) (F : Joint W G r) :
    slice w (U e F) = T e (slice w F) := by
  obtain ⟨g,i,j⟩ := e
  apply PiLp.ext
  intro x
  change U (g,i,j) F (tag w x) = _
  rw [hU,hT]
  apply congrArg (z * ·)
  apply sum_congr rfl
  intro p _
  rw [tag_update]
  simp [tag,slice]

theorem slice_product (hT : Minor.Entries z T) (hU : Entries z U) (w : W → Letters G r)
    (L : List (Minor.Label G (r+r))) (F : Joint W G r) :
    slice w ((L.map U).prod F) = (L.map T).prod (slice w F) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (slice_gate hT hU w a _).trans (congrArg (T a) ih)

theorem expectation (hT : Minor.Entries z T) (hU : Entries z U) (w : W → Letters G r)
    (L : List (Minor.Label G (r+r))) :
    inner ℂ (inject V w) ((L.map U).prod (inject V w)) =
      inner ℂ V ((L.map T).prod V) := by
  rw [inner_slice,slice_product hT hU,slice_vacuum]

end FourierSchur.ExteriorPowerMoment.Port

end
end

-- SK Two
section

/-!
# Balanced commutator for a small diagonal special unitary

The off-diagonal parameters are δ and -i Im(z)/(2δ). The additive
commutator is exactly diag(-i Im(z), i Im(z)). The multiplicative
commutator has this increment evaluated at A⁻¹ B⁻¹ x. Replacing that
input by x costs cubic error, and ignoring Re(z) - 1 costs fourth order.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKTwo
open Model SKTwoRotation
open scoped ComplexConjugate

def skew (t : ℝ) : ℂ := -(t : ℂ) * Complex.I

theorem skew_norm (t : ℝ) : ‖skew t‖ = |t| := by
  simp [skew,Complex.norm_real,Real.norm_eq_abs]

theorem imaginary_bound {z : ℂ} {δ : ℝ} (he : ‖z - 1‖ ≤ δ^2) : |z.im| ≤ δ^2 := by
  simpa using (Complex.abs_im_le_norm (z-1)).trans he

theorem radial_bound {z : ℂ} (hz : ‖z‖ = 1) {δ : ℝ} (he : ‖z - 1‖ ≤ δ^2) :
    |1 - z.re| ≤ δ^4 / 2 := by
  have hh : ‖z-1‖^2 = 2 - 2*z.re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, hz]
    simp
    ring
  have hl := pow_le_pow_left₀ (norm_nonneg (z-1)) he 2
  rw [abs_of_nonneg (by nlinarith [sq_nonneg ‖z - 1‖] : 0 ≤ 1 - z.re)]
  nlinarith

theorem skew_parameter {z : ℂ} {δ : ℝ} (hd : 0 < δ) (he : ‖z-1‖ ≤ δ^2) :
    ‖skew (z.im / (2*δ))‖ ≤ δ := by
  rw [skew_norm, abs_div, abs_of_pos (by positivity : 0 < 2*δ)]
  apply (div_le_iff₀ (by positivity : 0 < 2*δ)).mpr
  nlinarith [imaginary_bound he]

/-- No approximation is made in the additive commutator calculation. -/
theorem additive (s t : ℝ) (hs : ‖(s : ℂ)‖ ≤ 1) (ht : ‖skew t‖ ≤ 1) (y : Space 1) :
    let A := rotation (s : ℂ) hs
    let B := rotation (skew t) ht
    A (B y) lo - B (A y) lo = -(↑(2*s*t) : ℂ) * Complex.I * y lo ∧
    A (B y) hi - B (A y) hi = (↑(2*s*t) : ℂ) * Complex.I * y hi := by
  dsimp only
  simp only [rotation_lo, rotation_hi, skew, map_mul, map_neg, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_ofNat]
  constructor <;> ring

def NearId (A : UnitaryOn 1) (δ : ℝ) : Prop :=
  ∀ x : Space 1, ‖x‖ = 1 → ‖A x - x‖ ≤ 4*δ

theorem near_rotation {u : ℂ} {δ : ℝ} (h : ‖u‖ ≤ δ) (hd' : δ ≤ 1) :
    NearId (rotation u (h.trans hd')) δ := by
  intro x hx
  exact (rotation_move _ _ _ hx).trans (mul_le_mul_of_nonneg_left h (by norm_num))

theorem near_inverse {A : UnitaryOn 1} {δ : ℝ} (h : NearId A δ) :
    NearId A.symm δ := by
  intro x hx
  have h' := h (A.symm x) (by rw [LinearIsometryEquiv.norm_map,hx])
  rw [LinearIsometryEquiv.apply_symm_apply, norm_sub_rev] at h'
  exact h'

theorem input_error {A B : UnitaryOn 1} {δ : ℝ} (ha : NearId A δ) (hb : NearId B δ)
    (x : Space 1) (hx : ‖x‖ = 1) : ‖A.symm (B.symm x) - x‖ ≤ 8*δ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (B.symm x) _).trans ?_
  have hy : ‖B.symm x‖ = 1 := by rw [LinearIsometryEquiv.norm_map,hx]
  exact (add_le_add (near_inverse ha _ hy) (near_inverse hb _ hx)).trans_eq (by ring)

theorem coordinate_error {u v a b : ℂ} {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hu : ‖u‖ ≤ δ^2) (hv : ‖v‖ ≤ 8*δ) (ha : ‖a‖ ≤ δ^4 / 2) (hb : ‖b‖ ≤ 1) :
    ‖u*v + a*b‖ ≤ 9*δ^3 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul hu hv (norm_nonneg _) (sq_nonneg _))
    (mul_le_mul ha hb (norm_nonneg _) (by positivity))).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hd' (pow_nonneg hd.le 3), pow_pos hd 3]

def target (z : ℂ) (x : Space 1) : Space 1 :=
  WithLp.toLp 2 (fun i : Bits 1 => (if i 0 then z else z⁻¹) * x i)

theorem target_lo (z : ℂ) (hz : ‖z‖ = 1) (x : Space 1) :
    target z x lo = ((z.re : ℂ) - (z.im : ℂ) * Complex.I) * x lo := by
  change z⁻¹ * x lo = _
  have hc := congrArg (conj : ℂ → ℂ) (Complex.re_add_im z)
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,← sub_eq_add_neg] at hc
  rw [Complex.inv_eq_conj hz, hc]

theorem target_hi (z : ℂ) (x : Space 1) :
    target z x hi = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) * x hi := by
  change z * x hi = _
  rw [Complex.re_add_im]

theorem commutator_error {z : ℂ} (hz : ‖z‖ = 1) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (he : ‖z-1‖ ≤ δ^2) {A B : UnitaryOn 1} (ha : NearId A δ) (hb : NearId B δ)
    (hc : ∀ y : Space 1, A (B y) lo - B (A y) lo = -(z.im : ℂ) * Complex.I * y lo ∧
      A (B y) hi - B (A y) hi = (z.im : ℂ) * Complex.I * y hi)
    (x : Space 1) (hx : ‖x‖ = 1) :
    ‖A (B (A.symm (B.symm x))) - target z x‖ ≤ 18*δ^3 := by
  let y := A.symm (B.symm x)
  have hy : B (A y) = x := by simp [y]
  have herr (i : Bits 1) : ‖(y - x) i‖ ≤ 8*δ :=
    (PiLp.norm_apply_le _ _).trans (input_error ha hb x hx)
  have hr : ‖(1:ℂ) - (z.re : ℂ)‖ ≤ δ^4 / 2 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact radial_bound hz he
  have hi' : ‖(z.im : ℂ) * Complex.I‖ ≤ δ^2 := by
    simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs] using imaginary_bound he
  have hlo' : ‖-(z.im : ℂ) * Complex.I‖ ≤ δ^2 := by rwa [neg_mul,norm_neg]
  obtain ⟨h₁,h₂⟩ := hc y
  rw [hy] at h₁ h₂
  change ‖A (B y) - target z x‖ ≤ _
  rw [show 18*δ^3 = 2*(9*δ^3) by ring]
  apply bound_coords _ _ (by positivity)
  · rw [PiLp.sub_apply, target_lo z hz, sub_eq_iff_eq_add.mp h₁]
    have heq :
        -(z.im : ℂ) * Complex.I * y lo + x lo -
          ((z.re : ℂ) - (z.im : ℂ) * Complex.I) * x lo =
        (-(z.im : ℂ) * Complex.I) * (y-x) lo + (1-(z.re:ℂ)) * x lo := by
      rw [PiLp.sub_apply]
      ring
    rw [heq]
    exact coordinate_error hd hd' hlo' (herr lo) hr (norm_coord x hx lo)
  · rw [PiLp.sub_apply, target_hi, sub_eq_iff_eq_add.mp h₂]
    have heq :
        (z.im : ℂ) * Complex.I * y hi + x hi -
          ((z.re : ℂ) + (z.im : ℂ) * Complex.I) * x hi =
        ((z.im : ℂ) * Complex.I) * (y-x) hi + (1-(z.re:ℂ)) * x hi := by
      rw [PiLp.sub_apply]
      ring
    rw [heq]
    exact coordinate_error hd hd' hi' (herr hi) hr (norm_coord x hx hi)

theorem balanced (z : ℂ) (hz : ‖z‖ = 1) (δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (he : ‖z-1‖ ≤ δ^2) :
    ∃ A B : UnitaryOn 1, LinearMap.det A.toLinearEquiv.toLinearMap = 1 ∧
      LinearMap.det B.toLinearEquiv.toLinearMap = 1 ∧
      (∀ x : Space 1, ‖x‖ = 1 → ‖A x - x‖ ≤ 4*δ) ∧
      (∀ x : Space 1, ‖x‖ = 1 → ‖B x - x‖ ≤ 4*δ) ∧
      ∀ x : Space 1, ‖x‖ = 1 → ‖A (B (A.symm (B.symm x))) -
        WithLp.toLp 2 (fun i : Bits 1 => (if i 0 then z else z⁻¹) * x i)‖ ≤ 100*δ^3 := by
  let t := z.im / (2*δ)
  have heq : 2*δ*t = z.im := mul_div_cancel₀ _ (by positivity)
  have hs : ‖(δ : ℂ)‖ ≤ δ := by rw [Complex.norm_real,Real.norm_of_nonneg hd.le]
  have ht : ‖skew t‖ ≤ δ := skew_parameter hd he
  let A := rotation (δ : ℂ) (hs.trans hd')
  let B := rotation (skew t) (ht.trans hd')
  have ha : NearId A δ := near_rotation hs hd'
  have hb : NearId B δ := near_rotation ht hd'
  refine ⟨A,B,rotation_det _ _,rotation_det _ _,ha,hb,?_⟩
  intro x hx
  apply le_trans (b := 18*δ^3)
  · apply commutator_error hz hd hd' he ha hb _ x hx
    intro y
    have h := additive δ t (hs.trans hd') (ht.trans hd') y
    dsimp only at h
    rw [heq] at h
    exact h
  · exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end FourierSchur.SKTwo

end
end

-- Fan In Two
section

/-! A.1 with arbitrary binary truth tables. Expressions are used only to
replace each gate locally. The compiler preserves sharing between gates,
even when a result feeds many subsequent operations. -/

set_option autoImplicit false
open FourierSchur.Model FourierSchur.NandCompiler
namespace FourierSchur.FanInTwo

variable {n m k t u : ℕ}

def liftAddr (a : Wires n k) : Wires (n+1) (k+1) :=
  Fin.cons 0 (Fin.succ ∘ a)

def rewireOp (a : Wires n k) : Op n → Op k
  | .const b => .const b
  | .nand i j => .nand (a i) (a j)

theorem rewireOp_eval (a : Wires n k) (o : Op n) (x : Bits k) :
    (rewireOp a o).eval x = o.eval (x ∘ a) := by
  cases o <;> rfl

def rewire : {n m t k : ℕ} → Wires n k → Program n m t → Program k m t
  | _,_,_,_, a, .outputs addr => .outputs (a ∘ addr)
  | _,_,_,_, a, .step o p => .step (rewireOp a o) (rewire (liftAddr a) p)

theorem rewire_eval (a : Wires n k) (p : Program n m t) (x : Bits k) :
    (rewire a p).eval x = p.eval (x ∘ a) := by
  induction p generalizing k with
  | outputs => rfl
  | step o p ih =>
    rw [rewire, Program.eval, Program.eval, ih, rewireOp_eval]
    apply congrArg p.eval
    funext i
    cases i using Fin.cases <;> simp [liftAddr]

inductive Expr (n : ℕ) where
  | bit (i : Fin n)
  | const (b : Bool)
  | nand (f g : Expr n)

def Expr.cost : Expr n → ℕ
  | .bit _ => 0
  | .const _ => 1
  | .nand f g => f.cost + g.cost + 1

def Expr.eval : Expr n → Bits n → Bool
  | .bit i, x => x i
  | .const b, _ => b
  | .nand f g, x => !(f.eval x && g.eval x)

def skipTwo (k : ℕ) : Wires (k+1) (k+3) :=
  Fin.cons 0 (fun i => i.succ.succ.succ)

theorem skipTwo_eval (x : Bits k) (a b c : Bool) :
    (Fin.cons c (Fin.cons b (Fin.cons a x)) : Bits (k+3)) ∘ skipTwo k = Fin.cons c x := by
  funext i
  cases i using Fin.cases <;> simp [skipTwo]

/-- Place a local expression before a continuation that expects its value
as its first input. Old wire addresses are shifted, never recomputed. -/
theorem lower_expr (f : Expr n) (a : Wires n k) (p : Program (k+1) m t) :
    ∃ u, u ≤ t + f.cost ∧ ∃ q : Program k m u,
      ∀ x, q.eval x = p.eval (Fin.cons (f.eval (x ∘ a)) x) := by
  induction f generalizing k t with
  | bit i =>
    refine ⟨t,by simp [Expr.cost],rewire (Fin.cons (a i) id) p,fun x => ?_⟩
    rw [rewire_eval]
    apply congrArg p.eval
    funext j
    cases j using Fin.cases <;> simp [Expr.eval]
  | const b =>
    exact ⟨t+1,le_rfl,Program.step (.const b) p,fun _ => rfl⟩
  | nand f g hf hg =>
    let op : Op (k+2) := .nand 0 (Fin.succ 0)
    let tail := Program.step op (rewire (skipTwo k) p)
    obtain ⟨v,hv,r,hr⟩ := hg (Fin.succ ∘ a) tail
    obtain ⟨u,hu,q,hq⟩ := hf a r
    refine ⟨u,by rw [Expr.cost]; omega,q,fun x => ?_⟩
    have ew (s : Bool) : (Fin.cons s x : Bits (k+1)) ∘ (Fin.succ ∘ a) = x ∘ a := by
      funext i
      simp
    rw [hq, hr, ew]
    unfold tail
    rw [Program.eval, rewire_eval, skipTwo_eval]
    simp [op, Op.eval, Expr.eval, Bool.and_comm]

def mux (x a b : Expr n) : Expr n :=
  .nand (.nand x a) (.nand (.nand x x) b)

theorem mux_eval (x a b : Expr n) (s : Bits n) :
    (mux x a b).eval s = if x.eval s then a.eval s else b.eval s := by
  unfold mux
  simp only [Expr.eval]
  cases x.eval s <;> cases a.eval s <;> cases b.eval s <;> rfl

/-- A fan-in two gate is represented by its exact truth table. The constant
case also covers computations with no input wires. -/
inductive Local (n : ℕ) where
  | const (b : Bool)
  | gate (f : Bool → Bool → Bool) (i j : Fin n)

def Local.eval : Local n → Bits n → Bool
  | .const b, _ => b
  | .gate f i j, x => f (x i) (x j)

def Local.expr : Local n → Expr n
  | .const b => .const b
  | .gate f i j => mux (.bit i)
      (mux (.bit j) (.const (f true true)) (.const (f true false)))
      (mux (.bit j) (.const (f false true)) (.const (f false false)))

theorem Local.cost (o : Local n) : o.expr.cost ≤ 16 := by
  cases o with
  | const => simp [expr, Expr.cost]
  | gate => exact le_rfl

theorem Local.correct (o : Local n) (s : Bits n) : o.expr.eval s = o.eval s := by
  cases o with
  | const => rfl
  | gate f i j =>
    simp only [expr, mux_eval, Expr.eval, eval]
    rcases Bool.eq_false_or_eq_true (s i) with hi | hi <;>
      rcases Bool.eq_false_or_eq_true (s j) with hj | hj <;> simp [hi,hj]

inductive CircuitDAG : ℕ → ℕ → ℕ → Type where
  | outputs {n m : ℕ} (addr : Fin m → Fin n) : CircuitDAG n m 0
  | step {n m t : ℕ} (o : Local n) (tail : CircuitDAG (n+1) m t) : CircuitDAG n m (t+1)

def CircuitDAG.eval : {n m t : ℕ} → CircuitDAG n m t → Bits n → Bits m
  | _,_,_, .outputs addr, x => x ∘ addr
  | _,_,_, .step o p, x => p.eval (Fin.cons (o.eval x) x)

theorem lower (d : CircuitDAG n m t) :
    ∃ u, u ≤ 16*t ∧ ∃ p : Program n m u, ∀ x, p.eval x = d.eval x := by
  induction d with
  | outputs a => exact ⟨0,by simp,Program.outputs a, fun _ => rfl⟩
  | step o d ih =>
    obtain ⟨v,hv,p,hp⟩ := ih
    obtain ⟨u,hu,q,hq⟩ := lower_expr o.expr id p
    exact ⟨u,by have := o.cost; omega,q, fun x => by
      rw [hq,hp,o.correct, CircuitDAG.eval]; rfl⟩

theorem reversible (d : CircuitDAG n m t) :
    ∃ u, u ≤ 16*t ∧ ∃ c : Circuit (n+m+u), c.length ≤ 192*t + m ∧
      Bennett.BothWays c (xorPerm d.eval) ∧
      ∀ C : Submodule ℂ (Space (n+m)),
        CleanImplements c C ((quantum (xorPerm d.eval)).toLinearIsometry.comp C.subtypeₗᵢ) 0 := by
  obtain ⟨u,hu,p,hp⟩ := lower d
  obtain ⟨c,hc,e⟩ := Bennett.xor_exact p
  rw [funext hp] at e
  exact ⟨u,hu,c,by omega,Bennett.both_of_exact e,e.cleanImplements⟩

theorem bijective (f : Equiv.Perm (Bits n)) (d : CircuitDAG n n t) (e : CircuitDAG n n u)
    (hd : ∀ x, d.eval x = f x) (he : ∀ y, e.eval y = f.symm y) :
    ∃ a, a ≤ n + 16*(t+u) ∧ ∃ c : Circuit (n+a), c.length ≤ 192*(t+u) + 4*n ∧
      Bennett.BothWays c f ∧ ∀ C : Submodule ℂ (Space n),
        CleanImplements c C ((quantum f).toLinearIsometry.comp C.subtypeₗᵢ) 0 := by
  obtain ⟨v,hv,p,hp⟩ := lower d
  obtain ⟨w,hw,q,hq⟩ := lower e
  obtain ⟨c,hc,h⟩ := Bennett.in_place_exact f p q (fun x => (hp x).trans (hd x))
    (fun y => (hq y).trans (he y))
  exact ⟨n+(v+w),by omega,c,by omega,Bennett.both_of_exact h,h.cleanImplements⟩

end FourierSchur.FanInTwo

end

-- Binary Grid
section

/-! # E.1 on physical registers

A grid label occupies arbitrary ordered wires. All remaining qubits
are an untouched coefficient space. The input may be entangled across
these two registers. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

open FourierSchur.Model FourierSchur.BinaryQFT
open SchwartzMap
open scoped Real ComplexConjugate
namespace FourierSchur.BinaryGrid

variable {p n a : ℕ}

/-- Marshal the vector-valued sample array in little-endian binary. -/
def load (e : Layout n p a) (f : ZMod (2^p) → Space a) : Space n :=
  (split e).symm (WithLp.toLp 2 (fun t => encode p (fun i => f i t)))

theorem load_block (e : Layout n p a) (f : ZMod (2^p) → Space a) (t : Bits a) :
    split e (load e f) t = encode p (fun i => f i t) := by
  rw [load, LinearIsometryEquiv.apply_symm_apply]

theorem load_distance (e : Layout n p a) (f g : ZMod (2^p) → Space a) :
    ‖load e f - load e g‖ = √(∑ i, ‖f i - g i‖^2) := by
  have h : ‖load e f - load e g‖^2 = ∑ i, ‖f i - g i‖^2 := by
    rw [← LinearIsometryEquiv.norm_map (split e), map_sub, PiLp.norm_sq_eq_of_L2]
    simp_rw [PiLp.sub_apply, load_block, EuclideanSpace.norm_sq_eq, PiLp.sub_apply, encode_at]
    rw [Finset.sum_comm]
    exact Fintype.sum_equiv (label p) _ _ (fun i => rfl)
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- Extend a physical grid transform by the identity on the arbitrary
coefficient space. -/
def circuit (e : Layout n (p+1) a) : Circuit n :=
  Control.place e (gridTransform p)

theorem cost (e : Layout n (p+1) a) : (circuit e).length ≤ (p+1)^2 + 3*(p+1) + 2 := by
  rw [circuit, Control.place_length]
  exact grid_cost _

theorem action (e : Layout n (p+1) a) (f : ZMod (2^(p+1)) → Space a) :
    run (circuit e) (load e f) = load e (fun i => ∑ j, Grid.gridDFT i j • f j) := by
  apply (split e).injective
  apply PiLp.ext
  intro t
  rw [circuit, Control.place_run, load_block, load_block, grid_apply]
  apply congrArg (encode (p+1))
  funext i
  rw [sum_at]
  simp only [PiLp.smul_apply, smul_eq_mul]

theorem reverse_action (e : Layout n (p+1) a) (f : ZMod (2^(p+1)) → Space a) :
    run (dagger (circuit e)) (load e f) =
      load e (fun i => ∑ j, conj (Grid.gridDFT j i) • f j) := by
  have h : run (dagger (circuit e)) = run (Control.place e (dagger (gridTransform p))) := by
    rw [run_dagger, circuit, Control.run_place, Control.run_place, run_dagger, extend_symm]
  apply (split e).injective
  apply PiLp.ext
  intro t
  rw [h, Control.place_run, load_block, load_block, grid_inverse_apply]
  apply congrArg (encode (p+1))
  funext i
  rw [sum_at]
  simp only [PiLp.smul_apply, smul_eq_mul]

/-- The exact amplitudes on input to the Fourier circuit, prior to charging
any separate state-preparation errors. -/
def samples (e : Layout n p a) (f : ℝ → Space a) : Space n :=
  load e (fun i => Grid.encode (Grid.spacing (2^p)) f (Grid.signed i))

theorem sample_action (e : Layout n (p+1) a) (f : ℝ → Space a) :
    run (circuit e) (samples e f) = load e (Grid.DE f) := by
  exact action e _

/-- E.1 for an actual gate list, with the two errors in their original
norms and no dependence on the number of coefficient qubits. -/
theorem physical_error (e : Layout n (p+1) a) (hp : 4 ≤ p+1) (f : 𝓢(ℝ, Space a)) :
    ‖run (circuit e) (samples e f) - samples e (Grid.transform f)‖ +
      √(Grid.energy (⇑f - Grid.projected (2^(p+1)) f)) ≤
    12 * Grid.spacing (2^(p+1)) * (‖f.toLp 2‖ + ‖(Errors.coordinate f).toLp 2‖ +
      ‖(derivCLM ℂ (Space a) f).toLp 2‖) := by
  rw [sample_action, samples, load_distance]
  have he : Even ((2:ℕ)^(p+1)) := by
    exact ⟨2^p, by rw [pow_succ]; omega⟩
  have hn : 16 ≤ (2:ℕ)^(p+1) := (show 16 ≤ (2:ℕ)^4 by decide).trans
    (Nat.pow_le_pow_right (by decide) hp)
  exact GridFourier.schwartz_error _ he hn f

/-- Incoming encoder or arithmetic error is charged once. -/
theorem physical_error_of_input (e : Layout n (p+1) a) (hp : 4 ≤ p+1)
    (f : 𝓢(ℝ, Space a)) (ψ : Space n) :
    ‖run (circuit e) ψ - samples e (Grid.transform f)‖ +
      √(Grid.energy (⇑f - Grid.projected (2^(p+1)) f)) ≤
    ‖ψ - samples e f‖ +
      12 * Grid.spacing (2^(p+1)) * (‖f.toLp 2‖ + ‖(Errors.coordinate f).toLp 2‖ +
        ‖(derivCLM ℂ (Space a) f).toLp 2‖) := by
  have h := norm_sub_le_norm_sub_add_norm_sub (run (circuit e) ψ)
    (run (circuit e) (samples e f)) (samples e (Grid.transform f))
  rw [← map_sub, LinearIsometryEquiv.norm_map] at h
  exact (add_le_add h le_rfl).trans ((add_assoc _ _ _).trans_le
    (add_le_add le_rfl (physical_error e hp f)))

/-- Circuit, exact action, reverse action and analytic error with the
2κ active qubits of Lemma E.1. The same gate list works for all inputs. -/
theorem finite_grid_transform (κ : ℕ) (hκ : 2 ≤ κ) (e : Layout n (2*κ) a) :
    ∃ c : Circuit n, c.length ≤ 8*κ^2 ∧ (dagger c).length ≤ 8*κ^2 ∧
      (∀ f : ZMod (2^(2*κ)) → Space a,
        run c (load e f) = load e (fun i => ∑ j, Grid.gridDFT i j • f j) ∧
        run (dagger c) (load e f) = load e (fun i => ∑ j, conj (Grid.gridDFT j i) • f j)) ∧
      ∀ f : 𝓢(ℝ, Space a),
        ‖run c (samples e f) - samples e (Grid.transform f)‖ +
          √(Grid.energy (⇑f - Grid.projected (2^(2*κ)) f)) ≤
        12 * Grid.spacing (2^(2*κ)) * (‖f.toLp 2‖ + ‖(Errors.coordinate f).toLp 2‖ +
          ‖(derivCLM ℂ (Space a) f).toLp 2‖) := by
  generalize he : 2 * κ = m at e ⊢
  cases m with
  | zero => omega
  | succ p =>
    have h : (circuit e).length ≤ 8*κ^2 := by
      apply (cost e).trans
      rw [← he]
      nlinarith
    exact ⟨circuit e, h, (dagger_cost _).trans_le h,
      fun f => ⟨action e f, reverse_action e f⟩, physical_error e (by omega)⟩

end FourierSchur.BinaryGrid

end
end

-- MPS Core
section

/-! # Appendix E.1. Binary matricizations of a finite sample vector -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.MPSCore
open FourierSchur.Model

/-- Column of the matricization at a cut after the first `s` low bits. -/
def cell (f : ℕ → ℂ) (s j : ℕ) : Space s :=
  WithLp.toLp 2 (fun x : Bits s => f (BinaryQFT.number x + 2^s * j))

/-- Every binary matricization has rank at most `D`. -/
def Thin (f : ℕ → ℂ) (n D : ℕ) : Prop :=
  ∀ s ≤ n, ∃ K : Submodule ℂ (Space s), Module.finrank ℂ K ≤ D ∧
    ∀ j < 2^(n-s), cell f s j ∈ K

theorem cell_apply (f : ℕ → ℂ) (s j : ℕ) (x : Bits s) :
    cell f s j x = f (BinaryQFT.number x + 2^s * j) := by
  rfl

end FourierSchur.MPSCore

end
end

-- Multi Phase
section

/-!
# Ancilla-free, multiply controlled phases

Opposite one-qubit phases are a commutator. Split the controls evenly
between its factors and implement the controlled commutator recursively.
An arbitrary selected scalar phase then needs one such operation per level.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.MultiPhase
open FourierSchur.Model FourierSchur.Control
open FourierSchur.BinaryQFT (hadamard hAct hAct_at oneBit bitEquiv)

variable {n a : ℕ}

/-- The two diagonal entries are r and its inverse. -/
def twist (r : ℂ) (hr : ‖r‖ = 1) : UnitaryOn 1 :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i : Bits 1 =>
    if i 0 then scalar r⁻¹ (by simp [hr]) else scalar r hr)

theorem twist_apply (r : ℂ) (hr : ‖r‖ = 1) (ψ : Space 1) (i : Bits 1) :
    twist r hr ψ i = (if i 0 then r⁻¹ else r) * ψ i := by
  change (if i 0 then scalar r⁻¹ _ else scalar r hr) (ψ i) = _
  split_ifs <;> rfl

def flip : UnitaryOn 1 :=
  hadamard.trans ((twist Complex.I Complex.norm_I).trans hadamard.symm)

theorem flip_apply (ψ : Space 1) (b : Bool) :
    flip ψ (oneBit b) = Complex.I * ψ (oneBit (!b)) := by
  have he : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt 2 ≠ 0 by positivity)
  change hAct (twist Complex.I Complex.norm_I (hAct ψ)) (oneBit b) = _
  cases b <;> simp only [hAct_at,twist_apply,oneBit,Bool.toNat_false,Bool.toNat_true,
    Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,
    pow_zero,pow_one,one_mul,neg_one_mul,Complex.inv_I] <;> field_simp <;> rw [he] <;> ring

theorem flip_relation (r : ℂ) (hr : ‖r‖ = 1) (ψ : Space 1) :
    (twist r hr).symm (flip ψ) = flip (twist r hr ψ) := by
  have hn : r ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; norm_num)
  apply (twist r hr).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply PiLp.ext
  intro x
  obtain ⟨b,rfl⟩ := bitEquiv.surjective x
  change flip ψ (oneBit b) = twist r hr (flip (twist r hr ψ)) (oneBit b)
  rw [flip_apply,twist_apply,flip_apply,twist_apply]
  cases b <;> simp [oneBit] <;> field_simp

theorem root_phase (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ r*r = z := by
  let r := Complex.exp (Complex.log z / 2)
  have hr : r * r = z := by
    unfold r
    rw [← Complex.exp_add,add_halves,Complex.exp_log (norm_ne_zero_iff.mp (by rw [hz]; norm_num))]
  refine ⟨r,?_,hr⟩
  rw [← hr,norm_mul] at hz
  nlinarith [norm_nonneg r]

theorem double_twist (z r : ℂ) (hz : ‖z‖ = 1) (hr : ‖r‖ = 1) (he : r*r = z)
    (ψ : Space 1) :
    twist r hr (twist r hr ψ) = twist z hz ψ := by
  apply PiLp.ext
  intro i
  rw [twist_apply,twist_apply,twist_apply,← mul_assoc,← he]
  split_ifs <;> simp

def Shows (e : Layout n 1 a) (P : Bits a → Bool) (U : UnitaryOn 1) (c : Circuit n) : Prop :=
  ∀ (ψ : Space n) (t : Bits a), split e (run c ψ) t =
    if P t then U (split e ψ t) else split e ψ t

variable {e : Layout n 1 a} {P Q : Bits a → Bool} {U : UnitaryOn 1} {c d : Circuit n}

theorem Shows.reverse (h : Shows e P U c) : Shows e P U.symm (dagger c) := by
  intro ψ t
  have h' := h (run (dagger c) ψ) t
  rw [run_dagger,LinearIsometryEquiv.apply_symm_apply] at h'
  rw [run_dagger]
  split_ifs at * with ht
  · rw [h',LinearIsometryEquiv.symm_apply_apply]
  · exact h'.symm

theorem shows_flip (h : Shows e P (twist Complex.I Complex.norm_I) c) :
    ∃ d : Circuit n, d.length = c.length+2 ∧ Shows e P flip d := by
  let g : Gate n := ⟨1,.inl rfl,a,e,hadamard⟩
  refine ⟨[g] ++ c ++ [g.dagger],by simp,?_⟩
  intro ψ t
  rw [run_append,run_append]
  change split e (g.dagger.act (run c (g.act ψ))) t = _
  rw [Gate.act_dagger]
  change split e ((extend e hadamard).symm (run c (extend e hadamard ψ))) t = _
  rw [← extend_symm,extend_block,h,extend_block]
  split_ifs
  · rfl
  · rw [LinearIsometryEquiv.symm_apply_apply]

def comm (c d : Circuit n) : Circuit n := d ++ dagger c ++ dagger d ++ c

theorem shows_comm (z r : ℂ) (hz : ‖z‖ = 1) (hr : ‖r‖ = 1) (he : r*r = z)
    (hc : Shows e P (twist r hr) c) (hd : Shows e Q flip d) :
    Shows e (fun t => P t && Q t) (twist z hz) (comm c d) := by
  intro ψ t
  rw [comm,run_append,run_append,run_append,hc,hd.reverse,hc.reverse,hd]
  cases hp : P t <;> cases hq : Q t <;>
    simp [hp,hq,flip_relation,double_twist z r hz hr he]

def hit (u : Bits a) (L : List (Fin a)) (t : Bits a) : Bool :=
  L.all (fun i => decide (t i = u i))

theorem hit_all (u t : Bits a) : hit u (List.finRange a) t = true ↔ t = u := by
  simp [hit,funext_iff]

theorem split_budget {m l j : ℕ} (hm : 2 ≤ m) (hl : l = m / 2) (hj : j = m-l) :
    2 * (4 * l^3 + 4 * j^3) + 4 ≤ 4 * m^3 := by
  have hp : 1 ≤ l := by omega
  have hc : 1 ≤ l^3 := Nat.one_le_pow _ _ hp
  have hb : j = l ∨ j = l+1 := by omega
  rw [show m = l + j by omega]
  rcases hb with hb|hb <;> rw [hb] <;> nlinarith

theorem twist_controls (e : Layout n 1 a) (u : Bits a) (L : List (Fin a))
    (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ c : Circuit n, c.length ≤ 4*(max 1 L.length)^3 ∧ Shows e (hit u L) (twist z hz) c := by
  generalize hlen : L.length = m
  induction m using Nat.strong_induction_on generalizing L z with
  | h m ih =>
    by_cases hm : m < 2
    · match L with
      | [] =>
        let g : Gate n := ⟨1,.inl rfl,a,e,twist z hz⟩
        refine ⟨[g], by simp [← hlen], ?_⟩
        intro ψ t
        simp only [hit,List.all_nil,ite_true]
        exact extend_block e (twist z hz) ψ t
      | [i] =>
        obtain ⟨c,hc,h⟩ := controlled_one (twist z hz) (u i)
        refine ⟨place (promote e (bitLayout i)) c, ?_, ?_⟩
        · simp [place_length,hc,← hlen]
        · intro ψ t
          have hh := promote_control e (bitLayout i) (twist z hz) (u i) c h ψ t
          rw [bitLayout_index] at hh
          simpa [hit] using hh
      | _::_::_ => simp at hlen; omega
    · let v := L.take (m/2)
      let w := L.drop (m/2)
      have hv : v.length = m/2 := by simp [v,hlen,Nat.div_le_self]
      have hw : w.length = m - v.length := by simp [w,hlen,hv]
      obtain ⟨r,hr,he⟩ := root_phase z hz
      obtain ⟨c,hc,h⟩ := ih v.length (by omega) v r hr rfl
      obtain ⟨d,hd,h'⟩ := ih w.length (by omega) w Complex.I Complex.norm_I rfl
      obtain ⟨f,hf,h''⟩ := shows_flip h'
      refine ⟨comm c f,?_,?_⟩
      · rw [max_eq_right (by omega : 1 ≤ v.length)] at hc
        rw [max_eq_right (by omega : 1 ≤ w.length)] at hd
        rw [max_eq_right (by omega : 1 ≤ m)]
        simp only [comm,List.length_append,dagger_cost]
        have hh := split_budget (by omega : 2 ≤ m) hv hw
        omega
      · have hhit : hit u L = fun t => hit u v t && hit u w t := by
          funext t
          dsimp [hit,v,w]
          rw [← List.all_append,List.take_append_drop]
        rw [hhit]
        exact shows_comm z r hz hr he h h''

theorem pack_swap {k : ℕ} (u : Bits n) (v : Bits k) :
    pack ((Equiv.sumComm _ _).trans (flat n k)) u v = pack (flat n k) v u := by
  funext i
  obtain ⟨j,rfl⟩ := (flat n k).surjective i
  cases j with
  | inl j =>
    rw [pack_left (flat n k)]
    exact pack_right ((Equiv.sumComm _ _).trans (flat n k)) u v j
  | inr j =>
    rw [pack_right (flat n k)]
    exact pack_left ((Equiv.sumComm _ _).trans (flat n k)) u v j

theorem pack_inj {k : ℕ} (e : Layout n k a) (u v : Bits a) (x y : Bits k) :
    pack e u x = pack e v y ↔ u = v ∧ x = y := by
  simp [pack]

theorem bit_eq (x y : Bits 1) : x = y ↔ x 0 = y 0 := by
  constructor
  · intro h; rw [h]
  · intro h
    funext i
    rw [Subsingleton.elim i 0,h]

theorem phase_at (z r : ℂ) (hr : ‖r‖ = 1) (he : r*r = z)
    (b w : Bits 1) (x : ℂ) :
    (if b 0 then (if w 0 then r⁻¹ else r)⁻¹ else (if w 0 then r⁻¹ else r)) * (r*x) =
      if b = w then z*x else x := by
  have hr' : r ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; norm_num)
  simp only [bit_eq,← he,← mul_assoc]
  cases b 0 <;> cases w 0 <;> simp [hr']

/-- A scalar phase on one arbitrary bit string, exact on the entire register. -/
theorem point_phase (n : ℕ) (hn : 0 < n) (u : Bits n) (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ c : Circuit n, c.length ≤ 4*n^4 ∧
      ∀ (ψ : Space n) (i : Bits n), run c ψ i = if i = u then z * ψ i else ψ i := by
  induction n generalizing z with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      let U : UnitaryOn 1 := LinearIsometryEquiv.piLpCongrRight 2
        (fun i : Bits 1 => if i = u then scalar z hz else LinearIsometryEquiv.refl ℂ ℂ)
      obtain ⟨c,hc,h⟩ := elementary (.inl rfl) U
      refine ⟨c,by simp [hc],?_⟩
      intro ψ i
      rw [h]
      change (if i = u then scalar z hz else LinearIsometryEquiv.refl ℂ ℂ) (ψ i) = _
      split_ifs <;> rfl
    · obtain ⟨⟨v,w⟩,hu⟩ := (splitBits (last n)).symm.surjective u
      change pack (last n) v w = u at hu
      subst u
      obtain ⟨r,hr,he⟩ := root_phase z hz
      obtain ⟨c,hc,h₁⟩ := ih (by omega) v r hr
      have hr' : ‖if w 0 then r⁻¹ else r‖ = 1 := by split_ifs <;> simp [hr]
      obtain ⟨d,hd,h₂⟩ := twist_controls (last n) v (List.finRange n) _ hr'
      refine ⟨place (flat n 1) c ++ d, ?_, ?_⟩
      · rw [List.length_append,place_length]
        rw [List.length_finRange,max_eq_right (by omega : 1 ≤ n)] at hd
        nlinarith
      · intro ψ i
        obtain ⟨⟨t,b⟩,hi⟩ := (splitBits (last n)).symm.surjective i
        change pack (last n) t b = i at hi
        subst i
        have hv : pack (last n) t b = pack (flat n 1) b t := pack_swap _ _
        rw [run_append,← split_pack (last n) (run d _),h₂]
        simp only [pack_inj,hit_all]
        by_cases ht : t = v
        · rw [if_pos ht,twist_apply,split_pack,hv,← split_pack (flat n 1) (run _ _),place_run,h₁,if_pos ht,split_pack]
          simpa only [ht,true_and] using phase_at z r hr he b w (ψ (pack (flat n 1) b t))
        · rw [if_neg ht,split_pack,hv,← split_pack (flat n 1) (run _ _),place_run,h₁,if_neg ht,split_pack]
          simp [ht]

end FourierSchur.MultiPhase

end
end

-- C Build Blank Core
section

/-! Direct sums of real systems preserve the Euclidean and inverse
bounds, with independent block sizes and an arbitrary bijective layout. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildBlank
open Interpolation CFourRoute Matrix Finset
variable {m n : ℕ}

variable {X Y K : Type} {V : K → Type} {B : ℝ}

def Bounds [Fintype X] [DecidableEq X] (M : Matrix X X ℝ) (B : ℝ) : Prop :=
  IsUnit M.det ∧ EuclideanLE M B ∧ EuclideanLE M⁻¹ B

theorem rearrange [Fintype X] [Fintype Y] {M : Matrix X X ℝ} (e : Y ≃ X)
    (h : EuclideanLE M B) : EuclideanLE (M.submatrix e e) B := by
  refine ⟨h.1, fun v => ?_⟩
  have eq (w : X → ℝ) : ∑ i, (w ∘ e) i ^ 2 = ∑ j, w j ^ 2 :=
    e.sum_comp (fun j => w j ^ 2)
  rw [submatrix_mulVec_equiv,eq]
  have hv : ∑ j, (v ∘ e.symm) j ^ 2 = ∑ i, v i ^ 2 := e.symm.sum_comp (fun i => v i ^ 2)
  exact (h.2 _).trans_eq (congrArg (B^2 * ·) hv)

theorem rearrange_inv [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {M : Matrix X X ℝ} (e : Y ≃ X) (h : IsUnit M.det) :
    IsUnit (M.submatrix e e).det ∧ (M.submatrix e e)⁻¹ = (M⁻¹).submatrix e e := by
  have hi : M.submatrix e e * (M⁻¹).submatrix e e = 1 := by
    rw [submatrix_mul_equiv,mul_nonsing_inv _ h,submatrix_one_equiv]
  exact ⟨isUnit_det_of_right_inverse hi,inv_eq_right_inv hi⟩

theorem pointwise [Fintype X] {M : Matrix X X ℝ} (h : EuclideanLE M B) (i j : X) :
    |M i j| ≤ B := by
  let v : X → ℝ := Pi.single j 1
  have he : ∑ x, v x ^ 2 = 1 := by
    rw [sum_eq_single j]
    · simp [v]
    · exact fun x _ hx => by simp [v,Pi.single_eq_of_ne hx]
    · simp
  have hm : (M *ᵥ v) i = M i j := by simp [v,mulVec,dotProduct,Pi.single_apply]
  have hz := (Finset.single_le_sum (f := fun x => (M *ᵥ v) x ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans (h.2 v)
  rw [he,mul_one,hm] at hz
  exact le_of_sq_le_sq (by rwa [sq_abs]) h.1

theorem unlayout [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {M : Matrix Y Y ℝ} {D : Matrix X X ℝ} (e : X ≃ Y)
    (he : M.submatrix e e = D) (h : IsUnit D.det) :
    IsUnit M.det ∧ (M⁻¹).submatrix e e = D⁻¹ := by
  have hd : M = D.submatrix e.symm e.symm := by
    rw [← he]
    ext i j
    simp only [submatrix_apply,Equiv.apply_symm_apply]
  have hM : IsUnit M.det := by rw [hd]; exact (rearrange_inv e.symm h).1
  exact ⟨hM,(rearrange_inv e hM).2.symm.trans (congrArg Inv.inv he)⟩

theorem unbound [Fintype X] [Fintype Y] {M : Matrix Y Y ℝ} {D : Matrix X X ℝ}
    (e : X ≃ Y) (he : M.submatrix e e = D) (h : EuclideanLE D B) :
    EuclideanLE M B := by
  have hd : M = D.submatrix e.symm e.symm := by
    rw [← he]
    ext i j
    simp only [submatrix_apply,Equiv.apply_symm_apply]
  rw [hd]
  exact rearrange _ h

end FourierSchur.CBuildBlank

end
end

-- C Four Slots
section

/-! C.4. At most three live intervals per scale. The extra slot stores
the current site until the next step, making all injections site-local. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourSlots
open Interpolation CFourKernel CFourRoute

variable {m L : ℕ} (A : Sites m L)

abbrev Code (L : ℕ) := Option (Fin (L+1) × Fin 3)

def code (L t z : ℕ) (hz : z < t) (ht : t ≤ 2^L) : Code L :=
  some (⟨level L t z,Nat.lt_succ_of_le (level_le _ _ _)⟩,
    ⟨t / 2^(level L t z) - z / 2^(level L t z) - 1,by
      have h := slot_bound hz ht
      dsimp only at h
      omega⟩)

theorem code_eq {t z y : ℕ} {hz : z < t} {hy : y < t} {ht : t ≤ 2^L} :
    code L t z hz ht = code L t y hy ht ↔
    level L t z = level L t y ∧ z/2^(level L t z) = y/2^(level L t z) := by
  simp only [code,Option.some.injEq,Prod.mk.injEq,Fin.mk.injEq]
  refine and_congr_right fun h => ?_
  have h₁ := slot_bound hz ht
  have h₂ := slot_bound hy ht
  dsimp only at h₁ h₂
  rw [← h] at h₂ ⊢
  omega

def slot (b : Bool) (i j : Fin m) : Code L :=
  if h : rank b j < rank b i then
    code L (A.tick b i) (A.tick b j) ((A.monotone b i j).mpr h) (A.cap b i)
  else none

theorem own (b : Bool) (i : Fin m) : slot A b i i = none := by simp [slot]

theorem before {b : Bool} {i j : Fin m} (_h : rank b j ≤ rank b i) :
    slot A b i j ≠ none ↔ rank b j < rank b i := by
  by_cases he : rank b j < rank b i
  · simp [slot,he,code]
  · simp [slot,he]

theorem coalesce {b : Bool} {i j k l : Fin m} (hk : rank b k ≤ rank b j)
    (hl : rank b l ≤ rank b j) (h : rank b j ≤ rank b i)
    (he : slot A b j k = slot A b j l) :
    slot A b i k = slot A b i l := by
  by_cases h₀ : slot A b j l = none
  · have h₁ := (before A hk).not.mp (not_not_intro (he.trans h₀))
    have h₂ := (before A hl).not.mp (not_not_intro h₀)
    rw [rank_eq.mp (le_antisymm hk (not_lt.mp h₁)),rank_eq.mp (le_antisymm hl (not_lt.mp h₂))]
  have h₁ := (before A hk).mp (by rw [he]; exact h₀)
  have h₂ := (before A hl).mp h₀
  rw [slot,slot,dif_pos h₁,dif_pos h₂,code_eq] at he
  rw [slot,slot,dif_pos (lt_of_lt_of_le h₁ h),dif_pos (lt_of_lt_of_le h₂ h),code_eq]
  have ht : A.tick b j ≤ A.tick b i :=
    le_of_not_gt fun e => (not_lt_of_ge h) ((A.monotone b j i).mp e)
  exact blocks_merge ht he.2

def rep (b : Bool) (i : Fin m) (s : Code L) : Fin m :=
  if h : ∃ j, rank b j ≤ rank b i ∧ slot A b i j = s then Classical.choose h else i

theorem rep_le (b : Bool) (i : Fin m) (s : Code L) :
    rank b (rep A b i s) ≤ rank b i := by
  unfold rep
  split
  · next h => exact (Classical.choose_spec h).1
  · exact le_rfl

theorem rep_slot {b : Bool} {i j : Fin m} (h : rank b j ≤ rank b i) :
    slot A b i (rep A b i (slot A b i j)) = slot A b i j := by
  unfold rep
  have he : ∃ l, rank b l ≤ rank b i ∧ slot A b i l = slot A b i j := ⟨j,h,rfl⟩
  rw [dif_pos he]
  exact (Classical.choose_spec he).2

theorem rep_before {b : Bool} {i j : Fin m} (h : rank b j < rank b i) :
    rank b (rep A b i (slot A b i j)) < rank b i := by
  rw [← before A (rep_le A _ _ _),rep_slot A h.le]
  exact (before A h.le).mpr h

theorem rep_lower {b : Bool} {i j : Fin m} (h : rank b j < rank b i) :
    lower A b i (rep A b i (slot A b i j)) = lower A b i j := by
  let v := rep A b i (slot A b i j)
  have h₁ : rank b v < rank b i := rep_before A h
  have e : slot A b i v = slot A b i j := rep_slot A h.le
  rw [slot,slot,dif_pos h₁,dif_pos h,code_eq] at e
  change lower A b i v = _
  unfold lower left
  rw [e.2,e.1]

def send (b : Bool) (i j : Fin m) (s : Code L) : Code L :=
  if i = j then s else slot A b i (rep A b j s)

theorem send_slot {b : Bool} {i j k : Fin m} (hk : rank b k ≤ rank b j)
    (h : rank b j ≤ rank b i) : send A b i j (slot A b j k) = slot A b i k := by
  unfold send
  split
  · next he => rw [he]
  · exact coalesce A (rep_le A _ _ _) hk h (rep_slot A hk)

def plan (D : Type) : Plan m (Code L × D) where
  go b i j s := (send A b i j s.1,s.2)
  refl := by intro b j s; simp [send]
  trans := by
    intro b i j k s hk hj
    refine Prod.ext ?_ rfl
    change send A b i j (send A b j k s.1) = send A b i k s.1
    by_cases he : j = k
    · subst j; simp [send]
    have hne : i ≠ k := by
      intro h
      subst i
      exact he (rank_eq.mp (le_antisymm hj hk))
    rw [show send A b j k s.1 = slot A b j (rep A b k s.1) by simp [send,he],
      send_slot A ((rep_le A b k _).trans hk) hj]
    simp [send,hne]

end FourierSchur.CFourSlots

end
end

-- C Two System
section

/-! # Block-tridiagonal systems used by Algorithm C.1

The bit at a site changes only its diagonal block. The coordinates of an
interval are indexed by its sites and one common finite set of lanes. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoSystem
open Matrix Finset
variable {ι : Type} {m : ℕ}

abbrev Block (ι : Type) := Matrix ι ι ℝ

structure Band (m : ℕ) (ι : Type) where
  diag : Fin m → Option Bool → Block ι
  lo : Fin m → Block ι
  hi : Fin m → Block ι

def diagonal (A : Band m ι) (p : Fin m → Bool) (U : Finset (Fin m)) (i : Fin m) : Block ι :=
  A.diag i (if i ∈ U then none else some (p i))

def entry (A : Band m ι) (p : Fin m → Bool) (U : Finset (Fin m))
    (i j : Fin m) : Block ι :=
  if i = j then diagonal A p U i else if j.val + 1 = i.val then A.lo i else
    if i.val + 1 = j.val then A.hi i else 0

def full (A : Band m ι) (p : Fin m → Bool) (U J : Finset (Fin m)) :
    Matrix (J × ι) (J × ι) ℝ :=
  Matrix.of fun i j => entry A p U i.1.val j.1.val i.2 j.2

def scale (L : ℕ) : ℝ := (2:ℝ)^(7500*L^2)

def precision (L : ℕ) : ℕ := 200000*L^2

structure Stable [Fintype ι] [DecidableEq ι] (A : Band m ι) (L : ℕ) : Prop where
  bound : ∀ (p : Fin m → Bool) (U J : Finset (Fin m)), CFourRoute.Interval J →
    IsUnit (full A p U J).det ∧ (∀ i j, |full A p U J i j| ≤ scale L) ∧
      ∀ i j, |(full A p U J)⁻¹ i j| ≤ scale L

def idx (i : Fin m) (a : ι) : (↑(univ : Finset (Fin m)) × ι) :=
  (⟨i,mem_univ _⟩,a)

def output [Fintype ι] [DecidableEq ι] (A : Band m ι) (p : Fin m → Bool)
    (i : Fin m) (a b : ι) : ℝ :=
  (full A p (Ici i) univ)⁻¹ (idx i a) (idx i b) / 2

end FourierSchur.CTwoSystem

end
end

-- C Four Coeff
section

/-! C.4. A dyadic-output implementation with no rounding at the moment
updates. Each expanded coefficient is quantized once on the common grid. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourCoeff
open Interpolation CFourKernel CFourPrincipal CFourPolynomial CFourNumeric Matrix Finset
variable {m L : ℕ}

abbrev Deg (L : ℕ) := Fin (degree L+1)

variable (A : Sites m L)

def power (b : Bool) (j : Fin m) (a : Deg L) :=
  (A.tick b j : ℝ)^a.val

def factor (i : Fin m) (c b : Bool) (j : Fin m) :=
  let s := scale L c
  Real.exp (logSum A i s) * s * signed 1 b / gap A b i j s

def raw (i : Fin m) (c b : Bool) (j : Fin m) (a : Deg L) :=
  factor A i c b j * poly (degree L) (lower A b i j) (gap A b i j (scale L c)) a.val

def diagonal (i : Fin m) (c : Bool) :=
  quantize (budget L) (Real.exp (logSum A i (scale L c)))

def coeff (i : Fin m) (c b : Bool) (j : Fin m) (a : Deg L) :=
  quantize (budget L) (raw A i c b j a)

def rounded : Output m :=
  of fun i j => if j = i.1 then diagonal A i.1 i.2 else
    ∑ a, coeff A i.1 i.2 (dir i.1 j) j a * power A (dir i.1 j) j a

theorem power_bound (b : Bool) (j : Fin m) (a : Deg L) :
    |power A b j a| ≤ size L^(degree L) := by
  have ha : a.val ≤ degree L := Nat.le_of_lt_succ a.isLt
  have ht : (A.tick b j : ℝ) ≤ size L := by unfold size; exact_mod_cast A.cap b j
  rw [power,abs_of_nonneg (by positivity)]
  exact (pow_le_pow_left₀ (by positivity) ht _).trans (pow_le_pow_right₀ (one_size L) ha)

theorem power_budget (b : Bool) (j : Fin m) (a : Deg L) : |power A b j a| ≤ budget L :=
  (power_bound A b j a).trans (pow_le_pow_right₀ (one_size L) (by unfold degree; omega))

theorem exp_budget (i : Fin m) (c : Bool) :
    |Real.exp (logSum A i (scale L c))| ≤ budget L/2 := by
  have hs := A.large
  have hh : size L^2 ≤ size L^28 := pow_le_pow_right₀ (one_size L) (by decide)
  exact (exp_bound A i (scale_bound A.geom.big c)).trans
    (by nlinarith [budget_big hs])

theorem diag_bound (i : Fin m) (c : Bool) : |diagonal A i c| ≤ budget L :=
  quantize_bound (budget_two A.large) (exp_budget A i c)

theorem raw_bound (i : Fin m) (c b : Bool) {j : Fin m} (h : rank b j < rank b i)
    (a : Deg L) : |raw A i c b j a| ≤ budget L/2 := by
  let N := size L
  have hN : 32 ≤ N := A.large
  have hn := one_size L
  have hs := scale_bound A.geom.big c
  have hd := (separation A h hs).1
  have h₁ : |lower A b i j| ≤ N := by
    have he := (cell ((A.monotone b i j).mpr h) L).1.trans (A.cap b j)
    unfold lower N size
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast he
  have h₂ : |factor A i c b j| ≤ N^2 := by
    have hb : |signed 1 b| = 1 := by cases b <;> norm_num [signed]
    have hp : 0 < gap A b i j (scale L c) := by linarith
    simp only [factor,abs_div,abs_mul,hb,mul_one,abs_of_pos hp]
    rw [div_le_iff₀ hp]
    have he := mul_le_mul (exp_bound A i hs) hs (abs_nonneg _) (by unfold N at hN; positivity)
    apply he.trans
    change 3*N*(1/2) ≤ N^2 * _
    nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg N)]
  have hD : ((degree L):ℝ)+1 ≤ N^3 := by simpa using degree_le hN
  have h₃ := poly_bound (a := a.val) A.geom.big h₁ hd hD
  rw [raw,abs_mul]
  apply (mul_le_mul h₂ h₃ (abs_nonneg _) (sq_nonneg _)).trans
  have := L_pos hN
  rw [le_div_iff₀ (by norm_num),← pow_add]
  calc
    _ ≤ N^(2+(3*degree L+3))*N := mul_le_mul_of_nonneg_left (by linarith) (by unfold N; positivity)
    _ = N^(2+(3*degree L+3)+1) := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hn (by unfold degree; omega)

theorem coeff_bound (i : Fin m) (c b : Bool) {j : Fin m} (h : rank b j < rank b i)
    (a : Deg L) : |coeff A i c b j a| ≤ budget L :=
  quantize_bound (budget_two A.large) (raw_bound A i c b h a)

theorem raw_expansion (i : Fin m) (c : Bool) {j : Fin m} (h : j ≠ i) :
    (∑ a, raw A i c (dir i j) j a * power A (dir i j) j a) = ideal A (i,c) j := by
  unfold raw power
  simp_rw [mul_assoc,← Finset.mul_sum,poly_eq]
  simp only [ideal,of_apply,kernelRow,if_neg h,factor,reciprocal,fraction,degree]
  ring

theorem loss (hN : 32 ≤ size L) :
    ((degree L + 1:ℕ):ℝ) * ((1/budget L) * size L^(degree L)) ≤ 1/size L^90 := by
  have hp : 0 < size L := by linarith
  have hb : 0 < budget L := by linarith [budget_two hN]
  apply (mul_le_mul_of_nonneg_right (degree_le hN) (by positivity :
    0 ≤ 1 / budget L * size L ^ degree L)).trans
  rw [one_div,inv_mul_eq_div,← mul_div_assoc,div_le_div_iff₀ hb (by positivity),
    one_mul,← pow_add,← pow_add]
  have := L_pos hN
  exact pow_le_pow_right₀ (one_size _) (by unfold degree; omega)

theorem rounded_error (i : Fin m × Bool) (j : Fin m) :
    |rounded A i j - ideal A i j| ≤ 1/size L^90 := by
  have h := A.large
  have hp : 0 < budget L := by linarith [budget_two h]
  rcases i with ⟨i,c⟩
  by_cases he : j = i
  · subst j
    simp only [rounded,of_apply,if_true,ideal,kernelRow,mul_one,diagonal]
    have := L_pos h
    have le : size L ^ 90 ≤ budget L := pow_le_pow_right₀ (one_size _) (by omega)
    have hn := one_size L
    exact (quantize_close hp _).trans (one_div_le_one_div_of_le (by positivity) le)
  rw [← raw_expansion A i c he]
  simp only [rounded,of_apply,if_neg he,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (loss h)
  calc
    _ ≤ ∑ _ : Deg L, 1/budget L * size L^(degree L) := by
      apply sum_le_sum
      intro a _
      rw [← sub_mul,abs_mul]
      exact mul_le_mul (quantize_close hp _) (power_bound A _ _ _) (abs_nonneg _) (by positivity)
    _ = _ := by simp [Deg]

end FourierSchur.CFourCoeff

end
end

-- C Four Exponent
section

/-! C.4. Bounds on the argument of the bounded-range exponential primitive.
The lower bound uses the denominator product with shifts split symmetrically. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourExponent
open Interpolation CFourKernel CFourNumeric Finset
variable {m L : ℕ} (A : Sites m L)

theorem lower_exp (i : Fin m) {s : ℝ} (hs : |s| ≤ 1/2) :
    Real.exp (-logShift A.x i s) ≤ (size L / (1/2))^2 := by
  let y : Nodes m := fun k => if k = i then A.x k+s/2 else A.x k-s/2
  have hy : ∀ k, |y k - A.x k| ≤ (1-1/2)/2 := by
    intro k
    unfold y
    split <;> rw [abs_le] <;> constructor <;>
      linarith [(abs_le.mp hs).1,(abs_le.mp hs).2]
  have he : den y i = omitProd A.x (A.x i+s) i := by
    unfold den omitProd
    apply prod_congr rfl
    intro j hj
    have h := (mem_erase.mp hj).1
    simp [y,h]
    ring
  have h := denominator_ratio A.geom (ξ := 1/2) (by norm_num) (by norm_num) hy i
  rw [he] at h
  rw [Real.exp_neg,diagonal_log_shift A.geom i hs,row,inv_div]
  exact (le_abs_self _).trans h

theorem exact_range (i : Fin m) {s : ℝ} (hs : |s| ≤ 1/2) :
    |logShift A.x i s| ≤ 2*((L:ℝ)+1) := by
  have h₁ := row_bound A.geom i i hs
  rw [← diagonal_log_shift A.geom i hs,abs_of_pos (Real.exp_pos _)] at h₁
  have h₂ := lower_exp A i hs
  have h₃ : (size L / (1/2))^2 = (2:ℝ)^((L+1)*2) := by
    rw [size,pow_mul,pow_succ]
    ring
  rw [h₃] at h₂
  have ht : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hh := Real.log_le_log (Real.exp_pos _) h₁
  have hh' := Real.log_le_log (Real.exp_pos _) h₂
  rw [Real.log_exp,size,Real.log_pow] at hh
  rw [Real.log_exp,Real.log_pow] at hh'
  push_cast at hh'
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) L)]

theorem argument_range (i : Fin m) {s : ℝ} (hs : |s| ≤ 1/2) :
    |logSum A i s| ≤ ((2*L+3 : ℕ):ℝ) := by
  have h := (log_error A i hs).trans (log_small A.large)
  have h' := exact_range A i hs
  push_cast
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,
    (abs_le.mp h').1,(abs_le.mp h').2]

def corrected (i : Fin m) (s : ℝ) (alg : ℝ → ℝ) (j : Fin m) :=
  let d := gap A (dir i j) i j s
  logarithm A i s j + (alg d - Real.log d)

def argument (i : Fin m) (s : ℝ) (alg : ℝ → ℝ) :=
  ∑ j ∈ univ.erase i, (corrected A i s alg j - corrected A i 0 alg j)

theorem argument_error (i : Fin m) {s : ℝ} (hs : |s| ≤ 1/2) {alg : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ d, 1/2 ≤ d → |alg d - Real.log d| ≤ δ) :
    |argument A i s alg - logSum A i s| ≤ size L*δ := by
  have he (u : ℝ) (hu : |u| ≤ 1/2) (j : Fin m) (hj : j ≠ i) :
      |corrected A i u alg j - logarithm A i u j| ≤ δ := by
    simpa only [corrected,add_sub_cancel_left] using h _ (separation A (i := i)
      (b := dir i j) (j := j) (rank_lt.mpr ⟨hj,rfl⟩) hu).1
  rw [argument,logSum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ univ.erase i, 2*δ := by
      apply sum_le_sum
      intro j hj
      have hh := (mem_erase.mp hj).1
      have h₁ := abs_le.mp (he s hs j hh)
      have h₂ := abs_le.mp (he 0 (by norm_num) j hh)
      rw [abs_le]
      constructor <;> linarith
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hδ
      have hc : ((univ.erase i).card : ℝ) ≤ m := by
        exact_mod_cast (show (univ.erase i).card ≤ m by simp)
      linarith [A.count]

theorem exponential_error (i : Fin m) {s : ℝ} (hs : |s| ≤ 1/2) {alg : ℝ → ℝ} {δ v : ℝ}
    (hδ : 0 ≤ δ) (hsmall : size L*δ ≤ 1) (h : ∀ d, 1/2 ≤ d → |alg d - Real.log d| ≤ δ)
    (hv : |v - Real.exp (argument A i s alg)| ≤ δ) :
    |v - Real.exp (logSum A i s)| ≤ δ + 2*(size L*δ)*(3*size L) := by
  have he := argument_error A i hs hδ h
  have ht := (Real.abs_exp_sub_one_le (he.trans hsmall)).trans
    (mul_le_mul_of_nonneg_left he (by norm_num))
  apply (abs_sub_le _ (Real.exp (argument A i s alg)) _).trans
  apply add_le_add hv
  rw [show Real.exp (argument A i s alg) - Real.exp (logSum A i s) =
      (Real.exp (argument A i s alg - logSum A i s)-1) * Real.exp (logSum A i s) by
      rw [sub_mul,← Real.exp_add,sub_add_cancel,one_mul],abs_mul]
  exact mul_le_mul ht (exp_bound A i hs) (abs_nonneg _) ((abs_nonneg _).trans ht)

end FourierSchur.CFourExponent

end
end

-- C Four Resolvent
section

/-! C.4 and the first step of C.2. The rectangular transferred output
has a uniform error bound for every principal query. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourResolvent
open Interpolation CFourPrincipal CFourSystem Matrix Finset

variable {m : ℕ} {x : Nodes m} {N : ℝ} {F : Output m}

theorem mul_entry {X Y Z : Type} [Fintype Y] {A : Matrix X Y ℝ} {B : Matrix Y Z ℝ}
    {a b : ℝ} (hc : (Fintype.card Y : ℝ) ≤ N) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b)
    (i : X) (j : Z) : |(A*B) i j| ≤ N*(a*b) := by
  rw [Matrix.mul_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Y, a*b := by
      apply sum_le_sum
      intro y _
      rw [abs_mul]
      exact mul_le_mul (hA _ _) (hB _ _) (abs_nonneg _) ha
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hc (mul_nonneg ha hb)

theorem resolvent (gx : Geometry x N) (hN : 32 ≤ N) (hm : 2*(m : ℝ) ≤ N)
    (he : ∀ i j, |F i j - E x (shiftScale N) i j| ≤ 1/N^81)
    (p : Bits m) (U J : Finset (Fin m)) :
    let M := restricted (A x (shiftScale N) p U) J
    let B := restricted (selected p U F) J
    IsUnit B.det ∧ EuclideanLE B⁻¹ (2*N^28) ∧
    EuclideanLE (rowsOn J F * B⁻¹ - rowsOn J (E x (shiftScale N)) * M⁻¹) (1/N^20) := by
  intro M B
  let T := E x (shiftScale N)
  have hp : 0 < N := by linarith
  have h1 : 1 ≤ N := by linarith
  have hc := CFourPrincipal.card_le (by linarith : (m:ℝ) ≤ N) J
  have hξ := one_le_pow₀ h1 (n := 12)
  have hM : IsUnit M.det ∧ ∀ i j, |M⁻¹ i j| ≤ (N/(1/N^12))^2*N :=
    principal_bound gx (ξ := 1/N^12) (by positivity) ((div_le_one (by positivity)).mpr hξ) p U J
  rw [show (N/(1/N^12))^2*N = N^27 by rw [div_div_eq_mul_div]; ring] at hM
  obtain ⟨hu,hb⟩ := principal gx hN (by linarith) he p U J
  have hd : ∀ i j, |(M-B) i j| ≤ 1/N^81 := by
    intro i j
    have h := selected_close p U he i.val j.val
    rw [selected_E,abs_sub_comm] at h
    exact h
  have hi : ∀ i j, |(B⁻¹-M⁻¹) i j| ≤ 2/N^24 := by
    have h₀ : B⁻¹ - M⁻¹ = B⁻¹ * (M-B) * M⁻¹ := by
      rw [Matrix.mul_sub,Matrix.nonsing_inv_mul _ hu,Matrix.sub_mul,Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hM.1,Matrix.mul_one,Matrix.one_mul]
    rw [h₀,show 2/N^24 = N*(N*(2*N^28*(1/N^81))*N^27) by field_simp]
    exact mul_entry hc (by positivity) (by positivity)
      (mul_entry hc (by positivity) (by positivity) hb hd) hM.2
  refine ⟨hu,?_,?_⟩
  · rw [show 2*N^28 = N*(2*N^27) by ring]
    refine euclidean_of_entries hp.le hc hc (by positivity) fun i j => ?_
    have ht := hi i j
    rw [Matrix.sub_apply] at ht
    have ht' : 2/N^24 ≤ N^27 := by
      have h : 2 ≤ N^27 := (show 2 ≤ N by linarith).trans (le_self_pow₀ h1 (by decide))
      exact (div_le_self (by norm_num : (0:ℝ) ≤ 2) (one_le_pow₀ h1)).trans h
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2,
      (abs_le.mp (hM.2 i j)).1,(abs_le.mp (hM.2 i j)).2]
  have ha : ∀ i j, |rowsOn J T i j| ≤ N := by
    intro i j
    apply row_bound gx i.1.val j.val
    have := shiftScale_bounds gx.big
    unfold signed
    split <;> simp [abs_of_nonneg this.1] <;> linarith [this.2]
  have hd' : ∀ i j, |(rowsOn J F - rowsOn J T) i j| ≤ 1/N^81 :=
    fun i j => he _ _
  have hc' : (Fintype.card (Out J) : ℝ) ≤ N := by
    have hk := CFourPrincipal.card_le (le_refl (m:ℝ)) J
    simp only [Out,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    linarith
  rw [show 1/N^20 = N*(1/N^21) by field_simp]
  refine euclidean_of_entries hp.le hc' hc (by positivity) fun i j => ?_
  have e : rowsOn J F * B⁻¹ - rowsOn J T * M⁻¹ =
      (rowsOn J F - rowsOn J T)*B⁻¹ + rowsOn J T*(B⁻¹-M⁻¹) := by
    rw [Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [e,Matrix.add_apply]
  have h₂ := mul_entry hc (by positivity) (by positivity) hd' hb i j
  have h₃ := mul_entry hc hp.le (by positivity) ha hi i j
  apply (abs_add_le _ _).trans ((add_le_add h₂ h₃).trans _)
  rw [show N*(1/N^81*(2*N^28)) = 2/N^52 by field_simp,
    show N*(N*(2/N^24)) = 2/N^22 by field_simp]
  have hle : 2/N^52 ≤ 2/N^22 := div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (pow_le_pow_right₀ h1 (by decide))
  apply (add_le_add_left hle _).trans
  rw [← add_div,show 1/N^21 = N/N^22 by field_simp]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end FourierSchur.CFourResolvent

end
end

-- Refine Lists Core
section

/-! # Algorithm 4.2. Consecutive nonempty lists from sorted group labels

The number of lists counts occupied labels. It does not depend on the
size of the ambient alphabet or the number of possible prefixes. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.RefineLists
open Finset COneLaw

variable {n : ℕ} {α : Type} [LinearOrder α]

def labels (g : Fin n → α) := univ.image g
abbrev Block (g : Fin n → α) := Fin (labels g).card

def value (g : Fin n → α) (b : Block g) := ((labels g).orderIsoOfFin rfl b).val

theorem value_strict (g : Fin n → α) : StrictMono (value g) :=
  ((labels g).orderEmbOfFin rfl).strictMono

def fiber (g : Fin n → α) (b : Block g) := univ.filter (fun i => g i = value g b)

theorem positive (g : Fin n → α) (b : Block g) : 0 < (fiber g b).card := by
  obtain ⟨i,hi,he⟩ := mem_image.mp ((labels g).orderIsoOfFin rfl b).property
  exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hi,he⟩⟩

abbrev Within (g : Fin n → α) (b : Block g) := Fin (fiber g b).card

def locate (g : Fin n → α) (x : Σ b, Within g b) : Fin n :=
  ((fiber g x.1).orderIsoOfFin rfl x.2).val

theorem group_locate (g : Fin n → α) (b : Block g) (i : Within g b) :
    g (locate g ⟨b,i⟩) = value g b :=
  (mem_filter.mp ((fiber g b).orderIsoOfFin rfl i).property).2

theorem locate_strict (g : Fin n → α) (b : Block g) :
    StrictMono (fun i : Within g b => locate g ⟨b,i⟩) :=
  ((fiber g b).orderEmbOfFin rfl).strictMono

theorem locate_bijective (g : Fin n → α) : Function.Bijective (locate g) := by
  constructor
  · rintro ⟨b,i⟩ ⟨c,j⟩ h
    have e : b = c := (value_strict g).injective
      ((group_locate g b i).symm.trans ((congrArg g h).trans (group_locate g c j)))
    subst c
    have he : i = j := (locate_strict g b).injective h
    subst j
    rfl
  · intro i
    obtain ⟨b,hb⟩ := ((labels g).orderIsoOfFin rfl).surjective
      ⟨g i,mem_image_of_mem g (mem_univ i)⟩
    have hi : i ∈ fiber g b :=
      mem_filter.mpr ⟨mem_univ _, (congrArg Subtype.val hb).symm⟩
    obtain ⟨j,hj⟩ := ((fiber g b).orderIsoOfFin rfl).surjective ⟨i,hi⟩
    exact ⟨⟨b,j⟩,congrArg Subtype.val hj⟩

def scatter (g : Fin n → α) : (Σ b, Within g b) ≃ Fin n :=
  Equiv.ofBijective (locate g) (locate_bijective g)

theorem group_scatter (g : Fin n → α) (b : Block g) (i : Within g b) :
    g (scatter g ⟨b,i⟩) = value g b := group_locate g b i

theorem earlier {g : Fin n → α} (hg : Monotone g) {b c : Block g} (h : c < b)
    (i : Within g b) (j : Within g c) :
    scatter g ⟨c,j⟩ < scatter g ⟨b,i⟩ := by
  apply lt_of_not_ge
  intro e
  have he := hg e
  rw [group_scatter g b i,group_scatter g c j] at he
  exact (value_strict g h).not_ge he

theorem count_before (i : Fin n) : (∑ j : Fin n, if j < i then 1 else 0) = i.val := by
  rw [← card_filter]
  have h : univ.filter (fun j : Fin n => j < i) = Iio i := by ext; simp
  rw [h,Fin.card_Iio]

theorem scatter_order {g : Fin n → α} (hg : Monotone g) (b : Block g) (i : Within g b) :
    (scatter g ⟨b,i⟩).val = (∑ c ∈ Iio b, (fiber g c).card) + i.val := by
  rw [← count_before, ← Equiv.sum_comp (scatter g), Fintype.sum_sigma]
  have ht : (∑ c : Block g, if c < b then (fiber g c).card else 0) =
      ∑ c ∈ Iio b, (fiber g c).card := by
    rw [← sum_filter]
    congr 1
    ext
    simp
  have hu : (∑ c : Block g, if c = b then i.val else 0) = i.val := by simp
  rw [← ht,← hu,← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rcases lt_trichotomy c b with h|h|h
  · simp [earlier hg h i,h,h.ne,Within]
  · subst c
    have he (j : Within g b) :
        scatter g ⟨b,j⟩ < scatter g ⟨b,i⟩ ↔ j < i := (locate_strict g b).lt_iff_lt
    simp only [he,lt_self_iff_false,if_false,if_true,zero_add]
    exact count_before i
  · have he (j : Within g c) : ¬ scatter g ⟨c,j⟩ < scatter g ⟨b,i⟩ :=
      (earlier hg h j i).not_gt
    simp [he,h.not_gt,h.ne']

def grouped (g : Fin n → α) (hg : Monotone g) (p : Fin n → ℤ)
    (hp : ∀ i j, i < j → g i = g j → p i < p j)
    (hb : ∀ i, -(n:ℤ) ≤ p i ∧ p i ≤ n) : Lists n n where
  count := (labels g).card
  len b := (fiber g b).card
  positive := positive g
  ix := scatter g
  ix_order := scatter_order hg
  x b j := p (scatter g ⟨b,j⟩)
  mono b := by
    intro i j hij
    exact hp _ _ (locate_strict g b hij) ((group_scatter g b i).trans (group_scatter g b j).symm)
  bound _ _ := hb _
  le := le_rfl

theorem grouped_coord (g : Fin n → α) (hg : Monotone g) (p : Fin n → ℤ)
    (hp : ∀ i j, i < j → g i = g j → p i < p j)
    (hb : ∀ i, -(n:ℤ) ≤ p i ∧ p i ≤ n) (i : Fin n) :
    (grouped g hg p hp hb).coord i = p i := by
  obtain ⟨⟨b,j⟩,rfl⟩ := (grouped g hg p hp hb).ix.surjective i
  rw [Lists.coord_ix]
  rfl

theorem grouped_block (g : Fin n → α) (hg : Monotone g) (p : Fin n → ℤ)
    (hp : ∀ i j, i < j → g i = g j → p i < p j)
    (hb : ∀ i, -(n:ℤ) ≤ p i ∧ p i ≤ n) (i j : Fin n) :
    (grouped g hg p hp hb).block i = (grouped g hg p hp hb).block j ↔ g i = g j := by
  let L := grouped g hg p hp hb
  obtain ⟨⟨b,k⟩,rfl⟩ := L.ix.surjective i
  obtain ⟨⟨c,l⟩,rfl⟩ := L.ix.surjective j
  change L.block (L.ix ⟨b,k⟩) = L.block (L.ix ⟨c,l⟩) ↔ _
  rw [L.block_ix,L.block_ix]
  have hb' : g (L.ix ⟨b,k⟩) = value g b := group_scatter g b k
  have hc' : g (L.ix ⟨c,l⟩) = value g c := group_scatter g c l
  exact ⟨fun h => hb'.trans ((congrArg (value g) h).trans hc'.symm),
    fun h => (value_strict g).injective (hb'.symm.trans (h.trans hc'))⟩

end FourierSchur.RefineLists

end
end

-- Refine Lists Product
section

/-! # Algorithm 4.2. A product for all occupied prefix blocks

Reordering the original positions leaves the product of symmetric pair
factors unchanged. This includes factors equal to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.RefineLists
open Finset COneLaw
variable {n : ℕ}

theorem upper_extend (i : Fin n) (f : Fin n → ℝ) :
    (∏ j ∈ Ioi i, f j) = ∏ j, if i < j then f j else 1 := by
  rw [← prod_filter]
  congr 1
  ext
  simp

theorem cross (f : Fin n → Fin n → ℝ) (h : ∀ i, f i i = 1) :
    (∏ i, ∏ j ∈ Ioi i, f i j * f j i) = ∏ i, ∏ j, f i j := by
  simp only [upper_extend]
  have he (i j : Fin n) :
      (if i < j then f i j * f j i else 1) =
      (if i < j then f i j else 1) * (if i < j then f j i else 1) := by
    split <;> simp
  simp only [he,prod_mul_distrib]
  rw [prod_comm (f:=fun i j => if i < j then f j i else 1), ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with e|e|e
  · simp [e,e.not_gt]
  · subst j
    simp [h]
  · simp [e,e.not_gt]

theorem prod_reorder (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin n → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    (∏ i, ∏ j ∈ Ioi i, f (σ i) (σ j)) = ∏ i, ∏ j ∈ Ioi i, f i j := by
  let g := fun i j => if i < j then f i j else 1
  have hd (i : Fin n) : g i i = 1 := by simp [g]
  have ht (τ : Equiv.Perm (Fin n)) :
      (∏ i, ∏ j ∈ Ioi i, f (τ i) (τ j)) = ∏ i, ∏ j, g i j := by
    have hp (i : Fin n) : (∏ j, g (τ i) (τ j)) = ∏ j, g (τ i) j :=
      Equiv.prod_comp τ (g (τ i))
    have ha := cross (fun i j => g (τ i) (τ j)) (fun i => hd _)
    simp_rw [hp] at ha
    rw [Equiv.prod_comp τ (fun i => ∏ j, g i j)] at ha
    refine (prod_congr rfl fun i _ => prod_congr rfl fun j hj => ?_).trans ha
    have hn := τ.injective.ne (mem_Ioi.mp hj).ne
    rcases hn.lt_or_gt with h|h
    · simp [g,h,h.not_gt]
    · simp [g,h,h.not_gt,hf (τ i) (τ j)]
  exact (ht σ).trans (ht (Equiv.refl _)).symm

theorem grouped_prod (L : Lists n n) (F : Fin n → Fin n → ℝ) :
    (∏ b, ∏ i : Fin (L.len b), ∏ j ∈ Ioi i, F (L.ix ⟨b,i⟩) (L.ix ⟨b,j⟩)) =
    ∏ i, ∏ j ∈ Ioi i, if L.block i = L.block j then F i j else 1 := by
  rw [← Equiv.prod_comp L.ix,Fintype.prod_sigma]
  refine prod_congr rfl fun b _ => prod_congr rfl fun i _ => ?_
  rw [← prod_filter]
  refine prod_bij (fun j _ => L.ix ⟨b,j⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    exact mem_filter.mpr ⟨mem_Ioi.mpr (L.ix_mono b (mem_Ioi.mp hj)),
      (L.block_ix b i).trans (L.block_ix b j).symm⟩
  · intro j _ k _ he
    exact (L.ix_mono b).injective he
  · intro j hj
    obtain ⟨⟨c,k⟩,rfl⟩ := L.ix.surjective j
    obtain ⟨hk,hb⟩ := mem_filter.mp hj
    rw [L.block_ix,L.block_ix] at hb
    subst c
    exact ⟨k,mem_Ioi.mpr ((L.ix_mono b).lt_iff_lt.mp (mem_Ioi.mp hk)),rfl⟩

def ratio (p : Fin n → ℤ) (z : Fin n → Bool) (i j : Fin n) : ℝ :=
  ((p j + (if z j then 1 else 0) : ℝ) - (p i + (if z i then 1 else 0) : ℝ)) /
    ((p j:ℝ) - p i)

theorem block_probability (L : Lists n n) (z : Fin n → Bool) (b : Fin L.count) :
    Refinement.prob (L.nodes b) 1 (L.read z b) = ((2:ℝ)^(L.len b))⁻¹ *
      ∏ i : Fin (L.len b), ∏ j ∈ Ioi i, ratio L.coord z (L.ix ⟨b,i⟩) (L.ix ⟨b,j⟩) := by
  simp only [Refinement.prob, Matrix.det_vandermonde,ratio,L.coord_ix,L.read_ix,
    Refinement.moved,Lists.nodes,prod_div_distrib]
  rw [div_mul_eq_div_div_swap,div_eq_inv_mul]

theorem probability (L : Lists n n) (z : Fin n → Bool) :
    P L z = ((2:ℝ)^n)⁻¹ * ∏ i, ∏ j ∈ Ioi i,
      if L.block i = L.block j then ratio L.coord z i j else 1 := by
  unfold P
  simp_rw [block_probability]
  rw [prod_mul_distrib,prod_inv_distrib,prod_pow_eq_pow_sum,L.total,grouped_prod]

end FourierSchur.RefineLists

end
end

-- C One Law Pad
section

/-! # C.1. Inert positions and retained boundaries

Any increasing embedding of the occupied sites into the actual tape
is allowed. All remaining sites hold zero. An impossible prefix has
zero mass, so its conditional probability is defined to be zero.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.COneLawPad
open Finset Interpolation COneLaw
open scoped Classical

variable {m n N k : ℕ} (e : Fin m ↪o Fin k)

def pad (z : Bits m) (i : Fin k) : Bool :=
  if h : i ∈ Set.range e then z h.choose else false

def take (v : Bits k) (j : Fin m) : Bool := v (e j)

theorem pad_at (z : Bits m) (j : Fin m) : pad e z (e j) = z j := by
  have h : e j ∈ Set.range e := ⟨j,rfl⟩
  rw [pad,dif_pos h,e.injective h.choose_spec]

theorem pad_blank (z : Bits m) (i : Fin k) (hi : i ∉ Set.range e) :
    pad e z i = false := by rw [pad,dif_neg hi]

theorem take_pad (z : Bits m) : take e (pad e z) = z := by
  funext j
  exact pad_at e z j

theorem injective : Function.Injective (pad e) :=
  Function.LeftInverse.injective (g:=take e) (take_pad e)

def lift (f : Bits m → ℝ) (y : Bits k) : ℝ :=
  if pad e (take e y) = y then f (take e y) else 0

theorem lift_pad (f : Bits m → ℝ) (z : Bits m) : lift e f (pad e z) = f z := by
  simp [lift,take_pad]

theorem lift_outside (f : Bits m → ℝ) (y : Bits k) (h : y ∉ Set.range (pad e)) :
    lift e f y = 0 := by
  exact if_neg (fun he => h ⟨_,he⟩)

theorem lift_blank (f : Bits m → ℝ) (y : Bits k) (i : Fin k) (hi : i ∉ Set.range e)
    (hy : y i = true) : lift e f y = 0 := by
  apply lift_outside
  rintro ⟨z,rfl⟩
  rw [pad_blank e z i hi] at hy
  contradiction

theorem nonnegative {f : Bits m → ℝ} (hf : ∀ z, 0 ≤ f z) (y : Bits k) :
    0 ≤ lift e f y := by
  unfold lift
  split
  · exact hf _
  · exact le_rfl

theorem normalized {f : Bits m → ℝ} (hf : ∑ z, f z = 1) : ∑ y, lift e f y = 1 := by
  rw [← hf]
  exact (Fintype.sum_of_injective _ (injective e) f (lift e f)
    (lift_outside e f) (fun z => (lift_pad e f z).symm)).symm

theorem distance (L : Lists m n) (h : 0<N) :
    ∑ y, (Real.sqrt (lift e (P L) y)-Real.sqrt (lift e (Q L N) y))^2 ≤
      ((n:ℝ)/(N:ℝ)^6)^2 := by
  refine le_trans (le_of_eq (Eq.symm ?_)) (distance_sq L h)
  refine Fintype.sum_of_injective _ (injective e) _ _ ?_ ?_
  · intro y hy
    simp [lift_outside e _ y hy]
  · intro z
    simp [lift_pad]

theorem filtered (f : Bits m → ℝ) (p : Bits k → Prop) [DecidablePred p] :
    (∑ y with p y, lift e f y) = ∑ z with p (pad e z), f z := by
  rw [sum_filter,sum_filter]
  symm
  refine Fintype.sum_of_injective _ (injective e) _ _ ?_ ?_
  · intro y hy
    simp [lift_outside e f y hy]
  · intro z
    simp [lift_pad]

/-- Remainder bits after i are irrelevant, whether occupied or blank. -/
def Valid (v : Bits k) (i : Fin k) : Prop :=
  ∀ r < i, r ∉ Set.range e → v r = false

theorem matches_live (v : Bits k) (j : Fin m) (h : Valid e v (e j)) (z : Bits m) :
    (∀ r < e j, pad e z r = v r) ↔ (∀ t < j, z t = take e v t) := by
  constructor
  · intro hv t ht
    exact (pad_at e z t).symm.trans (hv _ (e.strictMono ht))
  · intro hz r hr
    by_cases he : r ∈ Set.range e
    · obtain ⟨t,rfl⟩ := he
      exact (pad_at e z t).trans (hz t (e.lt_iff_lt.mp hr))
    · exact (pad_blank e z r he).trans (h r hr he).symm

def chance (f : Bits k → ℝ) (v : Bits k) (i : Fin k) : ℝ :=
  (∑ y : Bits k with (∀ r < i, y r = v r) ∧ y i = false, f y) /
  (∑ y : Bits k with ∀ r < i, y r = v r, f y)

theorem valid_pad (z : Bits m) (i : Fin k) : Valid e (pad e z) i :=
  fun r _ hr => pad_blank e z r hr

theorem conditional_live (L : Lists m n) (N : ℕ) (v : Bits k) (j : Fin m)
    (h : Valid e v (e j)) :
    chance (lift e (Q L N)) v (e j) = COneLaw.cond L N (take e v) j := by
  rw [chance,filtered,filtered]
  simp only [matches_live e v j h,pad_at,COneLaw.cond]

theorem conditional_invalid (f : Bits m → ℝ) (v : Bits k) (i : Fin k)
    (h : ¬Valid e v i) : chance (lift e f) v i = 0 := by
  have he (z : Bits m) : ¬(∀ r < i, pad e z r = v r) := by
    intro hh
    exact h (fun r hr h' => (hh r hr).symm.trans (pad_blank e z r h'))
  rw [chance,filtered,filtered]
  simp [he]

theorem conditional_blank (L : Lists m n) (hN : 32*n ≤ N) (v : Bits k)
    (i : Fin k) (hi : i ∉ Set.range e) (h : Valid e v i) :
    chance (lift e (Q L N)) v i = 1 := by
  rw [chance,filtered,filtered]
  simp only [pad_blank e _ i hi,and_true]
  apply div_self
  apply ne_of_gt
  apply sum_pos (fun z _ => Q_pos L hN z)
  refine ⟨take e v,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro r hr
  by_cases he : r ∈ Set.range e
  · obtain ⟨t,rfl⟩ := he
    exact pad_at e (take e v) t
  · exact (pad_blank e _ _ he).trans (h r hr he).symm

end FourierSchur.COneLawPad

end
end

-- Transport Growth
section

/-! Explicit polynomial-per-bracket estimate in (G.2). -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TransportGrowth

theorem growth {B : ℝ} {L n : ℕ} (hL : 4 ≤ L) (hn : n ≤ L)
    (hB : 0 ≤ B) (hb : B ≤ 12 * L) :
    4^n * ((n+1).factorial : ℝ) * B^(n+2) ≤ (L : ℝ)^(9*(n+1)) := by
  have h₁ : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have h₂ : (n : ℝ)+1 ≤ 2*L := by exact_mod_cast (show n+1 ≤ 2*L by omega)
  have h₃ : (12 : ℝ)*L ≤ (L : ℝ)^3 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
  have h₄ : (4 : ℝ)^n ≤ 4^(n+1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
  have h₅ : ((n+1).factorial : ℝ) ≤ (n+1 : ℝ)^(n+1) := by
    exact_mod_cast Nat.factorial_le_pow (n+1)
  have h₆ : 4^n * ((n+1).factorial : ℝ) ≤ ((L : ℝ)^3)^(n+1) := by
    refine (mul_le_mul h₄ h₅ (by positivity) (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h₇ : B^(n+2) ≤ ((L : ℝ)^3)^(2*(n+1)) := by
    refine (pow_le_pow_left₀ hB (hb.trans h₃) _).trans ?_
    exact pow_le_pow_right₀ (by linarith) (by omega)
  refine (mul_le_mul h₆ h₇ (by positivity) (by positivity)).trans ?_
  rw [← pow_add, ← pow_mul]
  exact le_of_eq (by congr 1; omega)

theorem growth_factor {δ : ℂ} {D : ℝ} {d w K L : ℕ} (hL : 4 ≤ L) (hk : K ≤ L+2)
    (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D) (hw : (w : ℝ) ≤ 2*D) (hδ : ‖δ‖ = D⁻¹) :
    ‖δ‖ * (4 * ((d : ℝ) + w + K)) ≤ 12 * L := by
  have hl : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have h₁ : (K : ℝ) ≤ L + (2 : ℝ) := by exact_mod_cast hk
  rw [hδ, inv_mul_le_iff₀ (by linarith : 0 < D)]
  nlinarith

end FourierSchur.TransportGrowth

end
end

-- Schur Pad Label
section

/-! Lemma 3.1. Extend a Schur label and a Fourier label using the same
first-row tail. The old entries retain their addresses. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SchurPadLabel
open Tableaux RefinementPad
variable {k n d : ℕ}

def extend (h : k ≤ n) (l : SchurLabel k d) : SchurLabel n (d+n) :=
  ⟨shape h l.1,ssyt h l.2.1,syt h l.2.2⟩

def pair (h : k ≤ n) (L : FourierLabel k) : FourierLabel n :=
  ⟨shape h L.1,syt h L.2.1,syt h L.2.2⟩

end FourierSchur.SchurPadLabel

end
end

-- Rect Column
section

/-! # D.3 and Lemma 5.2. The unique column-antisymmetric line
Transposition converts the column sign rule to a fixed-space condition.
A nonzero component must then refine the row-filled tableau. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RectColumn
open Tableaux Transpose

variable {k : ℕ} {r : Shape k}

theorem same_rows (C U : SYT r) (hm : Monotone (fun i => row (C.val.symm i)))
    (hr : ∀ i, row (U.val.symm i) = row (C.val.symm i)) : U = C := by
  let e := U.val.symm.trans C.val
  have hr' (i : Fin k) : row (C.val.symm (e i)) = row (U.val.symm i) := by
    simp [e]
  have he : Monotone (fun i => row (U.val.symm i)) := by
    intro i j hij
    change row (U.val.symm i) ≤ row (U.val.symm j)
    rw [hr,hr]
    exact hm hij
  have h : Monotone e := by
    intro i j hij
    by_contra! hji
    have ht := hm hji.le
    change row (C.val.symm (e j)) ≤ row (C.val.symm (e i)) at ht
    rw [hr',hr'] at ht
    have hrow := le_antisymm (he hij) ht
    rcases le_total (col (U.val.symm i)) (col (U.val.symm j)) with hl | hl
    · exact hji.not_ge (C.property.monotone (show U.val.symm i ≤ U.val.symm j from
        ⟨hrow.le,hl⟩))
    · have hv := U.property.monotone (show U.val.symm j ≤ U.val.symm i from ⟨hrow.ge,hl⟩)
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hv
      exact hji.ne (congrArg e (le_antisymm hv hij))
  have hh := Tuple.unique_monotone (f:=id) (σ:=e) (τ:=Equiv.refl _) h monotone_id
  apply Subtype.ext
  apply Equiv.ext
  intro a
  have ha : C.val (U.val.symm (U.val a)) = U.val a := congrFun hh (U.val a)
  rw [Equiv.symm_apply_apply] at ha
  exact ha.symm

theorem fixed_unique (C : SYT r) (hm : Monotone (fun i => row (C.val.symm i)))
    (x : SYT r → ℂ) (hx : FixedSpace.Invariant (fun i => row (C.val.symm i)) x)
    (U : SYT r) (hu : x U ≠ 0) : U = C := by
  obtain ⟨G,hg,href⟩ := FixedSpace.detected hx hm U hu
  have hle (i : Fin k) : row (U.val.symm i) ≤ row (C.val.symm i) := by
    have ht := href (U.val.symm i)
    rw [Equiv.apply_symm_apply,hg] at ht
    change row (C.val.symm i) = G.val (U.val.symm i) at ht
    rw [ht]
    exact row_le_letter G _
  refine same_rows C U hm (fun i => ?_)
  by_contra hne
  have hlt : (∑ j, (row (U.val.symm j)).val) < ∑ j, (row (C.val.symm j)).val := by
    apply Finset.sum_lt_sum
    · intro j _
      exact hle j
    · exact ⟨i,Finset.mem_univ _,lt_of_le_of_ne (hle i) (fun he => hne (Fin.ext he))⟩
  have he := (Equiv.sum_comp U.val.symm (fun c : Cell r => (row c).val)).trans
    (Equiv.sum_comp C.val.symm (fun c : Cell r => (row c).val)).symm
  exact hlt.ne he

def twist (b : SYT r → ℂ) (V : SYT (shape r)) : ℂ :=
  b ((tableau r).symm V) * sigma ((tableau r).symm V)

theorem twist_apply (b : SYT r → ℂ) (T : SYT r) :
    twist b (tableau r T) = b T * sigma T := by
  rw [twist,Equiv.symm_apply_apply]

theorem twist_invariant (C : SYT r) (b : SYT r → ℂ)
    (hb : ∀ i j : Fin k, i.val+1 = j.val → col (C.val.symm i) = col (C.val.symm j) →
      ∀ U : SYT r, (∑ T, b T * (generator r i j T U:ℂ)) = -b U) :
    FixedSpace.Invariant (fun i => col (C.val.symm i)) (twist b) := by
  intro i j hij he V
  obtain ⟨U,rfl⟩ := (tableau r).surjective V
  have hne : i ≠ j := by omega
  rw [← Equiv.sum_comp (tableau r),twist_apply]
  calc
    _ = -(sigma U:ℂ) * ∑ T, b T * (generator r i j T U:ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [twist_apply,signed_generator T U i j hne]
      push_cast
      have hs : (sigma U:ℂ)^2 = 1 := by exact_mod_cast sigma_sq U
      conv_rhs => ring_nf
      rw [hs]
      ring
    _ = _ := by rw [hb i j hij he]; ring

theorem unique (C : SYT r) (hm : Monotone (fun i => col (C.val.symm i)))
    (b : SYT r → ℂ)
    (hb : ∀ i j : Fin k, i.val+1 = j.val → col (C.val.symm i) = col (C.val.symm j) →
      ∀ U : SYT r, (∑ T, b T * (generator r i j T U:ℂ)) = -b U)
    (U : SYT r) (hne : U ≠ C) : b U = 0 := by
  by_contra hu
  have hs : (sigma U:ℂ) ≠ 0 := by
    have hh : (sigma U:ℂ)^2 = 1 := by exact_mod_cast sigma_sq U
    intro h
    simp [h] at hh
  have hv : twist b (tableau r U) ≠ 0 := by
    rw [twist_apply]
    exact mul_ne_zero hu hs
  exact hne ((tableau r).injective
    (fixed_unique (tableau r C) hm (twist b) (twist_invariant C b hb) (tableau r U) hv))

end FourierSchur.RectColumn

end
end

-- SK Decompose Assembly
section

/-!
# Assembling the two-coordinate corrections in a spectral basis

A non-pivot coordinate contributes its eigenvalue there and its inverse
at the pivot. The product at the pivot is forced by the determinant.
The estimates below use execution-order products on the original space.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKDecompose
open Model

variable {n m : ℕ}

/-- Determinants and distance bounds required of both recursive targets. -/
def Good (δ : ℝ) (p : UnitaryOn n × UnitaryOn n) : Prop :=
  LinearMap.det p.1.toLinearEquiv.toLinearMap = 1 ∧
  LinearMap.det p.2.toLinearEquiv.toLinearMap = 1 ∧
  (∀ x, ‖x‖ = 1 → ‖p.1 x - x‖ ≤ 4*δ) ∧ (∀ x, ‖x‖ = 1 → ‖p.2 x - x‖ ≤ 4*δ)

def entry (z : Fin m → ℂ) (i j k : Fin m) : ℂ :=
  if k = i then z i else if k = j then (z i)⁻¹ else 1

theorem entry_norm (z : Fin m → ℂ) (hz : ∀ i, ‖z i‖ = 1) (i j k : Fin m) :
    ‖entry z i j k‖ = 1 := by
  unfold entry
  split_ifs <;> simp [hz]

def spectralPair (b : OrthonormalBasis (Fin m) ℂ (Space n)) (z : Fin m → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (i j : Fin m) : UnitaryOn n :=
  b.repr.trans ((LinearIsometryEquiv.piLpCongrRight 2
    (fun k => Control.scalar (entry z i j k) (entry_norm z hz i j k))).trans b.repr.symm)

theorem repr_pair (b : OrthonormalBasis (Fin m) ℂ (Space n)) (z : Fin m → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (i j : Fin m) (x : Space n) (k : Fin m) :
    b.repr (spectralPair b z hz i j x) k = entry z i j k * b.repr x k := by
  simp only [spectralPair,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem close_eigenvalues (U : UnitaryOn n) (b : OrthonormalBasis (Fin m) ℂ (Space n))
    (z : Fin m → ℂ) (hb : ∀ x i, b.repr (U x) i = z i * b.repr x i)
    {r : ℝ} (h : ∀ x, ‖x‖ = 1 → ‖U x - x‖ ≤ r) (i : Fin m) :
    ‖z i - 1‖ ≤ r := by
  have he := PiLp.norm_apply_le (b.repr (U (b i) - b i)) i
  rw [b.repr.norm_map,map_sub,PiLp.sub_apply,hb,b.repr_self] at he
  have hn : ‖b i‖ = 1 := b.orthonormal.1 i
  simpa using he.trans (h _ hn)

theorem pivot_product (z : Fin m → ℂ) (hdet : ∏ i, z i = 1) (j k : Fin m) :
    (∏ i ∈ Finset.univ.erase j, entry z i j k) = z k := by
  by_cases hk : k = j
  · subst k
    have he : (∏ i ∈ Finset.univ.erase j, z i) * z j = 1 := by
      rw [Finset.prod_erase_mul _ _ (Finset.mem_univ j),hdet]
    calc
      _ = ∏ i ∈ Finset.univ.erase j, (z i)⁻¹ := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [entry, Ne.symm (Finset.mem_erase.mp hi).1]
      _ = _ := by rw [Finset.prod_inv_distrib]; exact inv_eq_of_mul_eq_one_right he
  · rw [Finset.prod_eq_single_of_mem k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)]
    · simp [entry]
    · intro i _ hi
      simp [entry,hk,Ne.symm hi]

theorem combine_error (A B V W : UnitaryOn n) {a b : ℝ}
    (ha : ∀ x, ‖x‖ = 1 → ‖A x - B x‖ ≤ a) (hb : ∀ x, ‖x‖ = 1 → ‖V x - W x‖ ≤ b)
    (x : Space n) (hx : ‖x‖ = 1) : ‖A (V x) - B (W x)‖ ≤ a+b := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (B (V x)) _).trans ?_
  rw [← map_sub, B.norm_map]
  exact add_le_add (ha _ (by rw [V.norm_map,hx])) (hb x hx)

theorem accumulate (b : OrthonormalBasis (Fin m) ℂ (Space n)) (z : Fin m → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (j : Fin m) (δ : ℝ)
    (hp : ∀ i : Fin m, i ≠ j → ∃ p : UnitaryOn n × UnitaryOn n, Good δ p ∧
      ∀ x, ‖x‖ = 1 → ‖comm p x - spectralPair b z hz i j x‖ ≤ 100*δ^3)
    (s : Finset (Fin m)) (hs : j ∉ s) :
    ∃ (V : UnitaryOn n) (l : List (UnitaryOn n × UnitaryOn n)),
      (∀ x k, b.repr (V x) k = (∏ i ∈ s, entry z i j k) * b.repr x k) ∧
      l.length = s.card ∧ (∀ p ∈ l, Good δ p) ∧
      (∀ x, ‖x‖ = 1 → ‖run l x - V x‖ ≤ s.card * (100*δ^3)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨.refl ℂ _, [], ?_, rfl, by simp, ?_⟩
    · intro x k
      simp
    · intro x hx
      simp [run]
  | @insert i s hi ih =>
    obtain ⟨hne,hs⟩ := not_or.mp (mt Finset.mem_insert.mpr hs)
    obtain ⟨V,l,hV,hl,hg,he⟩ := ih hs
    obtain ⟨p,hp,ha⟩ := hp i (Ne.symm hne)
    refine ⟨(spectralPair b z hz i j).trans V, p :: l, ?_, ?_, ?_, ?_⟩
    · intro x k
      rw [LinearIsometryEquiv.trans_apply,hV,repr_pair,Finset.prod_insert hi]
      ring
    · rw [List.length_cons,hl,Finset.card_insert_of_notMem hi]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|h
      · exact hp
      · exact hg q h
    · intro x hx
      rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact combine_error (run l) V (comm p) (spectralPair b z hz i j) he ha x hx

theorem assemble (U : UnitaryOn n) (b : OrthonormalBasis (Fin m) ℂ (Space n))
    (z : Fin m → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (hb : ∀ x i, b.repr (U x) i = z i * b.repr x i)
    (hU : LinearMap.det U.toLinearEquiv.toLinearMap = 1) (j : Fin m) (δ : ℝ)
    (hp : ∀ i : Fin m, i ≠ j → ∃ p : UnitaryOn n × UnitaryOn n, Good δ p ∧
      ∀ x, ‖x‖ = 1 → ‖comm p x - spectralPair b z hz i j x‖ ≤ 100*δ^3) :
    ∃ l : List (UnitaryOn n × UnitaryOn n), l.length = m-1 ∧ (∀ p ∈ l, Good δ p) ∧
      (∀ x, ‖x‖ = 1 → ‖U x - run l x‖ ≤ (↑(m-1 : ℕ) : ℝ) * (100*δ^3)) := by
  obtain ⟨V,l,hV,hl,hg,he⟩ := accumulate b z hz j δ hp
    (Finset.univ.erase j) (Finset.notMem_erase _ _)
  have hdet := (Commutator.diagonal_det U b z hb).symm.trans hU
  have eq : U = V := by
    apply LinearIsometryEquiv.ext
    intro x
    apply b.repr.injective
    apply PiLp.ext
    intro k
    rw [hb,hV,pivot_product z hdet]
  have hcard : (Finset.univ.erase j).card = m-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  refine ⟨l,hl.trans hcard,hg,?_⟩
  intro x hx
  rw [eq,norm_sub_rev,← hcard]
  exact he x hx

end FourierSchur.SKDecompose

end
end

-- Design Interval Layout
section

/-! # Lemma 7.3. Physical intervals and the nesting of local gates -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignInterval
open Model Control

variable {n k a b c i j : ℕ}

theorem layout_exists (i j n : ℕ) (hi : i ≤ j) (hj : j ≤ n) :
    ∃ e : Layout n (j-i) (n-(j-i)), ∀ p : Fin (j-i), (e (.inl p)).val = i+p.val := by
  let w : Fin (j-i) ↪ Fin n := {
    toFun := fun p => ⟨i+p.val,by omega⟩
    inj' := fun p q h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)) }
  obtain ⟨r,e,he⟩ := Model.layout_exists w
  have h := Fintype.card_congr e
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at h
  have hr : r = n-(j-i) := by omega
  subst r
  exact ⟨e,fun p => congrArg Fin.val (he p)⟩

def layout (i j n : ℕ) (hi : i ≤ j) (hj : j ≤ n) : Layout n (j-i) (n-(j-i)) :=
  (layout_exists i j n hi hj).choose

theorem layout_val (i j n : ℕ) (hi : i ≤ j) (hj : j ≤ n) (p : Fin (j-i)) :
    (layout i j n hi hj (.inl p)).val = i+p.val :=
  (layout_exists i j n hi hj).choose_spec p

theorem extend_nest (e : Layout n k a) (f : Layout k b c) (V : UnitaryOn b) :
    extend e (extend f V) = extend (nest e f) V := by
  apply LinearIsometryEquiv.ext
  intro ψ
  apply (split e).injective
  apply PiLp.ext
  intro r
  rw [extend_block,nested_action]

theorem extend_full (V : UnitaryOn n) :
    extend (Equiv.sumEmpty (Fin n) (Fin 0)) V = V := by
  apply LinearIsometryEquiv.ext
  intro ψ
  have h := extend_block (Equiv.sumEmpty (Fin n) (Fin 0)) V ψ (fun _ => false)
  rwa [whole_split,whole_split] at h

theorem extend_subinterval {s u : ℕ} (e : Layout n k a) (f : Layout n b c)
    (he : ∀ p, (e (.inl p)).val = s + p.val)
    (hf : ∀ p, (f (.inl p)).val = u + p.val)
    (hsu : s ≤ u) (hb : u + b ≤ s + k) (V : UnitaryOn b) :
    ∃ W : UnitaryOn k, extend e W = extend f V := by
  let w : Fin b ↪ Fin k := {
    toFun := fun p => ⟨u-s+p.val,by omega⟩
    inj' := fun p q h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)) }
  obtain ⟨_,g,hg⟩ := Model.layout_exists w
  refine ⟨extend g V, (extend_nest e g V).trans (extend_eq_of_active (fun p => ?_) V)⟩
  apply Fin.ext
  change (e (.inl (g (.inl p)))).val = _
  rw [hg,he,hf]
  change s + (u-s+p.val) = _
  omega

theorem extend_edge (e : Layout n k a) (he : ∀ p, (e (.inl p)).val = i + p.val)
    (p : Fin (k-1)) (q : Fin (n-1)) (hp : i+p.val = q.val) (V : UnitaryOn 2) :
    extend e (DesignLocal.place k p V) = DesignLocal.place n q V := by
  rw [DesignLocal.place_apply,DesignLocal.place_apply,extend_nest]
  apply extend_eq_of_active
  intro z
  apply Fin.ext
  change (e (.inl (DesignLocal.edge k p (.inl z)))).val = _
  rw [he,DesignLocal.edge_val,DesignLocal.edge_val,← add_assoc,hp]

end FourierSchur.DesignInterval

end
end
