import FourierSchur.HarmonicAnalysis.HaarDesign
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed
import FourierSchur.Interactions.CommutatorIdentity
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Topology.UniformSpace.Matrix
import FourierSchur.HarmonicAnalysis.PulseGridBoxes
import FourierSchur.HarmonicAnalysis.PieriSpectrum

-- Exterior Flow
section

/-! Appendix I, lines 2650–2656. Heisenberg evolution for the physical
gate exp(-itH). We factor both conjugations without interchanging P and C. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.ExteriorFlow
open NormedSpace
variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

def phase (H : R) (t : ℝ) := exp ((t * Complex.I : ℂ) • H)
def evolve (H : R) (t : ℝ) (X : R) := phase H t * X * phase H (-t)

variable [CompleteSpace R] {H T P C : R}

theorem phase_sum (h : Commute H C) (t : ℝ) :
    phase (H+C) t = phase H t * phase C t := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ ℂ R
  rw [phase,phase,phase,smul_add,exp_add_of_commute ((h.smul_left _).smul_right _)]

theorem phase_cancel (H : R) (t : ℝ) : phase H (-t) * phase H t = 1 := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ ℂ R
  rw [phase,phase,Complex.ofReal_neg,neg_mul,neg_smul,
    ← exp_add_of_commute (Commute.refl _).neg_left,neg_add_cancel,exp_zero]

theorem evolve_fixed (h : Commute H C) (t : ℝ) : evolve H t C = C := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ ℂ R
  have he : Commute (phase H t) C := (h.smul_left (t * Complex.I : ℂ)).exp_left
  have hc : phase H t * phase H (-t) = 1 := by
    simpa only [neg_neg] using phase_cancel H (-t)
  rw [evolve,he.eq,mul_assoc,hc,mul_one]

theorem evolve_mul (H : R) (t : ℝ) (X Y : R) :
    evolve H t (X * Y) = evolve H t X * evolve H t Y := by
  simp only [evolve,mul_assoc,← mul_assoc (phase H (-t)) (phase H t),phase_cancel,one_mul]

theorem evolve_sum (h : Commute H C) (t : ℝ) (X : R) :
    evolve (H+C) t X = evolve H t (evolve C t X) := by
  rw [evolve,phase_sum h,add_comm H C,phase_sum h.symm]
  simp only [evolve,mul_assoc]

theorem evolve_split (h : Commute H C) (t : ℝ) (X : R) :
    evolve H t X = evolve C (-t) (evolve (H+C) t X) := by
  rw [add_comm H C,evolve_sum h.symm]
  simp only [evolve,neg_neg,mul_assoc,← mul_assoc (phase C (-t)) (phase C t),phase_cancel,one_mul,mul_one]

omit [NormedAlgebra ℂ R] [CompleteSpace R] in
theorem conserve_commute (hP : Commute (H+C) P) (hC : Commute (H+P) C) :
    Commute H (P+C) := by
  change (H+C)*P = P*(H+C) at hP
  change (H+P)*C = C*(H+P) at hC
  change H*(P+C) = (P+C)*H
  rw [add_mul,mul_add] at hP hC
  rw [add_mul,mul_add]
  apply add_right_cancel (b := C*P + P*C)
  calc
    _ = (H*P+C*P) + (H*C+P*C) := by abel
    _ = _ := by rw [hP,hC]; abel

/-- Exact solution including the conjugation of the pinched data itself. -/
theorem solution (hT : Commute (H+C) T) (hP : Commute (H+C) P)
    (hC : Commute (H+P) C) (t : ℝ) :
    evolve H t P + evolve H t C = P + C ∧
    evolve H t C = evolve (P+C) (-t) C ∧
    evolve H t T = evolve (P+C) (-t) (evolve P t T) ∧
    evolve H t P = evolve (P+C) (-t) P := by
  have hk := conserve_commute hP hC
  have hp : Commute (H+(P+C)) C := by
    rw [← add_assoc]
    exact hC.add_left (Commute.refl _)
  have hc : H+(P+C) = P+(H+C) := by abel
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [evolve,mul_add,add_mul] using evolve_fixed hk t
  · rw [evolve_split hk,evolve_fixed hp]
  · rw [evolve_split hk,hc,evolve_sum hP.symm,evolve_fixed hT]
  · rw [evolve_split hk,hc,evolve_sum hP.symm,evolve_fixed hP,evolve_fixed (Commute.refl P)]

section Derivative
local instance : NormedAlgebra ℝ R := .restrictScalars ℝ ℂ R

theorem phase_deriv (H : R) (t : ℝ) :
    HasDerivAt (phase H) (phase H t * (Complex.I • H)) t := by
  have he : phase H = fun s : ℝ => exp (s • (Complex.I • H)) := by
    funext s
    rw [phase,mul_smul,Complex.coe_smul]
  rw [he]
  exact hasDerivAt_exp_smul_const _ _

theorem evolve_deriv (H X : R) (t : ℝ) :
    HasDerivAt (fun s => evolve H s X)
      (Complex.I • evolve H t (H*X-X*H)) t := by
  have hn : HasDerivAt (fun s : ℝ => phase H (-s)) (-((Complex.I • H) * phase H (-t))) t := by
    have he : (fun s : ℝ => phase H (-s)) = fun s : ℝ => exp (s • (-(Complex.I • H))) := by
      funext s
      rw [phase,Complex.ofReal_neg,neg_mul,neg_smul,mul_smul,Complex.coe_smul,smul_neg]
    have h := hasDerivAt_exp_smul_const' (-(Complex.I • H)) t
    rw [neg_mul,← congrFun he t] at h
    rw [he]
    exact h
  refine (((phase_deriv H t).mul_const X).mul hn).congr_deriv ?_
  simp only [evolve,mul_neg,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,smul_sub,
    mul_assoc]
  exact (sub_eq_add_neg _ _).symm

theorem equation (h : Commute (H+C) T) (t : ℝ) :
    HasDerivAt (fun s => evolve H s T)
      ((-Complex.I) • (evolve H t C * evolve H t T - evolve H t T * evolve H t C)) t := by
  have he : H*T-T*H = T*C-C*T := by
    have h' := h.eq
    rw [add_mul,mul_add] at h'
    rw [sub_eq_sub_iff_add_eq_add]
    exact h'.trans (add_comm _ _)
  refine (evolve_deriv H T t).congr_deriv ?_
  rw [he,neg_smul,← smul_neg,neg_sub,← evolve_mul,← evolve_mul]
  simp only [evolve,mul_sub,sub_mul]

end Derivative
end FourierSchur.ExteriorFlow

end
end

-- Exterior Flow Blocks
section

/-! Matrix units for a group-local auxiliary. A block may be obtained by
restricting the matrix units to the alternating sector. Only the matrix-unit
law inside each block and commutation of different blocks are needed. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.ExteriorFlow
open Collective Finset
variable {I G R : Type*} [Ring R]

def Supported (f : I → G) (X : Matrix I I R) : Prop :=
  ∀ i j, f i ≠ f j → X i j = 0

variable [DecidableEq G] {f : I → G} {X Y : Matrix I I R}

def pinch (f : I → G) (X : Matrix I I R) : Matrix I I R :=
  Matrix.of fun i j => if f i = f j then X i j else 0

theorem pinched (f : I → G) (X : Matrix I I R) : Supported f (pinch f X) := by
  intro i j h
  exact if_neg h

theorem Supported.fixed (h : Supported f X) : pinch f X = X := by
  ext i j
  rw [pinch,Matrix.of_apply]
  split
  · rfl
  · exact (h i j ‹_›).symm

theorem pinch_sub (f : I → G) (X Y : Matrix I I R) :
    pinch f (X-Y) = pinch f X - pinch f Y := by
  ext i j
  simp only [pinch,Matrix.of_apply,Matrix.sub_apply]
  split <;> simp

variable [Fintype I]

theorem Supported.left (h : Supported f X) (Y : Matrix I I R) :
    pinch f (X*Y) = X * pinch f Y := by
  ext i j
  simp only [pinch,Matrix.of_apply,Matrix.mul_apply,Finset.ite_sum_zero]
  refine sum_congr rfl fun u _ => ?_
  by_cases e : f i = f u
  · rw [e,mul_ite,mul_zero]
  · simp only [h i u e,zero_mul,ite_self]

theorem Supported.right (h : Supported f X) (Y : Matrix I I R) :
    pinch f (Y*X) = pinch f Y * X := by
  ext i j
  simp only [pinch,Matrix.of_apply,Matrix.mul_apply,Finset.ite_sum_zero]
  refine sum_congr rfl fun u _ => ?_
  by_cases e : f u = f j
  · rw [e,ite_mul,zero_mul]
  · simp only [h u j e,mul_zero,ite_self]

theorem Supported.bracket (h : Supported f X) (Y : Matrix I I R) :
    pinch f (X*Y-Y*X) = X*pinch f Y - pinch f Y*X := by
  rw [pinch_sub,h.left,h.right]

variable [DecidableEq I]

omit [DecidableEq G] in
theorem supported_scalar (f : I → G) (H : R) : Supported f (Matrix.scalar I H) := by
  intro i j h
  have hij : i ≠ j := fun e => h (congrArg f e)
  simp [Matrix.scalar_apply,hij]

theorem pin_commute {A : R} (h : Supported f X) (hy : Commute (Matrix.scalar I A + X) Y) :
    Commute (Matrix.scalar I A + X) (pinch f Y) := by
  have hh : Supported f (Matrix.scalar I A + X) := by
    intro i j h'
    rw [Matrix.add_apply,supported_scalar f A i j h',h i j h',zero_add]
  have e := congrArg (pinch f) hy.eq
  rwa [hh.left,hh.right] at e

/-- Unnormalised matrix units for the sum of all copies in each group. -/
structure Blocks (f : I → G) (B : I → I → R) : Prop where
  outside : ∀ i j, f i ≠ f j → B i j = 0
  law : ∀ i j a b, f a = f b →
    Collective.bracket (B i j) (B a b) =
    (if j = a then B i b else 0) - (if b = i then B a j else 0)

variable {B : I → I → R}

omit [DecidableEq G] [Fintype I] in
theorem Blocks.sum {D : I → I → R} (h : Blocks f B) (h' : Blocks f D)
    (hi : Independent B D) : Blocks f (fun i j => B i j + D i j) := by
  constructor
  · intro i j e
    simp only [h.outside i j e,h'.outside i j e,zero_add]
  intro i j a b e
  have hh : bracket (B i j + D i j) (B a b + D a b) =
      bracket (B i j) (B a b) + bracket (D i j) (D a b) := by
    simp only [bracket,mul_add,add_mul,(hi i j a b).eq,(hi a b i j).eq]
    abel
  rw [hh,h.law i j a b e,h'.law i j a b e]
  split_ifs <;> abel

end FourierSchur.ExteriorFlow

end
end

-- Exterior Pulse
section

/-! Appendix I. Each auxiliary label and group carries r alternating
words on r occupied letters. The ambient space retains every site,
including all permutations of each word. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockDomain
open scoped Classical

abbrev Copy (Γ : Type*) (r : ℕ) := Γ × Fin r
abbrev Slot (Γ : Type*) (r : ℕ) := Copy Γ r × Fin r
abbrev Row (r : ℕ) := Fin r ⊕ Fin r
abbrev Config (Γ : Type*) (r : ℕ) := Slot Γ r → Row r
abbrev Order (Γ : Type*) (r : ℕ) := Copy Γ r → Equiv.Perm (Fin r)
abbrev Register (X Γ : Type*) (r : ℕ) := X × Config Γ r

variable {Γ X : Type*} {r : ℕ}

def fill (σ : Order Γ r) : Config Γ r := fun e => Sum.inr (σ e.1 e.2)

theorem fill_injective : Function.Injective (fill (Γ:=Γ) (r:=r)) := by
  intro σ τ h
  funext c
  ext i
  exact congrArg Fin.val (Sum.inr.inj (congrFun h (c,i)))

def sgn (p : Equiv.Perm (Fin r)) : ℂ := ((Equiv.Perm.sign p:ℤ):ℂ)

theorem sgn_square (p : Equiv.Perm (Fin r)) : star (sgn p)*sgn p = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h|h <;> simp [sgn,h]

variable [Fintype Γ] [DecidableEq Γ]

def weight (σ : Order Γ r) : ℂ :=
  (Real.sqrt (Fintype.card (Order Γ r):ℝ) : ℂ)⁻¹ * ∏ c, sgn (σ c)

theorem total_weight :
    ∑ σ : Order Γ r, star (weight σ) * weight σ = 1 := by
  have h (σ : Order Γ r) :
      star (weight σ) * weight σ = (Fintype.card (Order Γ r):ℂ)⁻¹ := by
    rw [weight,star_mul',mul_mul_mul_comm,star_prod,← Finset.prod_mul_distrib]
    simp only [sgn_square,Finset.prod_const_one,mul_one]
    rw [star_inv₀,Complex.star_def,Complex.conj_ofReal,← mul_inv,← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

def vacuum (Γ : Type*) [Fintype Γ] [DecidableEq Γ] (r : ℕ) (x : X) :
    Vec (Register X Γ r) :=
  ∑ σ : Order Γ r, weight σ • basis (x,fill σ)

theorem inner_basis (x y : X) :
    inner ℂ (inclusion X (basis x)) (inclusion X (basis y)) =
      if x = y then 1 else 0 := by
  rw [hilbert_pairing]
  simp [pairing,basis,Finsupp.single_apply,eq_comm]

theorem inner_vacuum (x y : X) :
    inner ℂ (inclusion _ (vacuum Γ r x)) (inclusion _ (vacuum Γ r y)) =
      if x = y then 1 else 0 := by
  simp only [vacuum,map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right,
    inner_basis,Prod.mk.injEq,fill_injective.eq_iff]
  by_cases h : x = y
  · simpa [h,Complex.star_def,mul_comm] using (total_weight (Γ:=Γ) (r:=r))
  · simp [h]

theorem vacuum_normalized (x : X) : ‖inclusion _ (vacuum Γ r x)‖ = 1 := by
  have h := inner_vacuum (Γ:=Γ) (r:=r) x x
  rw [inner_self_eq_norm_sq_to_K,if_pos rfl] at h
  have hd : ‖inclusion _ (vacuum Γ r x)‖^2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_one,Complex.ofReal_pow]
    exact h
  nlinarith [norm_nonneg (inclusion _ (vacuum Γ r x))]

end FourierSchur.ExteriorPulse

end
end

-- Exterior Flow Commutator
section

/-! The scalar Hamiltonian is J A C in the moving basis. The transpose
and 1/r in both entries are important.  Its second commutator sees only
the pinched data, even when the data have large off-diagonal blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.ExteriorFlow
open Collective HaarPulse Finset
variable {I G R : Type*} [DecidableEq I] [Ring R] [Algebra ℂ R]
  {A B : I → I → R} {f : I → G}

def entry (r : ℕ) (A : I → I → R) : Matrix I I R := Matrix.of (T r A)

omit [DecidableEq I] in
theorem auxiliary_support (r : ℕ) (h : ∀ i j, f i ≠ f j → B i j = 0) :
    Supported f (entry r B) := by
  intro i j e
  rw [entry,Matrix.of_apply,T,h _ _ (Ne.symm e),smul_zero]

variable [Fintype I]

def coupling (r : ℕ) (A B : I → I → R) := J A (T r B)

omit [DecidableEq I] in
theorem coupling_symm (r : ℕ) (hi : Independent A B) :
    coupling r A B = coupling r B A := by
  simp only [coupling,J,T,mul_smul_comm]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg _ (hi j i i j).eq

theorem on_data (r : ℕ) (hA : UnitsLaw A) (hi : Independent A B) :
    Commute (Matrix.scalar I (coupling r A B) + entry r B) (entry r A) := by
  change (_ + _) * _ = _ * (_ + _)
  apply Matrix.ext
  intro i j
  rw [add_mul,mul_add,Matrix.add_apply,Matrix.add_apply,Matrix.scalar_apply,
    Matrix.diagonal_mul,Matrix.mul_diagonal]
  have h := HaarPulse.data (Z:=T r B) hA (fun x y u v => (hi x y v u).smul_right _) r i j
  change coupling r A B * entry r A i j - entry r A i j * coupling r A B =
    (entry r A * entry r B) i j - (entry r B * entry r A) i j at h
  rw [sub_eq_sub_iff_add_eq_add] at h
  exact h.trans (add_comm _ _)

theorem local_data (r : ℕ) (h : Blocks f B) (hi : Independent A B)
    (i j : I) (e : f i = f j) :
    bracket (coupling r A B) (entry r B i j) =
      (entry r B * entry r A - entry r A * entry r B) i j := by
  have he (x y) : bracket (B x y * T r A x y) (B j i) =
      bracket (B x y) (B j i) * T r A x y := by
    have hc : bracket (T r A x y) (B j i) = 0 :=
      sub_eq_zero.mpr ((hi y x j i).smul_left _).eq
    rw [bracket_mul_right,hc,mul_zero,add_zero]
  rw [coupling_symm r hi,coupling,entry,Matrix.of_apply,T,HaarQuadrature.br_scale,J]
  simp only [bracket_sum_left,he,h.law _ _ j i e.symm,sub_mul,ite_mul,zero_mul,
    sum_sub_distrib,Matrix.sub_apply,Matrix.mul_apply,entry,Matrix.of_apply]
  rw [smul_sub]
  congr 1
  · simp [T,smul_sum]
  · rw [sum_comm]
    simp only [T,smul_sum,mul_smul_comm]
    apply sum_congr rfl
    intro x _
    simp [(hi x i j x).eq]

variable [DecidableEq G]

theorem on_auxiliary (r : ℕ) (h : Blocks f B) (hi : Independent A B) :
    Commute (Matrix.scalar I (coupling r A B) + pinch f (entry r A)) (entry r B) := by
  have hb := auxiliary_support r h.outside
  change (_ + _) * _ = _ * (_ + _)
  rw [add_mul,mul_add,add_comm (entry r B * Matrix.scalar I (coupling r A B)),← sub_eq_sub_iff_add_eq_add]
  have hp := hb.bracket (entry r A)
  rw [hp.symm]
  ext i j
  rw [Matrix.sub_apply,Matrix.scalar_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
    pinch,Matrix.of_apply]
  by_cases e : f i = f j
  · rw [if_pos e]
    exact local_data r h hi i j e
  · rw [if_neg e,hb i j e,mul_zero,zero_mul,sub_zero]

end FourierSchur.ExteriorFlow

end
end

-- Exterior Pulse Rows
section

/-! The auxiliary matrix units in the actual word representation.
A block is a copy of the r-particle space, not a formal basis of subsets. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock
open scoped Classical

variable {Γ X : Type*} {r : ℕ} [DecidableEq Γ]

def replace (X : Type*) (s : Slot Γ r) (u v : Row r) : Lin (Register X Γ r) :=
  columns fun x => if v = x.2 s then basis (x.1,Function.update x.2 s u) else 0

theorem replace_adjoint (X : Type*) (s : Slot Γ r) (u v : Row r) :
    Adj (replace X s u v) (replace X s v u) := by
  rintro ⟨x,y⟩ ⟨w,z⟩
  have h := FockWords.adj_replacement X s u v (y,x) (z,w)
  simp only [FockWords.replacement,replace,columns_basis] at h ⊢
  split_ifs at h ⊢ <;> simpa only [Finsupp.zero_apply,basis,Finsupp.single_apply,Prod.mk.injEq,and_comm] using h

def site (X : Type*) (s : Slot Γ r) (u v : Row r) : Op (Register X Γ r) :=
  ⟨_,_,replace_adjoint X s u v⟩

theorem site_basis (s : Slot Γ r) (u v : Row r) (x : X) (y : Config Γ r) :
    act (site X s u v) (basis (x,y)) =
      if v = y s then basis (x,Function.update y s u) else 0 := columns_basis _ _

theorem site_star (X : Type*) (s : Slot Γ r) (u v : Row r) :
    star (site X s u v) = site X s v u := star_eq (replace_adjoint X s u v)

theorem site_commute (X : Type*) {s t : Slot Γ r} (h : s ≠ t) (u v a b : Row r) :
    Commute (site X s u v) (site X t a b) := by
  apply op_ext
  rintro ⟨x,y⟩
  by_cases hv : v = y s <;> by_cases hb : b = y t <;>
    simp [act_mul,hv,hb,site_basis,Function.update_of_ne h,Function.update_of_ne h.symm,
      Function.update_comm h]

/-- E for the r sites of a single alternating word. -/
def unit (X : Type*) (c : Copy Γ r) (u v : Row r) : Op (Register X Γ r) :=
  ∑ p, site X (c,p) u v

theorem unit_star (X : Type*) (c : Copy Γ r) (u v : Row r) :
    star (unit X c u v) = unit X c v u := by
  simp only [unit,star_sum,site_star]

theorem unit_commute (X : Type*) {c e : Copy Γ r} (h : c ≠ e) (u v a b : Row r) :
    Commute (unit X c u v) (unit X e a b) := by
  unfold unit
  exact Commute.sum_left _ _ _ fun p _ => Commute.sum_right _ _ _ fun q _ =>
    site_commute _ (fun h' => h (congrArg Prod.fst h')) _ _ _ _

def paint (σ : Order Γ r) (c : Copy Γ r) (v : Fin r) (u : Row r) : Config Γ r :=
  Function.update (fill σ) (c,(σ c).symm v) u

theorem fill_occupied (x : X) (σ : Order Γ r) (c : Copy Γ r) (v : Fin r) (u : Row r) :
    act (unit X c u (.inr v)) (basis (x,fill σ)) = basis (x,paint σ c v u) := by
  rw [unit,act_sum,Finset.sum_eq_single ((σ c).symm v)]
  · rw [site_basis,if_pos]
    · rfl
    · simp [fill]
  · intro p _ hp
    rw [site_basis,if_neg]
    exact fun he => hp ((σ c).eq_symm_apply.mpr (Sum.inr.inj he).symm)
  · simp

theorem fill_empty (x : X) (σ : Order Γ r) (c : Copy Γ r) (v : Fin r) (u : Row r) :
    act (unit X c u (.inl v)) (basis (x,fill σ)) = 0 := by
  simp [unit,act_sum,site_basis,fill]

theorem fill_reverse (x : X) (σ : Order Γ r) (c : Copy Γ r) (u v a b : Fin r) :
    act (unit X c (.inr b) (.inl a)) (basis (x,paint σ c v (.inl u))) =
      if a = u then basis (x,paint σ c v (.inr b)) else 0 := by
  rw [unit,act_sum,Finset.sum_eq_single ((σ c).symm v)]
  · simp [site_basis,paint,Function.update_idem]
  · intro p _ hp
    simp [site_basis,paint,
      fill,hp]
  · simp

end FourierSchur.ExteriorPulse

end
end

-- Exterior Flow Actual
section

/-! The exterior-pulse transport identity for actual matrix entries.
The pinching is taken after the pulse on the left side. The two exponents
on the right use only the initial generators. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.ExteriorFlow
open Collective NormedSpace
open scoped Matrix.Norms.Operator
variable {I G R : Type*} [DecidableEq I] [Fintype I] [NormedRing R]
  [NormedAlgebra ℂ R] [CompleteSpace R]
  {A B : I → I → R} {f : I → G}

theorem scalar_phase (I : Type*) [DecidableEq I] [Fintype I] (H : R) (t : ℝ) :
    phase (Matrix.scalar I H) t = Matrix.scalar I (phase H t) := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ ℂ R
  let +nondep : NormedAlgebra ℚ (Matrix I I R) := .restrictScalars ℚ ℂ (Matrix I I R)
  have hc : Continuous (Matrix.scalarAlgHom I ℂ : R →ₐ[ℂ] Matrix I I R) := by
    apply continuous_matrix
    intro i j
    by_cases e : i = j
    · simpa only [Matrix.scalarAlgHom_apply,Matrix.scalar_apply,Matrix.diagonal_apply,
        if_pos e] using (continuous_id' : Continuous fun x : R => x)
    · simpa only [Matrix.scalarAlgHom_apply,Matrix.scalar_apply,Matrix.diagonal_apply,
        if_neg e] using (continuous_const : Continuous fun _ : R => (0:R))
  have he := NormedSpace.map_exp (Matrix.scalarAlgHom I ℂ) hc ((t * Complex.I : ℂ) • H)
  rw [map_smul] at he
  exact he.symm

theorem actual_entry (H : R) (t : ℝ) (X : Matrix I I R) (i j : I) :
    evolve (Matrix.scalar I H) t X i j = phase H t * X i j * phase H (-t) := by
  rw [evolve,scalar_phase,scalar_phase,Matrix.scalar_apply,Matrix.scalar_apply,
    Matrix.mul_diagonal,Matrix.diagonal_mul]

variable [DecidableEq G]

theorem pinch_evolve (f : I → G) (H : R) (t : ℝ) (X : Matrix I I R) :
    evolve (Matrix.scalar I H) t (pinch f X) = pinch f (evolve (Matrix.scalar I H) t X) := by
  rw [evolve,scalar_phase,scalar_phase,evolve,scalar_phase,scalar_phase,
    (supported_scalar f _).right,(supported_scalar f _).left]

/-- Exact transport of both alphabets. Only the two unit laws and
independence of the registers are input. There is no ODE hypothesis. -/
theorem transport (r : ℕ) (hA : UnitsLaw A) (hB : Blocks f B) (hi : Independent A B) (t : ℝ) :
    let H := Matrix.scalar I (coupling r A B)
    let X := entry r A
    let C := entry r B
    let P := pinch f X
    let K := P+C
    pinch f (evolve H t X) + evolve H t C = K ∧
    evolve H t C = evolve K (-t) C ∧
    evolve H t X = evolve K (-t) (evolve P t X) ∧
    pinch f (evolve H t X) = evolve K (-t) P := by
  intro H X C P K
  have hx := on_data r hA hi
  have hp := pin_commute (auxiliary_support r hB.outside) hx
  have he := @solution (Matrix I I R) _ _ (by exact inferInstanceAs (CompleteSpace (I → I → R))) _ _ _ _ hx hp (on_auxiliary r hB hi) t
  rw [pinch_evolve] at he
  exact he

theorem equations (r : ℕ) (hA : UnitsLaw A) (hB : Blocks f B) (hi : Independent A B) (t : ℝ) :
    let H := Matrix.scalar I (coupling r A B)
    let X := fun s => evolve H s (entry r A)
    let C := fun s => evolve H s (entry r B)
    HasDerivAt X ((-Complex.I) • (C t * X t - X t * C t)) t ∧
    HasDerivAt C ((-Complex.I) • (pinch f (X t) * C t - C t * pinch f (X t))) t := by
  intro H X C
  have he := @equation (Matrix I I R) _ _ (by exact inferInstanceAs (CompleteSpace (I → I → R))) _ _ _ (on_auxiliary r hB hi) t
  rw [pinch_evolve] at he
  exact ⟨@equation (Matrix I I R) _ _ (by exact inferInstanceAs (CompleteSpace (I → I → R))) _ _ _ (on_data r hA hi) t,he⟩

end FourierSchur.ExteriorFlow

end
end

-- Exterior Pulse Alternating
section

/-! A reversed transfer into a different occupied letter gives equal
basis words with opposite signs. The cancellation is a vector identity. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock
open scoped Classical
variable {Γ X : Type*} {r : ℕ} [DecidableEq Γ]

def twist (c : Copy Γ r) (v b : Fin r) (σ : Order Γ r) : Order Γ r :=
  Function.update σ c (Equiv.swap v b * σ c)

theorem twist_twice (c : Copy Γ r) (v b : Fin r) :
    Function.Involutive (twist c v b) := by
  intro σ
  simp [twist,Function.update_idem,← mul_assoc]

def transposition (c : Copy Γ r) (v b : Fin r) : Equiv.Perm (Order Γ r) :=
  (twist_twice c v b).toPerm

theorem paint_at (c : Copy Γ r) (v b : Fin r) (σ : Order Γ r) (i : Fin r) :
    paint σ c v (.inr b) (c,i) = .inr (if σ c i = v then b else σ c i) := by
  by_cases hi : σ c i = v
  · rw [paint,show (c,i) = (c,(σ c).symm v) from Prod.ext rfl ((σ c).eq_symm_apply.mpr hi),
      Function.update_self,if_pos hi]
  · have h : i ≠ (σ c).symm v := fun e => hi ((σ c).eq_symm_apply.mp e)
    simp [paint,hi,h,fill]

theorem paint_same (c : Copy Γ r) (v b : Fin r) (σ : Order Γ r) :
    paint (twist c v b σ) c v (.inr b) = paint σ c v (.inr b) := by
  funext ⟨e,i⟩
  by_cases he : e = c
  · subst e
    rw [paint_at,paint_at]
    simp only [twist,Function.update_self,Equiv.Perm.mul_apply]
    by_cases hv : σ c i = v
    · simp [hv]
    by_cases hb : σ c i = b
    · simp [hb]
    simp [Equiv.swap_apply_of_ne_of_ne hv hb]
  · simp [paint,he,twist,fill]

variable [Fintype Γ]

theorem twist_weight (c : Copy Γ r) {v b : Fin r} (h : v ≠ b) (σ : Order Γ r) :
    weight (twist c v b σ) = -weight σ := by
  have he : ∏ i ∈ Finset.univ.erase c, sgn (twist c v b σ i) =
      ∏ i ∈ Finset.univ.erase c, sgn (σ i) :=
    Finset.prod_congr rfl fun i hi => by simp [twist,(Finset.mem_erase.mp hi).1]
  unfold weight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c),he,
    ← Finset.mul_prod_erase _ (fun i => sgn (σ i)) (Finset.mem_univ c)]
  simp [twist,sgn,Equiv.Perm.sign_swap h]

theorem cancel_repeated (x : X) (c : Copy Γ r) {v b : Fin r} (h : v ≠ b) :
    (∑ σ : Order Γ r, weight σ • basis (x,paint σ c v (.inr b))) = 0 := by
  let f := fun σ : Order Γ r => weight σ • basis (x,paint σ c v (.inr b))
  have hu : (∑ σ, f σ) = -(∑ σ, f σ) := by
    conv_lhs => rw [← Equiv.sum_comp (transposition c v b) f]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change weight (twist c v b σ) • basis (x,paint (twist c v b σ) c v (.inr b)) = -f σ
    rw [twist_weight c h,paint_same,neg_smul]
  have hz : (2:ℂ) • (∑ σ, f σ) = 0 := by
    rw [two_smul,← sub_neg_eq_add,sub_eq_zero]
    exact hu
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem copy_empty (x : X) (c : Copy Γ r) (b a : Fin r) :
    act (unit X c (.inr b) (.inl a)) (vacuum Γ r x) = 0 := by
  simp [vacuum,map_sum,fill_empty]

theorem copy_inside (x : X) (c : Copy Γ r) (u v a b : Fin r) :
    act (unit X c (.inr b) (.inl a)) (act (unit X c (.inl u) (.inr v)) (vacuum Γ r x)) =
      if a = u ∧ b = v then vacuum Γ r x else 0 := by
  simp only [vacuum,map_sum,map_smul,fill_occupied,fill_reverse]
  by_cases ha : a = u
  · subst a
    by_cases hb : b = v
    · subst b
      have he (σ : Order Γ r) : paint σ c v (.inr v) = fill σ := by
        exact Function.update_eq_self_iff.mpr (by simp [fill])
      simp [he]
    simp [hb,cancel_repeated x c (Ne.symm hb)]
  simp [ha]

theorem copy_pair (x : X) (e c : Copy Γ r) (u v a b : Fin r) :
    act (unit X e (.inr b) (.inl a)) (act (unit X c (.inl u) (.inr v)) (vacuum Γ r x)) =
      if e = c ∧ a = u ∧ b = v then vacuum Γ r x else 0 := by
  by_cases h : e = c
  · subst e
    simpa using copy_inside x c u v a b
  rw [← act_mul,(unit_commute X h _ _ _ _).eq,act_mul,copy_empty,map_zero,if_neg (by simp [h])]

end FourierSchur.ExteriorPulse

end
end

-- Exterior Pulse Vacuum
section

/-! Sum over the r copies in each group. With the normalization 1/r,
exactly r out of r² terms survive the two cross-block actions. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockDomain
open scoped Classical

variable {Γ X : Type*} {r : ℕ} [DecidableEq Γ]

/-- Entry (i,j) of the group-local matrix C = Eᵀ / r. -/
def C (X : Type*) (γ : Γ) (i j : Row r) : Op (Register X Γ r) :=
  (r:ℂ)⁻¹ • ∑ t : Fin r, unit X (γ,t) j i

def F (X : Type*) (γ : Γ) (i j : Fin r) : Op (Register X Γ r) :=
  C X γ (.inr i) (.inl j)

theorem C_star (X : Type*) (γ : Γ) (i j : Row r) : star (C X γ i j) = C X γ j i := by
  simp [C,star_smul,star_sum,unit_star]

theorem C_commute (X : Type*) {γ η : Γ} (h : γ ≠ η) (i j k l : Row r) :
    Commute (C X γ i j) (C X η k l) := by
  unfold C
  refine Commute.smul_left ?_ _ |>.smul_right _
  exact Commute.sum_left _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
    unit_commute _ (fun e => h (congrArg Prod.fst e)) _ _ _ _

variable [Fintype Γ]

theorem annihilate (x : X) (γ : Γ) (i j : Fin r) :
    act (star (F X γ i j)) (vacuum Γ r x) = 0 := by
  rw [F,C_star]
  simp [C,act_smul,act_sum,copy_empty]

theorem contract (hr : r ≠ 0) (x : X) (γ η : Γ) (i j k l : Fin r) :
    act (star (F X γ i j)) (act (F X η k l) (vacuum Γ r x)) =
      if γ = η ∧ i = k ∧ j = l then (r:ℂ)⁻¹ • vacuum Γ r x else 0 := by
  rw [F,F,C_star]
  simp only [C,act_smul,act_sum,map_smul,map_sum,copy_pair,Prod.mk.injEq]
  by_cases he : γ = η ∧ i = k ∧ j = l
  · obtain ⟨rfl,rfl,rfl⟩ := he
    have h : (r:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
    simp [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, h]
  · have hm (s t : Fin r) : ¬ ((γ = η ∧ s = t) ∧ j = l ∧ i = k) :=
      fun e => he ⟨e.1.1,e.2.2,e.2.1⟩
    simp [hm,he]

theorem matrix_element (hr : r ≠ 0) (x : X) (γ η : Γ) (i j k l : Fin r) :
    inner ℂ (inclusion _ (act (F X γ i j) (vacuum Γ r x)))
      (inclusion _ (act (F X η k l) (vacuum Γ r x))) =
      if γ = η ∧ i = k ∧ j = l then (r:ℂ)⁻¹ else 0 := by
  rw [hilbert_pairing,adjoint_pairing,contract hr,← hilbert_pairing]
  split <;> simp [inner_smul_right,vacuum_normalized]

/-- Multiplication by a rank-one test on the right turns a vector
identity into the operator identity used by grouped_commutator. -/
def column (p : X) (v : Vec X) : Op X :=
  ⟨columns (fun i => if p = i then v else 0),
    columns (fun i => star (v i) • basis p), by
      intro x y
      rw [columns_basis,columns_basis]
      by_cases h : p = x <;> simp [h,basis]⟩

theorem column_at (p : X) (v : Vec X) (x : X) : act (column p v) (basis x) =
    if p = x then v else 0 := columns_basis _ _

theorem column_action {T : Op X} {v w : Vec X} (p : X) (h : act T v = w) :
    T * column p v = column p w := by
  apply op_ext
  intro x
  rw [act_mul,column_at,column_at]
  split <;> simp [h]

theorem column_zero (p : X) : column p 0 = 0 := by
  apply op_ext
  intro x
  simp [column_at,act_zero]

theorem column_smul (p : X) (α : ℂ) (v : Vec X) : column p (α • v) = α • column p v := by
  apply op_ext
  intro x
  rw [act_smul,column_at,column_at]
  split <;> simp

theorem column_pair (hr : r ≠ 0) (x : X) (p : Register X Γ r) (γ η : Γ) (i j k l : Fin r) :
    star (F X γ i j) * F X η k l * column p (vacuum Γ r x) =
      if γ = η ∧ i = k ∧ j = l then (r:ℂ)⁻¹ • column p (vacuum Γ r x) else 0 := by
  rw [column_action p ((act_mul _ _ _).trans (contract hr x γ η i j k l))]
  split <;> simp [column_zero,column_smul]

end FourierSchur.ExteriorPulse

end
end

-- Exterior Pulse Group
section

/-! Realize the two independent labels and the Walsh interconnection of
Lemma 7.2 in the exterior representation. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockWords Collective
open FockCoupling (walsh walsh_modulus)
open FockBasis (Alphabet)
open scoped Classical
variable {S : Type*} {g r : ℕ}

abbrev Bank (g r : ℕ) := Config (Bool × Fin g) r
abbrev Data (S : Type*) (g r : ℕ) := S → Alphabet g r
abbrev Joint (S : Type*) (g r : ℕ) := Data S g r × Bank g r
abbrev Units (S : Type*) (g r : ℕ) := Alphabet g r → Alphabet g r → Op (Joint S g r)

def first (S : Type*) (u : Letters g r) (k : Fin r) : Op (Joint S g r) :=
  F (Data S g r) (false,u.1) u.2 k

def second (S : Type*) (k : Fin r) (v : Letters g r) : Op (Joint S g r) :=
  F (Data S g r) (true,v.1) k v.2

def upper (S : Type*) (u v : Letters g r) : Op (Joint S g r) := upperBlock (first S) u v
def lower (S : Type*) (u v : Letters g r) : Op (Joint S g r) := lowerBlock walsh (second S) u v

theorem separated (S : Type*) (u : Letters g r) (k l : Fin r) (v : Letters g r) :
    Commute (first S u k) (second S l v) :=
  C_commute _ (by simp : (false,u.1) ≠ (true,v.1)) _ _ _ _

theorem separated_star (S : Type*) (u : Letters g r) (k l : Fin r) (v : Letters g r) :
    Commute (star (first S u k)) (second S l v) := by
  rw [first,F,C_star]
  exact C_commute _ (by simp : (false,u.1) ≠ (true,v.1)) _ _ _ _

theorem independent (S : Type*) (g r : ℕ) :
    Independent (upper (g:=g) (r:=r) S) (lower S) := by
  intro u v i j
  rw [upper,lower,upperBlock,lowerBlock]
  split
  · exact (separated _ _ _ _ _).smul_right _
  · exact Commute.zero_left _

theorem projected (S : Type*) (γ : Bool × Fin g) (i j : Row r) :
    Commute (P S (Letters g r) (Bank g r)) (C (Data S g r) γ i j) := by
  unfold C unit
  refine (Commute.sum_right _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ => ?_).smul_right _
  apply op_ext
  rintro ⟨w,y⟩
  simp only [act_mul,P_basis,site_basis]
  split_ifs <;> simp [site_basis,P_basis, *]

theorem projector_upper (S : Type*) (i j : Letters g r) :
    Commute (P S (Letters g r) (Bank g r)) (upper S i j) := by
  rw [upper,upperBlock]
  split
  · exact projected _ _ _ _
  · exact Commute.zero_right _

theorem projector_lower (S : Type*) (i j : Letters g r) :
    Commute (P S (Letters g r) (Bank g r)) (lower S i j) :=
  (projected _ _ _ _).smul_right _

variable [DecidableEq S]

theorem word_entry (s : S) (u v : Alphabet g r) (γ : Bool × Fin g) (i j : Row r) :
    Commute (wordSite (Bank g r) s u v) (C (Data S g r) γ i j) := by
  unfold C unit
  refine (Commute.sum_right _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ => ?_).smul_right _
  apply op_ext
  rintro ⟨w,y⟩
  simp only [act_mul,FockWords.site_basis,site_basis]
  split_ifs <;> simp [site_basis,FockWords.site_basis, *]

theorem word_upper (s : S) (u v : Alphabet g r) (i j : Letters g r) :
    Commute (wordSite (Bank g r) s u v) (upper S i j) := by
  rw [upper,upperBlock]
  split
  · exact word_entry s u v _ _ _
  · exact Commute.zero_right _

theorem word_lower (s : S) (u v : Alphabet g r) (i j : Letters g r) :
    Commute (wordSite (Bank g r) s u v) (lower S i j) :=
  (word_entry s u v _ _ _).smul_right _

def representation (g r : ℕ) (s : Finset S) (d : Bool) : Units S g r :=
  if d then dual (wordUnits (Bank g r) s) else wordUnits (Bank g r) s

theorem input_block (g r : ℕ) (s : Finset S) (d : Bool) :
    InputBlock (representation g r s d) (upper S) (lower S)
      (P S (Letters g r) (Bank g r)) := by
  cases d
  · exact word_input s word_upper word_lower (projector_upper S) (projector_lower S)
  · exact dual_input s word_upper word_lower (projector_upper S) (projector_lower S)

end FourierSchur.ExteriorPulse

end
end

-- Exterior Pulse Interaction
section

/-! Appendix I supplies the hypotheses of the actual grouped commutator.
The result acts on the full data vector and restores every auxiliary slot. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockWords Collective
open FockCoupling (walsh walsh_modulus)
open scoped Classical
variable {S : Type*} {g r : ℕ}

def generator (A : Units S g r) : Op (Joint S g r) := pulsePair A (upper S) (lower S)
def interaction (A B : Units S g r) : Op (Joint S g r) :=
  hermitianPart (bracket (star (generator A)) (generator B))

def initial (g r : ℕ) : WordSpace S (Letters g r) →ₗ[ℂ] Vec (Joint S g r) :=
  ∑ σ : Order (Bool × Fin g) r, weight σ • embed (fill σ)

theorem initial_ket (x : S → Letters g r) :
    initial g r (ket x) = vacuum (Bool × Fin g) r (Sum.inl ∘ x : Data S g r) := by
  simp only [initial,LinearMap.sum_apply,LinearMap.smul_apply,embed_ket,vacuum]

theorem restored (x : Data S g r) (hx : clean x) :
    act (P S (Letters g r) (Bank g r)) (vacuum (Bool × Fin g) r x) =
      vacuum (Bool × Fin g) r x := by
  simp [vacuum,map_sum,P_basis,hx]

theorem on_basis (hr : r ≠ 0) (A B : Units S g r)
    (ha : InputBlock A (upper S) (lower S) (P S (Letters g r) (Bank g r)))
    (hb : InputBlock B (upper S) (lower S) (P S (Letters g r) (Bank g r)))
    (hab : Independent (block A Sum.inl Sum.inl) (block B Sum.inl Sum.inl))
    (x : Data S g r) (hx : clean x) :
    let v := vacuum (Bool × Fin g) r x
    act (interaction A B) v = ((g:ℂ)*r)⁻¹ •
      act (swapSum (block A Sum.inl Sum.inl) (block B Sum.inl Sum.inl)) v := by
  intro v
  let p : Joint S g r := (x,fill (fun _ => 1))
  let Ω := column p v
  have h : interaction A B * Ω = ((g:ℂ)*r)⁻¹ •
      (swapSum (block A Sum.inl Sum.inl) (block B Sum.inl Sum.inl) * Ω) := by
    refine grouped_commutator hr walsh walsh_modulus (first S) (second S) _ Ω
      ?_ ?_ ?_ (fun u k i l m w =>
        (separated_star S u k m w).mul_left (separated S i l m w))
      A B ha hb hab (independent S g r) (P_star _ _ _) (column_action p (restored x hx))
    · intro u k
      rw [first, column_action p (annihilate x (false,u.1) u.2 k),column_zero]
    · intro u k i l
      rw [first,first,column_pair hr]
      simp only [Ω,v,true_and,Prod.ext_iff,and_assoc]
    · intro k u l i
      rw [second,second,column_pair hr]
      simp only [Ω,v,true_and,Prod.ext_iff,and_left_comm]
  have he := congrArg (fun T => act T (basis p)) h
  simpa only [act_mul,act_smul,Ω,column_at,↓reduceIte] using he

theorem on_vacuum (hr : r ≠ 0) (A B : Units S g r)
    (ha : InputBlock A (upper S) (lower S) (P S (Letters g r) (Bank g r)))
    (hb : InputBlock B (upper S) (lower S) (P S (Letters g r) (Bank g r)))
    (hab : Independent (block A Sum.inl Sum.inl) (block B Sum.inl Sum.inl))
    (v : WordSpace S (Letters g r)) :
    act (interaction A B) (initial g r v) = ((g:ℂ)*r)⁻¹ •
      act (swapSum (block A Sum.inl Sum.inl) (block B Sum.inl Sum.inl)) (initial g r v) := by
  let W := swapSum (block A Sum.inl Sum.inl) (block B Sum.inl Sum.inl)
  have h : (act (interaction A B)).comp (initial g r) =
      ((g:ℂ)*r)⁻¹ • (act W).comp (initial g r) := by
    apply embed_ext
    intro x
    rw [LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.comp_apply,initial_ket]
    exact on_basis hr A B ha hb hab _ fun a => ⟨x a,rfl⟩
  exact LinearMap.congr_fun h v

variable [DecidableEq S]

/-- Equation (7.5) on two disjoint sets of data sites, including the
contragredient action and arbitrary entangled data. -/
theorem fourfold (hr : r ≠ 0) (s t : Finset S) (hst : Disjoint s t) (d : Bool)
    (v : WordSpace S (Letters g r)) :
    act (interaction (representation g r s false) (representation g r t d))
      (initial g r v) = initial g r (FockInteraction.target s t d v) := by
  have hind : Independent (representation g r s false) (representation g r t d) := by
    cases d
    · exact independent_words _ s t hst
    · exact independent_dual_words _ s t hst
  rw [on_vacuum hr _ _ (input_block g r s false) (input_block g r t d)
    (fun _ _ _ _ => hind _ _ _ _)]
  cases d <;>
    simp only [FockInteraction.target,Bool.false_eq_true,↓reduceIte,map_smul,
      initial,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,representation,
      swap_embed,contraction_embed]

end FourierSchur.ExteriorPulse

end
end

-- Exterior Pulse Phase
section

/-! The four phases in Appendix I. The input to the pulse is the entire
matrix of transposed collective units, including the occupied-occupied
and empty-empty blocks. Opposite phases cancel both diagonal blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockWords Collective FockBasis
open scoped Classical Matrix
variable {S : Type*} {g r : ℕ}

def turn (k : Fin 4) : ℂ := Complex.exp ((k.val:ℂ) * (Real.pi / 2 * Complex.I))

theorem turn_eq (k : Fin 4) : turn k = Complex.I^k.val := by
  rw [turn,Complex.exp_nat_mul,Complex.exp_pi_div_two_mul_I]

section Phase
variable {R I : Type*} [Ring R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R]
  [DecidableEq I] [Fintype I]

def D (I R : Type*) [Ring R] [Algebra ℂ R] [DecidableEq I] (z : ℂ) :
    Matrix (I ⊕ I) (I ⊕ I) R := Matrix.fromBlocks 1 0 0 (z • (1 : Matrix I I R))

theorem D_change (z : ℂ) (A B E : Matrix I I R) :
    change (D I R z) (Matrix.fromBlocks A Bᴴ B E) =
      Matrix.fromBlocks A (z • Bᴴ) (star z • B) (star z • (z • E)) := by
  simp [change,D,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,
    smul_smul,mul_comm z]

theorem opposite (z : ℂ) (A B E : Matrix I I R) :
    (2:ℂ)⁻¹ • (change (D I R z) (Matrix.fromBlocks A Bᴴ B E) -
      change (D I R (-z)) (Matrix.fromBlocks A Bᴴ B E)) =
      phase (star z) (down B) := by
  rw [D_change,D_change,inv_smul_eq_iff₀ (by norm_num : (2:ℂ) ≠ 0),two_smul]
  ext (i|i) (j|j) <;>
    simp [phase,down,Matrix.conjTranspose_apply,neg_smul,sub_eq_add_neg] <;> rfl

theorem rotate_opposite (z : ℂ) (A B E : Matrix I I R)
    (M : Matrix (I ⊕ I) (I ⊕ I) R) :
    (2:ℂ)⁻¹ • (change (D I R z * M) (Matrix.fromBlocks A Bᴴ B E) -
      change (D I R (-z) * M) (Matrix.fromBlocks A Bᴴ B E)) =
      change M (phase (star z) (down B)) := by
  rw [← opposite z A B E,change_smul]
  congr 1
  simp [change,Matrix.conjTranspose_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]

end Phase

def diagonal (S : Type*) (g r : ℕ) (a p : Bool) :
    Matrix (Letters g r) (Letters g r) (Op (Joint S g r)) :=
  Matrix.of fun i j => if i.1 = j.1 then
    C (Data S g r) (a,i.1) (if p then .inr i.2 else .inl i.2) (if p then .inr j.2 else .inl j.2) else 0

def cross (S : Type*) (g r : ℕ) (a : Bool) :
    Matrix (Letters g r) (Letters g r) (Op (Joint S g r)) :=
  Matrix.of (if a then local₂ (second S) else upperBlock (first S))

def full (S : Type*) (g r : ℕ) (a : Bool) : Full (Op (Joint S g r)) g r :=
  Matrix.fromBlocks (diagonal S g r a false) (cross S g r a)ᴴ
    (cross S g r a) (diagonal S g r a true)

theorem cross_apply (S : Type*) (a : Bool) (i j : Letters g r) :
    cross S g r a i j =
      if i.1 = j.1 then C (Data S g r) (a,i.1) (.inr i.2) (.inl j.2) else 0 := by
  cases a <;> by_cases h : i.1 = j.1 <;>
    simp [cross,local₂,upperBlock,h,eq_comm,first,second,F]

theorem full_apply (S : Type*) (a p q : Bool) (i j : Letters g r) :
    full S g r a (FockLie.row p i) (FockLie.row q j) =
      if i.1 = j.1 then C (Data S g r) (a,i.1)
        (if p then .inr i.2 else .inl i.2) (if q then .inr j.2 else .inl j.2) else 0 := by
  cases p <;> cases q <;> by_cases h : i.1 = j.1 <;>
    simp [full,diagonal,FockLie.row,cross_apply,Matrix.conjTranspose_apply,h,eq_comm,C_star]

end FourierSchur.ExteriorPulse

end
end

-- Exterior Pulse Fourier
section

/-! The exact four phases of the collective Hamiltonians recover both
oriented cross-block entries. No oscillator representation enters here. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockWords Collective FockBasis
open scoped Classical Matrix
variable {S : Type*} {g r : ℕ}

def base (S : Type*) (g r : ℕ) (a : Bool) : Full (Op (Joint S g r)) g r :=
  if a then M₂ _ g r else M₁ _ g r

def M (S : Type*) (g r : ℕ) (a : Bool) (z : ℂ) : Full (Op (Joint S g r)) g r :=
  D _ _ z * base S g r a

def H (A : Units S g r) (a : Bool) (z : ℂ) : Op (Joint S g r) :=
  J A (change (M S g r a z) (full S g r a))

def pulse (A : Units S g r) (a : Bool) (k : Fin 4) : Op (Joint S g r) :=
  (-Complex.I) • H A a (turn k)

def channel (A : Units S g r) (a : Bool) : Op (Joint S g r) :=
  J (block A (FockLie.row a) (FockLie.row (!a))) (if a then lower S else upper S)

theorem phase_pair (A : Units S g r) (a : Bool) (z : ℂ) :
    (2:ℂ)⁻¹ • (H A a z - H A a (-z)) =
      J A (change (base S g r a) (phase (star z) (down (cross S g r a)))) := by
  rw [← rotate_opposite z (diagonal S g r a false) _ (diagonal S g r a true),
    J_smul]
  simp only [H,M,full,J,Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib]

variable [DecidableEq S]

theorem rep_adjoint (g r : ℕ) (s : Finset S) (d : Bool) :
    AdjointUnits (representation g r s d) := by
  cases d
  · exact wordUnits_star _ _
  · exact adjoint_dual (wordUnits_star _ _)

theorem rep_upper (s : Finset S) (d : Bool) (u v : Alphabet g r) (i j : Letters g r) :
    Commute (representation g r s d u v) (upper S i j) := by
  cases d
  · exact Commute.sum_left s _ _ fun a _ => word_upper a u v i j
  · exact (Commute.sum_left s _ _ fun a _ => word_upper a v u i j).neg_left

theorem rep_lower (s : Finset S) (d : Bool) (u v : Alphabet g r) (i j : Letters g r) :
    Commute (representation g r s d u v) (lower S i j) := by
  cases d
  · exact Commute.sum_left s _ _ fun a _ => word_lower a u v i j
  · exact (Commute.sum_left s _ _ fun a _ => word_lower a v u i j).neg_left

theorem phase_channel (g r : ℕ) (s : Finset S) (d a : Bool) (z : ℂ) :
    let A := representation g r s d
    (2:ℂ)⁻¹ • ((-Complex.I) • H A a z - (-Complex.I) • H A a (-z)) =
      fieldPulse (star z) (channel A a) := by
  intro A
  rw [← smul_sub,smul_comm,phase_pair]
  cases a
  · exact pulse₁ (first S) (rep_upper s d) (rep_adjoint g r s d) _
  · exact pulse₂ (second S) (rep_lower s d) (rep_adjoint g r s d) _

def re (A : Units S g r) (a : Bool) : Op (Joint S g r) :=
  (4:ℂ)⁻¹ • (pulse A a 3 - pulse A a 1)

def im (A : Units S g r) (a : Bool) : Op (Joint S g r) :=
  (4:ℂ)⁻¹ • (pulse A a 0 - pulse A a 2)

theorem parts (g r : ℕ) (s : Finset S) (d a : Bool) :
    let A := representation g r s d
    re A a = (2:ℂ)⁻¹ • fieldPulse Complex.I (channel A a) ∧
    im A a = (2:ℂ)⁻¹ • fieldPulse 1 (channel A a) := by
  intro A
  have h (k l : Fin 4) (z : ℂ) (hk : turn k = z) (hl : turn l = -z) :
      (4:ℂ)⁻¹ • (pulse A a k - pulse A a l) =
        (2:ℂ)⁻¹ • fieldPulse (star z) (channel A a) := by
    rw [pulse,pulse,hk,hl]
    have hp := phase_channel g r s d a z
    change (2:ℂ)⁻¹ • ((-Complex.I) • H A a z - (-Complex.I) • H A a (-z)) =
      fieldPulse (star z) (channel A a) at hp
    rw [← hp,smul_smul,← mul_inv]
    norm_num
  constructor
  · have ht : turn 3 = -Complex.I := by
      rw [turn_eq,show (3 : Fin 4).val = 3 by rfl,pow_succ,sq,Complex.I_mul_I,neg_one_mul]
    have hp := h 3 1 (-Complex.I) ht (by simp [turn_eq])
    simpa only [re,star_neg,show star Complex.I = -Complex.I from Complex.conj_I,neg_neg] using hp
  · have ht : turn 2 = -1 := by
      rw [turn_eq,show (2 : Fin 4).val = 2 by rfl,sq,Complex.I_mul_I]
    simpa only [im,star_one] using h 0 2 1 (by simp [turn_eq]) ht

end FourierSchur.ExteriorPulse

end
end

-- Exterior Pulse Lie
section

/-! The real quartic polynomial in the four physical phases gives the
defining and the contragredient interaction on every incoming vector. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockWords Collective
open scoped Classical
variable {S : Type*} {g r : ℕ}

def quadratic (A : Units S g r) (p : Bool) : Op (Joint S g r) :=
  if p then bracket (re A false) (im A true) + bracket (im A false) (re A true)
  else bracket (re A false) (re A true) - bracket (im A false) (im A true)

def quartic (A B : Units S g r) : Op (Joint S g r) :=
  bracket (quadratic A true) (quadratic B false) - bracket (quadratic A false) (quadratic B true)

variable [DecidableEq S]

theorem channel_eq (g r : ℕ) (s : Finset S) (d a : Bool) :
    let A := representation g r s d
    channel A a = complexPulse (re A a) (im A a) := by
  intro A
  have he : re A a = _ ∧ im A a = _ := parts g r s d a
  rw [he.1,he.2,complexPulse,fieldPulse_i,fieldPulse_one,
    smul_comm Complex.I,smul_smul Complex.I,mul_neg,Complex.I_mul_I,neg_neg,one_smul,
    ← smul_add,sub_add_add_cancel,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem generator_eq (g r : ℕ) (s : Finset S) (d : Bool) :
    let A := representation g r s d
    generator A = complexPulse (quadratic A false) (quadratic A true) := by
  intro A
  change bracket (channel A false) (channel A true) = _
  rw [channel_eq g r s d false,channel_eq g r s d true,quadratic_components]
  rfl

theorem parts_skew (g r : ℕ) (s : Finset S) (d a : Bool) :
    let A := representation g r s d
    star (re A a) = -re A a ∧ star (im A a) = -im A a := by
  intro A
  have he : re A a = _ ∧ im A a = _ := parts g r s d a
  rw [he.1,he.2]
  simp [star_smul,fieldPulse_skew]

theorem quadratic_skew (g r : ℕ) (s : Finset S) (d : Bool) :
    let A := representation g r s d
    star (quadratic A false) = -quadratic A false ∧
      star (quadratic A true) = -quadratic A true :=
  skew_components (parts_skew g r s d false).1 (parts_skew g r s d false).2
    (parts_skew g r s d true).1 (parts_skew g r s d true).2

theorem quartic_eq (g r : ℕ) (s t : Finset S) (d : Bool) :
    let A := representation g r s false
    let B := representation g r t d
    (-Complex.I) • interaction A B = quartic A B := by
  intro A B
  rw [interaction,generator_eq g r s false,generator_eq g r t d]
  exact real_lie_cross (quadratic_skew g r s false).1 (quadratic_skew g r s false).2
    (quadratic_skew g r t d).1 (quadratic_skew g r t d).2

theorem quartic_action (hr : r ≠ 0) (s t : Finset S) (hst : Disjoint s t) (d : Bool)
    (v : WordSpace S (Letters g r)) :
    act (quartic (representation g r s false) (representation g r t d)) (initial g r v) =
      initial g r ((-Complex.I) • FockInteraction.target s t d v) := by
  rw [← quartic_eq g r s t d,act_smul,fourfold hr s t hst,map_smul]

end FourierSchur.ExteriorPulse

end
end

-- Exterior Pulse Expansion
section

/-! The four exterior phases give a sum of 128 signed Lie monomials.
Each monomial has coefficient 1/256 after resolving all four channels. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockWords Collective
open FockExpansion (Signed Expansion)
open FockLie (κ κ_fourth)
open scoped Classical
variable {S : Type*} {g r : ℕ}

def allowed (A B : Units S g r) (x : Op (Joint S g r)) : Prop :=
  ∃ (a : Bool) (k : Fin 4), x = pulse A a k ∨ x = pulse B a k

def ratio : ℂ := 4*κ

theorem ratio_four : ratio^4 = 4 := by
  rw [ratio,mul_pow,κ_fourth]
  norm_num

theorem quadratic_terms {A : Units S g r} {p : Op (Joint S g r) → Prop}
    (h : ∀ a k, p (pulse A a k)) (b : Bool) :
    Expansion p 2 8 ((ratio*ratio) • quadratic A b) := by
  have he : ratio * (4:ℂ)⁻¹ = κ := by rw [ratio]; ring
  have hr (a : Bool) : Expansion p 1 2 (ratio • re A a) := by
    rw [re,smul_smul,he,smul_sub]
    exact (Expansion.gen (h a 3)).sub (Expansion.gen (h a 1))
  have hi (a : Bool) : Expansion p 1 2 (ratio • im A a) := by
    rw [im,smul_smul,he,smul_sub]
    exact (Expansion.gen (h a 0)).sub (Expansion.gen (h a 2))
  cases b
  · rw [quadratic,if_neg (by decide : ¬ false = true),smul_sub,
      ← bracket_scales,← bracket_scales]
    exact ((hr false).comm (hr true)).sub ((hi false).comm (hi true))
  · rw [quadratic,if_pos rfl,smul_add,← bracket_scales,← bracket_scales]
    exact ((hr false).comm (hi true)).add ((hi false).comm (hr true))

theorem quartic_terms (A B : Units S g r) :
    Expansion (allowed A B) 4 128 ((4:ℂ) • quartic A B) := by
  have hA := quadratic_terms (A:=A) (p:=allowed A B) (fun a k => ⟨a,k,Or.inl rfl⟩)
  have hB := quadratic_terms (A:=B) (p:=allowed A B) (fun a k => ⟨a,k,Or.inr rfl⟩)
  have he : ratio*ratio*(ratio*ratio) = 4 := by rw [← ratio_four]; ring
  have h := ((hA true).comm (hB false)).sub ((hA false).comm (hB true))
  rw [bracket_scales,bracket_scales,he,← smul_sub] at h
  exact h

theorem bounded_real_combination (A B : Units S g r) :
    ∃ (I : Type) (_ : Fintype I) (f : I → Op (Joint S g r)),
      Fintype.card I = 128 ∧ (∀ i, Signed (allowed A B) 4 (f i)) ∧
      quartic A B = (256:ℂ)⁻¹ • ∑ i, f i := by
  obtain ⟨I,hI,f,hc,hf,he⟩ := quartic_terms A B
  refine ⟨I,hI,f,hc,hf,?_⟩
  rw [κ_fourth] at he
  have h := congrArg (fun x : Op (Joint S g r) => (4:ℂ)⁻¹ • x) he
  simpa only [inv_smul_smul₀ (by norm_num : (4:ℂ) ≠ 0),smul_smul,inv_mul_cancel₀
    (by norm_num : (4:ℂ) ≠ 0),one_smul,← mul_inv,show (4:ℂ)*64 = 256 by norm_num] using h

end FourierSchur.ExteriorPulse

end
end

-- Exterior Pulse Physical
section

/-! Hermiticity and unitarity of the untwisted and phase-twisted physical
matrices. The Walsh matrix is unitary for a power-of-two group count. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockWords Collective FockBasis
open scoped Classical Matrix
variable {S : Type*} {g r : ℕ}

theorem turn_modulus (k : Fin 4) : star (turn k) * turn k = 1 := by
  rw [turn_eq,star_pow,← mul_pow,show star Complex.I = -Complex.I from Complex.conj_I,
    neg_mul,Complex.I_mul_I,neg_neg,one_pow]

theorem D_unitary (I R : Type*) [Fintype I] [DecidableEq I] [Ring R]
    [StarRing R] [Algebra ℂ R] [StarModule ℂ R] (k : Fin 4) :
    (D I R (turn k))ᴴ * D I R (turn k) = 1 ∧ D I R (turn k) * (D I R (turn k))ᴴ = 1 := by
  have h : turn k * star (turn k) = 1 := by rw [mul_comm,turn_modulus]
  have h₁ : turn k * (starRingEnd ℂ) (turn k) = 1 := h
  have h₂ : (starRingEnd ℂ) (turn k) * turn k = 1 := turn_modulus k
  simp [D,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,smul_smul,
    Matrix.fromBlocks_one,h₁,h₂]

theorem M_unitary (S : Type*) (p r : ℕ) (a : Bool) (k : Fin 4) :
    let U := M S (2^p) r a (turn k)
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  have h : (base S (2^p) r a)ᴴ * base S (2^p) r a = 1 ∧
      base S (2^p) r a * (base S (2^p) r a)ᴴ = 1 := by
    cases a
    · simp [base,M₁,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_one]
    · exact FockWalsh.M₂_unitary _ p r
  have hd := D_unitary (Letters (2^p) r) (Op (Joint S (2^p) r)) k
  intro U
  unfold U M
  rw [Matrix.conjTranspose_mul]
  constructor
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc _ (D _ _ _),hd.1,Matrix.one_mul,h.1]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc _ (base _ _ _ _)ᴴ,h.2,Matrix.one_mul,hd.2]

theorem diagonal_star (S : Type*) (g r : ℕ) (a p : Bool) :
    (diagonal S g r a p)ᴴ = diagonal S g r a p := by
  ext i j
  by_cases h : i.1 = j.1 <;>
    simp [diagonal,Matrix.conjTranspose_apply,h,eq_comm,C_star]

theorem full_star (S : Type*) (g r : ℕ) (a : Bool) :
    (full S g r a)ᴴ = full S g r a := by
  simp [full,Matrix.fromBlocks_conjTranspose,diagonal_star]

section Independence
variable {R I : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
  [StarModule ℂ R] [DecidableEq I] [Fintype I]

omit [StarRing R] [Algebra ℂ R] [StarModule ℂ R] [DecidableEq I] in
theorem independent_mul {A : I → I → R} {U V : Matrix I I R}
    (hu : Independent A U) (hv : Independent A V) : Independent A (U*V : Matrix I I R) := by
  intro x y i j
  rw [Matrix.mul_apply]
  exact Commute.sum_right _ _ _ fun k _ => (hu x y i k).mul_right (hv x y k j)

omit [Algebra ℂ R] [StarModule ℂ R] [DecidableEq I] [Fintype I] in
theorem independent_conj {A : I → I → R} {U : Matrix I I R}
    (ha : AdjointUnits A) (hu : Independent A U) : Independent A Uᴴ := by
  intro x y i j
  exact (independent_star ha hu x y j i).symm

omit [StarRing R] [StarModule ℂ R] [Fintype I] in
theorem independent_D (A : I ⊕ I → I ⊕ I → R) (z : ℂ) : Independent A (D I R z) := by
  rintro u v (i|i) (j|j) <;> by_cases h : i = j <;>
    simp [D,h,Commute.zero_right,Commute.one_right,
      (Commute.one_right (A u v)).smul_right z]

end Independence

theorem independent_base (A : Units S g r) (a : Bool) : Independent A (base S g r a) := by
  rintro u v (i|i) (j|j) <;> cases a <;> by_cases h : i = j <;>
    simp [base,M₁,M₂,h,Commute.zero_right,
      Commute.one_right,W]
  all_goals
    (try split_ifs) <;> simp only [Algebra.algebraMap_eq_smul_one,star_smul,star_one,star_zero] <;>
      first | exact (Commute.one_right _).smul_right _ | exact Commute.zero_right _

variable [DecidableEq S]

theorem independent_full (g r : ℕ) (s : Finset S) (d a : Bool) :
    Independent (representation g r s d) (full S g r a) := by
  have he (u v : Alphabet g r) (γ : Bool × Fin g) (i j : Row r) :
      Commute (representation g r s d u v) (C (Data S g r) γ i j) := by
    cases d
    · exact Commute.sum_left s _ _ fun t _ => word_entry t u v γ i j
    · exact (Commute.sum_left s _ _ fun t _ => word_entry t v u γ i j).neg_left
  have hf (p q : Bool) (x y : Alphabet g r) (i j : Letters g r) :
      Commute (representation g r s d x y) (full S g r a (FockLie.row p i) (FockLie.row q j)) := by
    rw [full_apply]
    split
    · exact he _ _ _ _ _
    · exact Commute.zero_right _
  rintro u v (i|i) (j|j)
  · exact hf false false u v i j
  · exact hf false true u v i j
  · exact hf true false u v i j
  · exact hf true true u v i j

theorem H_star (g r : ℕ) (s : Finset S) (d a : Bool) (z : ℂ) :
    star (H (representation g r s d) a z) = H (representation g r s d) a z := by
  let A := representation g r s d
  have ha := rep_adjoint g r s d
  have hM : Independent A (M S g r a z) :=
    independent_mul (independent_D _ _) (independent_base A a)
  have h : Independent A (change (M S g r a z) (full S g r a)) :=
    independent_mul (independent_mul (independent_conj ha hM) (independent_full g r s d a)) hM
  rw [H,← J_star ha h,← change_star,full_star]

theorem pulse_skew (g r : ℕ) (s : Finset S) (d a : Bool) (k : Fin 4) :
    star (pulse (representation g r s d) a k) = -pulse (representation g r s d) a k := by
  rw [pulse,star_smul,star_neg,show star Complex.I = -Complex.I from Complex.conj_I,
    H_star,neg_smul]

end FourierSchur.ExteriorPulse

end
end

-- Exterior Pulse Result
section

/-! Appendix I, vacuum identity and phase synthesis. The same signed list
works on all input amplitudes. Every elementary pulse has an explicit
group-local matrix before the word-level change of basis. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockWords FockDomain Collective
open FockExpansion (Signed)
open scoped Classical Matrix
variable {S : Type*} {g r : ℕ}

theorem initial_basis_inner (x y : S → Letters g r) :
    inner ℂ (inclusion _ (initial g r (ket x))) (inclusion _ (initial g r (ket y))) =
      inner ℂ (inclusion _ (ket x)) (inclusion _ (ket y)) := by
  rw [initial_ket,initial_ket,inner_vacuum]
  have he : (Sum.inl ∘ x : Data S g r) = Sum.inl ∘ y ↔ x = y :=
    ⟨fun h => funext (fun i => Sum.inl.inj (congrFun h i)),fun h => by rw [h]⟩
  rw [he]
  exact (inner_basis x y).symm

theorem initial_inner (v w : WordSpace S (Letters g r)) :
    inner ℂ (inclusion _ (initial g r v)) (inclusion _ (initial g r w)) =
      inner ℂ (inclusion _ v) (inclusion _ w) := by
  have he (x : WordSpace S (Letters g r)) : x = ∑ i ∈ x.support, x i • ket i := by
    simpa [ket,Finsupp.smul_single,Finsupp.sum_single] using
      (x.sum_of_support_subset (show x.support ⊆ x.support by rfl) Finsupp.single (by simp))
  rw [he v,he w]
  simp only [map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right,
    initial_basis_inner]

theorem initial_norm (v : WordSpace S (Letters g r)) :
    ‖inclusion _ (initial g r v)‖ = ‖inclusion _ v‖ := by
  have h := initial_inner v v
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  have h' : ‖inclusion _ (initial g r v)‖^2 = ‖inclusion _ v‖^2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,Complex.ofReal_pow]
    exact h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h'

variable [DecidableEq S]

theorem vacuum_identity (hr : r ≠ 0) (s t : Finset S) (hst : Disjoint s t) (d : Bool) :
    let A := representation g r s false
    let B := representation g r t d
    (∀ v : WordSpace S (Letters g r), ‖inclusion _ (initial g r v)‖ = ‖inclusion _ v‖) ∧
    (∀ v, act (interaction A B) (initial g r v) = initial g r (FockInteraction.target s t d v)) ∧
    (∀ x, allowed A B x → star x = -x) ∧
    ∃ (I : Type) (_ : Fintype I) (f : I → Op (Joint S g r)), Fintype.card I = 128 ∧
      (∀ i, Signed (allowed A B) 4 (f i)) ∧
      (-Complex.I) • interaction A B = (256:ℂ)⁻¹ • ∑ i, f i ∧
      ∀ v, act ((256:ℂ)⁻¹ • ∑ i, f i) (initial g r v) =
        initial g r ((-Complex.I) • FockInteraction.target s t d v) := by
  intro A B
  refine ⟨initial_norm, fourfold hr s t hst d, ?_, ?_⟩
  · rintro x ⟨a,k,h|h⟩
    · rw [h]
      exact pulse_skew _ _ _ _ _ _
    · rw [h]
      exact pulse_skew _ _ _ _ _ _
  · obtain ⟨I,hI,f,hc,hf,he⟩ := bounded_real_combination A B
    refine ⟨I,hI,f,hc,hf,(quartic_eq g r s t d).trans he,?_⟩
    intro v
    rw [← he]
    exact quartic_action hr s t hst d v

end FourierSchur.ExteriorPulse

end
end

-- Exterior Pulse Grouped
section

/-! Appendix I, group pulses. Regroup the two alphabet sets into g
local alphabets of size 2r. The auxiliary units include every site
in all r alternating copies, with no normalization inside the units. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockWords Collective FockBasis
open scoped Classical Matrix
variable {S : Type*} {g r : ℕ}

def alphabet (g r : ℕ) : Fin g × Row r ≃ Alphabet g r :=
  Equiv.prodSumDistrib _ _ _

def sector (A : Units S g r) (γ : Fin g) (i j : Row r) :=
  A (alphabet g r (γ,i)) (alphabet g r (γ,j))

def auxiliary (S : Type*) (r : ℕ) (a : Bool) (γ : Fin g) (i j : Row r) :
    Op (Joint S g r) :=
  ∑ t : Fin r, unit (Data S g r) ((a,γ),t) i j

theorem group_entry (S : Type*) (a : Bool) (γ η : Fin g) (i j : Row r) :
    full S g r a (alphabet g r (γ,i)) (alphabet g r (η,j)) =
      if γ = η then (r:ℂ)⁻¹ • auxiliary S r a γ j i else 0 := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact full_apply S a false false (γ,i) (η,j)
    | inr j => exact full_apply S a false true (γ,i) (η,j)
  | inr i =>
    cases j with
    | inl j => exact full_apply S a true false (γ,i) (η,j)
    | inr j => exact full_apply S a true true (γ,i) (η,j)

theorem group_exchange (A : Units S g r) (a : Bool) :
    J A (full S g r a) =
      (r:ℂ)⁻¹ • ∑ γ : Fin g, swapSum (sector A γ) (auxiliary S r a γ) := by
  unfold J
  rw [← Equiv.sum_comp (alphabet g r),Fintype.sum_prod_type,Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [swapSum,Finset.sum_comm (f:=fun i j => sector A γ j i * auxiliary S r a γ i j),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (alphabet g r),Fintype.sum_prod_type,Finset.sum_eq_single γ]
  · simp [group_entry,sector,Finset.smul_sum]
  · intro η _ h
    simp [group_entry,Ne.symm h]
  · simp

theorem group_contraction (A : Units S g r) (a : Bool) :
    J (dual A) (full S g r a) =
      -(r:ℂ)⁻¹ • ∑ γ : Fin g, contractSum (sector A γ) (auxiliary S r a γ) := by
  rw [group_exchange,neg_smul,← smul_neg,← Finset.sum_neg_distrib]
  apply congrArg ((r:ℂ)⁻¹ • ·)
  refine Finset.sum_congr rfl fun γ _ => ?_
  unfold swapSum contractSum sector dual
  rw [Finset.sum_comm]
  simp only [neg_mul,Finset.sum_neg_distrib]

end FourierSchur.ExteriorPulse

end
end

-- Exterior Pulse Scalar
section

/-! The phase-twisted Walsh change is genuinely a scalar letter matrix.
Move its two coefficients across the operator-valued coupling. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockWords Collective FockBasis
open scoped Classical Matrix
variable {S : Type*} {g r : ℕ}

def scalarBase (g r : ℕ) (a : Bool) : Full ℂ g r :=
  if a then M₂ _ g r else M₁ _ g r

def scalarM (g r : ℕ) (a : Bool) (z : ℂ) : Full ℂ g r :=
  D _ _ z * scalarBase g r a

theorem scalar_unitary (p r : ℕ) (a : Bool) (k : Fin 4) :
    let U := scalarM (2^p) r a (turn k)
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  have h : (scalarBase (2^p) r a)ᴴ * scalarBase (2^p) r a = 1 ∧
      scalarBase (2^p) r a * (scalarBase (2^p) r a)ᴴ = 1 := by
    cases a
    · exact M₁_unitary _ _ _
    · exact FockWalsh.M₂_unitary _ _ _
  have hd := D_unitary (Letters (2^p) r) ℂ k
  intro U
  unfold U scalarM
  rw [Matrix.conjTranspose_mul]
  constructor
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc _ (D _ _ _),hd.1,Matrix.one_mul,h.1]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc _ (scalarBase _ _ _)ᴴ,h.2,Matrix.one_mul,hd.2]

theorem scalar_D (S : Type*) (z : ℂ) (i j : Alphabet g r) :
    D _ (Op (Joint S g r)) z i j =
      algebraMap ℂ _ (D _ ℂ z i j) := by
  cases i with
  | inl i =>
    cases j with
    | inl j => by_cases h : i = j <;> simp [D,h]
    | inr j => simp [D]
  | inr i =>
    cases j with
    | inl j => simp [D]
    | inr j => by_cases h : i = j <;> simp [D,h,Algebra.algebraMap_eq_smul_one]

theorem scalar_base (S : Type*) (a : Bool) (i j : Alphabet g r) :
    base S g r a i j = algebraMap ℂ _ (scalarBase g r a i j) := by
  rcases i with i|i <;> rcases j with j|j <;> cases a <;>
    by_cases h : i = j <;> simp [base,scalarBase,M₁,M₂,h,W,← algebraMap_star_comm]
  all_goals split <;> simp [← algebraMap_star_comm]

theorem scalar_M (S : Type*) (a : Bool) (z : ℂ) (i j : Alphabet g r) :
    M S g r a z i j = algebraMap ℂ _ (scalarM g r a z i j) := by
  simp only [M,scalarM,Matrix.mul_apply,scalar_D,scalar_base,map_sum,map_mul]

theorem change_entry (a : Bool) (z : ℂ) (X : Full (Op (Joint S g r)) g r)
    (i j : Alphabet g r) :
    let U := scalarM g r a z
    change (M S g r a z) X i j =
      ∑ x, ∑ y, (star (U x i) * U y j) • X x y := by
  intro U
  rw [change, Matrix.mul_assoc,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.conjTranspose_apply,scalar_M,scalar_M,← algebraMap_star_comm,
    ← Algebra.commutes _ (X x y),← mul_assoc,← map_mul,Algebra.smul_def]

def rotated (U : Full ℂ g r) (A : Units S g r) : Units S g r :=
  fun x y => ∑ i, ∑ j, (star (U x i) * U y j) • A i j

theorem rotated_J (A : Units S g r) (a : Bool) (z : ℂ) :
    H A a z = J (rotated (scalarM g r a z) A) (full S g r a) := by
  let U := scalarM g r a z
  let f (i j x y : Alphabet g r) :=
    (star (U x i) * U y j) • (A i j * full S g r a x y)
  suffices (∑ i, ∑ j, ∑ x, ∑ y, f i j x y) = ∑ x, ∑ y, ∑ i, ∑ j, f i j x y by
    simpa only [H,J,rotated,change_entry,Finset.sum_mul,Finset.mul_sum,
      smul_mul_assoc,mul_smul_comm,f,U] using this
  let h (p q : Alphabet g r × Alphabet g r) := f p.1 p.2 q.1 q.2
  have he : (∑ p, ∑ q, h p q) = ∑ q, ∑ p, h p q := Finset.sum_comm
  simpa only [Fintype.sum_prod_type,h] using he

theorem rotated_dual (A : Units S g r) (U : Full ℂ g r) :
    rotated U (dual A) = dual (rotated Uᴴᵀ A) := by
  funext i j
  unfold dual rotated
  rw [Finset.sum_comm]
  simp only [Matrix.transpose_apply,Matrix.conjTranspose_apply,mul_comm,star_star,smul_neg,Finset.sum_neg_distrib]

/-- The second word in the contragredient representation uses the
entrywise conjugate change of basis and a negative contraction. -/
theorem H_grouped (A : Units S g r) (a : Bool) (z : ℂ) :
    let U := scalarM g r a z
    H A a z =
      (r:ℂ)⁻¹ • ∑ γ : Fin g, swapSum (sector (rotated U A) γ) (auxiliary S r a γ) ∧
    H (dual A) a z =
      -(r:ℂ)⁻¹ • ∑ γ : Fin g, contractSum (sector (rotated Uᴴᵀ A) γ) (auxiliary S r a γ) := by
  intro U
  rw [rotated_J,rotated_J,rotated_dual]
  exact ⟨group_exchange _ _,group_contraction _ _⟩

end FourierSchur.ExteriorPulse

end
end

-- Exterior Seed
section

/-! Matrix coefficients in the alternating tensor, in the order of the
auxiliary occurrences in a Haar loop. The label and the set of an entry
are fixed before its row and column coordinates are summed. -/
set_option autoImplicit false
set_option maxHeartbeats 530000
noncomputable section
namespace FourierSchur.ExteriorSeed
open ExteriorPulse Fock FockDomain HaarLoops
open scoped Classical
variable {Γ V X : Type*} {b c g r : ℕ}

def row (p : Bool) (i : Fin r) : Row r := if p then .inr i else .inl i

theorem row_eq (p q : Bool) (i j : Fin r) : row p i = row q j ↔ p = q ∧ i = j := by
  cases p <;> cases q <;> simp [row]

def expect (v : Vec X) : Op X →ₗ[ℂ] ℂ where
  toFun T := inner ℂ (inclusion _ v) (inclusion _ (act T v))
  map_add' T U := by rw [act_add,map_add,inner_add_right]
  map_smul' z T := by rw [act_smul,map_smul,inner_smul_right]; rfl

theorem expect_adj (v : Vec X) (T U : Op X) :
    expect v (T*U) = inner ℂ (inclusion _ (act (star T) v)) (inclusion _ (act U v)) := by
  change inner ℂ _ (inclusion _ (act (T*U) v)) = _
  rw [act_mul,hilbert_pairing,hilbert_pairing,adjoint_pairing,star_star]

variable [DecidableEq Γ]

def entry (X : Type*) (γ : Γ) (p q : Bool) (x y : Fin r) :
    Op (Register X Γ r) := C X γ (row p x) (row q y)

variable [Fintype Γ]

def moment (x : X) (L : List V) (p q : V → Bool)
    (γ : V → Γ) (i j : V → Fin r) : ℂ :=
  expect (vacuum Γ r x) ((L.map fun u => entry X (γ u) (p u) (q u) (i u) (j u)).prod)

def rawKernel (a p q : Fin c → Bool) (i o : Labels b c g r) : ℂ :=
  moment () (List.finRange c) p q (fun u => (a u,o.1 (.inr u)))
    (fun u => i.2 (.inr u)) (fun u => o.2 (.inr u))

def slot (X : Type*) (a p q idle : Bool) (u : Fin g) (i j : Fin r) :
    Op (Register X (Bool × Fin g) r) :=
  if idle then (if i = j then 1 else 0) else entry X (a,u) p q i j

def auxKernel (a p q idle : Fin c → Bool) (i o : Labels b c g r) : ℂ :=
  expect (vacuum (Bool × Fin g) r ()) ((List.ofFn fun u =>
    slot Unit (a u) (p u) (q u) (idle u) (o.1 (.inr u)) (i.2 (.inr u)) (o.2 (.inr u))).prod)

end FourierSchur.ExteriorSeed

end
end

-- Exterior Seed Rule
section

/-! Triangular vacuum rules and the Lie relation for transposed units. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
noncomputable section
namespace FourierSchur.ExteriorSeed
open ExteriorPulse Fock FockDomain Collective
open scoped Classical
variable {Γ X : Type*} {r : ℕ} [DecidableEq Γ]

theorem site_mul (X : Type*) (s : Slot Γ r) (i j k l : Row r) :
    ExteriorPulse.site X s i j * ExteriorPulse.site X s k l =
      if j = k then ExteriorPulse.site X s i l else 0 := by
  apply op_ext
  rintro ⟨x,y⟩
  by_cases h : j = k <;> by_cases hv : l = y s <;>
    simp [h,hv,act_mul,site_basis,act_zero,Function.update_idem]

theorem law_sum {I R : Type*} [DecidableEq I] [Ring R] {Z : Type*} [DecidableEq Z]
    (s : Finset Z) (E : Z → I → I → R) (h : ∀ z, UnitsLaw (E z))
    (hc : ∀ z t, z ≠ t → ∀ i j k l, Commute (E z i j) (E t k l)) :
    UnitsLaw (fun i j => ∑ z ∈ s, E z i j) := by
  intro i j k l
  rw [bracket_sum_left]
  have hl (z : Z) (hz : z ∈ s) :
      bracket (E z i j) (∑ t ∈ s, E t k l) =
        (if j = k then E z i l else 0) - (if l = i then E z k j else 0) := by
    rw [bracket_sum_right,Finset.sum_eq_single_of_mem z hz]
    · exact h z i j k l
    intro t _ ht
    exact sub_eq_zero.mpr (hc z t (Ne.symm ht) i j k l)
  rw [Finset.sum_congr rfl hl]
  exact sum_ite_sub s (j = k) (l = i) (fun z => E z i l) (fun z => E z k j)

theorem one_law (X : Type*) (z : Copy Γ r) : UnitsLaw (unit X z) := by
  refine law_sum Finset.univ (fun p => ExteriorPulse.site X (z,p)) ?_ ?_
  · intro p i j k l
    rw [bracket,site_mul,site_mul]
  · intro p q h
    exact site_commute X (fun e => h (congrArg Prod.snd e))

theorem group_law (X : Type*) (γ : Γ) :
    UnitsLaw (fun i j : Row r => ∑ t : Fin r, unit X (γ,t) i j) := by
  refine law_sum Finset.univ (fun t => unit X (γ,t)) (fun _ => one_law _ _) ?_
  intro p q h
  exact unit_commute X (fun e => h (congrArg Prod.snd e))

theorem bracket_C (X : Type*) (γ η : Γ) (i j k l : Row r) :
    bracket (C X γ i j) (C X η k l) = (r:ℂ)⁻¹ •
      ((if γ = η ∧ i = l then C X η k j else 0) -
        (if γ = η ∧ k = j then C X η i l else 0)) := by
  by_cases h : γ = η
  · subst γ
    unfold C
    rw [bracket_scales,← smul_smul,group_law X η j i l k]
    simp only [true_and,smul_sub,smul_ite,smul_zero]
  · simp [h,bracket,(C_commute X h i j k l).eq]

variable [Fintype Γ]

theorem occupied (x : X) (c : Copy Γ r) (i j : Fin r) :
    act (unit X c (.inr i) (.inr j)) (vacuum Γ r x) =
      if i = j then vacuum Γ r x else 0 := by
  simp only [vacuum,map_sum,map_smul,fill_occupied]
  by_cases h : i = j
  · subst i
    have he (σ : Order Γ r) : paint σ c j (.inr j) = fill σ := by
      exact Function.update_eq_self_iff.mpr (by simp [fill])
    simp [he]
  rw [if_neg h]
  exact cancel_repeated x c (Ne.symm h)

theorem right_zero (x : X) (γ : Γ) (q : Bool) (i j : Fin r) :
    act (entry X γ false q i j) (vacuum Γ r x) = 0 := by
  simp [entry,C,unit,row,act_smul,act_sum,vacuum,map_sum,site_basis,fill]

theorem left_diagonal (hr : r ≠ 0) (x : X) (γ : Γ) (q : Bool) (i j : Fin r) :
    act (star (entry X γ true q i j)) (vacuum Γ r x) =
      if q = true ∧ i = j then vacuum Γ r x else 0 := by
  unfold entry
  rw [C_star]
  cases q
  · exact (right_zero x γ true j i).trans (by simp)
  · simp only [row,if_true,C,act_smul,act_sum,occupied,true_and]
    by_cases h : i = j
    · simp [h,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hr : (r:ℂ) ≠ 0)]
    simp [h]

theorem expect_one (x : X) :
    expect (vacuum Γ r x) 1 = 1 := by
  change inner ℂ _ (inclusion _ (act 1 _)) = _
  rw [act_one,inner_vacuum,if_pos rfl]

theorem expect_left (hr : r ≠ 0) (x : X) (γ : Γ) (q : Bool) (i j : Fin r)
    (U : Op (Register X Γ r)) :
    expect (vacuum Γ r x) (entry X γ true q i j * U) =
      if q = true ∧ i = j then expect (vacuum Γ r x) U else 0 := by
  rw [expect_adj,left_diagonal hr]
  split
  · rfl
  · simp

theorem expect_bracket (x : X) (γ : Γ) (q : Bool) (i j : Fin r)
    (U : Op (Register X Γ r)) :
    expect (vacuum Γ r x) (entry X γ false q i j * U) =
      expect (vacuum Γ r x) (bracket (entry X γ false q i j) U) := by
  have h : expect (vacuum Γ r x) (U*entry X γ false q i j) = 0 := by
    rw [expect_adj,right_zero,map_zero,inner_zero_right]
  rw [bracket,map_sub,h,sub_zero]

end FourierSchur.ExteriorSeed

end
end
