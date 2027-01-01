import FourierSchur.HarmonicAnalysis.HaarDesign
import FourierSchur.HarmonicAnalysis.PieriSpectrum
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import FourierSchur.HarmonicAnalysis.FockUnitaryFlow
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Data.List.OfFn
import Mathlib.RingTheory.TensorProduct.Maps

-- Haar Bound
section

/-! # H.1, the Haar bound with fixed set transitions -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarOrder Finset
open scoped Matrix.Norms.L2Operator

variable {b c n g r k l : ℕ}

/-- A trace follows a single cycle, by the sequential product order. -/
theorem Diagram.follow {τ : Equiv.Perm (Ports b c)} {K : Pins b c} {x y L}
    (h : Diagram τ K x y n L) :
    τ.SameCycle x y ∧ ∀ i ∈ L, τ.SameCycle x i := by
  induction h with
  | empty i => exact ⟨.refl _ _, by simp⟩
  | data i =>
    refine ⟨(Equiv.Perm.SameCycle.refl _ _).apply_right,?_⟩
    simp [Equiv.Perm.SameCycle.refl]
  | auxiliary i =>
    refine ⟨(Equiv.Perm.SameCycle.refl _ _).apply_right,?_⟩
    simp [Equiv.Perm.SameCycle.refl]
  | product _ _ ih ig =>
    refine ⟨ih.1.trans ig.1,fun i hi => ?_⟩
    exact (List.mem_append.mp hi).elim (ih.2 i) fun h => ih.1.trans (ig.2 i h)
  | pinch _ _ _ ih => exact ih

theorem Diagram.one_loop {τ : Equiv.Perm (Ports b c)} {K : Pins b c} {x y L}
    (h : Diagram τ K x y n L) (hall : ∀ i, i ∈ L) :
    Nat.card (OrbitOf τ) ≤ 1 := by
  let f : Unit → OrbitOf τ := fun _ => orbit τ x
  have hf : Function.Surjective f := by
    intro u
    obtain ⟨i,rfl⟩ := orbit_covered τ u
    exact ⟨(),Quotient.sound (h.follow.2 i (hall i))⟩
  simpa using Nat.card_le_card_of_surjective f hf

/-- One fixed assignment of set labels. Each transition has a group
contraction and a position contraction. The occurrence list specifies the
trace order and the two subsequences are indexed in product order. -/
structure Branch (b c g r n : ℕ) where
  τ : Equiv.Perm (Ports b c)
  K : Pins b c
  x : Ports b c
  path : List (Ports b c)
  syntax_ok : Diagram τ K x x n path
  covers : ∀ i, i ∈ path
  left : Ports b c → Mat g
  right : Ports b c → Mat r
  left_ok : ∀ i, IsContraction (left i)
  right_ok : ∀ i, IsContraction (right i)
  dual : Bool
  which : Fin b → Bool
  lo : Fin b → Fin 2
  hi : Fin b → Fin 2
  momentum : Fin c → Bool
  adjoint : Fin c → Bool
  array : Fin c → Bool
  idle : Fin c → Bool := fun _ => false

variable [NeZero g] [NeZero r]

def Branch.value (B : Branch b c g r n) (k l : ℕ) : HaarTrace.Op (States k l g r) :=
  raw B.τ B.K B.left B.right (dataKernel k l B.dual B.which B.lo B.hi)
    (auxKernel B.momentum B.adjoint B.array B.idle)

def cost (b c : ℕ) : ℝ := b.factorial * (c.factorial:ℝ) * (3*b:ℝ)^(3*b)

/-- Operator norm of the full constrained trace sum over group and
position labels, after Haar and vacuum averaging. -/
theorem Branch.bound (B : Branch b c g r n)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (hb : b ≤ g*r) :
    ‖B.value k l‖ ≤ (g:ℝ)^(n+1) * r * cost b c := by
  obtain ⟨C,hc,hd⟩ := data_kernel (c:=c) hk hl hb B.dual B.which B.lo B.hi
  obtain ⟨j,hj,ν,w,hw,hf⟩ := aux_kernel (b:=b) (g:=g) (r:=r)
    B.momentum B.adjoint B.array B.idle
  have hD : dataKernel (c:=c) (g:=g) (r:=r) k l B.dual B.which B.lo B.hi =
      (fun i o => ∑ π, dataTerm π (C π) i o) := funext fun i => funext (hd i)
  have hF : auxKernel (b:=b) (g:=g) (r:=r) B.momentum B.adjoint B.array B.idle =
      (fun i o => ∑ z, auxTerm (ν z) (w z) i o) := funext fun i => funext (hf i)
  rw [value,hD,hF,separate B.τ B.K B.left B.right
    (fun π => dataTerm π (C π)) (fun z => auxTerm (ν z) (w z))]
  calc
    _ ≤ ∑ _π : Perm b, ∑ _z : Fin j, (g:ℝ)^(n+1)*r*(3*b:ℝ)^(3*b) := by
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun π _ => (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
      exact term_bound B.left B.right B.left_ok B.right_ok
        (B.syntax_ok.one_loop B.covers) B.syntax_ok B.covers π (ν z) (hc π) (hw z)
    _ = (g:ℝ)^(n+1)*r*(b.factorial*(j:ℝ)*(3*b:ℝ)^(3*b)) := by
      simp only [sum_const,card_univ,nsmul_eq_mul,Perm,Fintype.card_perm,Fintype.card_fin]
      ring
    _ ≤ _ := by unfold cost; gcongr

end FourierSchur.HaarLoops

end
end

-- Haar Pair Change
section

/-! # Entangled two-word basis changes on the permitted Schur sectors. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPair
open Tableaux WordCasimir HighestWeight Finset Matrix HaarTrace
open scoped ComplexConjugate

variable {d k l w : ℕ}

def L (U : Mat d) : Op (Space k l d w) :=
  ((changeLeft U).restrict (p:=space k l d w) fun _ h => changeLeft_closed U h).toContinuousLinearMap

def R (U : Mat d) : Op (Space k l d w) :=
  ((changeRight U).restrict (p:=space k l d w) fun _ h => changeRight_closed U h).toContinuousLinearMap

def paired (U T : Mat d) : Op (Space k l d w) := L U * R T

theorem LR_comm (U T : Mat d) :
    paired (k:=k) (l:=l) (w:=w) U T = R T * L U := by
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  change changeLeft U (changeRight T v.val) = changeRight T (changeLeft U v.val)
  have he (y : Word l d) : first y (changeLeft U (changeRight T v.val)) =
      first y (changeRight T (changeLeft U v.val)) := by
    simp only [first_changeLeft,first_changeRight,map_sum,map_smul]
  ext ⟨x,y⟩
  exact congrFun (by simpa only [read_first] using congrArg (vec k d) (he y) :
    (fun x => changeLeft U (changeRight T v.val) (x,y)) =
      (fun x => changeRight T (changeLeft U v.val) (x,y))) x

theorem L_inner (U : Mat d) (h : Uᴴ * U = 1) (x y : Space k l d w) :
    inner ℂ (L U x) (L U y) = inner ℂ x y := by
  rw [first_ip,first_ip x]
  apply sum_congr rfl
  intro p _
  change Haar.ip (first _ (changeLeft U x.val)) (first _ (changeLeft U y.val)) = _
  rw [first_changeLeft,first_changeLeft,change_unitary U h]
  rfl

theorem R_inner (U : Mat d) (h : Uᴴ * U = 1) (x y : Space k l d w) :
    inner ℂ (R U x) (R U y) = inner ℂ x y := by
  rw [second_ip,second_ip x]
  apply sum_congr rfl
  intro p _
  change Haar.ip (second _ (changeRight U x.val)) (second _ (changeRight U y.val)) = _
  rw [second_changeRight,second_changeRight,change_unitary U h]
  rfl

theorem paired_inner (U T : Mat d) (hU : Uᴴ * U = 1) (hT : Tᴴ * T = 1) (x y : Space k l d w) :
    inner ℂ (paired U T x) (paired U T y) = inner ℂ x y :=
  (L_inner U hU _ _).trans (R_inner T hT _ _)

theorem left_move (U T : Mat d) (h : U * Uᴴ = 1) (i j : Fin d) (x : Space k l d w) :
    leftOp i j (paired U T x) =
      ∑ a, ∑ b, (Uᴴ a i * U j b) • paired U T (leftOp a b x) := by
  apply Subtype.ext
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower]
  change left i j (changeLeft U (changeRight T x.val)) =
    ∑ a, ∑ b, (Uᴴ a i * U j b) • changeLeft U (changeRight T (left a b x.val))
  suffices he : ∀ y : Word l d, first y (left i j (changeLeft U (changeRight T x.val))) =
      first y (∑ a, ∑ b, (Uᴴ a i * U j b) • changeLeft U (changeRight T (left a b x.val))) by
    ext ⟨z,y⟩
    have hh := congrArg (vec k d) (he y)
    rw [read_first,read_first] at hh
    exact congrFun hh z
  intro y
  rw [first_left,first_changeLeft,change_collective U h]
  simp only [map_sum,map_smul,first_changeLeft,first_changeRight,first_left]

theorem right_move (U T : Mat d) (h : T * Tᴴ = 1) (i j : Fin d) (x : Space k l d w) :
    rightOp i j (paired U T x) =
      ∑ a, ∑ b, (Tᴴ a i * T j b) • paired U T (rightOp a b x) := by
  simp only [LR_comm U T]
  apply Subtype.ext
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower]
  change right i j (changeRight T (changeLeft U x.val)) =
    ∑ a, ∑ b, (Tᴴ a i * T j b) • changeRight T (changeLeft U (right a b x.val))
  suffices he : ∀ z : Word k d, second z (right i j (changeRight T (changeLeft U x.val))) =
      second z (∑ a, ∑ b, (Tᴴ a i * T j b) • changeRight T (changeLeft U (right a b x.val))) by
    ext ⟨z,y⟩
    have hh := congrArg (vec l d) (he z)
    rw [read_second,read_second] at hh
    exact congrFun hh y
  intro z
  rw [second_right,second_changeRight,change_collective T h]
  simp only [map_sum,map_smul,second_changeRight,second_changeLeft,second_right]

end FourierSchur.HaarPair

end
end

-- Haar Budget
section

/-! # The absolute constants and the design precision budget in (H.1). -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
variable {b c d s m : ℕ}

theorem factorial_le {x : ℝ} (h : (b:ℝ) ≤ x) : (b.factorial:ℝ) ≤ x^b := by
  have hb : (b.factorial:ℝ) ≤ (b:ℝ)^b := by exact_mod_cast Nat.factorial_le_pow b
  exact hb.trans (pow_le_pow_left₀ (by positivity) h _)

theorem cost_budget (hd : 0 < d) (h : b+c ≤ 2*d) :
    (2:ℝ)^(4*d) * cost b c ≤ (16*d:ℝ)^(16*d) := by
  have hb : (b:ℝ) ≤ 2*d := by exact_mod_cast (show b ≤ 2*d by omega)
  have hc : (c:ℝ) ≤ 2*d := by exact_mod_cast (show c ≤ 2*d by omega)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  let X : ℝ := 16*d
  have hx : 2 ≤ X := by unfold X; linarith
  calc
    _ ≤ X^(4*d) * (X^b * X^c * X^(3*b)) := by
      have h₁ := factorial_le (show (b:ℝ) ≤ X by unfold X; linarith)
      have h₂ := factorial_le (show (c:ℝ) ≤ X by unfold X; linarith)
      have h₃ : (3:ℝ)*b ≤ X := by unfold X; linarith
      unfold cost
      gcongr
    _ = X^(4*d+(b+c+3*b)) := by rw [pow_add,pow_add,pow_add]
    _ ≤ X^(16*d) := pow_le_pow_right₀ (by linarith) (by omega)

def mass (s b c : ℕ) : ℝ :=
  (s:ℝ)^(2*(b+c)) * (c.factorial * ((s:ℝ)^(2*b) * (3*s:ℝ)^b))

theorem mass_budget (hm : 1 ≤ m) (hs : 4*m ≤ s) (hd : d ≤ m+1) (h : b+c ≤ 2*d) :
    (2:ℝ)^(4*d) * mass s b c ≤ (s:ℝ)^(32*m) := by
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast (show 3 ≤ s by omega)
  have hc := factorial_le (show (c:ℝ) ≤ s by exact_mod_cast (show c ≤ s by omega))
  have hmul : (3:ℝ)*s ≤ (s:ℝ)*s := by gcongr
  calc
    _ ≤ (s:ℝ)^(4*d) *
        ((s:ℝ)^(2*(b+c)) * ((s:ℝ)^c * ((s:ℝ)^(2*b) * ((s:ℝ)*s)^b))) := by
      unfold mass
      have hx : (2:ℝ) ≤ s := by linarith
      gcongr
    _ = (s:ℝ)^(4*d+(2*(b+c)+(c+(2*b+(b+b))))) := by simp only [mul_pow,pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

/-- If log s ≤ aL, choosing the design precision constant ≥ 32a
absorbs all the label and coefficient sums, including all set choices. -/
theorem exponential_budget {L a C : ℝ} (hs : 0 < s) (hL : 0 ≤ L)
    (hl : Real.log s ≤ a * L) (hc : 32*a ≤ C) :
    (s:ℝ)^(32*m) * Real.exp (-(C*m*L)) ≤ 1 := by
  have he : Real.exp (Real.log s) = s := Real.exp_log (by exact_mod_cast hs)
  calc
    _ = Real.exp (((32*m:ℕ):ℝ)*Real.log s - C*m*L) := by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_nat_mul,he]
    _ ≤ 1 := by
      rw [Real.exp_le_one_iff]
      push_cast
      have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 32*(m:ℝ) by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hc (show 0 ≤ (m:ℝ)*L by positivity)
      linarith

/-- Two identity markers per effective pinch are permitted. The
4m-design degree still depends only on the data count. -/
theorem padded_mass_budget (hm : 1 ≤ m) (hs : 4*m ≤ s)
    (hd : d ≤ 3*(m+1)) (h : b+c ≤ 2*d) :
    (2:ℝ)^(4*d) * mass s b c ≤ (s:ℝ)^(128*m) := by
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast (show 3 ≤ s by omega)
  have hmul : (3:ℝ)*s ≤ (s:ℝ)*s := by gcongr
  have hc := factorial_le (show (c:ℝ) ≤ (s:ℝ)*s from
    le_trans (by exact_mod_cast (show c ≤ 3*s by omega)) hmul)
  calc
    _ ≤ (s:ℝ)^(4*d) *
        ((s:ℝ)^(2*(b+c)) * (((s:ℝ)*s)^c * ((s:ℝ)^(2*b) * ((s:ℝ)*s)^b))) := by
      unfold mass
      have hx : (2:ℝ) ≤ s := by linarith
      gcongr
    _ = (s:ℝ)^(4*d+(2*(b+c)+((c+c)+(2*b+(b+b))))) := by simp only [mul_pow,pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

theorem padded_exponential_budget {L a C : ℝ} (hs : 0 < s) (hL : 0 ≤ L)
    (hl : Real.log s ≤ a * L) (hc : 128*a ≤ C) :
    (s:ℝ)^(128*m) * Real.exp (-(C*m*L)) ≤ 1 := by
  have he : Real.exp (Real.log s) = s := Real.exp_log (by exact_mod_cast hs)
  calc
    _ = Real.exp (((128*m:ℕ):ℝ)*Real.log s - C*m*L) := by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_nat_mul,he]
    _ ≤ 1 := by
      rw [Real.exp_le_one_iff]
      push_cast
      have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 128*(m:ℝ) by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hc (show 0 ≤ (m:ℝ)*L by positivity)
      linarith

end FourierSchur.HaarLoops

end
end

-- Haar Mass
section

/-! # Coefficient mass of the finite index expansion in H.2 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Classical
variable {s b c k l n g r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem scalar_entry {A : Mat s} (h : IsContraction A) (i j : Fin s) : ‖A i j‖ ≤ 1 := by
  have hs : mix A (Pi.single j 1) = fun x => A x j := by
    funext x
    simp [mix,Pi.single_apply]
  have hh := h (Pi.single j 1)
  rw [hs] at hh
  have he : energy (Pi.single j (1 : ℂ)) = 1 := by
    rw [energy,sum_eq_single_of_mem j (mem_univ _)]
    · simp
    · intro x _ hx; simp [hx]
  rw [he] at hh
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  exact (single_le_sum (f:=fun x => ‖A x j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hh

theorem edge_bound (A : Ports b c → Mat s) (h : ∀ i, IsContraction (A i))
    (τ : Equiv.Perm (Ports b c)) (x y : Ports b c → Fin s) :
    ‖edge A τ x y‖ ≤ 1 := by
  rw [edge,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => scalar_entry (h i) _ _)

theorem block_entry {A : Matrix (Fin s) (Fin s) (Op H)} {K : ℝ} (hk : 0 ≤ K)
    (h : BlockBound A K) (i j : Fin s) : ‖A i j‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ hk
  intro v
  have hs : run A (Pi.single j v) = fun x => A x j v := by
    funext x
    simp [run,Pi.single_apply,apply_ite]
  have he : energy (Pi.single j v) = ‖v‖^2 := by
    rw [energy,sum_eq_single_of_mem j (mem_univ _)]
    · simp
    · intro x _ hx; simp [hx]
  have hh := h (Pi.single j v)
  rw [hs,he] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (single_le_sum (f:=fun x => ‖A x j v‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hh

theorem ordered_bound (f : Fin b → Op H) {K : ℝ} (hk : 0 ≤ K) (h : ∀ i, ‖f i‖ ≤ K) :
    ‖ordered f‖ ≤ K^b := by
  induction b with
  | zero =>
    simp only [ordered,List.ofFn_zero,List.prod_nil,pow_zero]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simp
  | succ b ih =>
    rw [ordered_cons,pow_succ']
    exact (norm_mul_le _ _).trans
      (mul_le_mul (h 0) (ih _ (fun i => h i.succ)) (norm_nonneg _) hk)

theorem reduce_scale {A : Op H} {K : ℝ} (h : ‖A‖ ≤ K) {r : ℝ} (hr : 1 ≤ r) :
    ‖(r:ℂ)⁻¹ • A‖ ≤ K := by
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < r)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hr)).trans h

variable [NeZero g] [NeZero r]

theorem kernel_bound (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (dual : Bool)
    (which : Fin b → Bool) (lo hi : Fin b → Fin 2) (x y : Word b (g*r)) :
    ‖kernelOf (HaarPair.scaled k l (g*r) r dual which lo hi) x y‖ ≤
      (3*((g*r:ℕ):ℝ))^b := by
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ r)
  have hs := sector_inputs (finProdFinEquiv (m:=2) (n:=g*r)).toEmbedding
    (fun z => z && dual) (HaarPair.sectors k l (2*(g*r)) (g*r)) hr
    (by intro z; cases z
        · exact_mod_cast hk
        · exact_mod_cast hl)
  apply ordered_bound _ (by positivity)
  intro i
  have hh := (hs (which i) (lo i) (hi i)).1
  have he := block_entry (by positivity) hh (x i) (y i)
  exact reduce_scale (H:=States k l g r) he hr

omit [NeZero g] in
theorem auxiliary_bound (q t a idle : Fin c → Bool) (i o : Labels b c g r) :
    ‖auxKernel q t a idle i o‖ ≤ c.factorial := by
  obtain ⟨j,hj,ν,w,hw,hm⟩ := aux_kernel (b:=b) (r:=r) (g:=g) q t a idle
  rw [hm]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin j, (1:ℝ) := by
      apply sum_le_sum
      intro u _
      unfold auxTerm
      split
      · exact (le_mul_of_one_le_right (norm_nonneg _)
          (one_le_pow₀ (by exact_mod_cast (NeZero.one_le : 1 ≤ r)))).trans (hw u)
      · simp
    _ ≤ _ := by simpa using (show (j:ℝ) ≤ c.factorial by exact_mod_cast hj)

omit [NeZero g] [NeZero r] in
theorem assign_card : Fintype.card (Labels b c g r) = (g*r)^(b+c) := by
  simp [Labels,Ports,mul_pow]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NeZero g] [NeZero r] in
theorem raw_error (τ : Equiv.Perm (Ports b c)) (K : Pins b c)
    (A : Ports b c → Mat g) (B : Ports b c → Mat r)
    (ha : ∀ i, IsContraction (A i)) (hb : ∀ i, IsContraction (B i))
    (D D' : Labels b c g r → Labels b c g r → E)
    (F : Labels b c g r → Labels b c g r → ℂ)
    {δ : ℝ} (hd : ∀ i o, ‖D i o - D' i o‖ ≤ δ)
    (hf : ∀ i o, ‖F i o‖ ≤ c.factorial) (hδ : 0 ≤ δ) :
    ‖raw τ K A B D F - raw τ K A B D' F‖ ≤
      ((g*r:ℕ):ℝ)^(2*(b+c)) * (c.factorial * δ) := by
  unfold raw
  simp_rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _o : Labels b c g r, ∑ _i : Labels b c g r, c.factorial * δ := by
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun o _ => (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      by_cases h : valid K i o
      · rw [if_pos h,if_pos h,← smul_sub,norm_smul,norm_mul,norm_mul]
        have hq := mul_le_one₀ (edge_bound A ha τ o.1 i.1) (norm_nonneg _)
          (edge_bound B hb τ o.2 i.2)
        exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) hq).trans (hf i o))
          (hd i o) (norm_nonneg _) (by positivity)
      · rw [if_neg h,if_neg h,sub_zero,norm_zero]
        positivity
    _ = _ := by
      simp only [sum_const,card_univ,assign_card,nsmul_eq_mul]
      rw [Nat.cast_pow,two_mul,pow_add]
      ring

end FourierSchur.HaarLoops

end
end

-- Haar Basis
section

/-! # Covariance of both choices of data matrices under the paired seed -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPair
open Haar HaarTrace Finset
open scoped Matrix ComplexConjugate

variable {k l s : ℕ}

abbrev PairSpace (k l s : ℕ) := Space k l (2*s) s

def secondUnitary (U : Group s) (dual : Bool) : Mat s :=
  if dual then bar U.val else U.val

theorem second_ok (U : Group s) (dual : Bool) : secondUnitary U dual ∈ unitary (Mat s) := by
  unfold secondUnitary
  split
  · exact bar_unitary U
  · exact U.property

def basisChange (k l : ℕ) (dual : Bool) (U : Group s) : Op (PairSpace k l s) :=
  paired (onSets U.val) (onSets (secondUnitary U dual))

theorem basisChange_inner (dual : Bool) (U : Group s) (x y : PairSpace k l s) :
    inner ℂ (basisChange k l dual U x) (basisChange k l dual U y) = inner ℂ x y := by
  exact paired_inner _ _ (onSets_unitary U.property).1 (onSets_unitary (second_ok U dual)).1 x y

def single (k l s : ℕ) (dual which : Bool) (a b : Fin 2) (i j : Fin s) : Op (PairSpace k l s) :=
  letters finProdFinEquiv.toEmbedding (fun z => z && dual) (ops k l (2*s) s) which a b i j

theorem single_move (dual which : Bool) (U : Group s) (a b : Fin 2) (i j : Fin s)
    (x : PairSpace k l s) :
    single k l s dual which a b i j (basisChange k l dual U x) =
      ∑ h, ∑ t, (U.val i h * star (U.val j t)) •
        basisChange k l dual U (single k l s dual which a b h t x) := by
  have h : onSets U.val * (onSets U.val)ᴴ = 1 := (onSets_unitary U.property).2
  cases which with
  | false =>
    change leftOp (finProdFinEquiv (b,j)) (finProdFinEquiv (a,i))
      (paired (onSets U.val) (onSets (secondUnitary U dual)) x) = _
    rw [left_move _ _ h,onSets_expansion,sum_comm]
    apply sum_congr rfl
    intro h _
    apply sum_congr rfl
    intro t _
    rw [mul_comm (star (U.val j t)) (U.val i h)]
    rfl
  | true =>
    cases dual with
    | false =>
      change rightOp (finProdFinEquiv (b,j)) (finProdFinEquiv (a,i))
        (paired (onSets U.val) (onSets U.val) x) = _
      rw [right_move _ _ h,onSets_expansion,sum_comm]
      apply sum_congr rfl
      intro h _
      apply sum_congr rfl
      intro t _
      rw [mul_comm (star (U.val j t)) (U.val i h)]
      rfl
    | true =>
      have hT : onSets (bar U.val) * (onSets (bar U.val))ᴴ = 1 :=
        (onSets_unitary (bar_unitary U)).2
      change -(rightOp (finProdFinEquiv (a,i)) (finProdFinEquiv (b,j))
        (paired (onSets U.val) (onSets (bar U.val)) x)) = _
      rw [right_move _ _ hT,onSets_expansion]
      simp only [bar_eq,star_star,← sum_neg_distrib]
      apply sum_congr rfl
      intro x' _
      apply sum_congr rfl
      intro y' _
      rw [← smul_neg,← map_neg]
      rfl

theorem scaled_move (r : ℝ) (dual which : Bool) (U : Group s) (a b : Fin 2) (i j : Fin s)
    (x : PairSpace k l s) :
    ((r:ℂ)⁻¹ • single k l s dual which a b i j) (basisChange k l dual U x) =
      basisChange k l dual U
        (conjugateBlock U (fun h t => (r:ℂ)⁻¹ • single k l s dual which a b h t) i j x) := by
  rw [_root_.smul_apply,single_move,conjugateBlock]
  simp only [_root_.sum_apply,_root_.smul_apply,map_sum,map_smul,smul_sum,mul_smul]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro t _
  rw [smul_comm (r:ℂ)⁻¹,smul_comm (r:ℂ)⁻¹]

end FourierSchur.HaarPair

end
end

-- Haar Initial
section

/-!
# The initial trace estimate, Appendix H.2

All summands use the same finite design. No entry, contraction or loop
count bounds are hypotheses. Each fixed-set branch is an expanded product
with one numerical transition between consecutive nonlinear factors.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Matrix.Norms.L2Operator Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ι : Type*} [Fintype ι] {d b c n u g r k l m : ℕ} {δ : ℝ}

theorem weighted_bound (f : ι → E) (w : ι → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hi : Fintype.card ι ≤ 2^(4*d)) {D : ℝ} (hD : 0 ≤ D) (hf : ∀ i, ‖f i‖ ≤ D) :
    ‖∑ i, w i • f i‖ ≤ (2:ℝ)^(4*d) * D := by
  calc
    _ ≤ ∑ _ : ι, D := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro i _
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw i)).trans (hf i)
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hD

variable [NeZero g] [NeZero r]

def Branch.finiteValue (B : Branch b c g r n) (D : Design (g*r)) (k l : ℕ) :
    Op (States k l g r) :=
  raw B.τ B.K B.left B.right
    (fun i o => D.moment (HaarPair.scaled k l (g*r) r B.dual B.which B.lo B.hi)
      (lettersOf i) (lettersOf o)) (auxKernel B.momentum B.adjoint B.array B.idle)

theorem Branch.error (B : Branch b c g r n) {D : Design (g*r)}
    (hD : D.Good (4*m) δ) (hδ : 0 ≤ δ) (hb : b ≤ 4*m)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) :
    ‖B.finiteValue D k l - B.value k l‖ ≤ mass (g*r) b c * δ := by
  unfold finiteValue value
  have he (i o : Labels b c g r) := D.error hD hb _
    (kernel_bound hk hl B.dual B.which B.lo B.hi) hδ (lettersOf i) (lettersOf o)
  apply (raw_error B.τ B.K B.left B.right B.left_ok B.right_ok _ _
    (auxKernel B.momentum B.adjoint B.array B.idle) he
    (auxiliary_bound _ _ _ _) (by positivity)).trans
  unfold mass
  exact le_of_eq (by ring)

omit [NormedSpace ℂ E] in
theorem two_terms {x y : E} {u v : ℝ} (hx : ‖x‖ ≤ u) (hy : ‖y-x‖ ≤ v) :
    ‖y‖ ≤ u + v := by
  rw [← sub_add_cancel y x,add_comm]
  exact (norm_add_le _ _).trans (add_le_add hx hy)

theorem initial_bound_of_mass (B : ι → Branch b c g r n) (w : ι → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hi : Fintype.card ι ≤ 2^(4*d))
    (hd : 0 < d) (hs : 4*m ≤ g*r) (hb : b ≤ 4*m)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {D : Design (g*r)} (hD : D.Good (4*m) δ) (hδ : 0 ≤ δ)
    (hsmall : (2:ℝ)^(4*d) * mass (g*r) b c * δ ≤ 1) :
    ‖∑ i, w i • (B i).finiteValue D k l‖ ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) := by
  have hh (i : ι) : ‖(B i).finiteValue D k l‖ ≤
      (g:ℝ)^(n+1)*r*cost b c + mass (g*r) b c*δ := by
    have h0 := (B i).bound (k:=k) (l:=l) hk hl (by omega)
    have h1 := (B i).error (k:=k) (l:=l) hD hδ (by omega) hk hl
    exact two_terms (E:=Op (States k l g r)) h0 h1
  apply (weighted_bound (E:=Op (States k l g r)) (D:=(g:ℝ)^(n+1)*r*cost b c + mass (g*r) b c*δ)
    (fun i => (B i).finiteValue D k l) w hw hi (by unfold cost mass; positivity) hh).trans
  let Y := ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u)
  have hg : (1:ℝ) ≤ g := by exact_mod_cast (NeZero.one_le : 1 ≤ g)
  have hy : 1 ≤ Y := by
    have hgr : (1:ℝ) ≤ ((g*r:ℕ):ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ g*r)
    have h16 : (1:ℝ) ≤ 16*d := by exact_mod_cast (show 1 ≤ 16*d by omega)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hgr
      (one_le_pow₀ h16)) (one_le_pow₀ hg)
  rw [mul_add]
  calc
    _ ≤ Y + Y := by
      apply add_le_add
      · calc
          _ = ((g*r:ℕ):ℝ) * ((2:ℝ)^(4*d)*cost b c) * (g:ℝ)^n := by
            rw [pow_succ,Nat.cast_mul]
            ring
          _ ≤ _ := by
            unfold Y
            have h1 := cost_budget hd hdeg
            have h2 := pow_le_pow_right₀ hg hn
            gcongr
      · rw [← mul_assoc]
        exact hsmall.trans hy
    _ = _ := by unfold Y; ring

theorem initial_bound (B : ι → Branch b c g r n) (w : ι → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hi : Fintype.card ι ≤ 2^(4*d))
    (hd : 0 < d) (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {D : Design (g*r)} (hD : D.Good (4*m) δ) (hδ : 0 ≤ δ)
    (hsmall : ((g*r:ℕ):ℝ)^(32*m) * δ ≤ 1) :
    ‖∑ i, w i • (B i).finiteValue D k l‖ ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) := by
  exact initial_bound_of_mass B w hw hi hd hs (by omega) hdeg hn hk hl hD hδ
    ((mul_le_mul_of_nonneg_right (mass_budget hm hs hdm hdeg) hδ).trans hsmall)

/-- The scalar form in the paper. At this stage the vacuum and data
expectations are fully evaluated, and the remaining data vector has norm one. -/
theorem initial_trace_of_mass (B : ι → Branch b c g r n) (w : ι → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hi : Fintype.card ι ≤ 2^(4*d))
    (hd : 0 < d) (hs : 4*m ≤ g*r) (hb : b ≤ 4*m)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {D : Design (g*r)} (hD : D.Good (4*m) δ) (hδ : 0 ≤ δ)
    (hsmall : (2:ℝ)^(4*d) * mass (g*r) b c * δ ≤ 1)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (inner ℂ ψ ((∑ i, w i • (B i).finiteValue D k l) ψ)).re ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) := by
  let M := ∑ i, w i • (B i).finiteValue D k l
  have h := initial_bound_of_mass B w hw hi hd hs hb hdeg hn hk hl hD hδ hsmall
  apply (Complex.re_le_norm _).trans
  apply (norm_inner_le_norm ψ (M ψ)).trans
  rw [hψ,one_mul]
  apply (M.le_opNorm ψ).trans
  rw [hψ,mul_one]
  exact h

theorem initial_trace (B : ι → Branch b c g r n) (w : ι → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hi : Fintype.card ι ≤ 2^(4*d))
    (hd : 0 < d) (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 32*a ≤ C)
    {D : Design (g*r)} (hD : D.Good (4*m) (Real.exp (-(C*m*L))))
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (inner ℂ ψ ((∑ i, w i • (B i).finiteValue D k l) ψ)).re ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) := by
  exact initial_trace_of_mass B w hw hi hd hs (by omega) hdeg hn hk hl hD (by positivity)
    ((mul_le_mul_of_nonneg_right (mass_budget hm hs hdm hdeg) (by positivity)).trans
      (exponential_budget (NeZero.pos _) hL hlog hc)) ψ hψ

/-- Empty product or a pure numerical contraction on the full 2s letters. -/
theorem empty_bound {s : ℕ} (A : Mat (2*s)) (ha : IsContraction A) :
    ∑ i, ∑ j, ‖A i j‖^2 ≤ 2*(s:ℝ) := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Fin (2*s), (1:ℝ) := by
      apply sum_le_sum
      intro j _
      have hh := ha (Pi.single j 1)
      have he : energy (Pi.single j (1:ℂ)) = 1 := by
        rw [energy,sum_eq_single_of_mem j (mem_univ _)]
        · simp
        · intro x _ hx; simp [hx]
      rw [he] at hh
      simpa [energy,mix,Pi.single_apply] using hh
    _ = _ := by simp

end FourierSchur.HaarLoops

end
end

-- Haar Seed
section

/-!
# Retaining the initial seed and the set indices in the trace sum
The direct sum of amplitudes carries square roots of probabilities. The
trace identity also applies to operators defined on a common invariant
domain, without boundedness hypotheses.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Classical

variable {b c n d u g r k l m : ℕ}
variable {H V I Z : Type*} [Fintype I] [Fintype Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [AddCommGroup V] [Module ℂ V]

/-- First identity of (H.1), on an invariant domain with arbitrary seed.
The coefficient vector ψ includes its coherent seed amplitude. -/
theorem trace_on_domain (embed : V →ₗ[ℂ] H) (P adj : Z → Matrix I I (Module.End ℂ V))
    (h : ∀ z i j x y, inner ℂ (embed x) (embed (adj z i j y)) =
      inner ℂ (embed (P z j i x)) (embed y)) (ψ : Z → V) :
    (∑ i, ∑ j, ∑ z, ‖embed (P z i j (ψ z))‖^2) =
      (∑ z, inner ℂ (embed (ψ z)) (embed (Matrix.trace (adj z * P z) (ψ z)))).re := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,LinearMap.sum_apply,
    Module.End.mul_apply,map_sum,inner_sum,h,Complex.re_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun i _ => norm_sq_eq_re_inner (𝕜:=ℂ) _

/-- Each nonlinear occurrence has two endpoints and two choices of set
at either endpoint. Incompatible assignments may be dropped. -/
abbrev Sets (b c : ℕ) := Ports b c → Fin 2 × Fin 2

theorem set_count (hd : b+c ≤ 2*d) : Fintype.card (Sets b c) ≤ 2^(4*d) := by
  have he : Fintype.card (Sets b c) = (2^2)^(b+c) := by
    simp [Sets,Ports]
  rw [he,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem subset_count (hd : b+c ≤ 2*d) (S : Finset (Sets b c)) :
    Fintype.card ↥S ≤ 2^(4*d) :=
  (Fintype.card_le_of_injective _ Subtype.val_injective).trans (set_count hd)

theorem seed_pair (T : Op H) (p : ℝ) (hp : 0 ≤ p) (ψ : H) :
    inner ℂ ((Real.sqrt p:ℂ) • ψ) (T ((Real.sqrt p:ℂ) • ψ)) =
      inner ℂ ψ ((p:ℂ) • T ψ) := by
  rw [map_smul,inner_smul_left,inner_smul_right,inner_smul_right,← mul_assoc]
  simp [← Complex.ofReal_mul,Real.mul_self_sqrt hp]

def Branch.seedValue (B : Branch b c g r n) (U : Group (g*r)) (k l : ℕ) :
    Op (States k l g r) :=
  raw B.τ B.K B.left B.right (fun i o => ordered (fun j =>
    conjugateBlock U (HaarPair.scaled k l (g*r) r B.dual B.which B.lo B.hi j)
      (lettersOf i j) (lettersOf o j))) (auxKernel B.momentum B.adjoint B.array B.idle)

theorem Branch.seed_sum (B : Branch b c g r n) (D : Design (g*r)) (k l : ℕ) :
    B.finiteValue D k l =
      ∑ z, (D.p z:ℂ) • B.seedValue (D.U z) k l := by
  unfold finiteValue seedValue raw Design.moment
  conv_rhs =>
    simp only [smul_sum]
    rw [sum_comm]
  apply sum_congr rfl
  intro o _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : valid B.K i o
  · simp only [if_pos h,smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _
  · simp [h]

def retained (D : Design (g*r)) (ψ : States k l g r) (z : Fin D.n) : States k l g r :=
  (Real.sqrt (D.p z) : ℂ) • ψ

theorem retained_unit (D : Design (g*r)) (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    energy (retained D ψ) = 1 := by
  unfold energy retained
  apply Eq.trans _ D.total
  apply sum_congr rfl
  intro z _
  rw [norm_smul,hψ,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (D.nonneg z)]

theorem Branch.seed_expectation (B : Branch b c g r n) (D : Design (g*r)) (ψ : States k l g r) :
    inner ℂ ψ (B.finiteValue D k l ψ) = ∑ z,
      inner ℂ (retained D ψ z) (B.seedValue (D.U z) k l (retained D ψ z)) := by
  rw [B.seed_sum]
  simp only [_root_.sum_apply,inner_sum,_root_.smul_apply]
  exact sum_congr rfl fun z _ => (seed_pair (H:=States k l g r) (B.seedValue (D.U z) k l) _ (D.nonneg z) ψ).symm

/-- Expanded initial trace for any collection of permitted set assignments.
Each branch uses the same coherent seed. -/
theorem retained_trace_of_mass [NeZero g] [NeZero r] (S : Finset (Sets b c)) (B : ↥S → Branch b c g r n)
    (hd : 0 < d) (hs : 4*m ≤ g*r) (hb : b ≤ 4*m)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {δ : ℝ} {D : Design (g*r)} (hD : D.Good (4*m) δ) (hδ : 0 ≤ δ)
    (hsmall : (2:ℝ)^(4*d) * mass (g*r) b c * δ ≤ 1)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (∑ z, inner ℂ (retained D ψ z)
      ((∑ i, (B i).seedValue (D.U z) k l) (retained D ψ z))).re ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) := by
  have h := initial_trace_of_mass B (fun _ => 1) (by simp) (subset_count hdeg S)
    hd hs hb hdeg hn hk hl hD hδ hsmall ψ hψ
  simp only [one_smul,_root_.sum_apply,inner_sum,Branch.seed_expectation] at h
  simp only [_root_.sum_apply,inner_sum]
  rw [sum_comm]
  exact h

theorem retained_trace [NeZero g] [NeZero r] (S : Finset (Sets b c)) (B : ↥S → Branch b c g r n)
    (hd : 0 < d) (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 32*a ≤ C)
    {D : Design (g*r)} (hD : D.Good (4*m) (Real.exp (-(C*m*L))))
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (∑ z, inner ℂ (retained D ψ z)
      ((∑ i, (B i).seedValue (D.U z) k l) (retained D ψ z))).re ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) := by
  have h := initial_trace B (fun _ => 1) (by simp) (subset_count hdeg S)
    hd hm hs hdm hdeg hn hk hl hL hlog hc hD ψ hψ
  simp only [one_smul,_root_.sum_apply,inner_sum,Branch.seed_expectation] at h
  simp only [_root_.sum_apply,inner_sum]
  rw [sum_comm]
  exact h

end FourierSchur.HaarLoops

end
end

-- Haar Closed
section

/-! # Expanded cyclic products with numerical transitions, H.1 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Matrix.Norms.L2Operator Classical

variable {b c g r n k l d m u : ℕ}

/-- Cyclic order of data and quadrature occurrences, prescribed pinches
and all intervening strings of numerical matrices. -/
structure Closed (b c g r n : ℕ) where
  τ : Equiv.Perm (Ports b c)
  K : Pins b c
  start : Ports b c
  path : List (Ports b c)
  chain : Diagram τ K start start n path
  full : ∀ i, i ∈ path
  transitions : Ports b c → List (Numerical g r)
  dual : Bool
  which : Fin b → Bool
  momentum : Fin c → Bool
  adjoint : Fin c → Bool
  array : Fin c → Bool
  idle : Fin c → Bool := fun _ => false

def blockOK (idle adj : Bool) (z : Fin 2 × Fin 2) : Prop :=
  if idle then z.1 = z.2 else z = if adj then (0,1) else (1,0)

namespace Closed

variable (P : Closed b c g r n)

/-- Matrix entry after multiplying all adjacent numerical factors. -/
def numerical (v : Ports b c) : Matrix (Alphabet g r) (Alphabet g r) ℂ :=
  ((P.transitions v).map Numerical.matrix).prod

def route (v : Ports b c) : Numerical g r := Numerical.collapse (P.transitions v)

/-- True is the (0,1) block of an adjoint. The direct (1,0) block is
the only nonzero block of a non-adjoint quadrature. -/
def allowed (z : Sets b c) : Prop :=
  ∀ j, blockOK (P.idle j) (P.adjoint j) (z (.inr j))

def linked (z : Sets b c) : Prop :=
  ∀ v, (P.route v).next (z v).2 = (z (P.τ v)).1

def choices : Finset (Sets b c) := univ.filter (fun z => P.allowed z ∧ P.linked z)

def branch (z : Sets b c) : Branch b c g r n where
  τ := P.τ
  K := P.K
  x := P.start
  path := P.path
  syntax_ok := P.chain
  covers := P.full
  left v := (P.route v).A (z v).2
  right v := (P.route v).B (z v).2
  left_ok v := (P.route v).ha _
  right_ok v := (P.route v).hb _
  dual := P.dual
  which := P.which
  lo i := (z (.inl i)).1
  hi i := (z (.inl i)).2
  momentum := P.momentum
  adjoint := P.adjoint
  array := P.array
  idle := P.idle

def numericalWeight (z : Sets b c) (i o : Labels b c g r) : ℂ :=
  ∏ v, P.numerical v ((z v).2, o.1 v, o.2 v)
    ((z (P.τ v)).1, i.1 (P.τ v), i.2 (P.τ v))

theorem linked_weight {z : Sets b c} (h : P.linked z) (i o : Labels b c g r) :
    P.numericalWeight z i o = edge (P.branch z).left P.τ o.1 i.1 *
      edge (P.branch z).right P.τ o.2 i.2 := by
  rw [edge,edge,← prod_mul_distrib]
  apply prod_congr rfl
  intro v _
  rw [numerical,← Numerical.collapse_matrix,Numerical.matrix,Matrix.of_apply]
  exact if_pos (h v)

theorem disconnected_weight {z : Sets b c} (h : ¬ P.linked z) (i o : Labels b c g r) :
    P.numericalWeight z i o = 0 := by
  obtain ⟨v,hv⟩ := not_forall.mp h
  apply prod_eq_zero (mem_univ v)
  rw [numerical,← Numerical.collapse_matrix,Numerical.matrix,Matrix.of_apply]
  exact if_neg hv

/-- The data part at one fixed assignment. Every entry uses the same unitary. -/
def dataProduct (U : Group (g*r)) (z : Sets b c) (k l : ℕ) (i o : Labels b c g r) :
    Op (States k l g r) :=
  ordered fun j => conjugateBlock U
    (HaarPair.scaled k l (g*r) r P.dual P.which
      (fun h => (z (.inl h)).1) (fun h => (z (.inl h)).2) j)
    (lettersOf i j) (lettersOf o j)

/-- Every index is summed, including set indices on numerical matrices.
Only the actual quadrature support and pinches impose equality tests here. -/
def expanded (U : Group (g*r)) (k l : ℕ) : Op (States k l g r) :=
  ∑ z : Sets b c, if P.allowed z then
    ∑ o, ∑ i, if valid P.K i o then
      (P.numericalWeight z i o * auxKernel P.momentum P.adjoint P.array P.idle i o) •
        P.dataProduct U z k l i o else 0
    else 0

theorem expanded_eq (U : Group (g*r)) (k l : ℕ) :
    P.expanded U k l = ∑ z : ↥P.choices, (P.branch z.val).seedValue U k l := by
  rw [sum_coe_sort P.choices (fun z => (P.branch z).seedValue U k l)]
  unfold expanded choices
  rw [sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases ha : P.allowed z
  · rw [if_pos ha]
    by_cases h : P.linked z
    · rw [if_pos ⟨ha,h⟩]
      simp_rw [P.linked_weight h]
      rfl
    · rw [if_neg (fun hh => h hh.2)]
      simp [P.disconnected_weight h]
  · rw [if_neg ha,if_neg (fun hh => ha hh.1)]

/-- (H.1) in the cyclic index expansion of the initial trace. The
Lemmas 7.3 and H.1 hypotheses are numerical except for the balanced design
test. The products and their pinch structure are recorded in P. -/
theorem estimate_of_mass [NeZero g] [NeZero r]
    (hd : 0 < d) (hs : 4*m ≤ g*r) (hb : b ≤ 4*m)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {δ : ℝ} {D : Design (g*r)} (hD : D.Good (4*m) δ) (hδ : 0 ≤ δ)
    (hsmall : (2:ℝ)^(4*d) * mass (g*r) b c * δ ≤ 1)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (∑ z, inner ℂ (retained D ψ z) (P.expanded (D.U z) k l (retained D ψ z))).re ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) := by
  simp_rw [P.expanded_eq]
  exact retained_trace_of_mass P.choices (fun z => P.branch z.val) hd hs hb hdeg hn
    hk hl hD hδ hsmall ψ hψ

theorem estimate [NeZero g] [NeZero r]
    (hd : 0 < d) (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 32*a ≤ C)
    {D : Design (g*r)} (hD : D.Good (4*m) (Real.exp (-(C*m*L))))
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (∑ z, inner ℂ (retained D ψ z) (P.expanded (D.U z) k l (retained D ψ z))).re ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) := by
  simp_rw [P.expanded_eq]
  exact retained_trace P.choices (fun z => P.branch z.val) hd hm hs hdm hdeg hn
    hk hl hL hlog hc hD ψ hψ

end Closed
end FourierSchur.HaarLoops

end
end

-- Haar Gram
section

/-! # Adjoint and vacuum compression on the algebraic word–oscillator domain -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped TensorProduct Matrix.Norms.L2Operator Classical

variable {g r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Domain (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (g r : ℕ) :=
  H ⊗[ℂ] (FockDomain.domain (Joint g r))

def initial (g r : ℕ) (ψ : H) : Domain H g r :=
  ψ ⊗ₜ[ℂ] FockDomain.ontoDomain _ (Fock.basis (ground g r))

def applyPair (A : Op H) (B : Fock.Op (Joint g r)) : Module.End ℂ (Domain H g r) :=
  TensorProduct.map A.toLinearMap (FockDomain.restrict B)

theorem adjoint_pair (A : Op H) (B : Fock.Op (Joint g r)) (x y : Domain H g r) :
    inner ℂ x (applyPair (star A) (star B) y) = inner ℂ (applyPair A B x) y := by
  induction x using TensorProduct.induction_on with
  | zero => simp [TensorProduct.inner_def]
  | add x x' h h' => simp_all only [TensorProduct.inner_def,map_add,LinearMap.add_apply]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp [TensorProduct.inner_def]
    | add y y' h h' => simp_all only [TensorProduct.inner_def,map_add]
    | tmul c d =>
      rw [applyPair,applyPair, TensorProduct.map_tmul,TensorProduct.map_tmul,
        TensorProduct.inner_tmul,TensorProduct.inner_tmul]
      exact congrArg₂ (· * ·) (ContinuousLinearMap.adjoint_inner_right A a c)
        (FockDomain.star_on_domain B b d).symm

theorem vacuum_pair (B : Fock.Op (Joint g r)) :
    extract (vacuum g r * B * vacuum g r) =
      Fock.pairing (Fock.basis (ground g r)) (Fock.act B (Fock.basis (ground g r))) := by
  have he : Fock.act (vacuum g r) (Fock.basis (ground g r)) = Fock.basis (ground g r) := by
    simp [vacuum,ground,Oscillator.vacuum_basis]
  have hs : star (vacuum g r) = vacuum g r := Fock.project_star _
  have hb (v : Fock.Vec (Joint g r)) : Fock.pairing (Fock.basis (ground g r)) v =
      v (ground g r) := by
    simp [Fock.pairing,Fock.basis]
  rw [extract,Fock.act_mul,he,Fock.act_mul,← hb,← hs,← Fock.adjoint_pairing,he]

omit [CompleteSpace H] in
theorem vacuum_compression (A : Op H) (B : Fock.Op (Joint g r)) (ψ : H) :
    inner ℂ (initial g r ψ) (applyPair A B (initial g r ψ)) =
      extract (vacuum g r * B * vacuum g r) * inner ℂ ψ (A ψ) := by
  rw [initial,applyPair,TensorProduct.map_tmul,TensorProduct.inner_tmul,vacuum_pair,mul_comm]
  refine congrArg₂ (· * ·) ?_ rfl
  change inner ℂ (FockDomain.inclusion _ (Fock.basis (ground g r))) ((FockDomain.restrict B _ : FockDomain.Hilbert (Joint g r))) = _
  rw [FockDomain.invariant,FockDomain.hilbert_pairing]

theorem vacuum_gram (A A' : Op H) (B B' : Fock.Op (Joint g r)) (ψ : H) :
    inner ℂ (applyPair A B (initial g r ψ)) (applyPair A' B' (initial g r ψ)) =
      extract (vacuum g r * (star B * B') * vacuum g r) * inner ℂ ψ ((star A * A') ψ) := by
  rw [← adjoint_pair,← vacuum_compression]
  simp only [initial,applyPair,TensorProduct.map_tmul,FockDomain.restrict,LinearEquiv.conj_apply,
    LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,Fock.act_mul]
  rfl

end FourierSchur.HaarLoops

end
end

-- Haar Join
section

/-! # Reindexing the doubled word of P†P -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Matrix.Norms.L2Operator Classical

variable {b c g r n : ℕ}

/-- Two copies of the occurrence list. The left copy is reversed. -/
def copies (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (n+n) :=
  (Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans finSumFinEquiv

def mirror (i : Fin n) := copies n (.inl i)

def direct (i : Fin n) := copies n (.inr i)

def stitch {α : Type*} (f h : Fin n → α) (i : Fin (n+n)) : α :=
  Sum.elim f h ((copies n).symm i)

theorem stitch_mirror {α : Type*} (f h : Fin n → α) (i : Fin n) :
    stitch f h (mirror i) = f i := by simp [stitch,mirror]

theorem stitch_direct {α : Type*} (f h : Fin n → α) (i : Fin n) :
    stitch f h (direct i) = h i := by simp [stitch,direct]

theorem both {p : Fin (n+n) → Prop} (h₁ : ∀ i : Fin n, p (mirror i))
    (h₂ : ∀ i : Fin n, p (direct i)) : ∀ i, p i := by
  intro i
  obtain ⟨x,rfl⟩ := (copies n).surjective i
  exact Sum.rec h₁ h₂ x

theorem reverse_star {E : Type*} [Monoid E] [StarMul E] (L : List E) :
    (L.reverse.map star).prod = star L.prod := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.prod_append,List.prod_cons,List.prod_nil,mul_one,ih,star_mul]

theorem ordered_gram {E : Type*} [Monoid E] [StarMul E] (f h : Fin n → E)
    (k : Fin (n+n) → E) (hm : ∀ i, k (mirror i) = star (f i))
    (hd : ∀ i, k (direct i) = h i) : ordered k = star (ordered f) * ordered h := by
  have hk : k = Fin.append (fun i => star (f i.rev)) h := by
    funext j
    refine both (p := fun j => k j = _) ?_ ?_ j
    · intro i
      rw [hm]
      change _ = Fin.append _ _ (Fin.castAdd n i.rev)
      rw [Fin.append_left,Fin.rev_rev]
    · intro i
      rw [hd]
      exact (Fin.append_right _ _ i).symm
  have he : List.ofFn (fun i : Fin n => star (f i.rev)) = (List.ofFn f).reverse.map star := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_ofFn,List.getElem_map,List.getElem_reverse,List.length_ofFn]
      exact congrArg star (congrArg f (Fin.ext (by simp [Fin.rev]; omega)))
  rw [hk,ordered,List.ofFn_fin_append,List.prod_append,he,reverse_star]
  rfl

def halves (b c : ℕ) : Ports b c ⊕ Ports b c ≃ Ports (b+b) (c+c) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr (copies b) (copies c))

def leftHalf (x : Ports b c) := halves b c (.inl x)

def rightHalf (x : Ports b c) := halves b c (.inr x)

def glue {α : Type*} (f h : Ports b c → α) (x : Ports (b+b) (c+c)) :=
  Sum.elim f h ((halves b c).symm x)

theorem glue_left {α : Type*} (f h : Ports b c → α) (x : Ports b c) :
    glue f h (leftHalf x) = f x := by simp [glue,leftHalf]

theorem glue_right {α : Type*} (f h : Ports b c → α) (x : Ports b c) :
    glue f h (rightHalf x) = h x := by simp [glue,rightHalf]

theorem cover_halves {p : Ports (b+b) (c+c) → Prop}
    (h₁ : ∀ x : Ports b c, p (leftHalf x)) (h₂ : ∀ x : Ports b c, p (rightHalf x)) :
    ∀ x, p x := by
  intro x
  obtain ⟨y,rfl⟩ := (halves b c).surjective x
  exact Sum.rec h₁ h₂ y

abbrev Assignment (b c g r : ℕ) :=
  (Ports b c → Alphabet g r) × (Ports b c → Alphabet g r)

namespace Assignment

def sets (u : Assignment b c g r) : Sets b c := fun x => ((u.1 x).1,(u.2 x).1)

def lab (f : Ports b c → Alphabet g r) : Labels b c g r :=
  (fun x => (f x).2.1, fun x => (f x).2.2)

def split (b c g r : ℕ) : Assignment b c g r ≃ Sets b c × Labels b c g r × Labels b c g r where
  toFun u := (sets u,lab u.2,lab u.1)
  invFun v := (fun x => ((v.1 x).1,v.2.2.1 x,v.2.2.2 x),
    fun x => ((v.1 x).2,v.2.1.1 x,v.2.1.2 x))
  left_inv _ := rfl
  right_inv _ := rfl

def blend (u v : Assignment b c g r) : Assignment (b+b) (c+c) g r :=
  (glue u.2 v.1,glue u.1 v.2)

def double (b c g r : ℕ) :
    Assignment b c g r × Assignment b c g r ≃ Assignment (b+b) (c+c) g r where
  toFun uv := blend uv.1 uv.2
  invFun w := ((w.2 ∘ leftHalf,w.1 ∘ leftHalf),(w.1 ∘ rightHalf,w.2 ∘ rightHalf))
  left_inv uv := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> funext x <;>
      simp only [Function.comp_apply,blend,glue_left,glue_right]
  right_inv w := by
    refine Prod.ext ?_ ?_ <;> funext x <;> revert x <;>
      apply cover_halves <;> intro x <;> simp only [blend,glue_left,glue_right,Function.comp_apply]

end Assignment
end FourierSchur.HaarLoops

end
end

-- Haar Domain Pulse
section

/-! # The algebraic Heisenberg derivative on the word–oscillator domain -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse
open Collective HaarQuadrature HaarLoops HaarTrace Finset
open scoped TensorProduct Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {g r : ℕ}

def fockMap (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (g r : ℕ) :
    Fock.Op (Joint g r) →ₐ[ℂ] Module.End ℂ (Domain H g r) :=
  (Module.End.lTensorAlgHom ℂ (FockDomain.domain (Joint g r)) H).comp
    (((FockDomain.ontoDomain _).conjAlgEquiv ℂ).toAlgHom.comp (Fock.operators _).val)

def restrictMap (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Op H →ₐ[ℂ] Module.End ℂ H where
  toFun := ContinuousLinearMap.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def dataMap (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (g r : ℕ) :
    Op H →ₐ[ℂ] Module.End ℂ (Domain H g r) :=
  (Module.End.rTensorAlgHom ℂ H (FockDomain.domain (Joint g r))).comp (restrictMap H)

theorem product_map (A : Op H) (B : Fock.Op (Joint g r)) :
    dataMap H g r A * fockMap H g r B = applyPair A B ∧
    fockMap H g r B * dataMap H g r A = applyPair A B := by
  constructor <;> apply TensorProduct.ext' <;> intro x y
  · change TensorProduct.map A.toLinearMap LinearMap.id
      (TensorProduct.map LinearMap.id (FockDomain.restrict B) (x ⊗ₜ[ℂ] y)) = _
    rw [applyPair,TensorProduct.map_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul]
    rfl
  · change TensorProduct.map LinearMap.id (FockDomain.restrict B)
      (TensorProduct.map A.toLinearMap LinearMap.id (x ⊗ₜ[ℂ] y)) = _
    rw [applyPair,TensorProduct.map_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul]
    rfl

theorem independent_map (A : Op H) (B : Fock.Op (Joint g r)) :
    Commute (dataMap H g r A) (fockMap H g r B) :=
  (product_map A B).1.trans (product_map A B).2.symm

variable {I : Type*} [DecidableEq I] [Fintype I]

def units (g r : ℕ) (A : I → I → Op H) (i j : I) := dataMap H g r (A i j)

omit [Fintype I] in
theorem units_law (g r : ℕ) {A : I → I → Op H} (h : UnitsLaw A) :
    UnitsLaw (units g r A) := by
  intro i j k l
  have he := congrArg (dataMap H g r) (h i j k l)
  simpa only [units,bracket,map_sub,map_mul,map_zero,apply_ite (dataMap H g r)] using he

omit [Fintype I] in
theorem field_independent (A : I → I → Op H) (q : Bool)
    (a : Mode g r → ℂ) (src dst : Mode g r → I) :
    Independent (units g r A) (field r q a src dst (fockMap H g r)) := by
  intro i j x y
  apply Commute.sum_right
  intro m _
  apply Commute.add_right
  · split
    · exact (independent_map _ _).smul_right _
    · exact Commute.zero_right _
  · split
    · exact (independent_map _ _).smul_right _
    · exact Commute.zero_right _

theorem entry_response (A : I → I → Op H) (q t : Bool)
    (a : Mode g r → ℂ) (src dst : Mode g r → I) (m : Mode g r) :
    Complex.I • bracket (J (units g r A) (field r q a src dst (fockMap H g r)))
      (fockMap H g r (entry r t false m)) =
      (if q = t then 0 else if q then star (a m) else -star (a m)) •
        T r (units g r A) (src m) (dst m) := by
  exact field_deriv _ _ _ _ _ _ _ _ _ (fun _ _ => independent_map _ _)

theorem data_response {A : I → I → Op H} (h : UnitsLaw A) (q : Bool)
    (a : Mode g r → ℂ) (src dst : Mode g r → I) (i j : I) :
    let Z := field r q a src dst (fockMap H g r)
    let B := units g r A
    bracket (J B Z) (T r B i j) = compose (T r B) Z i j - compose Z (T r B) i j :=
  data (units_law _ _ h) (field_independent A q a src dst) _ i j

end FourierSchur.HaarPulse

end
end

-- Haar Packets
section

/-! # Finite sums of tensor monomials and the Gram expansion of the trace -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped TensorProduct Matrix.Norms.L2Operator Classical ComplexConjugate

variable {g r : ℕ} {I W Z H V : Type*} [Fintype W] [Fintype I] [Fintype Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

structure Term (I V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  row : I
  col : I
  coeff : ℂ
  op : Module.End ℂ V
  back : Module.End ℂ V
  law : ∀ x y, inner ℂ x (back y) = inner ℂ (op x) y

namespace Term

def matrix (f : W → Term I V) : Matrix I I (Module.End ℂ V) :=
  Matrix.of fun i j => ∑ w, if (f w).row = i ∧ (f w).col = j then
    (f w).coeff • (f w).op else 0

def dagger (f : W → Term I V) : Matrix I I (Module.End ℂ V) :=
  Matrix.of fun i j => ∑ w, if (f w).row = j ∧ (f w).col = i then
    star (f w).coeff • (f w).back else 0

omit [Fintype I] in
theorem adjoint (f : W → Term I V) (i j : I) (x y : V) :
    inner ℂ x (dagger f i j y) = inner ℂ (matrix f j i x) y := by
  simp only [dagger,matrix,Matrix.of_apply,LinearMap.sum_apply,inner_sum,sum_inner]
  apply sum_congr rfl
  intro w _
  split <;> simp [inner_smul_left,inner_smul_right,law]

theorem norm_trace (f : Z → W → Term I V) (ψ : Z → V) :
    (∑ i, ∑ j, ∑ z, ‖matrix (f z) i j (ψ z)‖ ^ 2) =
      (∑ z, inner ℂ (ψ z) (Matrix.trace (dagger (f z) * matrix (f z)) (ψ z))).re := by
  exact trace_on_domain (H:=V) (V:=V) LinearMap.id (fun z => matrix (f z)) (fun z => dagger (f z))
    (fun z => adjoint (f z)) ψ

def gram (u v : Term I V) (ψ : V) : ℂ :=
  if u.row = v.row ∧ u.col = v.col then
    star u.coeff * v.coeff * inner ℂ (u.op ψ) (v.op ψ)
  else 0

theorem collect (u v : Term I V) (ψ : V) :
    (∑ i, ∑ j, inner ℂ
      ((if u.row = j ∧ u.col = i then u.coeff • u.op else 0) ψ)
      ((if v.row = j ∧ v.col = i then v.coeff • v.op else 0) ψ)) =
      gram u v ψ := by
  rw [sum_eq_single_of_mem u.col (mem_univ _)]
  · rw [sum_eq_single_of_mem u.row (mem_univ _)]
    · rw [if_pos ⟨rfl,rfl⟩,gram]
      by_cases h : u.row = v.row ∧ u.col = v.col
      · rw [if_pos ⟨h.1.symm,h.2.symm⟩,if_pos h]
        simp only [LinearMap.smul_apply,inner_smul_left,inner_smul_right,mul_assoc]
        exact mul_left_comm _ _ _
      · rw [if_neg (fun hv => h ⟨hv.1.symm,hv.2.symm⟩),if_neg h]
        simp
    · intro j _ hj
      simp [Ne.symm hj]
  · intro i _ hi
    simp [Ne.symm hi]

theorem trace_eq (f : W → Term I V) (ψ : V) :
    inner ℂ ψ (Matrix.trace (dagger f * matrix f) ψ) = ∑ u, ∑ v, gram (f u) (f v) ψ := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,LinearMap.sum_apply,
    Module.End.mul_apply,inner_sum,adjoint]
  simp only [matrix,Matrix.of_apply,LinearMap.sum_apply,sum_inner,inner_sum]
  conv_rhs => rw [sum_comm]
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => collect (f v) (f u) ψ

end Term

structure Packet (I H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (g r : ℕ) where
  row : I
  col : I
  coeff : ℂ
  data : Op H
  aux : Fock.Op (Joint g r)

namespace Packet

def term (u : Packet I H g r) : Term I (Domain H g r) where
  row := u.row
  col := u.col
  coeff := u.coeff
  op := applyPair u.data u.aux
  back := applyPair (star u.data) (star u.aux)
  law := adjoint_pair u.data u.aux

def gram (u v : Packet I H g r) : Op H :=
  if u.row = v.row ∧ u.col = v.col then
    (star u.coeff * v.coeff * extract (vacuum g r * (star u.aux * v.aux) * vacuum g r)) •
      (star u.data * v.data)
  else 0

omit [Fintype I] in
theorem gram_eq (u v : Packet I H g r) (ψ : H) :
    Term.gram u.term v.term (initial g r ψ) = inner ℂ ψ (gram u v ψ) := by
  simp only [Term.gram,term,gram]
  by_cases h : u.row = v.row ∧ u.col = v.col
  · simp only [if_pos h]
    rw [vacuum_gram,_root_.smul_apply,inner_smul_right,mul_assoc (star u.coeff * v.coeff)]
    exact if_pos h
  · simp [h]

theorem trace_eq (f : W → Packet I H g r) (ψ : H) :
    inner ℂ (initial g r ψ) (Matrix.trace (Term.dagger (term ∘ f) * Term.matrix (term ∘ f))
      (initial g r ψ)) = inner ℂ ψ ((∑ u, ∑ v, gram (f u) (f v)) ψ) := by
  refine (Term.trace_eq (term ∘ f) (initial g r ψ)).trans ?_
  simp only [Function.comp_apply,gram_eq,_root_.sum_apply,inner_sum]

end Packet
end FourierSchur.HaarLoops

end
end

-- Haar Crude
section

/-! # Initial unaveraged quadrature-string estimate for Appendix H.3 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open HaarTrace HaarQuadrature Finset
open scoped Classical
variable {g r b : ℕ}

theorem raw_vacuum (hr : 0 < r) (q t : Fin b → Bool) (m : Fin b → Mode g r) :
    ‖extract (vacuum g r * ordered r q t m * vacuum g r)‖ ≤ b.factorial := by
  obtain ⟨n,hn,ν,w,_,hw,he⟩ := vacuum_moment (X:=Unit) (M:=Mode g r)
    (fun _ => True) hr q t
  rw [show vacuum g r * ordered r q t m * vacuum g r =
    (∑ a, if ∀ i, m i = m (ν a i) ∧ t i ≠ t (ν a i) then w a else 0) • vacuum g r
    from he m,extract_vacuum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin n, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      split
      · exact (le_mul_of_one_le_right (norm_nonneg _)
          (one_le_pow₀ (by exact_mod_cast hr : 1 ≤ (r:ℝ)))).trans (hw i)
      · simp
    _ ≤ _ := by simpa using (show (n:ℝ) ≤ b.factorial by exact_mod_cast hn)

theorem raw_gram (hr : 0 < r) (q t : Fin b → Bool) (m : Fin b → Mode g r) :
    ‖extract (vacuum g r * (star (ordered r q t m) * ordered r q t m) * vacuum g r)‖ ≤
      (b+b).factorial := by
  have he : ordered (X:=Unit) r (stitch q q) (stitch (fun i => !(t i)) t) (stitch m m) =
      star (ordered r q t m) * ordered r q t m := by
    apply ordered_gram
    · intro i
      simp only [stitch_mirror]
      cases t i <;> simp [actual]
    · intro i
      simp only [stitch_direct]
  rw [← he]
  exact raw_vacuum hr _ _ _

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem norm_square_component (y : H) : ‖y‖ ^ 2 = (inner ℂ y y).re :=
  norm_sq_eq_re_inner (𝕜:=ℂ) y

theorem crude_initial (hr : 0 < r) (q t : Fin b → Bool) (m : Fin b → Mode g r) (ψ : H) :
    ‖applyPair (1 : Op H) (ordered r q t m) (initial g r ψ)‖ ≤
      ((b:ℝ)+b)^b * ‖ψ‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  let y := applyPair (1 : Op H) (ordered r q t m) (initial g r ψ)
  have he : ‖y‖^2 = (inner ℂ y y).re := norm_square_component y
  refine he.le.trans (Complex.re_le_norm _ |>.trans ?_)
  unfold y
  rw [vacuum_gram,star_one,one_mul,one_apply_eq_self,norm_mul,inner_self_eq_norm_sq_to_K,
    norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),
    mul_pow]
  have hh : ((b+b).factorial:ℝ) ≤ (((b:ℝ)+b)^b) ^ (2:ℕ) := by
    rw [← pow_mul,mul_two]
    exact_mod_cast Nat.factorial_le_pow (b+b)
  exact mul_le_mul_of_nonneg_right ((raw_gram hr q t m).trans hh) (by positivity)

end FourierSchur.HaarLoops

end
end

-- Haar Path
section

/-! # Open products, pinch intervals, and the doubled trace cycle -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open scoped Classical
variable {b c g r n : ℕ}

structure Schedule (b c : ℕ) where
  τ : Equiv.Perm (Ports b c)
  first : Ports b c
  K : Pins b c

namespace Schedule
variable (S : Schedule b c)

def last := S.τ.symm S.first

def cycle : Equiv.Perm (Ports (b+b) (c+c)) :=
  (halves b c).symm.trans ((Equiv.swap (.inl S.first) (.inr S.last)).trans
    ((Equiv.sumCongr S.τ.symm S.τ).trans (halves b c)))

theorem turn_left : S.cycle (leftHalf S.first) = rightHalf S.first := by
  simp [cycle,leftHalf,rightHalf,last]

theorem turn_right : S.cycle (rightHalf S.last) = leftHalf S.last := by
  simp only [cycle,leftHalf,rightHalf,Equiv.trans_apply,Equiv.symm_apply_apply,
    Equiv.swap_apply_right,Equiv.sumCongr_apply,Sum.map_inl]
  rfl

theorem next_left {x : Ports b c} (hx : x ≠ S.first) :
    S.cycle (leftHalf x) = leftHalf (S.τ.symm x) := by
  simp [cycle,leftHalf,Equiv.swap_apply_of_ne_of_ne,hx]

theorem next_right {x : Ports b c} (hx : x ≠ S.last) :
    S.cycle (rightHalf x) = rightHalf (S.τ x) := by
  simp [cycle,rightHalf,Equiv.swap_apply_of_ne_of_ne,hx]

theorem prev_left {x : Ports b c} (hx : x ≠ S.last) :
    S.cycle (leftHalf (S.τ x)) = leftHalf x := by
  rw [S.next_left (fun h => hx (S.τ.eq_symm_apply.mpr h)),Equiv.symm_apply_apply]

def pins : Pins (b+b) (c+c) :=
  S.K.map (fun t => (leftHalf t.2,leftHalf t.1)) ++
  S.K.map (fun t => (rightHalf t.1,rightHalf t.2))

/-- The endpoints of each subproduct are inclusive. The list records
both occurrence types, and the integer counts unpinched data factors. -/
inductive Read : Ports b c → Ports b c → ℕ → List (Ports b c) → Prop where
  | data (i : Fin b) : Read (.inl i) (.inl i) 1 [.inl i]
  | auxiliary (i : Fin c) : Read (.inr i) (.inr i) 0 [.inr i]
  | product {i j k} {a d : ℕ} {P Q} :
      Read i j a P → j ≠ S.last → Read (S.τ j) k d Q → Read i k (a+d) (P++Q)
  | pinch {i j} {a : ℕ} {P} :
      Read i j a P → a ≤ 1 → (i,j) ∈ S.K → Read i j 0 P

theorem diagrams {x y : Ports b c} {P} (h : S.Read x y n P) :
    Diagram S.cycle S.pins (leftHalf y) (S.cycle (leftHalf x)) n (P.reverse.map leftHalf) ∧
    Diagram S.cycle S.pins (rightHalf x) (S.cycle (rightHalf y)) n (P.map rightHalf) := by
  induction h with
  | data i => exact ⟨.data (mirror i),.data (direct i)⟩
  | auxiliary i => exact ⟨.auxiliary (mirror i),.auxiliary (direct i)⟩
  | @product i j k a d P Q _ hj _ hp hq =>
    simp only [List.reverse_append,List.map_append]
    rw [S.next_right hj] at hp
    rw [S.prev_left hj] at hq
    exact ⟨by rw [Nat.add_comm a d]; exact .product hq.1 hp.1,.product hp.2 hq.2⟩
  | pinch _ hn hk hp =>
    refine ⟨.pinch hp.1 hn ?_,.pinch hp.2 hn ?_⟩
    · rw [Equiv.symm_apply_apply]
      exact List.mem_append.mpr (.inl (List.mem_map_of_mem hk))
    · rw [Equiv.symm_apply_apply]
      exact List.mem_append.mpr (.inr (List.mem_map_of_mem hk))

theorem doubled {P} (h : S.Read S.first S.last n P) :
    Diagram S.cycle S.pins (leftHalf S.last) (leftHalf S.last) (n+n)
      (P.reverse.map leftHalf ++ P.map rightHalf) := by
  obtain ⟨hl,hr⟩ := S.diagrams h
  rw [S.turn_left] at hl
  rw [S.turn_right] at hr
  exact .product hl hr

theorem covers {P : List (Ports b c)} (hp : ∀ x, x ∈ P) :
    ∀ x, x ∈ (P.reverse.map leftHalf ++ P.map rightHalf) := by
  apply cover_halves
  · exact fun x => List.mem_append.mpr (.inl (List.mem_map_of_mem (List.mem_reverse.mpr (hp x))))
  · exact fun x => List.mem_append.mpr (.inr (List.mem_map_of_mem (hp x)))

end Schedule

/-- Numerical strings are collapsed at the internal edges. Pinches in
this syntax enclose both of their endpoint occurrences. -/
structure OpenProduct (b c g r n : ℕ) where
  plan : Schedule b c
  path : List (Ports b c)
  chain : plan.Read plan.first plan.last n path
  full : ∀ x, x ∈ path
  N : Ports b c → Numerical g r
  dual : Bool
  which : Fin b → Bool
  momentum : Fin c → Bool
  adjoint : Fin c → Bool
  array : Fin c → Bool
  idle : Fin c → Bool := fun _ => false

namespace OpenProduct
variable (P : OpenProduct b c g r n)

def back (x : Ports b c) : Numerical g r :=
  if x = P.plan.first then Numerical.unit g r else (P.N (P.plan.τ.symm x)).dagger

def forward (x : Ports b c) : Numerical g r :=
  if x = P.plan.last then Numerical.unit g r else P.N x

def closed : Closed (b+b) (c+c) g r (n+n) where
  τ := P.plan.cycle
  K := P.plan.pins
  start := leftHalf P.plan.last
  path := P.path.reverse.map leftHalf ++ P.path.map rightHalf
  chain := P.plan.doubled P.chain
  full := Schedule.covers P.full
  transitions x := [glue P.back P.forward x]
  dual := P.dual
  which := stitch P.which P.which
  momentum := stitch P.momentum P.momentum
  adjoint := stitch (fun j => !(P.adjoint j)) P.adjoint
  array := stitch P.array P.array
  idle := stitch P.idle P.idle

end OpenProduct
end FourierSchur.HaarLoops

end
end

-- Haar Generator
section

/-! # The generator (7.4), with the concrete seed Hilbert domain used in H.1 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse
open Haar HaarLoops Collective HaarTrace
open scoped Classical

variable {g r : ℕ}

abbrev Letter (g r : ℕ) := Fin (2*(g*r))

def src (m : Mode g r) : Letter g r :=
  finProdFinEquiv ((1:Fin 2),finProdFinEquiv (m.2.1,m.2.2.1))

def dst (m : Mode g r) : Letter g r :=
  finProdFinEquiv ((0:Fin 2),finProdFinEquiv (m.2.1,m.2.2.2))

def select (b : Bool) (a : ℂ) (m : Mode g r) := if m.1 = b then a else 0

def collective (k l g r : ℕ) (dual which : Bool) : Letter g r → Letter g r → Op (States k l g r) :=
  oriented (which && dual) (HaarPair.ops k l (2*(g*r)) (g*r) which)

theorem collective_law (k l g r : ℕ) (dual which : Bool) :
    UnitsLaw (collective k l g r dual which) := by
  exact oriented_law (HaarPair.sectors k l (2*(g*r)) (g*r) which).law _

structure Pulse (g r : ℕ) where
  dual : Bool
  which : Bool
  array : Bool
  momentum : Bool
  phase : ℂ
  change : Haar.Group (2*(g*r))

namespace Pulse
set_option maxHeartbeats 800000
variable (p : Pulse g r) (k l : ℕ)

abbrev D (k l g r : ℕ) := Domain (States k l g r) g r

def Z : Letter g r → Letter g r → Module.End ℂ (D k l g r) :=
  field r p.momentum (select p.array p.phase) src dst (fockMap (States k l g r) g r)

def inBasis := moved p.change (collective k l g r p.dual p.which)

def H : Module.End ℂ (D k l g r) :=
  J (units g r (collective k l g r p.dual p.which)) (pullback p.change (p.Z k l))

def T' := T r (units g r (p.inBasis k l))

theorem moving : p.H k l = J (units g r (p.inBasis k l)) (p.Z k l) :=
  (moving_generator p.change (collective k l g r p.dual p.which)
    (dataMap (States k l g r) g r) (p.Z k l)).symm

/-- The data derivative in (H.3), before multiplication by i. -/
theorem data_deriv (i j : Letter g r) :
    bracket (p.H k l) (p.T' k l i j) =
      compose (p.T' k l) (p.Z k l) i j - compose (p.Z k l) (p.T' k l) i j := by
  rw [moving]
  exact data_response (moved_law p.change (collective_law k l g r p.dual p.which))
    p.momentum (select p.array p.phase) src dst i j

def X (k l : ℕ) (t : Bool) (m : Mode g r) : Module.End ℂ (D k l g r) :=
  fockMap (States k l g r) g r (HaarQuadrature.entry r t false m)

/-- An unchanged quadrature has zero derivative. The conjugate one
is replaced by the (1,0) entry of the group compression of the data. -/
theorem field_derivative (t : Bool) (m : Mode g r) :
    Complex.I • bracket (p.H k l) (X k l t m) =
      (if p.momentum = t then 0 else if p.momentum then star (select p.array p.phase m)
        else -star (select p.array p.phase m)) • p.T' k l (src m) (dst m) := by
  rw [moving]
  exact entry_response (p.inBasis k l) p.momentum t (select p.array p.phase) src dst m

theorem fixed_coordinate (m : Mode g r) :
    Complex.I • bracket (p.H k l) (X k l p.momentum m) = 0 := by
  rw [p.field_derivative,if_pos rfl,zero_smul]

theorem other_array (t : Bool) (m : Mode g r) (h : m.1 ≠ p.array) :
    Complex.I • bracket (p.H k l) (X k l t m) = 0 := by
  simp [p.field_derivative,select,h]

end Pulse
end FourierSchur.HaarPulse

end
end

-- Haar Crude Sequence
section

/-! # Iterating the crude quadrature-string estimate over finitely many pulses -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse
open HaarLoops HaarQuadrature HaarTrace

variable {I E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {N h g r : ℕ}

/-- The coordinates include both arrays, both quadrature choices and
both orientations. -/
abbrev Coordinate (g r : ℕ) := Bool × Bool × Mode g r

def string (ψ : H) (d : ℕ) (a : Fin d → Coordinate g r) : Domain H g r :=
  applyPair (1 : Op H)
    (ordered r (fun i => (a i).1) (fun i => (a i).2.1) (fun i => (a i).2.2))
    (initial g r ψ)

omit [NormedSpace ℝ E] in
theorem string_initial (hr : 0 < r) (ψ : H) (hψ : ‖ψ‖ = 1)
    {ι : Domain H g r → E} (hi : ∀ x, ‖ι x‖ = ‖x‖) :
    Crude N (2*N) (fun d a => ι (string ψ d a)) := by
  intro d hd a
  rw [hi]
  refine (crude_initial hr (fun i => (a i).1) (fun i => (a i).2.1)
    (fun i => (a i).2.2) ψ).trans ?_
  rw [hψ,mul_one]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show d+d ≤ 2*N by omega)) _

theorem crude_sequence {B T R : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (state : ℕ → ∀ d, (Fin d → I) → E) (path : ℕ → ∀ d, (Fin d → I) → ℝ → E)
    (duration : ℕ → ℝ) (ht : ∀ i < h, duration i ∈ Set.Icc 0 T)
    (hinit : Crude N R (state 0))
    (hstart : ∀ i < h, ∀ d a, ‖path i d a 0‖ = ‖state i d a‖)
    (hend : ∀ i < h, ∀ d a, ‖path i d a (duration i)‖ = ‖state (i+1) d a‖)
    (hzero : ∀ i < h, ∀ a t, t ∈ Set.Icc 0 (duration i) → ‖path i 0 a t‖ ≤ 1)
    (hder : ∀ i < h, Derivative N B (duration i) (path i)) :
    Crude N (R + h * (N*B*T)) (state h) := by
  induction h with
  | zero => simpa using hinit
  | succ h ih =>
    have hl : h < h+1 := Nat.lt_succ_self _
    have he := ih (fun i hi => ht i (hi.trans hl)) (fun i hi => hstart i (hi.trans hl))
      (fun i hi => hend i (hi.trans hl)) (fun i hi => hzero i (hi.trans hl))
      (fun i hi => hder i (hi.trans hl))
    have h0 : Crude N (R + h * (N*B*T)) (fun d a => path h d a 0) := by
      intro d hd a
      rw [hstart h hl]
      exact he d hd a
    have hx := crude_step hB (ht h hl).1 (by positivity : 0 ≤ R + h * (N*B*T))
      (path h) (hder h hl) h0 (hzero h hl) _ (Set.right_mem_Icc.mpr (ht h hl).1)
    intro d hd a
    rw [← hend h hl]
    apply (hx d hd a).trans
    apply pow_le_pow_left₀
    · exact add_nonneg (by positivity) (mul_nonneg (by positivity) (ht h hl).1)
    · push_cast
      linarith [mul_le_mul_of_nonneg_left (ht h hl).2 (by positivity : 0 ≤ (N:ℝ)*B)]

end FourierSchur.HaarPulse

end
end

-- Haar Path Data
section

/-! # Reversal of the ordered data and oscillator products -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Assignment
open scoped Matrix.Norms.L2Operator Matrix Classical

variable {b c g r n : ℕ}

theorem space_complete (k l d w : ℕ) : CompleteSpace (HaarPair.Space k l d w) :=
  FiniteDimensional.complete ℂ _

attribute [local instance 9000] space_complete

def block (k l s : ℕ) (r : ℝ) (dual which : Bool) (a d : Fin 2) :
    Matrix (Fin s) (Fin s) (Op (HaarPair.Space k l (2*s) s)) :=
  Matrix.of fun i j => (r:ℂ)⁻¹ • letters finProdFinEquiv.toEmbedding
    (fun z => z && dual) (HaarPair.ops k l (2*s) s) which a d i j

theorem star_minus {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Op H) : star (-A) = -star A := star_neg A

theorem block_star (k l s : ℕ) (r : ℝ) (dual which : Bool) (a d : Fin 2) :
    (block k l s r dual which a d)ᴴ = block k l s r dual which d a := by
  apply Matrix.ext
  intro i j
  have ha := (HaarPair.sectors k l (2*s) s which).adjoint
  cases h : (which && dual) <;>
    simp [block,letters,oriented,Collective.dual,h,ha,star_smul]
  rw [star_minus,star_smul,ha]
  simp

def letter (k l : ℕ) (U : Group (g*r)) (dual which : Bool) (x y : Alphabet g r) :
    Op (States k l g r) :=
  rotated U (block k l (g*r) r dual which x.1 y.1)
    (finProdFinEquiv x.2) (finProdFinEquiv y.2)

theorem letter_star (k l : ℕ) (U : Group (g*r)) (dual which : Bool) (x y : Alphabet g r) :
    letter k l U dual which y x = star (letter k l U dual which x y) := by
  unfold letter
  rw [← Matrix.conjTranspose_apply,rotate_star,block_star]

def oscillator (q t a : Bool) (x y : Alphabet g r) : Fock.Op (Joint g r) :=
  HaarQuadrature.entry r q t (HaarQuadrature.mode a t y.2.1 x.2.2 y.2.2)

theorem oscillator_star (q t a : Bool) (x y : Alphabet g r) (h : x.2.1 = y.2.1) :
    oscillator q (!t) a y x = star (oscillator q t a x y) := by
  cases t <;> simp [oscillator,HaarQuadrature.actual,HaarQuadrature.mode,h]

def oscillatorOrId (q t a idle : Bool) (x y : Alphabet g r) : Fock.Op (Joint g r) :=
  if idle then if x.2.2 = y.2.2 then 1 else 0 else oscillator q t a x y

theorem oscillatorOrId_star (q t a idle : Bool) (x y : Alphabet g r) (h : x.2.1 = y.2.1) :
    oscillatorOrId q (!t) a idle y x = star (oscillatorOrId q t a idle x y) := by
  cases idle
  · exact oscillator_star _ _ _ _ _ h
  · by_cases he : x.2.2 = y.2.2
    · simp [oscillatorOrId,he]
    · simp [oscillatorOrId,he,Ne.symm he]

theorem left_data (j : Fin b) :
    (Sum.inl (mirror j) : Ports (b+b) (c+c)) = leftHalf (b:=b) (c:=c) (.inl j) := by rfl

theorem right_data (j : Fin b) :
    (Sum.inl (direct j) : Ports (b+b) (c+c)) = rightHalf (b:=b) (c:=c) (.inl j) := by rfl

theorem left_aux (j : Fin c) :
    (Sum.inr (mirror j) : Ports (b+b) (c+c)) = leftHalf (b:=b) (c:=c) (.inr j) := by rfl

theorem right_aux (j : Fin c) :
    (Sum.inr (direct j) : Ports (b+b) (c+c)) = rightHalf (b:=b) (c:=c) (.inr j) := by rfl

namespace OpenProduct
variable (P : OpenProduct b c g r n) (u v : Assignment b c g r)

def data (k l : ℕ) (U : Group (g*r)) :=
  ordered fun j => letter k l U P.dual (P.which j) (u.1 (.inl j)) (u.2 (.inl j))

def aux := ordered fun j =>
  oscillatorOrId (P.momentum j) (P.adjoint j) (P.array j) (P.idle j) (u.1 (.inr j)) (u.2 (.inr j))

def localOK : Prop := ∀ j, (u.1 (.inr j)).2.1 = (u.2 (.inr j)).2.1

theorem closed_data (k l : ℕ) (U : Group (g*r)) :
    P.closed.dataProduct U (sets (blend u v)) k l (lab (blend u v).1) (lab (blend u v).2) =
      star (P.data u k l U) * P.data v k l U := by
  change ordered (fun j => letter k l U P.dual (P.closed.which j)
      ((blend u v).1 (.inl j)) ((blend u v).2 (.inl j))) = _
  unfold data
  refine ordered_gram (E:=Op (States k l g r)) (n:=b)
    (fun j => letter k l U P.dual (P.which j) (u.1 (.inl j)) (u.2 (.inl j)))
    (fun j => letter k l U P.dual (P.which j) (v.1 (.inl j)) (v.2 (.inl j)))
    (fun j => letter k l U P.dual (P.closed.which j)
      ((blend u v).1 (.inl j)) ((blend u v).2 (.inl j))) ?_ ?_
  · intro i
    simp only [closed,blend,stitch_mirror,left_data,glue_left]
    exact letter_star _ _ _ _ _ _ _
  · intro i
    simp only [closed,blend,stitch_direct,right_data,glue_right]

theorem closed_aux (hu : localOK u) :
    auxKernel P.closed.momentum P.closed.adjoint P.closed.array P.closed.idle (lab (blend u v).1)
      (lab (blend u v).2) =
      extract (vacuum g r * (star (P.aux u) * P.aux v) * vacuum g r) := by
  have he : ordered (fun j =>
      oscillatorOrId (P.closed.momentum j) (P.closed.adjoint j) (P.closed.array j) (P.closed.idle j)
        ((blend u v).1 (.inr j)) ((blend u v).2 (.inr j))) =
      star (P.aux u) * P.aux v := by
    apply ordered_gram
    · intro i
      simp only [closed,blend,stitch_mirror,left_aux,glue_left]
      exact oscillatorOrId_star _ _ _ _ _ _ (hu i)
    · intro i
      simp only [closed,blend,stitch_direct,right_aux,glue_right]
  rw [← he]
  unfold auxKernel HaarQuadrature.padded oscillatorOrId oscillator ordered
  rfl

end OpenProduct
end FourierSchur.HaarLoops

end
end

-- Haar Path Weights
section

/-! # Matching the outer matrix endpoints in the trace -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Finset Assignment
open scoped Classical Matrix ComplexConjugate

variable {b c g r n : ℕ}

def Closed.edgeWeight (Q : Closed b c g r n) (w : Assignment b c g r) (x : Ports b c) :=
  Q.numerical x (w.2 x) (w.1 (Q.τ x))

namespace OpenProduct
variable (P : OpenProduct b c g r n) (u v : Assignment b c g r)

def row := u.1 P.plan.first

def col := u.2 P.plan.last

def cost (x : Ports b c) := if x = P.plan.last then 1 else
  (P.N x).matrix (u.2 x) (u.1 (P.plan.τ x))

def weight := ∏ x, P.cost u x

theorem closed_left (x : Ports b c) :
    P.closed.edgeWeight (blend u v) (leftHalf (P.plan.τ x)) =
      (if x = P.plan.last then (if P.row u = P.row v then (1:ℂ) else 0) else 1) *
        star (P.cost u x) := by
  simp only [Closed.edgeWeight,Closed.numerical,closed,List.map_singleton,List.prod_singleton,
    blend,glue_left,back,cost]
  by_cases hx : x = P.plan.last
  · subst x
    rw [show P.plan.τ P.plan.last = P.plan.first from Equiv.apply_symm_apply _ _,
      P.plan.turn_left,glue_right,if_pos rfl, Numerical.unit_matrix, Matrix.one_apply,
      if_pos rfl,if_pos rfl,star_one,mul_one]
    rfl
  · rw [if_neg hx,if_neg hx,one_mul,P.plan.prev_left hx,glue_left,
      if_neg (fun h => hx (P.plan.τ.eq_symm_apply.mpr h)),Equiv.symm_apply_apply,
      Numerical.dagger_matrix, Matrix.conjTranspose_apply]

theorem closed_right (x : Ports b c) :
    P.closed.edgeWeight (blend u v) (rightHalf x) =
      (if x = P.plan.last then (if P.col u = P.col v then (1:ℂ) else 0) else 1) *
        P.cost v x := by
  simp only [Closed.edgeWeight,Closed.numerical,closed,List.map_singleton,List.prod_singleton,
    blend,glue_right,forward,cost]
  by_cases hx : x = P.plan.last
  · subst x
    rw [P.plan.turn_right,glue_left,if_pos rfl,Numerical.unit_matrix,Matrix.one_apply,
      if_pos rfl,if_pos rfl,mul_one]
    unfold col
    by_cases he : v.2 P.plan.last = u.2 P.plan.last
    · rw [if_pos he,if_pos he.symm]
    · rw [if_neg he,if_neg (Ne.symm he)]
  · rw [if_neg hx,if_neg hx,if_neg hx,one_mul,P.plan.next_right hx,glue_right]

theorem closed_weight :
    P.closed.numericalWeight (sets (blend u v)) (lab (blend u v).1) (lab (blend u v).2) =
      if P.row u = P.row v ∧ P.col u = P.col v then star (P.weight u) * P.weight v else 0 := by
  change (∏ x, P.closed.edgeWeight (blend u v) x) = _
  rw [← Equiv.prod_comp (halves b c) (P.closed.edgeWeight (blend u v)),Fintype.prod_sum_type]
  change (∏ x, P.closed.edgeWeight (blend u v) (leftHalf x)) *
    (∏ x, P.closed.edgeWeight (blend u v) (rightHalf x)) = _
  rw [← Equiv.prod_comp P.plan.τ (fun x => P.closed.edgeWeight (blend u v) (leftHalf x))]
  simp only [P.closed_left,P.closed_right,prod_mul_distrib,Fintype.prod_ite_eq',
    weight,star_prod]
  by_cases hr : P.row u = P.row v <;> by_cases hc : P.col u = P.col v <;> simp [hr,hc]

end OpenProduct
end FourierSchur.HaarLoops

end
end

-- Haar Splice
section

/-! # Concatenating two products and transporting all inner pinches -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open scoped Classical
variable {a b c d n m g r : ℕ}

def portsSum (a b c d : ℕ) : Ports a c ⊕ Ports b d ≃ Ports (a+b) (c+d) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

def lhs (b d : ℕ) (i : Ports a c) := portsSum a b c d (.inl i)
def rhs (a c : ℕ) (j : Ports b d) := portsSum a b c d (.inr j)

theorem forall_ports {p : Ports (a+b) (c+d) → Prop}
    (h : ∀ x, p (lhs b d x)) (k : ∀ y, p (rhs a c y)) : ∀ z, p z := by
  intro z
  obtain ⟨w,rfl⟩ := (portsSum a b c d).surjective z
  exact Sum.rec h k w

def combine {α : Type*} (f : Ports a c → α) (h : Ports b d → α) (z : Ports (a+b) (c+d)) :=
  Sum.elim f h ((portsSum a b c d).symm z)

theorem combine_lhs {α : Type*} (f : Ports a c → α) (h : Ports b d → α) (x : Ports a c) :
    combine f h (lhs b d x) = f x := by simp [combine,lhs]

theorem combine_rhs {α : Type*} (f : Ports a c → α) (h : Ports b d → α) (y : Ports b d) :
    combine f h (rhs a c y) = h y := by simp [combine,rhs]

theorem lhs_ne_rhs (x : Ports a c) (y : Ports b d) : lhs b d x ≠ rhs a c y := by simp [lhs,rhs]

theorem lhs_inj (x y : Ports a c) : lhs b d x = lhs b d y ↔ x = y := by simp [lhs]

theorem rhs_inj (x y : Ports b d) : rhs a c x = rhs a c y ↔ x = y := by simp [rhs]

namespace Assignment

def splice (u : Assignment a c g r) (v : Assignment b d g r) : Assignment (a+b) (c+d) g r :=
  (combine u.1 v.1,combine u.2 v.2)

def spliceEquiv (a b c d g r : ℕ) :
    Assignment a c g r × Assignment b d g r ≃ Assignment (a+b) (c+d) g r where
  toFun uv := splice uv.1 uv.2
  invFun z := ((z.1 ∘ lhs b d,z.2 ∘ lhs b d),(z.1 ∘ rhs a c,z.2 ∘ rhs a c))
  left_inv uv := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> funext x <;>
      simp only [Function.comp_apply,splice,combine_lhs,combine_rhs]
  right_inv w := by
    refine Prod.ext ?_ ?_ <;> funext x <;> revert x <;>
      apply forall_ports <;> intro x <;>
      simp only [splice,combine_lhs,combine_rhs,Function.comp_apply]

end Assignment

namespace Schedule

variable (S : Schedule a c) (T : Schedule b d)

def splice : Schedule (a+b) (c+d) where
  first := lhs b d S.first
  τ := (portsSum a b c d).symm.trans ((Equiv.sumCongr S.τ T.τ).trans
    ((Equiv.swap (.inl S.first) (.inr T.first)).trans (portsSum a b c d)))
  K := S.K.map (fun t => (lhs b d t.1,lhs b d t.2)) ++
    T.K.map (fun t => (rhs a c t.1,rhs a c t.2))

theorem splice_middle : (S.splice T).τ (lhs b d S.last) = rhs a c T.first := by
  simp [splice,lhs,rhs,last]

theorem splice_last : (S.splice T).last = rhs a c T.last := by
  simp [splice,lhs,rhs,last]

theorem splice_left {i : Ports a c} (h : i ≠ S.last) :
    (S.splice T).τ (lhs b d i) = lhs b d (S.τ i) := by
  have he : S.τ i ≠ S.first := fun hh => h (S.τ.eq_symm_apply.mpr hh)
  simp [splice,lhs,Equiv.swap_apply_of_ne_of_ne,he]

theorem splice_right {i : Ports b d} (h : i ≠ T.last) :
    (S.splice T).τ (rhs a c i) = rhs a c (T.τ i) := by
  have he : T.τ i ≠ T.first := fun hh => h (T.τ.eq_symm_apply.mpr hh)
  simp [splice,rhs,Equiv.swap_apply_of_ne_of_ne,he]

theorem transport {i j : Ports a c} {L} (f : Ports a c → Ports b d)
    (fd : Fin a → Fin b) (fq : Fin c → Fin d)
    (hd : ∀ x, f (.inl x) = .inl (fd x)) (hq : ∀ x, f (.inr x) = .inr (fq x))
    (hs : ∀ x, x ≠ S.last → f x ≠ T.last ∧ f (S.τ x) = T.τ (f x))
    (hk : ∀ x y, (x,y) ∈ S.K → (f x,f y) ∈ T.K) (h : S.Read i j n L) :
    T.Read (f i) (f j) n (L.map f) := by
  induction h with
  | data x =>
    simp only [List.map_singleton,hd]
    exact .data _
  | auxiliary x =>
    simp only [List.map_singleton,hq]
    exact .auxiliary _
  | @product x y z _ _ _ _ _ hy _ h₁ h₂ =>
    rw [(hs y hy).2] at h₂
    rw [List.map_append]
    exact .product h₁ (hs y hy).1 h₂
  | pinch _ hn he ih => exact .pinch ih hn (hk _ _ he)

theorem read_left {i j : Ports a c} {L} (h : S.Read i j n L) :
    (S.splice T).Read (lhs b d i) (lhs b d j) n (L.map (lhs b d)) := by
  refine S.transport _ (lhs b d) (Fin.castAdd b) (Fin.castAdd d) (fun _ => rfl)
    (fun _ => rfl) (fun x hx => ⟨?_,(S.splice_left T hx).symm⟩) ?_ h
  · rw [splice_last]
    exact lhs_ne_rhs _ _
  · exact fun _ _ he => List.mem_append.mpr (.inl (List.mem_map_of_mem he))

theorem read_right {i j : Ports b d} {L} (h : T.Read i j n L) :
    (S.splice T).Read (rhs a c i) (rhs a c j) n (L.map (rhs a c)) := by
  refine T.transport _ (rhs a c) (Fin.natAdd a) (Fin.natAdd c) (fun _ => rfl)
    (fun _ => rfl) (fun x hx => ⟨?_,(S.splice_right T hx).symm⟩) ?_ h
  · rw [splice_last,ne_eq,rhs_inj]
    exact hx
  · exact fun _ _ he => List.mem_append.mpr (.inr (List.mem_map_of_mem he))

theorem read_splice {L R} (h : S.Read S.first S.last n L) (h' : T.Read T.first T.last m R) :
    (S.splice T).Read (S.splice T).first (S.splice T).last (n+m)
      (L.map (lhs b d) ++ R.map (rhs a c)) := by
  rw [splice_last]
  apply Read.product (S.read_left T h)
  · rw [splice_last]
    exact lhs_ne_rhs _ _
  · rw [splice_middle]
    exact S.read_right T h'

def pin : Schedule a c := {S with K := (S.first,S.last)::S.K}

theorem read_pin {L} (h : S.Read S.first S.last n L) (h₁ : n ≤ 1) :
    S.pin.Read S.pin.first S.pin.last 0 L := by
  have hh := S.transport S.pin id id id (fun _ => rfl) (fun _ => rfl) (fun _ h => ⟨h,rfl⟩)
    (fun _ _ h => List.mem_cons_of_mem _ h) h
  rw [List.map_id] at hh
  exact .pinch hh h₁ (List.mem_cons_self)

end Schedule
end FourierSchur.HaarLoops

end
end

-- Haar Expand CCR
section

/-! # The two quadrature directions in (H.3) on the joint domain -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarExpand
open Collective Finset HaarQuadrature HaarPulse

section
open Fock FockFields
variable {I M X R : Type*} [DecidableEq I] [DecidableEq M] [Fintype M]
  [Ring R] [Algebra ℂ R]

/-- For an adjoint field entry the generator contributes through its
unconjugated coefficient, on the reversed pair of indices. -/
theorem field_relation_adjoint (r : ℕ) (q t : Bool) (a : M → ℂ) (src dst : M → I)
    (ι : Op (States X M) →ₐ[ℂ] R) (n : M) (i j : I) :
    bracket (field r q a src dst ι i j) (ι (entry r t true n)) =
      if i = src n ∧ j = dst n then
        ((if q = t then 0 else a n * orientation q) * (r:ℂ)⁻¹) • (1:R) else 0 := by
  rw [field,bracket_sum_left,sum_eq_single_of_mem n (mem_univ _)]
  · have he : bracket (if i = dst n ∧ j = src n then star (a n) • ι (entry r q true n) else 0)
        (ι (entry r t true n)) = 0 := by
      split
      · simp [bracket_scale_left,scalar_relation]
      · simp [bracket]
    rw [br_sum,he,add_zero]
    by_cases h : i = src n ∧ j = dst n
    · rw [if_pos h,if_pos h,bracket_scale_left,scalar_relation]
      by_cases heq : q=t <;> simp [heq,smul_smul,mul_assoc]
    · rw [if_neg h,if_neg h]
      simp [bracket]
  · intro m _ h
    rw [br_sum]
    split_ifs <;> simp [bracket_scale_left,scalar_relation,h,
      show ∀ x : R, bracket 0 x = 0 from fun x => by simp [bracket]]

end

open HaarLoops HaarTrace
open scoped Classical
variable {g r : ℕ}

def fieldCoeff (p : Pulse g r) (q t h : Bool) : ℂ :=
  if p.momentum = q then 0 else
    (if t then (if h = p.array then p.phase else 0) else
      star (if h = p.array then p.phase else 0)) * orientation p.momentum

theorem fieldCoeff_bound (p : Pulse g r) (hp : ‖p.phase‖ ≤ 1) (q t h : Bool) :
    ‖fieldCoeff p q t h‖ ≤ 1 := by
  have ho : ‖orientation p.momentum‖ = 1 := by
    unfold orientation
    split <;> simp
  unfold fieldCoeff
  split
  · simp
  · rw [norm_mul,ho,mul_one]
    split_ifs <;> simp [hp]

set_option maxHeartbeats 800000

/-- Both orientations of a single oscillator response, before multiplication by i. -/
theorem field_response (k l : ℕ) (p : Pulse g r) (q t : Bool) (m : Mode g r) :
    bracket (p.H k l) (applyPair 1 (entry r q t m)) =
      fieldCoeff p q t m.1 •
        p.T' k l (if t then dst m else src m) (if t then src m else dst m) := by
  have he := (product_map (1 : Op (States k l g r)) (g := g) (r := r)
    (entry r q t m)).1
  rw [map_one,one_mul] at he
  rw [← he,p.moving]
  have hA : ∀ x y, Commute (units g r (p.inBasis k l) x y)
      (fockMap (States k l g r) g r (entry r q t m)) :=
    fun _ _ => independent_map _ _
  cases t
  · exact quadrature r (src m) (dst m) _ _ hA
      (field_relation r p.momentum q (select p.array p.phase) src dst
        (fockMap (States k l g r) g r) m)
  · exact quadrature r (dst m) (src m) _ _ hA
      (field_relation_adjoint r p.momentum q (select p.array p.phase) src dst
        (fockMap (States k l g r) g r) m)

end FourierSchur.HaarExpand

end
end

-- Haar Heisenberg
section

/-! # Exact formal Heisenberg coefficients for a single pulse in H.3 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse
open Collective HaarQuadrature HaarLoops Finset

variable {I R M X : Type*} [DecidableEq I] [DecidableEq M] [Fintype M]
    [Ring R] [Algebra ℂ R]

theorem field_commutes (r : ℕ) (q : Bool) (a : M → ℂ) (s t : M → I)
    (ι : Fock.Op (FockFields.States X M) →ₐ[ℂ] R) :
    Independent (field r q a s t ι) (field r q a s t ι) := by
  have he (m n : M) (b c : Bool) :
      Commute (ι (entry r q b m)) (ι (entry r q c n)) := by
    have h := scalar_relation r q q b c m n ι
    simp only [ne_eq,not_true_eq_false,and_false,if_false,zero_smul] at h
    exact sub_eq_zero.mp h
  have hf (m : M) (b : Bool) (i j : I) :
      Commute (ι (entry r q b m)) (field r q a s t ι i j) := by
    apply Commute.sum_right
    intro n _
    apply Commute.add_right
    · split
      · exact (he _ _ _ _).smul_right _
      · exact Commute.zero_right _
    · split
      · exact (he _ _ _ _).smul_right _
      · exact Commute.zero_right _
  intro i j k l
  apply Commute.sum_left
  intro m _
  apply Commute.add_left
  · split
    · exact (hf _ _ _ _).smul_left _
    · exact Commute.zero_left _
  · split
    · exact (hf _ _ _ _).smul_left _
    · exact Commute.zero_left _

theorem scalar_iterate [Fintype I] (H : R) (A : Matrix I I R) (n : ℕ) (i j : I) :
    ((ad (Matrix.scalar I H) ^ n) A) i j = (ad H ^ n) (A i j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ' (ad H),Module.End.mul_apply,Module.End.mul_apply,
      scalar_ad,ih]
    rfl

namespace Pulse
variable {g r : ℕ} (p : Pulse g r) (k l : ℕ)

theorem fixed_Z (i j : Letter g r) : bracket (p.H k l) (p.Z k l i j) = 0 := by
  rw [moving]
  exact fixed _ (fun u v => field_independent (p.inBasis k l) p.momentum
    (select p.array p.phase) src dst u v i j)
    (fun u v => field_commutes r p.momentum (select p.array p.phase) src dst _ u v i j)

def Zmat : Matrix (Letter g r) (Letter g r) (Module.End ℂ (D k l g r)) := Matrix.of (p.Z k l)
def Tmat : Matrix (Letter g r) (Letter g r) (Module.End ℂ (D k l g r)) := Matrix.of (p.T' k l)

/-- The coefficient of tⁿ in the formal data response, with iⁿ/n! removed. -/
theorem data_series (n : ℕ) :
    (ad (Matrix.scalar (Letter g r) (p.H k l)) ^ n) (p.Tmat k l) =
      ∑ m ∈ antidiagonal n, n.choose m.1 •
        ((-p.Zmat k l)^m.1 * (p.Tmat k l * p.Zmat k l^m.2)) :=
  matrix_expansion (Z:=p.Zmat k l) (X:=p.Tmat k l)
    (p.fixed_Z k l) (p.data_deriv k l) n

/-- The n+1 derivative of a coordinate uses the nth derivative of a
single group-preserving matrix entry. This is the coefficient form of the
integral in (H.3). -/
theorem field_series (n : ℕ) (t : Bool) (x : Mode g r) :
    Complex.I • (ad (p.H k l) ^ (n+1)) (Pulse.X k l t x) =
      (if p.momentum = t then 0 else if p.momentum then star (select p.array p.phase x)
        else -star (select p.array p.phase x)) •
      (∑ m ∈ antidiagonal n, n.choose m.1 •
        ((-p.Zmat k l)^m.1 * (p.Tmat k l * p.Zmat k l^m.2))) (src x) (dst x) := by
  rw [← p.data_series,scalar_iterate,pow_succ,Module.End.mul_apply,← map_smul]
  change (ad (p.H k l) ^ n) (Complex.I • bracket (p.H k l) (Pulse.X k l t x)) = _
  rw [p.field_derivative,map_smul]
  rfl

end Pulse
end FourierSchur.HaarPulse

end
end

-- Haar Path Pins
section

/-! # Pinch conditions on the two halves of the trace -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Assignment Finset
open scoped Classical Matrix

variable {b c g r n : ℕ}

def Closed.permits (Q : Closed b c g r n) (w : Assignment b c g r) :=
  Q.allowed (sets w) ∧ valid Q.K (lab w.1) (lab w.2)

namespace OpenProduct
variable (P : OpenProduct b c g r n) (u v : Assignment b c g r)

/-- A pin starts at the incoming label of its first occurrence and
ends at the outgoing label of its last occurrence. -/
def pinOK : Prop :=
  ∀ e ∈ P.plan.K, (u.1 e.1).2.1 = (u.2 e.2).2.1

def setOK : Prop :=
  ∀ j, blockOK (P.idle j) (P.adjoint j) (sets u (.inr j))

def permits := P.setOK u ∧ P.pinOK u ∧ localOK u

theorem mirror_sets (j : Fin c) :
    blockOK (P.closed.idle (mirror j)) (P.closed.adjoint (mirror j))
      (sets (blend u v) (.inr (mirror j))) ↔
    blockOK (P.idle j) (P.adjoint j) (sets u (.inr j)) := by
  simp only [closed,sets,blend,left_aux,stitch_mirror,glue_left]
  cases (P.idle j) <;> cases (P.adjoint j) <;> simp [blockOK,and_comm,eq_comm]

theorem direct_sets (j : Fin c) :
    blockOK (P.closed.idle (direct j)) (P.closed.adjoint (direct j))
      (sets (blend u v) (.inr (direct j))) ↔
    blockOK (P.idle j) (P.adjoint j) (sets v (.inr j)) := by
  simp only [closed,sets,blend,right_aux,stitch_direct,glue_right]

theorem closed_sets :
    P.closed.allowed (sets (blend u v)) ↔ P.setOK u ∧ P.setOK v := by
  constructor
  · exact fun h => ⟨fun j => (P.mirror_sets u v j).mp (h _),
      fun j => (P.direct_sets u v j).mp (h _)⟩
  · exact fun h => both (fun j => (P.mirror_sets u v j).mpr (h.1 j))
      (fun j => (P.direct_sets u v j).mpr (h.2 j))

theorem closed_local : localOK (blend u v) ↔ localOK u ∧ localOK v := by
  constructor
  · intro h
    exact ⟨fun j => by simpa only [blend,left_aux,glue_left] using (h (mirror j)).symm,
      fun j => by simpa only [blend,right_aux,glue_right] using h (direct j)⟩
  · intro h
    apply both
    · intro j
      simpa only [blend,left_aux,glue_left] using (h.1 j).symm
    · intro j
      simpa only [blend,right_aux,glue_right] using h.2 j

theorem closed_pin :
    (∀ e ∈ P.closed.K, (lab (blend u v).1).1 e.1 = (lab (blend u v).2).1 e.2) ↔
      P.pinOK u ∧ P.pinOK v := by
  simp only [closed,Schedule.pins,List.forall_mem_append,List.forall_mem_map,lab,
    blend,glue_left,glue_right,pinOK]
  exact and_congr (forall_congr' fun _ => forall_congr' fun _ => eq_comm) Iff.rfl

theorem closed_permits :
    P.closed.permits (blend u v) ↔ P.permits u ∧ P.permits v := by
  change P.closed.allowed (sets (blend u v)) ∧
    (∀ e ∈ P.closed.K, (lab (blend u v).1).1 e.1 = (lab (blend u v).2).1 e.2) ∧
      localOK (blend u v) ↔ _
  rw [P.closed_sets,P.closed_pin u v,closed_local]
  unfold permits
  tauto

end OpenProduct
end FourierSchur.HaarLoops

end
end

-- Haar Gram Cycle
section

/-! # From a matrix of tensor monomials to the expanded cyclic trace -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Assignment Finset
open scoped Classical Matrix.Norms.L2Operator

variable {b c g r n : ℕ}

attribute [local instance 9000] space_complete

namespace Closed
variable (Q : Closed b c g r n) (k l : ℕ) (U : Group (g*r))

def summand (w : Assignment b c g r) : Op (States k l g r) :=
  if Q.permits w then
    (Q.numericalWeight (sets w) (lab w.1) (lab w.2) *
      auxKernel Q.momentum Q.adjoint Q.array Q.idle (lab w.1) (lab w.2)) •
    Q.dataProduct U (sets w) k l (lab w.1) (lab w.2)
  else 0

theorem sum_assignments : Q.expanded U k l = ∑ w, Q.summand k l U w := by
  rw [← Equiv.sum_comp (Assignment.split b c g r).symm (Q.summand k l U),
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  conv_rhs => rw [Fintype.sum_prod_type]
  by_cases h : Q.allowed z
  · rw [if_pos h]
    apply sum_congr rfl
    intro o _
    apply sum_congr rfl
    intro i _
    let w := (Assignment.split b c g r).symm (z,o,i)
    have hw : Q.permits w ↔ valid Q.K i o := and_iff_right h
    by_cases hv : valid Q.K i o
    · rw [if_pos hv,summand,if_pos (hw.mpr hv)]
      rfl
    · rw [if_neg hv,summand,if_neg (mt hw.mp hv)]
  · rw [if_neg h]
    symm
    refine sum_eq_zero fun o _ => sum_eq_zero fun i _ => ?_
    rw [summand,if_neg (fun hw => h hw.1)]

end Closed

namespace OpenProduct
variable (P : OpenProduct b c g r n) (k l : ℕ) (U : Group (g*r))

def packet (u : Assignment b c g r) : Packet (Alphabet g r) (States k l g r) g r where
  row := P.row u
  col := P.col u
  coeff := if P.permits u then P.weight u else 0
  data := P.data u k l U
  aux := P.aux u

theorem zero_gram (u v : Assignment b c g r)
    (hz : P.closed.numericalWeight (sets (blend u v)) (lab (blend u v).1)
      (lab (blend u v).2) = 0) :
    Packet.gram (P.packet k l U u) (P.packet k l U v) = 0 := by
  rw [P.closed_weight] at hz
  rw [Packet.gram]
  by_cases he : P.row u = P.row v ∧ P.col u = P.col v
  · rw [if_pos he] at hz
    rw [if_pos (show (P.packet k l U u).row = (P.packet k l U v).row ∧
      (P.packet k l U u).col = (P.packet k l U v).col from he)]
    simp only [packet]
    by_cases hu : P.permits u <;> by_cases hv : P.permits v <;>
      simp only [hu,hv,if_true,if_false,hz,star_zero,mul_zero,zero_mul,zero_smul]
  · exact if_neg he

theorem gram_summand (u v : Assignment b c g r) :
    P.closed.summand k l U (blend u v) = Packet.gram (P.packet k l U u) (P.packet k l U v) := by
  by_cases hw : P.closed.numericalWeight (sets (blend u v)) (lab (blend u v).1)
      (lab (blend u v).2) = 0
  · rw [P.zero_gram k l U u v hw]
    simp [Closed.summand,hw]
  have he : P.row u = P.row v ∧ P.col u = P.col v := by
    by_contra h
    exact hw (by rw [P.closed_weight,if_neg h])
  rw [Closed.summand,Packet.gram,if_pos (show (P.packet k l U u).row = (P.packet k l U v).row ∧
    (P.packet k l U u).col = (P.packet k l U v).col from he)]
  simp only [packet]
  by_cases h : P.permits u ∧ P.permits v
  · rw [if_pos ((P.closed_permits u v).mpr h),if_pos h.1,if_pos h.2,
      P.closed_weight,if_pos he,P.closed_data,P.closed_aux u v h.1.2.2]
  · rw [if_neg (mt (P.closed_permits u v).mp h)]
    by_cases hu : P.permits u
    · simp [show ¬ P.permits v from fun hv => h ⟨hu,hv⟩]
    · simp [hu]

theorem gram_cycle :
    P.closed.expanded U k l = ∑ u, ∑ v, Packet.gram (P.packet k l U u) (P.packet k l U v) := by
  rw [P.closed.sum_assignments,← Equiv.sum_comp (double b c g r) (P.closed.summand k l U),
    Fintype.sum_prod_type]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => P.gram_summand k l U u v

end OpenProduct
end FourierSchur.HaarLoops

end
end
