import FourierSchur.HarmonicAnalysis.HaarGramBound
import FourierSchur.HarmonicAnalysis.Oscillator
import FourierSchur.HarmonicAnalysis.FockUnitaryFlow
import FourierSchur.HarmonicAnalysis.HaarBound
set_option Elab.async true

-- Haar Poly Weight
section

/-! # Initial coefficient and truncation estimates for the full syntax -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.HaarLoops
open Haar Finset
open scoped Classical
variable {g r k l m : ℕ} {dual : Bool} {I : Type*} [Fintype I]

structure Formula (dual : Bool) (k l g r : ℕ) where
  degree : ℕ
  exposed : ℕ
  M : Form k l g r
  valid : Product dual degree exposed M

namespace Formula

def weight (P : Formula dual k l g r) (R : ℝ) : ℝ :=
  R ^ P.degree * (g:ℝ)^P.exposed

def times (P Q : Formula dual k l g r) : Formula dual k l g r :=
  ⟨P.degree+Q.degree,P.exposed+Q.exposed,P.M*Q.M,P.valid.mul Q.valid⟩

theorem times_weight (P Q : Formula dual k l g r) (R : ℝ) :
    (P.times Q).weight R = P.weight R * Q.weight R := by
  simp only [weight,times,pow_add]
  ring

def pin (P : Formula dual k l g r) (h : P.exposed ≤ 1) : Formula dual k l g r :=
  ⟨P.degree,0,pinchForm P.M,P.valid.pinch h⟩

theorem pin_weight (P : Formula dual k l g r) (h : P.exposed = 1) (R : ℝ) :
    P.weight R = g * (P.pin h.le).weight R := by
  simp [weight,pin,h,mul_comm]

def mass (P : I → Formula dual k l g r) (z : I → ℂ) (R : ℝ) :=
  ∑ i, ‖z i‖ * (P i).weight R

variable [NeZero g] [NeZero r] {D : Design (g*r)} {ψ : States k l g r}
  (P : I → Formula dual k l g r) (z : I → ℂ)

theorem initial_trace (hR : FullRegime m D) (hd : ∀ i, (P i).degree ≤ m+1)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (hψ : ‖ψ‖ = 1) :
    ‖∑ i, z i • evaluatedTrace dual D ψ (P i).M‖ ≤
      2*((g*r:ℕ):ℝ) * mass P z (fullRadius m) := by
  rw [mass,mul_sum]
  refine (norm_sum_le univ (fun i => z i • evaluatedTrace dual D ψ (P i).M)).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul_inner (H:=OpenProduct.Seed k l g r D),mul_left_comm (2*((g*r:ℕ):ℝ))]
  exact mul_le_mul_of_nonneg_left ((P i).valid.initial_weight hR (hd i) hk hl ψ hψ).2
    (norm_nonneg _)

theorem initial_defect (hR : FullRegime m D) (hd : ∀ i, (P i).degree ≤ m+1)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (hψ : ‖ψ‖ = 1)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hr : fullRadius m ≤ ρ) :
    ρ^m * ‖(∑ i, z i • evaluate dual D ψ (P i).M) -
      (∑ i, if (P i).degree ≤ m then z i • evaluate dual D ψ (P i).M else 0)‖ ≤
      Real.sqrt (2 * ((g*r:ℕ):ℝ)) * mass P z (ρ^2) := by
  let C := Real.sqrt (2 * ((g*r:ℕ):ℝ))
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hρ' : 0 ≤ ρ := zero_le_one.trans hρ
  rw [← sum_sub_distrib,mass,mul_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le univ (fun i => z i • evaluate dual D ψ (P i).M -
    (if (P i).degree ≤ m then z i • evaluate dual D ψ (P i).M else 0))) (pow_nonneg hρ' m)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : (P i).degree ≤ m
  · rw [if_pos hi,sub_self]
    erw [zero_norm (Total k l g r D),mul_zero]
    unfold weight
    positivity
  rw [if_neg hi,sub_zero,norm_smul_inner (H:=Total k l g r D)]
  have hw : ρ^m * (P i).weight (fullRadius m) ≤ (P i).weight (ρ^2) := by
    unfold weight
    rw [← mul_assoc,← pow_mul,mul_comm 2,pow_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [pow_two]
    exact mul_le_mul (pow_le_pow_right₀ hρ (Nat.le_of_lt (Nat.lt_of_not_ge hi)))
      (pow_le_pow_left₀ (by unfold fullRadius; positivity) hr _)
      (by unfold fullRadius; positivity) (by positivity)
  have h : ‖evaluate dual D ψ (P i).M‖ ≤ C * (P i).weight (fullRadius m) :=
    ((P i).valid.initial_weight hR (hd i) hk hl ψ hψ).1
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (norm_nonneg _)) (by positivity)).trans ?_
  rw [mul_left_comm _ ‖z i‖,mul_left_comm (ρ^m),mul_left_comm ‖z i‖]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (norm_nonneg _)) hC

end Formula
end FourierSchur.HaarLoops

end
end

-- Fock Unitary Pulse Base
section

/-! # Equation (7.4) and Appendix H.3. Genuine pulse groups

The data and the infinitely many occupation levels are combined in the
completion of the finite-occupation tensor product. Both signs are
explicit in the respective skew generators.
-/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
namespace FourierSchur.HaarPulse
open FockUnitary HaarLoops HaarQuadrature HaarTrace Finset
attribute [local instance 9000] space_complete
variable {g r : ℕ}

theorem field_adj {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (q : Bool) (c : Mode g r → ℂ) (i j : Letter g r) (x y : Domain E g r) :
    ⟪field r q c src dst (fockMap E g r) i j x,y⟫_ℂ =
      ⟪x,field r q c src dst (fockMap E g r) j i y⟫_ℂ := by
  have ls (f : Mode g r → Domain E g r) (w : Domain E g r) :
      inner ℂ (∑ i, f i) w = ∑ i, inner ℂ (f i) w := sum_inner (𝕜:=ℂ) univ f w
  have rs (f : Mode g r → Domain E g r) (w : Domain E g r) :
      inner ℂ w (∑ i, f i) = ∑ i, inner ℂ w (f i) := inner_sum (𝕜:=ℂ) univ f w
  have la (u v w : Domain E g r) :
      inner ℂ (u+v) w = inner ℂ u w + inner ℂ v w := inner_add_left (𝕜:=ℂ) u v w
  have ra (u v w : Domain E g r) :
      inner ℂ u (v+w) = inner ℂ u v + inner ℂ u w := inner_add_right (𝕜:=ℂ) u v w
  have lm (u v : Domain E g r) (c : ℂ) :
      inner ℂ (c • u) v = star c * inner ℂ u v := inner_smul_left u v c
  have rm (u v : Domain E g r) (c : ℂ) :
      inner ℂ u (c • v) = c * inner ℂ u v := inner_smul_right u v c
  have zl (v : Domain E g r) : inner ℂ 0 v = 0 := inner_zero_left (𝕜:=ℂ) v
  have zr (v : Domain E g r) : inner ℂ v 0 = 0 := inner_zero_right (𝕜:=ℂ) v
  rw [field,field,LinearMap.sum_apply,LinearMap.sum_apply,ls,rs]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h₀ : star (entry (X:=Unit) r q false m) = entry r q true m := star_entry _ _ true _
  have h₁ : star (entry (X:=Unit) r q true m) = entry r q false m := star_entry _ _ false _
  simp only [show (j = src m ∧ i = dst m) ↔ (i = dst m ∧ j = src m) from and_comm,
    show (j = dst m ∧ i = src m) ↔ (i = src m ∧ j = dst m) from and_comm]
  rw [LinearMap.add_apply, LinearMap.add_apply, la, ra, add_comm]
  congr 1 <;> split_ifs <;>
    simp only [LinearMap.smul_apply,LinearMap.zero_apply,lm,rm,fock_adj,h₀,h₁,zl,zr,star_star]

namespace Pulse

abbrev W (k l g r : ℕ) := (family k l g r).V
abbrev ZSpace (k l g r : ℕ) := Multi (Alphabet g r) (W k l g r)

variable (p : Pulse g r) (k l : ℕ)

theorem Z_adj (i j : Letter g r) (x y : D k l g r) :
    ⟪p.Z k l i j x,y⟫_ℂ = ⟪x,p.Z k l j i y⟫_ℂ :=
  field_adj p.momentum (select p.array p.phase) i j x y

def hOp : (family k l g r).poly := (-Complex.I) • (p.H_ready k l).op
def zOp (i j : Alphabet g r) : (family k l g r).poly :=
  Complex.I • (p.Z_ready k l (letterIndex i) (letterIndex j)).op

theorem hOp_ready : (family k l g r).Ready (p.hOp k l).val :=
  (p.H_ready k l).smul (-Complex.I)

theorem zOp_ready (i j : Alphabet g r) : (family k l g r).Ready (p.zOp k l i j).val :=
  (p.Z_ready k l (letterIndex i) (letterIndex j)).smul Complex.I

theorem hOp_skew (x y : D k l g r) :
    ⟪(p.hOp k l).val x,y⟫_ℂ = -⟪x,(p.hOp k l).val y⟫_ℂ := by
  change ⟪(-Complex.I) • p.H k l x,y⟫_ℂ = -⟪x,(-Complex.I) • p.H k l y⟫_ℂ
  rw [inner_smul_left (𝕜:=ℂ) (E:=D k l g r),inner_smul_right (𝕜:=ℂ) (E:=D k l g r),p.H_symmetric k l x y]
  simp

theorem zOp_skew (i j : Alphabet g r) (x y : D k l g r) :
    ⟪(p.zOp k l i j).val x,y⟫_ℂ = -⟪x,(p.zOp k l j i).val y⟫_ℂ := by
  change ⟪Complex.I • p.Z k l (letterIndex i) (letterIndex j) x,y⟫_ℂ =
    -⟪x,Complex.I • p.Z k l (letterIndex j) (letterIndex i) y⟫_ℂ
  rw [inner_smul_left (𝕜:=ℂ) (E:=D k l g r),inner_smul_right (𝕜:=ℂ) (E:=D k l g r),p.Z_adj]
  simp

end Pulse
end FourierSchur.HaarPulse

end
end

-- Haar Expand Data
section

/-! # Lemma 7.4. Matrix coordinates of the pulse and its data derivative

The alphabet equivalence accounts for both numerical conjugations.
The two field orientations are summed separately over the physical
modes. For the inactive word, the commutator vanishes even when the
other word is represented contragrediently.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.HaarExpand
open HaarLoops HaarPulse HaarTrace Finset
open scoped Classical

variable {g r k l : ℕ}

theorem field_coordinate (k l : ℕ) (A : Fock.Op (Joint g r)) :
    applyPair (1 : Op (States k l g r)) A = fockMap (States k l g r) g r A := by
  rw [← (product_map _ _).1,map_one,one_mul]

theorem hit (t h : Bool) (x y : Alphabet g r) (m : Mode g r) :
    ((letterIndex x = (if t then dst m else src m) ∧
      letterIndex y = (if t then src m else dst m)) ∧ m.1 = h) ↔
    ((blockOK false t (x.1,y.1) ∧ x.2.1 = y.2.1) ∧
      m = HaarQuadrature.mode h t y.2.1 x.2.2 y.2.2) := by
  rcases x with ⟨a,b,i⟩
  rcases y with ⟨c,d,j⟩
  rcases m with ⟨z,u,v,w⟩
  cases t <;>
    simp only [letterIndex,dst,src,finProdFinEquiv.injective.eq_iff,Prod.mk.injEq,
      blockOK,HaarQuadrature.mode,Bool.false_eq_true,↓reduceIte] <;> grind

theorem sparse_field (k l : ℕ) (q t h : Bool) (z : ℂ) (x y : Alphabet g r) :
    (∑ m : Mode g r, if letterIndex x = (if t then dst m else src m) ∧
        letterIndex y = (if t then src m else dst m) then
      HaarPulse.select h z m • fockMap (States k l g r) g r (HaarQuadrature.entry r q t m)
      else 0) = z • fieldForm k l g r q t h x y := by
  let m : Mode g r := HaarQuadrature.mode h t y.2.1 x.2.2 y.2.2
  rw [sum_eq_single_of_mem m (mem_univ _)]
  · have hm : m.1 = h := rfl
    have he := hit t h x y m
    simp only [hm,and_true,show HaarQuadrature.mode h t y.2.1 x.2.2 y.2.2 = m from rfl] at he
    rw [fieldForm,Matrix.of_apply,HaarPulse.select,if_pos hm,oscillator,field_coordinate]
    by_cases hp : blockOK false t (x.1,y.1) ∧ x.2.1 = y.2.1
    · rw [if_pos (he.mpr hp),if_pos hp]
    · rw [if_neg (mt he.mp hp),if_neg hp,smul_zero]
  · intro m' _ hne
    by_cases hxy : letterIndex x = (if t then dst m' else src m') ∧
        letterIndex y = (if t then src m' else dst m')
    · have h' : m'.1 ≠ h := fun hm => hne ((hit t h x y m').mp ⟨hxy,hm⟩).2
      rw [if_pos hxy,HaarPulse.select,if_neg h',zero_smul]
    · rw [if_neg hxy]

theorem Z_eq (k l : ℕ) (p : Pulse g r) :
    Z k l p = p.phase • fieldForm k l g r p.momentum false p.array +
      star p.phase • fieldForm k l g r p.momentum true p.array := by
  have hs (m : Mode g r) : star (HaarPulse.select p.array p.phase m) = HaarPulse.select p.array (star p.phase) m := by
    simp only [HaarPulse.select]
    split <;> simp
  apply Matrix.ext
  intro i j
  rw [Z,lift,Matrix.of_apply,Pulse.Z,field,sum_add_distrib,Matrix.add_apply,
    Matrix.smul_apply,Matrix.smul_apply]
  simp only [hs]
  exact congrArg₂ (· + ·)
    (sparse_field k l p.momentum false p.array p.phase i j)
    (sparse_field k l p.momentum true p.array (star p.phase) i j)

abbrev Rows (k l g r : ℕ) := Letter g r → Letter g r → Module.End ℂ (Register k l g r)

def base (k l g r : ℕ) (dual w : Bool) : Rows k l g r :=
  units g r (collective k l g r dual w)

theorem data_as_lift (k l g r : ℕ) (dual w : Bool) :
    dataForm k l g r dual w = lift k l (T r (base k l g r dual w)) := by
  apply Matrix.ext
  intro i j
  rw [data_entry,lift,Matrix.of_apply,T,base,units,collective,
    ← (product_map _ _).1,map_one,mul_one,map_smul]

def scalarBlock (k l : ℕ) (A : Letter g r → Letter g r → ℂ) : Form k l g r :=
  Matrix.of fun i j => A (letterIndex i) (letterIndex j) • 1

theorem sandwich (A B : Letter g r → Letter g r → ℂ) (X : Rows k l g r)
    (i j : Alphabet g r) :
    (scalarBlock k l A * lift k l X * scalarBlock k l B) i j =
      ∑ x, ∑ y, A (letterIndex i) x • B y (letterIndex j) • X x y := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,← (alphabet g r).sum_comp]
  apply sum_congr rfl
  intro x _
  rw [Matrix.mul_apply,← (alphabet g r).sum_comp]
  simp only [scalarBlock,lift,Matrix.of_apply,alphabet_apply,smul_mul_assoc,one_mul,
    mul_smul_comm,mul_one,smul_sum]

theorem T'_eq (k l : ℕ) (p : Pulse g r) :
    T' k l p = U k l p * dataForm k l g r p.dual p.which * V k l p := by
  rw [data_as_lift]
  apply Matrix.ext
  intro i j
  refine Eq.trans ?_ (sandwich p.change.val (fun x y => star (p.change.val y x))
    (T r (base k l g r p.dual p.which)) i j).symm
  simp only [T',lift,Matrix.of_apply,Pulse.T',T,units,Pulse.inBasis,moved,
    Haar.conjugateBlock,base,map_sum,map_smul,smul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [smul_comm ((r:ℂ)⁻¹),smul_comm ((r:ℂ)⁻¹)]

theorem W_eq (k l : ℕ) (p : Pulse g r) :
    W k l p = V k l p * Z k l p * U k l p := by
  apply Matrix.ext
  intro i j
  refine Eq.trans ?_ (sandwich (fun x y => star (p.change.val y x)) p.change.val
    (p.Z k l) i j).symm
  simp only [W,lift,Matrix.of_apply,pullback,mul_smul]

theorem lift_compose (A B : Rows k l g r) :
    lift k l (Collective.compose A B) = lift k l A * lift k l B := by
  apply Matrix.ext
  intro i j
  rw [lift,Matrix.of_apply,Collective.compose,Matrix.mul_apply,← (alphabet g r).sum_comp]
  rfl

theorem base_independent (k l g r : ℕ) (dual a b : Bool) (hab : a ≠ b) :
    Collective.Independent (base k l g r dual a) (base k l g r dual b) := by
  have he : Collective.Independent (collective k l g r dual a) (collective k l g r dual b) :=
    Haar.oriented_independent (HaarPair.different a b hab) _ _
  intro i j x y
  exact (he i j x y).map (dataMap (States k l g r) g r)

theorem pullback_independent (k l : ℕ) (p : Pulse g r) (w : Bool) :
    Collective.Independent (base k l g r p.dual w) (pullback p.change (p.Z k l)) := by
  have h : Collective.Independent (base k l g r p.dual w) (p.Z k l) :=
    field_independent _ _ _ _ _
  intro i j x y
  apply Commute.sum_right
  intro u _
  apply Commute.sum_right
  intro v _
  exact (h _ _ _ _).smul_right _

theorem data_derivative (k l : ℕ) (p : Pulse g r) (w : Bool) :
    ad (p.H k l) (dataForm k l g r p.dual w) =
      if w = p.which then dataForm k l g r p.dual w * W k l p -
        W k l p * dataForm k l g r p.dual w else 0 := by
  rw [data_as_lift,W]
  by_cases hw : w = p.which
  · rw [if_pos hw,← lift_compose,← lift_compose,hw]
    apply Matrix.ext
    intro i j
    exact data (units_law g r (collective_law k l g r p.dual p.which))
      (pullback_independent k l p p.which) r (letterIndex i) (letterIndex j)
  · rw [if_neg hw]
    apply Matrix.ext
    intro i j
    rw [ad,Matrix.of_apply,Matrix.zero_apply,lift,Matrix.of_apply,T,Pulse.H]
    exact HaarPulse.fixed _
      (fun x y => (base_independent k l g r p.dual p.which w (Ne.symm hw) x y _ _).smul_right _)
      (fun x y => (pullback_independent k l p w _ _ x y).symm.smul_right _)

end FourierSchur.HaarExpand

end
end

-- Haar Expand Field
section

/-! # Lemma 7.4. The pinched, set-projected commutator of a field matrix -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarExpand
open Haar HaarLoops HaarTrace HaarPulse HaarQuadrature Collective
open scoped Classical Matrix.Norms.L2Operator
variable {k l g r : ℕ}

/-- The allowed numerical matrix projecting onto set s. -/
def setProj (g r : ℕ) (s : Fin 2) : Numerical g r where
  next := 1
  A i := if i = s then 1 else 0
  B _ := 1
  ha i := by
    split
    · exact (Numerical.unit g r).ha i
    · intro v
      simpa [mix,energy] using energy_nonneg v
  hb i := (Numerical.unit g r).hb i

theorem setProj_lift (s : Fin 2) :
    (setProj g r s).lift k l = Matrix.diagonal (fun i : Alphabet g r => if i.1 = s then 1 else 0) := by
  apply Matrix.ext
  intro x y
  by_cases hx : x.1 = s
  · have he : (setProj g r s).matrix x y = (Numerical.unit g r).matrix x y := by
      simp only [Numerical.matrix,Matrix.of_apply,setProj,Numerical.unit,if_pos hx]
      rfl
    rw [Numerical.lift,Matrix.of_apply,he,Numerical.unit_matrix]
    simp [Matrix.diagonal_apply,Matrix.one_apply,ite_smul,hx]
  · simp [Numerical.lift,Numerical.matrix,setProj,hx,Matrix.diagonal_apply]

def rowSet (t : Bool) : Fin 2 := if t then 0 else 1

def colSet (t : Bool) : Fin 2 := if t then 1 else 0

theorem compressed_entry (t : Bool) (M : Form k l g r) (x y : Alphabet g r) :
    ((setProj g r (rowSet t)).lift k l * pinchForm M * (setProj g r (colSet t)).lift k l) x y =
      if blockOK false t (x.1,y.1) ∧ x.2.1 = y.2.1 then M x y else 0 := by
  rw [setProj_lift,setProj_lift,Matrix.mul_diagonal,Matrix.diagonal_mul]
  have hb : blockOK false t (x.1,y.1) ↔ (x.1 = rowSet t ∧ y.1 = colSet t) := by
    cases t <;> simp [blockOK,rowSet,colSet]
  simp only [hb]
  by_cases hi : x.1 = rowSet t <;> by_cases hj : y.1 = colSet t <;>
    simp [pinchForm,hi,hj]

set_option maxHeartbeats 850000

/-- Oriented coordinates and coefficient of the field commutator in (H.3). -/
theorem field_derivative_exact (k l : ℕ) (p : Pulse g r) (q t h : Bool) :
    ad (p.H k l) (fieldForm k l g r q t h) =
      fieldCoeff p q t h • ((setProj g r (rowSet t)).lift k l * pinchForm (T' k l p) *
        (setProj g r (colSet t)).lift k l) := by
  apply Matrix.ext
  intro x y
  rw [ad,Matrix.of_apply,fieldForm,Matrix.of_apply,Matrix.smul_apply,compressed_entry]
  by_cases hc : blockOK false t (x.1,y.1) ∧ x.2.1 = y.2.1
  · rw [if_pos hc,if_pos hc]
    rcases x with ⟨i,a,b⟩
    rcases y with ⟨j,c,d⟩
    cases t <;> simp [blockOK] at hc
    · obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hc
      exact field_response k l p q false (h,a,b,d)
    · obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hc
      exact field_response k l p q true (h,a,d,b)
  · rw [if_neg hc,if_neg hc,smul_zero]
    simp [bracket]

/-- A field derivative contributes at most one pinched data term. -/
theorem field_derivative (k l : ℕ) (p : Pulse g r) (hp : ‖p.phase‖ ≤ 1) (q t h : Bool) :
    ∃ (c : ℂ) (A B : Numerical g r), ‖c‖ ≤ 1 ∧
      ad (p.H k l) (fieldForm k l g r q t h) =
        c • (A.lift k l * pinchForm (T' k l p) * B.lift k l) :=
  ⟨fieldCoeff p q t h, setProj g r (rowSet t), setProj g r (colSet t),
    fieldCoeff_bound p hp q t h,field_derivative_exact k l p q t h⟩

/-- The positions of the pulse, and both quadratures of the inactive
array, are stationary in this commutator. -/
theorem field_stationary (k l : ℕ) (p : Pulse g r) (q t h : Bool)
    (hfixed : p.momentum = q ∨ h ≠ p.array) :
    ad (p.H k l) (fieldForm k l g r q t h) = 0 := by
  rw [field_derivative_exact]
  rcases hfixed with he|he
  · simp [fieldCoeff,he]
  · simp [fieldCoeff,he]

/-- Heisenberg generator of the conjugate field, with signs as in (H.3). -/
theorem field_conjugate (k l : ℕ) (p : Pulse g r) (t : Bool) :
    Complex.I • ad (p.H k l) (fieldForm k l g r (!p.momentum) t p.array) =
      (if p.momentum then (if t then p.phase else star p.phase)
       else -(if t then p.phase else star p.phase)) •
       ((setProj g r (rowSet t)).lift k l * pinchForm (T' k l p) *
        (setProj g r (colSet t)).lift k l) := by
  rw [field_derivative_exact,smul_smul]
  congr 1
  cases he : p.momentum <;> cases t <;> simp [fieldCoeff,he,orientation,mul_left_comm Complex.I,
    Complex.I_mul_I]

end FourierSchur.HaarExpand

end
end

-- Haar Expand Sum
section

/-! # Lemma 7.4. Finite expansions in the admissible matrix products

The coefficients are estimated in absolute sum. The degree and the
number of exposed data factors are certified separately for every
summand. Different summands may have different expansion lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.HaarExpand
open HaarLoops Finset
open scoped Classical
variable {k l g r d u n v : ℕ} {dual : Bool} {A B : ℝ}
  {X Y : Form k l g r}

/-- Charging each summand at least one gives a simultaneous estimate
of the number of summands and of the absolute coefficient sum. -/
def charge (c : ℂ) : ℝ := max 1 ‖c‖

theorem charge_one : charge 1 = 1 := by simp [charge]

theorem charge_nonneg (c : ℂ) : 0 ≤ charge c :=
  (norm_nonneg c).trans (le_max_right _ _)

theorem charge_mul (c z : ℂ) : charge (c*z) ≤ charge c * charge z := by
  unfold charge
  rw [norm_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (charge_nonneg c))

def Expanded (dual : Bool) (d u : ℕ) (B : ℝ) (X : Form k l g r) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (P : I → Formula dual k l g r) (z : I → ℂ),
    X = ∑ i, z i • (P i).M ∧ (∑ i, charge (z i)) ≤ B ∧
    ∀ i, (P i).degree ≤ d ∧ (P i).exposed ≤ u

namespace Expanded

theorem single (h : Product dual d u X) : Expanded dual d u 1 X := by
  refine ⟨Unit,inferInstance,fun _ => ⟨d,u,X,h⟩,fun _ => 1,?_⟩
  simp [charge_one]

theorem zero (h : 0 ≤ B) : Expanded dual d u B (0 : Form k l g r) := by
  refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,?_⟩
  simp [h]

theorem mono (h : Expanded dual d u A X) (hd : d ≤ n) (hu : u ≤ v) (ha : A ≤ B) :
    Expanded dual n v B X := by
  obtain ⟨I,hI,P,z,hx,hz,hp⟩ := h
  exact ⟨I,hI,P,z,hx,hz.trans ha,fun i => ⟨(hp i).1.trans hd,(hp i).2.trans hu⟩⟩

theorem add (hx : Expanded dual d u A X) (hy : Expanded dual d u B Y) :
    Expanded dual d u (A+B) (X+Y) := by
  obtain ⟨I,hI,P,z,rfl,hz,hp⟩ := hx
  obtain ⟨J,hJ,Q,w,rfl,hw,hq⟩ := hy
  refine ⟨I ⊕ J,inferInstance,Sum.elim P Q,Sum.elim z w,?_,?_,?_⟩
  · rw [Fintype.sum_sum_type]
    rfl
  · rw [Fintype.sum_sum_type]
    exact add_le_add hz hw
  · rintro (i|j)
    · exact hp i
    · exact hq j

theorem smul (hx : Expanded dual d u A X) (c : ℂ) :
    Expanded dual d u (charge c*A) (c • X) := by
  obtain ⟨I,hI,P,z,rfl,hz,hp⟩ := hx
  refine ⟨I,hI,P,fun i => c*z i,?_,?_,hp⟩
  · simp only [smul_sum,smul_smul]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (charge_nonneg c))
    rw [Finset.mul_sum]
    exact sum_le_sum fun _ _ => charge_mul _ _

theorem sub (hx : Expanded dual d u A X) (hy : Expanded dual d u B Y) :
    Expanded dual d u (A+B) (X-Y) := by
  have hh := hx.add (hy.smul (-1))
  have hn : (-1:ℂ) • Y = -Y := neg_one_smul ℂ Y
  rw [hn,show charge (-1) = 1 by simp [charge],one_mul,← sub_eq_add_neg] at hh
  exact hh

theorem mul (hx : Expanded dual d u A X) (hy : Expanded dual n v B Y) :
    Expanded dual (d+n) (u+v) (A*B) (X*Y) := by
  obtain ⟨I,hI,P,z,rfl,hz,hp⟩ := hx
  obtain ⟨J,hJ,Q,w,rfl,hw,hq⟩ := hy
  refine ⟨I × J,inferInstance,fun i => (P i.1).times (Q i.2),fun i => z i.1 * w i.2,?_,?_,?_⟩
  · rw [Fintype.sum_prod_type,Finset.sum_mul]
    exact sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun j _ => by
        rw [smul_mul_assoc,mul_smul_comm,smul_smul]
        rfl
  · rw [Fintype.sum_prod_type]
    refine le_trans ?_ (mul_le_mul hz hw (sum_nonneg fun _ _ => charge_nonneg _)
      ((sum_nonneg fun _ _ => charge_nonneg _).trans hz))
    rw [Finset.sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    exact sum_le_sum fun _ _ => charge_mul _ _
  · rintro ⟨i,j⟩
    exact ⟨Nat.add_le_add (hp i).1 (hq j).1,Nat.add_le_add (hp i).2 (hq j).2⟩

theorem pin (hx : Expanded dual d u A X) (hu : u ≤ 1) :
    Expanded dual d 0 A (pinchForm X) := by
  obtain ⟨I,hI,P,z,rfl,hz,hp⟩ := hx
  refine ⟨I,hI,fun i => (P i).pin ((hp i).2.trans hu),z,?_,hz,fun i => ⟨(hp i).1,le_rfl⟩⟩
  apply Matrix.ext
  intro i j
  by_cases e : i.2.1 = j.2.1 <;>
    simp [Formula.pin,pinchForm,Matrix.sum_apply,Matrix.smul_apply,e]

theorem power (hx : Expanded dual d 0 A X) (m : ℕ) :
    Expanded dual (d*m) 0 (A^m) (X^m) := by
  induction m with
  | zero =>
    rw [pow_zero,pow_zero,mul_zero]
    exact single (Product.empty _)
  | succ m ih =>
    rw [pow_succ,pow_succ,Nat.mul_succ]
    exact ih.mul hx

theorem bind (hx : Expanded dual d u A X) (f : Form k l g r →ₗ[ℂ] Form k l g r)
    (hB : 0 ≤ B)
    (h : ∀ P : Formula dual k l g r, P.degree ≤ d → P.exposed ≤ u →
      Expanded dual n v B (f P.M)) : Expanded dual n v (A*B) (f X) := by
  obtain ⟨I,hI,P,z,rfl,hz,hp⟩ := hx
  have ht (i : I) := h (P i) (hp i).1 (hp i).2
  unfold Expanded at ht
  choose J hJ Q w he hw hq using ht
  let _ : ∀ i, Fintype (J i) := hJ
  refine ⟨Σ i, J i,inferInstance,fun ij => Q ij.1 ij.2,fun ij => z ij.1 * w ij.1 ij.2,
    ?_,?_,fun ij => hq ij.1 ij.2⟩
  · rw [map_sum,Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => by simp only [map_smul,he,smul_sum,smul_smul]
  · rw [Fintype.sum_sigma]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hz hB)
    rw [Finset.sum_mul]
    refine sum_le_sum fun i _ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw i) (charge_nonneg _))
    rw [Finset.mul_sum]
    exact sum_le_sum fun _ _ => charge_mul _ _

end Expanded
end FourierSchur.HaarExpand

end

/-! # Lemma 7.4. Differentiating products on the invariant domain

The Leibniz rule pays four units of coefficient mass per nonnumerical
factor. The pinching rule resets exposure and does not change the
absolute coefficient sum. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.HaarExpand
open HaarLoops HaarPulse Finset
open Collective (bracket)
open scoped Classical
variable {k l g r d u : ℕ} {dual : Bool} {A : ℝ} {X : Form k l g r}
  {H Y : Module.End ℂ (Register k l g r)}

structure Allowed (dual : Bool) (p : Pulse g r) : Prop where
  common : p.dual = dual
  phase : ‖p.phase‖ ≤ 1
  numerical : ∃ N : Numerical g r,
    ∀ i j, p.change.val (letterIndex i) (letterIndex j) = N.matrix i j

theorem Allowed.nums {p : Pulse g r} (h : Allowed dual p) (k l : ℕ) :
    Product dual 0 0 (U k l p) ∧ Product dual 0 0 (V k l p) := by
  obtain ⟨N,hn⟩ := h.numerical
  have he : U k l p = N.lift k l := by
    apply Matrix.ext
    intro i j
    simp only [U,Numerical.lift,Matrix.of_apply,hn]
  have hf : V k l p = N.dagger.lift k l := by
    apply Matrix.ext
    intro i j
    simp only [V,Numerical.lift,Matrix.of_apply,hn,Numerical.dagger_matrix,
      Matrix.conjTranspose_apply]
  rw [he,hf]
  exact ⟨.numerical _,.numerical _⟩

def adMap (H : Module.End ℂ (Register k l g r)) :
    Form k l g r →ₗ[ℂ] Form k l g r where
  toFun := ad H
  map_add' X Y := by
    apply Matrix.ext
    intro i j
    simp only [ad,Matrix.add_apply,Matrix.of_apply,bracket,mul_add,add_mul]
    abel
  map_smul' c X := by
    apply Matrix.ext
    intro i j
    simp only [ad,Matrix.smul_apply,Matrix.of_apply,bracket,smul_mul_assoc,
      mul_smul_comm,smul_sub,RingHom.id_apply]

theorem ad_numerical (H : Module.End ℂ (Register k l g r)) (N : Numerical g r) :
    ad H (N.lift k l) = 0 := by
  apply Matrix.ext
  intro i j
  simp [ad,Numerical.lift,bracket]

theorem ad_mul (H : Module.End ℂ (Register k l g r)) (X Y : Form k l g r) :
    ad H (X*Y) = ad H X * Y + X * ad H Y := by
  apply Matrix.ext
  intro i j
  simp only [ad,Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply,
    Collective.bracket_sum_right,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  unfold bracket
  simp only [sub_mul,mul_sub,mul_assoc,sub_add_sub_cancel]

theorem ad_pinch (H : Module.End ℂ (Register k l g r)) (X : Form k l g r) :
    ad H (pinchForm X) = pinchForm (ad H X) := by
  apply Matrix.ext
  intro i j
  by_cases e : i.2.1 = j.2.1 <;> simp [ad,pinchForm,bracket,e]

theorem ad_trace (H : Module.End ℂ (Register k l g r)) (X : Form k l g r) :
    bracket H X.trace = (ad H X).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Collective.bracket_sum_right,ad,Matrix.of_apply]

theorem H_trace [NeZero r] (k l : ℕ) (p : Pulse g r) :
    p.H k l = (r:ℂ) • (dataForm k l g r p.dual p.which * W k l p).trace := by
  rw [Pulse.H,Collective.J,Finset.sum_comm,← (alphabet g r).sum_comp]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [← (alphabet g r).sum_comp]
  apply sum_congr rfl
  intro j _
  rw [data_entry,← (product_map _ _).1,map_one,mul_one,map_smul,
    smul_mul_assoc,smul_smul,mul_inv_cancel₀ (by exact_mod_cast (NeZero.ne r)),one_smul]
  rfl

theorem pinch_power (X : Form k l g r) (n : ℕ) :
    pinchForm ((pinchForm X)^n) = (pinchForm X)^n := by
  induction n with
  | zero =>
    rw [pow_zero]
    apply Matrix.ext
    intro i j
    rw [pinchForm,Matrix.of_apply,Matrix.one_apply]
    by_cases he : i = j
    · subst i
      simp
    · simp [he]
  | succ n ih =>
    rw [pow_succ]
    apply Matrix.ext
    intro i j
    rw [pinchForm,Matrix.of_apply]
    by_cases h : i.2.1 = j.2.1
    · rw [if_pos h]
    rw [if_neg h,Matrix.mul_apply]
    symm
    refine sum_eq_zero fun a _ => ?_
    by_cases he : a.2.1 = j.2.1
    · have hf : i.2.1 ≠ a.2.1 := fun e => h (e.trans he)
      have ht := congrArg (fun M => M i a) ih
      rw [pinchForm,Matrix.of_apply,if_neg hf] at ht
      rw [← ht,zero_mul]
    · rw [show pinchForm X a j = 0 from if_neg he,mul_zero]

theorem pinch_trace (X Y : Form k l g r) :
    (pinchForm X * Y).trace = (X * pinchForm Y).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases he : i.2.1 = j.2.1
  · simp [pinchForm,he]
  · simp [pinchForm,he,Ne.symm he]

theorem reduce_trace (X : Form k l g r) (n : ℕ) :
    ((pinchForm X)^(n+1)).trace = (X * (pinchForm X)^n).trace := by
  rw [pow_succ',pinch_trace,pinch_power]

structure Rules (dual : Bool) (H : Module.End ℂ (Register k l g r)) : Prop where
  data : ∀ w, Expanded dual 2 1 4 (ad H (dataForm k l g r dual w))
  field : ∀ q t h, Expanded dual 2 0 4 (ad H (fieldForm k l g r q t h))

theorem Rules.product (hr : Rules dual H) (hx : Product dual d u X) :
    Expanded dual (d+1) u (4*d) (ad H X) := by
  induction hx with
  | numerical N =>
    rw [ad_numerical]
    exact Expanded.zero (by simp)
  | data w => simpa using hr.data w
  | field q t h => simpa using hr.field q t h
  | @mul d u n v X Y hx hy ihx ihy =>
    have a : Expanded dual (d+n+1) (u+v) (4*d) (ad H X * Y) := by
      simpa only [Nat.add_right_comm d 1 n,mul_one] using ihx.mul (Expanded.single hy)
    have b : Expanded dual (d+n+1) (u+v) (4*n) (X * ad H Y) := by
      simpa only [← Nat.add_assoc,one_mul] using (Expanded.single hx).mul ihy
    rw [ad_mul,Nat.cast_add,mul_add]
    exact a.add b
  | pinch _ hu ih =>
    rw [ad_pinch]
    exact ih.pin hu

theorem Rules.derive (hr : Rules dual H) (hx : Expanded dual d u A X) :
    Expanded dual (d+1) u (A*(4*d)) (ad H X) := by
  refine hx.bind (adMap H) (by positivity) ?_
  intro P hd hu
  exact (hr.product P.valid).mono (Nat.succ_le_succ hd) hu
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by norm_num))

def Traces (dual : Bool) (d u : ℕ) (A : ℝ)
    (Y : Module.End ℂ (Register k l g r)) : Prop :=
  ∃ X, Expanded dual d u A (k:=k) (l:=l) (g:=g) (r:=r) X ∧ Y = X.trace

theorem Traces.derive (hy : Traces dual d u A Y) (hr : Rules dual H) :
    Traces dual (d+1) u (A*(4*d)) (bracket H Y) := by
  obtain ⟨X,hx,rfl⟩ := hy
  exact ⟨ad H X,hr.derive hx,ad_trace H X⟩

theorem Traces.cardinal (hy : Traces dual d u A Y) :
    ∃ (I : Type) (_ : Fintype I) (P : I → Formula dual k l g r) (z : I → ℂ),
      Y = ∑ i, z i • (P i).M.trace ∧ (Fintype.card I:ℝ) ≤ A ∧ (∑ i, ‖z i‖) ≤ A ∧
      ∀ i, (P i).degree ≤ d ∧ (P i).exposed ≤ u := by
  obtain ⟨X,⟨I,hI,P,z,hx,hz,hp⟩,rfl⟩ := hy
  refine ⟨I,hI,P,z,by rw [hx,Matrix.trace_sum]; simp only [Matrix.trace_smul],?_,?_,hp⟩
  · have hi : (∑ _ : I, (1:ℝ)) ≤ A :=
      le_trans (sum_le_sum fun _ _ => le_max_left _ _) hz
    simpa using hi
  · exact le_trans (sum_le_sum fun _ _ => le_max_right _ _) hz

theorem Traces.expansion (hy : Traces dual d u A Y) :
    ∃ (I : Type) (_ : Fintype I) (P : I → Formula dual k l g r) (z : I → ℂ),
      Y = ∑ i, z i • (P i).M.trace ∧ (∑ i, ‖z i‖) ≤ A ∧
      ∀ i, (P i).degree ≤ d ∧ (P i).exposed ≤ u := by
  obtain ⟨I,hI,P,z,he,_,hz,hp⟩ := hy.cardinal
  exact ⟨I,hI,P,z,he,hz,hp⟩

end FourierSchur.HaarExpand

end
end

-- Haar Flow Poly
section

/-! # Appendix H.3. Finite weighted polynomials of matrix expressions

The support is indexed. Repeated occurrences need no decidable equality
on operators and evaluation drops all degrees above the cutoff.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.HaarFlow
open HaarLoops Finset
open scoped Classical
variable {g r k l m u v d e : ℕ} {dual : Bool}

structure Poly (dual : Bool) (k l g r : ℕ) where
  I : Type
  finite : Fintype I
  c : I → ℂ
  term : I → Formula dual k l g r

attribute [instance] Poly.finite

namespace Poly
variable (P Q S : Poly dual k l g r) (R : ℝ)

abbrev atom (p : Formula dual k l g r) : Poly dual k l g r :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => p⟩

abbrev empty (dual : Bool) (k l g r : ℕ) : Poly dual k l g r :=
  atom ⟨0,0,1,Product.empty dual⟩

abbrev numerical (dual : Bool) (k l : ℕ) (A : Numerical g r) : Poly dual k l g r :=
  atom ⟨0,0,A.lift k l,.numerical A⟩

abbrev times : Poly dual k l g r where
  I := P.I × Q.I
  finite := inferInstance
  c i := P.c i.1 * Q.c i.2
  term i := (P.term i.1).times (Q.term i.2)

abbrev add (P Q : Poly dual k l g r) : Poly dual k l g r where
  I := P.I ⊕ Q.I
  finite := inferInstance
  c := Sum.elim P.c Q.c
  term := Sum.elim P.term Q.term

abbrev scale (z : ℂ) (P : Poly dual k l g r) : Poly dual k l g r :=
  {P with c := fun i => z * P.c i}

abbrev collect {J : Type} [Fintype J] (F : J → Poly dual k l g r) : Poly dual k l g r where
  I := Σ j, (F j).I
  finite := inferInstance
  c i := (F i.1).c i.2
  term i := (F i.1).term i.2

def mass : ℝ := Formula.mass P.term P.c R

def value (m : ℕ) : Form k l g r :=
  ∑ i, if (P.term i).degree ≤ m then P.c i • (P.term i).M else 0

def Order (d u : ℕ) : Prop := ∀ i, d ≤ (P.term i).degree ∧ (P.term i).exposed = u

abbrev pin (h : P.Order d 1) : Poly dual k l g r :=
  {P with term := fun i => (P.term i).pin (h i).2.le}

theorem atom_order (p : Formula dual k l g r) :
    (atom p).Order p.degree p.exposed := fun _ => ⟨le_rfl,rfl⟩

theorem empty_order : (empty dual k l g r).Order 0 0 := fun _ => ⟨le_rfl,rfl⟩

theorem numerical_order (A : Numerical g r) :
    (numerical dual k l A).Order 0 0 := fun _ => ⟨le_rfl,rfl⟩

theorem Order.times {P Q : Poly dual k l g r} (h : P.Order d u) (h' : Q.Order e v) :
    (P.times Q).Order (d+e) (u+v) := by
  intro i
  exact ⟨Nat.add_le_add (h i.1).1 (h' i.2).1,congrArg₂ Nat.add (h i.1).2 (h' i.2).2⟩

theorem Order.scale {P : Poly dual k l g r} (h : P.Order d u) (z : ℂ) :
    (scale z P).Order d u := h

theorem Order.add {P Q : Poly dual k l g r} (h : P.Order d u) (h' : Q.Order d u) :
    (P.add Q).Order d u := by
  rintro (i|i)
  · exact h i
  · exact h' i

theorem Order.collect {J : Type} [Fintype J] {F : J → Poly dual k l g r}
    (h : ∀ j, (F j).Order d u) : (Poly.collect F).Order d u :=
  fun i => h i.1 i.2

theorem Order.weaken {P : Poly dual k l g r} (h : P.Order d u) (he : e ≤ d) :
    P.Order e u := fun i => ⟨he.trans (h i).1,(h i).2⟩

theorem Order.pin {P : Poly dual k l g r} (h : P.Order d 1) :
    (P.pin h).Order d 0 := fun i => ⟨(h i).1,rfl⟩

theorem mass_nonneg (hR : 0 ≤ R) : 0 ≤ P.mass R := by
  unfold mass Formula.mass Formula.weight
  exact sum_nonneg fun _ _ => by positivity

theorem atom_mass (p : Formula dual k l g r) : (atom p).mass R = p.weight R := by
  simp [mass,Formula.mass,atom]

theorem empty_mass : (empty dual k l g r).mass R = 1 := by
  rw [empty,atom_mass]
  simp [Formula.weight]

theorem numerical_mass (A : Numerical g r) : (numerical dual k l A).mass R = 1 := by
  rw [numerical,atom_mass]
  simp [Formula.weight]

theorem mass_times : (P.times Q).mass R = P.mass R * Q.mass R := by
  simp only [mass,Formula.mass,times,Fintype.sum_prod_type,norm_mul,Formula.times_weight]
  rw [sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem mass_add : (P.add Q).mass R = P.mass R + Q.mass R := by
  simp only [mass,Formula.mass,add,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem mass_scale (z : ℂ) : (scale z P).mass R = ‖z‖ * P.mass R := by
  simp only [mass,Formula.mass,scale,norm_mul,mul_sum,mul_assoc]

theorem mass_collect {J : Type} [Fintype J] (F : J → Poly dual k l g r) :
    (collect F).mass R = ∑ j, (F j).mass R := by
  simp only [mass,Formula.mass,collect,Fintype.sum_sigma]

theorem mass_pin (h : P.Order d 1) : P.mass R = g * (P.pin h).mass R := by
  simp only [mass,Formula.mass,pin,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Formula.pin_weight _ (h i).2,mul_left_comm ‖P.c i‖]

theorem value_zero (h : P.Order d u) (hd : m < d) : P.value m = 0 := by
  apply sum_eq_zero
  intro i _
  exact if_neg (not_le.mpr (hd.trans_le (h i).1))

theorem value_atom (p : Formula dual k l g r) :
    (atom p).value m = if p.degree ≤ m then p.M else 0 := by
  simp [atom,value]

theorem value_empty : (empty dual k l g r).value m = 1 := by
  simp [empty,value_atom]

theorem value_add : (P.add Q).value m = P.value m + Q.value m := by
  simp only [value,add,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rfl

theorem value_scale (z : ℂ) : (scale z P).value m = z • P.value m := by
  simp only [value,scale,smul_sum]
  exact sum_congr rfl fun i _ => by split <;> simp [smul_smul]

theorem value_times_add :
    ((P.add Q).times S).value m = (P.times S).value m + (Q.times S).value m := by
  simp only [value,times,add,Fintype.sum_prod_type,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rfl

theorem value_times_scale (z : ℂ) :
    ((scale z P).times Q).value m = z • (P.times Q).value m := by
  simp only [value,times,scale,smul_sum,mul_assoc]
  exact sum_congr rfl fun i _ => by split <;> simp [smul_smul]

theorem value_times_collect {J : Type} [Fintype J] (F : J → Poly dual k l g r) :
    ((collect F).times P).value m = ∑ j, ((F j).times P).value m := by
  simp only [value,times,collect,Fintype.sum_prod_type,Fintype.sum_sigma]

theorem value_assoc :
    ((P.times Q).times S).value m = (P.times (Q.times S)).value m := by
  simp only [value,times,Formula.times,Fintype.sum_prod_type,add_assoc,mul_assoc]
  rfl

theorem value_left_empty :
    ((empty dual k l g r).times P).value m = P.value m := by
  simp [value,empty,times,Formula.times,atom,Fintype.sum_prod_type]

theorem value_left_numerical (A : Numerical g r) :
    ((numerical dual k l A).times P).value m = A.lift k l * P.value m := by
  simp [value,numerical,times,Formula.times,atom,Fintype.sum_prod_type,mul_sum,
    mul_ite]

end Poly
end FourierSchur.HaarFlow

end
end

-- Fock Unitary Pulse
section

/-! # Equation (7.4) and Appendix H.3. Genuine pulse groups

The data and the infinitely many occupation levels are combined in the
completion of the finite-occupation tensor product. Both signs are
explicit in the respective skew generators.
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 165000
noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
namespace FourierSchur.HaarPulse
open FockUnitary HaarLoops HaarQuadrature HaarTrace Finset
attribute [local instance 9000] space_complete
abbrev invariantInner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : Family E) : InnerProductSpace ℂ F.V := inferInstance

attribute [local instance 9000] invariantInner
variable {g r : ℕ}

namespace Pulse
variable (p : Pulse g r) (k l : ℕ)

def physicalH : Module.End ℂ (W k l g r) := (family k l g r).lift (p.hOp k l)
def physicalZ : Module.End ℂ (ZSpace k l g r) := (family k l g r).matrix (p.zOp k l)

theorem physicalH_eq :
    p.physicalH k l = (-Complex.I) • (family k l g r).lift (p.H_ready k l).op := by
  rw [physicalH,hOp,map_smul]

theorem physicalZ_eq :
    p.physicalZ k l = FockUnitary.matrix (fun i j : Alphabet g r =>
      Complex.I • (family k l g r).lift (p.Z_ready k l (letterIndex i) (letterIndex j)).op) := by
  simp only [physicalZ,Family.matrix,zOp,map_smul]

def groupH : Flow (E := W k l g r) (p.physicalH k l) :=
  (family k l g r).flow (p.hOp k l) (p.hOp_ready k l) (p.hOp_skew k l)

def groupZ : Flow (E := ZSpace k l g r) (p.physicalZ k l) :=
  (family k l g r).matrixFlow (p.zOp k l) (p.zOp_ready k l) (p.zOp_skew k l)

theorem groupH_post (P : (family k l g r).poly) (x : W k l g r) (t : ℝ) :
    HasDerivAt (fun s => (family k l g r).lift P ((p.groupH k l).U s x))
      ((family k l g r).lift P (p.physicalH k l ((p.groupH k l).U t x))) t :=
  (family k l g r).flow_post (p.hOp k l) (p.hOp_ready k l) (p.hOp_skew k l) P x t

theorem groupZ_post (P : (family k l g r).poly) (x : ZSpace k l g r)
    (i : Alphabet g r) (t : ℝ) :
    HasDerivAt (fun s => (family k l g r).lift P ((p.groupZ k l).U s x i))
      ((family k l g r).lift P (p.physicalZ k l ((p.groupZ k l).U t x) i)) t :=
  (family k l g r).matrix_post (p.zOp k l) (p.zOp_ready k l) (p.zOp_skew k l) P x i t

theorem groupH_initial (x : D k l g r) :
    HasDerivAt (fun t => (p.groupH k l).U t ((family k l g r).incl x))
      ((family k l g r).incl ((-Complex.I) • p.H k l x)) 0 := by
  have h := (p.groupH k l).deriv ((family k l g r).incl x) 0
  rw [(p.groupH k l).zero] at h
  have he : p.physicalH k l ((family k l g r).incl x) =
      (family k l g r).incl ((-Complex.I) • p.H k l x) :=
    (family k l g r).lift_incl (p.hOp k l) x
  rw [he] at h
  exact h

theorem W_dense (k l g r : ℕ) : DenseRange (family k l g r).space.subtypeₗᵢ := by
  intro x
  refine closure_mono ?_ (UniformSpace.Completion.denseRange_coe x)
  rintro _ ⟨v,rfl⟩
  exact ⟨(family k l g r).incl v,rfl⟩

end Pulse
end FourierSchur.HaarPulse

end
end

-- Haar Dynamics Kernel
section

/-! # Equation (H.3). Polynomial identities on the common invariant domain -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse
attribute [local instance 9000] space_complete

abbrev Packet (k l g r : ℕ) := Matrix (Alphabet g r) (Alphabet g r) (family k l g r).poly

variable {g r : ℕ} (k l : ℕ) (p : Pulse g r)

def hPacket : Packet k l g r :=
  Matrix.scalar (Alphabet g r) ((-Complex.I) • (p.H_ready k l).op)
def zPacket : Packet k l g r :=
  Matrix.of fun i j => Complex.I • (p.Z_ready k l (letterIndex i) (letterIndex j)).op
def tPacket : Packet k l g r :=
  Matrix.of fun i j => (p.T_ready k l (letterIndex i) (letterIndex j)).op
def data := up (family k l g r) (tPacket k l p)

theorem down_z : down (family k l g r) (zPacket k l p) = Complex.I • HaarExpand.Z k l p := by
  apply Matrix.ext
  intro i j
  rfl

theorem down_t : down (family k l g r) (tPacket k l p) = HaarExpand.T' k l p := by
  apply Matrix.ext
  intro i j
  rfl

theorem response_aux {R : Type} [Ring R] [Algebra ℂ R] (X H : R) :
    X * ((-Complex.I) • H) - ((-Complex.I) • H) * X =
      Complex.I • Collective.bracket H X := by
  rw [Collective.bracket,mul_smul_comm,smul_mul_assoc,neg_smul,neg_smul,smul_sub]
  abel

theorem response_down {D I : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] (F : Family D)
    (H : F.poly) (M : Matrix I I F.poly) :
    down F (M * Matrix.scalar I ((-Complex.I) • H) - Matrix.scalar I ((-Complex.I) • H) * M) =
      Complex.I • Matrix.of (fun i j => Collective.bracket H.val (down F M i j)) := by
  rw [map_sub,map_mul,map_mul,down_scalar]
  apply Matrix.ext
  intro i j
  rw [Matrix.sub_apply,Matrix.scalar_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Matrix.smul_apply,Matrix.of_apply]
  exact response_aux _ H.val

theorem response (M : Packet k l g r) :
    down (family k l g r) (M * hPacket k l p - hPacket k l p * M) =
      Complex.I • HaarExpand.ad (p.H k l) (down (family k l g r) M) :=
  response_down (family k l g r) (p.H_ready k l).op M

theorem z_commutes :
    zPacket k l p * hPacket k l p = hPacket k l p * zPacket k l p := by
  apply sub_eq_zero.mp
  apply down_injective (family k l g r)
  rw [response,down_z,map_zero]
  have h : HaarExpand.ad (p.H k l) (Complex.I • HaarExpand.Z k l p) = 0 := by
    apply Matrix.ext
    intro i j
    rw [HaarExpand.ad,Matrix.of_apply,Matrix.smul_apply,HaarExpand.Z,HaarExpand.lift,
      Matrix.of_apply,Matrix.zero_apply,Collective.bracket,mul_smul_comm,smul_mul_assoc,
      sub_eq_zero,sub_eq_zero.mp (p.fixed_Z k l (letterIndex i) (letterIndex j))]
  rw [h,smul_zero]

theorem t_commutes :
    tPacket k l p * (zPacket k l p - hPacket k l p) =
    (zPacket k l p - hPacket k l p) * tPacket k l p := by
  have h : HaarExpand.ad (p.H k l) (HaarExpand.T' k l p) =
      HaarExpand.T' k l p * HaarExpand.Z k l p - HaarExpand.Z k l p * HaarExpand.T' k l p := by
    unfold HaarExpand.T' HaarExpand.Z
    rw [← HaarExpand.lift_compose,← HaarExpand.lift_compose]
    exact Matrix.ext fun i j => p.data_deriv k l (letterIndex i) (letterIndex j)
  have he : tPacket k l p * hPacket k l p - hPacket k l p * tPacket k l p =
      tPacket k l p * zPacket k l p - zPacket k l p * tPacket k l p := by
    apply down_injective (family k l g r)
    rw [response,map_sub,map_mul,map_mul,down_t,down_z,h,mul_smul_comm,smul_mul_assoc,smul_sub]
  rw [mul_sub,sub_mul]
  rw [sub_eq_sub_iff_add_eq_add] at he ⊢
  exact he.symm.trans (add_comm _ _)

theorem data_continuous : Continuous (run (family k l g r) (tPacket k l p)) := by
  apply continuous_run (family k l g r) (tPacket k l p)
  intro i j
  let U := (r:ℂ)⁻¹ • p.inBasis k l (letterIndex j) (letterIndex i)
  refine ⟨‖U‖,fun x => ?_⟩
  have h := map_bound g r U x
  unfold U at h
  rw [map_smul] at h
  exact h

end FourierSchur.HaarDynamics

end
end

-- Haar Expand Lift
section

/-! # Transport of the trace expansion to the common invariant domain

The same polynomial in the generators acts on finite data and on the
invariant domain of the unitary groups. Since the lift is an algebra
homomorphism, no change of degree, coefficients, or exposure occurs.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur
open HaarLoops HaarPulse Finset
open scoped Classical
variable {g r k l d u b v : ℕ} {dual : Bool} {X Y : Form k l g r}
namespace HaarLoops

theorem dataForm_ready (k l g r : ℕ) (dual w : Bool) (i j : Alphabet g r) :
    (Pulse.family k l g r).Ready (dataForm k l g r dual w i j) := by
  rw [dataForm,Matrix.of_apply,← (product_map _ _).1,map_one,mul_one]
  exact data_ready g r _

theorem fieldForm_ready (k l g r : ℕ) (q t a : Bool) (i j : Alphabet g r) :
    (Pulse.family k l g r).Ready (fieldForm k l g r q t a i j) := by
  rw [fieldForm,Matrix.of_apply,HaarExpand.field_coordinate]
  split
  · exact entry_ready _ _ _ _
  · exact ready_zero _

theorem Product.mem_poly (hx : Product dual d u X) (i j : Alphabet g r) :
    X i j ∈ (Pulse.family k l g r).poly := by
  induction hx generalizing i j with
  | numerical A => exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) (A.matrix i j)
  | data w => exact (dataForm_ready _ _ _ _ _ _ i j).mem
  | field q t h => exact (fieldForm_ready _ _ _ _ _ _ _ i j).mem
  | mul _ _ ha hb =>
    rw [Matrix.mul_apply]
    exact Subalgebra.sum_mem _ fun a _ => Subalgebra.mul_mem _ (ha i a) (hb a j)
  | pinch _ _ ih =>
    rw [pinchForm,Matrix.of_apply]
    split
    · exact ih i j
    · exact Subalgebra.zero_mem _

abbrev Lifted (k l g r : ℕ) :=
  Matrix (Alphabet g r) (Alphabet g r) (Module.End ℂ (Pulse.family k l g r).V)

abbrev Packed (k l g r : ℕ) :=
  Matrix (Alphabet g r) (Alphabet g r) (Pulse.family k l g r).poly

def Product.pack (hx : Product dual d u X) : Packed k l g r :=
  Matrix.of fun i j => ⟨X i j,hx.mem_poly i j⟩

def Product.lift (hx : Product dual d u X) : Lifted k l g r :=
  hx.pack.map (Pulse.family k l g r).lift

def Formula.pack (P : Formula dual k l g r) : Packed k l g r := P.valid.pack

def Formula.lift (P : Formula dual k l g r) : Lifted k l g r := P.valid.lift

theorem Product.lift_numerical (dual : Bool) (k l : ℕ) (N : Numerical g r) :
    (Product.numerical (dual:=dual) (k:=k) (l:=l) N).lift =
      (Matrix.of fun i j => N.matrix i j • 1 : Lifted k l g r) := by
  apply Matrix.ext
  intro i j
  exact (map_smul (Pulse.family k l g r).lift (N.matrix i j) 1).trans
    (congrArg (fun z => N.matrix i j • z) (map_one (Pulse.family k l g r).lift))

theorem Product.pack_mul (hx : Product dual d u X) (hy : Product dual b v Y) :
    (hx.mul hy).pack = hx.pack * hy.pack := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  apply Subtype.ext
  exact (map_sum (Pulse.family k l g r).poly.val (fun a => hx.pack i a * hy.pack a j) univ).symm

theorem Product.lift_mul (hx : Product dual d u X) (hy : Product dual b v Y) :
    (hx.mul hy).lift = hx.lift * hy.lift := by
  rw [Product.lift,hx.pack_mul hy]
  exact map_mul (Pulse.family k l g r).lift.mapMatrix hx.pack hy.pack

theorem Product.lift_pin (hx : Product dual d u X) (hu : u ≤ 1) :
    (hx.pinch hu).lift = Matrix.of fun i j =>
      if i.2.1 = j.2.1 then hx.lift i j else 0 := by
  apply Matrix.ext
  intro i j
  simp only [Product.lift,Matrix.map_apply,Matrix.of_apply]
  by_cases he : i.2.1 = j.2.1
  · rw [if_pos he]
    apply congrArg (Pulse.family k l g r).lift
    apply Subtype.ext
    exact if_pos he
  · rw [if_neg he,← map_zero (Pulse.family k l g r).lift]
    apply congrArg (Pulse.family k l g r).lift
    apply Subtype.ext
    exact if_neg he

theorem Product.trace_mem (hx : Product dual d u X) :
    X.trace ∈ (Pulse.family k l g r).poly :=
  Subalgebra.sum_mem _ fun i _ => hx.mem_poly i i

theorem Product.pack_trace (hx : Product dual d u X) :
    (⟨X.trace,hx.trace_mem⟩ : (Pulse.family k l g r).poly) = hx.pack.trace := by
  apply Subtype.ext
  exact (map_sum (Pulse.family k l g r).poly.val (fun i => hx.pack i i) univ).symm

theorem Product.lift_trace (hx : Product dual d u X) :
    (Pulse.family k l g r).lift ⟨X.trace,hx.trace_mem⟩ = hx.lift.trace := by
  rw [hx.pack_trace]
  simp only [Matrix.trace,Matrix.diag_apply,Product.lift,Matrix.map_apply,map_sum]

end HaarLoops

namespace HaarExpand
variable {A : ℝ} {T : Module.End ℂ (Register k l g r)}

theorem Traces.mem_poly (hy : Traces dual d u A T) :
    T ∈ (Pulse.family k l g r).poly := by
  obtain ⟨I,hI,P,z,he,_,_⟩ := hy.expansion
  rw [he]
  exact Subalgebra.sum_mem _ fun i _ =>
    Subalgebra.smul_mem _ (P i).valid.trace_mem (z i)

theorem Traces.expansion_lift (hy : Traces dual d u A T) :
    ∃ (I : Type) (_ : Fintype I) (P : I → Formula dual k l g r) (z : I → ℂ),
      (Pulse.family k l g r).lift ⟨T,hy.mem_poly⟩ = ∑ i, z i • (P i).lift.trace ∧
      (∑ i, ‖z i‖) ≤ A ∧ ∀ i, (P i).degree ≤ d ∧ (P i).exposed ≤ u := by
  obtain ⟨I,hI,P,z,he,hz,hp⟩ := hy.expansion
  refine ⟨I,hI,P,z,?_,hz,hp⟩
  have he' : (⟨T,hy.mem_poly⟩ : (Pulse.family k l g r).poly) =
      ∑ i, z i • (P i).pack.trace := by
    apply Subtype.ext
    refine he.trans (Eq.trans ?_ (map_sum (Pulse.family k l g r).poly.val
      (fun i => z i • (P i).pack.trace) univ).symm)
    refine sum_congr rfl fun i _ => ?_
    rw [Formula.pack,← Product.pack_trace]
    rfl
  rw [he',map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,Formula.pack,← Product.pack_trace,Product.lift_trace]
  rfl

end HaarExpand
end FourierSchur

end
end

-- Haar Expand
section

/-! # Lemma 7.4. Concrete commutators and even moments as bounded trace sums

The outermost pulse comes first in the list. With m generators the
absolute sum is at most r 4^m m!, the degree is at most m+1, and at
most one data occurrence remains exposed. The proof uses exact identities
of endomorphisms on the invariant algebraic domain.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.HaarExpand
open HaarLoops HaarPulse Finset
open scoped Classical
variable {k l g r : ℕ} {dual : Bool} {p : Pulse g r}

theorem Allowed.Z_bound (h : Allowed dual p) (k l : ℕ) :
    Expanded dual 1 0 2 (Z k l p) := by
  rw [Z_eq]
  have hw (t : Bool) : Expanded dual 1 0 1 (fieldForm k l g r p.momentum t p.array) :=
    Expanded.single (.field _ _ _)
  refine (((hw false).smul p.phase).add ((hw true).smul (star p.phase))).mono le_rfl le_rfl ?_
  simp only [charge,norm_star,max_eq_left h.phase]
  norm_num

theorem Allowed.W_bound (h : Allowed dual p) (k l : ℕ) :
    Expanded dual 1 0 2 (W k l p) := by
  rw [W_eq]
  obtain ⟨hu,hv⟩ := h.nums k l
  simpa only [one_mul,mul_one] using
    ((Expanded.single hv).mul (h.Z_bound k l)).mul (Expanded.single hu)

theorem Allowed.T_valid (h : Allowed dual p) (k l : ℕ) :
    Product dual 1 1 (T' k l p) := by
  rw [T'_eq,h.common]
  obtain ⟨hu,hv⟩ := h.nums k l
  exact (hu.mul (.data _)).mul hv

theorem Allowed.rules (h : Allowed dual p) (k l : ℕ) :
    Rules dual (p.H k l) := by
  constructor
  · intro w
    have hd := data_derivative k l p w
    rw [h.common] at hd
    rw [hd]
    split
    · have hw : Expanded dual 1 1 1 (dataForm k l g r dual w) := Expanded.single (.data _)
      have hh := h.W_bound k l
      have hh' := (hw.mul hh).sub (hh.mul hw)
      norm_num at hh'
      exact hh'
    · exact Expanded.zero (by norm_num)
  · intro q t a
    obtain ⟨c,A,B,hc,he⟩ := field_derivative k l p h.phase q t a
    rw [he]
    have hs : Product dual 1 0 (A.lift k l * pinchForm (T' k l p) * B.lift k l) :=
      .mul (.mul (.numerical _) ((h.T_valid k l).pinch le_rfl)) (.numerical _)
    exact ((Expanded.single hs).smul c).mono (by decide) le_rfl (by rw [charge,max_eq_left hc]; norm_num)

theorem Allowed.generator [NeZero r] (h : Allowed dual p) (k l : ℕ) :
    ∃ Y, p.H k l = (r:ℂ) • Y ∧ Traces dual 2 1 4 (k:=k) (l:=l) (g:=g) (r:=r) Y := by
  rw [H_trace,h.common]
  have hw : Expanded dual 1 1 1 (dataForm k l g r dual p.which) := Expanded.single (.data _)
  exact ⟨_,rfl,_,(hw.mul (h.W_bound k l)).mono le_rfl le_rfl (by norm_num),rfl⟩

def nested (k l : ℕ) (ps : List (Pulse g r)) (p : Pulse g r) :
    Module.End ℂ (Register k l g r) :=
  ps.foldr (fun q Y => Collective.bracket (q.H k l) Y) (p.H k l)

theorem nested_factor [NeZero r] (k l : ℕ) (ps : List (Pulse g r)) (p : Pulse g r)
    (hp : Allowed dual p) (hs : ∀ q ∈ ps, Allowed dual q) :
    ∃ Y, nested k l ps p = (r:ℂ) • Y ∧ Traces dual (ps.length+2) 1
      (4^(ps.length+1)*((ps.length+1).factorial:ℝ)) (k:=k) (l:=l) (g:=g) (r:=r) Y := by
  induction ps with
  | nil => simpa [nested] using hp.generator k l
  | cons q ps ih =>
    have hq := hs q (by simp)
    obtain ⟨Y,he,hy⟩ := ih fun a ha => hs a (List.mem_cons_of_mem q ha)
    refine ⟨Collective.bracket (q.H k l) Y, ?_, ?_⟩
    · change Collective.bracket (q.H k l) (nested k l ps p) = _
      rw [he,Collective.bracket,Collective.bracket,mul_smul_comm,smul_mul_assoc]
      exact (smul_sub (r:ℂ) _ _).symm
    · rw [List.length_cons]
      have hm : 4^(ps.length+1+1)*((ps.length+1+1).factorial:ℝ) =
          (4^(ps.length+1)*((ps.length+1).factorial:ℝ))*(4*((ps.length+2:ℕ):ℝ)) := by
        rw [Nat.factorial_succ,pow_succ]
        push_cast
        ring
      rw [hm]
      exact hy.derive (hq.rules k l)

theorem nested_traces [NeZero r] (k l : ℕ) (ps : List (Pulse g r)) (p : Pulse g r)
    (hp : Allowed dual p) (hs : ∀ q ∈ ps, Allowed dual q) :
    Traces dual (ps.length+2) 1
      ((r:ℝ)*4^(ps.length+1)*((ps.length+1).factorial:ℝ)) (nested k l ps p) := by
  obtain ⟨Y,he,X,hx,rfl⟩ := nested_factor k l ps p hp hs
  rw [he,← Matrix.trace_smul,mul_assoc]
  have hr : (1:ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  exact ⟨(r:ℂ) • X, by simpa only [charge,Complex.norm_natCast,max_eq_right hr] using hx.smul (r:ℂ), rfl⟩

theorem Allowed.power_Z (h : Allowed dual p) (k l n : ℕ) :
    Expanded dual n 0 (2^n) (Z k l p ^ n) := by
  simpa only [one_mul] using (h.Z_bound k l).power n

theorem Allowed.power_T (h : Allowed dual p) (k l n : ℕ) :
    Expanded dual n 0 1 ((pinchForm (T' k l p)) ^ n) := by
  simpa only [one_mul,one_pow] using
    (Expanded.single ((h.T_valid k l).pinch le_rfl)).power n

theorem Allowed.trace_Z (h : Allowed dual p) (k l n : ℕ) :
    Traces dual n 0 (2^n) (Z k l p ^ n).trace :=
  ⟨_, h.power_Z k l n, rfl⟩

theorem Allowed.trace_T (h : Allowed dual p) (k l n : ℕ) :
    Traces dual n 0 1 ((pinchForm (T' k l p)) ^ n).trace :=
  ⟨_, h.power_T k l n, rfl⟩

theorem Allowed.trace_unpin (h : Allowed dual p) (k l n : ℕ) :
    Traces dual (n+1) 1 1 ((pinchForm (T' k l p)) ^ (n+1)).trace := by
  refine ⟨T' k l p * pinchForm (T' k l p)^n, ?_, reduce_trace _ _⟩
  simpa only [Nat.one_add,one_mul] using
    (Expanded.single (h.T_valid k l)).mul (h.power_T k l n)

open scoped Matrix

/-- Set permutation followed by a group unitary on each output set.
The within-group position is unchanged. -/
def blocks (r : ℕ) (s : Equiv.Perm (Fin 2)) (R : Fin 2 → Haar.Group g) :
    Numerical g r where
  next := s
  A i := (R i).val
  B _ := 1
  ha i v := (Haar.mix_energy _ (R i).property v).le
  hb _ v := by rw [Haar.mix_one]

theorem blocks_unitary (r : ℕ) (s : Equiv.Perm (Fin 2)) (R : Fin 2 → Haar.Group g) :
    (blocks r s R).matrix * (blocks r s R).matrixᴴ = 1 := by
  rw [← Numerical.dagger_matrix,← Numerical.append_matrix,← Numerical.unit_matrix]
  apply Matrix.ext
  intro i j
  have h : (R i.1).val * star (R i.1).val = 1 := (R i.1).property.2
  have hs (a : Fin 2) : s⁻¹ (s a) = a := s.symm_apply_apply _
  simp only [Numerical.matrix,Numerical.unit,Numerical.append,Numerical.dagger,
    Matrix.of_apply,blocks,Equiv.Perm.mul_apply,hs,h,star_one,mul_one,Equiv.Perm.one_apply]
  rfl

def rotation (r : ℕ) (s : Equiv.Perm (Fin 2)) (R : Fin 2 → Haar.Group g) :
    Haar.Group (2*(g*r)) :=
  ⟨(blocks r s R).matrix.submatrix (alphabet g r).symm (alphabet g r).symm, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv,blocks_unitary,Matrix.submatrix_one_equiv]⟩

theorem rotation_apply (s : Equiv.Perm (Fin 2)) (R : Fin 2 → Haar.Group g)
    (i j : Alphabet g r) :
    (rotation r s R).val (letterIndex i) (letterIndex j) = (blocks r s R).matrix i j := by
  rw [← alphabet_apply,← alphabet_apply]
  simp [rotation]

/-- In (7.4), the false array uses the set exchange, and the true array
uses the identity on set zero and the adjoint of W on set one. -/
def scheduled (r : ℕ) (Wg : Haar.Group g) (dual which array mom imag : Bool) :
    Pulse g r where
  dual := dual
  which := which
  array := array
  momentum := mom
  phase := if imag then Complex.I else 1
  change := if array then rotation r 1 (fun i => if i = 0 then 1 else Wg⁻¹)
    else rotation r (Equiv.swap 0 1) (fun _ => 1 : Fin 2 → Haar.Group g)

theorem scheduled_allowed (r : ℕ) (Wg : Haar.Group g) (dual which array mom imag : Bool) :
    Allowed dual (scheduled r Wg dual which array mom imag) := by
  refine ⟨rfl,?_,?_⟩
  · cases imag <;> simp [scheduled]
  · cases array
    · exact ⟨blocks r (Equiv.swap 0 1) (fun _ => 1 : Fin 2 → Haar.Group g), rotation_apply _ _⟩
    · exact ⟨blocks r 1 (fun i => if i = 0 then 1 else Wg⁻¹), rotation_apply _ _⟩

end FourierSchur.HaarExpand

end

/-! # Bounded commutator expansions as truncated polynomials -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarExpand
open HaarLoops HaarFlow Finset
open scoped Classical
variable {k l g r d u : ℕ} {A : ℝ} {dual : Bool}
  {Y : Module.End ℂ (Register k l g r)}

theorem Traces.poly [NeZero g] (hy : Traces dual d u A Y) :
    ∃ P : Poly dual k l g r, (∀ i, (P.term i).degree ≤ d ∧ (P.term i).exposed ≤ u) ∧
      (∀ m, d ≤ m → (P.value m).trace = Y) ∧
      ∀ R : ℝ, 1 ≤ R → P.mass R ≤ A*(R^d*(g:ℝ)^u) := by
  obtain ⟨I,hI,P,z,rfl,hz,hp⟩ := hy.expansion
  refine ⟨⟨I,hI,z,P⟩,hp,?_,?_⟩
  · intro m hm
    change (∑ i, if (P i).degree ≤ m then z i • (P i).M else 0).trace = _
    rw [Matrix.trace_sum]
    exact sum_congr rfl fun i _ => by rw [if_pos ((hp i).1.trans hm),Matrix.trace_smul]
  · intro R hR
    have hg : (1:ℝ) ≤ g := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne g)
    change Formula.mass P z R ≤ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hz (by positivity))
    rw [Formula.mass,Finset.sum_mul]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact mul_le_mul (pow_le_pow_right₀ hR (hp i).1) (pow_le_pow_right₀ hg (hp i).2)
      (by positivity) (by positivity)

end FourierSchur.HaarExpand

end
end

-- Haar Flow Defect
section

/-! # Defects in the action on a polynomial suffix, Appendix H.3 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarFlow
open HaarLoops Finset
open scoped Classical
variable {g r k l m d : ℕ} {dual : Bool}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {L : Form k l g r →ₗ[ℂ] E} {R δ ε M : ℝ}
  {P Q : Poly dual k l g r} {A B : Module.End ℂ E}

def Bounded (M : ℝ) (A : Module.End ℂ E) : Prop := ∀ x, ‖A x‖ ≤ M * ‖x‖

def Defect (L : Form k l g r →ₗ[ℂ] E) (m : ℕ) (R : ℝ)
    (P : Poly dual k l g r) (A : Module.End ℂ E) (δ : ℝ) : Prop :=
  ∀ S, ‖A (L (S.value m)) - L ((P.times S).value m)‖ ≤ δ * S.mass R

theorem Bounded.mul {N : ℝ} (h : Bounded M A) (h' : Bounded N B) (hm : 0 ≤ M) :
    Bounded (M*N) (A*B) := by
  intro x
  rw [Module.End.mul_apply,mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left (h' _) hm)

theorem Defect.mono (h : Defect L m R P A δ) (hR : 0 ≤ R) (he : δ ≤ ε) :
    Defect L m R P A ε := by
  intro S
  exact (h S).trans (mul_le_mul_of_nonneg_right he (S.mass_nonneg R hR))

theorem Defect.add (h : Defect L m R P A δ) (h' : Defect L m R Q B ε) :
    Defect L m R (P.add Q) (A+B) (δ+ε) := by
  intro S
  rw [Poly.value_times_add,map_add,LinearMap.add_apply,add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h S) (h' S))

theorem Defect.scale (h : Defect L m R P A δ) (z : ℂ) :
    Defect L m R (P.scale z) (z • A) (‖z‖ * δ) := by
  intro S
  rw [Poly.value_times_scale,map_smul,LinearMap.smul_apply,← smul_sub,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h S) (norm_nonneg _)

/-- First line of (H.4), using ordinary matrix multiplication on the
exact side and the explicit weighted expansion on the other. -/
theorem Defect.mul (h : Defect L m R P A δ) (h' : Defect L m R Q B ε)
    (hA : Bounded M A) (hm : 0 ≤ M) :
    Defect L m R (P.times Q) (A*B) (M*ε + Q.mass R*δ) := by
  intro S
  rw [Poly.value_assoc,Module.End.mul_apply]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (A (L ((Q.times S).value m))) _).trans
  rw [← map_sub]
  apply (add_le_add ((hA _).trans (mul_le_mul_of_nonneg_left (h' S) hm)) (h _)).trans
  rw [Poly.mass_times]
  exact le_of_eq (by ring)

/-- The numerical action used in the polynomial calculus is exact and
contractive on the target space. -/
structure NumericalAction (L : Form k l g r →ₗ[ℂ] E) where
  act : Numerical g r → Module.End ℂ E
  bound : ∀ N, Bounded 1 (act N)
  exact_action : ∀ N X, act N (L X) = L (N.lift k l * X)

namespace NumericalAction
variable (N : NumericalAction L)

theorem numerical (C : Numerical g r) :
    Defect L m R (Poly.numerical dual k l C) (N.act C) 0 := by
  intro S
  rw [Poly.value_left_numerical,N.exact_action,sub_self,norm_zero,zero_mul]

theorem left (h : Defect L m R P A δ) (C : Numerical g r) :
    Defect L m R ((Poly.numerical dual k l C).times P) (N.act C*A) δ := by
  simpa only [one_mul,mul_zero,add_zero] using
    (N.numerical C).mul h (N.bound C) zero_le_one

theorem right (h : Defect L m R P A δ) (C : Numerical g r) :
    Defect L m R (P.times (Poly.numerical dual k l C)) (A*N.act C) δ := by
  intro S
  rw [Poly.value_assoc,Module.End.mul_apply,N.exact_action,← Poly.value_left_numerical]
  simpa only [Poly.mass_times,Poly.numerical_mass,one_mul] using h ((Poly.numerical dual k l C).times S)

end NumericalAction
end FourierSchur.HaarFlow

end
end

-- Haar Flow Exp
section

/-! # Finite exponentials in the weighted matrix calculus -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarFlow
open HaarLoops Finset
open scoped Classical
variable {g r k l m u v d e : ℕ} {dual : Bool}

def coeff (t : ℝ) (n : ℕ) : ℝ := t^n / n.factorial

theorem coeff_zero (t : ℝ) : coeff t 0 = 1 := by simp [coeff]

theorem coeff_initial (n : ℕ) : coeff 0 n = if n = 0 then 1 else 0 := by
  cases n <;> simp [coeff]

theorem coeff_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ coeff t n := by
  unfold coeff
  positivity

theorem coeff_deriv (t : ℝ) (n : ℕ) :
    HasDerivAt (fun s => coeff s (n+1)) (coeff t n) t := by
  have h := ((hasDerivAt_id' t).pow (n+1)).div_const (((n+1).factorial:ℕ):ℝ)
  simp only [Nat.add_sub_cancel,mul_one] at h
  have he : ((n+1:ℕ):ℝ)*t^n / ((n+1).factorial:ℝ) = coeff t n := by
    rw [coeff,Nat.factorial_succ,Nat.cast_mul]
    exact mul_div_mul_left _ _ (by positivity)
  rw [he] at h
  exact h

namespace Poly
variable (P S : Poly dual k l g r)

def powers : ℕ → Poly dual k l g r
  | 0 => empty dual k l g r
  | n+1 => P.times (powers n)

abbrev series (m : ℕ) (t : ℝ) : Poly dual k l g r :=
  collect fun n : Fin (m+1) => scale (coeff t n) (P.powers n)

theorem Order.powers {P : Poly dual k l g r} (h : P.Order 1 0) (n : ℕ) :
    (P.powers n).Order n 0 := by
  induction n with
  | zero => exact empty_order
  | succ n ih => simpa only [Poly.powers,Nat.add_comm 1 n] using h.times ih

theorem Order.series {P : Poly dual k l g r} (h : P.Order 1 0) (m : ℕ) (t : ℝ) :
    (P.series m t).Order 0 0 := by
  apply Order.collect
  exact fun i => ((h.powers i).weaken (Nat.zero_le _)).scale _

theorem mass_powers (R : ℝ) (n : ℕ) : (P.powers n).mass R = P.mass R ^ n := by
  induction n with
  | zero => rw [powers,empty_mass,pow_zero]
  | succ n ih => rw [powers,mass_times,ih,pow_succ']

theorem mass_series (m : ℕ) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    (P.series m t).mass R ≤ Real.exp (t * P.mass R) := by
  rw [series,mass_collect]
  refine le_trans (le_of_eq ?_) (Real.sum_le_exp_of_nonneg (mul_nonneg ht (P.mass_nonneg R hR)) (m+1))
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [mass_scale,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (coeff_nonneg ht _),
    mass_powers,coeff,mul_pow,div_mul_eq_mul_div]

theorem value_series (t : ℝ) :
    ((P.series m t).times S).value m =
      ∑ n ∈ range (m+1), (coeff t n:ℂ) • ((P.powers n).times S).value m := by
  rw [series,value_times_collect,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun _ _ => value_times_scale _ _ _

theorem value_initial :
    ((P.series m 0).times S).value m = S.value m := by
  rw [value_series,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp [coeff_zero,powers,value_left_empty]
  · intro n _ hn
    simp [coeff_initial,hn]

theorem value_end (h : P.Order 1 0) :
    ((P.powers (m+1)).times S).value m = 0 := by
  apply sum_eq_zero
  intro i _
  apply if_neg
  have hd := ((h.powers (m+1)) i.1).1
  change ¬ ((P.powers (m+1)).term i.1).degree + (S.term i.2).degree ≤ m
  omega

theorem value_internal_sum {J : Type} [Fintype J] (F : J → Poly dual k l g r) :
    (P.times ((collect F).times S)).value m =
      ∑ j, (P.times ((F j).times S)).value m := by
  simp only [value,times,collect,Fintype.sum_prod_type,Fintype.sum_sigma]
  exact sum_comm

theorem value_internal_scale (Q : Poly dual k l g r) (z : ℂ) :
    (P.times ((scale z Q).times S)).value m = z • (P.times (Q.times S)).value m := by
  simp only [value,times,scale,smul_sum,mul_assoc]
  exact sum_congr rfl fun i _ => by split <;> simp [smul_smul,mul_left_comm]

/-- In a derivative the new copy of the generator can be moved through
the finite sum before applying the cutoff. -/
theorem value_insert (t : ℝ) :
    (P.times ((P.series m t).times S)).value m =
      ∑ n ∈ range (m+1), (coeff t n:ℂ) • ((P.powers (n+1)).times S).value m := by
  rw [← Fin.sum_univ_eq_sum_range]
  rw [series,value_internal_sum]
  apply sum_congr rfl
  intro n _
  rw [value_internal_scale,powers,value_assoc]

end Poly
end FourierSchur.HaarFlow

end
end

-- Haar Crude Flow
section

/-! # H.3. Scalar string bounds along a physical sequence of pulses

All pulses share one analytic domain. Pulling a string back by the
current pulse preserves its norm and differentiates it by a commutator.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.HaarPulse.Pulse
open HaarLoops FockUnitary HaarDynamics Finset
open scoped Classical TensorProduct
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
abbrev realNormed {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : Family E) : NormedSpace ℝ F.V := inferInstance

attribute [local instance 9000] realNormed
set_option synthInstance.maxHeartbeats 125000
variable {g r k l N h d : ℕ} {T : ℝ}

def run (p : ℕ → Pulse g r) (t : ℕ → ℝ) (x : W k l g r) : ℕ → W k l g r
  | 0 => x
  | n+1 => ((p n).groupH k l).U (t n) (run p t x n)

theorem run_zero (p : ℕ → Pulse g r) (t : ℕ → ℝ) (x : W k l g r) : run p t x 0 = x := rfl

theorem run_succ (p : ℕ → Pulse g r) (t : ℕ → ℝ) (x : W k l g r) (n : ℕ) :
    run p t x (n+1) = ((p n).groupH k l).U (t n) (run p t x n) := rfl

theorem run_norm (p : ℕ → Pulse g r) (t : ℕ → ℝ) (x : W k l g r) (n : ℕ) :
    ‖run p t x n‖ = ‖x‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ,LinearIsometryEquiv.norm_map,ih]

theorem run_smul (p : ℕ → Pulse g r) (t : ℕ → ℝ) (c : ℂ) (x : W k l g r) (n : ℕ) :
    run p t (c • x) n = c • run p t x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ,run_succ,ih,map_smul]

def post (p : Pulse g r) (x : W k l g r) (d : ℕ) (a : Fin d → Coordinate g r) (t : ℝ) :=
  evolve (p.groupH k l) (chain k l a) t x

theorem post_norm (p : Pulse g r) (x : W k l g r) (a : Fin d → Coordinate g r) (t : ℝ) :
    ‖p.post x d a t‖ = ‖chain k l a ((p.groupH k l).U t x)‖ := by
  rw [post,evolve_apply,LinearIsometryEquiv.norm_map]

theorem chain_post (p : Pulse g r) (k l : ℕ) (a : Fin d → Coordinate g r) :
    Post (p.groupH k l) (chain k l a) := by
  rw [chain_lift]
  exact p.groupH_post k l _

theorem post_factors [NeZero g] [NeZero r]
    (p : Pulse g r) (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (ha : ‖p.phase‖ ≤ 1)
    (x : W k l g r) (d : ℕ) (a : Fin (d+1) → Coordinate g r) (t : ℝ) :
    ∃ w : Fin (d+1) → W k l g r, HasDerivAt (p.post x (d+1) a) (∑ i, w i) t ∧
      ∀ i, ∃ b : Fin d → Coordinate g r, ‖w i‖ ≤ 3*((g*r:ℕ):ℝ) * ‖p.post x d b t‖ := by
  let U := p.groupH k l
  let w := fun i : Fin (d+1) => U.U (-t) ((family k l g r).lift
    (p.response k l (a i)) (chain k l (a ∘ i.succAbove) (U.U t x)))
  refine ⟨w,?_,fun i => ⟨a ∘ i.succAbove,?_⟩⟩
  · have hd := derivative U (chain k l a) (p.chain_post k l a) x t
    have he : chain k l a * p.physicalH k l - p.physicalH k l * chain k l a =
        ∑ i, (family k l g r).lift (p.response k l (a i)) * chain k l (a ∘ i.succAbove) := by
      rw [physicalH_eq]
      exact p.chain_derivative _ _ _
    rw [he,evolve_apply,LinearMap.sum_apply,map_sum] at hd
    exact hd
  · rw [post_norm]
    unfold w
    rw [LinearIsometryEquiv.norm_map]
    exact p.response_bound hk hl ha _ _

def direction (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

theorem direction_abs (t : ℝ) : direction t * |t| = t := by
  unfold direction
  split
  · next ht => rw [one_mul,abs_of_nonneg ht]
  · next ht => rw [neg_one_mul,abs_of_neg (lt_of_not_ge ht),neg_neg]

theorem post_derivative [NeZero g] [NeZero r]
    (p : Pulse g r) (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (ha : ‖p.phase‖ ≤ 1)
    (x : W k l g r) (N : ℕ) (v : ℝ) :
    Derivative N (3*((g*r:ℕ):ℝ)) |v| (fun d a s => p.post x d a (direction v * s)) := by
  intro d _ a t _
  obtain ⟨w,hw,hm⟩ := p.post_factors hk hl ha x d a (direction v * t)
  refine ⟨fun i => direction v • w i,?_,fun i => ?_⟩
  · rw [← Finset.smul_sum]
    simpa only [Function.comp_def,mul_one] using!
      hw.scomp t ((hasDerivAt_id' t).const_mul (direction v))
  · obtain ⟨b,hb⟩ := hm i
    refine ⟨b,?_⟩
    have hs : ‖direction v‖ = 1 := by unfold direction; split <;> simp
    rw [norm_smul,hs,one_mul]
    exact hb

theorem crude_unit [NeZero g] [NeZero r]
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) (N : ℕ) :
    Crude N (2*N + h*(N*(3*((g*r:ℕ):ℝ))*T))
      (fun _ a => chain k l a (run p t ((family k l g r).incl (initial g r ψ)) h)) := by
  let x := (family k l g r).incl (initial g r ψ)
  have hx : ‖x‖ = 1 := by
    unfold x
    rw [LinearIsometry.norm_map,initial_norm,hψ]
  refine crude_sequence (by positivity) hT (by positivity)
    (fun i _ a => chain k l a (run p t x i))
    (fun i d a s => (p i).post (run p t x i) d a (direction (t i)*s)) (fun i => |t i|)
    (fun i hi => ⟨abs_nonneg _,ht i hi⟩) ?_ ?_ ?_ ?_ ?_
  · intro d hd a
    rw [run_zero]
    unfold x
    change ‖chain k l a ((family k l g r).incl (initial g r ψ))‖ ≤ _
    rw [chain_initial,LinearIsometry.norm_map]
    exact string_initial (N:=N) (g:=g) (NeZero.pos r) ψ hψ
      (ι:=fun y => y) (fun _ => rfl) d hd a
  · intro i _ d a
    rw [mul_zero,post_norm,Flow.zero]
  · intro i _ d a
    rw [direction_abs,post_norm,run_succ]
  · intro i _ a s _
    rw [post_norm,chain_zero,Module.End.one_apply,LinearIsometryEquiv.norm_map,run_norm,hx]
  · exact fun i hi => (p i).post_derivative hk hl (ha i hi) _ _ _

theorem crude_signed [NeZero g] [NeZero r]
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (ψ : States k l g r) (hd : d ≤ N) (a : Fin d → Coordinate g r) :
    ‖chain k l a (run p t ((family k l g r).incl (initial g r ψ)) h)‖ ≤
      (2*N + h*(N*(3*((g*r:ℕ):ℝ))*T))^d * ‖ψ‖ := by
  by_cases hz : ψ = 0
  · subst ψ
    have h0 (n : ℕ) : run p t (0 : W k l g r) n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [run_succ,ih,map_zero]
    have hzero : (family k l g r).incl 0 = 0 := (family k l g r).incl.toLinearMap.map_zero
    rw [show initial g r (0 : States k l g r) = 0 by simp [initial], hzero,h0,map_zero]
    simp
  let u := (↑‖ψ‖ : ℂ)⁻¹ • ψ
  have hψ : (↑‖ψ‖ : ℂ) ≠ 0 := by simp [hz]
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul_inner (H:=States k l g r),norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have he : initial g r ψ = (↑‖ψ‖ : ℂ) • initial g r u := by
    rw [initial,initial,TensorProduct.smul_tmul']
    unfold u
    rw [smul_inv_smul₀ hψ]
  rw [he,map_smul,run_smul,map_smul,norm_smul_inner (H:=W k l g r),Complex.norm_real,Real.norm_eq_abs,abs_norm,
    mul_comm ‖ψ‖]
  exact mul_le_mul_of_nonneg_right (crude_unit p t hk hl ha hT ht u hu N d hd a) (norm_nonneg _)

theorem crude_flow [NeZero g] [NeZero r]
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, t i ∈ Set.Icc 0 T)
    (ψ : States k l g r) (hd : d ≤ N) (a : Fin d → Coordinate g r) :
    ‖chain k l a (run p t ((family k l g r).incl (initial g r ψ)) h)‖ ≤
      (2*N + h*(N*(3*((g*r:ℕ):ℝ))*T))^d * ‖ψ‖ :=
  crude_signed p t hk hl ha hT (fun i hi => by rw [abs_of_nonneg (ht i hi).1]; exact (ht i hi).2)
    ψ hd a

end FourierSchur.HaarPulse.Pulse

end
end

-- Haar Action Family
section

/-! # Transport of a matrix of occupation polynomials to the invariant domain -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 140000
noncomputable section
namespace FourierSchur.HaarAction
open HaarLoops FockUnitary
attribute [local instance 9000] space_complete

attribute [local instance 9000] HaarPulse.invariantInner

variable {g r k l : ℕ}
variable (F : Family (Register k l g r)) (dual : Bool) (D : Haar.Design (g*r))
  (ψ : States k l g r)

abbrev Packet := Matrix (Alphabet g r) (Alphabet g r) F.poly

def polyAction (n : ℕ) : Packet F →ₐ[ℂ] Module.End ℂ (Space g r n F.V) :=
  (act (g:=g) (r:=r) (W:=F.V) n).comp F.lift.mapMatrix

theorem polyAction_apply (n : ℕ) (a : Packet F) (x : Space g r n F.V)
    (h : Fin n × Alphabet g r) :
    polyAction F n a x h = matrix (E:=F.V) (fun i j => F.lift (a i j)) (x h) := rfl

theorem act_poly (a : Packet F) (X : Form k l g r) :
    act (W:=F.V) D.n (a.map F.lift) (L (W:=F.V) F.incl dual D ψ X) =
      L (W:=F.V) F.incl dual D ψ (a.map (fun A => A.val) * X) :=
  act_L (W:=F.V) F.incl dual D ψ _ _ (fun i j v => F.lift_incl (a i j) v) X

theorem act_pack (a : Packet F) (Y : Form k l g r)
    (h : ∀ i j, (a i j).val = Y i j) (X : Form k l g r) :
    act (W:=F.V) D.n (a.map F.lift) (L (W:=F.V) F.incl dual D ψ X) = L (W:=F.V) F.incl dual D ψ (Y * X) := by
  rw [act_poly]
  have he : a.map (fun A => A.val) = Y := Matrix.ext h
  rw [he]

theorem act_poly_L (a : Packet F) (X : Form k l g r) :
    polyAction F D.n a (L (W:=F.V) F.incl dual D ψ X) =
      L (W:=F.V) F.incl dual D ψ (a.map (fun A => A.val) * X) :=
  act_poly F dual D ψ a X

open HaarPulse.Pulse (family)

theorem act_formula (P : Formula dual k l g r) (X : Form k l g r) :
    act (W:=(family k l g r).V) D.n P.lift (L (W:=(family k l g r).V)
      (family k l g r).incl dual D ψ X) =
      L (W:=(family k l g r).V) (family k l g r).incl dual D ψ (P.M * X) :=
  act_pack (family k l g r) dual D ψ P.pack P.M (fun _ _ => rfl) X

end FourierSchur.HaarAction

end
end

-- Haar Expand Physical
section

/-! # Lemma 7.4 on the unitary invariant domain

The concrete lifted observables are expressed as bounded sums of traces.
The generators here are H, Z, with the unit-modulus pulse prefactors
removed. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.HaarExpand
open HaarLoops HaarPulse Finset
open scoped Classical
variable {k l g r : ℕ} {dual : Bool}

abbrev WEnd (k l g r : ℕ) := Module.End ℂ (Pulse.family k l g r).V

def hamiltonian (k l : ℕ) (p : Pulse g r) : WEnd k l g r :=
  (Pulse.family k l g r).lift (p.H_ready k l).op

def bracketList (k l : ℕ) (ps : List (Pulse g r)) (p : Pulse g r) : WEnd k l g r :=
  ps.foldr (fun q Y => Collective.bracket (hamiltonian k l q) Y) (hamiltonian k l p)

def packedList (k l : ℕ) (ps : List (Pulse g r)) (p : Pulse g r) :
    (Pulse.family k l g r).poly :=
  ps.foldr (fun q Y => Collective.bracket (q.H_ready k l).op Y) (p.H_ready k l).op

theorem packed_val (k l : ℕ) (ps : List (Pulse g r)) (p : Pulse g r) :
    (packedList k l ps p).val = nested k l ps p := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    change Collective.bracket (q.H k l) (packedList k l ps p).val =
      Collective.bracket (q.H k l) (nested k l ps p)
    rw [ih]

theorem packed_lift (k l : ℕ) (ps : List (Pulse g r)) (p : Pulse g r) :
    (Pulse.family k l g r).lift (packedList k l ps p) = bracketList k l ps p := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    change (Pulse.family k l g r).lift (Collective.bracket (q.H_ready k l).op (packedList k l ps p)) =
      Collective.bracket (hamiltonian k l q) (bracketList k l ps p)
    simp only [Collective.bracket,map_sub,map_mul,ih,hamiltonian]

def OnDomain (dual : Bool) (d u : ℕ) (A : ℝ) (T : WEnd k l g r) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (P : I → Formula dual k l g r) (z : I → ℂ),
    T = ∑ i, z i • (P i).lift.trace ∧
    (∑ i, ‖z i‖) ≤ A ∧ ∀ i, (P i).degree ≤ d ∧ (P i).exposed ≤ u

theorem list_expansion [NeZero r] (k l : ℕ) (ps : List (Pulse g r)) (p : Pulse g r)
    (hp : Allowed dual p) (hs : ∀ q ∈ ps, Allowed dual q) :
    OnDomain dual (ps.length+2) 1
      ((r:ℝ)*4^(ps.length+1)*((ps.length+1).factorial:ℝ)) (bracketList k l ps p) := by
  have h := nested_traces k l ps p hp hs
  have he : packedList k l ps p = ⟨nested k l ps p,h.mem_poly⟩ :=
    Subtype.ext (packed_val k l ps p)
  rw [← packed_lift,he]
  exact h.expansion_lift

theorem transport {d u n : ℕ} {A : ℝ} (M : Packed k l g r)
    (h : Traces dual d u A (((Pulse.family k l g r).poly.val.mapMatrix M)^n).trace) :
    OnDomain dual d u A (((Pulse.family k l g r).lift.mapMatrix M)^n).trace := by
  have he : (M^n).trace = (⟨_,h.mem_poly⟩ : (Pulse.family k l g r).poly) := by
    apply Subtype.ext
    change (Pulse.family k l g r).poly.val (M^n).trace =
      (((Pulse.family k l g r).poly.val.mapMatrix M)^n).trace
    rw [← map_pow]
    exact map_sum (Pulse.family k l g r).poly.val (fun i => (M^n) i i) univ
  have ht : (((Pulse.family k l g r).lift.mapMatrix M)^n).trace =
      (Pulse.family k l g r).lift (M^n).trace := by
    rw [← map_pow]
    exact (map_sum (Pulse.family k l g r).lift (fun i => (M^n) i i) univ).symm
  rw [ht,he]
  exact h.expansion_lift

def zMatrix (k l : ℕ) (p : Pulse g r) : Packed k l g r :=
  Matrix.of fun i j => (p.Z_ready k l (letterIndex i) (letterIndex j)).op

def tMatrix (k l : ℕ) (p : Pulse g r) : Packed k l g r :=
  Matrix.of fun i j => if i.2.1 = j.2.1 then
    (p.T_ready k l (letterIndex i) (letterIndex j)).op else 0

theorem val_tMatrix (k l : ℕ) (p : Pulse g r) :
    (Pulse.family k l g r).poly.val.mapMatrix (tMatrix k l p) = pinchForm (T' k l p) := by
  apply Matrix.ext
  intro i j
  change (Pulse.family k l g r).poly.val (tMatrix k l p i j) = _
  rw [tMatrix,Matrix.of_apply,pinchForm,Matrix.of_apply]
  split
  · rfl
  · exact map_zero _

theorem z_expansion {p : Pulse g r} (hp : Allowed dual p) (k l n : ℕ) :
    OnDomain dual n 0 (2^n)
      (((Pulse.family k l g r).lift.mapMatrix (zMatrix k l p))^n).trace :=
  transport (zMatrix k l p) (hp.trace_Z k l n)

theorem t_expansion {p : Pulse g r} (hp : Allowed dual p) (k l n : ℕ) :
    OnDomain dual n 0 1
      (((Pulse.family k l g r).lift.mapMatrix (tMatrix k l p))^n).trace := by
  apply transport
  rw [val_tMatrix]
  exact hp.trace_T k l n

theorem t_unpin_expansion {p : Pulse g r} (hp : Allowed dual p) (k l n : ℕ) :
    OnDomain dual (n+1) 1 1
      (((Pulse.family k l g r).lift.mapMatrix (tMatrix k l p))^(n+1)).trace := by
  apply transport
  rw [val_tMatrix]
  exact hp.trace_unpin k l n

end FourierSchur.HaarExpand

end
end

-- Haar Action
section

/-! # Lemma 7.4. Exact contractive numerical action on all seed columns -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.HaarAction
open HaarLoops HaarFlow
variable {g r k l : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

variable (incl : Register k l g r →ₗᵢ[ℂ] W) (dual : Bool) (D : Haar.Design (g*r))
    (ψ : States k l g r)

def numerical : NumericalAction (L incl dual D ψ) where
  act N := act D.n (num W N)
  bound N x := by
    rw [one_mul]
    exact num_bound _ _ _
  exact_action N X := by
    apply act_L
    intro i j v
    simp only [num,Numerical.lift,Matrix.of_apply,LinearMap.smul_apply,
      Module.End.one_apply,map_smul]

theorem numerical_act (N : Numerical g r) :
    (numerical incl dual D ψ).act N = act D.n (num W N) := rfl

end FourierSchur.HaarAction

end
end

-- Haar Flow Initial
section

/-! # Starting the pulse induction on a retained design state

The two norm identities allow the initial finite occupation domain to
be included isometrically in a larger invariant domain. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.HaarFlow
open Haar HaarLoops Finset
open scoped Classical
variable {g r k l m : ℕ} {dual : Bool} {ρ : ℝ}
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {L : Form k l g r →ₗ[ℂ] E} {tr : E →ₗ[ℂ] V}

structure Initial (dual : Bool) (m : ℕ) (ρ : ℝ) (L : Form k l g r →ₗ[ℂ] E)
    (tr : E →ₗ[ℂ] V) : Prop where
  ge : 1 ≤ ρ
  input : ∀ p : Formula dual k l g r, p.degree ≤ m + 1 →
    ‖L p.M‖ ≤ Real.sqrt (2 * ((g*r:ℕ):ℝ)) * p.weight ρ
  trace : ∀ p : Formula dual k l g r, p.degree ≤ m →
    ‖tr (L p.M)‖ ≤ 2 * ((g*r:ℕ):ℝ) * p.weight (ρ^2)

theorem initial [NeZero g] [NeZero r] {D : Design (g*r)} {ψ : States k l g r}
    (hR : FullRegime m D) (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (hψ : ‖ψ‖ = 1)
    (hρ : 1 ≤ ρ) (hr : fullRadius m ≤ ρ)
    (hL : ∀ X, ‖L X‖ = ‖evaluate dual D ψ X‖)
    (htr : ∀ X, ‖tr (L X)‖ = ‖evaluatedTrace dual D ψ X‖) :
    Initial dual m ρ L tr := by
  have hr₀ : 0 ≤ fullRadius m := by unfold fullRadius; positivity
  refine ⟨hρ,?_,?_⟩
  · intro p hp
    rw [hL,Formula.weight]
    apply (p.valid.initial_weight hR hp hk hl _ hψ).1.trans
    gcongr
  · intro p hp
    rw [htr,Formula.weight]
    apply (p.valid.initial_weight hR (by omega) hk hl _ hψ).2.trans
    gcongr
    exact hr.trans (le_self_pow₀ hρ (by decide : 2 ≠ 0))

def err (m g r : ℕ) (ρ : ℝ) :=
  Real.sqrt (2 * ((g*r:ℕ):ℝ)) * (ρ * g) / ρ^m

theorem err_nonneg (m g r : ℕ) (hρ : 1 ≤ ρ) : 0 ≤ err m g r ρ := by
  have : 0 < ρ := zero_lt_one.trans_le hρ
  unfold err
  positivity

namespace Initial

theorem last [NeZero g] (h : Initial dual m ρ L tr)
    (p q : Formula dual k l g r) (hp : p.degree = 1) (hu : p.exposed ≤ 1)
    (hq : q.degree = m) :
    ‖L (p.M * q.M)‖ ≤ err m g r ρ * q.weight (ρ^2) := by
  have hρ : 0 < ρ := zero_lt_one.trans_le h.ge
  have hg : (1:ℝ) ≤ g := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne g))
  apply (h.input (p.times q) (by simp [Formula.times,hp,hq,add_comm])).trans
  rw [Formula.times_weight]
  have hw : p.weight ρ ≤ ρ * g := by
    rw [Formula.weight,hp,pow_one]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hg hu).trans_eq (pow_one _)) hρ.le
  have hq' : 0 ≤ q.weight ρ := by unfold Formula.weight; positivity
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hq') (Real.sqrt_nonneg _)).trans
  rw [err,Formula.weight,Formula.weight,hq,← pow_mul,mul_comm 2,pow_mul,pow_two]
  exact le_of_eq (by field_simp; ring)

theorem bound (h : Initial dual m ρ L tr) (P : Poly dual k l g r) :
    ‖tr (L (P.value m))‖ ≤ 2*((g*r:ℕ):ℝ) * P.mass (ρ^2) := by
  simp only [Poly.value,Poly.mass,Formula.mass,map_sum,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  by_cases hi : (P.term i).degree ≤ m
  · rw [if_pos hi,map_smul,map_smul,norm_smul,mul_left_comm (2*((g*r:ℕ):ℝ))]
    exact mul_le_mul_of_nonneg_left (h.trace _ hi) (norm_nonneg _)
  · rw [if_neg hi,map_zero,map_zero,norm_zero]
    unfold Formula.weight
    positivity

theorem cutoff [NeZero g] (h : Initial dual m ρ L tr) (p : Formula dual k l g r)
    (hp : p.degree = 1) (hu : p.exposed ≤ 1) (A : Module.End ℂ E)
    (ha : ∀ X, A (L X) = L (p.M * X)) :
    Defect L m (ρ^2) (Poly.atom p) A (err m g r ρ) := by
  intro S
  rw [ha]
  simp only [Poly.value,Poly.times,Poly.atom,Fintype.sum_prod_type,Fintype.sum_unique,
    one_mul,Formula.times,hp,Poly.mass,Formula.mass,mul_sum,map_sum]
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  have hn := err_nonneg m g r h.ge
  rcases lt_trichotomy (S.term i).degree m with hi | hi | hi
  · rw [if_pos hi.le,if_pos (by omega : 1 + (S.term i).degree ≤ m),mul_smul_comm,sub_self,norm_zero]
    unfold Formula.weight
    positivity
  · rw [if_pos hi.le,if_neg (by omega : ¬1 + (S.term i).degree ≤ m),map_zero,sub_zero,
      mul_smul_comm,map_smul,norm_smul,mul_left_comm (err m g r ρ)]
    exact mul_le_mul_of_nonneg_left (h.last p _ hp hu hi) (norm_nonneg _)
  · rw [if_neg hi.not_ge,if_neg (by omega : ¬1 + (S.term i).degree ≤ m),mul_zero,sub_self,norm_zero]
    unfold Formula.weight
    positivity

end Initial
end FourierSchur.HaarFlow

end
end

-- Haar Flow Pin
section

/-! # The pinching defect and the exposed-data saving in Appendix H.3 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarFlow
open Haar HaarLoops HaarTrace Finset
open scoped Classical Matrix.Norms.L2Operator
variable {g r k l m d : ℕ} {dual : Bool}

def projection (r : ℕ) (a : Fin g) : Numerical g r where
  next := 1
  A _ := Matrix.diagonal (fun i => if i = a then 1 else 0)
  B _ := 1
  ha _ := by
    intro v
    apply sum_le_sum
    intro i _
    by_cases h : i = a
    · simp [mix,Matrix.diagonal_apply,h]
    · simp [mix,Matrix.diagonal_apply,h]
  hb _ v := by rw [mix_one]

theorem projection_lift (a : Fin g) : (projection r a).lift k l = groupProjection k l r a := by
  apply Matrix.ext
  rintro ⟨i,x,p⟩ ⟨j,y,q⟩
  by_cases hi : i = j <;> by_cases hx : x = y <;> by_cases hp : p = q <;>
    simp [projection,Numerical.lift,Numerical.matrix,groupProjection,Matrix.diagonal_apply,
      Matrix.one_apply,hi,hx,hp,ite_smul]

theorem Poly.value_pin (P S : Poly dual k l g r) (h : P.Order d 1) :
    ((P.pin h).times S).value m =
    ∑ a : Fin g, (projection r a).lift k l *
      (P.times ((numerical dual k l (projection r a)).times S)).value m := by
  simp only [value,times,pin,numerical,atom,Formula.times,Formula.pin,Fintype.sum_prod_type,
    zero_add,one_mul,Fintype.sum_unique,projection_lift,mul_sum,mul_ite,mul_zero,mul_smul_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hi : (P.term i).degree + (S.term j).degree ≤ m
  · simp only [if_pos hi,pinch_projection,sum_mul,smul_sum,mul_assoc]
  · simp [hi]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {L : Form k l g r →ₗ[ℂ] E} {R δ : ℝ} {P : Poly dual k l g r}
  {A : Module.End ℂ E}

namespace NumericalAction
variable (N : NumericalAction L)

def pinch (A : Module.End ℂ E) : Module.End ℂ E :=
  ∑ a : Fin g, N.act (projection r a) * (A * N.act (projection r a))

theorem pin (h : Defect L m R P A δ) (hp : P.Order d 1) :
    Defect L m R (P.pin hp) (N.pinch A) (g * δ) := by
  intro S
  rw [pinch,LinearMap.sum_apply,Poly.value_pin,map_sum,← sum_sub_distrib]
  have hh (a : Fin g) := N.left (N.right h (projection r a)) (projection r a)
  have H (a : Fin g) :
      ‖(N.act (projection r a) * (A * N.act (projection r a))) (L (S.value m)) -
        L ((projection r a).lift k l *
          (P.times ((Poly.numerical dual k l (projection r a)).times S)).value m)‖ ≤
        δ * S.mass R := by
    simpa only [Poly.value_left_numerical,Poly.value_assoc] using hh a S
  apply (norm_sum_le _ _).trans
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]
    using sum_le_sum (s:=univ) (fun a _ => H a)

end NumericalAction
end FourierSchur.HaarFlow

end
end

-- Haar Flow Hybrid
section

/-! # The exponential defect by differentiation on a finite suffix -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarFlow
open HaarLoops FockUnitary Finset
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {A : Module.End ℂ E}

def coeff' (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => coeff t n

theorem coeff_deriv_all (t : ℝ) (n : ℕ) :
    HasDerivAt (fun s => coeff s n) (coeff' t n) t := by
  cases n with
  | zero => simpa only [coeff_zero,coeff'] using hasDerivAt_const t (1:ℝ)
  | succ n => exact coeff_deriv t n

theorem real_smul (t : ℝ) (x : E) : (t : ℂ) • x = t • x := by
  exact (IsScalarTower.algebraMap_smul ℂ t x)

omit [IsScalarTower ℝ ℂ E] in
theorem hybrid_one (U : Flow A) (x : E) (n : ℕ) (t s : ℝ) :
    HasDerivAt (fun v => coeff v n • U.U (t-v) x)
      (coeff' s n • U.U (t-s) x - coeff s n • U.U (t-s) (A x)) s := by
  have hu : HasDerivAt (fun v => U.U (t-v) x) (-(U.U (t-s) (A x))) s := by
    simpa only [Function.comp_def,neg_smul,one_smul] using!
      (U.deriv x (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)
  rw [sub_eq_add_neg,add_comm]
  simpa only [smul_neg] using! (coeff_deriv_all s n).smul hu

theorem hybrid (U : Flow A) (m : ℕ) (x : ℕ → E) (hx : x (m+1) = 0) (t s : ℝ) :
    HasDerivAt (fun v => U.U (t-v) (∑ n ∈ range (m+1), (coeff v n:ℂ) • x n))
      (U.U (t-s) ((∑ n ∈ range (m+1), (coeff s n:ℂ) • x (n+1)) -
        A (∑ n ∈ range (m+1), (coeff s n:ℂ) • x n))) s := by
  have he : (∑ n ∈ range (m+1), coeff' s n • U.U (t-s) (x n)) =
      ∑ n ∈ range (m+1), coeff s n • U.U (t-s) (x (n+1)) := by
    conv_lhs => rw [sum_range_succ']
    conv_rhs => rw [sum_range_succ]
    simp [coeff',hx]
  have h := HasDerivAt.fun_sum (u:=range (m+1)) (fun n _ => hybrid_one U (x n) n t s)
  rw [sum_sub_distrib,he] at h
  simp only [map_sum,map_sub,map_smul]
  simp only [real_smul]
  exact h

variable {g r k l m : ℕ} {dual : Bool}
  {L : Form k l g r →ₗ[ℂ] E} {R δ t : ℝ} {P : Poly dual k l g r}

theorem series_derivative (U : Flow A) (h : P.Order 1 0) (S : Poly dual k l g r) (t s : ℝ) :
    HasDerivAt (fun v => U.U (t-v) (L (((P.series m v).times S).value m)))
      (U.U (t-s) (L ((P.times ((P.series m s).times S)).value m) -
        A (L (((P.series m s).times S).value m)))) s := by
  simp only [Poly.value_insert,Poly.value_series,map_sum,map_smul]
  have hh := hybrid U m (fun n => L (((P.powers n).times S).value m))
    (by rw [P.value_end S h,map_zero]) t s
  simpa only [map_sum,map_smul] using hh

omit [IsScalarTower ℝ ℂ E] in
theorem flow_bound (U : Flow A) (t : ℝ) :
    Bounded 1 (U.U t).toLinearEquiv.toLinearMap := by
  intro x
  change ‖U.U t x‖ ≤ _
  rw [(U.U t).norm_map,one_mul]

/-- The exponential estimate of (H.4). The derivative uses only the
given unitary flow on each fixed vector and the truncated power series. -/
theorem Defect.series (h : Defect L m R P A δ) (U : Flow A) (hp : P.Order 1 0)
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (ht : 0 ≤ t) :
    Defect L m R (P.series m t) (U.U t).toLinearEquiv.toLinearMap
      (t * Real.exp (t * P.mass R) * δ) := by
  intro S
  let F (v : ℝ) := U.U (t-v) (L (((P.series m v).times S).value m))
  let G (v : ℝ) := U.U (t-v) (L ((P.times ((P.series m v).times S)).value m) -
      A (L (((P.series m v).times S).value m)))
  have hd (v : ℝ) : HasDerivAt F (G v) v := series_derivative U hp S t v
  have hg (v : ℝ) (hv : v ∈ Set.Ico 0 t) :
      ‖G v‖ ≤ δ * (Real.exp (t * P.mass R) * S.mass R) := by
    unfold G
    rw [LinearIsometryEquiv.norm_map,norm_sub_rev]
    apply (h ((P.series m v).times S)).trans
    rw [Poly.mass_times]
    gcongr
    · exact S.mass_nonneg R hR
    · exact (P.mass_series m hR hv.1).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hv.2.le (P.mass_nonneg R hR)))
  have hb := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun v _ => (hd v).hasDerivWithinAt) hg t (Set.right_mem_Icc.mpr ht)
  have he : F t = L (((P.series m t).times S).value m) := by simp only [F,sub_self,U.zero]
  have hz : F 0 = U.U t (L (S.value m)) := by simp only [F,sub_zero,Poly.value_initial]
  rw [he,hz,norm_sub_rev,sub_zero] at hb
  exact hb.trans_eq (by ring)

end FourierSchur.HaarFlow

end
end
