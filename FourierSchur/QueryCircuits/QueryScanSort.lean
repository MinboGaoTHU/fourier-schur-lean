import FourierSchur.Arithmetic.ConditionalProbabilities
import FourierSchur.Encodings.RectCorner
import FourierSchur.Foundations.RegisterBlocks
import FourierSchur.Discretization.GridGroverInput
import FourierSchur.QueryCircuits.QueryCapacityPackBase
import Mathlib.Data.Nat.Choose.Multinomial
import FourierSchur.SchurTransform.LabelConversion
import FourierSchur.Hecke.InitialState
import FourierSchur.CircuitPrimitives.DyadicFlag
import FourierSchur.CircuitPrimitives.TwistFlatChart
import FourierSchur.SchurTransform.TrimmingCircuit
import FourierSchur.Foundations.CircuitModel
import FourierSchur.Arithmetic.FisherSampling
import FourierSchur.Synthesis.SolovayKitaev
import FourierSchur.Interactions.ApproximateDesigns
import FourierSchur.Interactions.PhaseLogarithm
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.CircuitPrimitives.SmallAmplify
import FourierSchur.Fourier.RestrictedTransform
import FourierSchur.Interactions.CommutatorIdentity
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.RowOperations.LastRow
import FourierSchur.Fourier.CosetCircuits

-- Query Scan Sort
section

/-! # Section 6.1. Stable routing and return of the scan fields -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.QueryScan
open RoutingCircuit RoutingRecord Capacity BitCircuit CosetRoute
open CosetCode (sortCost address Addr)
variable {n w d : ℕ}

def rate₀ (n w : ℕ) := 2000000*(w+bits n+1)^3
def budget (n w : ℕ) := n * rate₀ n w

theorem budget_ge (n w : ℕ) : n ≤ budget n w := by
  unfold budget rate₀
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem bill (n w d : ℕ) (hd : CosetCode.w d ≤ w+bits n) : sortCost n d ≤ budget n w := by
  have hn : CosetCode.w n ≤ bits n :=
    Nat.clog_mono_right _ (by omega : n ≤ 2*n+1)
  calc
    _ ≤ 1000000*n*(2*(w+bits n+1))*(w+bits n+1)^2 := by
      unfold sortCost
      gcongr <;> omega
    _ = _ := by unfold budget rate₀; ring

theorem perm_id (z : Input n w) (h : n ≤ 1 ∨ w = 0) : perm z = Equiv.refl _ := by
  apply Tuple.sort_eq_refl_iff_monotone.mpr
  intro i j _
  rcases h with hn|hw
  · rw [show i = j from Fin.ext (by omega)]
  · subst w
    have hi : (key z i).val < 1 := (key z i).isLt
    exact le_of_eq (Fin.ext (by have : (key z j).val < 1 := (key z j).isLt; omega))

def src (z : Input n w) := z
def σ (z : Input n w) := small (perm z)

theorem sorted_from (hn : 0 < n) (w : ℕ) :
    From (@src n w) (fun z => (here z,σ z)) (3*budget n w) := by
  have hk : From (@src n w) key 0 := From.wires (fun i => ((From.self _).get i).fst)
  have hb := budget_ge n w
  by_cases h : n ≤ 1 ∨ w = 0
  · have hp (z : Input n w) : (here z,σ z) = (key z,address (k:=n)) := by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · simp [here,perm_id z h]
      · simp [σ,small,perm_id z h]
    simp only [hp]
    have h' : From (@src n w) (fun _ => address (k:=n)) 2 :=
      ⟨_,HasCost.const _ _,fun _ => rfl⟩
    exact (hk.pair h').weaken (by omega)
  have hd : 2 ≤ 2^w := Nat.one_lt_two_pow (by omega)
  have hw : CosetCode.w (2^w) ≤ w+bits n := by
    rw [CosetCode.w,Nat.clog_pow 2 w (by decide)]
    omega
  exact (hk.trans ((CosetSort.sort_pair n (2^w) (by omega) hd).restrict key)).weaken
    (by have := bill n w (2^w) hw; omega)

def digit (b : Bool) : Fin 2 := if b then 1 else 0

theorem digit_bit (b : Bool) : code (digit b) ⟨0,by decide⟩ = b := by
  cases b <;> rfl

theorem digit_cost : HasCost digit 0 := by
  apply HasCost.rewire (fun _ : Fin (width (Fin 2)) => (⟨0,by decide⟩ : Fin (width Bool)))
  intro b
  funext i
  have hi : i = ⟨0,by decide⟩ := Fin.ext (by change i.val = 0; have : i.val < 1 := i.isLt; omega)
  exact ((congrArg (code (digit b)) hi).trans (digit_bit b)).symm

end FourierSchur.QueryScan

end
end

-- Tensor Call Raw
section

/-! # Section 8. Disintegrating arbitrary amplitudes over matrix controls -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.TensorCall
open Model NandCompiler Control
open Tableaux (Word)
open SchurFront (VariableInput VarWord variableSource variableWord)
open ShuffleLift (slot)
open GridFlagAux (turn)
open scoped Classical

abbrev Raw (l a : ℕ) := ∀ k : Fin (l+1), Word k.val a → ℂ

variable {I : Type} [Fintype I] {l a t : ℕ}

def packed (x : Raw l a) : EuclideanSpace ℂ (VarWord l a) :=
  WithLp.toLp 2 fun y => x y.1 y.2

def weight (x : Raw l a) : ℂ := ‖packed x‖

theorem weight_sq (x : Raw l a) : ‖weight x‖^2 = ∑ k, ∑ y, ‖x k y‖^2 := by
  rw [weight,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    EuclideanSpace.norm_sq_eq,Fintype.sum_sigma]
  rfl

theorem weight_zero (x : Raw l a) : weight x = 0 ↔ x = 0 := by
  rw [weight,Complex.ofReal_eq_zero,norm_eq_zero]
  constructor
  · intro h
    exact funext fun k => funext fun y => congrArg (fun z : EuclideanSpace ℂ (VarWord l a) =>
      z ⟨k,y⟩) h
  · rintro rfl
    rfl

def vacuum (l a : ℕ) : VariableInput l a :=
  ⟨single (a:=a) (0 : Fin (l+1)) (fun _ => 1),by
    rw [single_norm]
    change (∑ _ : Word 0 a, ‖(1:ℂ)‖^2) = 1
    simp [Tableaux.Word]⟩

def normalize (x : Raw l a) : VariableInput l a :=
  if h : weight x = 0 then vacuum l a else
  ⟨(weight x)⁻¹ • x, by
    simp only [Pi.smul_apply,norm_smul,mul_pow,← Finset.mul_sum,← weight_sq]
    rw [norm_inv,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr h))]⟩

theorem factor (x : Raw l a) : weight x • (normalize x).val = x := by
  by_cases h : weight x = 0
  · rw [h,zero_smul,(weight_zero _).mp h]
  · rw [normalize,dif_neg h]
    exact smul_inv_smul₀ h x

def vector (ha : 2 ≤ a) (x : Raw l a) : Space (InputWidth l a) :=
  ∑ k, ∑ y, x k y • ket (variableWord ha k y)

theorem vector_smul (ha : 2 ≤ a) (c : ℂ) (x : Raw l a) :
    vector ha (c • x) = c • vector ha x := by
  simp only [vector,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

def physical (ha : 2 ≤ a) (p : I → Bits t) (x : I → Raw l a) : Space (t + InputWidth l a) :=
  ∑ i, slot (turn (flat t (InputWidth l a))) (p i) (vector ha (x i))

theorem assemble (ha : 2 ≤ a) (p : I → Bits t) (x : I → Raw l a)
    (μ : I → ℂ) (z : I → VariableInput l a) (hz : ∀ i, μ i • (z i).val = x i) :
    controlled p (variableSource ha ∘ z) μ = physical ha p x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hz i,vector_smul,map_smul]
  rfl

def transform (U : I → Mat a) (x : I → Raw l a) (i : I) : Raw l a :=
  fun k => SlotBlocks.tensor k.val (U i) (x i k)

theorem transform_factor {P : I → Mat a → Prop} (w : Data l a I P) (i : I) :
    w.weight i • (w.dst i).val = transform w.U (fun j => w.weight j • (w.src j).val) i := by
  funext k
  by_cases h : w.weight i = 0
  · simp [transform,h]
  rw [transform,Pi.smul_apply,Pi.smul_apply,w.step i h,map_smul]

end FourierSchur.TensorCall

end
end

-- Tensor Call Unitary
section

/-! # Section 8. Exact targets on every promised input -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorCall
open Matrix
open Tableaux (Word)
open SchurFront (VariableInput)
open HighestWeight (powerMatrix powerMatrix_adjoint powerMatrix_mul powerMatrix_one)
open scoped Classical

variable {I : Type} [Fintype I] {l a k : ℕ} {P : I → Mat a → Prop}

theorem tensor_ip {U : Mat a} (hU : U ∈ unitaryGroup (Fin a) ℂ) (x y : Word k a → ℂ) :
    Coset.ip (SlotBlocks.tensor k U x) (SlotBlocks.tensor k U y) = Coset.ip x y := by
  change star (powerMatrix k U *ᵥ x) ⬝ᵥ (powerMatrix k U *ᵥ y) = star x ⬝ᵥ y
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,← powerMatrix_adjoint,
    ← powerMatrix_mul,show Uᴴ * U = 1 from hU.1,powerMatrix_one,one_mulVec]

theorem tensor_mass {U : Mat a} (hU : U ∈ unitaryGroup (Fin a) ℂ) (x : Word k a → ℂ) :
    (∑ y, ‖SlotBlocks.tensor k U x y‖^2) = ∑ y, ‖x y‖^2 := by
  apply Complex.ofReal_injective
  simpa only [Coset.ip,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow]
    using tensor_ip hU x x

def output (U : Mat a) (hU : U ∈ unitaryGroup (Fin a) ℂ) (x : VariableInput l a) :
    VariableInput l a :=
  ⟨fun k => SlotBlocks.tensor k.val U (x.val k),by
    simp only [tensor_mass hU]
    exact x.property⟩

/-- Every normalized input and promised set of unitaries determines a
joint test. The matrix on an unoccupied control is unrestricted. -/
def Data.ofUnitary (U : I → Mat a) (μ : I → ℂ) (hμ : ∑ i, ‖μ i‖^2 = 1)
    (x : I → VariableInput l a) (hp : ∀ i, μ i ≠ 0 → P i (U i))
    (hu : ∀ i, μ i ≠ 0 → U i ∈ unitaryGroup (Fin a) ℂ) : Data l a I P where
  U := U
  weight := μ
  norm := hμ
  src := x
  dst i := if h : μ i ≠ 0 then output (U i) (hu i h) (x i) else x i
  promise := hp
  step i hi k := by rw [dif_pos hi]; rfl

theorem Data.dst_unique {w : Data l a I P} {i : I} (hi : w.weight i ≠ 0)
    (hu : w.U i ∈ unitaryGroup (Fin a) ℂ) :
    w.dst i = output (w.U i) hu (w.src i) :=
  Subtype.ext (funext (w.step i hi))

end FourierSchur.TensorCall

end
end

-- Tensor Factor
section

/-! # Section 8. The occupation coefficients of the joint row shuffle

The product of local multinomials is obtained by dividing the orbit of
the paired word by that of the row word. Empty rows contribute exactly one.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.TensorFactor
open Coset TensorFiber TensorBundle Finset
open scoped Classical

variable {l a b : ℕ}

def cnt (w : Tags l a) (y : Data l a) (r : Fin (a+1)) (j : Fin a) :=
  #{i : Fin l | w.val i = r ∧ y i = j}

def len (w : Tags l a) (r : Fin (a+1)) := #{i : Fin l | w.val i = r}

theorem total (w : Tags l a) (y : Data l a) (r : Fin (a+1)) :
    ∑ j, cnt w y r j = len w r := by
  let s := univ.filter fun i => w.val i = r
  have h : ∑ j, cnt w y r j = ∑ j, #{i ∈ s | y i = j} := by
    simp only [s,cnt,filter_filter]
  rw [h,sum_card_fiberwise_eq_card_filter]
  simp only [mem_univ,filter_true]
  rfl

theorem stab (m : Sorted l (Fin b)) :
    Fintype.card (Stabilizer m) = ∏ r, Nat.factorial #{i : Fin l | m.val i = r} := by
  rw [Fintype.card_congr (stabilizeRight m),DomMulAct.stabilizer_card]
  simp only [Fintype.card_subtype]

theorem freq (x : Word l (Fin b)) (r : Fin b) :
    #{i : Fin l | (sort x).val i = r} = #{i : Fin l | x i = r} := by
  rw [← Fintype.card_subtype,← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquiv (Tuple.sort x) (fun _ => Iff.rfl))

theorem freq_pair (w : Tags l a) (y : Data l a) (r : Fin (a+1)) (j : Fin a) :
    #{i : Fin l | (sort (put w.val y)).val i = finProdFinEquiv (r,j)} = cnt w y r j := by
  rw [freq]
  simp only [put,cnt,Equiv.apply_eq_iff_eq,Prod.mk.injEq]

theorem pair_stab (w : Tags l a) (y : Data l a) :
    Fintype.card (Stabilizer (sort (put w.val y))) =
      ∏ r, ∏ j, Nat.factorial (cnt w y r j) := by
  rw [stab,← Equiv.prod_comp finProdFinEquiv,Fintype.prod_prod_type]
  simp only [freq_pair]

theorem factor (w : Tags l a) (y : Data l a) :
    Fintype.card (Stabilizer w) =
    Fintype.card (Stabilizer (sort (put w.val y))) *
      ∏ r, Nat.multinomial univ (cnt w y r) := by
  rw [pair_stab,← prod_mul_distrib,stab]
  simp only [Nat.multinomial_spec,total,len]

theorem card (w : Tags l a) (y : Data l a) :
    Fintype.card (Orbit (sort (put w.val y))) = Fintype.card (Orbit w) *
      ∏ r, Nat.multinomial univ (cnt w y r) := by
  have hs := orbit_size w
  rw [factor w y,mul_comm (Fintype.card (Stabilizer _)),← mul_assoc] at hs
  apply Nat.mul_right_cancel (Fintype.card_pos_iff.mpr (stab_nonempty (sort (put w.val y))))
  rw [orbit_size,hs]

theorem ratio (w : Tags l a) (y : Data l a) :
    (Fintype.card (Orbit (sort (put w.val y))) : ℝ) / Fintype.card (Orbit w) =
      ∏ r, (Nat.factorial (len w r) : ℝ) / ∏ j, (Nat.factorial (cnt w y r j) : ℝ) := by
  let _ : Nonempty (Orbit w) := ⟨w.val, sort_id _⟩
  rw [card,Nat.cast_mul,mul_div_cancel_left₀ _ (by positivity),Nat.cast_prod]
  apply prod_congr rfl
  intro r _
  rw [← Nat.cast_prod,eq_div_iff (by exact_mod_cast (Nat.prod_factorial_pos _ _).ne'),mul_comm]
  exact_mod_cast (Nat.multinomial_spec univ (cnt w y r)).trans
    (congrArg Nat.factorial (total w y r))

theorem root (w : Tags l a) (y : Data l a) :
    (Real.sqrt (Fintype.card (Orbit (sort (put w.val y)))) : ℂ) =
      (Real.sqrt (Fintype.card (Orbit w)) : ℂ) *
      ∏ r, (Real.sqrt (Nat.multinomial univ (cnt w y r)) : ℂ) := by
  rw [card,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),Nat.cast_prod,
    Real.sqrt_prod _ (fun _ _ => Nat.cast_nonneg _),Complex.ofReal_mul,Complex.ofReal_prod]

theorem quotient (w : Tags l a) (y : Data l a) :
    amp (Orbit w) / amp (Orbit (sort (put w.val y))) =
      ∏ r, (Real.sqrt (Nat.multinomial univ (cnt w y r)) : ℂ) := by
  have h : (Real.sqrt (Fintype.card (Orbit w)) : ℂ) ≠ 0 :=
    fun he => nonzero w (inv_eq_zero.mpr he)
  unfold amp
  rw [root,div_inv_eq_mul,← mul_assoc,inv_mul_cancel₀ h,one_mul]

theorem normalized {w : Tags l a} {f : Data l a → ℂ} (hf : Fixed w f) (y : Data l a) :
    compress row val w f (sort (put w.val y)) =
      (∏ r, (Real.sqrt (Nat.multinomial univ (cnt w y r)) : ℂ)) * f y := by
  rw [paired row val hf _ (row_put _ _),val_put,mul_div_right_comm,quotient]

/-! # Section 8. Removing the zero padding row and reading physical occupancies -/
open TensorPad

theorem counted (ha : 2 ≤ a) (t : T l a) (y : Data l a) (r j : Fin a) :
    cnt (tag ha t) y r.castSucc j =
      TensorRows.count (t.val.1,TensorCall.rows ha t.val,y) j r := by
  unfold cnt TensorRows.count
  congr 1
  ext i
  by_cases hi : i.val < t.val.1.val
  · simp [tag_active ha t i hi,hi]
  · simp [tag_unused ha t i (le_of_not_gt hi),hi,(Fin.castSucc_lt_last r).ne']

variable [NeZero a]

theorem sentinel (ha : 2 ≤ a) (t : T l a) (z : Tableaux.Word t.val.1.val a) :
    Nat.multinomial univ (cnt (tag ha t) (pad t z) (Fin.last a)) = 1 := by
  rw [← Nat.multinomial_singleton (0 : Fin a)
    (cnt (tag ha t) (pad t z) (Fin.last a))]
  symm
  refine Nat.multinomial_congr_of_sdiff (subset_univ _) ?_ (fun _ _ => rfl)
  intro j hj
  have h : j ≠ 0 := by simpa using hj
  unfold cnt
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨_,he,hy⟩ := mem_filter.mp hi
  by_cases hi' : i.val < t.val.1.val
  · rw [tag_active _ _ _ hi'] at he
    exact (Fin.castSucc_lt_last _).ne he
  · simp only [pad,dif_neg hi'] at hy
    exact h hy.symm

theorem drop (ha : 2 ≤ a) (t : T l a) (z : Tableaux.Word t.val.1.val a) :
    (∏ r, (Real.sqrt (Nat.multinomial univ (cnt (tag ha t) (pad t z) r)) : ℂ)) =
      ∏ r : Fin a, (Real.sqrt
        (Nat.multinomial univ (cnt (tag ha t) (pad t z) r.castSucc)) : ℂ) := by
  rw [Fin.prod_univ_castSucc,sentinel,Nat.cast_one,Real.sqrt_one,Complex.ofReal_one,mul_one]

theorem padded (ha : 2 ≤ a) (x : SchurFront.VariableInput l a) (t : T l a)
    (z : Tableaux.Word t.val.1.val a) :
    compress row val (tag ha t) (f x t) (sort (put (tag ha t).val (pad t z))) =
      (∏ r : Fin a, (Real.sqrt
        (Nat.multinomial univ (cnt (tag ha t) (pad t z) r.castSucc)) : ℂ)) *
        TensorCall.block x t.val z := by
  rw [normalized (fixed ha x t),drop,f_pad]

end FourierSchur.TensorFactor

end
end

-- Tensor Pad Start
section

/-! # Section 8. Clean attachment of the row tags, including the unused suffix -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.TensorPad
open Tableaux (Word)
open TensorCall (Header header rows)
open SchurFront (VariableInput)
open BitCircuit RoutingCircuit NandCompiler GateBounds
open scoped Classical

variable {l a : ℕ}

def tagCost (l a : ℕ) := l*(4*bits (l+1)+5*bits (a+1)+9)
def rowCost (l a : ℕ) := l*(9*bits (a+l)+9)

theorem from_tags (ha : 2 ≤ a) :
    From (fun t : T l a => (t.val.1,rows ha t.val))
      (fun t => (tag ha t).val) (tagCost l a) := by
  let h := From.self (fun t : T l a => (t.val.1,rows ha t.val))
  apply From.tab
  intro i
  have he := SchurTrim.before i h.fst
  have hr := (h.snd.get i).map (SchurTrim.widen (show a ≤ a+1 by omega))
  have hg := SchurTrim.choose he hr
    (SchurTrim.constant (fun t : T l a => (t.val.1,rows ha t.val)) (Fin.last a))
  obtain ⟨p,hp,e⟩ := hg
  refine ⟨p,hp.mono (by change _ + _ + bits (a+1)*3 ≤ _; omega),fun t => ?_⟩
  rw [e]
  simp only [decide_eq_true_eq]
  rfl

theorem tag_bound (ha : 2 ≤ a) (hl : l ≤ a^2) {m : ℕ} (hm : m ≤ a+l) :
    bits m ≤ 2*(bits a+1) := by
  apply Nat.clog_le_of_le_pow
  rw [show 2*(bits a+1) = bits a*2+2 by omega,pow_add,pow_mul]
  have h : a ≤ 2^bits a := Nat.le_pow_clog (by decide) _
  nlinarith only [Nat.pow_le_pow_left h 2,hl,hm,ha]

theorem row_charge [NeZero l] (ha : 2 ≤ a) (hl : l ≤ a^2) :
    192*(rowCost l a+tagCost l a)+
      3*(2*width (Header l)+width (Fin (l+1))+l*(bits a+bits a+bits (a+1))) ≤
        100000*l*(bits a+1) := by
  have h₀ := NeZero.pos l
  have h₁ := tag_bound ha hl (m:=l+1) (by omega)
  have h₂ := Nat.mul_le_mul_left l h₁
  have h₃ := Nat.mul_le_mul_left l (tag_bound ha hl (m:=a+1) (by omega))
  have h₄ := Nat.mul_le_mul_left l (tag_bound ha hl le_rfl)
  have h₅ := Nat.mul_le_mul_left l (tag_bound ha hl (m:=l) (by omega))
  have h₆ := Nat.le_mul_of_pos_left (bits (l+1)) h₀
  have hw (n : ℕ) : width (Fin n) = bits n := rfl
  simp only [Header,width_product,LabelConversion.packed_width,hw,rowCost,tagCost]
  linarith only [h₂,h₃,h₄,h₅,h₆,Nat.zero_le l,Nat.zero_le (l*bits a)]

variable [NeZero l]

theorem from_header (ha : 2 ≤ a) :
    From (fun t : T l a => header t.val) (fun t => (tag ha t).val)
      (rowCost l a + tagCost l a) := by
  have h := (TensorCall.rows_from (l:=l) ha).restrict (Subtype.val : T l a → TensorCall.Key l)
  have r := (From.self (fun t : T l a => header t.val)).fst.pair h
  rw [zero_add] at r
  exact r.trans (from_tags ha)

theorem begin_pair (ha : 2 ≤ a) (hl : l ≤ a^2) :
    Reach (fun p : T l a × Word l a => ket (code (header p.1.val,p.1.val.1,p.2)))
      (fun p => ket (code ((header p.1.val,p.2),(tag ha p.1).val)))
      (100000*l*(bits a+1)) := by
  have h := From.self (fun p : T l a × Word l a => (header p.1.val,p.1.val.1,p.2))
  have g := From.self (fun p : T l a × Word l a => ((header p.1.val,p.2),(tag ha p.1).val))
  have hf := (h.fst.pair h.snd.snd).pair (h.fst.trans ((from_header ha).restrict Prod.fst))
  have hg := g.fst.fst.pair (g.fst.fst.fst.pair g.fst.snd)
  refine (Reach.of_from hf hg).mono ?_
  have hw (n : ℕ) : width (Fin n) = bits n := rfl
  simp only [Word,width_product,width_function,Fintype.card_fin,hw,zero_add,add_zero]
  have he := row_charge ha hl
  simp only [Header,width_product,hw] at he
  linarith only [he]

theorem start [NeZero a] (ha : 2 ≤ a) (hl : l ≤ a^2) :
    Reach (TensorCall.encoded (l:=l) ha)
      (fun x => ∑ t : T l a, ∑ y, f x t y • ket (code ((header t.val,y),(tag ha t).val)))
      (100000*l*(bits a+1)) := by
  obtain ⟨N,hi,ho,bi,bo,c,hc,e⟩ := begin_pair ha hl
  refine ⟨N,hi,ho,bi,bo,c,hc,fun x => ?_⟩
  have h (t : T l a) (y : Word l a) :
      Model.run c (ReachPad hi (ket (join (code (header t.val)) (join (code t.val.1) (code y))))) =
        ReachPad ho (ket (code ((header t.val,y),(tag ha t).val))) := by
    simpa only [DyadicFlag.code_pair] using e (t,y)
  rw [encoded ha x]
  simp only [map_sum,map_smul,h]

end FourierSchur.TensorPad

end
end

-- Tensor Pad Support
section

/-! # Section 8. The paired multiset is supported on valid row-count inputs -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorPad
open TensorBundle (row val put)
open SchurFront (VariableInput)
open TensorCall (rows)
open TensorFiber (compress)
open scoped Classical

abbrev Pairs (l a : ℕ) := Coset.Sorted l (Fin ((a+1)*a))

variable {l a : ℕ}

theorem row_mono (a : ℕ) : Monotone (row (a:=a)) := by
  intro i j hij
  exact Nat.div_le_div_right hij

theorem sort_row (μ : Pairs l a) :
    (Coset.sort (row ∘ μ.val)).val = row ∘ μ.val :=
  congrArg Subtype.val (Coset.sort_id ⟨row ∘ μ.val,(row_mono a).comp μ.property⟩)

theorem active_slot (ha : 2 ≤ a) (t : T l a) (μ : Pairs l a)
    (hr : row ∘ μ.val = (tag ha t).val) (i : Fin l) (hi : i.val < t.val.1.val) :
    (LabelConversion.slot (rows ha t.val i) (val (μ.val i))).val = (μ.val i).val := by
  have h := congrFun (TensorBundle.put_split μ.val) i
  rw [hr] at h
  change finProdFinEquiv ((tag ha t).val i,val (μ.val i)) = μ.val i at h
  rw [tag_active ha t i hi] at h
  have he := congrArg Fin.val h
  exact he

variable [NeZero a]

theorem support_row (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a) (μ : Pairs l a)
    (hμ : compress row val (tag ha t) (f x t) μ ≠ 0) :
    row ∘ μ.val = (tag ha t).val := by
  rw [← sort_row μ]
  suffices Coset.sort (row ∘ μ.val) = tag ha t from congrArg Subtype.val this
  by_contra h
  apply hμ
  change TensorFiber.lift row val (tag ha t) (f x t) μ.val / Coset.amp (Coset.Orbit μ) = 0
  rw [TensorFiber.lift,if_neg h,zero_div]

theorem support_word (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a) (μ : Pairs l a)
    (hμ : compress row val (tag ha t) (f x t) μ ≠ 0) :
    ∃ z, val ∘ μ.val = pad t z := by
  have h := TensorFiber.paired row val (fixed ha x t) μ.val (support_row ha x t μ hμ)
  rw [Coset.sort_id] at h
  by_cases hz : val ∘ μ.val ∈ Set.range (pad t)
  · obtain ⟨z,hz⟩ := hz
    exact ⟨z,hz.symm⟩
  · rw [f_off _ _ _ hz,mul_zero,zero_div] at h
    exact (hμ h).elim

theorem support (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a) (μ : Pairs l a)
    (hμ : compress row val (tag ha t) (f x t) μ ≠ 0) :
    row ∘ μ.val = (tag ha t).val ∧
    TensorRows.Valid (t.val.1,rows ha t.val,val ∘ μ.val) := by
  have hr := support_row ha x t μ hμ
  refine ⟨hr,?_,?_⟩
  · intro i hi
    refine ⟨TensorCall.row_unused ha t.val i hi,?_⟩
    obtain ⟨z,hz⟩ := support_word ha x t μ hμ
    change ((val ∘ μ.val) i).val = 0
    rw [hz,pad,dif_neg (not_lt.mpr hi)]
    rfl
  · intro i j hij hj
    change (LabelConversion.slot (rows ha t.val i) (val (μ.val i))).val ≤
      (LabelConversion.slot (rows ha t.val j) (val (μ.val j))).val
    rw [active_slot ha t μ hr i (lt_of_le_of_lt hij hj),active_slot ha t μ hr j hj]
    exact μ.property hij

end FourierSchur.TensorPad

end
end

-- Small Probability Product
section

/-! A.7. Each extra multiplication adds at most two units of truncation
error. All partial products stay in the unsigned fixed-point interval. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.SmallProbability
open scoped Classical
variable {p : ℕ} {a b : Word p} {x y e f : ℝ}

structure Lower (a : Word p) (x e : ℝ) : Prop where
  valid : 0 ≤ x ∧ x ≤ 1
  low : (a.toNat:ℝ) ≤ x*2^p
  high : x*2^p - a.toNat ≤ e

theorem Lower.bound (h : Lower a x e) : a.toNat ≤ 2^p := by
  have h' := h.low.trans (mul_le_of_le_one_left (by positivity) h.valid.2)
  exact_mod_cast h'

theorem Lower.floor (hx : 0 ≤ x ∧ x ≤ 1) (ha : a.toNat = ⌊x*2^p⌋₊) :
    Lower a x 1 := by
  have := hx.1
  refine ⟨hx,ha ▸ ?_,?_⟩
  · exact Nat.floor_le (by positivity)
  · rw [ha]
    linarith [Nat.lt_floor_add_one (x*2^p)]

theorem Lower.one (p : ℕ) : Lower (unit p) 1 0 := by
  have h : (unit p).toNat = 2^p := by
    rw [unit,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    exact pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)
  constructor
  · exact ⟨zero_le_one,le_rfl⟩
  · simp [h]
  · simp [h]

theorem Lower.multiply (ha : Lower a x e) (hb : Lower b y f) :
    Lower (mul p a b) (x*y) (e+f+1) := by
  let q := a.toNat*b.toNat / 2^p
  have hp : 0 < (2:ℕ)^p := by positivity
  have hq : q ≤ 2^p := by
    apply Nat.le_of_mul_le_mul_right _ hp
    exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul ha.bound hb.bound)
  have hm : (mul p a b).toNat = q := by
    rw [mul,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (hq.trans_lt (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)))
  have h₀ : (q:ℝ)*2^p ≤ (a.toNat:ℝ)*b.toNat := by
    exact_mod_cast Nat.div_mul_le_self (a.toNat*b.toNat) (2^p)
  have h₁ : (a.toNat:ℝ)*b.toNat < ((q:ℝ)+1)*2^p := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self q)
  obtain ⟨hx,hx'⟩ := ha.valid
  obtain ⟨hy,hy'⟩ := hb.valid
  have h₂ : (a.toNat:ℝ) * b.toNat ≤ x*2^p * (y*2^p) :=
    mul_le_mul ha.low hb.low (by positivity) (by positivity)
  have h₃ : (x*2^p - a.toNat)*y ≤ e :=
    (mul_le_of_le_one_right (sub_nonneg.mpr ha.low) hy').trans ha.high
  have h₄ : (a.toNat:ℝ) * (y*2^p - b.toNat) ≤ 2^p * f := by
    exact mul_le_mul (by exact_mod_cast ha.bound) hb.high (sub_nonneg.mpr hb.low) (by positivity)
  have hp' : 0 < (2:ℝ)^p := by positivity
  refine ⟨⟨mul_nonneg hx hy,mul_le_one₀ hx' hy hy'⟩,?_,?_⟩
  · rw [hm]
    apply le_of_mul_le_mul_right _ hp'
    linarith only [h₀,h₂]
  · rw [hm]
    apply le_of_mul_le_mul_right _ hp'
    linarith only [h₁,mul_le_mul_of_nonneg_right h₃ hp'.le,h₄]

end FourierSchur.SmallProbability

end
end

-- Tensor Rows Sort
section

/-! Section 8. Computing a retained sorted multiset in a Boolean circuit.
The unsorted state can stay in place for the inverse shuffle. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.TensorRows
open LabelConversion BitCircuit RoutingCircuit RoutingRecord NandCompiler
open LinearOccupationSort (sortBill)

variable {X : Type} {l m a : ℕ}

def keys (y : Source l a) := entries (bits (a*a)) (address y)

theorem key_order (ha : 2 ≤ a) (y : Source l a) :
    Tuple.sort (keys y) = perm y := by
  symm
  have he (i j : Fin l) : keys y i ≤ keys y j ↔ address y i ≤ address y j := by
    have hm := fits (a*a) (by positivity)
    exact num_le ((Nat.le_of_lt_succ (address y i).isLt).trans_lt hm)
      ((Nat.le_of_lt_succ (address y j).isLt).trans_lt hm)
  apply Tuple.eq_sort_iff.mpr
  exact ⟨fun i j hij => (he _ _).mpr (Tuple.monotone_sort (address y) hij),
    fun i j hij h => stable y i j hij (le_antisymm ((he _ _).mp h.le) ((he _ _).mp h.ge))⟩

def fee (l m a : ℕ) :=
  sortBill l (4*bits m+5) (4*width (Fin a)+5) (bits m) (width (Fin a))

theorem fee_le (h : 2 ≤ l) (hl : l ≤ m) (ha : a ≤ m) :
    fee l m a ≤ 3000000*m*D m^6 := by
  have hb : bits m = GateBounds.bits (2*m) := rfl
  have hd : GateBounds.bits l+0+1 ≤ D m := by
    have h₁ : GateBounds.bits l ≤ digits m := Nat.clog_le_of_le_pow
      (hl.trans (LabelConversion.fits m).le)
    unfold D
    omega
  have hc : GateBounds.bits (2*m) + width (Fin a) + 1 ≤ 3*D m := by
    have h₁ : width (Fin a) ≤ digits m :=
      Nat.clog_le_of_le_pow (ha.trans (LabelConversion.fits m).le)
    have h₂ := bits_le m
    unfold D at *
    omega
  refine (RefineSort.pass_bill (b:=width (Fin a)) h (d:=2*m) (h:=0)
    (p:=4*bits m+5) (a:=bits m) (by omega) (by omega)).trans ?_
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hl hc))
    (Nat.pow_le_pow_left hd 5)).trans ?_
  exact le_of_eq (by ring)

theorem sort_cost (ha : 2 ≤ a) (hl : l ≤ a^2) :
    From (fun y : Source l a => y) sort (budget a) := by
  by_cases h : 2 ≤ l
  case neg =>
    have he : (sort (a:=a) (l:=l)) = fun y => y := by
      funext y
      have hz : perm y = Equiv.refl _ := by
        apply Equiv.ext
        intro i
        exact Fin.ext (show (perm y i).val = i.val by omega)
      simp [sort,hz]
    rw [he]
    exact (From.self _).weaken (Nat.zero_le _)
  rw [sq] at hl
  let : NeZero a := ⟨by omega⟩
  let src := fun y : Source l a => y
  have hc := address_cost l a (bits (a*a))
  have route (p : Source l a → Fin l → Fin a) (hp : From src p 0) :
      From src (fun y => p y ∘ perm y) (0+l*addressCost l (bits (a*a)) + fee l (a*a) a) := by
    have hf := RefineSort.pass (show 0 < l by omega) (Fisher.word_lt (bits (a*a))) keys p
    rw [SortedJoin.width_word] at hf
    simp only [key_order ha] at hf
    exact (hp.pair hc).trans hf
  have h₁ := route (fun y => y.2.1) (From.self src).snd.fst
  have h₂ := route (fun y => y.2.2) (From.self src).snd.snd
  refine ((From.self src).fst.pair (h₁.pair h₂)).weaken ?_
  have h₃ := fee_le h hl (Nat.le_mul_of_pos_right a (by omega))
  have h₄ := Nat.mul_le_mul hl (address_le hl)
  change _ ≤ 1000000000000*(a*a)*D (a*a)^6
  linarith only [h₃,h₄,Nat.zero_le ((a*a)*D (a*a)^6)]

theorem copy_sorted (ha : 2 ≤ a) (hl : l ≤ a^2) :
    Reach (fun y : Source l a => ket (code y))
      (fun y => ket (code (y,sort y))) (210*budget a) := by
  have h := From.self (fun y : Source l a => y)
  have h' := h.pair (sort_cost ha hl)
  refine (Reach.of_from h' (From.self _).fst).mono ?_
  rw [width_product (Source l a) (Source l a)]
  have := width_bound ha hl
  omega

theorem count_unsorted (ha : 2 ≤ a) (hl : l ≤ a^2)
    (y : X → Source l a) (hy : ∀ x, Padded (y x)) :
    From y (fun x => ((y x).1,counts (y x))) (2*budget a) := by
  have h := ((sort_cost ha hl).restrict y).trans
    (encode ha hl (fun x => sort (y x)) (fun x => sort_valid _ (hy x)))
  rw [two_mul]
  simp only [sort_counts] at h
  exact h

end FourierSchur.TensorRows

end
end

-- Small Rows Path
section

/-! A.7. A path lists cells in tableau order. Within a row, the last
entry has column one less than the row length. Nonexistent rows have
length zero. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section
namespace FourierSchur.SmallRows
open Tableaux SmallCorner BitCircuit RoutingCircuit RoutingRecord SparseLookup Finset
open LabelConversion (idx digits idx_val idx_le expand Index)
open SmallValid (Path chunks blocks spanSize)
open AlphabetRestriction (lengths)
open scoped Classical
variable {k : ℕ} {s : Shape k}

def records (P : Path k) : Table (digits k) k := fun i =>
  (expand (P.data i).1,idx k ((P.data i).2.val+1))

def profile (s : Shape k) (i : Fin k) : Index k := idx k (lengths s i.val)

theorem expand_inj (k : ℕ) : Function.Injective (@expand k) := by
  intro i j e
  have h := congrArg Fin.val e
  rw [expand,expand,idx_val i.isLt.le,idx_val j.isLt.le] at h
  exact Fin.ext h

theorem ordered_path (T : SYT s) : Ordered (records (SmallValid.path T)) := by
  intro i j hij h
  let a := T.val.symm i
  let b := T.val.symm j
  have hr : row a = row b := expand_inj k h
  have hc : col a ≤ col b := by
    by_contra! hba
    have ht : b < a := by
      have hle : b ≤ a := ⟨hr.ge,hba.le⟩
      exact lt_of_le_not_ge hle (fun he => hba.not_ge he.2)
    have e := T.property ht
    change T.val (T.val.symm j) < T.val (T.val.symm i) at e
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at e
    exact e.not_ge hij
  exact (idx_le (col a).isLt (col b).isLt).mpr (Nat.succ_le_succ hc)

theorem matched (T : SYT s) (i : Fin k) :
    Match (records (SmallValid.path T)) (expand i) (profile s i) := by
  constructor
  · intro j e
    let a := T.val.symm j
    have hr : row a = i := expand_inj k e
    exact (idx_le (col a).isLt (length_le s i.val)).mpr (by
      rw [← hr]
      exact at_cell a)
  · intro h
    have hp : lengths s i.val ≠ 0 := by
      intro h₀
      apply h
      rw [profile,h₀]
      apply Fin.ext
      rw [idx_val (Nat.zero_le _)]
      rfl
    obtain ⟨a,hr,hc⟩ := (at_position s i.val (lengths s i.val - 1)).mp (by omega)
    refine ⟨T.val a,?_⟩
    simp only [records,SmallValid.path,Equiv.symm_apply_apply,profile]
    change expand (row a) = _ ∧ idx k ((col a).val+1) = _
    rw [Fin.ext hr,hc,Nat.sub_add_cancel (by omega)]
    exact ⟨rfl,rfl⟩

def group (hk : 0 < k) (a : Fin (blocks k)) (j : Fin (spanSize k)) :=
  expand (chunks hk a j)

theorem chunk_profile (hk : 0 < k) (T : SYT s) (a : Fin (blocks k)) :
    query hk (group hk a) (records (SmallValid.path T)) = profile s ∘ chunks hk a :=
  aggregate_eq hk _ (ordered_path T) _ _ (fun j => matched T _)

end FourierSchur.SmallRows

end
end

-- Coset First
section

/-! Lemma 4.1. A physical coset preparation with a dimension-independent
error guarantee on all superpositions of words. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CosetFirst
open Model NandCompiler Control BitCircuit RoutingCircuit Coset CosetCode
open CosetPhysical CosetRoute CosetBoundary
open ShuffleLift (slot)
open scoped Classical

variable {k d b r v G : ℕ}

def polynomial (b : ℕ) := 200000000000*(b+1)^3 + 10*Fisher.polynomial b

theorem budget_bound (k d b : ℕ) (hd : 2 ≤ d) (hb : w k ≤ b) :
    budget k d b ≤ k*w d*polynomial b := by
  have h₀ : 1 ≤ w d := Nat.clog_pos (by decide) hd
  have h₁ : w d+w k+1 ≤ 2*w d*(b+1) := by
    nlinarith only [hb,h₀,Nat.le_mul_of_pos_left b h₀]
  have hs := Nat.mul_le_mul (Nat.mul_le_mul_left (1000000*k) h₁)
    (Nat.pow_le_pow_left (Nat.succ_le_succ hb) 2)
  have h₂ := Nat.mul_le_mul_right (Fisher.polynomial b) (Nat.le_mul_of_pos_right k h₀)
  unfold budget sortCost polynomial
  nlinarith only [hs,h₂]

/-- The stated precision and gate count in Lemma 4.1. The output
permutation is the image list, padded by singleton fixed points. -/
theorem coset (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) (δ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    ∃ b, b ≤ Nat.clog 2 ⌈((k : ℝ)+2)/δ⌉₊ + 5 ∧
    ∃ u, u ≤ k*w d*polynomial b ∧ ∃ c : Circuit (n k d + m k + u),
      c.length ≤ k*w d*polynomial b ∧ (dagger c).length ≤ k*w d*polynomial b ∧
      ∀ a : Letters k d → ℂ,
        let input := ∑ x, a x • ket (inCode u x)
        let output := ∑ μ : Sorted k (Fin d), ∑ g : Perm k,
          fullJ a μ g • ket (outCode u μ g)
        ‖run c input - output‖ ≤ δ * ‖input‖ ∧
        ‖run (dagger c) output - input‖ ≤ δ * ‖input‖ := by
  have hδ₁ : δ ≤ 1 := by linarith
  have hs : 32*k ≤ 2^(keyBits k δ) := by
    have h : 32*(k:ℝ) ≤ 32*k/δ := by
      rw [le_div_iff₀ hδ]
      exact mul_le_of_le_one_right (by positivity) hδ₁
    exact_mod_cast h.trans (keyBits_size k δ)
  obtain ⟨u,hu,c,hc,h⟩ := prepare k d (keyBits k δ) hk hd hs
  obtain ⟨hb,hb'⟩ := keyBits_bound k hδ hδ₁
  have he := budget_bound k d (keyBits k δ) hd hb
  refine ⟨keyBits k δ,hb',u,hu.trans he,c,hc.trans he,by rw [dagger_cost]; exact hc.trans he,?_⟩
  intro a input output
  have hf : ‖run c input - output‖ ≤ δ * ‖input‖ :=
    (h a).trans (mul_le_mul_of_nonneg_right (keyBits_error k hδ) (norm_nonneg _))
  refine ⟨hf,?_⟩
  rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact hf

end FourierSchur.CosetFirst

end
end

-- Decode Bridge
section

/-! # Theorem 4.2. Reversible transfer to and from the preparation registers -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.DecodeBridge
open Model BitCircuit Control NandCompiler RoutingCircuit
open Tableaux hiding width
open LabelConversion (Packed digits tableau fullInput pack_cost_zero unpack_cost_zero)
open DecodeWiring (frame Frame fee)
open RefineCode (Label Data Tab data tab)
open FisherParallel (Raw)
open CosetCode (sortCost)
variable {n d a : ℕ}

structure Point (n d : ℕ) where
  l : SchurLabel n d
  T : SYT l.1
  support : Refines l.2.1 T

def Point.live (x : Point n d) : DecodeRoute.Live n d := ⟨tableau x.l,x.T,x.support⟩
def Point.pair (x : Point n d) : FourierLabel n := ⟨x.l.1,x.T,x.l.2.2⟩

abbrev Input (n d : ℕ) := Word n d × Frame n
abbrev Stage (n d a : ℕ) := ((Data n d × Tab n) × Raw a) × Tab n
abbrev O (n d : ℕ) := Packed n (LabelConversion.Record n d) × Packed n (Fin n × Fin n)
abbrev gap (n d : ℕ) := width (Input n d) - SchurCode.wires n d
abbrev Output (n d : ℕ) := O n d × Raw (gap n d)

def input (x : Point n d) : Input n d := (letters x.l.2.1,frame x.pair)
def staged (a : ℕ) (x : Point n d) : Stage n d a :=
  (((data (tableau x.l),tab x.T),⟨zeros a⟩),tab x.l.2.2)

def emptyTab (n : ℕ) : Tab n := fun i =>
  (⟨0,Nat.zero_lt_of_lt i.isLt⟩,⟨0,Nat.zero_lt_of_lt i.isLt⟩)

def init (a : ℕ) (l : SchurLabel n d) : Stage n d a :=
  (((data (tableau l),emptyTab n),⟨zeros a⟩),tab l.2.2)

def output (l : SchurLabel n d) : Output n d := (fullInput l,⟨zeros _⟩)

theorem empty_code (n : ℕ) : code (emptyTab n) = zeros (width (Tab n)) := by
  funext j
  obtain ⟨⟨i,k⟩,rfl⟩ := (loc (Fin n) (width (Fin n × Fin n))).surjective j
  rw [code_loc]
  change code (_,_) k = false
  rw [GridFlagAux.code_pair]
  obtain ⟨j,rfl⟩ := (flat (width (Fin n)) (width (Fin n))).surjective k
  cases j with
  | inl j => rw [pack_left,LabelConversion.code_fin]; simp [SchurCode.binary]
  | inr j => rw [pack_right,LabelConversion.code_fin]; simp [SchurCode.binary]

theorem input_width (n d : ℕ) : width (Input n d) = n*Nat.clog 2 d+(n*4+1)*digits n := by
  simp only [width_product,width_function,Fintype.card_fin]
  rfl

theorem output_width (n d : ℕ) : width (Output n d) = width (Input n d) := by
  change SchurCode.wires n d + (width (Input n d) - SchurCode.wires n d) = _
  apply Nat.add_sub_of_le
  rw [input_width]
  have h : Nat.clog 2 n ≤ digits n := Nat.clog_mono_right _ (Nat.le_succ _)
  unfold SchurCode.wires GateBounds.bits
  nlinarith only [Nat.mul_le_mul_left n h, Nat.zero_le (digits n)]

def firstFee (n d : ℕ) :=
  2*(4*n*fee n)+DecodeRoute.bill n d+2

def lastFee (n d : ℕ) :=
  2*(2+sortCost n d)+(n*4+1)*(digits n*2+2)

theorem forward (hn : 2 ≤ n) (hd : 2 ≤ d) (a : ℕ) :
    From (@input n d) (staged a) (firstFee n d) := by
  have h := From.self (@input n d)
  have k := h.snd.trans ((DecodeWiring.forward (show 0 < n by omega)).restrict Point.pair)
  have j := (h.fst.pair k.fst).trans ((DecodeRoute.forward hn hd).restrict Point.live)
  have b := (j.pair (h.map (HasCost.const _ (Raw.mk (zeros a))))).pair k.snd
  exact b.weaken (by unfold firstFee; omega)

theorem backward (hn : 2 ≤ n) (hd : 2 ≤ d) (a : ℕ) :
    From (@staged n d a) input (lastFee n d) := by
  have h := From.self (@staged n d a)
  have t := h.fst.fst.trans ((DecodeRoute.backward hn hd).restrict Point.live)
  have b := (t.snd.pair h.snd).trans ((DecodeWiring.backward n).restrict Point.pair)
  exact (t.fst.pair b).weaken (by unfold lastFee; omega)

theorem reset (n d a : ℕ) :
    From (@output n d) (init a) 4 ∧ From (@init n d a) output 2 := by
  have h := From.self (@output n d)
  have k := From.self (@init n d a)
  have w := h.fst.fst.map (unpack_cost_zero _ _)
  have p := h.fst.snd.map (unpack_cost_zero _ _)
  have u := w.pair (h.map (HasCost.const _ (emptyTab n)))
  refine ⟨(u.pair (h.map (HasCost.const _ (Raw.mk (zeros a))))).pair p,?_⟩
  have v := (k.fst.fst.fst.map (pack_cost_zero _ _)).pair (k.snd.map (pack_cost_zero _ _))
  exact v.pair (k.map (HasCost.const _ (Raw.mk (zeros (gap n d)))))

def cost (n d a : ℕ) := 192*(firstFee n d + lastFee n d + 6) +
  width (Input n d) + width (Stage n d a)

theorem first (hn : 2 ≤ n) (hd : 2 ≤ d) (a : ℕ) :
    PhysicalRouting.Reversible (@input n d) (staged a) (cost n d a) :=
  PhysicalRouting.realize (forward hn hd a) (backward hn hd a) _ (by unfold cost; omega)

theorem last (n d a : ℕ) :
    PhysicalRouting.Reversible (@output n d) (init a) (cost n d a) :=
  PhysicalRouting.realize (reset n d a).1 (reset n d a).2 _
    (by rw [output_width]; unfold cost; omega)

def padded {m k : ℕ} (e : m+k = width (Input n d)) (x : Bits m) : Bits (width (Input n d)) :=
  join x (zeros k) ∘ Fin.cast e.symm

def endCode (l : SchurLabel n d) :=
  padded (n:=n) (d:=d) (m:=SchurCode.wires n d) (k:=gap n d)
    (output_width n d) (SchurCode.output l)

theorem endCode_eq (l : SchurLabel n d) :
    code (output l) ∘ Fin.cast (output_width n d).symm = endCode l := by
  rw [output,GridFlagAux.code_pair,LabelConversion.full_input_bits]
  rfl

theorem startCode_eq (x : Point n d) :
    code (input x) = join (code (letters x.l.2.1))
      ((FourierCode.code n).output ⟨Fin.last n,x.pair⟩) := by
  rw [input,GridFlagAux.code_pair,DecodeWiring.frame_code]
  rfl

theorem change_width {X A B : Type} [Encoding A] [Encoding B] {G i : ℕ}
    {f : X → A} {g : X → B} (h : PhysicalRouting.Reversible f g G) (e : width A = i) :
    ∃ c : Circuit (i+(width B+G)), c.length ≤ G ∧
      ∀ x, run c (CosetPhysical.front (code (f x) ∘ Fin.cast e.symm) (width B) G) =
        CosetPhysical.back (code (g x)) i G := by
  subst i
  exact CosetPhysical.bridge h

end FourierSchur.DecodeBridge

end
end

-- Init Route
section

/-! # Algorithm 5.3. Collision flag and reversible initialization

A sorted word has no collisions just when its block-start map is the
identity. In this case the two sorted orderings uniquely recover the
permutation. In the other case we retain its full image register. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.InitRoute
open Tableaux BitCircuit CosetCode RoutingCircuit
open CosetBoundary (starts)
open CosetRoute (V small)
variable {k d : ℕ}

def payload (g : Perm k) (x : Word k d) : Word k d × Word k d × Bool × V k :=
  (x ∘ (g⁻¹ : Perm k),x,decide (¬ Function.Injective x),
    if Function.Injective x then (fun _ => 0) else images g)

def budget (k d : ℕ) := 5*CosetRoute.fee k d + 15*m k + 30

theorem bounded (hk : 2 ≤ k) (_hd : 2 ≤ d) :
    budget k d ≤ 100*sortCost k d := by
  obtain ⟨h₁,h₂⟩ := CosetFirst.size k d hk
  have hp : 2 ≤ sortCost k d := by
    exact hk.trans (by
      unfold sortCost
      exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 1000000)).trans
        ((Nat.le_mul_of_pos_right _ (by positivity : 0 < w d+w k+1)).trans
          (Nat.le_mul_of_pos_right _ (by positivity))))
  unfold budget
  omega

theorem injective_iff (x : Word k d) :
    Function.Injective x ↔ starts (Coset.sort x) = id := by
  have hs : Function.Injective (Coset.sort x).val ↔ Function.Injective x := by
    constructor
    · intro h i j e
      have e' : (Coset.sort x).val ((Tuple.sort x).symm i) =
          (Coset.sort x).val ((Tuple.sort x).symm j) := by
        simp [Coset.sort,e]
      exact (Tuple.sort x).symm.injective (h e')
    · exact fun h => h.comp (Tuple.sort x).injective
  rw [← hs]
  constructor
  · intro h
    funext i
    unfold starts
    split
    next hi =>
      rw [h (CosetBoundary.first_mem (Coset.sort x) ⟨i.val,hi⟩)]
      rfl
    · rfl
  · intro h i j e
    have ee := (CosetBoundary.equal (Coset.sort x) i j).mpr e
    rw [h] at ee
    exact Fin.ext (congrArg (@Fin.val (2^w k)) ee)

theorem neq_cost (b : ℕ) (y : Fin (2^b)) :
    HasCost (fun x => decide (x ≠ y)) (8*b+15) := by
  have hc := fin_compare (2^b)
  rw [Nat.clog_pow 2 b (by decide)] at hc
  unfold Compare at hc
  have hu := HasCost.const (Fin (2^b)) y
  have hv := HasCost.id (Fin (2^b))
  have he : (fun x => decide (x ≠ y)) =
      fun x => decide (x < y) || decide (y < x) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.or_eq_true]
    exact ne_iff_lt_or_gt
  rw [he]
  exact (BitArithmetic.gate (· || ·) (hc.comp (hu.pair hv))
    (hc.comp (hv.pair hu))).mono (by omega)

theorem flag (hk : 2 ≤ k) (hd : 2 ≤ d) :
    From (fun x : Word k d => x) (fun x => decide (¬ Function.Injective x))
      (2+sortCost k d+CosetBoundary.cost k d+(8*m k+15)) := by
  have h := (CosetSort.sort_from k d hk hd).trans
    ((CosetBoundary.compute k d).restrict Coset.sort)
  have f := (h.map (RectMark.addr_cost (V k))).map
    (neq_cost (m k) (RectMark.addr (id : V k)))
  refine SparseLookup.from_eq f ?_
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,ne_eq,RectMark.addr_inj.eq_iff,injective_iff]

theorem recover (g : Perm k) (x : Word k d) (hx : Function.Injective x) :
    Tuple.sort (Coset.move g x) * (Tuple.sort x)⁻¹ = g := by
  have h := congrArg Subtype.val (Coset.sort_move g x)
  apply Equiv.ext
  intro i
  have e := congrFun h ((Tuple.sort x).symm i)
  change x (g.symm (Tuple.sort (Coset.move g x) ((Tuple.sort x).symm i))) =
    x (Tuple.sort x ((Tuple.sort x).symm i)) at e
  rw [Equiv.apply_symm_apply] at e
  exact (g.symm_apply_eq.mp (hx e))

theorem forward (hk : 2 ≤ k) (hd : 2 ≤ d) :
    From (fun z : Perm k × Word k d => (images z.1,z.2))
      (fun z => payload z.1 z.2) (budget k d) := by
  let _ : NeZero d := ⟨by omega⟩
  let src := fun z : Perm k × Word k d => (images z.1,z.2)
  have u := From.self src
  have hy := CosetRoute.route_on (X:=Perm k × Word k d) (a:=d) (d:=d) hk
    (Nat.le_add_right (w d) (w k)) Prod.fst Prod.snd
    (CosetRoute.read (g:=Prod.fst) u.fst) u.snd
  have hf := u.snd.trans ((flag hk hd).restrict Prod.snd)
  have hz : From src (fun _ => (fun _ => 0 : V k)) 2 :=
    ⟨_,HasCost.const _ _,fun _ => rfl⟩
  let data := fun z : Perm k × Word k d =>
    (decide (¬ Function.Injective z.2),images z.1,(fun _ => 0 : V k))
  have t := From.self data
  have p := (hf.pair (u.fst.pair hz)).trans
    (t.fst.pair (t.fst.select t.snd.fst t.snd.snd))
  refine SparseLookup.from_eq ((hy.pair (u.snd.pair p)).weaken ?_) ?_
  · unfold budget CosetRoute.fee
    have he : width (V k) = m k := rfl
    rw [he]
    omega
  · intro z
    simp only [payload,data,src,Coset.move,decide_eq_true_eq,ite_not]

theorem backward (hk : 2 ≤ k) (hd : 2 ≤ d) :
    From (fun z : Perm k × Word k d => payload z.1 z.2)
      (fun z => (images z.1,z.2)) (budget k d) := by
  let src := fun z : Perm k × Word k d => payload z.1 z.2
  let p := fun z : Perm k × Word k d => Tuple.sort z.2
  let q := fun z : Perm k × Word k d => Tuple.sort (Coset.move z.1 z.2)
  have h := From.self src
  have hp : From src (fun z => small (p z)) (0+(2+sortCost k d)) :=
    h.snd.fst.trans ((CosetSort.sort_pair k d hk hd).snd.restrict Prod.snd)
  have hq : From src (fun z => small (q z)) (0+(2+sortCost k d)) :=
    h.fst.trans ((CosetSort.sort_pair k d hk hd).snd.restrict
      (fun z : Perm k × Word k d => Coset.move z.1 z.2))
  have hv := hq.trans (CosetRoute.full (g:=q) (From.self _))
  have t := From.self (fun z => (small (p z),images (q z)))
  have hc := (hp.pair hv).trans (CosetRoute.product d hk p q t.fst t.snd)
  let data := fun z : Perm k × Word k d => ((src z).2.2,images (q z * (p z)⁻¹))
  have u := From.self data
  have hr := (h.snd.snd.pair hc).trans (u.fst.fst.select u.fst.snd u.snd)
  refine SparseLookup.from_eq ((hr.pair h.snd.fst).weaken ?_) ?_
  · have he : width (V k) = m k := rfl
    unfold budget CosetRoute.fee
    rw [he]
    omega
  · intro z
    by_cases hi : Function.Injective z.2
    · simp [data,src,payload,hi,p,q,recover _ _ hi]
    · simp [data,src,payload,hi]

end FourierSchur.InitRoute

end
end

-- Original Alphabet Directions
section

/-! # The finite list of rational projectors spans all infinitesimal directions -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RationalPair
open DenseLibrary Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def axial (i : ι) : Ray ι := ray (Pi.single i 1) 1 (by simp [dotProduct_single])

def tone : Bool → ℂ
  | false => 1
  | true => Complex.I

theorem tone_unit (b : Bool) : star (tone b) * tone b = 1 := by
  cases b <;> simp [tone]

theorem tone_unit' (b : Bool) : tone b * star (tone b) = 1 := by
  rw [mul_comm,tone_unit]

def between (i j : ι) (h : i ≠ j) (b : Bool) : Ray ι :=
  ray (Pi.single i 1 + Pi.single j (tone b)) (1/2) (by
    simp [dotProduct_add,dotProduct_single,h,h.symm]
    rw [show conj (tone b) * tone b = 1 from tone_unit b]
    norm_num)

abbrev Tag (ι : Type) := ι × ι × Bool

def axis (t : Tag ι) : Ray ι :=
  if h : t.1 = t.2.1 then axial t.1 else between t.1 t.2.1 h t.2.2

omit [Fintype ι] in
theorem outer_single (i j : ι) (z w : ℂ) :
    vecMulVec (Pi.single i z) (Pi.single j w) = single i j (z*w) := by
  ext k l
  by_cases hk : i = k <;> by_cases hl : j = l <;>
    simp [vecMulVec_apply,hk,hl,eq_comm]

theorem axial_eq (i : ι) : (axial i).P = single i i 1 := by
  simp [axial,ray,Pi.star_single,outer_single]

theorem between_eq (i j : ι) (h : i ≠ j) (b : Bool) :
    (between i j h b).P = (1/2 : ℂ) •
      (single i i 1 + single i j (star (tone b)) + (single j i (tone b) + single j j 1)) := by
  simp only [between,ray,star_add,Pi.star_single,star_one,add_vecMulVec,vecMulVec_add,
    outer_single,tone_unit',one_mul,mul_one,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat]
  rw [add_add_add_comm]

def velocity (H : Subgroup (GroupU ι)) : Submodule ℝ (Mat ι) where
  carrier := {X | ∀ c : Mat ι →L[ℝ] ℝ, Attained H (c.smulRight X)}
  zero_mem' := by
    intro c
    simpa using attained_zero H
  add_mem' := by
    intro A B a b c
    have e : c.smulRight (A+B) = c.smulRight A + c.smulRight B := by
      apply ContinuousLinearMap.ext
      intro X
      simp [smul_add]
    rw [e]
    exact attained_add H (a c) (b c)
  smul_mem' := by
    intro r X a c
    have e : c.smulRight (r • X) = (r • c).smulRight X := by
      apply ContinuousLinearMap.ext
      intro Y
      simp [smul_smul,mul_comm]
    rw [e]
    exact a _

variable (V : Submodule ℝ (Mat ι))
  (hv : ∀ t : Tag ι, Complex.I • (axis t).P ∈ V)
include hv

theorem diagonal_velocity (i : ι) : single i i Complex.I ∈ V := by
  simpa [axis,axial_eq,smul_single] using hv (i,i,false)

theorem between_velocity (i j : ι) (h : i ≠ j) (b : Bool) :
    single i j (Complex.I * star (tone b)) + single j i (Complex.I * tone b) ∈ V := by
  have hm : Complex.I • (between i j h b).P ∈ V := by
    simpa [axis,h] using hv (i,j,b)
  have he : (2 : ℝ) • (Complex.I • (between i j h b).P) =
      single i i Complex.I + single i j (Complex.I * star (tone b)) +
        (single j i (Complex.I * tone b) + single j j Complex.I) := by
    rw [between_eq,smul_smul,← Complex.coe_smul,smul_smul]
    rw [show ((2 : ℝ) : ℂ) * (Complex.I * (1/2 : ℂ)) = Complex.I by push_cast; ring]
    simp [smul_add,smul_single]
  have hsub := V.sub_mem (V.sub_mem (V.smul_mem (2 : ℝ) hm) (diagonal_velocity V hv i))
    (diagonal_velocity V hv j)
  rw [he] at hsub
  convert hsub using 1
  abel

theorem real_velocity (i j : ι) :
    single i j (1 : ℂ) + single j i (-1 : ℂ) ∈ V := by
  by_cases h : i = j
  · subst j
    rw [← single_add,add_neg_cancel,single_zero]
    exact V.zero_mem
  simpa [tone] using between_velocity V hv i j h true

theorem imag_velocity (i j : ι) :
    single i j Complex.I + single j i Complex.I ∈ V := by
  by_cases h : i = j
  · subst j
    exact V.add_mem (diagonal_velocity V hv i) (diagonal_velocity V hv i)
  simpa [tone] using between_velocity V hv i j h false

theorem single_velocity (i j : ι) (z : ℂ) : skewProj ι (single i j z) ∈ V := by
  change ((skewAdjointPart ℝ (single i j z)) : Mat ι) ∈ V
  rw [skewAdjointPart_apply_coe,star_eq_conjTranspose,conjTranspose_single]
  apply V.smul_mem
  have e : single i j z - single j i (star z) =
      z.re • (single i j (1 : ℂ) + single j i (-1 : ℂ)) +
      z.im • (single i j Complex.I + single j i Complex.I) := by
    rw [smul_add,smul_add,add_add_add_comm,smul_single,smul_single,smul_single,smul_single,
      ← single_add,← single_add,sub_eq_add_neg,single_neg]
    simp only [Complex.real_smul,mul_one,mul_neg,Complex.re_add_im]
    congr 2
    apply Complex.ext <;> simp
  rw [e]
  exact V.add_mem (V.smul_mem _ (real_velocity V hv i j))
    (V.smul_mem _ (imag_velocity V hv i j))

theorem skew_velocity (A : Mat ι) : skewProj ι A ∈ V := by
  rw [matrix_eq_sum_single A,map_sum]
  apply V.sum_mem
  intro i _
  rw [map_sum]
  exact V.sum_mem (fun j _ => single_velocity V hv i j _)

omit hv in
theorem all_directions (H : Subgroup (GroupU ι)) (hc : IsClosed (H : Set (GroupU ι)))
    (hs : ∀ t : Tag ι, rotate (axis t) (4*angle) ∈ H) : Attained H (skewProj ι) := by
  have hd : ∀ t : Tag ι, Complex.I • (axis t).P ∈ velocity H :=
    fun t => attained_rotation H (axis t) (rotate_all H hc _ (hs t))
  let b := Module.finBasis ℝ (Mat ι)
  rw [← basis_velocity b]
  exact attained_sum H _ _ (fun i => skew_velocity (velocity H) hd (b i) _)

end FourierSchur.OriginalAlphabet.RationalPair

end
end

-- SK Compiler
section

/-! # Assembly of the integer search algorithm for A.6 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKCompiler
open Model Generation Library SpecialLibrary SKScales SKDictionary SKSelect SKBuild SKProgram
open LibrarySynthesis FlagPhase Control EffectiveLibrary

variable {G : Alphabet} {n k : ℕ}

/-- Fixed finite data: two tables and a letter used for padding. -/
structure Data (G : Alphabet) where
  sets : ∀ k, k = 1 ∨ k = 2 → Table (k+1)
  b : ℕ
  seed : ∀ k h, Seed G (sets k h) b
  letter : Gate 1
  mem : letter.U ∈ G letter.active

theorem fixed_data (hu : Universal G) (hc : Closed G) : Nonempty (Data G) := by
  have h : ∀ k : ℕ, k = 1 ∨ k = 2 → ∃ (D : Table (k+1)) (b : ℕ), Seed G D b :=
    fun k hk => start hu hc (by omega) (by omega)
  choose D b hd using h
  let c := max (b 1 (Or.inl rfl)) (b 2 (Or.inr rfl))
  obtain ⟨g,hg⟩ := SKPadding.letter (n := 0) hu
  refine ⟨⟨D,c,fun k hk => ⟨SKSchedule.increase (hd k hk).1 ?_,(hd k hk).2⟩,g,hg⟩⟩
  rcases hk with rfl|rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

abbrev Feed (n : ℕ) := ∀ g : Gate n, ℕ → Numerators g.active
abbrev Access := ∀ k : ℕ, UnitaryOn k → ℕ → Numerators k
def Reliable (G : Alphabet) (Y : Access) :=
  ∀ k, ∀ U ∈ G k, ∀ p, Accurate U (Y k U p) p

def source (Y : Access) (n : ℕ) : Read n :=
  SKEvaluate.eval fun g => Y g.active g.U

def localWord (B : Data G) (Y : Access) (k : ℕ) (hk : k=1 ∨ k=2)
    (A : ℕ → Numerators k) (N : ℕ) : Circuit (k+1) :=
  program (source Y (k+1)) (B.sets k hk) (fun p => SKFlagged.table (A p)) (Nat.log 2 N)

def bound (B : Data G) (N : ℕ) := B.b * (1 + Nat.log 2 N)^26

theorem local_correct (hc : Closed G) (B : Data G) {Y : Access} (hy : Reliable G Y)
    (hk : k = 1 ∨ k = 2) {U : UnitaryOn k} (A : ℕ → Numerators k)
    (ha : ∀ p, Accurate U (A p) p) (N : ℕ) :
    let w := localWord B Y k hk A N
    Allowed G w ∧ w.length ≤ bound B N ∧ Near (run w) (flagged U) (1 / (N+1:ℝ)) := by
  have hn : k+1 ≤ 3 := by omega
  have hm : Sound G (source Y (k+1)) :=
    SKRefine.sound hn _ fun g hg p => hy g.active g.U hg p
  obtain ⟨h,_,hl,he⟩ := stages hm hc hn (B.seed k hk) _ (flagged_det U)
    (fun p => SKFlagged.accurate (ha p)) (Nat.log 2 N)
  refine ⟨h,hl.trans_eq ?_,fun x hx => (he x hx).trans (inverse_precision N)⟩
  unfold SKSchedule.limit bound
  rw [Nat.add_comm 1]
  ring

def step (B : Data G) (Y : Access) (A : Feed n) (N : ℕ) (g : Gate n) : Circuit (n+1) :=
  place (withFlag g.wires) (localWord B Y g.active g.arity (A g) N)

theorem step_correct (hc : Closed G) (B : Data G) {Y : Access} (hy : Reliable G Y)
    (g : Gate n) (A : Feed n) (ha : ∀ p, Accurate g.U (A g p) p) (N : ℕ) :
    Allowed G (step B Y A N g) ∧ (step B Y A N g).length ≤ bound B N ∧
    Implements (step B Y A N g) (clean n 1) ((clean n 1).comp g.act.toLinearIsometry)
      (1 / (N+1:ℝ)) := by
  let c := localWord B Y g.active g.arity (A g) N
  obtain ⟨hc',hl,he⟩ := local_correct hc B hy g.arity (A g) ha N
  have hh : ‖difference (run c) (flagged g.U)‖ ≤ 1 / (N+1:ℝ) :=
    ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) he
  refine ⟨allowed_place _ hc', by rw [step,place_length]; exact hl,?_⟩
  intro x hx
  change ‖run (place (withFlag g.wires) c) (clean n 1 x) -
    clean n 1 (extend g.wires g.U x)‖ ≤ _
  rw [run_place,← extend_flagged,← difference_apply]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  rw [extend_error, LinearIsometry.norm_map, hx, mul_one]
  exact hh

end FourierSchur.SKCompiler

end
end

-- TM Div
section

/-! # Exact polynomial-time Euclidean division of binary integers -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.TMDiv
open Computability EffectiveLibraryBits EffectiveLibraryBinary TMRequest
open Polynomial
open FlipTM (value)

abbrev State := Digits × ℕ × ℕ × ℕ

def advance (d q r : ℕ) (b : Bool) : ℕ × ℕ :=
  let t := 2*r + b.toNat
  if d = 0 then (0,t)
  else if d ≤ t then (2*q+1,t-d) else (2*q,t)

theorem identity (x d : ℕ) (b : Bool) :
    advance d (x/d) (x%d) b = ((2*x+b.toNat)/d, (2*x+b.toNat)%d) := by
  by_cases hd : d = 0
  · simp [advance,hd]
  have h := Nat.mod_add_div x d
  have ht := Nat.mod_lt x (Nat.pos_of_ne_zero hd)
  have hc : b.toNat ≤ 1 := by cases b <;> decide
  unfold advance
  simp only [if_neg hd]
  split_ifs with h₁
  · symm
    rw [Prod.mk.injEq, Nat.div_mod_unique (Nat.pos_of_ne_zero hd)]
    rw [Nat.mul_add, Nat.mul_one, show d * (2 * (x/d)) = 2 * (d * (x/d)) by ring]
    omega
  · symm
    rw [Prod.mk.injEq, Nat.div_mod_unique (Nat.pos_of_ne_zero hd)]
    rw [show d * (2 * (x/d)) = 2 * (d * (x/d)) by ring]
    omega

def step (s : State) : State :=
  (s.1.tail,s.2.1,advance s.2.1 s.2.2.1 s.2.2.2 (head s.1))

theorem fast_step : Fast step := by
  have s : Fast (fun s : State => s) := fast_id
  have d := s.snd.fst
  have q := s.snd.snd.fst
  have r := s.snd.snd.snd
  have t₂ := fast_const (α:=State) (2:ℕ)
  have t₀ := fast_const (α:=State) (0:ℕ)
  have t₁ := fast_const (α:=State) (1:ℕ)
  have hb : Fast (fun s : State => (head s.1).toNat) := by
    have he : (fun s : State => (head s.1).toNat) =
        (fun s => if head s.1 then 1 else 0) := by
      funext s
      cases head s.1 <;> rfl
    rw [he]
    exact s.fst.head.branch t₁ t₀
  have ht := nat_add.comp ((nat_mul.comp (t₂.pair r)).pair hb)
  have hq := nat_mul.comp (t₂.pair q)
  have one := (nat_add.comp (hq.pair t₁)).pair (nat_sub.comp (ht.pair d))
  have hh := (nat_le.comp (d.pair ht)).branch one (hq.pair ht)
  have hr := (nat_eq.comp (d.pair t₀)).branch (t₀.pair ht) hh
  simp only [decide_eq_true_eq] at hr
  exact s.fst.tail.pair (d.pair hr)

theorem step_spec (d : ℕ) (xs ys : Digits) :
    step^[xs.length] (xs.reverse ++ ys,d,0,0) =
      (ys,d,value xs / d,value xs % d) := by
  induction xs generalizing ys with
  | nil => simp [value]
  | cons b xs ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      Function.iterate_succ_apply',ih]
    rw [step,identity,value_cons]
    rfl

theorem bit_size (d q r : ℕ) (b : Bool) :
    size (advance d q r b).1 ≤ size q + 1 ∧ size (advance d q r b).2 ≤ size r + 1 := by
  have hq := value_lt q
  have hr := value_lt r
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  unfold advance
  dsimp only
  split_ifs <;> constructor <;> apply size_bound <;> rw [pow_succ] <;> dsimp <;> omega

theorem step_size (s : State) (j : ℕ) : size (step^[j] s) ≤ size s + 3*j := by
  have h (t : State) : size (step t) ≤ size t + 3 := by
    obtain ⟨xs,d,q,r⟩ := t
    obtain ⟨u,v⟩ := bit_size d q r (head xs)
    have he := size_pair (advance d q r (head xs)).1 (advance d q r (head xs)).2
    rw [Prod.mk.eta] at he
    simp only [step,size_pair,size_list,List.length_tail]
    omega
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',Nat.mul_succ]
    exact (h _).trans (by omega)

theorem nat_div_mod : Fast (fun z : ℕ × ℕ => (z.1 / z.2, z.1 % z.2)) := by
  have h : Fast (fun z : ℕ × ℕ => z) := fast_id
  have a := bits.comp h.fst
  have hi := (fast_reverse.comp a).pair (h.snd.pair (fast_const ((0,0) : ℕ × ℕ)))
  have f := EffectiveLibraryBits.iterate a hi fast_step (4*X+10) (by
    rintro ⟨x,d⟩ j hj
    refine (step_size _ _).trans ?_
    simp only [size_pair,size_list,List.length_reverse,eval_add,eval_mul,eval_X,eval_ofNat]
    have h0 : size (0:ℕ) = 0 := rfl
    change j ≤ (encodeNat x).length at hj
    rw [← size_nat] at hj
    rw [← size_nat]
    omega)
  have hh (m d : ℕ) := step_spec d (encodeNat m) []
  simp only [List.append_nil,value_encode] at hh
  simp only [hh] at f
  exact f.snd.snd

theorem nat_div : Fast (fun z : ℕ × ℕ => z.1 / z.2) := nat_div_mod.fst

theorem nat_mod : Fast (fun z : ℕ × ℕ => z.1 % z.2) := nat_div_mod.snd

def signed (x : ℤ) (b : ℕ) : ℤ :=
  if b = 0 then 0 else if x < 0 then -((↑((x.natAbs-1)/b + 1)):ℤ)
  else (x.natAbs / b : ℕ)

theorem signed_eq (x : ℤ) (b : ℕ) : signed x b = x / (b:ℤ) := by
  cases b with
  | zero => simp [signed]
  | succ b =>
    cases x with
    | ofNat a => simp [signed]
    | negSucc a =>
      rw [signed,if_neg (Nat.succ_ne_zero b),if_pos (by omega)]
      change -((↑(a/(b+1)+1)):ℤ) = _
      rfl

theorem fast_signed : Fast (fun z : ℤ × ℕ => signed z.1 z.2) := by
  have h : Fast (fun z : ℤ × ℕ => z) := fast_id
  have u := magnitude.comp h.fst
  have t := fast_const (α:=ℤ × ℕ) (1:ℕ)
  have qa := nat_div.comp ((nat_sub.comp (u.pair t)).pair h.snd)
  have a := int_neg.comp (nat_cast.comp (nat_add.comp (qa.pair t)))
  have b := nat_cast.comp (nat_div.comp (u.pair h.snd))
  have r := (sign.comp h.fst).branch a b
  have f := (nat_eq.comp (h.snd.pair (fast_const 0))).branch (fast_const (0:ℤ)) r
  simp only [decide_eq_true_eq] at f
  exact f

theorem unsigned (x y : ℤ) :
    (if y < 0 then -signed x y.natAbs else signed x y.natAbs) = x/y := by
  rw [signed_eq]
  split_ifs with h
  · rw [show (↑y.natAbs:ℤ) = -y by omega, Int.ediv_neg,neg_neg]
  · rw [show (↑y.natAbs:ℤ) = y by omega]

theorem int_div : Fast (fun x : ℤ × ℤ => x.1 / x.2) := by
  have h : Fast (fun z : ℤ × ℤ => z) := fast_id
  have b := fast_signed.comp (h.fst.pair (magnitude.comp h.snd))
  have hh := (sign.comp h.snd).branch (int_neg.comp b) b
  simp only [decide_eq_true_eq,unsigned] at hh
  exact hh

theorem int_mod : Fast (fun x : ℤ × ℤ => x.1 % x.2) := by
  have h : Fast (fun z : ℤ × ℤ => z) := fast_id
  have f := int_sub.comp (h.fst.pair (int_mul.comp (h.snd.pair int_div)))
  simp only [← Int.emod_def] at f
  exact f

end FourierSchur.TMDiv

end
end

-- TM List
section

/-!
# TM2 map and flatMap, with a shared auxiliary tape
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMList
open Computability Model.Generation EffectiveLibraryTime EffectiveLibraryScan
open EffectiveLibraryFrame EffectiveLibraryLoop EffectiveLibraryBits
open Polynomial

variable {ι α β γ : Type} {w : ι → ℕ} {x aux : ι → Tape}
  {xs : ι → List Tape} {f : ι → Tape → Tape}

theorem writes_flatMap (ha : Writes w x aux) (hl : Writes w x (fun i => seq (xs i)))
    (hf : Writes (fun t : Items xs => w t.val.1)
      (fun t => pack (aux t.val.1) t.val.2) (fun t => f t.val.1 t.val.2)) :
    Writes w x (fun i => (xs i).flatMap (f i)) := by
  exact traverse (xs := xs) (e := id) (f := f) ha hl hf

theorem writes_map (ha : Writes w x aux) (hl : Writes w x (fun i => seq (xs i)))
    (hf : Writes (fun t : Items xs => w t.val.1)
      (fun t => pack (aux t.val.1) t.val.2) (fun t => f t.val.1 t.val.2)) :
    Writes w x (fun i => seq ((xs i).map (f i))) := by
  refine writes_congr (writes_flatMap (xs := xs) (f := fun i a => pack (f i a) [])
    ha hl (writes_pack hf (hf.then_apply (Poly.const [])))) ?_
  exact fun i => (store_map id (f i) (xs i)).symm

theorem writes_poly_items (ha : Writes w x aux) (hl : Writes w x (fun i => seq (xs i)))
    {g : Tape → Tape} (hg : Poly g) :
    Writes (fun t : Items xs => w t.val.1)
      (fun t => pack (aux t.val.1) t.val.2) (fun t => g (pack (aux t.val.1) t.val.2)) := by
  obtain ⟨P,hP⟩ := ha.output_bound
  obtain ⟨Q,hQ⟩ := hl.output_bound
  apply hg.apply (Q := 2*P + 1 + Q)
  intro t
  rw [pack_length,eval_add,eval_add,eval_mul,eval_ofNat,eval_one]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hP _)) _)
    ((item_le id t.property).trans (hQ _))

theorem writes_poly_flatMap (ha : Writes w x aux) (hl : Writes w x (fun i => seq (xs i)))
    {g : Tape → Tape} (hg : Poly g) :
    Writes w x (fun i => (xs i).flatMap (fun a => g (pack (aux i) a))) := by
  exact writes_flatMap (xs := xs) (f := fun i a => g (pack (aux i) a)) ha hl
    (writes_poly_items ha hl hg)

theorem writes_poly_map (ha : Writes w x aux) (hl : Writes w x (fun i => seq (xs i)))
    {g : Tape → Tape} (hg : Poly g) :
    Writes w x (fun i => seq ((xs i).map (fun a => g (pack (aux i) a)))) := by
  exact writes_map (xs := xs) (f := fun i a => g (pack (aux i) a)) ha hl
    (writes_poly_items ha hl hg)

variable [Data α] [Data β] [Data γ]

theorem item_size {b : β} {z : α × Rows β} (hb : b ∈ z.2.vals) :
    size (z.1,b) ≤ size z := by
  rcases z with ⟨a,z⟩
  rw [size_pair,size_pair]
  exact Nat.add_le_add_left (item_le code hb) _

theorem fast_emit {g : α × β → Tape} (hg : Fast g) :
    Fast (fun z : α × Rows β => z.2.vals.flatMap (fun b => g (z.1,b))) := by
  let rows := fun z : α × Rows β => z.2.vals
  have h := fast_id (α := α × Rows β)
  refine traverse (xs := rows) (e := code) (aux := fun z : α × Rows β => code z.1)
    (f := fun z b => g (z.1,b)) h.fst h.snd ?_
  exact Writes.reindex hg (fun t : Items rows => (t.val.1.1,t.val.2)) X
    (fun t => by rw [eval_X]; exact item_size (z := t.val.1) t.property)

theorem fast_flatMap {f : α × β → Rows γ} (hf : Fast f) :
    Fast (fun z : α × Rows β => Rows.mk (z.2.vals.flatMap (fun y => (f (z.1,y)).vals))) := by
  have h := fast_emit (g := fun v => code (f v)) hf
  exact writes_congr h (fun z => (store_flatMap code (fun y => (f (z.1,y)).vals) z.2.vals).symm)

theorem fast_singleton : Fast (fun b : β => Rows.mk [b]) := by
  have h := fast_id (α := β)
  have hs : Writes size code (fun b : β => pack (code b) []) :=
    writes_pack (y := code) (z := fun _ => []) h (Writes.then_apply h (Poly.const []))
  exact writes_congr hs (fun b => (store_cons code b []).symm)

theorem fast_map {f : α × β → γ} (hf : Fast f) :
    Fast (fun z : α × Rows β => Rows.mk (z.2.vals.map (fun y => f (z.1,y)))) := by
  have h := fast_emit (g := fun v => code (Rows.mk [f v])) (fast_singleton.comp hf)
  refine writes_congr h ?_
  intro z
  change (z.2.vals.flatMap (fun y => store code [f (z.1,y)])) =
    store code (z.2.vals.map (fun y => f (z.1,y)))
  rw [store_map]
  simp [store,pack]

theorem fast_concat : Fast (fun z : Rows Tape => z.vals.flatten) := by
  have h := fast_emit (g := fun z : Tape × Tape => z.2) (fast_id (α := Tape × Tape)).snd
  have h' := h.comp ((fast_const ([] : Tape)).pair (fast_id (α := Rows Tape)))
  change Fast (fun z : Rows Tape => z.vals.flatMap id) at h'
  simpa only [List.flatMap_id] using h'

end FourierSchur.TMList

end
end

-- Query Capacity Layout
section

/-! # Lemma 6.1. Fitting a pulse to the reversible capacity router

The index set of *all* alphabet rectangles may be large. Only occupied
rectangles appear in the packed input. The embedding below assigns their
names and addresses. The circuit accepts every valid assignment, and
its control superposition does not have to be fixed in advance.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacity
open Finset PrefixCoordinates Capacity CapacityCircuit CapacityOrder RoutingRecord
open CapacityPayload CapacityInput
variable {ι α : Type*} [Fintype ι] {M k b : ℕ}

theorem pack (m : ι → ℕ) (hm : ∀ i, m i ≤ M) (ht : ∑ i, m i ≤ 2*M)
    (v : ι → ℕ → Word b) :
    ∃ (x : Layout (2*M) b) (f : {i // 0 < m i} ↪ Fin (2*M)),
      (∀ i, x.len i ≤ M) ∧ (∀ i, x.len (f i) = m i.val) ∧
      (∀ i, x.value (f i) = v i.val) ∧ (∀ j ∉ Set.range f, x.len j = 0) := by
  let A := {i // 0 < m i}
  have hs : ∑ i : A, m i.val = ∑ i, m i := by
    apply Fintype.sum_of_injective (fun i : A => i.val) Subtype.val_injective
    · intro j hj
      exact Nat.eq_zero_of_not_pos (fun hp => hj ⟨⟨j,hp⟩,rfl⟩)
    · exact fun _ => rfl
  have hc : Fintype.card A ≤ Fintype.card (Fin (2*M)) := by
    rw [Fintype.card_fin]
    calc
      _ = ∑ _i : A, 1 := by simp
      _ ≤ ∑ i : A, m i.val := sum_le_sum fun i _ => i.property
      _ ≤ 2*M := hs.trans_le ht
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let len := Function.extend f (fun i => m i.val) (fun _ => 0)
  let val := Function.extend f (fun i => v i.val) (fun _ _ => 0)
  have hl (i) : len (f i) = m i.val := f.injective.extend_apply _ _ _
  have hz (j) (hj : j ∉ Set.range f) : len j = 0 := Function.extend_apply' _ _ _ hj
  have hsum := Fintype.sum_of_injective f f.injective (fun i => m i.val) len hz (fun i => (hl i).symm)
  obtain ⟨x,hx,hv⟩ := layout_exists len val ((hsum.symm.trans hs).trans_le ht)
  refine ⟨x,f,?_,by rw [hx]; exact hl,?_,by rw [hx]; exact hz⟩
  · rw [hx]
    intro j
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hj
      exact (hl i).trans_le (hm _)
    · rw [hz j hj]
      exact Nat.zero_le _
  · rw [hv]
    exact fun i => f.injective.extend_apply _ _ _

theorem Pulse.pack [DecidableEq α] {p : ι → Rect (Sites k) α} (hp : Pulse p)
    (word : Sites k → α) (a d : Bool) (hk : k ≤ M) (v : ι → ℕ → Word b) :
    let m := fun i => occupied word a d (p i)
    ∃ (x : Layout (2*M) b) (f : {i // 0 < m i} ↪ Fin (2*M)),
      (∀ i, x.len i ≤ M) ∧ (∀ j ∉ Set.range f, x.len j = 0) ∧
      ∀ i, x.len (f i) = m i.val ∧ x.value (f i) = v i.val ∧
        let K := cap M (m i.val)
        f i ∈ bucket M x.len K ∧ rank x (stride K) (f i) < 4*M/K := by
  intro m
  have hm (i) : m i ≤ M := (occupied_le ..).trans hk
  obtain ⟨x,f,hx,hl,hv,hz⟩ := QueryCapacity.pack m hm (hp.total word a d hk) v
  refine ⟨x,f,hx,hz,?_⟩
  intro i
  refine ⟨hl i,hv i,?_⟩
  have hi : f i ∈ bucket M x.len (cap M (m i.val)) := by
    rw [bucket,mem_filter,hl]
    exact ⟨mem_univ _,i.property,rfl⟩
  exact ⟨hi,(index_bound x hx (cap_mem (hm i.val)) _ hi).1⟩

end FourierSchur.QueryCapacity

end
end

-- Query Key
section

/-! # Lemma 6.1. Circuit for the simultaneous cut keys

Site masks are static. A dynamic letter selects its half-open alphabet cell.
Inactive positions receive distinct keys with a separate validity bit.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.QueryKey
open Finset RoutingCircuit BitCircuit QueryCapacity
open scoped Classical
variable {n d k : ℕ} {S : Type} [Fintype S] [DecidableEq S]

abbrev Item (S : Type) (d : ℕ) := Rect S (Fin d) × Finset (Fin d)
abbrev Layer (S : Type) (d : ℕ) := List (Item S d)

abbrev Raw (n d : ℕ) := (Bool × Fin (n+1)) × BitVec (bits d) × BitVec (bits d)

def keyBits (n d : ℕ) := 1 + Nat.clog 2 (n+1) + (bits d + bits d)

def index (e : Fin n ≃ S) (A : Finset S) : Fin (n+1) :=
  if h : A.Nonempty then ((A.image e.symm).min' (h.image _)).castSucc else Fin.last n

def arms (row : Layer S d) (s : S) : Finset S :=
  univ.filter (fun t => ∃ r ∈ row, s ∈ r.1.sites ∧ t ∈ r.1.sites)

def side (row : Layer S d) (s : S) : Bool :=
  decide (∃ r ∈ row, s ∈ r.1.B)

def live (row : Layer S d) (s : S) : Bool :=
  decide (∃ r ∈ row, s ∈ r.1.sites)

def selectKey (i : Fin n) (id : Fin (n+1)) (u : Bool) (b : Bool)
    (s : Reg (bits d)) : Raw n d × Bool :=
  (if u && (s.2.1+1).ult s.2.2 then ((true,id),s.2)
    else ((false,i.castSucc),0,0), b)

def codeKey (e : Fin n ≃ S) (row : Layer S d) (k : ℕ) (i : Fin n) (j : Fin d) :=
  selectKey (d:=d) i (index e (arms row (e i))) (live row (e i)) (side row (e i)) (registers k j)

def encode (e : Fin n ≃ S) (row : Layer S d) (k : ℕ) (x : Fin n → Fin d) :
    Fin n → RoutingRecord.Word (keyBits n d) × Bool := fun i =>
  (RectMark.addr (codeKey e row k i (x i)).1,(codeKey e row k i (x i)).2)

def choiceFee (n d : ℕ) :=
  8 * (bits d+1)^2 + 4*bits d + 3*keyBits n d + 24

def rate (n d k : ℕ) := tableFee d k + choiceFee n d

theorem selectKey_cost (i : Fin n) (id : Fin (n+1)) (u b : Bool) (d : ℕ) :
    HasCost (selectKey (d:=d) i id u b) (choiceFee n d) := by
  let w := bits d
  have r := HasCost.snd (BitVec w) (BitVec w × BitVec w)
  have lo := (HasCost.fst (BitVec w) (BitVec w)).comp r
  have hi := (HasCost.snd (BitVec w) (BitVec w)).comp r
  have lo' := (BitArithmetic.add w).comp (lo.pair (HasCost.const (Reg w) (1:BitVec w)))
  have wide := (unsigned w).comp (hi.pair lo')
  have test := BitArithmetic.gate (· && ·) (HasCost.const (Reg w) u) wide
  have valid := (HasCost.const (Reg w) (true,id)).pair r
  have invalid := HasCost.const (Reg w) (((false,i.castSucc),0,0) : Raw n d)
  have sel := (RoutingCircuit.select (Raw n d)).comp (test.pair (valid.pair invalid))
  have h := sel.pair (HasCost.const (Reg w) b)
  have hw : width (Raw n d) = keyBits n d := rfl
  exact h.mono (by rw [hw,choiceFee]; unfold w; omega)

theorem entry_cost (e : Fin n ≃ S) (row : Layer S d) (k : ℕ) (i : Fin n) :
    HasCost (fun j : Fin d =>
      (RectMark.addr (codeKey e row k i j).1,(codeKey e row k i j).2)) (rate n d k) := by
  have h := (selectKey_cost i (index e (arms row (e i))) (live row (e i)) (side row (e i)) d).comp
    (registers_cost d k)
  have e₁ := (RectMark.addr_cost _).comp (HasCost.fst (Raw n d) Bool)
  exact (e₁.pair (HasCost.snd (Raw n d) Bool)).comp h

theorem encode_cost (e : Fin n ≃ S) (row : Layer S d) (k : ℕ) :
    From (fun x : Fin n → Fin d => x) (encode e row k) (n*rate n d k) := by
  apply From.tab
  intro i
  exact (((From.self (fun x : Fin n → Fin d => x)).get i).map
    (entry_cost e row k i)).weaken (by omega)

end FourierSchur.QueryKey

end
end

-- Seed Neutral
section

/-! # Lemma 6.3. The inner interval of matching pairs has zero total action -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.SeedNeutral
open PrefixCoordinates MixedConnection TwistTree TwoGroupsFrameSites SeedFrame
open Finset

variable {k d : ℕ} {l : List (Fin k)} {r : Fin k} {f : V k d}

def outer (l : List (Fin k)) (r : Fin k) (f : V k d) (i j : Fin d) : V k d :=
  state l 1 (SeedFrame.fix r f i j)

def M (r : Fin k) (l : List (Fin k)) := (wrap l).support ∪ {(true,r)}

theorem leaf (x : Sites k) : (Site.leaf x).support = {x} := rfl

theorem supp_cons (l : List (Fin k)) (r : Fin k) :
    (wrap (r::l)).support = {(false,r)} ∪ M r l := by
  rw [wrap,Site.support_node,Site.support_node,leaf,leaf,M]

theorem disjoint (hr : r ∉ l) : Disjoint ({(false,r)} : Finset (Sites k)) (M r l) := by
  simp [M,support,hr]

theorem disjoint' (hr : r ∉ l) : Disjoint (wrap l).support ({(true,r)} : Finset (Sites k)) := by
  simp [support,hr]

theorem frame (hr : r ∉ l) (hf : Spectator f (r::l)) :
    Frame Prod.fst {(false,r)} {(true,r)} false true (outer l r f) := by
  have he : outer l r f = SeedFrame.fix r (state l 1 f) :=
    funext fun i => funext fun j => swap_fix l r 1 f i j
  rw [he]
  exact local_frame (free_state _ hr (hf _ (by simp)))

theorem vacuum (hr : r ∉ l) (f : V k d) :
    state (r::l) 1 f = ∑ j, outer l r f j j := by
  simpa only [Pi.one_apply,one_smul,outer] using state_cons hr 1 f

def TrivialOn (S : Finset (Sites k)) (Y : V k d) : Prop :=
  ∀ u v : Fin d, block Prod.fst S u v Y = 0

def Inner (l : List (Fin k)) (r : Fin k) (f : V k d) : Prop :=
  ∀ i j, TrivialOn (wrap l).support (outer l r f i j)

theorem extend (hr : r ∉ l) (hf : Spectator f (r::l)) (hi : Inner l r f) :
    Frame Prod.fst {(false,r)} (M r l) false true (outer l r f) := by
  have h := frame hr hf
  refine ⟨h.left,fun u v i j => ?_⟩
  have he : block Prod.fst (M r l) u v =
      block Prod.fst (wrap l).support u v + block Prod.fst {(true,r)} u v :=
    Finset.sum_union (disjoint' hr)
  rw [he,_root_.add_apply,hi i j u v,zero_add,h.right]

theorem neutral (hl : l.Nodup) (hf : Spectator f l) :
    TrivialOn (wrap l).support (state l 1 f) := by
  induction l generalizing f with
  | nil => intro u v; simp [wrap,block]
  | cons r l ih =>
    obtain ⟨hr,hl⟩ := List.nodup_cons.mp hl
    have hi : Inner l r f := fun i j => ih hl (spectator_fix hr (free_tail hf) i j)
    intro u v
    rw [vacuum hr,supp_cons]
    exact (extend hr hf hi).cup (disjoint hr) u v

theorem inside (hr : r ∉ l) (hl : l.Nodup) (hf : Spectator f (r::l)) : Inner l r f :=
  fun i j => neutral hl (spectator_fix hr (free_tail hf) i j)

open SiteConnection TwistSites

theorem fixed (hr : r ∉ l) (hl : l.Nodup) (hf : Spectator f (r::l))
    {I : Finset (Fin d)} {t : TwistTree.Tree I} {h : ℝ} {W : O k d}
    (hw : Product Prod.fst (wrap l).support {(true,r)} h t W) (i j : Fin d) :
    W (outer l r f i j) = outer l r f i j := by
  induction t generalizing W with
  | leaf =>
    rw [Product] at hw
    rw [hw]
    rfl
  | @branch I J a b ha hb =>
    rw [Product] at hw
    obtain ⟨R,L,U,hR,hL,hU,rfl⟩ := hw
    have hn := (frame hr hf).number J i j
    have he : U (outer l r f i j) = outer l r f i j := by
      apply TwoGroupsExchange.fixed (v:=0) (disjoint' hr) hU hn
      have hin := inside hr hl hf
      simp only [pole,Connection.residue,coupling,omega,_root_.smul_apply,
        _root_.sum_apply,mul_apply_eq_comp,(frame hr hf).right,act,if_true]
      simp [apply_ite (block Prod.fst (wrap l).support _ _),hin i _ _ _]
    rw [mul_apply_eq_comp,mul_apply_eq_comp,he,ha hL,hb hR]

end FourierSchur.SeedNeutral

end
end

-- Two Groups Lines
section

/-!
# The transported symmetric projector on two actual adjacent registers

For each basis vector we record a nonzero scalar relating the two
unnormalized projector columns. This proves equality of their ranges.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsLines
open Finset PrefixCoordinates TwoGroupsProjector TwoGroupsKet TwoGroupsSibling
open TwoGroupsExchange TwoGroupsFrameSites TwistTree MixedConnection

variable {k d : ℕ} {i j : Fin k} {b : Bool} {h : ℝ} {W : O k d}
  {t : TwistTree.Tree (univ : Finset (Fin d))}

def first (b : Bool) (i j : Fin k) : Sites k := (b, if b then j else i)
def second (b : Bool) (i j : Fin k) : Sites k := (b, if b then i else j)

theorem neq (b : Bool) (hij : i.val+1 = j.val) : first b i j ≠ second b i j := by
  have h : i ≠ j := by intro e; subst j; omega
  cases b <;> simp [first,second,h,h.symm]

def kets (b : Bool) (i j : Fin k) (w : Sites k → Fin d) :=
  ket (first b i j) (second b i j) w

theorem kets_frame (b : Bool) (hij : i.val+1 = j.val) (w : Sites k → Fin d) :
    Frame Prod.fst {first b i j} {second b i j} b b (kets b i j w) :=
  frame Prod.fst (neq b hij) w

theorem kets_swap (b : Bool) (hij : i.val+1 = j.val) (w : Sites k → Fin d) :
    kets b i j w (w (second b i j)) (w (first b i j)) =
      e (w ∘ Equiv.swap (b,i) (b,j)) := by
  rw [kets,swap (neq b hij),e]
  cases b
  · rfl
  · rw [Equiv.swap_comm]; rfl

theorem kets_self (b : Bool) (i j : Fin k) (w : Sites k → Fin d) :
    kets b i j w (w (first b i j)) (w (second b i j)) = e w :=
  self _ _ _

theorem rising (b : Bool) (hij : i.val+1 = j.val) (ht : Ordered t)
    (hw : Product Prod.fst {first b i j} {second b i j} h t W)
    (w : Sites k → Fin d) (hle : w (b,i) < w (b,j)) :
    W (e w + e (w ∘ Equiv.swap (b,i) (b,j))) =
      factor h • (e w + (Real.exp (-Real.pi*h) : ℂ) • e (w ∘ Equiv.swap (b,i) (b,j))) := by
  have ho : if b then w (second b i j) < w (first b i j)
      else w (first b i j) < w (second b i j) := by
    cases b <;> exact hle
  have he := spectrum (kets_frame b hij w) (by simpa using neq b hij) hw ht
    (mem_univ _) (mem_univ _) ho
  rwa [kets_self,kets_swap b hij] at he

theorem falling (b : Bool) (hij : i.val+1 = j.val) (ht : Ordered t)
    (hw : Product Prod.fst {first b i j} {second b i j} h t W)
    (w : Sites k → Fin d) (hle : w (b,j) < w (b,i)) :
    W (e (w ∘ Equiv.swap (b,i) (b,j)) + e w) =
      factor h • (e (w ∘ Equiv.swap (b,i) (b,j)) + (Real.exp (-Real.pi*h) : ℂ) • e w) := by
  have ho : if b then w (first b i j) < w (second b i j)
      else w (second b i j) < w (first b i j) := by
    cases b <;> exact hle
  have he := spectrum (kets_frame b hij w) (by simpa using neq b hij) hw ht
    (mem_univ _) (mem_univ _) ho
  rwa [kets_self,kets_swap b hij] at he

theorem same (b : Bool) (hij : i.val+1 = j.val)
    (hw : Product Prod.fst {first b i j} {second b i j} h t W)
    (w : Sites k → Fin d) (hle : w (b,i) = w (b,j)) : W (e w) = e w := by
  have ho : w (first b i j) = w (second b i j) := by
    cases b
    · exact hle
    · exact hle.symm
  rw [← kets_self b i j,ho]
  exact TwoGroupsSibling.diagonal (kets_frame b hij w) (by simpa using neq b hij) hw _

theorem traceValue_ne {t : ℝ} (ht : 0 < t) : traceValue t ≠ 0 := by
  rw [traceValue,← Complex.ofReal_inv,← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

theorem lines (b : Bool) (hij : i.val+1 = j.val) (ht : Ordered t)
    (hw : Product Prod.fst {first b i j} {second b i j} h t W) :
    Lines W b i.val (Real.exp (-Real.pi*h)) := by
  intro w
  let q := Real.exp (-Real.pi*h)
  have hq : 0 < q := Real.exp_pos _
  have hn := Complex.ofReal_ne_zero.mpr hq.ne'
  rw [shift_one b hij,shift_single _ b hij]
  rcases lt_trichotomy (w (b,i)) (w (b,j)) with hl|he|hg
  · refine ⟨factor h * q,mul_ne_zero (factor_ne _) hn,?_⟩
    rw [add_comm (e _),rising b hij ht hw w hl,Hecke.diagonal,if_neg hl.ne,if_neg hl.not_gt,
      zero_add,mul_smul]
    congr 1
    rw [smul_add,smul_smul,mul_inv_cancel₀ hn,one_smul,add_comm]
  · refine ⟨2 / traceValue q,div_ne_zero two_ne_zero (traceValue_ne hq),?_⟩
    have hsw : w ∘ Equiv.swap (b,i) (b,j) = w := Hecke.exchange_equal _ _ _ he
    have hsc : e w + (Hecke.diagonal q (w (b,i)) (w (b,j)) + (q:ℂ)⁻¹) • e w =
        traceValue q • e w := by
      rw [Hecke.diagonal,if_pos he,traceValue]
      module
    rw [hsw,hsc,map_add,same b hij hw w he,smul_smul,div_mul_cancel₀ _ (traceValue_ne hq),
      two_smul]
  · refine ⟨factor h,factor_ne _,?_⟩
    rw [falling b hij ht hw w hg,Hecke.diagonal,if_neg hg.ne',if_pos hg,sub_add_cancel]

end FourierSchur.TwoGroupsLines

end
end

-- Prefix Sector
section

/-!
# Lemma 6.3. The classical prefix algebra determines the deformed sectors

The input is an identity of physical operators. Only the pullback of
each adjacent generator is required to lie in its classical prefix
algebra. The conclusion concerns individual paired tableau diagrams.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Kronecker
namespace FourierSchur.PrefixSector

open HeckeEncoding HeckeTensor PhaseLogHecke PhaseLogImage PhaseLogJucys PhaseLogSectors
open PrefixCoordinates PrefixProjection PrefixWords Matrix

variable {k d n u : ℕ} {b : Bool} (T : Realization k d)

theorem beyond (t : ℝ) (k d : ℕ) (b : Bool) {u : ℕ} (hu : ¬ u+1 < k) :
    side b (family t k d u) = 1 := by
  cases b <;> simp [family,hu,side,left,right]

theorem adjacent_commutes (b : Bool) (x : Labels k d) (hu : u+1 < n) :
    Commute (side b (family 1 k d u)) (P T b n x) := by
  by_cases hk : u+1 < k
  · exact compatible T b (i:=⟨u,by omega⟩) (j:=⟨u+1,hk⟩) rfl hu x
  · rw [beyond 1 k d b hk]
    exact Commute.one_left _

theorem restriction {M : Matrix (Register k d) (Register k d) ℂ}
    (hm : op k d M ∈ algebra b n) :
    ∃ C : Matrix (Labels k d) (Labels k d) ℂ,
      M * atParameter T 0 = atParameter T 0 * C ∧
      ∀ x y, diagram b n x ≠ diagram b n y → C x y = 0 := by
  refine compress T fun x => ?_
  have hh := PrefixWords.mem.mp hm (op k d (P T b n x)) (fun u hu =>
    (adjacent_commutes T b x hu).map (op k d))
  apply (op k d).injective
  rw [map_mul,map_mul]
  exact hh

theorem sectors (T : Realization k d) {t : ℝ} {S : O k d}
    (hS : S ∈ unitary (O k d))
    (hG : ∀ (b : Bool) (n u : ℕ), u+1 < n → u+1 < k →
      star S * G t k d b u * S ∈ algebra b n) :
    Sectors t ((op k d).symm S * atParameter T 0) := by
  intro b n u hu
  by_cases hk : u+1 < k
  · let M := side b (family t k d u)
    let A := (op k d).symm S
    have hh : op k d (Aᴴ * M * A) ∈ algebra b n := by
      rw [map_mul,map_mul,← Matrix.star_eq_conjTranspose,map_star,
        show op k d A = S from (op k d).apply_symm_apply S]
      exact hG b n u hu hk
    obtain ⟨C,hc,hdiag⟩ := restriction T hh
    have hi : A * Aᴴ = 1 := by
      apply (op k d).injective
      change op k d (A * Aᴴ) = op k d 1
      rw [map_mul,← Matrix.star_eq_conjTranspose,map_star,
        show op k d A = S from (op k d).apply_symm_apply S,map_one]
      exact (Unitary.mem_iff.mp hS).2
    refine ⟨C,?_,hdiag⟩
    have he := congrArg (A * ·) hc
    change A * (Aᴴ * M * A * atParameter T 0) = A * (atParameter T 0 * C) at he
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,hi,Matrix.one_mul] at he
    exact (Matrix.mul_assoc _ _ _).symm.trans (he.trans (Matrix.mul_assoc _ _ _).symm)
  · refine ⟨1,by rw [beyond t k d b hk,Matrix.one_mul,Matrix.mul_one],?_⟩
    intro x y hx
    exact Matrix.one_apply_ne (fun h => hx (h ▸ rfl))

end FourierSchur.PrefixSector

end
end

-- Hodge Complement Lookup
section

/-! # Appendix D.3. Parallel membership flags for all row and column pairs

A single sorted join handles both positive and negative answers. Records
are packed by wiring their codes into a single unsigned word. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.HodgeComplement
open BitCircuit RoutingCircuit SparseLookup GridFlagAux
variable {N : ℕ} {B : Type} [Encoding B]

def binary (x : B) : RoutingRecord.Word (width B) := (bitvec _ (code x)).toFin

theorem binary_injective : Function.Injective (binary (B:=B)) := by
  intro x y e
  apply Encoding.inj
  apply (bitvec (width B)).injective
  apply BitVec.eq_of_toNat_eq
  exact congrArg Fin.val e

theorem binary_cost (B : Type) [Encoding B] :
    HasCost (binary (B:=B)) 0 := by
  have h : HasCost (fun x : B => bitvec _ (code x)) 0 :=
    HasCost.rewire (fun i => i) (fun x => (code_bitvec (code x)).symm)
  exact (Fisher.word_cost _).comp h

def stamp (x q : Fin N → B) (i : Fin N) : Bool :=
  (SortedJoin.answer (merged (fun j => (binary (x j),binary (x j)))
    (fun j => binary (q j))) (Fin.natAdd N i)).1

theorem stamp_spec (x q : Fin N → B) (i : Fin N) :
    stamp x q i = true ↔ ∃ j, x j = q i := by
  let t := fun j => (binary (x j),binary (x j))
  let a := fun j => binary (q j)
  have hi : SortedJoin.updateBit (merged t a (Fin.natAdd N i)).1 = false := by
    rw [right]
    exact SortedJoin.update_pack _ true
  change (SortedJoin.answer (merged t a) (Fin.natAdd N i)).1 = true ↔ _
  rcases SortedJoin.exact_spec (merged t a) (Fin.natAdd N i) hi with
    ⟨he,hn⟩ | ⟨j,hj,_,he⟩
  · rw [he]
    refine iff_of_false (by decide) ?_
    rintro ⟨j,hj⟩
    apply hn (Fin.castAdd N j)
    simp only [SortedJoin.Match,left,right,SortedJoin.update_pack,SortedJoin.key_pack,t,a,hj,
      Bool.not_false, and_self]
  · rw [he]
    refine iff_of_true rfl ?_
    cases j using Fin.addCases with
    | left j =>
      have hv := hj.2
      simp only [left,right,SortedJoin.key_pack] at hv
      exact ⟨j,binary_injective hv⟩
    | right j =>
      have hv := hj.1
      simp only [right,SortedJoin.update_pack,Bool.not_true,Bool.false_eq_true] at hv

def lookupCost (N b : ℕ) :=
  (N+N)*((b+1)*2) + SortedJoin.nodes b b (N+N)

theorem lookup_cost {A X : Type} [Encoding A] {u : X → A} {x q : X → Fin N → B}
    (hx : From u x 0) (hq : From u q 0) :
    From u (fun z => stamp (x z) (q z)) (lookupCost N (width B)) := by
  let t := fun z j => (binary (x z j),binary (x z j))
  let a := fun z j => binary (q z j)
  have ht : From u t 0 := From.wires fun j =>
    ((hx.get j).map (binary_cost _)).pair ((hx.get j).map (binary_cost _))
  have ha : From u a 0 := From.wires fun j => (hq.get j).map (binary_cost _)
  have h := (merged_cost ht ha).trans ((SortedJoin.answer_cost _ _ _).restrict
    (fun z => merged (t z) (a z)))
  exact h.trans (From.wires fun i => ((From.self _).get (Fin.natAdd N i)).fst)

end FourierSchur.HodgeComplement

/-! # Appendix D.3. Gate budget for complementing either ordered word -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace FourierSchur.HodgeComplement
open CosetCode

def cmp (a b : ℕ) := 2*1+(2*(4*a+5)+(4*b+5)+2)+2

def sortCost (N a b : ℕ) := HodgePermuteSort.charge N (cmp a b) (1+(a+b))

def cost (N d v : ℕ) :=
  let a := w (v+N)
  let b := w (d+N)
  2 + (lookupCost N (a+b)) + sortCost N a b + 2 + N*(b*3)

theorem width_bound {N a : ℕ} (ha : a ≤ N) :
    w (a+N) ≤ Nat.clog 2 (N+1)+1 := by
  rw [w,Nat.clog_le_iff_le_pow (by decide : 1 < 2),pow_succ]
  have h := Nat.le_pow_clog (by decide : 1 < 2) (N+1)
  omega

theorem padded_budget {N a b c : ℕ}
    (ha : a ≤ c+1) (hb : b ≤ c+1) (hc : w N ≤ c+1) :
    2 + (N+N)*SparseLookup.rate (a+b) + sortCost N a b + 2 + N*(b*3) ≤
      10000000000*(N+1)*(c+1)^3 := by
  have h₁ : (N+N)*SparseLookup.rate (a+b) ≤
      (N+N)*(10000000*(3*(c+1))^3) := by
    unfold SparseLookup.rate
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have h₂ : sortCost N a b ≤
      2*N*2 + (2*N*(c+1)^2)*(5*(2*1+36*(c+1)+2+(1+(1+2*(c+1)))*3)) := by
    unfold sortCost HodgePermuteSort.charge cmp
    refine Nat.add_le_add_left (Nat.mul_le_mul ?_ ?_) _
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)
    · omega
  have h₃ := Nat.mul_le_mul_left N (Nat.mul_le_mul_right 3 hb)
  refine (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left h₁ 2) h₂) 2)
    h₃).trans ?_
  ring_nf
  omega

theorem cost_bound (N d v : ℕ) (hN : N=d*v) (hd : 2 ≤ d) (hv : 1 ≤ v) :
    cost N d v ≤ 10000000000*(N+1)*(Nat.clog 2 (N+1)+1)^3 := by
  have hd' : d ≤ N := by nlinarith
  have hv' : v ≤ N := by nlinarith
  let a := w (v+N)
  let b := w (d+N)
  have hm : N ≤ 2^(a+b) := by
    have hu : v+N ≤ 2^a := Nat.le_pow_clog (by decide : 1 < 2) _
    exact (Nat.le_add_left _ _).trans (hu.trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_add_right _ _)))
  have hl : lookupCost N (a+b) ≤ (N+N)*SparseLookup.rate (a+b) :=
    (Nat.le_add_right _ _).trans (SparseLookup.lookup_bound (a+b) N N (by omega) (by omega))
  have hc : w N ≤ Nat.clog 2 (N+1)+1 :=
    (Nat.clog_mono_right 2 (Nat.le_succ N)).trans (Nat.le_succ _)
  apply le_trans _ (padded_budget (width_bound hv') (width_bound hd') hc)
  change 2 + lookupCost N (a+b) + sortCost N a b + 2 + N*(b*3) ≤ _
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hl 2) _) _) _

end FourierSchur.HodgeComplement

end
end

-- Hodge Data
section

/-! # D.3. Coherent families of alternating input states -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open scoped Classical
namespace FourierSchur.HodgeData
open Tableaux RectSpec Model BitCircuit NandCompiler
open HodgeCode (ordered reg control)
variable {N d v : ℕ}

structure Config (N d v : ℕ) where
  k : ℕ
  n : ℕ
  hk : k ≤ N
  hn : n ≤ N
  size : k+n = N
  m : Word k v
  u : Word n v
  a : Word k d
  b : Word n d
  hm : Monotone m
  hu : Monotone u
  ha : ordered m a
  hb : ordered u b
  hf : full (Fin.append m u) (Fin.append a b)

def Config.C (i : Config N d v) := control i.hk i.hn i.m i.u i.a i.b

theorem Config.injective : Function.Injective (Config.C (N:=N) (d:=d) (v:=v)) := by
  rintro ⟨k,n,hk,hn,hs,m,u,a,b,hm,hu,ha,hb,hf⟩
    ⟨k',n',hk',hn',hs',m',u',a',b',hm',hu',ha',hb',hf'⟩ h
  unfold Config.C HodgeCode.control at h
  simp only [Prod.mk.injEq,Fin.mk.injEq] at h
  obtain ⟨he,h₁,h₂,h₃,h₄⟩ := h
  subst k'
  have hn'' : n' = n := by omega
  subst n'
  obtain rfl := CosetPad.pad_injective hk h₁
  obtain rfl := CosetPad.pad_injective hn h₂
  obtain rfl := CosetPad.pad_injective hk h₃
  obtain rfl := CosetPad.pad_injective hn h₄
  rfl

instance : Fintype (Config N d v) := Fintype.ofInjective Config.C Config.injective

abbrev Input (N d v : ℕ) := {f : ∀ i : Config N d v, Word i.n d → ℂ //
  (∀ i, alt i.u (f i)) ∧ ∑ i, ∑ z, ‖f i z‖^2 = 1}

def source (hd : 2 ≤ d) (f : Input N d v) :=
  ∑ i, ∑ z, f.val i z • ket (reg hd i.C i.hn z)

def target (hd : 2 ≤ d) (f : Input N d v) :=
  ∑ i : Config N d v, ∑ y, hodge i.m i.u i.a i.b (f.val i) y • ket (reg hd i.C i.hk y)

end FourierSchur.HodgeData

end
end

-- Hodge Phase Math
section

/-! # D.3. Relative parity of the two full rectangular fillings

The second padded word is addressed from the opposite end of the register.
Consequently the two live prefixes cover all N sites with no overlap. Both
sorts use the same reindexing, which conjugates the relative permutation. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HodgePhase
open Tableaux RectSpec HodgeCode
open BitCircuit (width code Encoding)
open RefineSort (payload packed)
variable {N d v k n w : ℕ}

def reindex (h : k+n = N) : Fin (k+n) ≃ Fin N :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin k)) Fin.revPerm)).trans
    (finSumFinEquiv.trans (finCongr h))

def read {α : Type} (k : Fin (N+1)) (x z : Fin N → α) (i : Fin N) :=
  if decide (i.castSucc < k) then x i else z i.rev

theorem read_at (hk : k ≤ N) (hn : n ≤ N) (h : k+n = N)
    (x : Word k d) (z : Word n d) (i : Fin (k+n)) :
    read ⟨k,Nat.lt_succ_of_le hk⟩ (CosetPad.pad hk x) (CosetPad.pad hn z) (reindex h i) =
    Fin.castLE (Nat.le_add_right d N) (Fin.append x z i) := by
  subst N
  apply Fin.ext
  obtain ⟨j|j,rfl⟩ := (finSumFinEquiv : Fin k ⊕ Fin n ≃ Fin (k+n)).surjective i
  · have ht : reindex (N:=k+n) rfl (finSumFinEquiv (Sum.inl j)) = Fin.castAdd n j := by
      simp [reindex]
    have ha : (Fin.castAdd n j).castSucc < (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (k+n+1)) := j.isLt
    rw [read,ht,if_pos (decide_eq_true ha),CosetPad.pad_lt hk x (Fin.castAdd n j) j.isLt]
    change (x j).val = (Fin.append x z (Fin.castAdd n j)).val
    rw [Fin.append_left]
  · have ht : reindex (N:=k+n) rfl (finSumFinEquiv (Sum.inr j)) = Fin.natAdd k j.rev := by
      simp [reindex]
    have ha : ¬ (Fin.natAdd k j.rev).castSucc < (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (k+n+1)) := by
      change ¬ k + j.rev.val < k
      omega
    have hb : (Fin.natAdd k j.rev).rev = Fin.castLE hn j := by
      apply Fin.ext
      simp only [Fin.val_rev,Fin.val_natAdd,Fin.val_castLE]
      omega
    rw [read,ht,if_neg (mt of_decide_eq_true ha),hb,CosetPad.pad_at]
    change (z j).val = (Fin.append x z (Fin.natAdd k j)).val
    rw [Fin.append_right]

abbrev CellCode (N d v : ℕ) := Fin (v+N) × Fin (d+N)
abbrev length (N d v : ℕ) := width (CellCode N d v)

def tag (N : ℕ) (c : Fin v × Fin d) : BitVec (length N d v) :=
  payload (Fin.castLE (Nat.le_add_right v N) c.1,Fin.castLE (Nat.le_add_right d N) c.2)

theorem tag_inj : Function.Injective (tag (v:=v) (d:=d) N) := by
  intro c c' he
  have h := Encoding.inj ((packed _).symm.injective he)
  exact Prod.ext (Fin.ext (congrArg (fun a : CellCode N d v => a.1.val) h))
    (Fin.ext (congrArg (fun a : CellCode N d v => a.2.val) h))

def keys (p : Pair N d v) (x : Word p.k d) (z : Word p.n d) (i : Fin N) :
    BitVec (length N d v) :=
  payload (read p.C.1 p.C.2.1 p.C.2.2.1 i,
    read p.C.1 (CosetPad.pad p.hk x) (CosetPad.pad p.hn z) i)

theorem keys_at (p : Pair N d v) (x : Word p.k d) (z : Word p.n d) (i : Fin (p.k+p.n)) :
    keys p x z (reindex p.size i) =
      tag N (Fin.append p.m p.u i,Fin.append x z i) := by
  simp only [keys,Pair.C,HodgeCode.control,read_at,tag]

def phase (x : Fin N → BitVec w) : ℂ :=
  if SignSort.parity x then -1 else 1

theorem phase_eq (x : Fin N → BitVec w) (g : Perm N)
    (h : StrictMono (fun i => (x (g i)).toNat)) : phase x = sign g := by
  have hs := congrArg Complex.ofReal (SignSort.parity_eq x g h)
  simpa only [phase,sign,Transpose.sign,apply_ite Complex.ofReal,Complex.ofReal_neg,
    Complex.ofReal_one,Complex.ofReal_intCast] using hs

theorem relative (x y : Fin N → BitVec w) (g : Perm N)
    (h : Function.Injective y) (he : ∀ i, y i = x (g i)) :
    phase x * phase y = sign g := by
  let f := fun i => (y i).toNat
  let t := Tuple.sort f
  have hi : Function.Injective f := fun _ _ eq => h (BitVec.toNat_inj.mp eq)
  have ht : StrictMono (fun i => (y (t i)).toNat) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hi.comp t.injective)
  have hu : StrictMono (fun i => (x ((g*t) i)).toNat) := by
    change StrictMono (fun i => (x (g (t i))).toNat)
    simp only [← he]
    exact ht
  rw [phase_eq x _ hu,phase_eq y _ ht,RectHodge.sign_mul,mul_assoc,RectHodge.sign_square,mul_one]

theorem kernel_eq (p : Pair N d v) :
    phase (keys p p.a p.b) * phase (keys p p.y p.z) =
      kernel p.m p.u p.a p.b p.y p.z := by
  obtain ⟨g,hg⟩ := RectDet.source p.hf p.hfull.1
  let e := reindex p.size
  let q := e.permCongr g.val
  have hi : Function.Injective (keys p p.y p.z) := by
    intro i j h
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective j
    unfold e at h
    rw [keys_at,keys_at] at h
    exact congrArg e (p.hfull.1 (tag_inj h))
  have he (i : Fin N) : keys p p.y p.z i = keys p p.a p.b (q i) := by
    obtain ⟨a,rfl⟩ := e.surjective i
    rw [show q (e a) = e (g.val a) by simp [q,Equiv.permCongr_apply]]
    unfold e
    rw [keys_at,keys_at,hg,Function.comp_apply]
    exact congrArg (fun j => tag N (j,Fin.append p.a p.b (g.val a))) (congrFun g.property a).symm
  rw [relative _ _ q hi he,kernel,hg,RectDet.signed_on p.hf]
  simp only [q,sign,Equiv.Perm.sign_permCongr]

end FourierSchur.HodgePhase

end
end

-- Rect Hodge
section

/-! # D.3. The normalized complementary Hodge map is isometric

The two stabilizers enter differently. A suffix orbit gives the common
summand in a row. A prefix orbit counts the rows containing a given
nonzero suffix. This proof also covers empty blocks.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open scoped Classical
namespace FourierSchur.RectHodge
open RectSpec Tableaux
variable {k n d v : ℕ}
  {m : Word k v} {u : Word n v} {a y : Word k d} {b z : Word n d}
  {f : Word n d → ℂ}

theorem alternating (hf : fills m u a b) (_ha : alt u f) : alt m (hodge m u a b f) := by
  intro p hp x
  unfold hodge
  rw [← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  have h : kernel m u a b (x ∘ p) w = sign p * kernel m u a b x w :=
    kernel_left hf x w ⟨p,hp⟩
  rw [h,mul_left_comm]

def raw (m : Word k v) (u : Word n v) (a : Word k d) (b : Word n d)
    (f : Word n d → ℂ) (y : Word k d) : ℂ := ∑ z, f z * kernel m u a b y z

theorem on_fiber (hf : fills m u a b) (ha : alt u f) (h : fills m u y z) :
    raw m u a b f y = f z * (Fintype.card (Stab u):ℂ) * kernel m u a b y z := by
  unfold raw
  rw [sum_fiber h (fun w => f w * kernel m u a b y w) (fun w hw => by rw [kernel_zero hf hw,mul_zero])]
  calc
    _ = ∑ _p : Stab u, f z * kernel m u a b y z := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [kernel_right hf,ha p.val p.property,mul_mul_mul_comm,sign_square,one_mul]
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

theorem base (hf : fills m u a b) (ha : alt u f) :
    hodge m u a b f a = f b * (Fintype.card (Stab u):ℂ) / (factor m u:ℂ) := by
  change raw m u a b f a / _ = _
  rw [on_fiber hf ha hf, kernel_diagonal hf,mul_one]

def contribution (m : Word k v) (u : Word n v) (f : Word n d → ℂ)
    (y : Word k d) (z : Word n d) : ℝ :=
  if fills m u y z then ‖f z‖^2 else 0

theorem row_weight (ha : alt u f) (h : fills m u y z) :
    ∑ w, contribution m u f y w = Fintype.card (Stab u) * ‖f z‖^2 := by
  rw [sum_fiber h (contribution m u f y) (fun _ hw => if_neg hw)]
  calc
    _ = ∑ _p : Stab u, ‖f z‖^2 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [contribution,if_pos (shifted h p), ha p.val p.property,norm_mul,sign_abs, one_mul]
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem row_norm (hf : fills m u a b) (ha : alt u f) (x : Word k d) :
    ‖raw m u a b f x‖^2 =
      Fintype.card (Stab u) * ∑ w, contribution m u f x w := by
  by_cases hx : ∃ w, fills m u x w
  · obtain ⟨w,hw⟩ := hx
    rw [on_fiber hf ha hw,row_weight ha hw,norm_mul,kernel_abs hf hw,mul_one,
      norm_mul,Complex.norm_natCast]
    ring
  push Not at hx
  have hr : raw m u a b f x = 0 :=
    Finset.sum_eq_zero (fun w _ => by rw [kernel_zero hf (hx w),mul_zero])
  have he : ∑ w, contribution m u f x w = 0 :=
    Finset.sum_eq_zero (fun w _ => if_neg (hx w))
  rw [hr,he]
  norm_num

theorem col_weight (hf : fills m u a b) (ha : alt u f) (w : Word n d) :
    ∑ x, contribution m u f x w = Fintype.card (Stab m) * ‖f w‖^2 := by
  by_cases h : f w = 0
  · simp [contribution,h]
  obtain ⟨x,hx⟩ := complete hf (RectDet.injective ha h)
  have hg : ∀ x', ¬ fills u m w x' → contribution m u f x' w = 0 :=
    fun x' h' => if_neg (fun hf' => h' (flip hf'))
  rw [sum_fiber (flip hx) (fun x' => contribution m u f x' w) hg]
  calc
    _ = ∑ _p : Stab m, ‖f w‖^2 := by
      exact Finset.sum_congr rfl fun p _ => if_pos (flip (shifted (flip hx) p))
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem raw_norm (hf : fills m u a b) (ha : alt u f) :
    ∑ x, ‖raw m u a b f x‖^2 =
      ((Fintype.card (Stab m):ℝ) * Fintype.card (Stab u)) * ∑ w, ‖f w‖^2 := by
  simp only [row_norm hf ha]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [col_weight hf ha,← Finset.mul_sum]
  ring

theorem stab_pos (m : Word k v) : 0 < (Fintype.card (Stab m):ℝ) := by
  exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (Stab m) from ⟨⟨1,rfl⟩⟩)

theorem factor_sq (m : Word k v) (u : Word n v) :
    ‖(factor m u:ℂ)‖^2 = (Fintype.card (Stab m):ℝ) * Fintype.card (Stab u) := by
  rw [Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ factor m u from Real.sqrt_nonneg _),
    factor,Real.sq_sqrt (by positivity)]

theorem norm_sq (hf : fills m u a b) (ha : alt u f) :
    ∑ x, ‖hodge m u a b f x‖^2 = ∑ w, ‖f w‖^2 := by
  change ∑ x, ‖raw m u a b f x / (factor m u:ℂ)‖^2 = _
  simp only [norm_div,div_pow,factor_sq]
  rw [← Finset.sum_div,raw_norm hf ha]
  exact mul_div_cancel_left₀ _ (mul_pos (stab_pos m) (stab_pos u)).ne'

end FourierSchur.RectHodge

end
end

-- Rect Layout
section

/-! # Lemma 5.2. Rectangular completion and the coordinate permutation

Read the whole rectangle using T. Its S labels give the initial and
appended blocks. Relabel the initial block from P to column order C.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.RectLayout
open Tableaux RectSpec
open scoped Classical

variable {k n d v : ℕ} {r : Shape k} {R : Shape (k+n)}

def extend (p : Perm k) (n : ℕ) : Perm (k+n) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr p (Equiv.refl (Fin n)))

theorem extend_append {α : Type} (x : Fin k → α) (w : Fin (k+n) → α) (p : Perm k)
    (h : ∀ i, x (p i) = w (Fin.castAdd n i)) :
    Fin.append x (suffix (k:=k) (n:=n) w) ∘ extend p n = w := by
  funext i
  obtain ⟨j|j,rfl⟩ := (finSumFinEquiv : Fin k ⊕ Fin n ≃ Fin (k+n)).surjective i
  · simp only [Function.comp_apply,extend,Equiv.permCongr_apply,Equiv.symm_apply_apply]
    change Fin.append x _ (Fin.castAdd n (p j)) = w (Fin.castAdd n j)
    rw [Fin.append_left,h]
  · simp only [Function.comp_apply,extend,Equiv.permCongr_apply,Equiv.symm_apply_apply]
    change Fin.append x _ (Fin.natAdd k j) = w (Fin.natAdd k j)
    rw [Fin.append_right]
    rfl

def route (P C : SYT r) (S T : SYT R) : Perm (k+n) :=
  (T.val.symm.trans S.val).trans (extend (P.val.symm.trans C.val) n)

theorem route_append {α : Type} (P C : SYT r) (S T : SYT R) (x : Cell r → α) (w : Cell R → α)
    (h : ∀ i, x (P.val.symm i) = w (S.val.symm (Fin.castAdd n i))) :
    Fin.append (x ∘ C.val.symm) (suffix (k:=k) (n:=n) (w ∘ S.val.symm)) ∘
      route P C S T = w ∘ T.val.symm := by
  have hp : ∀ i, (x ∘ C.val.symm) ((P.val.symm.trans C.val) i) =
      (w ∘ S.val.symm) (Fin.castAdd n i) := by
    intro i
    simp only [Function.comp_apply,Equiv.trans_apply,Equiv.symm_apply_apply,h]
  have ha := extend_append (x ∘ C.val.symm) (w ∘ S.val.symm) _ hp
  funext i
  refine (congrFun ha (S.val (T.val.symm i))).trans ?_
  rw [Function.comp_apply,S.val.symm_apply_apply]
  rfl

theorem starts {P : SYT r} {S : SYT R} {hd : height r ≤ d} {hv : width r ≤ v}
    {hr : height R ≤ d} {wr : width R ≤ v}
    (h : ∀ i : Fin k, loc hr wr (S.val.symm (Fin.castAdd n i)) = loc hd hv (P.val.symm i)) :
    HeckeUniform.Starts S P := by
  rw [HeckeUniform.starts_iff]
  intro i
  have h₁ : (row (S.val.symm (Fin.castAdd n i))).val = (row (P.val.symm i)).val :=
    congrArg (fun z => z.1.val) (h i)
  have h₂ : (col (S.val.symm (Fin.castAdd n i))).val = (col (P.val.symm i)).val :=
    congrArg (fun z => z.2.val) (h i)
  rw [YoungIrrep.colVal,YoungIrrep.colVal,content,content,h₁,h₂]

theorem build (P : SYT r) (hd : height r ≤ d) (hv : width r ≤ v) (hd' : 1 ≤ d) (hv' : 1 ≤ v) :
    ∃ n, k+n = d*v ∧ Nonempty (Layout n P hd hv) := by
  let n := d*v-k
  have he : k+n = d*v := Nat.add_sub_of_le (fits hd hv)
  obtain ⟨R,hr,wr⟩ := rectangle he hd' hv'
  obtain ⟨S,hS,hsm⟩ := completion P hd hv he hr wr
  obtain ⟨T,hT⟩ := column_tableau R
  obtain ⟨C,hC⟩ := column_tableau r
  refine ⟨n,he,⟨⟨R,hr,wr,S,T,C,route P C S T,full_rect he hr wr T,starts hS,hC,
    fun i j hij => hT hij,hsm,?_,?_,?_⟩⟩⟩
  · exact route_append P C S T (fun x => (loc hd hv x).2) (fun y => (loc hr wr y).2)
      (fun i => congrArg Prod.snd (hS i).symm)
  · exact route_append P C S T (fun x => (loc hd hv x).1) (fun y => (loc hr wr y).1)
      (fun i => congrArg Prod.fst (hS i).symm)
  · exact fun i => congrArg Prod.fst (hS i)

end FourierSchur.RectLayout

end
end

-- Threshold Project
section

/-! # Transport a residual prefix projector through the split isometry -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.ThresholdProject
open HeckeTensor HeckeCharacter HeckeEncoding HeckeFactor Matrix ThresholdBasis
open ResidualTrace (select)
open AlphabetMask (Pair Paired Tag Mask)
open Tableaux (Word)
open MaskPrefix (front size size_le size_bound project)
open HeckeSplit (Residual)

variable {k n r d c m : ℕ} {t : ℝ}
variable (C : AlphabetMask.Cut r d c)

/-- The chosen word is the first argument, regardless of orientation. -/
def evaluate (k n : ℕ) (t : ℝ) (b : Bool) (a : Fin d → ℕ)
    (x y : Word (k+n) c) (p : Labels (k+n) c) : ℂ :=
  let f := (AlphabetMask.unpack C k).symm (front k n x)
  ∑ z : Word f.1.val d, lift f.1.val d t (select f.1.val a) f.2.2 z *
    encode (k+n) c t (orient b (BottomPrefix.insert x (Hecke.fill C.l C.r f.2.1.val z)) y) p

def filtered (k n : ℕ) (t : ℝ) (b : Bool) (a : Fin d → ℕ)
    (w : Pair (k+n) c) (p : Labels (k+n) c) : ℂ :=
  evaluate C k n t b a (orient b w.1 w.2).1 (orient b w.1 w.2).2 p

theorem filtered_orient (k n : ℕ) (t : ℝ) (b : Bool) (a : Fin d → ℕ)
    (x y : Word (k+n) c) (p : Labels (k+n) c) :
    filtered C k n t b a (orient b x y) p = evaluate C k n t b a x y p := by
  cases b <;> rfl

theorem evaluate_mask (k n : ℕ) (t : ℝ) (b : Bool) (a : Fin d → ℕ)
    (x y : Word (k+n) c) (p : Labels (k+n) c) (f : Mask k r m) (z : Word m d)
    (hm : m ≤ k) (he : front k n x = Hecke.fill C.l C.r f.val z) :
    evaluate C k n t b a x y p =
    ∑ u : Word m d, lift m d t (select m a) z u *
      encode (k+n) c t (orient b (BottomPrefix.insert x (Hecke.fill C.l C.r f.val u)) y) p := by
  let w : AlphabetMask.Packed k r d := ⟨⟨m,by omega⟩,f,z⟩
  have hw : (AlphabetMask.unpack C k).symm (front k n x) = w :=
    (Equiv.symm_apply_eq _).mpr he
  unfold evaluate
  rw [hw]

theorem evaluate_fill (k n : ℕ) (t : ℝ) (b : Bool) (a : Fin d → ℕ)
    (f : Mask (k+n) r m) (x : Word m d) (y : Word (k+n) c) (p : Labels (k+n) c) :
    evaluate C k n t b a (Hecke.fill C.l C.r f.val x) y p =
    ∑ u : Word (size k n f) d,
      lift (size k n f) d t (select (size k n f) a) (project k n f x) u *
      encode (k+n) c t (orient b (Hecke.fill C.l C.r f.val (BottomPrefix.insert x u)) y) p := by
  rw [evaluate_mask C _ _ _ _ _ _ _ _ _ _ (size_bound k n f) (MaskPrefix.front_fill C k n f x)]
  simp_rw [MaskPrefix.replace_fill]

def chosenMask (b : Bool) (z : Tag k r) : Mask k r z.1.val :=
  if b then z.2.2 else z.2.1

def weight (k n : ℕ) (b : Bool) (a : Fin d → ℕ) (z : Tag (k+n) r)
    (p : Labels z.1.val d) : ℂ :=
  if shape (size_le k n (chosenMask b z)) b p = a then 1 else 0

def projection (k n r : ℕ) (b : Bool) (a : Fin d → ℕ) :
    Matrix (Residual (k+n) r d) (Residual (k+n) r d) ℂ :=
  diagonal fun p => weight k n b a p.1 p.2

theorem oriented_pair (b : Bool) (z : Tag k r) (x y : Word z.1.val d) :
    AlphabetMask.mergePair C (k:=k) ⟨z,orient b x y⟩ =
      orient b (Hecke.fill C.l C.r (chosenMask b z).val x)
        (Hecke.fill C.l C.r (chosenMask (!b) z).val y) := by
  cases b <;> rfl

theorem filtered_oriented (ht : 0 < t) (k n : ℕ) (b : Bool) (a : Fin d → ℕ)
    (z : Tag (k+n) r) (x y : Word z.1.val d) (j : Labels (k+n) c) :
    filtered C k n t b a (AlphabetMask.mergePair C ⟨z,orient b x y⟩) j =
      ∑ p, encode z.1.val d t (orient b x y) p *
        (weight k n b a z p * slice C z t p j) := by
  rw [oriented_pair C,filtered_orient,evaluate_fill]
  simp_rw [← oriented_pair C b z, ← slice_eq C z ht, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp only [← mul_assoc, ← Finset.sum_mul]
  rw [project, select_orient ht (size_le k n (chosenMask b z)), weight]
  split <;> simp

theorem filtered_merge (ht : 0 < t) (k n : ℕ) (b : Bool) (a : Fin d → ℕ)
    (w : Paired (k+n) r d) (j : Labels (k+n) c) :
    filtered C k n t b a (AlphabetMask.mergePair C w) j =
      (residual (k+n) r d t * (projection k n r b a * U C (k+n) t)) w j := by
  obtain ⟨z,x,y⟩ := w
  rw [HeckeFactor.residual, Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma,
    Finset.sum_eq_single z]
  · simp only [Matrix.blockDiagonal'_apply_eq, projection, Matrix.diagonal_mul]
    cases b
    · exact filtered_oriented C ht k n false a z x y j
    · exact filtered_oriented C ht k n true a z y x j
  · intro z' _ hz
    apply Finset.sum_eq_zero
    intro p _
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hz),zero_mul]
  · simp

theorem filtered_sum (ht : 0 < t) (k n : ℕ) (b : Bool) (a : Fin d → ℕ)
    (i j : Labels (k+n) c) :
    (∑ w, star (encode (k+n) c t w i) * filtered C k n t b a w j) =
      ((U C (k+n) t)ᴴ * (projection k n r b a * U C (k+n) t)) i j := by
  have he : (U C (k+n) t)ᴴ * (projection k n r b a * U C (k+n) t) =
      (split C (k+n) t)ᴴ * (residual (k+n) r d t * (projection k n r b a * U C (k+n) t)) := by
    rw [← (U_spec C _ ht).1,Matrix.conjTranspose_mul,Matrix.mul_assoc (U C (k+n) t)ᴴ,
      ← Matrix.mul_assoc (HeckeFactor.residual (k+n) r d t)ᴴ,residual_iso _ _ _ ht,Matrix.one_mul]
  rw [he,Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective (AlphabetMask.mergePair C) (AlphabetMask.pair_injective C)
    _ _ ?_ ?_
  · intro w hw
    have hz : encode (k+n) c t w i = 0 :=
      HeckeSplit.unsupported_zero C (realization _ _) ht _ w hw i
    rw [hz,star_zero,zero_mul]
  · intro w
    rw [filtered_merge C ht]
    rfl

end FourierSchur.ThresholdProject

end
end

-- Cut Ratio Small
section

/-! The diagonal factors left by the cancellations in Lemma 5.6. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutRatioSmall
open HeckeEncoding AlphabetRestriction Finset

variable {k m r a d Δ M : ℕ} {t : ℝ}

def term (t : ℝ) (d : ℕ) (p : Labels k (d+1)) (i : ℕ) : ℝ :=
  BottomProducts.pair (t⁻¹^2) d i p.2.1 p.2.2

def small (t : ℝ) (a d : ℕ) (p : Labels k (d+1)) : ℝ :=
  Real.sqrt (∏ i ∈ range a, term t d p i)

def gamma (t : ℝ) (d : ℕ) (p : Labels k (d+1)) := small t d d p

theorem term_pos (ht : 1 < t) (p : Labels k (d+1)) {i : ℕ} (hi : i < d) :
    0 < term t d p i := (LastRow.factors (k := k) (n := 0) (s := p.1.val) ht d p.2.1 p.2.2 i hi).1

theorem gamma_pos (ht : 1 < t) (p : Labels k (d+1)) : 0 < gamma t d p :=
  Real.sqrt_pos.mpr (prod_pos fun _ hi => term_pos ht p (mem_range.mp hi))

theorem gamma_sq (ht : 1 < t) (p : Labels k (d+1)) :
    gamma t d p ^ 2 = ∏ i ∈ range d, term t d p i :=
  Real.sq_sqrt (prod_pos fun _ hi => term_pos ht p (mem_range.mp hi)).le

theorem sum_le (s : Tableaux.Shape k) (a : ℕ) : ∑ i ∈ range a, lengths s i ≤ k := by
  let n := max a (Tableaux.height s)
  have e : ∑ i ∈ range n, lengths s i = k := by
    rw [← Fin.sum_univ_eq_sum_range]
    change ∑ i, HighestWeight.shapeWeight s n i = k
    rw [← HighestWeight.highest_weight s (show Tableaux.height s ≤ n from le_max_right _ _),
      HighestWeight.weight_sum]
  exact (sum_le_sum_of_subset (f := lengths s)
    (range_mono (show a ≤ n from le_max_left _ _))).trans_eq e

theorem small_bound (ht : 1 < t) (hΔ : 0 < Δ) (ha : a + Δ ≤ d+1) (had : a ≤ d)
    (hd : d ≤ 2*M) (hk : k ≤ M) (p : Labels k (d+1)) :
    RowCut.DiagonalEntry (t⁻¹^2) Δ (4*M+4*M*M) (small t a d p) := by
  have hq : t⁻¹^2 < 1 := pow_lt_one₀ (inv_pos.mpr (zero_lt_one.trans ht)).le
    (inv_lt_one_of_one_lt₀ ht) (by decide)
  have h := RowCut.diagonal_from_rows (sq_nonneg _) hq hΔ
    (range a) (term t d p) (lengths p.1.val) (lengths p.1.val d) (by
      intro i hi
      have hi' := mem_range.mp hi
      obtain ⟨m,hm,f,g,hf,hg,e⟩ := (LastRow.factors (k := k) (n := 0) (s := p.1.val) ht d p.2.1 p.2.2 i (by omega)).2.2
      exact ⟨m,hm,f,g,fun j hj => le_trans (by omega : Δ ≤ d-i) (hf j hj),
        fun j hj => le_trans (by omega : Δ ≤ d-i) (hg j hj),e⟩)
  have he : 2 * (range a).card + 4 * lengths p.1.val d * (∑ i ∈ range a, lengths p.1.val i)
      ≤ 4*M+4*M*M := by
    rw [card_range]
    have hl : lengths p.1.val d ≤ M := (BottomSort.count_le d p.2.1).trans hk
    exact add_le_add (by omega) (Nat.mul_le_mul (Nat.mul_le_mul_left _ hl)
      ((sum_le _ _).trans hk))
  obtain ⟨hx,m,n,f,g,hm,hn,hf,hg,e⟩ := h
  exact ⟨hx,m,n,f,g,hm.trans he,hn.trans he,hf,hg,e⟩

theorem cancel (ht : 1 < t) (ha : Δ ≤ d)
    (p : Labels k (r+d+1)) (y : Labels m (d+1)) {U V : ℂ}
    (he : ∀ i, Δ ≤ i → i < d → term t (r+d) p (r+i) = term t d y i)
    (h : gamma t d y • U = gamma t (r+d) p • V) :
    small t Δ d y • U = small t (r+Δ) (r+d) p • V := by
  let c := ∏ j ∈ range (d-Δ), term t d y (Δ+j)
  have hc : 0 < c := by
    apply prod_pos
    intro i hi
    have := mem_range.mp hi
    exact term_pos ht y (by omega)
  unfold small
  refine RowCut.cancel_match (gamma_pos ht y).le (gamma_pos ht p).le hc ?_ ?_ h
  · rw [gamma_sq ht,show range d = range (Δ+(d-Δ)) by congr 1; omega,
      prod_range_add,mul_comm]
  · rw [gamma_sq ht,show range (r+d) = range ((r+Δ)+(d-Δ)) by congr 1; omega,
      prod_range_add,mul_comm]
    congr 1
    apply prod_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [Nat.add_assoc,he _ (by omega) (by omega)]

end FourierSchur.CutRatioSmall

end
end

-- Query Physical
section

/-! # Lemma 6.1. One batched pulse at the Proposition 7.1 interface
The hypotheses concern a one-slot library and the ideal words of the
routed computation.  The output includes a single circuit, its adjoint,
all work wires, two exact routings, and the total query charge. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryPhysical
open Model QueryCapacity
open NandCompiler (ket)

variable {p M m b t r D G R n : ℕ} {lib : Library} {δ : ℝ}
  {X I : Type} [Fintype I]

def packedState (v : X → I → RecordSet m b t) (β : X → I → ℂ) (x : X) :=
  ∑ i, β x i • ket (initial (v x i))

def sortedState (v : X → I → RecordSet m b t) (β : X → I → ℂ) (x : X) :=
  ∑ i, β x i • ket (sorted (v x i))

theorem routed_norm (hm : 0 < m) (v : X → I → RecordSet m b t) (β : X → I → ℂ)
    (x : X) : ‖sortedState v β x‖ = ‖packedState v β x‖ := by
  obtain ⟨N,hx,hy,_,_,c,_,hc⟩ := coherent hm v β
  rw [← (ReachPad hy).norm_map,← (ReachPad hx).norm_map (packedState v β x)]
  unfold sortedState packedState
  rw [← hc,(run c).norm_map]

def TwoWay (x y : X → Space n) (B : ℕ) (ε : ℝ) : Prop :=
  ∃ a ≤ B, ∃ c : Circuit (n+a), c.length ≤ B ∧ (dagger c).length ≤ B ∧
    ∀ i, ‖run c (clean n a (x i)) - clean n a (y i)‖ ≤ ε ∧
      ‖run (dagger c) (clean n a (y i)) - clean n a (x i)‖ ≤ ε

theorem both {x y : X → Space n} (h : Close x y G δ) : TwoWay x y G δ := by
  obtain ⟨a,ha,c,hc,he⟩ := h.extract
  refine ⟨a,ha,c,hc,by rw [dagger_cost]; exact hc,fun i => ⟨he i,?_⟩⟩
  rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact he i

def fee (M b G R : ℕ) := 2 * routeFee (2*M) b + capBill M * G * (1+R)
def accuracy (p M r D : ℕ) (δ : ℝ) := capBill M * (δ + roundoff p M r D)

theorem physical (h71 : Proposition71 lib p M r D G δ) (hp : Priced lib R)
    (hδ : 0 ≤ δ) (hM : 0 < M) (hr : 0 < r) (hrD : r ≤ D)
    {sizes : Finset ℕ} (hsz : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ r)
    {v w : X → I → RecordSet (2*M) b t} {β γ : X → I → ℂ}
    (hs : Schedule p D (requests M sizes) (sortedState v β) (sortedState w γ))
    (hx : ∀ x, ‖packedState v β x‖ ≤ 1) :
    ∃ l : List ℕ, (requests M sizes).length ≤ work (requests M sizes) ∧
      work (requests M sizes) ≤ capBill M ∧ squares l ≤ work (requests M sizes) * G ∧
      (∀ i ∈ l, (i:ℝ) ≤ max 1 ((M:ℝ)/r)*G) ∧
      (∀ K j, (K,j) ∈ requests M sizes →
        0 < K ∧ K ≤ M ∧ 0 < j ∧ j ≤ r ∧ (K:ℝ)/D ≤ (M:ℝ)/r) ∧
      TwoWay (packedState v β) (packedState w γ) (fee M b G R) (accuracy p M r D δ) := by
  have hm : 0 < 2*M := by omega
  have hv : Reach (packedState v β) (sortedState v β) (routeFee (2*M) b) := coherent hm v β
  have hw : Reach (packedState w γ) (sortedState w γ) (routeFee (2*M) b) := coherent hm w γ
  have hn (x : X) : ‖sortedState v β x‖ ≤ 1 := (routed_norm hm v β x).trans_le (hx x)
  obtain ⟨l,hl,bl,cl,cn,wn⟩ := schedule h71 hp hδ hM hr hrD hsz hj hs hn
  refine ⟨l,cn,wn,hl,bl,?_,both (((hv.close.trans cl).trans hw.close.symm).mono ?_ ?_)⟩
  · intro K j h
    obtain ⟨hK,hj'⟩ := requests_mem h
    exact ⟨bucket_pos hM hK,(bucket_spec hK).1,(hj j hj').1,(hj j hj').2,ratio hK hr hrD⟩
  · have ha := Nat.mul_le_mul_right G wn
    have hb := Nat.mul_le_mul_right R (hl.trans ha)
    unfold fee
    rw [mul_add,mul_one]
    omega
  · rw [zero_add,add_zero]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cn.trans wn)) (by unfold roundoff; positivity)

theorem exp_bound {L : ℕ} (hL : 1 ≤ L) {A C : ℝ}
    (hM : (M:ℝ) ≤ Real.exp (C*L)) (hr : (r:ℝ) ≤ Real.exp (C*L)) (hd : 0 < D)
    (hδ : δ ≤ Real.exp (-(A+2*C+6)*L)) :
    accuracy (QueryPrecision.bits (A+6*C+6) L) M r D δ ≤ Real.exp (-A*L) := by
  have hg : (1:ℝ) ≤ D := by exact_mod_cast hd
  have ha : roundoff (QueryPrecision.bits (A+6*C+6) L) M r D ≤ Real.exp (-(A+2*C+6)*L) := by
    unfold roundoff
    refine (div_le_self (by positivity) hg).trans ?_
    refine (mul_le_mul (QueryPrecision.precision _ _)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul hr hM (by positivity) (by positivity)) 2)
        (by positivity) (by positivity)).trans_eq ?_
    rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hc : (capBill M:ℝ) ≤ 16 * Real.exp (C*L)^2 := by
    have hl : Nat.clog 2 M ≤ M := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
    have h : capBill M ≤ 16 * M^2 := by
      unfold capBill
      rcases M with _|m
      · simp
      nlinarith
    exact (show (capBill M:ℝ) ≤ 16 * M^2 by exact_mod_cast h).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM 2) (by positivity))
  have hs : (32:ℝ) ≤ Real.exp (6*L) := by
    calc
      _ ≤ 2^6 := by norm_num
      _ ≤ (Real.exp 1)^6 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        norm_num
        linarith [show (1:ℝ) ≤ L by exact_mod_cast hL]
  unfold accuracy
  refine (mul_le_mul_of_nonneg_left (add_le_add hδ ha) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  calc
    _ = 32 * (Real.exp (C*L)^2 * Real.exp (-(A+2*C+6)*L)) := by ring
    _ ≤ Real.exp (6*L) * (Real.exp (C*L)^2 * Real.exp (-(A+2*C+6)*L)) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by
      rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
      congr 1
      ring

end FourierSchur.QueryPhysical

end
end

-- Row Recursion Price Slots
section

/-! Slot accounting for Algorithm 5.2. A table is a chronological list of rows
of the alphabet bisection. The four tables may be different even when two
calls have the same dimensions. Individual rows use the static requests from
§6, not a set of distinct requests. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.RowRecursionPrice
open QueryCapacity (requests requests_mem requests_bill requests_positive)
open QueryPhysical (Suitable work count_le)
variable {L M u s w H : ℕ}
abbrev Table := List (Finset ℕ)
abbrev Slots := List (ℕ × ℕ)

def RowOK (c : Change) (a : Finset ℕ) : Prop :=
  a.card ≤ 2 ∧ ∀ j ∈ a, 0 < j ∧ j ≤ c.alphabet

def TableOK (H : ℕ) (c : Change) (t : Table) : Prop :=
  t.length ≤ H ∧ ∀ a ∈ t, RowOK c a

def ledger : List Change → List Table → Slots
  | c::cs, t::ts => t.flatMap (requests c.cap) ++ ledger cs ts
  | _, _ => []

theorem combine {a b : Slots} (ha : Suitable M s a) (hb : Suitable M s b) :
    Suitable M s (a++b) := by
  intro K j hj
  exact (List.mem_append.mp hj).elim (ha K j) (hb K j)

theorem work_add (a b : Slots) : work (a ++ b) = work a + work b := by
  simp [work]

/-- This bound charges a separate request for every occurrence of a
given alphabet size and every one of its capacity buckets. -/
theorem table_bound {c : Change} (hp : 1 ≤ c.cap) (hm : c.cap ≤ M)
    (hs : c.alphabet ≤ s) (t : Table) (ht : ∀ a ∈ t, RowOK c a) :
    Suitable M s (t.flatMap (requests c.cap)) ∧
    work (t.flatMap (requests c.cap)) ≤ t.length * (2*((Nat.clog 2 M+1)*(4*c.cap))) := by
  induction t with
  | nil => exact ⟨by simp [Suitable],by simp [work]⟩
  | cons a t ih =>
    obtain ⟨hn,hj⟩ := ht a List.mem_cons_self
    obtain ⟨hts,htb⟩ := ih (fun b hb => ht b (List.mem_cons_of_mem a hb))
    rw [List.flatMap_cons]
    constructor
    · refine combine ?_ hts
      intro K j h
      obtain ⟨hk,hK,hp'⟩ := requests_positive hp (fun i hi => (hj i hi).1) h
      exact ⟨hk,hK.trans hm,hp', (hj j (requests_mem h).2).2.trans hs⟩
    · rw [work_add,List.length_cons,Nat.succ_mul,add_comm (_ * _)]
      exact Nat.add_le_add ((requests_bill c.cap hn).trans (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.clog_mono_right 2 hm) _)))) htb

theorem ledger_bound {cs : List Change} {ts : List Table}
    (hc : ∀ c ∈ cs, 1 ≤ c.cap ∧ c.cap ≤ M ∧ c.alphabet ≤ s)
    (ht : List.Forall₂ (TableOK H) cs ts) :
    Suitable M s (ledger cs ts) ∧
    work (ledger cs ts) ≤ (cs.map Change.cap).sum * (8*(Nat.clog 2 M+1)*H) := by
  induction ht with
  | nil => exact ⟨by simp [ledger,Suitable],by simp [ledger,work]⟩
  | @cons c t cs ts h _ ih =>
    obtain ⟨hp,hm,hs⟩ := hc c List.mem_cons_self
    obtain ⟨hb,he⟩ := table_bound hp hm hs t h.2
    obtain ⟨hr,hs'⟩ := ih (fun a ha => hc a (List.mem_cons_of_mem _ ha))
    rw [ledger,work_add,List.map_cons,List.sum_cons,add_mul]
    exact ⟨combine hb hr,Nat.add_le_add
      ((he.trans (Nat.mul_le_mul_right _ h.1)).trans_eq (by ring)) hs'⟩

def allowance (M H : ℕ) := 32 * M * (Nat.clog 2 M + 1) * H

theorem all_slots (h : Input L M u s w) {ts : List Table}
    (ht : List.Forall₂ (TableOK H) (changes L M u s w) ts) :
    let q := ledger (changes L M u s w) ts
    q.length ≤ work q ∧ work q ≤ allowance M H ∧ Suitable M s q ∧
    ∀ K j, (K,j) ∈ q → j ≤ s+w ∧ (K:ℝ)/(s+w:ℕ) ≤ (M:ℝ)/(s+w:ℕ) := by
  obtain ⟨_,hc,hc'⟩ := changes_budget h
  have hb : ∀ c ∈ changes L M u s w, 1 ≤ c.cap ∧ c.cap ≤ M ∧ c.alphabet ≤ s := by
    intro c hmem
    obtain ⟨hp,hm,_,hr,_⟩ := hc' c hmem
    exact ⟨hp,hm,hr⟩
  obtain ⟨hr,ha⟩ := ledger_bound hb ht
  exact ⟨count_le _ hr, (ha.trans (Nat.mul_le_mul_right _ hc)).trans_eq
    (by unfold allowance; ring), hr, fun K j hk =>
      ⟨(hr K j hk).2.2.2.trans (Nat.le_add_right _ _),
       div_le_div_of_nonneg_right (Nat.cast_le.mpr (hr K j hk).2.1) (by positivity)⟩⟩

end FourierSchur.RowRecursionPrice

end
end
