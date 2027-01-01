import FourierSchur.QueryCircuits.QueryKeyBase
import FourierSchur.Synthesis.DenseLibrary
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.Fourier.CosetCircuits
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Liouville
import FourierSchur.RepresentationTheory.SchurEncoding
import FourierSchur.MatrixMultiplication.RationalRank
import FourierSchur.CircuitPrimitives.ElementarySeries
import FourierSchur.Foundations.PulseOperations
import FourierSchur.HarmonicAnalysis.Oscillator
import Mathlib.Algebra.Module.End
import Mathlib.Tactic.FinCases
import FourierSchur.Interactions.PhaseLogCalls

-- Grid Grover Input
section

/-!
# Success amplitudes after a coherent center-state preparation
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridGroverInput
open Model Control ExactThree

variable {n t a : ℕ}

theorem padded_ket (x : Bits n) (t : ℕ) :
    clean n t (ket x) = ket (pack (flat n t) (zeroBits t) x) :=
  NandCompiler.clean_ket _ _

theorem padded_zero (n t : ℕ) :
    clean n t (ket (zeroBits n)) = ket (zeroBits (n+t)) := by
  rw [padded_ket]
  apply congrArg ket
  funext i
  obtain ⟨j,rfl⟩ := (flat n t).surjective i
  cases j with
  | inl j => exact pack_left (flat n t) _ _ j
  | inr j => exact pack_right (flat n t) _ _ j

theorem expansion (ψ : Space n) : (∑ x, ψ x • ket x) = ψ :=
  NandCompiler.expand ψ

theorem projected (U : UnitaryOn (n+t)) (ψ v : Space n) (lam : ℂ) (f : Bits n → ℂ)
    (h : ∀ x, split (flat n t) (U (ket (pack (flat n t) (zeroBits t) x))) (zeroBits t) =
      f x • ket x)
    (hv : ∀ x, ψ x * f x = lam * v x) :
    split (flat n t) (U (clean n t ψ)) (zeroBits t) = lam • v := by
  let L : Space n →ₗ[ℂ] Space n :=
    (PiLp.projₗ 2 (fun _ : Bits t => Space n) (zeroBits t)) ∘ₗ
    (split (flat n t)).toLinearEquiv.toLinearMap ∘ₗ
    U.toLinearEquiv.toLinearMap ∘ₗ (clean n t).toLinearMap
  have hL (x : Bits n) : L (ket x) = f x • ket x := by
    change split (flat n t) (U (clean n t (ket x))) (zeroBits t) = _
    rw [padded_ket,h x]
  change L ψ = _
  conv_lhs => rw [← expansion ψ, map_sum]
  conv_rhs => rw [← expansion v, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul,hL,smul_smul,hv,smul_smul]

theorem prepend (A : Circuit (n+t+a)) (U : Bits a → UnitaryOn (n+t)) (c : Circuit n)
    (hA : run A = multiplex (flat (n+t) a) U) :
    run (place (flat (n+t) a) (place (flat n t) c) ++ A) =
      multiplex (flat (n+t) a) (fun i => (extend (flat n t) (run c)).trans (U i)) := by
  apply LinearIsometryEquiv.ext
  intro ψ
  apply (split (flat (n+t) a)).injective
  apply PiLp.ext
  intro i
  rw [run_append,hA,multiplex_block,place_run,run_place,multiplex_block]
  rfl

end FourierSchur.GridGroverInput

end
end

-- Multiplex
section

/-!
# Exact coherent selection of a family of circuits

The controls label sectors in a direct sum. Each step promotes one
spectator to a control wire, so the construction acts coherently and
does not require clean workspace.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Multiplex
open FourierSchur.Model FourierSchur.Control
open FourierSchur.ExactThree (label label_iff)
variable {a n N K : ℕ}

theorem binary (c : Bits 1 → Circuit n) (hc : ∀ i, (c i).length ≤ K) :
    ∃ d : Circuit (n+1), d.length ≤ 44*K ∧
      ∀ (ψ : Space (n+1)) (t : Bits 1),
        split (flat n 1) (run d ψ) t = run (c t) (split (flat n 1) ψ t) := by
  obtain ⟨d,hd,h⟩ := controlled_circuit (c (label false)) false
  obtain ⟨d',hd',h'⟩ := controlled_circuit (c (label true)) true
  refine ⟨d ++ d',?_,?_⟩
  · rw [List.length_append]
    have h₀ := hc (label false)
    have h₁ := hc (label true)
    omega
  · intro ψ t
    rw [run_append,h',h]
    cases ht : t 0 <;> simp [label_iff.mpr ht]

theorem compile_at (e : Layout N n a) (c : Bits a → Circuit n)
    (hc : ∀ i, (c i).length ≤ K) :
    ∃ d : Circuit N, d.length ≤ 44^a*K ∧
      ∀ (ψ : Space N) (t : Bits a), split e (run d ψ) t = run (c t) (split e ψ t) := by
  induction a generalizing n K with
  | zero =>
    let t : Bits 0 := fun _ => false
    refine ⟨place e (c t),?_,?_⟩
    · rw [place_length,pow_zero,one_mul]
      exact hc _
    · intro ψ u
      rw [place_run,Subsingleton.elim u t]
  | succ a ih =>
    let s := last a
    choose b hb he using fun u : Bits a =>
      binary (fun t => c (pack s u t)) (fun _ => hc _)
    obtain ⟨d,hd,h⟩ := ih (promote e s) b hb
    refine ⟨d,?_,?_⟩
    · rw [pow_succ,mul_assoc]
      exact hd
    · intro ψ t
      obtain ⟨⟨u,v⟩,ht⟩ := (splitBits s).symm.surjective t
      change pack s u v = t at ht
      subst t
      rw [← split_promote,h,he,split_promote]

theorem compile (c : Bits a → Circuit n) (hc : ∀ i, (c i).length ≤ K) :
    ∃ d : Circuit (n+a), d.length ≤ 44^a*K ∧
      run d = multiplex (flat n a) (fun i => run (c i)) := by
  obtain ⟨d,hd,h⟩ := compile_at (flat n a) c hc
  refine ⟨d,hd,?_⟩
  apply LinearIsometryEquiv.ext
  intro ψ
  apply (split (flat n a)).injective
  apply PiLp.ext
  intro t
  rw [h,multiplex_block]

end FourierSchur.Multiplex

end
end

-- Tensor Bundle
section

/-! # Section 8. Permuting data according to a shuffled row key -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorBundle
open Coset TensorFiber WithLp
open scoped Classical
variable {l a : ℕ}

abbrev RowWord (l a : ℕ) := Word l (Fin (a+1))
abbrev Data (l a : ℕ) := Word l (Fin a)
abbrev PairWord (l a : ℕ) := Word l (Fin ((a+1)*a))
abbrev Tags (l a : ℕ) := Sorted l (Fin (a+1))

def row (b : Fin ((a+1)*a)) := (finProdFinEquiv.symm b : Fin (a+1) × Fin a).1
def val (b : Fin ((a+1)*a)) := (finProdFinEquiv.symm b : Fin (a+1) × Fin a).2
def put (w : RowWord l a) (x : Data l a) : PairWord l a := fun i => finProdFinEquiv (w i,x i)

theorem row_put (w : RowWord l a) (x : Data l a) : row ∘ put w x = w := by
  funext i
  simp [row,put]

theorem val_put (w : RowWord l a) (x : Data l a) : val ∘ put w x = x := by
  funext i
  simp [val,put]

theorem put_split (z : PairWord l a) : put (row ∘ z) (val ∘ z) = z := by
  funext i
  exact finProdFinEquiv.apply_symm_apply _

def scatter (x : Data l a) (w : RowWord l a) := put w (move (sorter w)⁻¹ x)

def layout (l a : ℕ) : Data l a × RowWord l a ≃ PairWord l a where
  toFun z := scatter z.1 z.2
  invFun z := (move (sorter (row ∘ z)) (val ∘ z),row ∘ z)
  left_inv := by
    intro z
    simp only [scatter,row_put,val_put,← move_mul,mul_inv_cancel,move_one]
  right_inv := by
    intro z
    simp only [scatter,move_cancel,put_split]

def basis (m : Tags l a) (c : ℂ) : State (Tags l a) :=
  toLp 2 fun u => if u = m then c else 0

theorem basis_norm (m : Tags l a) (c : ℂ) : ‖basis m c‖^2 = ‖c‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_eq_single m]
  · simp [basis]
  · intro i _ hi
    simp [basis,hi]
  · simp

variable {m : Tags l a} {f : Data l a → ℂ}

theorem amplitude (hf : Fixed m f) (x : Data l a) (w : RowWord l a) :
    symmetric l (Fin ((a+1)*a)) (compress row val m f) (scatter x w) =
      symmetric l (Fin (a+1)) (basis m (f x)) w := by
  rw [expand _ _ hf,lift,scatter,row_put,val_put,← move_mul,mul_inv_cancel,move_one,
    symmetric_apply]
  by_cases h : sort w = m
  · subst m
    simp [basis]
  · simp [basis,h]

theorem mass (hf : Fixed m f) :
    ‖compress row val m f‖^2 = ∑ x, ‖f x‖^2 := by
  rw [← (symmetric l (Fin ((a+1)*a))).norm_map,PiLp.norm_sq_eq_of_L2,
    ← Equiv.sum_comp (layout l a),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [layout,Equiv.coe_fn_mk,amplitude hf]
  rw [← PiLp.norm_sq_eq_of_L2,LinearIsometry.norm_map,basis_norm]

end FourierSchur.TensorBundle

end
end

-- Recursion Node Geometry
section

/-! Validity and total capped area of the explicit procedure in Algorithm 5.1.
The root conversion and both conversions at each transposition are charged.
The bound on the local divisor applies to (5.4) before any tensor calls. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace FourierSchur.RecursionNode
variable {L m W : ℕ}

def factor (L : ℕ) := 5185*L^2

theorem schedule (hL : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) :
    (∀ q ∈ program L m W, Site.Valid L m W q) ∧
    load m (program L m W) ≤ factor L * m := by
  have hlo : m ≤ L^2*m := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0 < L))
  unfold program factor
  split
  next h =>
    constructor
    · intro q hq
      obtain rfl := List.mem_singleton.mp hq
      exact ⟨hw,hw',h⟩
    · simp only [load,Site.cap,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      rw [mul_assoc]
      omega
  next h =>
    have hb : 16 ≤ L^5 := (by decide : 16 ≤ 4^5).trans (Nat.pow_le_pow_left hL _)
    obtain ⟨a,ha⟩ := Encoding.plan_exists hb hw hw' le_rfl le_rfl
      (Encoding.logarithmic_depth (by omega) hw' hm)
    have hm' := (Encoding.specialize_plan (C:=0) hL (by simp) ha).1
    obtain ⟨hq,he⟩ := from_plan (by omega) (by omega) ha
    have h₁ : (L^5)^2 ≤ 4*m := by
      have := Nat.pow_le_pow_right (show 0 < L^5 by omega) (by decide : 2 ≤ 4)
      omega
    have h₂ : m ≤ m*W := Nat.le_mul_of_pos_right _ hw
    constructor
    · intro q hmem
      rcases List.mem_append.mp hmem with hi|hi
      · exact hq _ hi
      · obtain rfl := List.mem_singleton.mp hi
        exact ⟨hw,le_rfl,by omega,h₁,by omega,le_min le_rfl h₂⟩
    · have hz : load m [.perm m W true] = m := by
        simp [load,Site.cap,min_eq_left h₂]
      rw [load_append,hz,mul_assoc]
      rw [mul_assoc] at hm'
      omega

theorem geometry (q : Site) (h : q.Valid L m W) :
    1 ≤ q.divisor m ∧ q.cap m ≤ m ∧ q.cap m ≤ q.divisor m * W ∧
    q.cap m ≤ 3*(q.divisor m)^2 ∧ 1 ≤ q.cap m := by
  cases q with
  | small =>
    obtain ⟨hw,hh,_⟩ := h
    have hm := hw.trans hh
    exact ⟨hm,le_rfl,Nat.le_mul_of_pos_right _ hw,
      (Nat.le_self_pow (by decide : 2 ≠ 0) m).trans (Nat.le_mul_of_pos_left _ (by decide)),hm⟩
  | leaf s v =>
    obtain ⟨hv,hw,hs,_,hm⟩ := h
    have hz := Nat.mul_pos (hv.trans hs) hv
    simp only [Site.divisor,Site.cap,min_eq_right hm]
    refine ⟨hv.trans hs,hm,Nat.mul_le_mul_left _ hw,?_,hz⟩
    rw [sq]
    exact (Nat.mul_le_mul_left s hs).trans (Nat.le_mul_of_pos_left _ (by decide))
  | extend u s v =>
    obtain ⟨hw,hs,hi⟩ := h
    obtain ⟨_,_,hv,hM⟩ := RowRecursionPrice.scale hi
    simp only [Site.divisor,Site.cap]
    refine ⟨by omega,min_le_left _ _,(min_le_right _ _).trans
      (Nat.mul_le_mul (Nat.le_add_right ..) hw),?_,hM⟩
    rw [sq]
    exact (min_le_right _ _).trans ((Nat.mul_le_mul (Nat.le_add_right s v)
      (Nat.le_add_left v s)).trans (Nat.le_mul_of_pos_left _ (by decide)))
  | perm r v b =>
    obtain ⟨_,hw,hr,_,hn,hM⟩ := h
    simp only [Site.divisor,Site.cap]
    refine ⟨hr,min_le_left _ _,(min_le_right _ _).trans (Nat.mul_le_mul_left _ hw),?_,
      hr.trans hM⟩
    exact (min_le_right _ _).trans ((Nat.mul_le_mul_left r hn).trans_eq (by ring))

end FourierSchur.RecursionNode

end

-- Design Walk Decay
section

/-! # Lemma 7.3. Geometric decay and explicit independent walk length -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignWalk
open scoped InnerProductSpace

variable {G E I : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype I] [Nonempty I] [CompleteSpace E]
variable (ρ : G →* (E ≃ₗᵢ[ℂ] E)) (S : I → G) {C δ : ℝ}

theorem projected_norm (x : E) : ‖x - (fixed ρ).starProjection x‖ ≤ ‖x‖ := by
  have h := (fixed ρ).starProjection_inner_eq_zero x _ ((fixed ρ).starProjection_apply_mem x)
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  rw [sub_add_cancel] at he
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [he,sq_nonneg ‖(fixed ρ).starProjection x‖]

theorem power_perp_bound (hC : 1 ≤ C) (h : Comparison ρ S C) {x : E}
    (hx : x ∈ (fixed ρ)ᗮ) (n : ℕ) :
    ‖(step ρ S ^ n) x‖ ≤ rate C (Fintype.card I)^n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (step ρ S),mul_apply_eq_comp,pow_succ',mul_assoc]
    exact (contraction ρ S (by linarith : 0 < C) h (pow_perp ρ S hx n)).trans
      (mul_le_mul_of_nonneg_left ih (rate_nonneg hC Fintype.card_pos))

theorem power_bound (hC : 1 ≤ C) (h : Comparison ρ S C) (x : E) (n : ℕ) :
    ‖(step ρ S ^ n) x - (fixed ρ).starProjection x‖ ≤ rate C (Fintype.card I)^n * ‖x‖ := by
  have he := power_perp_bound ρ S hC h ((fixed ρ).sub_starProjection_mem_orthogonal x) n
  rw [map_sub,pow_fixed ρ S ((fixed ρ).starProjection_apply_mem x)] at he
  exact he.trans (mul_le_mul_of_nonneg_left (projected_norm ρ x)
    (pow_nonneg (rate_nonneg hC Fintype.card_pos) n))

theorem rate_bound (hC : 1 ≤ C) {m n : ℕ} (hm : 0 < m) (hd : 0 < δ)
    (hn : 2*C*m*Real.log (1/δ) ≤ n) : rate C m ^ n ≤ δ := by
  have hp : 0 < 2*C*m := by positivity
  have hr : rate C m ≤ Real.exp (-(1/(2*C*m))) := by
    unfold rate
    linarith only [Real.add_one_le_exp (-(1/(2*C*m)))]
  apply (pow_le_pow_left₀ (rate_nonneg hC hm) hr n).trans
  rw [← Real.exp_nat_mul,← Real.exp_log hd]
  apply Real.exp_le_exp.mpr
  rw [one_div,Real.log_inv] at hn
  rw [mul_neg,← mul_div_assoc,mul_one,neg_le]
  exact (le_div_iff₀ hp).mpr (by linarith only [hn])

theorem coefficient_bound (hC : 1 ≤ C) (h : Comparison ρ S C) (n : ℕ) (hd : 0 < δ)
    (hn : 2*C*Fintype.card I * Real.log (1/δ) ≤ n)
    (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖⟪y,(step ρ S ^ n) x⟫_ℂ - ⟪y,(fixed ρ).starProjection x⟫_ℂ‖ ≤ δ := by
  rw [← inner_sub_right]
  apply (norm_inner_le_norm _ _).trans
  rw [hy,one_mul]
  have he := power_bound ρ S hC h x n
  rw [hx,mul_one] at he
  exact he.trans (rate_bound hC Fintype.card_pos hd hn)

end FourierSchur.DesignWalk

end
end

-- Design Walk Spectrum
section

/-! # Lemma 7.3. Real spectrum for a uniformly sampled inverse-closed set -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignWalk
open scoped InnerProductSpace

variable {G E I : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype I]
variable (ρ : G →* (E ≃ₗᵢ[ℂ] E)) (S : I → G)

theorem inverse_order (hinv : InverseClosed S) (hi : Function.Injective S) :
    ∃ e : Equiv.Perm I, ∀ i, S (e i) = (S i)⁻¹ := by
  unfold InverseClosed at hinv
  choose f hf using hinv
  have hh : Function.Involutive f := by
    intro i
    apply hi
    rw [hf,hf,inv_inv]
  exact ⟨⟨f,f,hh,hh⟩,hf⟩

theorem symmetric (hinv : InverseClosed S) (hi : Function.Injective S) (x y : E) :
    ⟪step ρ S x,y⟫_ℂ = ⟪x,step ρ S y⟫_ℂ := by
  obtain ⟨e,he⟩ := inverse_order S hinv hi
  rw [step_apply,step_apply,inner_smul_left,inner_smul_right,sum_inner,inner_sum]
  simp only [map_inv₀,map_natCast]
  congr 1
  apply Fintype.sum_equiv e
  intro i
  rw [he,← (ρ (S i)).inner_map_map x,← act,mul_inv_cancel,act_one]

variable [CompleteSpace E] [Nonempty I] {K : ℕ}

theorem absolute_eigenvalue (h : EvenNet ρ S K) (hinv : InverseClosed S) (hk : 0 < K)
    {x : E} (hx : x ∈ (fixed ρ)ᗮ) (hz : x ≠ 0) {z : ℂ} (he : step ρ S x = z • x) :
    ‖z‖ ≤ 1-1/(32*(Fintype.card I:ℝ)*(K:ℝ)^2) := by
  have hb := contract ρ S h hinv hk hx
  rw [he,norm_smul] at hb
  exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr hz)

end FourierSchur.DesignWalk

end
end

-- Design Product
section

/-! # Lemma 7.3. Overlap of product spans with inactive registers -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.DesignOverlap
open Finset
open scoped InnerProductSpace Classical

abbrev Ket (D : Type) := EuclideanSpace ℂ D
variable {A B C R I J : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype I] [Fintype J] [Fintype R]

def tensor (A B C : Type) [Fintype A] [Fintype B] [Fintype C] :
    Embedding (Ket A) (Ket B) (Ket C) (Ket (A × B × C)) where
  run x y z := WithLp.toLp 2 fun q => x q.1 * y q.2.1 * z q.2.2
  factor a b c x y z := by
    simp only [PiLp.inner_apply,Fintype.sum_prod_type,
      RCLike.inner_apply,map_mul]
    simp only [sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp only [sum_mul]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring

theorem tensor_apply (x : Ket A) (y : Ket B) (z : Ket C) (q : A × B × C) :
    (tensor A B C).run x y z q = x q.1 * y q.2.1 * z q.2.2 := rfl

variable (a : I → Ket A) (b : I → Ket B) (c : I → Ket C)
  (x y : Ket (A × B × C))

theorem left (hx : ∀ k, ∃ w : I → ℂ, ∀ i j,
    x (i,j,k) = ∑ p, w p * (a p i * b p j)) :
    ∃ w : I → Ket C, x = ∑ p, (tensor A B C).run (a p) (b p) (w p) := by
  choose w h using hx
  refine ⟨fun p => WithLp.toLp 2 fun k => w k p,?_⟩
  apply PiLp.ext
  rintro ⟨i,j,k⟩
  rw [h k i j,WithLp.ofLp_sum,Finset.sum_apply]
  exact sum_congr rfl fun p _ => mul_comm _ _

theorem right (hy : ∀ i, ∃ w : I → ℂ, ∀ j k,
    y (i,j,k) = ∑ p, w p * (b p j * c p k)) :
    ∃ w : I → Ket A, y = ∑ p, (tensor A B C).run (w p) (b p) (c p) := by
  choose w h using hy
  refine ⟨fun p => WithLp.toLp 2 fun i => w i p,?_⟩
  apply PiLp.ext
  rintro ⟨i,j,k⟩
  rw [h i j k,WithLp.ofLp_sum,Finset.sum_apply]
  exact sum_congr rfl fun p _ => (mul_assoc _ _ _).symm

theorem product_angle
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1) (hc : ∀ i, ‖c i‖ = 1)
    (hg : ∀ i, ∑ j ∈ univ.erase i, ‖⟪b i,b j⟫_ℂ‖ ≤ 1/16)
    (hx : ∀ k, ∃ w : I → ℂ, ∀ i j, x (i,j,k) = ∑ p, w p * (a p i * b p j))
    (hy : ∀ i, ∃ w : I → ℂ, ∀ j k, y (i,j,k) = ∑ p, w p * (b p j * c p k))
    (hz : ∀ p, ⟪x,(tensor A B C).run (a p) (b p) (c p)⟫_ℂ = 0) :
    ‖⟪x,y⟫_ℂ‖ ≤ (‖x‖^2 + ‖y‖^2)/15 := by
  obtain ⟨w,rfl⟩ := left a b x hx
  obtain ⟨v,rfl⟩ := right b c y hy
  exact (tensor A B C).angle a v b c w ha hb hc hg hz

open DesignInterval

theorem outside (e : J ≃ (A × B × C) × R) (u v : Ket J)
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1) (hc : ∀ i, ‖c i‖ = 1)
    (hg : ∀ i, ∑ j ∈ univ.erase i, ‖⟪b i,b j⟫_ℂ‖ ≤ 1/16)
    (hx : ∀ r k, ∃ w : I → ℂ, ∀ i j, u (e.symm ((i,j,k),r)) = ∑ p, w p * (a p i * b p j))
    (hy : ∀ r i, ∃ w : I → ℂ, ∀ j k, v (e.symm ((i,j,k),r)) = ∑ p, w p * (b p j * c p k))
    (hz : ∀ p r, ⟪isolate e r ((tensor A B C).run (a p) (b p) (c p)),u⟫_ℂ = 0) :
    ‖⟪u,v⟫_ℂ‖ ≤ (‖u‖^2 + ‖v‖^2)/15 := by
  rw [DesignInterval.inner_sum e,norm_sq e,norm_sq e,← sum_add_distrib,sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ =>
    product_angle a b c _ _ ha hb hc hg (hx r) (hy r) ?_)
  intro p
  have hs := hz p r
  rw [DesignInterval.inner_sum e,sum_eq_single r] at hs
  · rw [slice_isolate,if_pos rfl] at hs
    exact inner_eq_zero_symm.mp hs
  · intro s _ hs
    rw [slice_isolate,if_neg hs,inner_zero_left]
  · simp

end FourierSchur.DesignOverlap

end
end

-- Duhamel Evaluation
section

/-! # Evaluating homogeneous logarithmic coefficients on the ideal vector -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelEvaluation

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelJet
open FourierSchur.FreeWords FourierSchur.DuhamelDynkin Finset

variable {ι R : Type*} [Ring R] [Algebra ℂ R] (X : ι → R)

theorem realize_form {d : ℕ} (P : LieForm ι d) :
    Realizes X d (P.value letter) (P.value X) := by
  induction P with
  | letter i => exact Realizes.letter X i
  | bracket a b h k => exact h.comm k
  | plus a b h k => exact h.add k
  | scaleBy c a h => exact h.smul c

theorem realize_nest (p : List ι) (j : ι) :
    Realizes X (p.length+1) (nest letter p j) (nest X p j) := by
  induction p with
  | nil => exact Realizes.letter X j
  | cons i p ih =>
    rw [List.length_cons, Nat.add_comm _ 1]
    exact (Realizes.letter X i).comm ih

theorem realize_jet (w : Word ι) (n : ℕ) (p : List ι) (j : ι) :
    Realizes X (n+p.length+1) (jet letter w n p j) (jet X w n p j) := by
  induction w generalizing n p with
  | nil =>
    rw [jet, jet]
    split
    · subst n; rw [zero_add]; exact realize_nest X p j
    · exact Realizes.zero _ _
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    rw [jet, jet]
    refine Realizes.sum _ _ _ fun k hk => ?_
    have h := (ih (n-k) (List.replicate k i ++ p)).smul (factor b k)
    rw [List.length_append, List.length_replicate,
      show n-k+(k+p.length) = n+p.length by have := mem_range.mp hk; omega] at h
    exact h

theorem realize_log (w : Word ι) (n : ℕ) :
    Realizes X (n+1) (logJet letter w n) (logJet X w n) := by
  induction w with
  | nil => exact Realizes.zero _ _
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    rw [logJet, logJet]
    exact ih.add ((realize_jet X w n [] i).smul _)

theorem act_word (p : List ι) (j : ι) :
    action X (MonoidAlgebra.single (FreeMonoid.ofList (p ++ [j])) 1) (0,1) =
      (nest X p j, 0) := by
  induction p with
  | nil => simp [action, tangent_apply, bracket, nest]
  | cons i p ih =>
    simp only [List.cons_append, FreeMonoid.ofList_cons, action,
      MonoidAlgebra.lift_single, one_smul, map_mul, Module.End.mul_apply] at ih ⊢
    rw [ih]
    simp [tangent_apply, nest]

theorem dynkin_evaluation {d : ℕ} {f : Poly ι} {A : R} (h : Realizes X d f A) :
    (d:ℂ) • A = ∑ w ∈ f.coeff.support,
      f.coeff w • (action X (MonoidAlgebra.single w 1) (0,1)).1 := by
  have he : (d:ℂ) • A = (action X f (0,1)).1 := by
    rw [h.acts, tangent_apply]
    simp [bracket]
  have hs : f = ∑ w ∈ f.coeff.support, f.coeff w • (MonoidAlgebra.single w 1 : Poly ι) := by
    simpa [Finsupp.sum, MonoidAlgebra.smul_single] using (MonoidAlgebra.sum_coeff_single f).symm
  rw [he]
  conv_lhs => rw [hs]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Prod.fst_sum, Prod.smul_fst]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem dynkin_bound {Y : ι → End E} {d : ℕ} {f : Poly ι} {A : End E}
    (h : Realizes Y (d+1) f A) (v : E) {K : ℝ}
    (hb : ∀ (p : List ι) (j : ι), p.length = d → ‖nest Y p j v‖ ≤ K) :
    ‖A v‖ ≤ K * mass f := by
  have hw (w : FreeMonoid ι) (hw : w ∈ f.coeff.support) :
      ‖(action Y (MonoidAlgebra.single w 1) (0,1)).1 v‖ ≤ K := by
    obtain ⟨p,j,hj⟩ : ∃ p j, w.toList = p ++ [j] := by
      have hd := h.homogeneous w hw
      generalize w.toList = l at *
      induction l using List.reverseRecOn with
      | nil => simp at hd
      | append_singleton => exact ⟨_,_,rfl⟩
    have he := act_word Y p j
    rw [← hj, FreeMonoid.ofList_toList] at he
    rw [he]
    exact hb p j (by simpa [hj] using h.homogeneous w hw)
  have he := LinearMap.congr_fun (dynkin_evaluation Y h) v
  rw [LinearMap.smul_apply, LinearMap.sum_apply] at he
  calc
    ‖A v‖ ≤ ‖((d+1:ℕ):ℂ) • A v‖ := by
      rw [norm_smul, Complex.norm_natCast]
      exact le_mul_of_one_le_left (norm_nonneg _) (by simp)
    _ ≤ _ := by
      rw [he, mass, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun w hw' => ?_)
      rw [LinearMap.smul_apply, norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hw w hw') (norm_nonneg _)

end FourierSchur.DuhamelEvaluation

end
end

-- Duhamel Quartic
section

/-! # The constant quartic target and its formal logarithmic derivative -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelQuartic

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelJet
open FourierSchur.FreeWords PowerSeries Finset

variable {ι : Type*}

def ideal (Y : Poly ι) : Series ι := PowerSeries.mk fun n =>
  if n % 4 = 0 then (factor 1 (n/4) : ℂ) • Y^(n/4) else 0

def radialY (Y : Poly ι) : Series ι := (4:ℂ) • (X^4 * C Y)

def term {R : Type*} [Ring R] [Algebra ℂ R] (Y : R) (n : ℕ) : R :=
  if n = 3 then (4:ℂ) • Y else 0

theorem ideal_constant (Y : Poly ι) : constantCoeff (ideal Y) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, ideal, coeff_mk]
  simp [factor]

theorem radial_coeff (Y : Poly ι) (n : ℕ) :
    coeff n (radialY Y) = if n = 4 then (4:ℂ) • Y else 0 := by
  rw [radialY, X_pow_mul, coeff_smul, coeff_C_mul_X_pow]
  split <;> simp_all

theorem radial_term (Y : Poly ι) (n : ℕ) : coeff (n+1) (radialY Y) = term Y n := by
  simp only [radial_coeff, term, show n + 1 = 4 ↔ n = 3 by omega]

theorem ratio (k : ℕ) :
    (↑(4*(k+1) : ℕ) : ℂ) * ↑(factor 1 (k+1)) = 4 * ↑(factor 1 k) := by
  norm_cast
  simp only [factor, one_pow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

theorem ideal_degree (Y : Poly ι) (n : ℕ) :
    coeff n (radialY Y * ideal Y) = n • coeff n (ideal Y) := by
  rw [radialY, smul_mul_assoc, coeff_smul, mul_assoc, coeff_X_pow_mul']
  by_cases hn : 4 ≤ n
  · rw [if_pos hn, coeff_C_mul, ideal, coeff_mk, coeff_mk]
    by_cases he : n % 4 = 0
    · obtain ⟨k,hk⟩ : ∃ k, (n - 4) / 4 = k ∧ n / 4 = k + 1 ∧ n = 4 * (k+1) :=
        ⟨(n-4)/4,by omega⟩
      rw [if_pos he, if_pos (show (n-4)%4 = 0 by omega), hk.1, hk.2.1,
        ← Nat.cast_smul_eq_nsmul ℂ, hk.2.2, smul_smul, ratio, pow_succ', mul_smul_comm, smul_smul]
    · simp [he, show (n-4)%4 ≠ 0 by omega]
  · rw [if_neg hn, smul_zero]
    interval_cases n <;> norm_num [ideal]

theorem radial_weight {L : ℕ} (hL : 4 ≤ L) (ρ : ℝ) (Y : Poly ι) :
    weight L ρ (radialY Y) ≤ 4 * ρ^4 * mass Y := by
  rw [weight, sum_eq_single 4]
  · rw [radial_coeff, if_pos rfl, mass_smul, show ‖(4:ℂ)‖ = (4:ℝ) by norm_num]
    exact le_of_eq (by ring)
  · intro n _ hn
    rw [radial_coeff, if_neg hn, mass_zero, mul_zero]
  · intro hn
    exact (hn (mem_range.mpr (by omega))).elim

theorem weight_radial_control {L : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (u d : Series ι)
    (h₀ : constantCoeff u = 1)
    (hd : ∀ n : ℕ, coeff n (d*u) = n • coeff n u)
    (hb : weight L ρ d ≤ 1/3) : weight L ρ (1-u) ≤ 1/2 := by
  have hh : weight L ρ (1-u) ≤ weight L ρ (d*u) := by
    apply Finset.sum_le_sum
    intro n _
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hρ n)
    rw [hd, mass_nsmul, map_sub]
    by_cases hn : n = 0
    · simp [hn, coeff_zero_eq_constantCoeff, h₀]
    rw [coeff_one, if_neg hn, zero_sub, mass_neg]
    exact le_mul_of_one_le_left (mass_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  have hw := weight_add (L := L) hρ (1 : Series ι) (-(1-u))
  rw [← sub_eq_add_neg, sub_sub_cancel, weight_one, weight_neg] at hw
  have ht := (hh.trans (weight_mul hρ d u)).trans
    (mul_le_mul_of_nonneg_right hb (weight_nonneg hρ u))
  linarith

theorem weight_ideal {L : ℕ} {ρ : ℝ} (hL : 4 ≤ L) (hρ : 0 ≤ ρ) (Y : Poly ι)
    (hb : 4 * ρ^4 * mass Y ≤ 1/3) : weight L ρ (1 - ideal Y) ≤ 1/2 :=
  weight_radial_control hρ _ _ (ideal_constant Y) (ideal_degree Y)
    ((radial_weight hL ρ Y).trans hb)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem derivative_sum {L : ℕ} (hL : 4 ≤ L) (Y : End E) (v : E) (u : ℝ) :
    (∑ n ∈ range L, u^n • term Y n v) = (4*u^3) • Y v := by
  rw [sum_eq_single 3]
  · rw [term, if_pos rfl, LinearMap.smul_apply, mul_comm, mul_smul]
    norm_cast
  · intro n _ hn
    simp [term, hn]
  · intro h
    exact (h (mem_range.mpr hL)).elim

end FourierSchur.DuhamelQuartic

end
end

-- Duhamel Remainder
section

/-! # G.4. The uniform operator remainder on the prescribed orbit
A single new pulse has a variable endpoint. The fundamental estimate
uses its derivative and the bound one degree lower, on words respecting
both the length and total absolute duration budgets.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelRemainder

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelJet Finset

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {X : ι → End E} {F : Flow X} {L N : ℕ} {u τ W M : ℝ} {v : E}

theorem cost_nonneg (w : Word ι) : 0 ≤ charge id w := by
  induction w with
  | nil => simp [charge]
  | cons a w ih =>
    change 0 ≤ |a.2| + charge id w
    exact add_nonneg (abs_nonneg _) ih

def Moment (F : Flow X) (L N : ℕ) (τ W M u : ℝ) (v : E) : Prop :=
  ∀ w : Word ι, w.length ≤ N → |u| * charge id w ≤ τ →
    ∀ (p : List ι) (j : ι), p.length ≤ L →
      ‖nest X p j (pull F w u v)‖ ≤ W * M^(p.length+1)

theorem movement {f g : ℝ → E} {b A : ℝ} (hd : ∀ a, HasDerivAt f (g a) a)
    (hb : ∀ a, |a| ≤ |b| → ‖g a‖ ≤ A) : ‖f b‖ ≤ ‖f 0‖ + A*|b| := by
  let I := Set.Icc (-|b|) |b|
  have h : ∀ x ∈ I, HasDerivWithinAt f (g x) I x := fun x _ => (hd x).hasDerivWithinAt
  have h₀ : (0:ℝ) ∈ I := abs_le.mp (by simp)
  have h₁ : b ∈ I := abs_le.mp le_rfl
  have hh := (convex_Icc (-|b|) |b|).norm_image_sub_le_of_norm_hasDerivWithin_le
    h (fun a ha => hb a (abs_le.mpr ha)) h₀ h₁
  simp only [sub_zero, Real.norm_eq_abs] at hh
  calc
    ‖f b‖ = ‖f 0 + (f b - f 0)‖ := by abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl hh)

theorem combine {A T b u : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T) (k : ℕ) :
    A * (|u| * T)^(k+1) + |u| * (A * (|u| * (|b|+T))^k) * |b| ≤
      A * (|u| * (|b|+T))^(k+1) := by
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ |u| * T)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg b)) (abs_nonneg u)) k
  rw [pow_succ, pow_succ]
  nlinarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ A * (|u| * T))]

theorem conjugation_error (hW : 0 ≤ W) (hM : 0 ≤ M) (h : Moment F L N τ W M u v)
    (k : ℕ) (w : Word ι) (p : List ι) (j : ι)
    (hp : p.length + k ≤ L) (hw : w.length ≤ N) (ht : |u| * charge id w ≤ τ) :
    ‖conjugate F w u (nest X p j) v - truncation X k w p j u v‖ ≤
      W * M^(p.length+1+k) * (|u| * charge id w)^k := by
  induction k generalizing w p with
  | zero =>
    simpa only [conjugate, Module.End.mul_apply, evolve_norm, truncation,
      range_zero, sum_empty, sub_zero, pow_zero, mul_one, Nat.add_zero] using
      h w hw ht p j (by omega)
  | succ k ih =>
    induction w with
    | nil =>
      rw [truncation_nil, conjugate, evolve, pull, one_mul, mul_one, sub_self, norm_zero]
      have := cost_nonneg (ι := ι) []
      positivity
    | cons a w ihw =>
      obtain ⟨i,b⟩ := a
      let f (a : ℝ) := conjugate F ((i,a)::w) u (nest X p j) v -
        truncation X (k+1) ((i,a)::w) p j u v
      let g (a : ℝ) := u • (conjugate F ((i,a)::w) u (nest X (i::p) j) v -
        truncation X k ((i,a)::w) (i::p) j u v)
      let D := |u| * (|b| + charge id w)
      let A := W * M^(p.length+1+(k+1))
      have hT := cost_nonneg w
      have hA : 0 ≤ A := by unfold A; positivity
      have hd (a : ℝ) : HasDerivAt f (g a) a := by
        unfold f g
        rw [smul_sub]
        exact (conjugate_deriv F i j p w v u a).sub (truncation_deriv X k w i j p v u a)
      have hb (a : ℝ) (ha : |a| ≤ |b|) : ‖g a‖ ≤ |u| * (A * D^k) := by
        have hcost : |u| * charge id ((i,a)::w) ≤ D :=
          mul_le_mul_of_nonneg_left (add_le_add ha le_rfl) (abs_nonneg _)
        have hz := ih ((i,a)::w) (i::p) (by simp; omega) hw (hcost.trans ht)
        dsimp only [g]
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left (hz.trans ?_) (abs_nonneg _)
        rw [show (i::p).length + 1 + k = p.length + 1 + (k+1) by simp; omega]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (mul_nonneg (abs_nonneg _) (cost_nonneg _)) hcost _) hA
      have h₀ : ‖f 0‖ ≤ A * (|u| * charge id w)^(k+1) := by
        simp only [f, conjugate_zero, truncation, jet_zero]
        exact ihw (by simp at hw; omega)
          ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg b))
            (abs_nonneg _)).trans ht)
      exact (movement hd hb).trans ((add_le_add h₀ le_rfl).trans (combine hA hT k))

theorem log_error (hW : 0 ≤ W) (hM : 0 ≤ M) (h : Moment F L N τ W M u v)
    (w : Word ι) (hw : w.length ≤ N) (ht : |u| * charge id w ≤ τ) :
    ‖logarithm F w u v - approxLog X L w u v‖ ≤
      charge id w * (W * M^(1+L) * (|u| * charge id w)^L) := by
  induction w with
  | nil => simp [charge, logarithm, approxLog, logJet]
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    have hT := cost_nonneg w
    have hle : charge id w ≤ |b| + charge id w := le_add_of_nonneg_left (abs_nonneg b)
    have hu := mul_le_mul_of_nonneg_left hle (abs_nonneg u)
    have hn : w.length ≤ N := by simp at hw; omega
    have ht' := hu.trans ht
    have ha := conjugation_error hW hM h L w [] i (by simp) hn ht'
    have hb := ih hn ht'
    rw [logarithm, LinearMap.add_apply, LinearMap.smul_apply, approxLog_cons,
      add_sub_add_comm, ← smul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    refine (add_le_add hb (mul_le_mul_of_nonneg_left ha (abs_nonneg b))).trans ?_
    simp only [List.length_nil, zero_add]
    rw [← add_mul, add_comm (charge id w)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg (abs_nonneg u) hT) hu L) (by positivity))
      (add_nonneg (abs_nonneg _) hT)

end FourierSchur.DuhamelRemainder

end
end

-- Duhamel Series
section

/-! # Exact identities in the free word series
The Euler derivation is used purely coefficientwise, so the identities
also hold after truncation to any prescribed degree.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelSeries
open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelJet
open FourierSchur.FreeWords PowerSeries Finset

variable {ι : Type*}

theorem degree_mul (f g : Series ι) : degree (f*g) = degree f*g + f*degree g := by
  ext n : 1
  rw [coeff_degree, coeff_mul, smul_sum, map_add, coeff_mul, coeff_mul, ← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [← mem_antidiagonal.mp ha, add_smul, coeff_degree, coeff_degree,
    smul_mul_assoc, mul_smul_comm]

theorem degree_C (a : Poly ι) : degree (C a) = 0 := by
  ext n : 1
  cases n <;> simp

def collect (f : ℕ → Series ι) : Series ι :=
  PowerSeries.mk fun n => ∑ i ∈ range (n+1), coeff (n-i) (f i)

theorem collect_sum (f : ℕ → Series ι) (n l : ℕ) (hn : n ≤ l) :
    coeff n (collect f) = coeff n (∑ i ∈ range (l+1), X^i * f i) := by
  rw [collect, coeff_mk, map_sum]
  simp_rw [coeff_X_pow_mul']
  refine (sum_congr rfl (fun i (hi : i ∈ range (n+1)) => ?_)).trans
    (sum_subset (range_mono (Nat.succ_le_succ hn)) ?_)
  · exact (if_pos (Nat.le_of_lt_succ (mem_range.mp hi))).symm
  · intro i _ hi
    exact if_neg (fun h => hi (mem_range.mpr (Nat.lt_succ_of_le h)))

theorem collect_mul (f : ℕ → Series ι) (v : Series ι) :
    collect f * v = collect (fun i => f i * v) := by
  ext n : 1
  rw [collect_sum _ n n le_rfl]
  simp only [← mul_assoc, ← sum_mul]
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [collect_sum f _ n (by have := mem_antidiagonal.mp ha; omega)]

theorem mul_collect (f : ℕ → Series ι) (v : Series ι) :
    v * collect f = collect (fun i => v * f i) := by
  ext n : 1
  rw [collect_sum _ n n le_rfl]
  have he (i : ℕ) : X^i * (v * f i) = v * (X^i * f i) := by
    rw [← mul_assoc, X_pow_mul, mul_assoc]
  simp only [he, ← Finset.mul_sum]
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [collect_sum f _ n (by have := mem_antidiagonal.mp ha; omega)]

def pulseSeries (i : ι) (b : ℝ) : Series ι :=
  PowerSeries.mk fun n => (factor b n : ℂ) • (letter i ^ n)

def adjSeries (i : ι) (b : ℝ) (p : List ι) (j : ι) : Series ι :=
  PowerSeries.mk fun n => (factor b n : ℂ) • nest letter (List.replicate n i ++ p) j

def slope (i : ι) (b : ℝ) : Series ι := (b:ℂ) • (X * C (letter i))

theorem step_factor (n : ℕ) (b : ℝ) : (↑(n+1 : ℕ) : ℂ) * ↑(factor b (n+1)) =
    (b:ℂ) * ↑(factor b n) := by
  have he : ((n+1:ℕ) : ℝ) * factor b (n+1) = b * factor b n := by
    rw [factor, factor, Nat.factorial_succ, Nat.cast_mul, pow_succ']
    field_simp
  exact_mod_cast he

theorem degree_pulse (i : ι) (b : ℝ) :
    degree (pulseSeries i b) = slope i b * pulseSeries i b := by
  ext n : 1
  rw [coeff_degree, slope, smul_mul_assoc, coeff_smul, mul_assoc]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_C_mul, pulseSeries, coeff_mk, coeff_mk, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, step_factor, pow_succ', mul_smul_comm, smul_smul]

theorem degree_adj (i : ι) (b : ℝ) (p : List ι) (j : ι) :
    degree (adjSeries i b p j) =
      slope i b * adjSeries i b p j - adjSeries i b p j * slope i b := by
  ext n : 1
  rw [coeff_degree, slope, smul_mul_assoc, mul_smul_comm, mul_assoc, ← mul_assoc _ X,
    ← X_mul, mul_assoc X, map_sub, coeff_smul, coeff_smul]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_C_mul, coeff_succ_X_mul, coeff_mul_C, adjSeries,
      coeff_mk, coeff_mk, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, step_factor,
      List.replicate_succ, List.cons_append, nest, bracket, smul_sub,
      mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul]

theorem unique {f g : Series ι} (i : ι) (b : ℝ) (hf : degree f = slope i b * f)
    (hg : degree g = slope i b * g) (h₀ : constantCoeff f = constantCoeff g) : f = g := by
  ext n : 1
  induction n with
  | zero => simpa only [coeff_zero_eq_constantCoeff] using h₀
  | succ n ih =>
    have h : (n+1) • coeff (n+1) f = (n+1) • coeff (n+1) g := by
      rw [← coeff_degree, ← coeff_degree, hf, hg, slope, smul_mul_assoc, smul_mul_assoc,
        mul_assoc, mul_assoc, coeff_smul, coeff_smul, coeff_succ_X_mul, coeff_succ_X_mul,
        coeff_C_mul, coeff_C_mul, ih]
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ] at h
    exact (smul_right_injective (Poly ι) (by exact_mod_cast Nat.succ_ne_zero n : ((n+1:ℕ) : ℂ) ≠ 0)) h

theorem adj_pulse (i : ι) (b : ℝ) (p : List ι) (j : ι) :
    adjSeries i b p j * pulseSeries i b = pulseSeries i b * C (nest letter p j) := by
  apply unique i b
  · rw [degree_mul, degree_pulse, degree_adj]
    noncomm_ring
  · rw [degree_mul, degree_C, degree_pulse, mul_zero, add_zero, mul_assoc]
  · simp [← coeff_zero_eq_constantCoeff_apply, adjSeries, pulseSeries, coeff_mul, factor]

end FourierSchur.DuhamelSeries

end
end

-- Free Words Endpoint
section

/-!
# Appendix G. Polynomial endpoint quotients in the word algebra

The w-polynomial E has only positive word lengths away from the constant
empty word. Thus both E and its inverse are polynomials in w. The inverse
uses a geometric sum of length L+1, with no assumption on the w-degree of
the nonconstant terms. The endpoint bounds are transferred to the signed
ratio product uniformly in its w-degree.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

open Finset PowerSeries Pulse

variable {ι R : Type*} [Ring R] {L M N : ℕ}

theorem Bounded.geometric {p : PowerSeries R} (h : Bounded N p) :
    Bounded (L*N) (geometric L p) := by
  intro i hi
  rw [FourierSchur.FreeWords.geometric, map_sum]
  refine sum_eq_zero fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  exact ((bounded_one.sub h).pow j) i (lt_of_le_of_lt (Nat.mul_le_mul_right N hj') hi)

/-- Coefficientwise word order in the auxiliary formal variable. -/
def AllOrder (m : ℕ) (p : PowerSeries (Jet ι L)) : Prop :=
  ∀ i, Order m (coeff i p)

theorem AllOrder.mul {m n : ℕ} {p q : PowerSeries (Jet ι L)}
    (hp : AllOrder m p) (hq : AllOrder n q) : AllOrder (m+n) (p*q) := by
  intro i
  rw [coeff_mul]
  exact order_sum _ _ _ (fun j _ => (hp j.1).mul (hq j.2))

theorem AllOrder.pow {p : PowerSeries (Jet ι L)} (hp : AllOrder 1 p) (n : ℕ) :
    AllOrder n (p^n) := by
  induction n with
  | zero => exact fun _ => order_any _
  | succ n ih => rw [pow_succ]; exact ih.mul hp

theorem AllOrder.nilpotent {p : PowerSeries (Jet ι L)} (hp : AllOrder 1 p) :
    p^(L+1) = 0 := by
  apply PowerSeries.ext
  intro i
  rw [map_zero]
  exact (hp.pow (L+1) i).eq_zero

/-- An endpoint and its polynomial inverse. -/
def endpointUnit (p : PowerSeries (Jet ι L)) (hp : AllOrder 1 (1-p)) :
    (PowerSeries (Jet ι L))ˣ where
  val := p
  inv := geometric L p
  val_inv := (geometric_inverse _ hp.nilpotent).2
  inv_val := (geometric_inverse _ hp.nilpotent).1

def ratioUnit (a b : PowerSeries (Jet ι L)) (ha : AllOrder 1 (1-a)) (hb : AllOrder 1 (1-b)) :
    (PowerSeries (Jet ι L))ˣ :=
  endpointUnit a ha * (endpointUnit b hb)⁻¹

def constantUnit (q : (PowerSeries R)ˣ) : Rˣ := Units.map constantCoeff.toMonoidHom q

theorem inverse_constantUnit (q : (PowerSeries R)ˣ) :
    invOfUnit (q : PowerSeries R) (constantUnit q) = ↑q⁻¹ := by
  exact left_inv_eq_right_inv (invOfUnit_mul _ _ rfl) (Units.mul_inv q)

theorem bounded_ratio {a b : PowerSeries (Jet ι L)}
    (ha : AllOrder 1 (1-a)) (hb : AllOrder 1 (1-b)) (h₁ : Bounded N a) (h₀ : Bounded N b) :
    let q := ratioUnit a b ha hb
    Bounded (N+L*N) (q : PowerSeries (Jet ι L)) ∧
      Bounded (N+L*N) (invOfUnit (q : PowerSeries (Jet ι L)) (constantUnit q)) := by
  intro q
  rw [inverse_constantUnit]
  refine ⟨h₁.mul h₀.geometric, ?_⟩
  unfold q ratioUnit
  rw [mul_inv_rev, inv_inv]
  exact h₀.mul h₁.geometric

/-- The double coefficient sum in the auxiliary variable (radius r) and
word length (radius ρ). -/
def auxBudget (N : ℕ) (ρ r : ℝ) (p : PowerSeries (Jet ι L)) : ℝ :=
  ∑ i ∈ range (N+1), r^i * jetMass ρ (coeff i p)

theorem endpoint_extrapolate {ρ r : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hr : 0 < r)
    {z : ℂ} (hz : ‖z‖ ≤ r) {a b : PowerSeries (Jet ι L)}
    (ha : AllOrder 1 (1-a)) (hb : AllOrder 1 (1-b)) (h₁ : Bounded N a) (h₀ : Bounded N b)
    (hA : auxBudget N ρ r (1-a) ≤ 1/2) (hB : auxBudget N ρ r (1-b) ≤ 1/2) :
    let q := ratioUnit a b ha hb
    let D := N+L*N
    let u := constantUnit q
    jetMass ρ (ordered (fun j => eval D (z * node L (j+1))
      (if (j+1)%2 = 0 then invOfUnit (q : PowerSeries (Jet ι L)) u else ↑q))
        (2*L-1) - (u : Jet ι L)) ≤
      (‖z‖ / r)^L * (3^(2*L-1)+3) := by
  let _ := jetNormedRing ι L hρ
  let _ := jetNormOne ι L hρ
  let _ := jetNormedAlgebra ι L hρ
  intro q D u
  obtain ⟨hq, hi⟩ := bounded_ratio ha hb h₁ h₀
  rw [← eval_extrapolate hq hi]
  have hn : N ≤ (2*L-1)*D := by
    have hl : 1 ≤ 2*L-1 := by omega
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left D hl)
  have hA' : budget ((2*L-1)*D) r (1-a) ≤ 1/2 := by
    rw [(bounded_one.sub h₁).budget_eq hn]
    exact hA
  have hB' : budget ((2*L-1)*D) r (1-b) ≤ 1/2 := by
    rw [(bounded_one.sub h₀).budget_eq hn]
    exact hB
  exact ratio_tail hL hr hz a b (geometric L a) (geometric L b)
    (geometric_inverse a ha.nilpotent).2 (geometric_inverse b hb.nilpotent).2
    (geometric_inverse b hb.nilpotent).1 hA' hB' u rfl

/-- A simultaneous bound on the evaluated quotient and inverse throughout
the closed disk. -/
theorem endpoint_values {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    {z : ℂ} (hz : ‖z‖ ≤ r) {a b : PowerSeries (Jet ι L)}
    (ha : AllOrder 1 (1-a)) (hb : AllOrder 1 (1-b)) (h₁ : Bounded N a) (h₀ : Bounded N b)
    (hA : auxBudget N ρ r (1-a) ≤ 1/2) (hB : auxBudget N ρ r (1-b) ≤ 1/2) :
    let q := ratioUnit a b ha hb
    let D := N+L*N
    let Q := eval D z (q : PowerSeries (Jet ι L))
    let Q' := eval D z (invOfUnit (q : PowerSeries (Jet ι L)) (constantUnit q))
    Q' * Q = 1 ∧ Q * Q' = 1 ∧ jetMass ρ Q ≤ 3 ∧ jetMass ρ Q' ≤ 3 := by
  let _ := jetNormedRing ι L hρ
  let _ := jetNormOne ι L hρ
  let _ := jetNormedAlgebra ι L hρ
  intro q D Q Q'
  obtain ⟨hq, hi⟩ := bounded_ratio ha hb h₁ h₀
  have hn : N ≤ D := Nat.le_add_right _ _
  have hA' : budget D r (1-a) ≤ 1/2 := by
    rw [(bounded_one.sub h₁).budget_eq hn]
    exact hA
  have hB' : budget D r (1-b) ≤ 1/2 := by
    rw [(bounded_one.sub h₀).budget_eq hn]
    exact hB
  refine ⟨eval_inverse hi hq (invOfUnit_mul _ _ rfl) z,
    eval_inverse hq hi (mul_invOfUnit _ _ rfl) z, ?_, ?_⟩
  · exact (eval_norm hz (a*geometric L b) (N := D)).trans
      (budget_ratio hr.le (geometric_inverse b hb.nilpotent).2 hA' hB')
  · unfold Q'
    rw [inverse_constantUnit]
    unfold q ratioUnit
    rw [mul_inv_rev, inv_inv]
    exact (eval_norm hz (b*geometric L a) (N := D)).trans
      (budget_ratio hr.le (geometric_inverse a ha.nilpotent).2 hB' hA')

end FourierSchur.FreeWords

end
end

-- Query Coefficients Deriv
section

/-! # Lemma 6.1. Uniform derivative control by the real Riccati equation

Both the finite-pole logistic functions and the inverse affine factor
satisfy f' = A f + B f². Differentiating powers bounds every derivative
without complexifying the schedule.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QueryCoefficients
open Set
variable {N j m : ℕ} {u δ t : ℝ} {p : Profile}
abbrev segment := Icc (-1:ℝ) 1

theorem affine_lower (hd : |δ| ≤ 1/2) (ht : t ∈ segment) : 1/2 ≤ 1 + δ*t := by
  have h : |δ*t| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ht)).trans hd
  linarith [(abs_le.mp h).1]

theorem logistic_range (u : ℝ) : 0 ≤ logistic u ∧ logistic u ≤ 1 :=
  ⟨inv_nonneg.mpr (by positivity),inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))⟩

theorem logistic_deriv (u δ t : ℝ) :
    HasDerivAt (fun x => logistic (u+δ*x))
      (δ*logistic (u+δ*t)-δ*logistic (u+δ*t)^2) t := by
  have h : HasDerivAt (fun x => u+δ*x) δ t := by
    simpa using ((hasDerivAt_id' t).const_mul δ).const_add u
  have e := ((h.neg.exp).const_add 1).inv (by simp; positivity)
  convert! e using 1
  simp only [logistic,Pi.neg_apply]
  field_simp
  ring

theorem base_smooth (hp : Valid p) (N : ℕ) : ContDiffOn ℝ N (base p) segment := by
  cases p with
  | constant => exact contDiffOn_const
  | finite l u d =>
    have h : ContDiffOn ℝ N (fun x => logistic (u+d*x)) segment := by
      unfold logistic
      apply ContDiffOn.inv (by fun_prop)
      intro x hx
      positivity
    cases l
    · exact h.neg
    · exact contDiffOn_const.sub h
  | infinite x φ d =>
    apply ContDiffOn.inv (f:=fun y => 1+d*y) (by fun_prop)
    intro y hy
    exact (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (affine_lower hp hy)).ne'

theorem base_norm (hp : Valid p) (ht : t ∈ segment) : ‖base p t‖ ≤ 2 := by
  rw [Real.norm_eq_abs]
  cases p with
  | constant => norm_num [base]
  | finite l u d =>
    obtain ⟨h₁,h₂⟩ := logistic_range (u+d*t)
    cases l <;> simp only [base,Bool.false_eq_true,if_false,if_true,abs_le] <;>
      constructor <;> linarith
  | infinite x φ d =>
    have h : 1/2 ≤ 1+d*t := affine_lower hp ht
    rw [base,abs_of_pos (inv_pos.mpr (by linarith))]
    simpa using inv_anti₀ (by norm_num) h

theorem riccati (hp : Valid p) :
    ∃ A B : ℝ, ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧
      ∀ t ∈ segment, HasDerivAt (base p) (A*base p t + B*(base p t)^2) t := by
  cases p with
  | constant =>
    refine ⟨0,0,by simp,by simp,fun t ht => ?_⟩
    simpa [base] using! (hasDerivAt_const t (1:ℝ))
  | finite l u d =>
    have h : ‖d‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact (show |d| ≤ 1/2 from hp).trans (by norm_num)
    cases l
    · refine ⟨d,d,h,h,fun t _ => ?_⟩
      convert! (logistic_deriv u d t).neg using 1
      simp only [base,Bool.false_eq_true,if_false]
      ring
    · refine ⟨-d,d,by rw [norm_neg];exact h,h,fun t _ => ?_⟩
      convert! (logistic_deriv u d t).const_sub 1 using 1
      simp only [base,if_true]
      ring
  | infinite x φ d =>
    refine ⟨0,-d,by simp,?_,?_⟩
    · rw [norm_neg,Real.norm_eq_abs]
      exact (show |d| ≤ 1/2 from hp).trans (by norm_num)
    intro t ht
    have h : HasDerivAt (fun x => 1+d*x) d t := by
      simpa using ((hasDerivAt_id' t).const_mul d).const_add 1
    have h' : 1/2 ≤ 1+d*t := affine_lower hp ht
    convert! h.inv (by dsimp;linarith) using 1
    simp only [base,zero_mul,zero_add,inv_pow,div_eq_mul_inv]

theorem power_bound (hp : Valid p) (ht : t ∈ segment) (hj : m+j ≤ N) :
    ‖iteratedDerivWithin j (fun x => (base p x)^(m+1)) segment t‖ ≤
      2^(m+1) * (3*((N:ℝ)+1))^j := by
  induction j generalizing m with
  | zero =>
    rw [iteratedDerivWithin_zero,norm_pow,pow_zero,mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (base_norm hp ht) _
  | succ j ih =>
    obtain ⟨A,B,hA,hB,hd⟩ := riccati hp
    have hu : UniqueDiffOn ℝ segment := uniqueDiffOn_Icc (by norm_num)
    have he : EqOn (derivWithin (fun x => (base p x)^(m+1)) segment)
        (fun x => (m+1:ℝ)*(A*(base p x)^(m+1)+B*(base p x)^(m+2))) segment := by
      intro x hx
      rw [((hd x hx).fun_pow (m+1)).hasDerivWithinAt.derivWithin (hu x hx)]
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      ring
    have hA' : ContDiffWithinAt ℝ j (fun x => A*(base p x)^(m+1)) segment t :=
      contDiffWithinAt_const.mul ((base_smooth hp j t ht).pow _)
    have hB' : ContDiffWithinAt ℝ j (fun x => B*(base p x)^(m+2)) segment t :=
      contDiffWithinAt_const.mul ((base_smooth hp j t ht).pow _)
    rw [iteratedDerivWithin_succ',iteratedDerivWithin_congr he ht,
      iteratedDerivWithin_const_mul_field,iteratedDerivWithin_fun_add ht hu hA' hB',
      iteratedDerivWithin_const_mul_field,iteratedDerivWithin_const_mul_field,
      norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (m:ℝ)+1)]
    have h₁ := ih (m:=m) (by omega)
    have h₂ := ih (m:=m+1) (by omega)
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
    rw [norm_mul,norm_mul]
    have hm : (m:ℝ)+1 ≤ (N:ℝ)+1 := by exact_mod_cast (by omega : m+1 ≤ N+1)
    refine (mul_le_mul hm (add_le_add
      (mul_le_mul hA h₁ (norm_nonneg _) zero_le_one)
      (mul_le_mul hB h₂ (norm_nonneg _) zero_le_one)) (by positivity) (by positivity)).trans ?_
    exact le_of_eq (by simp only [pow_succ];ring)

theorem base_bound (hp : Valid p) (ht : t ∈ segment) (hj : j ≤ N) :
    ‖iteratedDerivWithin j (base p) segment t‖ ≤ 2*(3*((N:ℝ)+1))^j := by
  simpa using power_bound (m:=0) (N:=N) hp ht (by simpa using hj : 0+j ≤ N)

theorem real_derivative (hp : Valid p) (ht : t ∈ segment) (j : ℕ) :
    iteratedDerivWithin j (fun x => (base p x:ℂ)) segment t =
      Complex.ofReal (iteratedDerivWithin j (base p) segment t) := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    have hu : UniqueDiffOn ℝ segment := uniqueDiffOn_Icc (by norm_num)
    have hh := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hu).mp
      (base_smooth hp (j+1)) |>.2 j (Nat.lt_succ_self j) t ht
    rw [iteratedDerivWithin_succ,iteratedDerivWithin_succ]
    exact (hh.hasDerivWithinAt.ofReal_comp.congr_of_mem (fun _ hx => ih hx) ht).derivWithin (hu t ht)

end FourierSchur.QueryCoefficients

end
end

-- Query Coefficients Strip
section

/-! # Lemma 6.1. The logistic strip and factorial derivative bound -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCoefficients
open Metric
variable {z : ℂ}

def extension (z : ℂ) : ℂ := (1 + Complex.exp (-z))⁻¹

theorem denominator_le (hz : |z.im| ≤ 1) : 1 ≤ ‖1 + Complex.exp (-z)‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.add_re,Complex.one_re,Complex.exp_re,Complex.neg_im,Real.cos_neg]
  refine le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le ?_)
  apply Real.cos_nonneg_of_mem_Icc
  obtain ⟨h₁,h₂⟩ := abs_le.mp hz
  constructor <;> linarith [Real.two_le_pi]

theorem strip_bound (hz : |z.im| ≤ 1) : ‖extension z‖ ≤ 1 := by
  rw [extension,norm_inv]
  exact inv_le_one_of_one_le₀ (denominator_le hz)

theorem strip_analytic (hz : |z.im| ≤ 1) : AnalyticAt ℂ extension z := by
  have hn : 1 + Complex.exp (-z) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (denominator_le hz))
  exact (analyticAt_const.add analyticAt_id.neg.cexp').inv hn

theorem strip_real (x : ℝ) : extension x = logistic x := by
  simp [extension,logistic]

theorem extension_deriv (p : ℕ) (x : ℝ) :
    AnalyticAt ℂ (iteratedDeriv p extension) (x:ℂ) ∧
    iteratedDeriv p logistic x = (iteratedDeriv p extension (x:ℂ)).re := by
  induction p generalizing x with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact ⟨strip_analytic (by simp),by simp [strip_real]⟩
  | succ p ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ,
      show iteratedDeriv p logistic = fun y : ℝ => (iteratedDeriv p extension y).re from
        funext fun y => (ih y).2]
    exact ⟨(ih x).1.deriv,(ih x).1.differentiableAt.hasDerivAt.real_of_complex.deriv⟩

theorem logistic_factorial (p : ℕ) (x : ℝ) :
    ‖iteratedDeriv p logistic x‖ ≤ p.factorial := by
  have h {z : ℂ} (hz : z ∈ closedBall (x:ℂ) 1) : |z.im| ≤ 1 := by
    have hh := (Complex.abs_im_le_norm (z-x)).trans (mem_closedBall_iff_norm.mp hz)
    simpa using hh
  have hs : DiffContOnCl ℂ extension (ball (x:ℂ) 1) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    exact (strip_analytic (h (closure_ball_subset_closedBall hz))).differentiableAt.differentiableWithinAt
  rw [(extension_deriv p x).2,Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le p
    zero_lt_one hs (fun _ hz => strip_bound (h (sphere_subset_closedBall hz)))

end FourierSchur.QueryCoefficients

end
end

-- Query Segments Bounds
section

/-! # One subdivision size for the two charts and all endpoint frames -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegments
open Set QueryCoefficients

def cutoff (T : ℝ) := Real.exp (-T)
def edge (T : ℝ) := Real.log (Real.exp T - 1)
def stretch (T : ℝ) (n : ℕ) := Real.exp (T/n) - 1

variable {T δ : ℝ} {n : ℕ}

structure Mesh (T δ : ℝ) (n : ℕ) : Prop where
  long : 1 ≤ T
  pos : 0 < δ
  short : δ ≤ 1/2
  nonzero : 0 < n
  count : 2*T ≤ n*δ

theorem Mesh.cut (h : Mesh T δ n) : cutoff T ∈ Ioc (0 : ℝ) (1/2) := by
  have he := Real.add_one_le_exp T
  refine ⟨Real.exp_pos _, ?_⟩
  rw [cutoff,Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [h.long])

theorem Mesh.edge_bounds (h : Mesh T δ n) : edge T ∈ Icc (0:ℝ) T := by
  have he : 1 ≤ Real.exp T - 1 := by linarith [Real.add_one_le_exp T,h.long]
  refine ⟨Real.log_nonneg he,?_⟩
  rw [edge,Real.log_le_iff_le_exp (by linarith)]
  linarith

theorem edge_left (h : Mesh T δ n) : logistic (-edge T) = cutoff T := by
  have he : 0 < Real.exp T - 1 := by linarith [Real.add_one_le_exp T,h.long]
  rw [logistic,neg_neg,edge,Real.exp_log he,cutoff,Real.exp_neg]
  ring_nf

theorem edge_right (h : Mesh T δ n) : logistic (edge T) = 1-cutoff T := by
  have he : 0 < Real.exp T - 1 := by linarith [Real.add_one_le_exp T,h.long]
  rw [logistic,Real.exp_neg,edge,Real.exp_log he,cutoff,Real.exp_neg]
  have hp := Real.exp_pos T
  field_simp
  ring

theorem Mesh.log_cut (h : Mesh T δ n) : |Real.log (cutoff T) / n| ≤ δ := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast h.nonzero
  rw [cutoff,Real.log_exp,abs_div,abs_neg,abs_of_nonneg (by linarith [h.long] : 0 ≤ T),
    abs_of_pos hp,div_le_iff₀ hp]
  linarith [h.long,h.count]

theorem Mesh.step (h : Mesh T δ n) : |2*edge T / n| ≤ δ := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast h.nonzero
  have hx := h.edge_bounds.1
  rw [abs_of_nonneg (by positivity),div_le_iff₀ hp]
  linarith [h.edge_bounds.2,h.count]

theorem Mesh.stretch_bounds (h : Mesh T δ n) : stretch T n ∈ Icc (0:ℝ) δ := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast h.nonzero
  have h0 : 0 < T / n := div_pos (by linarith [h.long]) hp
  have hs : T/n ≤ δ/2 := (div_le_iff₀ hp).mpr (by linarith [h.count])
  have h1 : 0 < 1-δ/2 := by linarith [h.short]
  have h2 := Real.add_one_le_exp (-(T/n))
  rw [Real.exp_neg] at h2
  have h3 : Real.exp (T/n) ≤ (1-δ/2)⁻¹ := (le_inv_comm₀ (Real.exp_pos _) h1).mpr (by linarith)
  refine ⟨sub_nonneg.mpr (Real.one_le_exp h0.le),?_⟩
  rw [stretch,sub_le_iff_le_add]
  apply h3.trans
  rw [inv_eq_one_div,div_le_iff₀ h1]
  nlinarith [h.short,h.pos,mul_nonneg h.pos.le (sub_nonneg.mpr h.short)]

theorem stretch_end (h : Mesh T δ n) :
    cutoff T * (1+stretch T n)^(2*n) = (cutoff T)⁻¹ := by
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast ne_of_gt h.nonzero
  rw [stretch,show 1 + (Real.exp (T/n)-1) = Real.exp (T/n) by ring,
    cutoff,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_neg]
  congr 1
  push_cast
  field_simp
  ring

end FourierSchur.QuerySegments

end
end

-- Recursion Node Tensor Ledger
section

/-! List form of the entire local bill. Each tensor entry supplies
one slot per complete segment and one for the remainder. A zero
remainder has an overhead reserve but no child calls. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.RecursionNode
open Recursion

variable {m W s a : ℕ} {B X : ℝ}

def rowsFor (s a : ℕ) := (segmentList s (a^2)).map (fun l => (a,l))

def tensorRows (s : ℕ) (tensors : List ℕ) := tensors.flatMap (rowsFor s)

def reserve (B p : ℝ) (g : ℕ → ℕ → ℝ) (z : ℕ × ℕ) :=
  invoice g (fourierList z.2) + B*(z.1:ℝ)^(2+p)

theorem row_bill (s a : ℕ) (B p : ℝ) (g : ℕ → ℕ → ℝ) :
    ((rowsFor s a).map (reserve B p g)).sum =
      invoice g (tensorCalls s a) + residueCost p s a * B := by
  rw [rowsFor,List.map_map,tensorCalls,invoice_flat,residueCost]
  change ((segmentList s (a^2)).map
    (fun l => invoice g (fourierList l) + B*(a:ℝ)^(2+p))).sum = _
  rw [List.sum_map_add,List.map_const',List.sum_replicate,nsmul_eq_mul]
  ring

theorem rows_bill (s : ℕ) (tensors : List ℕ) (B p : ℝ) (g : ℕ → ℕ → ℝ) :
    ((tensorRows s tensors).map (reserve B p g)).sum =
      invoice g (tensors.flatMap (tensorCalls s)) +
      (tensors.map (residueCost p s)).sum * B := by
  induction tensors with
  | nil => simp [invoice,tensorRows]
  | cons a as ih =>
    have hs : tensorRows s (a :: as) = rowsFor s a ++ tensorRows s as := rfl
    rw [hs,List.map_append,List.sum_append,row_bill,ih,List.flatMap_cons,
      show ∀ u v, invoice g (u ++ v) = invoice g u + invoice g v from
        fun u v => by simp [invoice], List.map_cons,List.sum_cons]
    ring

theorem node_bill (D : Node m W B) (p X : ℝ) (g : ℕ → ℕ → ℝ)
    {calls tensors : List ℕ} (hc : List.ofFn D.d = calls) (ht : List.ofFn D.a = tensors) :
    m*B + invoice g (calls.map (fun c => (c,min W c))) +
      ((tensorRows (segmentSize (radius m W) X) tensors).map (reserve B p g)).sum =
      D.work p X + D.children X g := by
  rw [rows_bill,work_equation D p X ht,← child_equation D X g hc ht,
    childList,show ∀ u v, invoice g (u ++ v) = invoice g u + invoice g v from
      fun u v => by simp [invoice]]
  ring

theorem row_mem {tensors : List ℕ} {z : ℕ × ℕ} (hz : z ∈ tensorRows s tensors) :
    z.1 ∈ tensors ∧ z.2 ∈ segmentList s (z.1^2) := by
  obtain ⟨i,hi,hu⟩ := List.mem_flatMap.mp hz
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hu
  exact ⟨hi,hl⟩

theorem row_slot {tensors : List ℕ} {z : ℕ × ℕ} (hz : z ∈ tensorRows s tensors)
    (h : 2 ≤ z.2) (calls : List ℕ) (W : ℕ) :
    (z.2,z.2) ∈ childList W s calls tensors := by
  obtain ⟨hi,hl⟩ := row_mem hz
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨_,hi,List.mem_flatMap.mpr ⟨_,hl,?_⟩⟩
  rw [fourierList,if_neg (by omega),List.mem_replicate]
  exact ⟨by decide,rfl⟩

theorem row_dims (D : Node m W B) (X : ℝ) {tensors : List ℕ}
    (ht : List.ofFn D.a = tensors) {z : ℕ × ℕ}
    (hz : z ∈ tensorRows (segmentSize (radius m W) X) tensors) :
    z.2 ≤ segmentSize (radius m W) X ∧ z.2 ≤ z.1^2 ∧
      (z.1:ℝ) ≤ radius m W * B := by
  obtain ⟨hi,hl⟩ := row_mem hz
  obtain ⟨hs,ha⟩ := segment_fit (size_pos _ _) hl
  rw [← ht,List.mem_ofFn] at hi
  obtain ⟨i,he⟩ := hi
  exact ⟨hs,ha,he ▸ D.bound i⟩

end FourierSchur.RecursionNode

end
end

-- Refinement Pad Row
section

/-! # Theorem 3.1. Addresses in the first row of a row-major record

Every column of the diagram meets the top row. Those cells occupy the
initial interval of the address array, in unbroken column order. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RefinementPad
open Tableaux SchurCode
variable {k : ℕ}

theorem rowMajor_top (s : Shape k) (i : Fin k) (hi : i.val < width s) :
    (row (rowMajor s i)).val = 0 ∧ col (rowMajor s i) = i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    obtain ⟨x,hx,hc⟩ := Finset.lt_sup_iff.mp (show i.val < s.val.sup
      (fun c => c.2.val+1) from hi)
    let r : Fin k := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
    have hmem : (r,i) ∈ s.val := s.property.2
      (show (r,i) ≤ x from ⟨Nat.zero_le _,Nat.le_of_lt_succ hc⟩) hx
    obtain ⟨j,hj⟩ := (rowMajor s).surjective ⟨(r,i),hmem⟩
    rcases lt_trichotomy j i with h | rfl | h
    · have hcol := (ih j h ((Fin.lt_def.mp h).trans hi)).2
      rw [hj] at hcol
      exact (h.ne hcol.symm).elim
    · rw [hj]
      exact ⟨rfl,rfl⟩
    · have ho : toLex (rowMajor s i).val < toLex (rowMajor s j).val :=
        rowMajor_order s h
      rw [hj] at ho
      rcases Prod.Lex.toLex_lt_toLex.mp ho with h' | ⟨hr,hc'⟩
      · exact (Nat.not_lt_zero _ h').elim
      · change row (rowMajor s i) = r at hr
        change col (rowMajor s i) < i at hc'
        obtain ⟨hp,hq⟩ := ih _ hc' ((Fin.lt_def.mp hc').trans hi)
        exact (hc'.ne ((rowMajor s).injective
          (Subtype.ext (Prod.ext ((Fin.ext hp).trans hr.symm) hq)))).elim

theorem rowMajor_first (s : Shape k) (i : Fin k) :
    (row (SchurCode.rowMajor s i)).val = 0 ↔ i.val < width s := by
  refine ⟨fun h => ?_,fun hi => (rowMajor_top s i hi).1⟩
  let j := col (rowMajor s i)
  have hj : j.val < width s := Finset.le_sup (f:=fun c : Fin k × Fin k => c.2.val+1)
    (rowMajor s i).property
  obtain ⟨hr,hc⟩ := rowMajor_top s j hj
  have he : j = i := (rowMajor s).injective
    (Subtype.ext (Prod.ext (Fin.ext (hr.trans h.symm)) hc))
  exact (congrArg Fin.val he).symm.trans_lt hj

theorem rowMajor_first_col (s : Shape k) (i : Fin k) (hi : i.val < width s) :
    (col (SchurCode.rowMajor s i)).val = i.val := by
  exact congrArg Fin.val (rowMajor_top s i hi).2

end FourierSchur.RefinementPad

end
end

-- Grid Cutoff Join
section

/-! # Appendix G. Joining the Taylor extension at zero -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridCutoff
open Set Filter
open scoped Topology
variable {E : Type}
variable {f h : ℝ → E} {n p L : ℕ} {P t : ℝ}

def patch (h f : ℝ → E) (t : ℝ) : E := if t < 0 then h t else f t

theorem patch_left (he : h 0 = f 0) (ht : t ≤ 0) : patch h f t = h t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [patch,he]
  exact if_pos ht

theorem patch_right (h f : ℝ → E) (ht : 0 ≤ t) : patch h f t = f t :=
  if_neg ht.not_gt

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem patch_continuous (hh : Continuous h) (hf : ContinuousOn f (Icc 0 1))
    (he : h 0 = f 0) : ContinuousOn (patch h f) (Icc (-1) 1) := by
  rw [← Icc_union_Icc_eq_Icc (by norm_num : (-1:ℝ) ≤ 0) (by norm_num : (0:ℝ) ≤ 1)]
  apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
  · exact hh.continuousOn.congr (fun _ hx => patch_left he hx.2)
  · exact hf.congr (fun _ hx => patch_right h f hx.1)

theorem patch_deriv (hh : Differentiable ℝ h) (hf : DifferentiableOn ℝ f (Icc 0 1))
    (he : h 0 = f 0) (hd : deriv h 0 = derivWithin f (Icc 0 1) 0) (ht : t ∈ Icc (-1) 1) :
    HasDerivWithinAt (patch h f) (patch (deriv h) (derivWithin f (Icc 0 1)) t) (Icc (-1) 1) t := by
  rcases lt_trichotomy t 0 with hn|rfl|hp
  · rw [patch_left hd hn.le]
    apply HasDerivAt.hasDerivWithinAt
    apply (hh t).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hn] with x hx
    exact patch_left he (le_of_lt hx)
  · rw [patch_right _ _ le_rfl,← Icc_union_Icc_eq_Icc
      (show (-1:ℝ) ≤ 0 by norm_num) (show (0:ℝ) ≤ 1 by norm_num)]
    apply HasDerivWithinAt.union
    · rw [← hd]
      exact (hh 0).hasDerivAt.hasDerivWithinAt.congr_of_mem
        (fun _ hx => patch_left he hx.2) (by constructor <;> norm_num)
    · exact (hf 0 (by constructor <;> norm_num)).hasDerivWithinAt.congr_of_mem
        (fun _ hx => patch_right h f hx.1) (by constructor <;> norm_num)
  · rw [patch_right _ _ hp.le]
    have hs : t ∈ Icc (0:ℝ) 1 := ⟨hp.le,ht.2⟩
    apply ((hf t hs).hasDerivWithinAt.congr_of_mem
      (f₁:=patch h f) (fun _ hx => patch_right h f hx.1) hs).mono_of_mem_nhdsWithin
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hp),self_mem_nhdsWithin] with x hx hx'
    exact ⟨le_of_lt hx,hx'.2⟩

theorem patch_iter (hh : ContDiff ℝ n h) (hf : ContDiffOn ℝ n f (Icc 0 1))
    (he : ∀ j ≤ n, iteratedDeriv j h 0 = iteratedDerivWithin j f (Icc 0 1) 0) (hp : p ≤ n) :
    EqOn (iteratedDerivWithin p (patch h f) (Icc (-1) 1))
      (patch (iteratedDeriv p h) (iteratedDerivWithin p f (Icc 0 1))) (Icc (-1) 1) := by
  induction p with
  | zero => simp; exact fun _ _ => rfl
  | succ p ih =>
    have hh' := (contDiff_nat_iff_iteratedDeriv.mp hh).2 p hp
    have hf' := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv
      (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1))).mp hf |>.2 p hp
    have h' := he (p+1) hp
    rw [iteratedDeriv_succ,iteratedDerivWithin_succ] at h'
    rw [iteratedDerivWithin_succ,iteratedDeriv_succ,iteratedDerivWithin_succ]
    intro x hx
    exact ((patch_deriv hh' hf' (he p (by omega)) h' hx).congr_of_mem
      (ih (by omega)) hx).derivWithin (uniqueDiffOn_Icc (by norm_num) x hx)

theorem patch_smooth (hh : ContDiff ℝ n h) (hf : ContDiffOn ℝ n f (Icc 0 1))
    (he : ∀ j ≤ n, iteratedDeriv j h 0 = iteratedDerivWithin j f (Icc 0 1) 0) :
    ContDiffOn ℝ n (patch h f) (Icc (-1) 1) := by
  have hh' := contDiff_nat_iff_iteratedDeriv.mp hh
  have hf' := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv
    (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1))).mp hf
  apply (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv
    (uniqueDiffOn_Icc (by norm_num))).mpr
  constructor
  · intro j hj
    exact (patch_continuous (hh'.1 j hj) (hf'.1 j hj) (he j hj)).congr
      (patch_iter hh hf he hj)
  · intro j hj x hx
    have h' := he (j+1) hj
    rw [iteratedDeriv_succ,iteratedDerivWithin_succ] at h'
    exact ((patch_deriv (hh'.2 j hj) (hf'.2 j hj) (he j hj.le) h' hx).congr_of_mem
      (patch_iter hh hf he hj.le) hx).differentiableWithinAt

def extend (L : ℕ) (P : ℝ) (f : ℝ → E) := patch (tail L P f) f

theorem extend_eq (L : ℕ) (P : ℝ) (f : ℝ → E) (ht : 0 ≤ t) :
    extend L P f t = f t := patch_right _ _ ht

theorem extend_smooth (hP : 0 < P) (hf : ContDiffOn ℝ (4*L:ℕ) f (Icc 0 1)) :
    ContDiffOn ℝ (4*L:ℕ) (extend L P f) (Icc (-1) 1) :=
  patch_smooth (tail_smooth le_rfl P f) hf (fun _ hj => tail_origin hj hP f)

end FourierSchur.GridCutoff

end
end

-- Grid Primitive Commute
section

/-! # Time derivatives commute with all coefficients of the primitive -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridPrimitive
variable {f : ℝ → ℂ} {p : ℕ}

theorem J_commute (ν : ℝ) (m : ℤ) (j : ℕ) (hf : ContDiff ℝ 1 f)
    (hz : ∀ t ≤ -1, f t = 0) :
    deriv (J ν m j f) = J ν m j (deriv f) := by
  induction j with
  | zero => exact base_commute _ hf (hz (-1) le_rfl)
  | succ j ih =>
    have h₁ : ContDiff ℝ (1 : ℕ) f := by simpa using hf
    have hs : ContDiff ℝ 1 ((if j = 0 then f else 0) - deriv (J ν m j f)) := by
      simpa using source_smooth ν m j h₁
    have hd : Differentiable ℝ (deriv (J ν m j f)) := by
      have hc : ContDiff ℝ 1 (deriv (J ν m j f)) := by
        simpa using diff_deriv (J_smooth ν m j h₁)
      exact hc.differentiable one_ne_zero
    have hu : Differentiable ℝ (if j = 0 then f else 0) := by
      split
      · exact hf.differentiable one_ne_zero
      exact differentiable_const _
    have he : deriv ((if j = 0 then f else 0) - deriv (J ν m j f)) =
        ((if j = 0 then deriv f else 0) - deriv (J ν m j (deriv f))) := by
      funext t
      rw [deriv_sub (hu t) (hd t),Pi.sub_apply,ih]
      split <;> simp
    simp only [J]
    unfold scaled
    rw [deriv_const_mul_field',base_commute _ hs (source_zero ν m j hz _ le_rfl),he]

theorem J_iterated (ν : ℝ) (m : ℤ) (j : ℕ) (hf : ContDiff ℝ p f)
    (hz : ∀ t ≤ -1, f t = 0) :
    iteratedDeriv p (J ν m j f) = J ν m j (iteratedDeriv p f) := by
  induction p generalizing f with
  | zero => simp
  | succ p ih =>
    have h₁ : ContDiff ℝ 1 f := by
      simpa using diff_le hf (show 1 ≤ p+1 by omega)
    rw [iteratedDeriv_succ',J_commute ν m j h₁ hz,iteratedDeriv_succ']
    exact ih (diff_deriv hf) (flat_deriv hz)

end FourierSchur.GridPrimitive

end
end

-- Grid Primitive Profile
section

/-! # Cost of the primitive on Fourier profiles in Lemma G.3 -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.GridPrimitive

theorem factorial_shift {N p k q : ℕ} (hq : q ≤ p+k) (hp : p+k ≤ N) :
    (q.factorial : ℝ) ≤ p.factorial * (N:ℝ)^k := by
  have h : q.factorial ≤ p.factorial * N^k := by
    apply (Nat.factorial_le hq).trans
    rw [← Nat.factorial_mul_ascFactorial]
    exact Nat.mul_le_mul_left _ ((Nat.ascFactorial_le_pow_add p k).trans
      (Nat.pow_le_pow_left hp _))
  exact_mod_cast h

end FourierSchur.GridPrimitive

namespace FourierSchur.GridSymbol
open GridPrimitive

theorem Profile.J {N : ℕ} {B C ν : ℝ} {f : ℝ → ℂ} (hf : Profile N B True C f)
    (hB : 1 ≤ B) (hν : 0 ≤ ν) (m : ℤ) (j : ℕ) (hj : 2*j ≤ N) :
    Profile (N-2*j) B True (12^(j+1)*C*((N:ℝ)*B)^(2*j)) (GridPrimitive.J ν m j f) := by
  have hC := hf.nonneg
  have hB₀ : 0 ≤ B := le_trans zero_le_one hB
  refine ⟨diff_le (J_smooth ν m j hf.smooth) (by omega),fun _ => J_zero ν m j (hf.zero trivial),
    by positivity,?_⟩
  intro p hp t ht
  have htN : p+2*j ≤ N := by omega
  let M := C * (p.factorial * (N:ℝ)^(2*j)) * B^(p+2*j)
  have hM : ∀ q ≤ p+2*j, ∀ u ≤ 1, ‖iteratedDeriv q f u‖ ≤ M := by
    intro q hq u hu
    refine (hf.bound q (hq.trans htN) u hu).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (factorial_shift hq htN) hC)
      (pow_le_pow_right₀ hB hq) (by positivity) (by positivity)
  refine (J_norm hν m j (diff_le hf.smooth htN) (hf.zero trivial) hM t ht).trans_eq ?_
  unfold M
  rw [mul_pow,pow_add]
  ring

end FourierSchur.GridSymbol

end
end

-- Grid Direction
section

/-!
# Directional differentiation under a grid step

For a mode m times the jth grid power, a directional derivative costs
one derivative of its profile and increases the grid power by at least k.
The mode and the noncommutative factor are unchanged.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSymbol

open GridPrimitive FreeWords

variable {B C D ν : ℝ} {N L n j k : ℕ} {m : ℤ} {f g : ℝ → ℂ}

theorem phase_norm (m : ℤ) (θ : ℝ) : ‖phase m θ‖ = 1 := by
  rw [phase,Complex.norm_exp]
  simp

theorem Profile.raise (hf : Profile N B True C f) (hB : 0 ≤ B) (h : C ≤ D) :
    Profile N B True D f := by
  refine ⟨hf.smooth,hf.zero,hf.nonneg.trans h,?_⟩
  intro p hp t ht
  exact (hf.bound p hp t ht).trans (by gcongr)

theorem Profile.add (hf : Profile N B True C f) (hg : Profile N B True D g) :
    Profile N B True (C+D) (f+g) := by
  refine ⟨hf.smooth.add hg.smooth, ?_, add_nonneg hf.nonneg hg.nonneg, ?_⟩
  · intro h t ht
    rw [Pi.add_apply,hf.zero h _ ht,hg.zero h _ ht, add_zero]
  intro p hp t ht
  rw [iteratedDeriv_add (diff_le hf.smooth hp).contDiffAt
    (diff_le hg.smooth hp).contDiffAt]
  exact (norm_add_le _ _).trans ((add_le_add (hf.bound p hp t ht) (hg.bound p hp t ht)).trans
    (le_of_eq (by ring)))

theorem Profile.differentiate (hf : Profile N B True C f) (hB : 0 ≤ B)
    (hp : n+1 ≤ N) (hN : N ≤ 4*L) :
    Profile n B True ((↑(4*L:ℕ)*B)*C) (deriv f) := by
  have hc := hf.nonneg
  refine ⟨diff_deriv (diff_le hf.smooth hp),fun h => flat_deriv (hf.zero h),by positivity,?_⟩
  intro p h t ht
  rw [← iteratedDeriv_succ']
  refine (hf.bound (p+1) (by omega) t ht).trans ?_
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
  calc
    _ ≤ C * (↑(4*L:ℕ)*↑p.factorial) * (B^p * B) := by gcongr; omega
    _ = _ := by ring

def stepD (ν : ℝ) (m : ℤ) (f : ℝ → ℂ) :=
  (fun t => (a ν : ℂ) * deriv f t) + (fun t => ((m:ℂ)*Complex.I*(b ν:ℂ)) * f t)

theorem a_nonneg (hν : 0 ≤ ν) : 0 ≤ a ν := by unfold a; positivity
theorem a_le (hν : 0 ≤ ν) : a ν ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
theorem b_nonneg (hν : 0 ≤ ν) : 0 ≤ b ν := by unfold b; positivity
theorem b_le (hν : 0 ≤ ν) : b ν ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)

theorem Profile.direction (hf : Profile N B True C f) (hB : 1 ≤ B)
    (hp : n+1 ≤ N) (hN : N ≤ 4*L) (hν : 0 ≤ ν) (hm : m.natAbs ≤ L) :
    Profile n B True (2*(↑(4*L:ℕ)*B)*C) (stepD ν m f) := by
  have hb : 0 ≤ B := le_trans zero_le_one hB
  have hc := hf.nonneg
  have hd := hf.differentiate hb hp hN
  have ht := (hd.smul (a ν : ℂ)).add ((hf.mono (by omega : n ≤ N) id).smul
    ((m:ℂ)*Complex.I*(b ν:ℂ)))
  refine ht.raise hb ?_
  rw [norm_mul,norm_mul,Complex.norm_intCast, Complex.norm_I,mul_one,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (a_nonneg hν),
    abs_of_nonneg (b_nonneg hν)]
  have h₁ := mul_le_of_le_one_left (by positivity : 0 ≤ (↑(4*L:ℕ)*B)*C) (a_le hν)
  have h₂ : |(m:ℝ)| * b ν ≤ ↑(4*L:ℕ)*B :=
    (mul_le_of_le_one_right (abs_nonneg _) (b_le hν)).trans
      ((show |(m:ℝ)| ≤ ↑(4*L:ℕ) by exact_mod_cast (by rw [← Int.natCast_natAbs]; omega : |m| ≤ (↑(4*L:ℕ) : ℤ))).trans
        (le_mul_of_one_le_right (by positivity) hB))
  exact (add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ hc)).trans (le_of_eq (by ring))

abbrev Scalar := ℝ → ℝ → ℝ → ℂ

def ray (ν : ℝ) (k : ℕ) (m : ℤ) (j : ℕ) (f : ℝ → ℂ) (t θ w s : ℝ) :=
  (w:ℂ)^j * phase m (θ+s*w^k*b ν) * f (t+s*w^k*(a ν+w))

def observe (P : Probe) (ν : ℝ) (k : ℕ) (m : ℤ) (j : ℕ) (f : ℝ → ℂ) : Scalar :=
  fun t θ w => P.read (ray ν k m j f t θ w)

theorem ray_cont (hf : Continuous f) (ν : ℝ) (k : ℕ) (m : ℤ)
    (j : ℕ) (t θ w : ℝ) : Continuous (ray ν k m j f t θ w) := by
  unfold ray phase
  fun_prop

theorem ray_derivative (hf : ContDiff ℝ 1 f) (ν : ℝ) (k : ℕ) (m : ℤ)
    (j : ℕ) (t θ w s : ℝ) :
    HasDerivAt (ray ν k m j f t θ w)
      ((ray ν k m (j+k) (stepD ν m f) t θ w +
        ray ν k m (j+k+1) (deriv f) t θ w) s) s := by
  have he := (((affine_deriv θ (w^k) (b ν) s).ofReal_comp).const_mul
    ((m:ℂ)*Complex.I)).cexp
  have hu := ((hf.differentiable one_ne_zero (t+s*w^k*(a ν+w))).hasDerivAt).scomp s
    (affine_deriv t (w^k) (a ν+w) s)
  unfold ray phase stepD
  convert (he.const_mul ((w:ℂ)^j)).mul hu using 1 <;> try rfl
  simp only [Pi.add_apply, Function.comp_apply, Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_add, pow_add,pow_one]
  ring

theorem observe_eq (P : Probe) (hf : ContDiff ℝ 1 f) (ν : ℝ) (k : ℕ) (m : ℤ) (j : ℕ) :
    observe P ν k m j f =
      P.c • observe Probe.mean ν k m j f +
        (2:ℂ) • (observe P.nextProbe ν k m (j+k) (stepD ν m f) +
          observe P.nextProbe ν k m (j+k+1) (deriv f)) := by
  funext t θ w
  have hd : Continuous (deriv f) := (diff_deriv (p := 0) (by simpa using hf)).continuous
  have hs : Continuous (stepD ν m f) := (continuous_const.mul hd).add (continuous_const.mul hf.continuous)
  have h₁ := ray_cont hs ν k m (j+k) t θ w
  have h₂ := ray_cont hd ν k m (j+k+1) t θ w
  have h := P.fundamental (ray_derivative hf ν k m j t θ w) (h₁.add h₂)
  rw [P.nextProbe.add _ _ h₁ h₂] at h
  exact h

theorem observe_mean (_hf : Continuous f) (ν : ℝ) (k : ℕ) (m : ℤ) (j : ℕ) (t θ w : ℝ) :
    observe Probe.mean ν k m j f t θ w = (w:ℂ)^j * ∫ s : ℝ in 0..1,
      phase m (θ+s*w^k*b ν) * f (t+s*w^k*(a ν+w)) := by
  unfold observe Probe.mean Probe.prim ray
  simp only [mul_assoc]
  rw [intervalIntegral.integral_const_mul]

end FourierSchur.GridSymbol

/-!
# Solving a scalar transport equation to the required order

Only the value at zero grid spacing is differentiated along the
unperturbed characteristic. At nonzero spacing the assertion controls
the actual translated values, including the initial cutoff crossing.
-/

set_option autoImplicit false

namespace FourierSchur.GridSymbol

open GridPrimitive FreeWords

variable {ι : Type*} {B C D C' D' ν r : ℝ} {N L n j k : ℕ} {m : ℤ} {f : ℝ → ℂ}
  {u : Poly ι} {F G : Scalar}

/-- Parameters shared by the scalar equations. -/
structure Params (L k : ℕ) (ν B r : ℝ) : Prop where
  large : 4 ≤ L
  pos : 0 < k
  freq : 0 ≤ ν
  base : 1 ≤ B
  radius : 0 < r
  small : 64 * (↑(4*L:ℕ)*B)^2 * r ≤ 1

theorem Params.W (h : Params L k ν B r) : 1 ≤ ↑(4*L:ℕ)*B :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast (by have := h.large; omega : 1 ≤ 4*L)) h.base

theorem Params.le_one (h : Params L k ν B r) : r ≤ 1 :=
  (le_mul_of_one_le_left h.radius.le (show 1 ≤ 64 * (↑(4*L:ℕ)*B)^2 from
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h.W))).trans h.small

def ScalarSolve (L k n : ℕ) (ν B r C D : ℝ) (u : Poly ι) (F : Scalar) : Prop :=
  ∃ H : ℝ → ℝ → ℂ → ℂ,
    Expansion (4*L) B r n True C (fun t θ w => H t θ w • u) ∧
    (∀ t, HasDerivAt (fun x => H x (ν*x) 0) (F t (ν*t) 0) t) ∧
    ∀ (t θ w : ℝ), 0 < w → w ≤ r → t + w^k * (a ν+w) ≤ 1 →
      ‖H (t+w^k*(a ν+w)) (θ+w^k*b ν) w - H t θ w -
        ((w^k*(a ν+w):ℝ):ℂ) * F t θ w‖ ≤ D*(w/r)^(2*L)

theorem ScalarSolve.weaken (h : ScalarSolve L k n ν B r C D u F)
    (hc : C ≤ C') (hd : D ≤ D') : ScalarSolve L k n ν B r C' D' u F := by
  obtain ⟨H,he,ht,hs⟩ := h
  exact ⟨H,he.weaken hc,ht, fun t θ w hw hw' h' => (hs t θ w hw hw' h').trans
    (mul_le_mul_of_nonneg_right hd (by apply Even.pow_nonneg; exact even_two_mul _))⟩

theorem ScalarSolve.add (h : ScalarSolve L k n ν B r C D u F)
    (h' : ScalarSolve L k n ν B r C' D' u G) :
    ScalarSolve L k n ν B r (C+C') (D+D') u (F+G) := by
  obtain ⟨H,he,ht,hs⟩ := h
  obtain ⟨H',he',ht',hs'⟩ := h'
  refine ⟨H+H',?_,fun t => (ht t).add (ht' t),?_⟩
  · simpa only [Pi.add_apply,add_smul,Pi.add_def] using he.add he'
  intro t θ w hw hw' h'
  simp only [Pi.add_apply]
  rw [mul_add _ (F _ _ _),show ∀ x y z s p q : ℂ, x + y - (z+s) - (p+q) =
    (x-z-p)+(y-s-q) from fun _ _ _ _ _ _ => by ring,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hs t θ w hw hw' h') (hs' t θ w hw hw' h'))

theorem ScalarSolve.smul (h : ScalarSolve L k n ν B r C D u F) (z : ℂ) :
    ScalarSolve L k n ν B r (‖z‖*C) (‖z‖*D) u (z • F) := by
  obtain ⟨H,he,ht,hs⟩ := h
  refine ⟨z • H,?_,fun t => (ht t).const_mul z,?_⟩
  · simpa only [Pi.smul_apply,smul_eq_mul,smul_smul,Pi.smul_def] using he.smul z
  intro t θ w hw hw' h'
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [mul_left_comm _ z,← mul_sub,← mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs t θ w hw hw' h') (norm_nonneg _)

theorem observe_norm (P : Probe) (hν : 0 ≤ ν)
    (hf : Profile N B True C f) (m : ℤ) (t θ w : ℝ)
    (hw : 0 ≤ w) (ht : t+w^k*(a ν+w) ≤ 1) :
    ‖observe P ν k m j f t θ w‖ ≤ C*w^j := by
  refine P.norm _ _ (ray_cont hf.smooth.continuous ν k m j t θ w) ?_
  intro s hs
  rw [ray,norm_mul,norm_mul,phase_norm,mul_one,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hw,mul_comm]
  refine mul_le_mul_of_nonneg_right (hf.norm _ (le_trans ?_ ht)) (by positivity)
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) hs.2) (add_nonneg (a_nonneg hν) hw)) _

theorem solve_high (h : Params L k ν B r) (P : Probe) (hj : 2*L ≤ j)
    (hf : Profile (4*L-2*j) B True C f) (m : ℤ) (n : ℕ) (u : Poly ι) :
    ScalarSolve L k n ν B r (48*(C*r^j)) (4*(C*r^j)) u (observe P ν k m j f) := by
  have hc := hf.nonneg
  have hr := h.radius
  refine ⟨0,?_,?_,?_⟩
  · simp only [Pi.zero_apply, zero_smul]
    exact Expansion.zero.weaken (by positivity)
  · intro t
    have hj' : 0 < j := by have := h.large; omega
    have he : observe P ν k m j f t (ν*t) 0 = 0 := by
      apply norm_le_zero_iff.mp
      refine P.norm _ _ (ray_cont hf.smooth.continuous _ _ _ _ _ _ _) ?_
      intro s _
      simp [ray,zero_pow hj'.ne']
    rw [he]; exact hasDerivAt_const t (0:ℂ)

  intro t θ w hw hw' ht
  have ha := add_nonneg (a_nonneg h.freq) hw.le
  have hstep : w^k*(a ν+w) ≤ 4 :=
    (mul_le_of_le_one_left ha (pow_le_one₀ hw.le (hw'.trans h.le_one))).trans
      (by linarith [a_le h.freq, h.le_one])
  simp only [Pi.zero_apply,sub_zero,zero_sub,norm_neg,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hw.le k),abs_of_nonneg ha]
  refine (mul_le_mul hstep (observe_norm (j := j) P h.freq hf m t θ w hw.le ht) (norm_nonneg _)
    (by norm_num)).trans ?_
  calc
    _ = 4*(C*r^j)*(w/r)^j := by rw [div_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) ((div_le_one hr).mpr hw') hj) (by positivity)

end FourierSchur.GridSymbol

end
end

-- Grid Averages
section

/-! Integrated error estimates on one- and two-dimensional finite grids. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Finset Polynomial
open scoped Real
namespace FourierSchur.GridAverages
open FourierSchur.Grid FourierSchur.GridGaussian FourierSchur.GridWindow

section General
variable {α : Type*} [MeasureSpace α] {s : Set α} {f g : α → ℂ} {w : α → ℝ}

theorem cell_average_error (hs : MeasurableSet s) (hfin : volume s ≠ ⊤)
    {v : ℝ} (hv : 0 < v) (hm : volume.real s = v^2)
    (hf : IntegrableOn f s) (hg : IntegrableOn g s)
    (hw : IntegrableOn w s) (he : ∀ x ∈ s, ‖f x - g x‖^2 ≤ w x) :
    ‖(v:ℂ)⁻¹ * (∫ x in s, f x) - (v:ℂ)⁻¹ * (∫ x in s, g x)‖^2 ≤ ∫ x in s, w x := by
  let d := fun x => ‖f x - g x‖
  let A := ∫ x in s, d x
  have hi : IntegrableOn d s := (hf.sub hg).norm
  have h₁ := hw.const_mul (v^4)
  have h₂ := hi.const_mul (2*v^2*A)
  have h₃ : IntegrableOn (fun _ => A^2) s volume := integrableOn_const hfin
  have hu : 0 ≤ ∫ x in s, (v^4 * w x - (2*v^2*A) * d x) + A^2 := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem hs] with x hx
    change 0 ≤ v^4 * w x - (2*v^2*A)*d x + A^2
    have hx' : d x ^ 2 ≤ w x := he x hx
    linarith only [sq_nonneg (v^2*d x-A), mul_le_mul_of_nonneg_left hx' (show 0 ≤ v^4 by positivity)]
  have hd : IntegrableOn (fun x => v^4*w x - (2*v^2*A)*d x) s := h₁.sub h₂
  rw [integral_add hd h₃, integral_sub h₁ h₂, integral_const_mul, integral_const_mul,
    setIntegral_const, smul_eq_mul, hm] at hu
  change 0 ≤ v^4 * (∫ x in s, w x) - 2*v^2*A*A + v^2*A^2 at hu
  rw [← mul_sub, ← integral_sub hf hg, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hv, mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans ?_
  change A^2 ≤ v^2 * _
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hv)
  linarith only [hu]

theorem sum_cells {ι : Type*} [Fintype ι] {t : ι → Set α}
    (hm : ∀ i, MeasurableSet (t i)) (hd : Pairwise (Function.onFun Disjoint t))
    (hw : Integrable w) (hp : ∀ x, 0 ≤ w x) :
    ∑ i, (∫ x in t i, w x) ≤ ∫ x, w x := by
  rw [← integral_biUnion_finset univ (s := t) (fun i _ => hm i)
    (fun _ _ _ _ h => hd h) (fun _ _ => hw.integrableOn)]
  exact setIntegral_le_integral hw (Filter.Eventually.of_forall hp)
end General

theorem line_pairwise (N m : ℕ) {h : ℝ} (hh : 0 < h) :
    Pairwise (Function.onFun Disjoint (fun j : Fin N => cell h (index m j))) := by
  intro i j hij
  apply cells_disjoint hh
  unfold index
  omega

theorem rect_pairwise (N m : ℕ) {h : ℝ} (hh : 0 < h) :
    Pairwise (Function.onFun Disjoint
      (fun ij : Fin N × Fin N => rectangle m h ij.1 ij.2)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  apply hij
  apply Prod.ext
  · by_contra he
    exact Set.disjoint_left.mp (line_pairwise N m hh he) hi.1 hj.1
  · by_contra he
    exact Set.disjoint_left.mp (line_pairwise N m hh he) hi.2 hj.2

theorem rect_measurable (m : ℕ) (h : ℝ) (j k : ℕ) :
    MeasurableSet (rectangle m h j k) :=
  measurableSet_Ioc.prod measurableSet_Ioc

theorem rect_finite (m : ℕ) (h : ℝ) (j k : ℕ) :
    volume (rectangle m h j k) ≠ ⊤ := by
  rw [rectangle, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne

theorem rect_volume (m : ℕ) {h : ℝ} (hh : 0 < h) (j k : ℕ) :
    volume.real (rectangle m h j k) = h^2 := by
  rw [rectangle, Measure.volume_eq_prod, measureReal_prod_prod, cell, cell,
    interval_volume _ hh, interval_volume _ hh, sq]

theorem rect_integrable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × ℝ → E} (hf : Continuous f) (m : ℕ) (h : ℝ) (j k : ℕ) :
    IntegrableOn f (rectangle m h j k) := by
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

theorem wave_cont (u : ℕ) : Continuous (wave u) := by
  have e : Complex.mk = fun x y : ℝ => (x : ℂ) + y * Complex.I := by
    funext x y
    apply Complex.ext <;> simp
  unfold wave Shears.occupation
  rw [e]
  fun_prop

theorem planePoly_cont (κ u : ℕ) : Continuous (planePolynomial κ u) := by
  have e : Complex.mk = fun x y : ℝ => (x : ℂ) + y * Complex.I := by
    funext x y
    apply Complex.ext <;> simp
  unfold planePolynomial
  rw [e]
  have hc : Continuous (fun x : ℂ => (gaussianPolynomial κ u).eval x) :=
    (gaussianPolynomial κ u).continuous
  fun_prop

def lineApprox (κ m : ℕ) (h : ℝ) (j : ℕ) : ℂ :=
  (√h:ℂ)⁻¹ * ∫ x in cell h (index m j), linePiece κ m h j x

def planeApprox (κ u m : ℕ) (h : ℝ) (j k : ℕ) : ℂ :=
  (h:ℂ)⁻¹ * ∫ p in rectangle m h j k, planePiece κ u m h j k p

theorem line_error (N κ m : ℕ) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    ∑ j : Fin N, ‖lineSample m h j - lineApprox κ m h j‖^2 ≤ tolerance κ ^ 2 := by
  obtain ⟨hi,hb⟩ := line_budget κ
  refine le_trans ?_ ((sum_cells (fun _ => measurableSet_Ioc) (line_pairwise N m hh) hi
    (majorant_nonneg κ gaussian (fun x => (reference_pos x).le))).trans hb)
  apply sum_le_sum
  intro j _
  have hf : Continuous gaussian := by unfold gaussian envelope; fun_prop
  have hg : Continuous (linePiece κ m h j) := by
    unfold linePiece
    by_cases H : Inside κ 0 m h j
    · simp only [if_pos H]
      exact (linePolynomial κ).continuous.comp Complex.continuous_ofReal
    · simp only [if_neg H]
      exact continuous_const
  exact cell_average_error measurableSet_Ioc measure_Ioc_lt_top.ne (Real.sqrt_pos.mpr hh)
    ((interval_volume _ hh).trans (Real.sq_sqrt hh.le).symm)
    (hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (hg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) hi.integrableOn
    (fun _ hx => line_piece_estimate κ m j hh hh' hx)

theorem plane_error (N κ u m : ℕ) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    ∑ ij : Fin N × Fin N, ‖planeSample u m h ij.1 ij.2 -
      planeApprox κ u m h ij.1 ij.2‖^2 ≤ tolerance κ ^ 2 := by
  obtain ⟨hi,hb⟩ := plane_budget κ u
  refine le_trans ?_ ((sum_cells (fun _ => rect_measurable _ _ _ _) (rect_pairwise N m hh) hi
    (majorant_nonneg κ (wave u) (fun p =>
      mul_nonneg (reference_pos p.1).le (reference_pos p.2).le))).trans hb)
  apply sum_le_sum
  intro ij _
  have hg : Continuous (planePiece κ u m h ij.1 ij.2) := by
    unfold planePiece
    by_cases H : Inside κ u m h ij.1 ∧ Inside κ u m h ij.2
    · simp only [if_pos H]
      exact planePoly_cont κ u
    · simp only [if_neg H]
      exact continuous_const
  exact cell_average_error (rect_measurable _ _ _ _) (rect_finite _ _ _ _) hh
    (rect_volume m hh ij.1 ij.2) (rect_integrable (wave_cont u) _ _ _ _)
    (rect_integrable hg _ _ _ _) hi.integrableOn
    (fun _ hx => plane_piece_estimate κ u m ij.1 ij.2 hh hh' hx)

end FourierSchur.GridAverages

end
end

-- Shear Gates Taylor
section

/-! # Dyadic Taylor coefficients

Round the scalar coefficients once and use exact Horner products. This
keeps the circuit uniform on invalid controls. On a contraction the
rounding error is bounded term by term, independently of matrix size.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.ShearGatesTaylor

open Finset NormedSpace Shears RoundedTaylor
open scoped Matrix.Norms.L2Operator

def depth (κ : ℕ) := 2*κ+1+2
def fraction (κ : ℕ) := precision κ 1
def coeff (κ j : ℕ) := round (((j.factorial:ℝ)⁻¹) * 2^fraction κ)
def factor (κ j : ℕ) := (coeff κ j:ℂ) / 2^fraction κ

variable {n : ℕ}

def series (κ j m : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ i ∈ range m, factor κ (j+i) • X^i

theorem step (κ j m : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    series κ j (m+1) X = factor κ j • (1 : Matrix (Fin n) (Fin n) ℂ) +
      X * series κ (j+1) m X := by
  unfold series
  rw [sum_range_succ', add_comm, Finset.mul_sum, pow_zero, Nat.add_zero]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, pow_succ', show j+(i+1) = j+1+i by omega]

theorem coefficient_error (κ j : ℕ) :
    ‖factor κ j - (j.factorial:ℂ)⁻¹‖ ≤ 2 * (1 * ((2:ℝ)^fraction κ)⁻¹) := by
  have ht : factor κ j - (j.factorial:ℂ)⁻¹ =
      ((dyadic (fraction κ) (j.factorial:ℝ)⁻¹ - (j.factorial:ℝ)⁻¹ : ℝ) : ℂ) := by
    unfold factor coeff dyadic
    push_cast
    rfl
  rw [ht, Complex.norm_real, Real.norm_eq_abs]
  have h := dyadic_error (fraction κ) (j.factorial:ℝ)⁻¹
  linarith [show 0 ≤ ((2:ℝ)^fraction κ)⁻¹ by positivity]

theorem approximation [NeZero n] (κ : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) (hX : ‖X‖ ≤ 1) :
    ‖series κ 0 (depth κ) X - exp X‖ ≤ ((2:ℝ)⁻¹ ^ κ)^2 := by
  have h : ‖series κ 0 (depth κ) X - taylor X (depth κ)‖ ≤ (2:ℝ)⁻¹ ^ (2*κ+1) := by
    unfold series taylor
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range (depth κ), 2 * (1 * ((2:ℝ)^fraction κ)⁻¹) := by
        refine sum_le_sum fun i _ => ?_
        rw [Nat.zero_add, ← sub_smul, norm_smul]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hX))).trans (coefficient_error κ i)
      _ ≤ _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        simpa only [depth, fraction, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
          precision_error κ 1
  have ht : ‖taylor X (depth κ) - exp X‖ ≤ (2:ℝ)⁻¹ ^ (2*κ+1) := by
    rw [norm_sub_rev]
    exact taylor_error hX (2*κ+1)
  refine ((norm_sub_le_norm_sub_add_norm_sub _ (taylor X (depth κ)) _).trans
    (add_le_add h ht)).trans ?_
  rw [pow_succ, ← pow_mul, Nat.mul_comm κ 2]
  apply le_of_eq
  ring

theorem halfwidth (κ : ℕ) : ((2:ℝ)⁻¹ ^ κ)^2 ≤ Grid.spacing (2^(2*κ)) ^ 2 := by
  rw [Grid.spacing, Real.sq_sqrt (by positivity), Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
    Nat.mul_comm κ 2, inv_pow, ← one_div]
  exact div_le_div_of_nonneg_right (by linarith [Real.two_le_pi]) (by positivity)

end FourierSchur.ShearGatesTaylor

end
end

-- Exterior Power Moment CAR
section

/-! Exterior auxiliary moments, Appendix I.1.  The Lie brackets below are
proved directly in the signed occupation basis, in pullback order. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.ExteriorPowerMoment
open Transfer Finset
variable {N : ℕ}

abbrev End (V : Type) [AddCommMonoid V] [Module ℂ V] := Module.End ℂ V

def cr (u : Fin N) : End (Test N) where
  toFun := create u
  map_add' f g := by funext I; simp [create,mul_add]; split <;> simp
  map_smul' a f := by funext I; simp [create]; split <;> ring

def an (u : Fin N) : End (Test N) where
  toFun := remove u
  map_add' f g := by funext I; simp [remove,mul_add]; split <;> simp
  map_smul' a f := by funext I; simp [remove]; split <;> ring

def E (u v : Fin N) : End (Test N) := an v * cr u

theorem cr_cr (u v : Fin N) : cr u * cr v = -(cr v * cr u) := by
  apply LinearMap.ext
  intro f
  funext I
  change create u (create v f) I = -create v (create u f) I
  by_cases hu : u ∈ I
  · simp [create,hu]
  by_cases hv : v ∈ I
  · simp [create,hv]
  rcases lt_trichotomy u v with h|h|h
  · simp [create,hu,hv,h.ne,h.ne',signAt_insert hu,signAt_insert hv,h,
      not_lt.mpr h.le,insert_comm u v]
    ring
  · subst v; simp [create]
  · simp [create,hu,hv,h.ne,h.ne',signAt_insert hu,signAt_insert hv,h,
      not_lt.mpr h.le,insert_comm u v]
    ring

theorem an_an (u v : Fin N) : an u * an v = -(an v * an u) := by
  apply LinearMap.ext
  intro f
  funext I
  change remove u (remove v f) I = -remove v (remove u f) I
  by_cases hu : u ∈ I
  case neg => simp [remove,hu]
  by_cases hv : v ∈ I
  case neg => simp [remove,hv]
  rcases lt_trichotomy u v with h|h|h
  · simp [remove,hu,hv,h.ne,h.ne',signAt_erase hu,signAt_erase hv,h,
      not_lt.mpr h.le,erase_right_comm (a:=u) (b:=v)]
    ring
  · subst v; simp [remove]
  · simp [remove,hu,hv,h.ne,h.ne',signAt_erase hu,signAt_erase hv,h,
      not_lt.mpr h.le,erase_right_comm (a:=u) (b:=v)]
    ring

theorem cr_an (u v : Fin N) :
    cr u * an v = (if u = v then 1 else 0) - an v * cr u := by
  rw [eq_sub_iff_add_eq]
  apply LinearMap.ext
  intro f
  funext I
  by_cases h : u = v
  · subst v; rw [if_pos rfl]; exact (car u u f I).trans (if_pos rfl)
  · rw [if_neg h]; exact (car v u f I).trans (if_neg (Ne.symm h))

theorem lie (u v a b : Fin N) :
    E u v * E a b - E a b * E u v =
      (if u = b then E a v else 0) - (if a = v then E u b else 0) := by
  have ab (i j k l : Fin N) : E i j * E k l =
      (if i = l then E k j else 0) - (an j * an l) * (cr i * cr k) := by
    unfold E
    rw [← mul_assoc,mul_assoc (an j),cr_an,mul_sub,sub_mul]
    simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul,mul_assoc]
  rw [ab,ab a b,an_an v b,cr_cr u a]
  apply LinearMap.ext
  intro f
  simp only [LinearMap.sub_apply,Module.End.mul_apply,LinearMap.neg_apply,map_neg,neg_neg]
  abel

end FourierSchur.ExteriorPowerMoment

end
end

-- Exterior Power Moment Perm
section

/-! Reconnecting an ordered matrix-unit word after one Lie contraction.
Every added edge uses a single transposition. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.ExteriorPowerMoment
open HaarOrder
open scoped Classical
variable {V G X : Type} [DecidableEq V]

def join (i j : V) (s : Bool) (p : Equiv.Perm V) : Equiv.Perm V :=
  if s then Equiv.swap i j * p else p * Equiv.swap i j

def changeX (x : V → X) (i j : V) (s : Bool) : V → X :=
  if s then x else Function.update x j (x i)

def changeY (y : V → X) (i j : V) (s : Bool) : V → X :=
  if s then Function.update y j (y i) else y

def accept (g : V → G) (x y : V → X) (i j : V) (s : Bool) : Prop :=
  g i = g j ∧ (if s then x i = y j else x j = y i)

def Matches (L : List V) (p : Equiv.Perm V) (g : V → G) (x y : V → X) : Prop :=
  ∀ k ∈ L, g k = g (p k) ∧ x k = y (p k)

theorem match_left (g : V → G) (x y : V → X) {p : Equiv.Perm V} {L : List V}
    {i : V} (hi : i ∉ L) (hp : p i = i) (j : V) :
    Matches (i::L) (Equiv.swap i j * p) g x y ↔
      (g i = g j ∧ x i = y j) ∧ Matches L p g x (Function.update y j (y i)) := by
  simp only [Matches,List.forall_mem_cons,Equiv.Perm.mul_apply,hp,Equiv.swap_apply_left]
  refine and_congr_right fun he => ?_
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  have hki : p k ≠ i := fun h => hi ((p.injective (h.trans hp.symm)) ▸ hk)
  by_cases h : p k = j
  · rw [h,Equiv.swap_apply_right,Function.update_self,he.1]
  · rw [Equiv.swap_apply_of_ne_of_ne hki h, Function.update_of_ne h]

theorem match_right (g : V → G) (x y : V → X) {p : Equiv.Perm V} {L : List V}
    {i j : V} (hi : i ∉ L) (hp : p i = i) (hj : j ∈ i::L) :
    Matches (i::L) (p * Equiv.swap i j) g x y ↔
      (g i = g j ∧ x j = y i) ∧ Matches L p g (Function.update x j (x i)) y := by
  rcases List.mem_cons.mp hj with he|hj
  · subst j; simp [Matches,hp,Function.update_eq_self]
  simp only [Matches,List.forall_mem_cons,Equiv.Perm.mul_apply,Equiv.swap_apply_left]
  constructor
  · rintro ⟨ha,hb⟩
    have hg := hb j hj
    rw [Equiv.swap_apply_right,hp] at hg
    refine ⟨⟨hg.1.symm,hg.2⟩,fun k hk => ?_⟩
    by_cases h : k = j
    · subst k; rw [Function.update_self,hg.1]; exact ha
    · rw [Function.update_of_ne h]
      simpa only [Equiv.swap_apply_of_ne_of_ne (show k ≠ i from fun e => hi (e ▸ hk)) h] using hb k hk
  · rintro ⟨ha,hb⟩
    have hg := hb j hj
    rw [Function.update_self,← ha.1] at hg
    refine ⟨hg,fun k hk => ?_⟩
    by_cases h : k = j
    · subst k; rw [Equiv.swap_apply_right,hp]; exact ⟨ha.1.symm,ha.2⟩
    · rw [Equiv.swap_apply_of_ne_of_ne (show k ≠ i from fun e => hi (e ▸ hk)) h]
      simpa only [Function.update_of_ne h] using hb k hk

theorem match_join (g : V → G) (x y : V → X) {p : Equiv.Perm V} {L : List V}
    {i j : V} (hi : i ∉ L) (hp : p i = i) (hj : j ∈ i::L) (s : Bool) :
    Matches (i::L) (join i j s p) g x y ↔ accept g x y i j s ∧
      Matches L p g (changeX x i j s) (changeY y i j s) := by
  cases s
  · exact match_right g x y hi hp hj
  · exact match_left g x y hi hp j

theorem join_away {p : Equiv.Perm V} {i j k : V} (s : Bool)
    (h₁ : k ≠ i) (h₂ : k ≠ j) (h : p k = k) : join i j s p k = k := by
  unfold join
  split <;> simp only [Equiv.Perm.mul_apply,h,Equiv.swap_apply_of_ne_of_ne h₁ h₂]

theorem join_distance [Fintype V] (p : Equiv.Perm V) (i j : V) (s : Bool) :
    distance (join i j s p) ≤ distance p + 1 := by
  have h (q : Equiv.Perm V) : distance (q * Equiv.swap i j) ≤ distance q + 1 := by
    have hq := distance_step (q * Equiv.swap i j) i j
    rw [mul_assoc,Equiv.swap_mul_self,mul_one] at hq
    exact hq
  cases s
  · exact h p
  · change distance (Equiv.swap i j * p) ≤ _
    rw [← distance_inv (Equiv.swap i j * p),mul_inv_rev,show (Equiv.swap i j)⁻¹ = Equiv.swap i j from Equiv.symm_swap i j]
    exact (h _).trans (by rw [distance_inv])

end FourierSchur.ExteriorPowerMoment

end
end

-- Sign Post Swap
section

/-! # Lemma 5.4. Transposing a pair in the physical Fourier encoding

Each four-field record is permuted by (0 1)(2 3). This also works
on the zero padding, so the same wire permutation works for all lengths.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SignPostSwap
open Model NandCompiler GateBounds FourierCode Tableaux Transpose

variable {m n a : ℕ}

def flip (p : Pairs n) : Pairs n :=
  ⟨p.1,shape p.2.1,tableau _ p.2.2.1,tableau _ p.2.2.2⟩

def exchange : Fin 4 → Fin 4 := ![1,0,3,2]

theorem exchange_twice : Function.Involutive exchange := by
  intro i
  fin_cases i <;> rfl

def field (n : ℕ) : Fin (n*4+1) → Fin (n*4+1) :=
  Fin.cases 0 fun j =>
    let p : Fin n × Fin 4 := finProdFinEquiv.symm j
    (finProdFinEquiv (p.1, exchange p.2)).succ

theorem field_at (i : Fin n) (z : Fin 4) :
    field n (finProdFinEquiv (i,z)).succ = (finProdFinEquiv (i,exchange z)).succ := by
  simp only [field, Fin.cases_succ, Equiv.symm_apply_apply]

theorem field_twice (n : ℕ) : Function.Involutive (field n) := by
  intro j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    obtain ⟨⟨i,z⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin 4 ≃ _).surjective j
    rw [field_at, field_at, exchange_twice z]

def wire (n : ℕ) (p : Fin ((n*4+1)*bits (n+1))) : Fin ((n*4+1)*bits (n+1)) :=
  let z : Fin (n*4+1) × Fin (bits (n+1)) := finProdFinEquiv.symm p
  finProdFinEquiv (field n z.1, z.2)

theorem wire_at (i : Fin (n*4+1)) (j : Fin (bits (n+1))) :
    wire n (finProdFinEquiv (i,j)) = finProdFinEquiv (field n i,j) := by
  simp only [wire, Equiv.symm_apply_apply]

theorem wire_twice (n : ℕ) : Function.Involutive (wire n) := by
  intro x
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv :
    Fin (n*4+1) × Fin (bits (n+1)) ≃ _).surjective x
  rw [wire_at, wire_at, field_twice n i]

theorem field_flip (p : Pairs n) (j : Fin (n*4+1)) :
    fields (pairs (flip p)) j = fields (pairs p) (field n j) := by
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    obtain ⟨⟨i,z⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin 4 ≃ _).surjective j
    rw [field_at]
    by_cases h : i.val < p.1.val
    · apply Fin.ext
      rw [record (pairs (flip p)) i z h, record (pairs p) i (exchange z) h]
      fin_cases z <;> rfl
    · rw [padding (pairs (flip p)) i z (not_lt.mp h),
        padding (pairs p) i (exchange z) (not_lt.mp h)]

theorem field_bit (x : FourierCode.Frame n) (i : Fin (n*4+1)) (j : Fin (bits (n+1))) :
    pack n _ (fields x) (finProdFinEquiv (i,j)) = (fields x i).val.testBit j.val := by
  apply at_bit
  change j.val + bits (n+1)*i.val = _
  rw [Nat.mul_comm]

theorem output_flip (p : Pairs n) : (code n).output (flip p) = (code n).output p ∘ wire n := by
  change pack n _ (fields (pairs (flip p))) = pack n _ (fields (pairs p)) ∘ wire n
  funext x
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv :
    Fin (n*4+1) × Fin (bits (n+1)) ≃ _).surjective x
  rw [Function.comp_apply, wire_at]
  exact (field_bit (pairs (flip p)) i j).trans (by
    rw [field_flip]; exact (field_bit (pairs p) (field n i) j).symm)

theorem flip_twice (n : ℕ) : Function.Involutive (flip (n:=n)) := by
  intro p
  apply (code n).output.injective
  rw [output_flip,output_flip]
  funext i
  exact congrArg ((code n).output p) (wire_twice n i)

def flipPerm (n : ℕ) : Equiv.Perm (Pairs n) :=
  ⟨flip,flip,flip_twice n,flip_twice n⟩

theorem rewire (f : Wires m m) (hf : Function.Involutive f) (ha : m ≤ a) :
    ∃ c : Circuit (m+a), c.length ≤ 4*m ∧ ∀ x : Bits m,
      run c (clean m a (ket x)) = clean m a (ket (x ∘ f)) := by
  let p : Program m m 0 := .outputs f
  have hp : Function.LeftInverse p.eval p.eval := by
    intro x
    funext i
    exact congrArg x (hf i)
  let b : Wires m (m+a) := right m a ∘ Fin.castLE ha
  let u : Wires 0 (m+a) := Fin.elim0
  have hb := (right_inj m a).comp (Fin.castLE_injective ha)
  have hu : Function.Injective u := fun i => Fin.elim0 i
  obtain ⟨c,hc,ec⟩ := (Bennett.physical_library _).move p p hp (left m a) b u u (left_inj _ _)
    hb hu hu (fun i _ => separate _ _ i _) (fun _ j => Fin.elim0 j) (fun _ j => Fin.elim0 j)
      (fun _ j => Fin.elim0 j) (fun _ j => Fin.elim0 j)
  refine ⟨c,by omega,?_⟩
  intro x
  rw [clean_ket,clean_ket]
  obtain ⟨y,hy,ey,fy⟩ := ec (join x (zeros a)) (fun _ => join_right _ _ _)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  rw [hy]
  apply congrArg ket
  apply bits_ext
  · intro i
    rw [join_left]
    exact (congrFun ey i).trans (join_left x (zeros a) (f i))
  · intro i
    rw [fy _ (fun j => separate _ _ j i), join_right, join_right]

theorem swap (ha : (code n).wires ≤ a) :
    ∃ c : Circuit ((code n).wires+a), c.length ≤ 4*(code n).wires ∧ ∀ p,
      run c (clean _ a (ket ((code n).output p))) =
        clean _ a (ket ((code n).output (flip p))) := by
  obtain ⟨c,hc,ec⟩ := rewire (wire n) (wire_twice n) ha
  exact ⟨c,hc,fun p => (ec ((code n).output p)).trans (congrArg
    (fun x => clean (code n).wires a (ket x)) (output_flip p).symm)⟩

end FourierSchur.SignPostSwap

end
end
