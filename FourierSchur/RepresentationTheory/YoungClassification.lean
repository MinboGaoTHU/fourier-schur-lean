import FourierSchur.Foundations.GateBounds
import Mathlib.LinearAlgebra.Dual.Lemmas
import FourierSchur.Uniformity.ReversibleEvaluation
import FourierSchur.Discretization.GridGroverInput
import FourierSchur.QueryCircuits.QueryKeyBase
import FourierSchur.Synthesis.DenseLibrary
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Data.Nat.Log
import FourierSchur.Discretization.GridCutoffKernel
import FourierSchur.Fourier.BinaryTransform
import Mathlib.Data.Nat.Choose.Sum
import FourierSchur.Uniformity.GeneratedCircuits
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import FourierSchur.Interactions.TwoGroupLaplacian
import Mathlib.Algebra.BigOperators.Module
import FourierSchur.Interactions.PhaseLogBounds

-- Young Classification
section

/-! The dimension proof of unitarity now gives classification. No
assumption of finite dimensionality for the unknown irreducible is needed. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.YoungClassification
open Tableaux Orthogonality YoungComplete

section Classification

open scoped MonoidAlgebra
open YoungIrrep

variable {k : ℕ} (R : YoungSystem k) {s : Shape k}
    {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (Perm k) V)

/-- Average a rank-one map from an arbitrary representation to a Young summand. -/
def averaged (φ : Module.Dual ℂ V) (T : SYT s) : σ.IntertwiningMap (Y R s) where
  toFun v := ∑ g, φ (σ g⁻¹ v) • Y R s g (e T)
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_smul]
  isIntertwining' h := by
    apply LinearMap.ext
    intro v
    change (∑ g, φ (σ g⁻¹ (σ h v)) • Y R s g (e T)) =
      Y R s h (∑ g, φ (σ g⁻¹ v) • Y R s g (e T))
    rw [map_sum]
    symm
    refine Fintype.sum_bijective (h * ·) (Group.mulLeft_bijective _) _ _ fun g => ?_
    rw [map_smul, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply,
      ← map_mul, mul_inv_rev, inv_mul_cancel_right]

theorem averaged_entry (φ : Module.Dual ℂ V) (U T : SYT s) (v : V) :
    averaged R σ φ T v U =
      ∑ g, φ (σ g⁻¹ v) * complexify R.rho s g U T := by
  change (∑ g, φ (σ g⁻¹ v) • Y R s g (e T)) U = _
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  change φ (σ g⁻¹ v) * (∑ W, complexify R.rho s g U W * e T W) = _
  simp [e]

/-- Every complex irreducible is equivalent to a Young summand. This follows
from inversion by testing rank-one maps against a nonzero matrix coefficient. -/
theorem classification [σ.IsIrreducible] : ∃ s : Shape k, Nonempty (σ.Equiv (Y R s)) := by
  let := IsSimpleModule.nontrivial ℂ[Perm k] σ.asModule
  let : Nontrivial V := σ.asModuleEquiv.injective.nontrivial
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ hv
  by_contra hex
  have hz {a : Shape k} (T : SYT a) : averaged R σ φ T = 0 := by
    let := irreducible R a
    exact inter_zero (fun h => hex ⟨a,h⟩) _
  let x : Perm k → ℂ := fun g => φ (σ g⁻¹ v)
  have hx : qft (complexify R.rho) *ᵥ x = 0 := by
    funext ⟨a,U,T⟩
    change (∑ g, (weight (Fintype.card (SYT a)) (Fintype.card (Perm k)) *
      complexify R.rho a g U T) * x g) = 0
    simp only [mul_assoc, ← Finset.mul_sum]
    have he := averaged_entry R σ φ U T v
    rw [hz T] at he
    change (0 : ℂ) = _ at he
    rw [show (∑ g, complexify R.rho a g U T * x g) = 0 by
      simpa only [x, mul_comm] using he.symm, mul_zero]
  have he := young_inverse R x
  rw [hx, Matrix.mulVec_zero] at he
  have ho := congrFun he.symm 1
  apply hφ
  simpa [x] using ho

theorem exhaustive : Exhaustive (complexify R.rho) := by
  apply exhaustive_of_all
  intro V _ _ σ hσ
  exact classification R σ

end Classification

end FourierSchur.YoungClassification

end
end

-- SK Decompose Spectral
section

/-!
Reduction of the small special-unitary problem to the two-coordinate
problem, with explicit dimension and the last coordinate as pivot.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKDecompose
open Model

variable {n : ℕ}

theorem dimension (n : ℕ) : Module.finrank ℂ (Space n) = 2^n := by
  rw [finrank_euclideanSpace]
  simp [Bits]

theorem spectral_step (U : UnitaryOn n) (hU : LinearMap.det U.toLinearEquiv.toLinearMap = 1)
    {δ : ℝ} (h : ∀ x, ‖x‖ = 1 → ‖U x - x‖ ≤ δ^2)
    (hpair : ∀ (b : OrthonormalBasis (Fin (2^n)) ℂ (Space n)) (i j : Fin (2^n)),
      i ≠ j → ∀ z : ℂ, ‖z‖ = 1 → ‖z - 1‖ ≤ δ^2 →
      ∃ A B : UnitaryOn n, LinearMap.det A.toLinearEquiv.toLinearMap = 1 ∧
        LinearMap.det B.toLinearEquiv.toLinearMap = 1 ∧
        (∀ x, ‖x‖ = 1 → ‖A x - x‖ ≤ 4*δ) ∧
        (∀ x, ‖x‖ = 1 → ‖B x - x‖ ≤ 4*δ) ∧
        ∀ x : Space n, ‖x‖ = 1 →
          ‖A (B (A.symm (B.symm x))) - b.repr.symm (WithLp.toLp 2
            (fun k : Fin (2^n) => (if k = i then z else if k = j then z⁻¹ else 1) *
              b.repr x k))‖ ≤ 100*δ^3) :
    ∃ l : List (UnitaryOn n × UnitaryOn n),
      l.length = 2^n-1 ∧ (∀ p ∈ l, Good δ p) ∧
      ∀ x, ‖x‖ = 1 → ‖U x - run l x‖ ≤ (↑(2^n-1 : ℕ) : ℝ) * (100*δ^3) := by
  obtain ⟨b,z,hz,hb⟩ := Primitives.unitary_coordinates U (dimension n)
  let j : Fin (2^n) := ⟨2^n-1, Nat.sub_lt (by positivity) (by decide)⟩
  apply assemble U b z hz hb hU j δ
  intro i hi
  obtain ⟨A,B,ha,hb',ha',hb'',he⟩ :=
    hpair b i j hi (z i) (hz i) (close_eigenvalues U b z hb h i)
  exact ⟨(A,B),⟨ha,hb',ha',hb''⟩,he⟩

theorem widen {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (↑(2^n-1 : ℕ) : ℝ) * (100*δ^3) ≤ (2:ℝ)^n * 100 * δ^3 := by
  rw [mul_assoc]
  have h : (↑(2^n-1 : ℕ) : ℝ) ≤ 2^n := by exact_mod_cast Nat.sub_le (2^n) 1
  exact mul_le_mul_of_nonneg_right h (by positivity)

end FourierSchur.SKDecompose

end
end

-- Uniform Digit Coin
section

/-! # Coherent averaging of two amplification paths
Uncomputing a Hadamard control exposes the arithmetic mean in the clean
block. The second block remains in the circuit and is counted in the error.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.UniformDigitCoin
open Model Control NandCompiler
open BinaryQFT (hadamard hAct hAct_at oneBit)
variable {n k a : ℕ}

theorem join_eq (x x' : Bits n) (y y' : Bits a) :
    join x y = join x' y' ↔ x = x' ∧ y = y' := by
  simp [join,and_comm]

theorem join_surj (s : Bits (n+a)) : ∃ x y, join (n := n) (m := a) x y = s :=
  ⟨(splitBits finSumFinEquiv s).2,(splitBits finSumFinEquiv s).1,
    (splitBits finSumFinEquiv).symm_apply_apply s⟩

def coin (n : ℕ) : Gate (n+1) := ⟨1,.inl rfl,n,last n,hadamard⟩

theorem coin_at (ψ : Space (n+1)) (i : Bits n) (t : Bits 1) :
    (coin n).act ψ (join i t) =
      (ψ (join i (oneBit false)) + (-1:ℂ)^(t 0).toNat * ψ (join i (oneBit true))) /
        (Real.sqrt 2 : ℂ) := by
  have he (s : Bits 1) : join i s = pack (last n) i s :=
    (MultiPhase.pack_swap i s).symm
  rw [he,← split_pack,coin,Gate.act,extend_block]
  change hAct (split (last n) ψ i) t = _
  rw [hAct_at,split_pack,split_pack,he,he]

theorem coin_basis (i : Bits n) (t : Bits 1) :
    split (flat n 1) ((coin n).act (ket (join i (zeros 1)))) t =
      (Real.sqrt 2 : ℂ)⁻¹ • ket i := by
  apply PiLp.ext
  intro j
  change (coin n).act _ (join j t) = _
  rw [coin_at]
  have ht : oneBit true ≠ zeros 1 := fun h => Bool.noConfusion (congrFun h 0)
  have he : oneBit false = zeros 1 := rfl
  by_cases h : i = j <;>
    simp [ket,join_eq,h,ht,he,div_eq_mul_inv,eq_comm]

/-- Positive coherent averaging of two circuits, including their phases. -/
theorem average (c d : Circuit n) (hc : c.length ≤ k) (hd : d.length ≤ k) :
    ∃ u : Circuit (n+1), u.length ≤ 44*k+2 ∧
      ∀ i j : Bits n, run u (ket (join i (zeros 1))) (join j (zeros 1)) =
        (run c (ket i) j + run d (ket i) j) / 2 := by
  let f : Bits 1 → Circuit n := fun x => if x 0 then d else c
  obtain ⟨v,hv,he⟩ := Multiplex.binary (K := k) f (by intro t; unfold f; split <;> assumption)
  refine ⟨[coin n] ++ v ++ [coin n],by simp; omega,?_⟩
  intro i j
  rw [run_append,run_append]
  change (coin n).act (run v ((coin n).act (ket (join i (zeros 1))))) (join j (zeros 1)) = _
  have h (t : Bits 1) :
      run v ((coin n).act (ket (join i (zeros 1)))) (join j t) =
        (Real.sqrt 2 : ℂ)⁻¹ * run (f t) (ket i) j := by
    change split (flat n 1) (run v _) t j = _
    rw [he,coin_basis,map_smul,PiLp.smul_apply,smul_eq_mul]
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [coin_at,h,h]
  simp only [zeros,Bool.toNat_false,pow_zero,one_mul,f,oneBit,ite_true,Bool.false_eq_true,
    ite_false,← mul_add,div_eq_mul_inv]
  rw [mul_comm (Real.sqrt 2 : ℂ)⁻¹, mul_assoc, ← mul_inv, ← sq, hs]

theorem pad_at (x : Bits n) (a : ℕ) (i : Fin (n+a)) :
    join x (zeros a) i = if h : i.val < n then x ⟨i.val,h⟩ else false := by
  obtain ⟨j,rfl⟩ := (flat n a).surjective i
  cases j with
  | inl j =>
    change join x (zeros a) (left n a j) = if h : j.val < n then x ⟨j.val,h⟩ else false
    rw [join_left,dif_pos j.isLt]
  | inr j =>
    change join x (zeros a) (right n a j) = if h : n+j.val < n then x ⟨n+j.val,h⟩ else false
    rw [join_right,dif_neg (by omega)]
    rfl

theorem pad_succ (x : Bits n) (a : ℕ) :
    join x (zeros (a+1)) = join (join x (zeros a)) (zeros 1) := by
  funext i
  rw [pad_at,pad_at]
  split_ifs with h h' <;> try omega
  · rw [pad_at,dif_pos h]
  · rw [pad_at,dif_neg h]
  · rfl

end FourierSchur.UniformDigitCoin

end
end

-- MPS Compression
section

/-!
# Appendix E.1. Preparing vectors of low binary matricization rank

Sweep from low to high bits. At each cut all columns are compressed by a
single unitary acting on one incoming bit and the previously live register.
After the sweep the live vector is rotated to the origin. The reversed
physical gate list prepares the vector with its complex phase fixed.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.MPSCompression
open FourierSchur.Model FourierSchur.Control FourierSchur.MPSCore
open FourierSchur.ExactThree (ket ket_norm zeroBits)
open Module

variable {m n a b k D : ℕ}

/-- All inactive wires are zero. -/
def Packed (e : Layout n k a) (ψ : Space n) : Prop :=
  ∀ t : Bits a, t ≠ zeroBits a → split e ψ t = 0

theorem packed_trivial (ψ : Space n) : Packed (flat n 0) ψ := by
  exact fun t ht => False.elim (ht (Subsingleton.elim _ _))

theorem pack_origin (e : Layout n k a) :
    pack e (zeroBits a) (zeroBits k) = zeroBits n := by
  funext i
  obtain ⟨i, rfl⟩ := e.surjective i
  cases i with
  | inl i => exact pack_left e _ _ _
  | inr i => exact pack_right e _ _ _

theorem pack_origin_iff (e : Layout n k a) (t : Bits a) (x : Bits k) :
    pack e t x = zeroBits n ↔ t = zeroBits a ∧ x = zeroBits k := by
  rw [← pack_origin e]
  change (splitBits e).symm ⟨t,x⟩ = (splitBits e).symm ⟨_,_⟩ ↔ _
  rw [Equiv.apply_eq_iff_eq]
  simp

theorem packed_norm (e : Layout n k a) (ψ : Space n) (h : Packed e ψ) :
    ‖split e ψ (zeroBits a)‖ = ‖ψ‖ := by
  have hz : split e ψ = zeroBlock k a (split e ψ (zeroBits a)) := by
    apply PiLp.ext
    intro t
    change split e ψ t = (PiLp.single 2 (zeroBits a) _ : Blocks k a) t
    by_cases ht : t = zeroBits a
    · simp [ht]
    · rw [h t ht]
      simp [ht]
  simpa using congrArg norm hz.symm

theorem unpack_origin (e : Layout n k a) (ψ : Space n) (h : Packed e ψ)
    (h₀ : split e ψ (zeroBits a) = ket (zeroBits k)) : ψ = ket (zeroBits n) := by
  apply (split e).injective
  apply PiLp.ext
  intro t
  apply PiLp.ext
  intro x
  rw [split_pack e (ket _)]
  by_cases ht : t = zeroBits a
  · subst t
    rw [h₀]
    simp [ket, pack_origin_iff]
  · rw [h t ht]
    simp [ket, pack_origin_iff,ht]

theorem cell_split (f : ℕ → ℂ) (m j : ℕ) (t : Bits 1) :
    split (flat m 1) (cell f (m+1) j) t = cell f m ((t 0).toNat + 2*j) := by
  apply PiLp.ext
  intro x
  let y := pack (flat m 1) t x
  have hl : (fun i : Fin m => y i.castSucc) = x := by
    funext i
    exact pack_left (flat m 1) t x i
  have hr : y (Fin.last m) = t 0 := by
    exact pack_right (flat m 1) t x 0
  change cell f (m+1) j y = _
  rw [cell_apply,cell_apply,BinaryQFT.number_snoc,hl,hr,pow_succ]
  congr 1
  ring

/-- A rank bound gives an isometric embedding into the live register. -/
theorem small_isometry (K : Submodule ℂ (Space n)) (hK : finrank ℂ K ≤ 2^b) :
    Nonempty (K →ₗᵢ[ℂ] Space b) := by
  have hb : finrank ℂ K ≤ finrank ℂ (Space b) := by
    simpa [Space, Bits, finrank_euclideanSpace] using hK
  obtain ⟨J,hJ⟩ := finrank_le_iff_exists_linearMap.mp hb
  let B := stdOrthonormalBasis ℂ K
  let B' := (stdOrthonormalBasis ℂ (LinearMap.range J)).reindex
    (finCongr (LinearMap.finrank_range_of_inj hJ))
  exact ⟨(LinearMap.range J).subtypeₗᵢ.comp (B.repr.trans B'.repr.symm).toLinearIsometry⟩

theorem compress_one (K : Submodule ℂ (Space (b+1))) (hK : finrank ℂ K ≤ 2^b) :
    ∃ U : UnitaryOn (b+1), ∀ v ∈ K, Packed (flat b 1) (U v) := by
  obtain ⟨J⟩ := small_isometry K hK
  let L := (clean b 1).comp J
  refine ⟨L.extend.toLinearIsometryEquiv rfl,?_⟩
  intro v hv t ht
  let x : K := ⟨v,hv⟩
  change split finSumFinEquiv (L.extend (x : Space (b+1))) t = 0
  rw [L.extend_apply x]
  change split finSumFinEquiv (clean b 1 (J x)) t = 0
  unfold zeroBits at ht
  rw [clean_block, if_neg ht]

theorem rotate_one (x : Space n) (hx : ‖x‖ = 1) :
    ∃ U : UnitaryOn n, U x = ket (zeroBits n) := by
  let s : Set (Bits n) := {zeroBits n}
  let v : Bits n → Space n := fun _ => x
  have ho : Orthonormal ℂ (s.domRestrict v) := by
    refine ⟨fun _ => hx,?_⟩
    exact fun i j h => False.elim (h (Subsingleton.elim _ _))
  obtain ⟨B,hB⟩ := ho.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  have hB₀ : B (zeroBits n) = x := hB _ (Set.mem_singleton _)
  exact ⟨B.repr, by rw [← hB₀,B.repr_self]; rfl⟩

theorem pack_last (u : Bits a) (t : Bits 1) :
    pack (last a) u t = pack (flat a 1) t u := by
  funext i
  obtain ⟨w,rfl⟩ := (last a).surjective i
  cases w with
  | inl j =>
    rw [pack_left]
    exact (pack_right (flat a 1) t u j).symm
  | inr j =>
    rw [pack_right]
    exact (pack_left (flat a 1) t u j).symm

/-- Add the new high bit to the live register. -/
def incoming (e : Layout m b a) : Layout (m+1) (b+1) a :=
  promote (nest (flat m 1) e) (last a)

theorem packed_incoming (e : Layout m b a) (ψ : Space (m+1))
    (h : ∀ t, Packed e (split (flat m 1) ψ t)) :
    Packed (incoming e) ψ := by
  intro u hu
  apply (split (flat b 1)).injective
  apply PiLp.ext
  intro t
  rw [incoming,split_promote,pack_last,split_nest,h t u hu,map_zero]
  rfl

theorem packed_local (e : Layout n k a) (ψ : Space n) (h : Packed e ψ)
    (c : Circuit k) : Packed e (run (place e c) ψ) := by
  intro t ht
  rw [place_run, h t ht, map_zero]

theorem packed_nest (e : Layout n k a) (l : Layout k b m) (ψ : Space n)
    (h : Packed e ψ) (h₀ : Packed l (split e ψ (zeroBits a))) : Packed (nest e l) ψ := by
  intro t ht
  obtain ⟨⟨u,w⟩,hu⟩ := (splitBits (flat m a)).symm.surjective t
  change pack (flat m a) u w = t at hu
  subst t
  rw [split_nest]
  by_cases he : u = zeroBits a
  · subst u
    exact h₀ w (fun hw => ht ((pack_origin_iff _ _ _).mpr ⟨rfl,hw⟩))
  · rw [h u he, map_zero]
    rfl

/-- The local basis change can be synthesized on each consecutive
window of size `b+1`. The separate synthesis theorem supplies this
interface with `cost s = 256 ^ s`. -/
def Compiler (cost : ℕ → ℕ) : Prop :=
  ∀ {q : ℕ}, 0 < q → ∀ U : UnitaryOn q, ∃ c : Circuit q, c.length ≤ cost q ∧ run c = U

theorem sweep {cost : ℕ → ℕ} (compile : Compiler cost) (f : ℕ → ℂ)
    (hf : Thin f n D) (hb : D ≤ 2^b) (t : ℕ) (ht : b+t ≤ n) :
    ∃ (c : Circuit (b+t)) (a : ℕ) (e : Layout (b+t) b a),
      c.length ≤ t * cost (b+1) ∧
        ∀ j < 2^(n-(b+t)), Packed e (run c (cell f (b+t) j)) := by
  induction t with
  | zero =>
    exact ⟨[], 0, flat b 0, by simp, fun _ _ => packed_trivial _⟩
  | succ t ih =>
    obtain ⟨c,a,e,hc,he⟩ := ih (by omega)
    let T := flat (b+t) 1
    let l := incoming e
    let w := place T c
    let P : Space (b+t+1) →ₗ[ℂ] Space (b+1) :=
      (PiLp.projₗ 2 (fun _ : Bits a => Space (b+1)) (zeroBits a)) ∘ₗ
        (split l).toLinearEquiv.toLinearMap ∘ₗ (run w).toLinearEquiv.toLinearMap
    obtain ⟨K,hK,hmem⟩ := hf (b+t+1) ht
    obtain ⟨U,hU⟩ := compress_one (b := b) (K.map P)
      ((Submodule.finrank_map_le P K).trans (hK.trans hb))
    obtain ⟨d,hd,hUd⟩ := compile (Nat.succ_pos b) U
    refine ⟨w ++ place l d,1+a,nest l (flat b 1),?_,?_⟩
    · change (place T c ++ place l d).length ≤ _
      rw [List.length_append,place_length,place_length,Nat.succ_mul]
      exact Nat.add_le_add hc hd
    intro j hj
    rw [run_append]
    apply packed_nest
    · apply packed_local
      apply packed_incoming
      intro u
      change Packed e (split T (run (place T c) _) u)
      rw [place_run]
      change Packed e (run c (split (flat (b+t) 1) (cell f (b+t+1) j) u))
      rw [cell_split]
      apply he
      have hn : n - (b+t) = (n - (b+(t+1))) + 1 := by omega
      rw [hn,pow_succ]
      cases u 0 <;> simp <;> omega
    · rw [place_run,hUd]
      exact hU _ ⟨cell f (b+t+1) j,hmem j hj,rfl⟩

theorem finish {cost : ℕ → ℕ} (compile : Compiler cost)
    (e : Layout n b a) (hb : 0 < b) (ψ : Space n) (h : Packed e ψ) (hnorm : ‖ψ‖ = 1) :
    ∃ c : Circuit n, c.length ≤ cost b ∧ run c ψ = ket (zeroBits n) := by
  obtain ⟨U,hU⟩ := rotate_one _ ((packed_norm e ψ h).trans hnorm)
  obtain ⟨d,hd,hdU⟩ := compile hb U
  refine ⟨place e d, by rw [place_length]; exact hd, ?_⟩
  apply unpack_origin e _ (packed_local e ψ h d)
  rw [place_run,hdU,hU]

/-- The whole circuit includes the final exact phase correction. -/
theorem prepare_with {cost : ℕ → ℕ} (compile : Compiler cost) (hcost : Monotone cost)
    (f : ℕ → ℂ) (hf : Thin f n D) (hn : 0 < n)
    (hb : D ≤ 2^b) (hb' : 0 < b) (hne : cell f n 0 ≠ 0) :
    ∃ c : Circuit n, c.length ≤ (n+1) * cost (b+1) ∧
      run c (ket (zeroBits n)) = ‖cell f n 0‖⁻¹ • cell f n 0 := by
  have hnorm : ‖‖cell f n 0‖⁻¹ • cell f n 0‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  rcases le_total n b with hnb|hbn
  · obtain ⟨d,hd,hd0⟩ := finish compile (flat n 0) hn _ (packed_trivial _) hnorm
    refine ⟨dagger d,?_,?_⟩
    · rw [dagger_cost,Nat.succ_mul]
      exact (hd.trans (hcost (hnb.trans (Nat.le_succ b)))).trans (Nat.le_add_left _ _)
    · rw [run_dagger]
      exact (run d).symm_apply_eq.mpr hd0.symm
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hbn
    obtain ⟨c,a,e,hc,hce⟩ := sweep compile f hf hb t le_rfl
    let ψ := ‖cell f (b+t) 0‖⁻¹ • cell f (b+t) 0
    have he : Packed e (run c ψ) := by
      intro r hr
      unfold ψ
      rw [LinearMapClass.map_smul_of_tower, LinearMapClass.map_smul_of_tower, PiLp.smul_apply,
        hce 0 (by simp) r hr, smul_zero]
    obtain ⟨d,hd,hd0⟩ := finish compile e hb' (run c ψ) he
      (((run c).norm_map ψ).trans hnorm)
    refine ⟨dagger (c ++ d),?_,?_⟩
    · rw [dagger_cost,List.length_append,Nat.succ_mul]
      exact Nat.add_le_add (hc.trans (Nat.mul_le_mul_right _ (Nat.le_add_left t b)))
        (hd.trans (hcost (Nat.le_succ _)))
    · rw [run_dagger]
      apply (run (c ++ d)).symm_apply_eq.mpr
      rw [run_append]
      exact hd0.symm

/-- Exactly synthesized low-rank states have polynomial gate complexity.
The chosen live register has ceiling log width and at least one bit. -/
theorem poly_cost (D : ℕ) :
    256^(Nat.clog 2 (D+2)+1) ≤ (4*(D+2))^8 := by
  have hl := Nat.pow_pred_clog_lt_self (b := 2) (by decide) (x := D+2) (by omega)
  have he := Nat.clog_pos (b := 2) (by decide) (n := D+2) (by omega)
  have h₁ : 2^(Nat.clog 2 (D+2)+1) ≤ 4*(D+2) := by
    rw [show Nat.clog 2 (D+2)+1 = (Nat.clog 2 (D+2)).pred + 2 by rw [Nat.pred_eq_sub_one]; omega,pow_add]
    omega
  rw [show 256 = (2:ℕ)^8 by decide, ← pow_mul, Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left h₁ _

theorem polynomial_bound
    (f : ℕ → ℂ) (hf : Thin f n D) (hn : 0 < n) (hne : cell f n 0 ≠ 0) :
    ∃ c : Circuit n, c.length ≤ (n+1) * (4*(D+2))^8 ∧
      run c (ket (zeroBits n)) = ‖cell f n 0‖⁻¹ • cell f n 0 := by
  have compile : Compiler (fun q => 256 ^ q) := fun {_} => Synthesis.arbitrary
  have hm : Monotone (fun q : ℕ => (256:ℕ) ^ q) :=
    fun _ _ h => Nat.pow_le_pow_right (by decide) h
  obtain ⟨c,hc,hprep⟩ := prepare_with compile hm f hf hn
    ((Nat.le_add_right D 2).trans (Nat.le_pow_clog (b := 2) (by decide) _))
    (Nat.clog_pos (by decide) (by omega)) hne
  exact ⟨c,hc.trans (Nat.mul_le_mul_left _ (poly_cost D)),hprep⟩

/-- Preparation works even when the approximation vanishes. In that
case a norm-one fallback vector costs no gates. -/
theorem radius (f : ℕ → ℂ) (hf : Thin f n D) (hn : 0 < n) :
    ∃ c : Circuit n, c.length ≤ (n+1) * (4*(D+2))^8 ∧
      ‖cell f n 0‖ • run c (ket (zeroBits n)) = cell f n 0 := by
  by_cases h : cell f n 0 = 0
  · exact ⟨[],Nat.zero_le _, by simp [h]⟩
  obtain ⟨c,hc,hprep⟩ := polynomial_bound f hf hn h
  exact ⟨c,hc,by rw [hprep,smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]⟩

theorem preparation_error (f : ℕ → ℂ) (hf : Thin f n D) (hn : 0 < n) (y : Space n) :
    ∃ c : Circuit n, c.length ≤ (n+1) * (4*(D+2))^8 ∧
      ‖run c (ket (zeroBits n)) - y‖ ≤ 2*‖cell f n 0 - y‖ + |1 - ‖y‖| := by
  obtain ⟨c,hc,hprep⟩ := radius f hf hn
  let ψ := run c (ket (zeroBits n))
  let x := cell f n 0
  have hψ : ‖ψ‖ = 1 := ((run c).norm_map _).trans (ket_norm _)
  have hdiff : ‖ψ - x‖ = |1 - ‖x‖| := by
    have he : ψ - x = (1 - ‖x‖) • ψ := by rw [sub_smul,one_smul,hprep]
    rw [he,norm_smul,hψ,mul_one,Real.norm_eq_abs]
  refine ⟨c,hc, (norm_sub_le_norm_sub_add_norm_sub ψ x y).trans ?_⟩
  have h₁ := abs_sub_le (1:ℝ) ‖y‖ ‖x‖
  have h₂ := abs_norm_sub_norm_le y x
  rw [norm_sub_rev] at h₂
  change ‖ψ - x‖ + ‖x - y‖ ≤ 2*‖x - y‖ + |1 - ‖y‖|
  rw [hdiff]
  linarith

end FourierSchur.MPSCompression

end
end

-- Tensor Match Orbit
section

/-! # Lemma 3.3. The row stabilizer and the sorted pair register
Equal joint counts are precisely the orbits under permutations fixing
the row assignment. This applies also to a distinguished padding row. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorMatch
open Coset TensorBundle
variable {k a : ℕ}

theorem counts_iff {I J : Type} [DecidableEq I] [DecidableEq J]
    (r : Fin k → I) (z w : Fin k → J) :
    Shears.counts (fun i => (r i,z i)) = Shears.counts (fun i => (r i,w i)) ↔
    ∃ σ : Perm k, move σ r = r ∧ move σ z = w := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := Shears.equal_counts_perm h.symm
    refine ⟨p⁻¹,?_,?_⟩
    · rw [move,inv_inv]
      exact funext fun i => congrArg Prod.fst (congrFun hp i)
    · rw [move,inv_inv]
      exact funext fun i => congrArg Prod.snd (congrFun hp i)
  · rintro ⟨p,hr,rfl⟩
    have e : (fun i => (r i,move p z i)) =
        (fun i => (r i,z i)) ∘ (p⁻¹ : Perm k) :=
      funext fun i => Prod.ext (congrFun hr i).symm rfl
    rw [e,Shears.counts_perm]

theorem sort_iff {I : Type} [LinearOrder I] (z w : Fin k → I) :
    sort z = sort w ↔ ∃ σ : Perm k, move σ z = w := by
  constructor
  · intro h
    exact ⟨(sorter w)⁻¹ * sorter z,by
      rw [move_mul,sorter_spec,h,← sorter_spec,move_cancel]⟩
  · rintro ⟨σ,rfl⟩
    exact (sort_move σ z).symm

theorem sort_pairs_iff (r : RowWord k a) (z w : Data k a) :
    sort (put r z) = sort (put r w) ↔
      ∃ σ : Perm k, move σ r = r ∧ move σ z = w := by
  rw [sort_iff]
  constructor
  · rintro ⟨σ,hσ⟩
    have h : put (move σ r) (move σ z) = put r w := hσ
    refine ⟨σ,?_,?_⟩
    · rw [← row_put (move σ r) (move σ z),h,row_put]
    · rw [← val_put (move σ r) (move σ z),h,val_put]
  · rintro ⟨σ,hr,hz⟩
    refine ⟨σ,?_⟩
    change put (move σ r) (move σ z) = _
    rw [hr,hz]

theorem joint_counts_iff (r : RowWord k a) (z w : Data k a) :
    sort (put r z) = sort (put r w) ↔
    ∀ i : Fin (a+1), ∀ j : Fin a,
      (Finset.univ.filter fun b => r b = i ∧ z b = j).card =
      (Finset.univ.filter fun b => r b = i ∧ w b = j).card := by
  rw [sort_pairs_iff,← counts_iff,funext_iff]
  simp only [Prod.forall,Shears.counts,Fintype.card_subtype,Prod.mk.injEq]

theorem same_fiber {m : Tags k a} {f : Data k a → ℂ} (hf : TensorFiber.Fixed m f)
    (z w : Data k a) (h : sort (put m.val z) = sort (put m.val w)) : f z = f w := by
  obtain ⟨σ,hr,rfl⟩ := (sort_pairs_iff _ _ _).mp h
  exact (hf σ hr z).symm

end FourierSchur.TensorMatch

end
end

-- Duhamel Transfer
section

/-! # G.4. From formal logarithmic coefficients to the vector error
The ideal orbit is differentiated once. All higher regularity used in
the pulse list enters through Duhamel's one-pulse identities.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelTransfer

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelJet
open FourierSchur.FreeWords FourierSchur.DuhamelDynkin FourierSchur.DuhamelEvaluation
open FourierSchur.DuhamelRemainder Finset

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {X : ι → End E} {F : Flow X} {L N : ℕ} {s τ W M K ρ : ℝ}

def discrepancy (L : ℕ) (ρ : ℝ) (w : Word ι) (p : ℕ → Poly ι) : ℝ :=
  ∑ n ∈ range L, ρ^(n+1) * mass (p n - logJet letter w n)

theorem error_bound (hW : 0 ≤ W) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (w : Word ι) (hw : w.length ≤ N) (hc : charge id w * M ≤ K)
    (ht : |s| * charge id w ≤ τ) {u : ℝ} (hu : |u| ≤ |s|) {v : E}
    (h : Moment F L N τ W M u v) :
    ‖logarithm F w u v - approxLog X L w u v‖ ≤ W*K*(|s| * K)^L := by
  have hq := cost_nonneg w
  have hi := mul_le_mul_of_nonneg_right hu hq
  refine (log_error hW hM h w hw (hi.trans ht)).trans ?_
  calc
    _ = W * (charge id w * M) * (|u| * (charge id w * M))^L := by
      rw [pow_add, pow_one, ← mul_assoc |u|, mul_pow (|u| * _)]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hc hW)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul hu hc (by positivity) (abs_nonneg _)) L)
      (by positivity) (by positivity)

theorem coefficient_bound (hW : 0 ≤ W) (hM : 0 ≤ M) (_hK : 0 ≤ K)
    (_hρ : 0 ≤ ρ) (hm : M ≤ K*ρ) (hτ : 0 ≤ τ)
    {u : ℝ} {v : E} (h : Moment F L N τ W M u v)
    {n : ℕ} (hn : n < L) {p : Poly ι} {A : End E} (hp : Realizes X (n+1) p A) :
    ‖A v‖ ≤ K^(n+1) * (W * (ρ^(n+1) * mass p)) := by
  have hb : ∀ (l : List ι) (j : ι), l.length = n → ‖nest X l j v‖ ≤ W * M^(n+1) := by
    intro l j hl
    simpa only [pull, Module.End.one_apply, hl] using h [] (Nat.zero_le _)
      (by simpa [charge] using hτ) l j (by omega)
  refine (dynkin_bound hp v hb).trans ?_
  calc
    _ ≤ (W * (K * ρ)^(n+1)) * mass p := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM hm _) hW) (mass_nonneg _)
    _ = _ := by rw [mul_pow]; ring

theorem relative_expansion (F : Flow X) (w : Word ι)
    {y : ℝ → E} (A : ℕ → End E) {t : ℝ} {z : E}
    (hy : HasDerivAt y ((∑ n ∈ range L, t^n • A n (y t)) + z) t) :
    HasDerivAt (fun u => pull F w u (y u))
      ((∑ n ∈ range L, t^n • pull F w t ((A n - logJet X w n) (y t))) +
        pull F w t (z - (logarithm F w t (y t) - approxLog X L w t (y t)))) t := by
  have h := relative F w hy
  simp only [approxLog, LinearMap.sub_apply, smul_sub, map_sub, map_add, map_sum,
    real_smul, Finset.sum_sub_distrib] at h ⊢
  convert! h using 1
  abel

/-- The two losses in the derivative estimate are the formal word
discrepancy and the order L remainder from each evolution. -/
theorem vector_transfer (hW : 0 ≤ W) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hρ : 0 ≤ ρ) (hm : M ≤ K*ρ) (hs : |s| * K ≤ 1)
    (w : Word ι) (hw : w.length ≤ N) (hc : charge id w * M ≤ K)
    (ht : |s| * charge id w ≤ τ)
    (y z : ℝ → E) (A : ℕ → End E) (p : ℕ → Poly ι)
    (hp : ∀ n < L, Realizes X (n+1) (p n) (A n))
    (hy : ∀ u, |u| ≤ |s| → HasDerivAt y ((∑ n ∈ range L, u^n • A n (y u)) + z u) u)
    (hz : ∀ u, |u| ≤ |s| → ‖z u‖ ≤ W*K*(|s| * K)^L)
    (h : ∀ u, |u| ≤ |s| → Moment F L N τ W M u (y u)) :
    ‖evolve F w s (y 0) - y s‖ ≤
      (K * (W * discrepancy L ρ w p) + 2*W*K*(|s| * K)^L) * |s| := by
  have hτ := (mul_nonneg (abs_nonneg _) (cost_nonneg _)).trans ht
  let G (t : ℝ) := pull F w t (y t)
  let D (n : ℕ) (t : ℝ) := pull F w t ((A n - logJet X w n) (y t))
  let R (t : ℝ) := pull F w t (z t - (logarithm F w t (y t) - approxLog X L w t (y t)))
  let c (n : ℕ) := ρ^(n+1) * mass (p n - logJet letter w n)
  have he : ‖evolve F w s (y 0) - y s‖ = ‖G s - G 0‖ := by
    rw [← pull_norm F w s, map_sub, ← Module.End.mul_apply, pull_evolve, Module.End.one_apply,
      norm_sub_rev]
    simp only [G, pull_zero, Module.End.one_apply]
  rw [he]
  refine transfer G R D c hK hW (fun n _ => mul_nonneg (pow_nonneg hρ _) (mass_nonneg _))
    hs (fun t h' => relative_expansion F w A (hy t h')) ?_ ?_
  · intro t h' n hn
    dsimp only [D]
    rw [pull_norm]
    exact coefficient_bound hW hM hK hρ hm hτ (h t h') hn
      ((hp n hn).sub (realize_log X w n))
  · intro t h'
    dsimp only [R]
    rw [pull_norm]
    refine (norm_sub_le _ _).trans ((add_le_add (hz t h')
      (error_bound hW hM hK w hw hc ht h' (h t h'))).trans ?_)
    exact le_of_eq (by ring)

end FourierSchur.DuhamelTransfer

end
end

-- Duhamel Power
section

/-! # The logarithmic derivative of the formal pulse product -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelPower

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelJet
open FourierSchur.FreeWords FourierSchur.DuhamelSeries PowerSeries Finset

variable {ι : Type*}

def series : Word ι → Series ι
  | [] => 1
  | (i,b)::w => series w * pulseSeries i b

def transform (w : Word ι) (p : List ι) (j : ι) : Series ι :=
  PowerSeries.mk fun n => jet letter w n p j

def radial (w : Word ι) : Series ι :=
  X * PowerSeries.mk (logJet letter w)

theorem constant_series (w : Word ι) : constantCoeff (series w) = 1 := by
  induction w with
  | nil => simp [series]
  | cons a w ih =>
    cases a
    rw [series, map_mul, ih, one_mul, ← coeff_zero_eq_constantCoeff_apply,
      pulseSeries, coeff_mk]
    simp [factor]

theorem coeff_radial (w : Word ι) (n : ℕ) :
    coeff (n+1) (radial w) = logJet letter w n := by
  rw [radial, coeff_succ_X_mul, coeff_mk]

theorem transform_cons (i j : ι) (b : ℝ) (w : Word ι) (p : List ι) :
    transform ((i,b)::w) p j = collect
      (fun k => (factor b k : ℂ) • transform w (List.replicate k i ++ p) j) := by
  ext n : 1
  simp only [transform, coeff_mk, collect, coeff_smul, jet]

theorem adj_collect (i j : ι) (b : ℝ) (p : List ι) :
    adjSeries i b p j = collect (fun k => (factor b k : ℂ) •
      (C (nest letter (List.replicate k i ++ p) j) : Series ι)) := by
  ext n : 1
  rw [adjSeries, collect, coeff_mk, coeff_mk, sum_eq_single n]
  · rw [Nat.sub_self, coeff_smul, coeff_zero_eq_constantCoeff_apply, constantCoeff_C]
  · intro k hk hkn
    rw [coeff_smul, coeff_C]
    simp [show n-k ≠ 0 by have := mem_range.mp hk; omega]
  · simp

theorem intertwine (w : Word ι) (p : List ι) (j : ι) :
    transform w p j * series w = series w * C (nest letter p j) := by
  induction w generalizing p with
  | nil =>
    rw [series, mul_one, one_mul]
    ext n : 1
    simp [transform, jet, coeff_C]
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    have h : transform ((i,b)::w) p j * series w = series w * adjSeries i b p j := by
      rw [transform_cons, adj_collect, collect_mul, mul_collect]
      simp only [smul_mul_assoc, mul_smul_comm, ih]
    rw [series, ← mul_assoc, h, mul_assoc, adj_pulse, mul_assoc]

theorem radial_cons (i : ι) (b : ℝ) (w : Word ι) :
    radial ((i,b)::w) = radial w + (b:ℂ) • (X * transform w [] i) := by
  ext n : 1
  cases n with
  | zero => rw [map_add, coeff_smul]; simp [radial, coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [coeff_radial, logJet, map_add, coeff_radial, coeff_smul,
      coeff_succ_X_mul, transform, coeff_mk]

theorem degree_series (w : Word ι) : degree (series w) = radial w * series w := by
  induction w with
  | nil =>
    have h : radial (ι := ι) [] = 0 := by
      ext n : 1
      cases n with
      | zero => simp [radial, coeff_zero_eq_constantCoeff]
      | succ n => rw [coeff_radial, logJet, map_zero]
    rw [h, zero_mul, series, ← map_one (C (R := Poly ι)), degree_C]
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    have h : (b : ℂ) • (X * transform w [] i) * series w =
        series w * FourierSchur.DuhamelSeries.slope i b := by
      rw [smul_mul_assoc, mul_assoc, intertwine, nest, FourierSchur.DuhamelSeries.slope, mul_smul_comm, ← mul_assoc X,
        X_mul, mul_assoc]
    rw [series, radial_cons, degree_mul, ih, degree_pulse, add_mul, ← mul_assoc _ (series w),
      ← mul_assoc _ (series w), h, mul_assoc, mul_assoc]

theorem radial_deriv (w : Word ι) (n : ℕ) :
    coeff n (radial w * series w) = n • coeff n (series w) := by
  rw [← degree_series, coeff_degree]

end FourierSchur.DuhamelPower

end
end

-- Free Words Majorant
section

/-!
# Appendix G. From coefficient estimates to small weighted endpoint errors

For each central degree j and nonzero word length l the assumed aggregate
coefficient estimate is M^(j+l). The weighted double sum of E−1 is at
most 4Mρ whenever Mr and Mρ are at most 1/2. Here r is the auxiliary
radius and ρ the word radius. The paper sets them equal.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

open Finset PowerSeries

variable {ι : Type*} {L N : ℕ} {ρ r M : ℝ}

theorem half_geometric (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) (N : ℕ) :
    ∑ i ∈ range N, x^i ≤ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ', pow_zero]
    simp only [pow_succ']
    rw [← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left ih hx]

/-- Static version of the word coefficient estimate for each w^j. -/
def Majorized (M : ℝ) (j : ℕ) (x : Jet ι L) : Prop :=
  ∃ u : Series ι, cut L u = x ∧ coeff 0 u = 0 ∧
    ∀ l, 0 < l → l ≤ L → mass (coeff l u) ≤ M^(j+l)

theorem Majorized.order {j : ℕ} {x : Jet ι L} (h : Majorized M j x) : Order 1 x := by
  obtain ⟨u, rfl, h0, _⟩ := h
  refine ⟨u, ?_, rfl⟩
  rw [pow_one, X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply, h0]

theorem Majorized.bound {j : ℕ} {x : Jet ι L} (h : Majorized M j x)
    (hM : 0 ≤ M) (hρ : 0 ≤ ρ) (hsmall : ρ*M ≤ 1/2) :
    jetMass ρ x ≤ M^j * (ρ*M) * 2 := by
  obtain ⟨u, rfl, h0, hm⟩ := h
  rw [jetMass_cut, weight, sum_range_succ', h0, mass_zero, mul_zero, add_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (half_geometric _ (mul_nonneg hρ hM) hsmall L) (by positivity))
  rw [Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h1 := hm (i+1) (Nat.succ_pos _) (mem_range.mp hi)
  refine (mul_le_mul_of_nonneg_left h1 (pow_nonneg hρ _)).trans ?_
  rw [pow_add M j, mul_pow, pow_succ ρ, pow_succ M]
  exact le_of_eq (by ring)

/-- Both the nilpotent filtration and the small-norm hypotheses on the
endpoints follow from the same finite coefficient estimates. -/
theorem endpoint_majorant (hM : 0 ≤ M) (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (hsmall : ρ*M ≤ 1/8) (hw : r*M ≤ 1/2) {p : PowerSeries (Jet ι L)}
    (hp : Bounded N p) (h : ∀ j ≤ N, Majorized M j (coeff j (1-p))) :
    AllOrder 1 (1-p) ∧ auxBudget N ρ r (1-p) ≤ 1/2 := by
  constructor
  · intro i
    by_cases hi : i ≤ N
    · exact (h _ hi).order
    · rw [(bounded_one.sub hp) _ (lt_of_not_ge hi)]
      exact order_zero _
  · calc
      auxBudget N ρ r (1-p) ≤ (ρ*M*2) * (∑ j ∈ range (N+1), (r*M)^j) := by
        rw [auxBudget, Finset.mul_sum]
        refine sum_le_sum fun j hj => ?_
        have h1 := (h j (Nat.le_of_lt_succ (mem_range.mp hj))).bound hM hρ (by linarith)
        refine (mul_le_mul_of_nonneg_left h1 (pow_nonneg hr j)).trans ?_
        rw [mul_pow]
        exact le_of_eq (by ring)
      _ ≤ (ρ*M*2) * 2 := mul_le_mul_of_nonneg_left
        (half_geometric _ (mul_nonneg hr hM) hw _) (by positivity)
      _ ≤ 1/2 := by linarith

/-- For a pure homogeneous expansion, summing the modes first is valid
in the presence of cancellation. -/
theorem fourier_bound {α : Type*} (s : Finset α) (f : α → Poly ι) (z : α → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) :
    mass (∑ i ∈ s, z i • f i) ≤ ∑ i ∈ s, mass (f i) := by
  refine (mass_sum _ _).trans (sum_le_sum fun i hi => ?_)
  rw [mass_smul]
  exact mul_le_of_le_one_left (mass_nonneg _) (hz i hi)

end FourierSchur.FreeWords

end
end

-- Recursion Node Tensor Live
section

/-! Quantitative bounds for the physical table, after deleting all
zero-length remainders. Gates are charged with multiplicity even on
repeated rows. Only positive-length segments consume error budget. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace FourierSchur.RecursionNode
open Recursion

variable {m W s : ℕ} {B X c L : ℝ}

def liveRows (s : ℕ) (tensors : List ℕ) :=
  (tensorRows s tensors).filter (fun z => decide (0 < z.2))

theorem row_sum (s : ℕ) (tensors : List ℕ) :
    ((tensorRows s tensors).map Prod.snd).sum = (tensors.map (· ^ 2)).sum := by
  induction tensors with
  | nil => simp [tensorRows]
  | cons a ts ih =>
    rw [show tensorRows s (a :: ts) = rowsFor s a ++ tensorRows s ts from rfl,
      List.map_append,List.sum_append,ih,rowsFor,List.map_map]
    have e : ((segmentList s (a^2)).map (fun x => x)).sum = a^2 := by
      simpa using (segment_cover s (a^2)).2
    rw [List.map_cons,List.sum_cons]
    exact congrArg (· + (ts.map (· ^ 2)).sum) e

theorem row_count (zs : List (ℕ × ℕ)) :
    (zs.filter (fun z => decide (0 < z.2))).length ≤ (zs.map Prod.snd).sum := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.filter_cons,List.map_cons,List.sum_cons]
    split
    · rename_i h
      rw [List.length_cons]
      have h' : 0 < z.2 := of_decide_eq_true h
      omega
    · omega

theorem live_bound (D : Node m W B) (X : ℝ) {tensors : List ℕ}
    (ht : List.ofFn D.a = tensors) :
    ((liveRows (segmentSize (radius m W) X) tensors).length:ℝ) ≤ m * B := by
  apply le_trans _ D.mass
  have h := (row_count (tensorRows (segmentSize (radius m W) X) tensors)).trans_eq
    (row_sum _ _)
  rw [← ht,List.map_ofFn,List.sum_ofFn] at h
  subst tensors
  simp only [Function.comp_apply] at h
  unfold liveRows
  exact_mod_cast h

theorem live_error (D : Node m W B) (X A : ℝ) {tensors : List ℕ}
    (ht : List.ofFn D.a = tensors) (hm : (m:ℝ) ≤ Real.exp (c*L)) (hb : B ≤ Real.exp (c*L)) :
    ((liveRows (segmentSize (radius m W) X) tensors).length:ℝ) *
      Real.exp (-(A+2*c)*L) ≤ Real.exp (-A*L) := by
  have h := (live_bound D X ht).trans
    ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m)).trans
      (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le))
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem filter_reserve (hb : 0 ≤ B) (p : ℝ) (g : ℕ → ℕ → ℝ) (zs : List (ℕ × ℕ)) :
    ((zs.filter (fun z => decide (0 < z.2))).map (reserve B p g)).sum ≤
      (zs.map (reserve B p g)).sum := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.filter_cons,List.map_cons,List.sum_cons]
    split
    · rw [List.map_cons,List.sum_cons]
      exact add_le_add le_rfl ih
    · rename_i h
      have hz : z.2 ≤ 1 := by
        simp at h
        omega
      have h0 : 0 ≤ reserve B p g z := by
        rw [reserve,invoice_four,if_pos hz,mul_zero,zero_add]
        positivity
      exact ih.trans (le_add_of_nonneg_left h0)

/-- Replace the padded budget with the positive-length table, allowing
any set of ordinary gates within the m B bound. -/
theorem live_bill (D : Node m W B) (p X : ℝ) (g : ℕ → ℕ → ℝ)
    {calls tensors : List ℕ} (hc : List.ofFn D.d = calls) (ht : List.ofFn D.a = tensors)
    (hb : 0 ≤ B) {G : ℝ} (hg : G ≤ m * B) :
    G + invoice g (calls.map (fun c => (c,min W c))) +
      ((liveRows (segmentSize (radius m W) X) tensors).map (reserve B p g)).sum ≤
      D.work p X + D.children X g := by
  rw [← node_bill D p X g hc ht]
  exact add_le_add (add_le_add hg le_rfl) (filter_reserve hb p g _)

end FourierSchur.RecursionNode

end
end

-- Schur Trim Order
section

/-! # Lemma 3.1. The capacity change is one stable permutation of the rows -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.SchurTrim
open Tableaux RefinementPad SchurCode

variable {k n : ℕ} (h : k ≤ n) (s : Shape k)

def source : Fin n ≃ Cell (shape h s) :=
  (slots h).symm.trans ((Equiv.sumCongr (rowMajor s) (Equiv.refl _)).trans (cells h s))

theorem source_old (i : Fin k) :
    source h s (Fin.castLE h i) = old h (rowMajor s i) := by
  change source h s (slots h (.inl i)) = _
  rw [source,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem source_new (j : Fin (n-k)) :
    source h s (slots h (.inr j)) = extra h s j := by
  rw [source,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem source_of_lt (i : Fin n) (hi : i.val < k) :
    source h s i = old h (rowMajor s ⟨i.val,hi⟩) := source_old h s ⟨i.val,hi⟩

theorem source_of_ge (i : Fin n) (hi : k ≤ i.val) :
    source h s i = extra h s ⟨i.val-k,by omega⟩ := by
  rw [← source_new]
  apply congrArg (source h s)
  apply Fin.ext
  change i.val = k+(i.val-k)
  omega

def perm : Equiv.Perm (Fin n) := (rowMajor (shape h s)).trans (source h s).symm

theorem address_eq (i : Fin n) :
    rowMajor (shape h s) ((perm h s).symm i) = source h s i :=
  (rowMajor (shape h s)).apply_symm_apply _

theorem source_perm (i : Fin n) :
    source h s (perm h s i) = rowMajor (shape h s) i :=
  (source h s).apply_symm_apply _

theorem group_order {i j : Fin n} (hij : i < j)
    (hg : i.val < k ↔ j.val < k) :
    toLex (source h s i).val < toLex (source h s j).val := by
  by_cases hi : i.val < k
  · rw [source_of_lt _ _ i hi, source_of_lt _ _ j (hg.mp hi)]
    have ht := rowMajor_order s (show (⟨i.val,hi⟩ : Fin k) < ⟨j.val,hg.mp hi⟩ from hij)
    rcases Prod.Lex.toLex_lt_toLex.mp ht with hr|⟨hr,hc⟩
    · exact Prod.Lex.toLex_lt_toLex.mpr (.inl hr)
    · exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨congrArg (Fin.castLE h) hr,hc⟩)
  · rw [source_of_ge _ _ i (le_of_not_gt hi),
      source_of_ge _ _ j (by omega)]
    apply Prod.Lex.toLex_lt_toLex.mpr
    refine .inr ⟨rfl,?_⟩
    change width s+(i.val-k) < width s+(j.val-k)
    omega

theorem tie_order {i j : Fin n} (hij : i < j)
    (he : row (source h s i) = row (source h s j)) :
    toLex (source h s i).val < toLex (source h s j).val := by
  by_cases hg : i.val < k ↔ j.val < k
  · exact group_order h s hij hg
  refine Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨he,?_⟩)
  change col (source h s i) < col (source h s j)
  have hi : i.val < k := by omega
  rw [source_of_lt _ _ i hi,source_of_ge _ _ j (by omega),Fin.lt_def,old_col,extra_col]
  exact (col_lt _).trans_le (Nat.le_add_right _ _)

theorem sort_rows :
    Tuple.sort (fun i => row (source h s i)) = perm h s := by
  symm
  refine Tuple.eq_sort_iff.mpr ⟨?_,?_⟩
  · intro i j hij
    simp only [Function.comp_apply,source_perm]
    rcases Prod.Lex.toLex_le_toLex.mp ((rowMajor_order (shape h s)).monotone hij) with h|⟨h,_⟩
    · exact h.le
    · exact h.le
  · intro i j hij he
    apply lt_of_not_ge
    intro hji
    have ht := tie_order h s (hji.lt_of_ne ((perm h s).injective.ne hij.ne')) he.symm
    rw [source_perm,source_perm] at ht
    exact (rowMajor_order (shape h s) hij).not_gt ht

theorem sort_flags (flag : Fin n → Bool)
    (hf : ∀ i, flag ((perm h s).symm i) = decide (k ≤ i.val)) :
    Tuple.sort flag = (perm h s).symm := by
  symm
  refine Tuple.eq_sort_iff.mpr ⟨?_,?_⟩
  · intro i j hij
    simp only [Function.comp_apply,hf]
    by_cases hi : k ≤ i.val
    · simp [hi,show k ≤ j.val by omega]
    · simp [hi]
  · intro i j hij he
    rw [hf,hf] at he
    have hg : i.val < k ↔ j.val < k := by
      have h' := Bool.eq_iff_iff.mp he
      simp only [decide_eq_true_eq] at h'
      omega
    apply (rowMajor_order (shape h s)).lt_iff_lt.mp
    rw [address_eq,address_eq]
    exact group_order h s hij hg

theorem rank_new (i : Fin n) (hi : k ≤ i.val) :
    (perm h s).symm i = col (source h s i) := by
  have ht : (row (rowMajor (shape h s) ((perm h s).symm i))).val = 0 := by
    rw [address_eq,source_of_ge _ _ i hi,extra_row]
  have hcol := (rowMajor_top (shape h s) _
    ((rowMajor_first _ _).mp ht)).2
  rw [address_eq] at hcol
  exact hcol.symm

end FourierSchur.SchurTrim

end
end

-- Grid Cutoff Bounds
section

/-! # Appendix G. Vector-valued estimates for the negative-time extension -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.GridCutoff
open Set Finset
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L p i : ℕ} {P t : ℝ}

theorem poly_coarse (hp : p ≤ 4*L) (hP : 0 < P) (ht : |t| * P ≤ 1)
    (f : ℝ → E) (hf : ∀ j ≤ 4*L, ‖iteratedDerivWithin j f (Set.Icc 0 1) 0‖ ≤ P^(j+1)) :
    ‖iteratedDeriv p (poly (4*L) f) t‖ ≤ P^(p+1) * (4*(L:ℝ)+1) := by
  apply (poly_bound hp hP ht f hf).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans ?_
  · intro j hj
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos j)
  · rw [sum_const,card_range,nsmul_eq_mul,mul_one]
    exact_mod_cast (by omega : 4*L-p+1 ≤ 4*L+1)

theorem scaled_bound (hL : 4 ≤ L) (hi : i ≤ p) (hp : p ≤ 4*L)
    (hP : 0 < P) (t : ℝ) :
    ‖iteratedDeriv i (fun x => g L (P*x)) t‖ ≤ P^i * (L:ℝ)^(4*(p+1)) := by
  have hg := smooth_to (L:=L) (p:=i) (by unfold degree; omega)
  rw [iteratedDeriv_comp_const_mul hg,norm_mul,Real.norm_of_nonneg (pow_nonneg hP.le i)]
  exact mul_le_mul_of_nonneg_left ((derivative_bound hL (hi.trans hp) _).trans
    (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ L)) (by omega))) (by positivity)

theorem product_formula {g : ℝ → ℝ} {f : ℝ → E} (hg : ContDiff ℝ p g) (hf : ContDiff ℝ p f)
    (t : ℝ) :
    iteratedDeriv p (g • f) t = ∑ i ∈ range (p + 1),
      p.choose i • iteratedDeriv i g t • iteratedDeriv (p-i) f t := by
  simpa only [iteratedDerivWithin_univ] using iteratedDerivWithin_smul (mem_univ t)
    uniqueDiffOn_univ hg.contDiffAt.contDiffWithinAt hf.contDiffAt.contDiffWithinAt

def fee (L p : ℕ) (P : ℝ) := (2:ℝ)^p * (P^(p+1) * (L:ℝ)^(4*(p+1)) * (4*L+1))

theorem tail_bound (hL : 4 ≤ L) (hp : p ≤ 4*L) (hP : 0 < P) (ht : t ≤ 0)
    (f : ℝ → E) (hf : ∀ j ≤ 4*L, ‖iteratedDerivWithin j f (Set.Icc 0 1) 0‖ ≤ P^(j+1)) :
    ‖iteratedDeriv p (tail L P f) t‖ ≤ fee L p P := by
  by_cases h : t < -1/P
  · have e : Set.EqOn (tail L P f) (fun _ => 0) (Iio (-1/P)) :=
      fun _ hx => tail_zero L hP f (le_of_lt hx)
    rw [e.iteratedDeriv_of_isOpen isOpen_Iio p h,iteratedDeriv_const]
    simp only [ite_self,norm_zero]
    unfold fee
    positivity
  have hu : |t| * P ≤ 1 := by
    rw [abs_of_nonpos ht,neg_mul]
    linarith [(div_le_iff₀ hP).mp (le_of_not_gt h)]
  have hg : ContDiff ℝ p (fun x => g L (P*x)) :=
    (smooth_to (L:=L) (p:=p) (by unfold degree; omega)).comp (contDiff_const.mul contDiff_id)
  change ‖iteratedDeriv p ((fun x => g L (P*x)) • poly (4*L) f) t‖ ≤ _
  rw [product_formula hg (poly_smooth _ _ _)]
  refine (norm_sum_le _ _).trans ?_
  have hs : (2:ℝ)^p = ∑ i ∈ range (p+1), (p.choose i : ℝ) := by
    exact_mod_cast (Nat.sum_range_choose p).symm
  rw [fee,hs,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hip : i ≤ p := Nat.le_of_lt_succ (mem_range.mp hi)
  refine norm_nsmul_le.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [norm_smul]
  refine (mul_le_mul (scaled_bound hL hip hp hP t)
    (poly_coarse (p:=p-i) (by omega) hP hu f hf) (norm_nonneg _) (by positivity)).trans ?_
  apply le_of_eq
  have he : P^i * P^(p-i+1) = P^(p+1) := by rw [← pow_add,show i+(p-i+1) = p+1 by omega]
  rw [← he]
  ring

theorem extend_bound (hL : 4 ≤ L) (hp : p ≤ 4*L) (hP : 0 < P) (ht : t ∈ Set.Icc (-1) 1)
    {f : ℝ → E} (hf : ContDiffOn ℝ (4*L:ℕ) f (Set.Icc 0 1))
    (hb : ∀ j ≤ 4*L, ∀ x ∈ Set.Icc (0:ℝ) 1, ‖iteratedDerivWithin j f (Set.Icc 0 1) x‖ ≤ P^(j+1)) :
    ‖iteratedDerivWithin p (extend L P f) (Set.Icc (-1) 1) t‖ ≤ fee L p P := by
  rw [extend,patch_iter (tail_smooth le_rfl P f) hf (fun _ hj => tail_origin hj hP f) hp ht]
  by_cases h : t < 0
  · rw [patch,if_pos h]
    exact tail_bound hL hp hP h.le f (fun j hj => hb j hj 0 (by constructor <;> norm_num))
  rw [patch,if_neg h]
  have h₁ : 1 ≤ (L:ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  refine (hb p hp t ⟨le_of_not_gt h,ht.2⟩).trans ?_
  unfold fee
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (by linarith))
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₁)

theorem fee_le (hL : 4 ≤ L) (hP : 0 < P) (p : ℕ) :
    fee L p P ≤ (P*(L:ℝ)^8)^(p+1) := by
  have h : 4 ≤ (L:ℝ) := by exact_mod_cast hL
  have haux : 4*(L:ℝ)+1 ≤ (L:ℝ)^3 := by
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h 2)
      (show 0 ≤ (L:ℝ) by positivity)]
  calc
    _ ≤ (L:ℝ)^(p+1) * (P^(p+1) * (L:ℝ)^(4*(p+1)) * ((L:ℝ)^3)^(p+1)) := by
      unfold fee
      refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity) (by positivity)
      · exact (pow_le_pow_left₀ (by norm_num) (by linarith : (2:ℝ) ≤ L) p).trans
          (pow_le_pow_right₀ (by linarith) (by omega))
      · apply haux.trans
        simpa using (show ((L:ℝ)^3)^1 ≤ ((L:ℝ)^3)^(p+1) from
          pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (by omega) |>.trans le_rfl)
    _ = _ := by rw [mul_pow,← pow_mul,← pow_mul]; ring

theorem extended_power (hL : 4 ≤ L) (hp : p ≤ 4*L) (hP : 0 < P) (ht : t ∈ Set.Icc (-1) 1)
    {f : ℝ → E} (hf : ContDiffOn ℝ (4*L:ℕ) f (Set.Icc 0 1))
    (hb : ∀ j ≤ 4*L, ∀ x ∈ Set.Icc (0:ℝ) 1, ‖iteratedDerivWithin j f (Set.Icc 0 1) x‖ ≤ P^(j+1)) :
    ‖iteratedDerivWithin p (extend L P f) (Set.Icc (-1) 1) t‖ ≤ (P*(L:ℝ)^8)^(p+1) :=
  (extend_bound hL hp hP ht hf hb).trans (fee_le hL hP p)

end FourierSchur.GridCutoff

end
end

-- Grid Seed Extend
section

/-! # G.1. Smooth global representatives for data on the closed interval -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridSeed
open Set GridCutoff Filter
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : ℝ → E} {n p : ℕ} {t : ℝ}

def below (n : ℕ) (f : ℝ → E) := patch (poly n f) f

theorem below_smooth (hs : ContDiffOn ℝ n f (Icc 0 1)) (ht : t < 1) :
    ContDiffAt ℝ n (below n f) t := by
  by_cases h : t < 0
  · apply (poly_smooth n n f).contDiffAt.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with x hx
    exact if_pos hx
  · have hp := patch_smooth (poly_smooth n n f) hs (fun j hj => poly_origin hj f)
    exact hp.contDiffAt (Icc_mem_nhds (by linarith) ht)

def globalRep (n : ℕ) (f : ℝ → E) (t : ℝ) :=
  if t < 0 then below n (fun u => f (u-1)) (t+1) else below n (fun u => f (1-u)) (1-t)

theorem global_eq (n : ℕ) (f : ℝ → E) : EqOn (globalRep n f) f (Icc (-1) 1) := by
  intro t ht
  obtain ⟨l,r⟩ := ht
  rw [globalRep]
  split
  · simp only [below,patch_right _ _ (by linarith : 0 ≤ t+1),add_sub_cancel_right]
  · simp only [below,patch_right _ _ (by linarith : 0 ≤ 1-t),sub_sub_cancel]

theorem global_smooth (hs : ContDiffOn ℝ n f (Icc (-1) 1)) :
    ContDiff ℝ n (globalRep n f) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_trichotomy t 0 with h|rfl|h
  · have hf : ContDiffOn ℝ n (fun u => f (u-1)) (Icc 0 1) := by
      refine hs.comp (f := fun u : ℝ => u-1) (by fun_prop) ?_
      intro x hx
      obtain ⟨l,r⟩ := hx
      change x-1 ∈ Icc (-1:ℝ) 1
      constructor <;> linarith
    have ht := below_smooth hf (show t+1 < 1 by linarith)
    apply (ht.comp t (f := fun u => u+1) (by fun_prop)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with x hx
    exact if_pos hx
  · apply (hs.contDiffAt (Icc_mem_nhds (by norm_num) (by norm_num))).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1)] with x hx
    exact global_eq n f hx
  · have hf : ContDiffOn ℝ n (fun u => f (1-u)) (Icc 0 1) := by
      refine hs.comp (f := fun u : ℝ => 1-u) (by fun_prop) ?_
      intro x hx
      obtain ⟨l,r⟩ := hx
      change 1-x ∈ Icc (-1:ℝ) 1
      constructor <;> linarith
    have ht := below_smooth hf (show 1-t < 1 by linarith)
    apply (ht.comp t (f := fun u => 1-u) (by fun_prop)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with x hx
    exact if_neg (not_lt_of_ge (le_of_lt hx))

theorem global_derivative (hs : ContDiffOn ℝ n f (Icc (-1) 1)) (hp : p ≤ n)
    (ht : t ∈ Icc (-1:ℝ) 1) :
    iteratedDeriv p (globalRep n f) t = iteratedDerivWithin p f (Icc (-1) 1) t := by
  have hd : ContDiff ℝ p (globalRep n f) := (global_smooth hs).of_le (by exact_mod_cast hp)
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) hd.contDiffAt ht]
  exact iteratedDerivWithin_congr (global_eq n f) ht

end FourierSchur.GridSeed

end
end

-- Grid Primitive Mean
section

/-! # Mean equation and leading characteristic for Lemma G.3 -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.GridPrimitive
open Finset MeasureTheory
variable {ν w B C : ℝ} {f : ℝ → ℂ} {N d : ℕ}

theorem partial_at_zero (ν : ℝ) (m : ℤ) (hd : 0 < d) (f : ℝ → ℂ) :
    partialSum ν m d f 0 = base (freq ν m) f := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  funext t
  rw [partialSum,sum_range_succ']
  simp [J]

theorem partial_along (_hν : 0 ≤ ν) (m : ℤ) (hd : 0 < d)
    (f : ℝ → ℂ) (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.exp ((m:ℂ)*Complex.I*(↑(ν*u) : ℂ)) *
      partialSum ν m d f 0 u) (Complex.exp ((m:ℂ)*Complex.I*(↑(ν*t) : ℂ))*f t) t := by
  have he (u : ℝ) : Complex.exp ((m:ℂ)*Complex.I*(↑(ν*u) : ℂ)) = wave (freq ν m) u := by
    rw [wave,freq,Complex.ofReal_mul,mul_assoc ((m:ℂ)*Complex.I)]
  simp only [he,partial_at_zero ν m hd]
  convert (wave_deriv (freq ν m) t).mul (base_deriv (freq ν m) hf t) using 1 <;> try rfl
  ring

theorem profile_last (hν : 0 ≤ ν) (hB : 1 ≤ B) (hd : 0 < d) (hd' : 2*d ≤ N)
    (hf : GridSymbol.Profile N B True C f) (m : ℤ) (u : ℝ) (hu : u ≤ 1) :
    ‖deriv (J ν m (d-1) f) u - (if d = 1 then f u else 0)‖ ≤
      C * (24*((N:ℝ)*B)^2)^d := by
  have hC := hf.nonneg
  have hB₀ : 0 ≤ B := le_trans zero_le_one hB
  have hN : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN' : B ≤ (N:ℝ)*B := le_mul_of_one_le_left hB₀ hN
  have hNB : B ≤ ((N:ℝ)*B)^2 := by
    rw [sq]
    exact hN'.trans (le_mul_of_one_le_left (hB₀.trans hN') (hB.trans hN'))
  have h₁ := (hf.J hB hν m (d-1) (by omega)).bound 1 (by omega) u hu
  simp only [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,mul_one,pow_one,
    Nat.sub_add_cancel hd] at h₁
  have hlast : ‖deriv (J ν m (d-1) f) u‖ ≤ C * (12*((N:ℝ)*B)^2)^d := by
    refine h₁.trans ((mul_le_mul_of_nonneg_left hNB (by positivity)).trans_eq ?_)
    rw [mul_pow (12:ℝ),← pow_mul]
    rw [mul_assoc (12^d*C),← pow_add,show 2*(d-1)+2 = 2*d by omega]
    ring
  have h₂ : ‖if d = 1 then f u else 0‖ ≤ C * (12*((N:ℝ)*B)^2)^d := by
    apply le_trans (b := C)
    · split
      · exact hf.norm u hu
      rw [norm_zero]
      exact hC
    exact le_mul_of_one_le_right hC
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (hB.trans hNB)))
  refine (norm_sub_le _ _).trans ((add_le_add hlast h₂).trans ?_)
  have hd₂ : (2:ℝ) ≤ 2^d := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ d by omega)
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right hd₂ (by positivity)).trans_eq ?_
  rw [mul_left_comm,← mul_pow,show (2:ℝ) * (12*((N:ℝ)*B)^2) = 24*((N:ℝ)*B)^2 by ring]

theorem mean_of_deriv {g F D : ℝ → ℂ} {c : ℂ}
    (hF : Continuous F) (hD : Continuous D) (hd : ∀ s, HasDerivAt g (D s) s)
    (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖D s - c * F s‖ ≤ C) :
    ‖g 1 - g 0 - c * (∫ s : ℝ in 0..1, F s)‖ ≤ C := by
  have hc : Continuous (fun s => c * F s) := continuous_const.mul hF
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hD.intervalIntegrable _ _),← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hD.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans_eq (by simp)
  intro s hs
  rw [Set.uIoc_of_le (show (0:ℝ) ≤ 1 by norm_num)] at hs
  exact h _ hs.1.le hs.2

theorem mean (hν : 0 ≤ ν) (hB : 1 ≤ B) (hd : 0 < d) (hd' : 2*d ≤ N)
    (hf : GridSymbol.Profile N B True C f) (m : ℤ) (t θ h : ℝ)
    (hw : 0 ≤ w) (hh : 0 ≤ h) (hh' : h ≤ 1) (ht : t + h*(a ν+w) ≤ 1) :
    ‖Complex.exp ((m:ℂ)*Complex.I*↑(θ+h*b ν)) * partialSum ν m d f w (t+h*(a ν+w)) -
      Complex.exp ((m:ℂ)*Complex.I*↑θ)*partialSum ν m d f w t -
      (↑(h*(a ν+w)):ℂ) * (∫ s:ℝ in 0..1,
        Complex.exp ((m:ℂ)*Complex.I*↑(θ+s*h*b ν)) * f (t+s*h*(a ν+w)))‖ ≤
      C * (24*((N:ℝ)*B)^2)^d * w^d := by
  let u := fun s : ℝ => t+s*h*(a ν+w)
  let e := fun s : ℝ => Complex.exp ((m:ℂ)*Complex.I*↑(θ+s*h*b ν))
  let r := fun y => deriv (J ν m (d-1) f) y - (if d = 1 then f y else 0)
  let D := fun s => (h:ℂ)*e s*(((a ν : ℂ)+w)*f (u s) + (w:ℂ)^d*r (u s))
  have hu : Continuous u := by unfold u; fun_prop
  have he : Continuous e := by unfold e; fun_prop
  have hc := hf.smooth.continuous
  have hd₀ := diff_le hf.smooth (Nat.zero_le _)
  have hd₁ : ContDiff ℝ 1 (J ν m (d-1) f) := by simpa using J_smooth ν m (d-1) hd₀
  have hdr := (contDiff_one_iff_deriv.mp hd₁).2
  have hr : Continuous r := by
    unfold r
    by_cases hd₁ : d = 1
    · simp only [hd₁,if_true] at hdr ⊢
      exact hdr.sub hc
    · simp only [hd₁,if_false,sub_zero]
      exact hdr
  have hcD : Continuous D := by unfold D; fun_prop
  have ht' : ∀ s, HasDerivAt (fun s => e s * partialSum ν m d f w (u s)) (D s) s :=
    trajectory_hasDerivAt hν m hd f hc w t θ h
  have he' (s : ℝ) (_hs : 0 ≤ s) (hs' : s ≤ 1) :
      ‖D s - (↑(h*(a ν+w)):ℂ) * (e s * f (u s))‖ ≤ C * (24*((N:ℝ)*B)^2)^d * w^d := by
    have hu₁ : u s ≤ 1 := by
      exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left hh hs') (show 0 ≤ a ν+w by unfold a; positivity)) t) ht
    have hn : ‖e s‖ = 1 := by simp [e,Complex.norm_exp]
    have heq : D s - (↑(h*(a ν+w)):ℂ) * (e s * f (u s)) =
        (h:ℂ) * e s * ((w:ℂ)^d * r (u s)) := by
      unfold D
      push_cast
      ring
    rw [heq,norm_mul,norm_mul,hn,mul_one,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg hh,Real.norm_of_nonneg hw]
    apply le_trans (mul_le_of_le_one_left (by positivity) hh')
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (profile_last hν hB hd hd' hf m _ hu₁) (by positivity)
  have hmain := mean_of_deriv (F := fun s => e s * f (u s)) (he.mul (hc.comp hu)) hcD ht' he'
  simpa only [u,e,one_mul,zero_mul,add_zero] using hmain

end FourierSchur.GridPrimitive

end
end

-- Cell Permutation
section

/-! # Appendix E.3, norm error of a permutation of equal-volume cells -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.CellPermutation

open MeasureTheory Finset GridAverages

variable {α ι : Type*} [MeasureSpace α]

def sample (v : ℝ) (s : Set α) (f : α → ℂ) := (v:ℂ)⁻¹ * ∫ x in s, f x

def energy (f : α → ℂ) (x : α) := ‖f x‖ ^ 2

def weighted (w : α → ℝ) (f : α → ℂ) (x : α) := w x * energy f x

theorem local_integrable {s : Set α} (hs : volume s ≠ ⊤)
    {f : α → ℂ} (hf : MemLp f 2 volume) : IntegrableOn f s := by
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hs.lt_top⟩
  exact (hf.restrict _).integrable (by norm_num)

theorem energy_integrable {f : α → ℂ} (hf : MemLp f 2 volume) : Integrable (energy f) := by
  exact (memLp_two_iff_integrable_sq_norm hf.1).mp hf

theorem sample_error {v : ℝ} (hv : 0 < v) {s : Set α} (hs : MeasurableSet s)
    (hs' : volume s ≠ ⊤) (hm : volume.real s = v^2)
    {f g : α → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ‖sample v s f - sample v s g‖ ^ 2 ≤ ∫ x in s, energy (f - g) x := by
  exact cell_average_error hs hs' hv hm (local_integrable hs' hf) (local_integrable hs' hg)
    (energy_integrable (hf.sub hg)).integrableOn fun _ _ => le_rfl

theorem sample_tail {v : ℝ} (hv : 0 < v) {s : Set α} (hs : MeasurableSet s)
    (hs' : volume s ≠ ⊤) (hm : volume.real s = v^2)
    {f : α → ℂ} (hf : MemLp f 2 volume)
    {w : α → ℝ} {M : ℝ} (hi : Integrable (weighted w f))
    (h : ∀ x ∈ s, 1 ≤ M * w x) :
    ‖sample v s f‖ ^ 2 ≤ M * ∫ x in s, weighted w f x := by
  have hz : MemLp (0 : α → ℂ) 2 volume := MemLp.zero
  have he := sample_error hv hs hs' hm hf hz
  simp only [sub_zero, sample, Pi.zero_apply, integral_zero, mul_zero] at he
  refine he.trans ?_
  rw [← integral_const_mul]
  refine setIntegral_mono_on (energy_integrable hf).integrableOn
    (hi.integrableOn.const_mul M) hs fun x hx => ?_
  rw [weighted, ← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) (h x hx)

theorem square_difference (u v : ℂ) :
    ‖u-v‖^2 ≤ 2 * (‖u‖^2 + ‖v‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2).trans ?_
  nlinarith [sq_nonneg (‖u‖-‖v‖)]

theorem permutation_error [Fintype ι] (S : ι → Set α) {v : ℝ} (hv : 0 < v)
    (hs : ∀ i, MeasurableSet (S i)) (hs' : ∀ i, volume (S i) ≠ ⊤)
    (hm : ∀ i, volume.real (S i) = v ^ 2) (hd : Pairwise (Function.onFun Disjoint S))
    (P : Equiv.Perm ι) (D : α ≃ᵐ α) (hD : MeasurePreserving D volume volume)
    {f g : α → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    {w : α → ℝ} {M : ℝ} (hw : ∀ x, 0 ≤ w x) (hM : 0 ≤ M)
    (hf' : Integrable (weighted w f)) (hg' : Integrable (weighted w g))
    (hwrap : ∀ i, D ⁻¹' S (P i) = S i ∨
      ((∀ x ∈ S i, 1 ≤ M * w x) ∧ (∀ x ∈ S (P i), 1 ≤ M * w x))) :
    ∑ i, ‖sample v (S (P i)) f - sample v (S i) g‖ ^ 2 ≤
    (∫ x, energy (f ∘ D - g) x) +
      2 * M * ((∫ x, weighted w f x) + ∫ x, weighted w g x) := by
  have hfd : MemLp (f ∘ D) 2 volume := hf.comp_measurePreserving hD
  have herr := energy_integrable (hfd.sub hg)
  have hn (a : α → ℂ) (x : α) : 0 ≤ weighted w a x := mul_nonneg (hw x) (sq_nonneg _)
  let b := fun (a : α → ℂ) (i : ι) => ∫ x in S i, weighted w a x
  have hb (a : α → ℂ) (i : ι) : 0 ≤ b a i := integral_nonneg (hn a)
  calc
    _ ≤ ∑ i, ((∫ x in S i, energy (f ∘ D - g) x) + 2 * M * (b f (P i) + b g i)) := by
      refine sum_le_sum fun i _ => ?_
      rcases hwrap i with hgood | ⟨hleft,hright⟩
      · have eq : sample v (S (P i)) f = sample v (S i) (f ∘ D) := by
          rw [sample, sample, ← hD.setIntegral_preimage_emb D.measurableEmbedding, hgood]
          rfl
        rw [eq]
        exact (sample_error hv (hs i) (hs' i) (hm i) hfd hg).trans
          (le_add_of_nonneg_right (mul_nonneg (by positivity) (add_nonneg (hb _ _) (hb _ _))))
      · have hp := sample_tail hv (hs (P i)) (hs' (P i)) (hm (P i)) hf hf' hright
        have hq := sample_tail hv (hs i) (hs' i) (hm i) hg hg' hleft
        refine (square_difference _ _).trans ?_
        refine le_add_of_nonneg_of_le (integral_nonneg fun _ => sq_nonneg _) ?_
        rw [mul_assoc, mul_add M]
        exact mul_le_mul_of_nonneg_left (add_le_add hp hq) (by norm_num)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib, Equiv.sum_comp P (b f)]
      exact add_le_add (sum_cells hs hd herr fun _ => sq_nonneg _) <|
        mul_le_mul_of_nonneg_left (add_le_add (sum_cells hs hd hf' (hn f))
          (sum_cells hs hd hg' (hn g))) (by positivity)

end FourierSchur.CellPermutation

end
end

-- Grid Polynomial
section

/-! # Exact polynomial cell integrals for the Gaussian and occupation states

The approximation uses one nonzero polynomial on a consecutive integer interval
or its Cartesian square, with zero coefficients outside. Degrees are bounded
uniformly in the grid size. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Finset Polynomial
open scoped Real
namespace FourierSchur.GridPolynomial
open FourierSchur.Grid FourierSchur.GridGaussian FourierSchur.GridWindow FourierSchur.GridAverages

def primitivePoly (P : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ range (P.natDegree + 1), C (P.coeff i / ((i:ℂ) + 1)) * X^(i+1)

theorem prim_integral (P : ℂ[X]) (a b : ℝ) (hab : a ≤ b) :
    (∫ x in Set.Ioc a b, P.eval (x:ℂ)) =
      (primitivePoly P).eval (b:ℂ) - (primitivePoly P).eval (a:ℂ) := by
  have hi (i : ℕ) : IntegrableOn (fun x : ℝ => P.coeff i * (x:ℂ)^i) (Set.Ioc a b) := by
    have hc : Continuous (fun x : ℝ => P.coeff i * (x:ℂ)^i) := by fun_prop
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  simp_rw [eval_eq_sum_range (p := P)]
  rw [integral_finsetSum _ (fun i _ => hi i), primitivePoly, eval_finsetSum, eval_finsetSum,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [eval_mul, eval_C, eval_pow, eval_X, integral_const_mul, ← Complex.ofReal_pow]
  rw [integral_complex_ofReal, ← intervalIntegral.integral_of_le hab, integral_pow]
  push_cast
  ring

theorem degree_primitive (P : ℂ[X]) :
    (primitivePoly P).natDegree ≤ P.natDegree + 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact mem_range.mp hi

def cellPoly (m : ℕ) (h : ℝ) (P : ℂ[X]) : ℂ[X] :=
  (primitivePoly P).comp ((X - C (m:ℂ)) * C (h:ℂ) + C (h:ℂ)) -
  (primitivePoly P).comp ((X - C (m:ℂ)) * C (h:ℂ))

theorem cellPoly_eval (m : ℕ) {h : ℝ} (hh : 0 < h) (P : ℂ[X]) (j : ℕ) :
    (∫ x in cell h (index m j), P.eval (x:ℂ)) = (cellPoly m h P).eval (j:ℂ) := by
  rw [cell, prim_integral _ _ _ (by linarith), cellPoly, eval_sub, eval_comp, eval_comp]
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, index]
  push_cast
  rfl

theorem degree_cellPoly (m : ℕ) (h : ℝ) (P : ℂ[X]) :
    (cellPoly m h P).natDegree ≤ P.natDegree + 1 := by
  have h₁ : ((X - C (m:ℂ)) * C (h:ℂ)).natDegree ≤ 1 := by
    refine (natDegree_mul_C_le _ _).trans ((natDegree_sub_le _ _).trans ?_)
    simp
  have h₂ : ((X - C (m:ℂ)) * C (h:ℂ) + C (h:ℂ)).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans ?_
    exact max_le h₁ (by simp)
  unfold cellPoly
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_comp_le.trans ?_)
    (natDegree_comp_le.trans ?_))
  · simpa using Nat.mul_le_mul (degree_primitive P) h₂
  · simpa using Nat.mul_le_mul (degree_primitive P) h₁

theorem line_approximation (N κ m : ℕ) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    ∃ P : ℂ[X], P.natDegree ≤ 2 * terms κ 0 + 1 ∧
      ∑ j : Fin N, ‖lineSample m h j -
        (if lower κ 0 m h ≤ j.val ∧ j.val < upper κ 0 m h then P.eval (j.val:ℂ) else 0)‖^2
          ≤ tolerance κ ^ 2 := by
  let P := C (√h:ℂ)⁻¹ * cellPoly m h (linePolynomial κ)
  refine ⟨P, (natDegree_C_mul_le _ _).trans ((degree_cellPoly _ _ _).trans
    (Nat.add_le_add_right ((natDegree_C_mul_le _ _).trans (degree_gaussian κ 0)) 1)), ?_⟩
  refine le_trans (le_of_eq ?_) (line_error N κ m hh hh')
  apply sum_congr rfl
  intro j _
  change ‖lineSample m h j - (if Inside κ 0 m h j then P.eval (j.val:ℂ) else 0)‖^2 = _
  unfold lineApprox linePiece P
  by_cases he : Inside κ 0 m h j
  · simp only [if_pos he, cellPoly_eval m hh, eval_mul, eval_C]
  · simp [he]

def monoPoly (κ u i : ℕ) : ℂ[X] := X^i * gaussianPolynomial κ u

def weight (u i : ℕ) : ℂ :=
  Complex.I^(u-i) * (Nat.choose u i:ℂ) / (Real.sqrt (π * u.factorial) : ℂ)

theorem plane_expansion (κ u : ℕ) (p : ℝ × ℝ) :
    planePolynomial κ u p = ∑ i ∈ range (u+1), weight u i *
      ((monoPoly κ u i).eval (p.1:ℂ) * (monoPoly κ u (u-i)).eval (p.2:ℂ)) := by
  have hc : Complex.mk p.1 p.2 = (p.1:ℂ) + p.2 * Complex.I := by
    apply Complex.ext <;> simp
  rw [planePolynomial, hc, add_pow, Finset.sum_mul, Finset.sum_div]
  apply sum_congr rfl
  intro i _
  simp only [monoPoly, eval_mul, eval_pow, eval_X, weight, mul_pow]
  ring

def component (κ u m : ℕ) (h : ℝ) (i : ℕ) : ℂ[X] :=
  cellPoly m h (monoPoly κ u i)

theorem degree_component (κ u m : ℕ) (h : ℝ) {i : ℕ} (hi : i ≤ u) :
    (component κ u m h i).natDegree ≤ u + 2 * terms κ u + 1 := by
  refine (degree_cellPoly _ _ _).trans (Nat.add_le_add_right
    (natDegree_mul_le.trans ?_) 1)
  rw [natDegree_X_pow]
  exact Nat.add_le_add hi (degree_gaussian κ u)

def expansion (κ u m : ℕ) (h : ℝ) : (ℂ[X])[X] :=
  ∑ i ∈ range (u+1), (component κ u m h i).map C *
    C (C ((h:ℂ)⁻¹ * weight u i) * component κ u m h (u-i))

theorem degree_expansion (κ u m : ℕ) (h : ℝ) :
    (expansion κ u m h).natDegree ≤ u + 2 * terms κ u + 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_mul_C_le _ _).trans
    (natDegree_map_le.trans (degree_component κ u m h (Nat.le_of_lt_succ (mem_range.mp hi))))

theorem degree_coeff (κ u m : ℕ) (h : ℝ) (j : ℕ) :
    ((expansion κ u m h).coeff j).natDegree ≤ u + 2 * terms κ u + 1 := by
  rw [expansion, finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [coeff_mul_C, coeff_map]
  exact (natDegree_C_mul_le _ _).trans
    ((natDegree_C_mul_le _ _).trans (degree_component κ u m h (Nat.sub_le _ _)))

theorem plane_integral (κ u m : ℕ) {h : ℝ} (hh : 0 < h) (j k : ℕ) :
    (h:ℂ)⁻¹ * (∫ p in rectangle m h j k, planePolynomial κ u p) =
      ((expansion κ u m h).eval (C (j:ℂ))).eval (k:ℂ) := by
  have hi (i : ℕ) : IntegrableOn (fun p : ℝ × ℝ => weight u i *
      ((monoPoly κ u i).eval (p.1:ℂ) * (monoPoly κ u (u-i)).eval (p.2:ℂ)))
      (rectangle m h j k) :=
    rect_integrable (continuous_const.mul
      (((monoPoly κ u i).continuous.comp (Complex.continuous_ofReal.comp continuous_fst)).mul
      ((monoPoly κ u (u-i)).continuous.comp (Complex.continuous_ofReal.comp continuous_snd)))) _ _ _ _
  simp_rw [plane_expansion]
  rw [integral_finsetSum _ (fun i _ => hi i), Finset.mul_sum, expansion, eval_finsetSum, eval_finsetSum]
  apply sum_congr rfl
  intro i _
  rw [integral_const_mul, rectangle, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun x : ℝ => (monoPoly κ u i).eval (x:ℂ))
      (fun y : ℝ => (monoPoly κ u (u-i)).eval (y:ℂ)), cellPoly_eval m hh, cellPoly_eval m hh]
  simp only [component, eval_mul, eval_map_apply, eval_C]
  ring

theorem plane_approximation (N κ u m : ℕ) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    ∃ P : (ℂ[X])[X], P.natDegree ≤ u + 2 * terms κ u + 1 ∧
      (∀ i : ℕ, (P.coeff i).natDegree ≤ u + 2 * terms κ u + 1) ∧
      ∑ ij : Fin N × Fin N, ‖planeSample u m h ij.1 ij.2 -
        (if lower κ u m h ≤ ij.1.val ∧ ij.1.val < upper κ u m h ∧
          lower κ u m h ≤ ij.2.val ∧ ij.2.val < upper κ u m h then
          (P.eval (C (ij.1.val:ℂ))).eval (ij.2.val:ℂ) else 0)‖^2 ≤ tolerance κ ^ 2 := by
  refine ⟨expansion κ u m h, degree_expansion _ _ _ _, degree_coeff _ _ _ _, ?_⟩
  refine le_trans (le_of_eq ?_) (plane_error N κ u m hh hh')
  apply sum_congr rfl
  intro ij _
  unfold planeApprox planePiece Inside
  by_cases he : lower κ u m h ≤ ij.1.val ∧ ij.1.val < upper κ u m h ∧
      lower κ u m h ≤ ij.2.val ∧ ij.2.val < upper κ u m h
  · simp only [and_assoc, if_pos he, plane_integral κ u m hh]
  · simp [and_assoc, he]

theorem linear_degree (κ u : ℕ) : u + 2 * terms κ u + 1 ≤ 122 * (κ + u + 3) := by
  unfold terms budget
  omega

end FourierSchur.GridPolynomial

end
end

-- Grid Variance
section

/-! # Finite-grid variance estimates on the plane

A rectangular cell average loses squared norm equal to the local squared
fluctuation. Integrating each of the two path segments separately gives a
bound by the two coordinate derivatives without differentiating any integrals. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Finset
open scoped Real InnerProductSpace
namespace FourierSchur.GridVariance
open FourierSchur.Grid FourierSchur.GridWindow FourierSchur.GridAverages

section Rectangles
variable {h : ℝ} {m j k : ℕ}
variable {f dx dy : ℝ × ℝ → ℂ}

def rectMean (m : ℕ) (h : ℝ) (j k : ℕ) (f : ℝ × ℝ → ℂ) : ℂ :=
  (h^2)⁻¹ • (∫ p in rectangle m h j k, f p)

theorem variance_identity (hh : 0 < h) (hf : Continuous f) (m j k : ℕ) :
    (∫ p in rectangle m h j k, ‖f p - rectMean m h j k f‖^2) =
    (∫ p in rectangle m h j k, ‖f p‖^2) -
      ‖(h:ℂ)⁻¹ * (∫ p in rectangle m h j k, f p)‖^2 := by
  let S := rectangle m h j k
  let c := rectMean m h j k f
  have hi : IntegrableOn f S := rect_integrable hf _ _ _ _
  have h₁ : IntegrableOn (fun _ => ‖c‖^2) S := integrableOn_const (rect_finite m h j k)
  have h₂ : IntegrableOn (fun p => 2 * ⟪c, f p⟫_ℝ) S :=
    (hi.const_inner (𝕜 := ℝ) c).const_mul 2
  have h₃ : IntegrableOn (fun p => ‖f p‖^2) S := rect_integrable (hf.norm.pow 2) _ _ _ _
  change (∫ p in S, ‖f p - c‖^2) = _
  simp_rw [norm_sub_rev (f _) c, norm_sub_sq_real]
  have h₄ : IntegrableOn (fun p => ‖c‖^2 - 2 * ⟪c, f p⟫_ℝ) S := h₁.sub h₂
  rw [integral_add h₄ h₃, integral_sub h₁ h₂, setIntegral_const, integral_const_mul,
    integral_inner hi, smul_eq_mul, show volume.real S = h^2 from rect_volume _ hh _ _]
  unfold c rectMean S
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity), norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hh]
  field_simp
  ring

theorem mean_jensen (hh : 0 < h) (hf : Continuous f) (m j k : ℕ) (p : ℝ × ℝ) :
    h^2 * ‖f p - rectMean m h j k f‖^2 ≤
      ∫ q in rectangle m h j k, ‖f p - f q‖^2 := by
  let S := rectangle m h j k
  have hi : IntegrableOn (fun _ => f p) S := integrableOn_const (rect_finite m h j k)
  have hs := cell_average_error (rect_measurable m h j k) (rect_finite m h j k) hh
    (rect_volume _ hh _ _) hi (rect_integrable hf _ _ _ _)
    (rect_integrable ((continuous_const (y := f p) |>.sub hf).norm.pow 2) _ _ _ _)
    (fun _ _ => le_rfl)
  have he : (h:ℂ)⁻¹ * (∫ _ in S, f p) - (h:ℂ)⁻¹ * (∫ q in S, f q) =
      h • (f p - rectMean m h j k f) := by
    rw [setIntegral_const, show volume.real S = h^2 from rect_volume _ hh _ _]
    unfold rectMean S
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
    have hh₀ : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    field_simp
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hh, mul_pow] at hs
  exact hs

theorem fiber_bound {A B : Set ℝ} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (ha' : volume A ≠ ⊤) (hb' : volume B ≠ ⊤)
    (ha₀ : volume.real A = h) (hb₀ : volume.real B = h)
    {F G : ℝ × ℝ → ℝ} {c : ℝ}
    (hf : Integrable F ((volume.restrict A).prod (volume.restrict B)))
    (hg : Integrable G ((volume.restrict A).prod (volume.restrict B)))
    (he : ∀ x ∈ A, ∀ y ∈ B, F (x,y) ≤ c + 2*h * (∫ t in B, G (x,t))) :
    (∫ p, F p ∂(volume.restrict A).prod (volume.restrict B)) ≤
      h^2*c + 2*h^2 * (∫ p, G p ∂(volume.restrict A).prod (volume.restrict B)) := by
  have hc : IntegrableOn (fun _ => h*c) A := integrableOn_const ha'
  have hi := hg.integral_prod_left.const_mul (2*h^2)
  rw [integral_prod F hf, integral_prod G hg]
  refine le_trans (b := ∫ x in A, h*c + 2*h^2 * (∫ t in B, G (x,t))) ?_ ?_
  · apply integral_mono_ae hf.integral_prod_left (hc.add hi)
    filter_upwards [ae_restrict_mem ha, hf.prod_right_ae] with x hx hx'
    refine (setIntegral_mono_on hx' (integrableOn_const hb') hb (he x hx)).trans_eq ?_
    rw [setIntegral_const, hb₀, smul_eq_mul, Pi.add_apply]
    ring
  · rw [integral_add hc hi, setIntegral_const, ha₀, smul_eq_mul, integral_const_mul]
    exact le_of_eq (by ring)

theorem rect_prod (m : ℕ) (h : ℝ) (j k : ℕ) :
    volume.restrict (rectangle m h j k) =
      (volume.restrict (cell h (index m j))).prod (volume.restrict (cell h (index m k))) := by
  rw [rectangle, Measure.volume_eq_prod, Measure.prod_restrict]

theorem pointwise_variation (hh : 0 < h)
    (hx : Continuous dx) (hy : Continuous dy)
    (hdx : ∀ x y : ℝ, HasDerivAt (fun t => f (t,y)) (dx (x,y)) x)
    (hdy : ∀ x y : ℝ, HasDerivAt (fun t => f (x,t)) (dy (x,y)) y)
    {p q : ℝ × ℝ} (hp : p ∈ rectangle m h j k) (hq : q ∈ rectangle m h j k) :
    ‖f p - f q‖^2 ≤ 2*h * (∫ x in cell h (index m j), ‖dx (x,p.2)‖^2) +
      2*h * (∫ y in cell h (index m k), ‖dy (q.1,y)‖^2) := by
  have hc : Continuous (fun x => dx (x,p.2)) := hx.comp (continuous_id.prodMk continuous_const)
  have hd : Continuous (fun y => dy (q.1,y)) := hy.comp (continuous_const.prodMk continuous_id)
  have h₁ := (pow_le_pow_left₀ (norm_nonneg _)
    (variation hc (fun x => hdx x p.2) hp.1 hq.1) 2).trans
    (norm_integral_sq hh (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      ((hc.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self))
  have h₂ := (pow_le_pow_left₀ (norm_nonneg _)
    (variation hd (hdy q.1) hp.2 hq.2) 2).trans
    (norm_integral_sq hh (hd.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      ((hd.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self))
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub
    (f p) (f (q.1,p.2)) (f q)) 2).trans ?_
  change ‖f p - f (q.1,p.2)‖^2 ≤ h * (∫ x in cell h (index m j), ‖dx (x,p.2)‖^2) at h₁
  change ‖f (q.1,p.2) - f q‖^2 ≤ h * (∫ y in cell h (index m k), ‖dy (q.1,y)‖^2) at h₂
  linarith only [h₁,h₂,sq_nonneg (‖f p - f (q.1,p.2)‖ - ‖f (q.1,p.2) - f q‖)]

theorem fluctuation (hh : 0 < h) (hf : Continuous f)
    (hx : Continuous dx) (hy : Continuous dy)
    (hdx : ∀ x y : ℝ, HasDerivAt (fun t => f (t,y)) (dx (x,y)) x)
    (hdy : ∀ x y : ℝ, HasDerivAt (fun t => f (x,t)) (dy (x,y)) y)
    (m j k : ℕ) :
    (∫ p in rectangle m h j k, ‖f p - rectMean m h j k f‖^2) ≤
      2*h^2 * ((∫ p in rectangle m h j k, ‖dx p‖^2) +
        (∫ p in rectangle m h j k, ‖dy p‖^2)) := by
  let Y := ∫ p in rectangle m h j k, ‖dy p‖^2
  have step (p : ℝ × ℝ) (hp : p ∈ rectangle m h j k) :
      ‖f p - rectMean m h j k f‖^2 ≤
        2*Y + 2*h * (∫ x in cell h (index m j), ‖dx (x,p.2)‖^2) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hh)
    refine (mean_jensen hh hf m j k p).trans ?_
    unfold Y
    rw [rect_prod]
    have hi := rect_integrable ((continuous_const (y := f p) |>.sub hf).norm.pow 2) m h j k
    have hg := rect_integrable (hy.norm.pow 2) m h j k
    rw [IntegrableOn, rect_prod] at hi hg
    refine (fiber_bound measurableSet_Ioc measurableSet_Ioc
      measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne (interval_volume _ hh) (interval_volume _ hh)
      hi hg (c := 2*h * (∫ x in cell h (index m j), ‖dx (x,p.2)‖^2))
      (fun x hx' y hy' => pointwise_variation hh hx hy hdx hdy hp ⟨hx',hy'⟩)).trans_eq ?_
    simp only [Pi.pow_apply, cell]
    ring
  have hi := rect_integrable ((hf.sub (continuous_const (y := rectMean m h j k f))).norm.pow 2)
    m h j k
  have hg := rect_integrable (hx.norm.pow 2) m h j k
  rw [IntegrableOn, rect_prod] at hi hg
  have ht := fiber_bound measurableSet_Ioc measurableSet_Ioc measure_Ioc_lt_top.ne
    measure_Ioc_lt_top.ne (interval_volume _ hh) (interval_volume _ hh)
    hi.swap hg.swap (c := 2*Y) (fun y hy' x hx' => step (x,y) ⟨hx',hy'⟩)
  simp only [Function.comp_def, integral_prod_swap] at ht
  unfold Y at ht
  rw [rect_prod] at ht ⊢
  exact ht.trans_eq (by simp only [Pi.pow_apply, cell]; ring)

end Rectangles

end FourierSchur.GridVariance

end
end

-- Transport Rectangles
section

/-! Sums over disjoint rectangles, including skew-adjoint multiples.
Only nested commutators on a single rectangle survive the expansion. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TransportRectangles
open TransportBracket Collective
variable {S I R J : Type} [Fintype S] [Fintype I] [Ring R] [Algebra ℂ R]
  {E : S → I → I → R} {δ : ℂ}

def Piece (E : S → I → I → R) (δ : ℂ) (P : Finset S) (A : Set I) (x : R) : Prop :=
  ∃ (p q : S → ℂ) (a b : I → ℂ) (c : ℂ), Signed p ∧ Signed q ∧
    (∀ i, p i * q i = 0) ∧ Small a ∧ Small b ∧ ‖c‖ ≤ 1 ∧
    (∀ i ∉ P, p i = 0 ∧ q i = 0) ∧ (∀ i ∉ A, a i = 0 ∧ b i = 0) ∧
    x = c • ham E δ p q a b

theorem scale {x : R} (hx : Generator E δ x) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    Generator E δ (t • x) := by
  have h := Generator.average (x := fun _ : Unit => x) (t := fun _ => t)
    (by simpa using ht) (fun _ => hx)
  simpa using h

theorem generator {P : Finset S} {A : Set I} {x : R} (h : Piece E δ P A x) :
    Generator E δ x := by
  obtain ⟨p,q,a,b,c,hp,hq,hd,ha,hb,hc,_,_,rfl⟩ := h
  exact scale (.pair hp hq hd ha hb) hc

theorem restrict_mask {P : Finset S} {p : S → ℂ} (hp : ∀ i ∉ P, p i = 0)
    {F : S → I → I → R} (he : ∀ i ∈ P, E i = F i) :
    mask E Finset.univ p = mask F Finset.univ p := by
  funext i j
  unfold mask
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ P
  · rw [he a ha]
  · rw [hp a ha,zero_smul,zero_smul]

theorem restrict {P : Finset S} {A : Set I} {x : R} (h : Piece E δ P A x)
    {F : S → I → I → R} (he : ∀ i ∈ P, E i = F i) :
    Generator F δ x := by
  obtain ⟨p,q,a,b,c,hp,hq,hd,ha,hb,hc,hs,_,h⟩ := h
  rw [h,ham,restrict_mask (p := p) (fun i hi => (hs i hi).1) he,
    restrict_mask (p := q) (fun i hi => (hs i hi).2) he]
  exact scale (.pair hp hq hd ha hb) hc

theorem commute [DecidableEq I] (hE : Laws E)
    {P Q : Finset S} {A B : Set I} {x y : R}
    (hd : Disjoint ((P : Set S) ×ˢ A) ((Q : Set S) ×ˢ B))
    (h : Piece E δ P A x) (g : Piece E δ Q B y) : Commute x y := by
  obtain ⟨p,q,a,b,c,_,_,_,_,_,_,hp,ha,rfl⟩ := h
  obtain ⟨u,v,l,r,t,_,_,_,_,_,_,hu,hl,rfl⟩ := g
  have he := CombCommute.disjoint_rectangles hE δ δ hp hu ha hl hd
  exact sub_eq_zero.mp (show bracket _ _ = 0 by
    rw [bracket_scales,bracket,he.eq,sub_self,smul_zero])

variable [Fintype J]

def Group (E : S → I → I → R) (δ : ℂ) (P : J → Finset S) (A : J → Set I)
    (x : R) : Prop :=
  ∃ f : J → R, (∀ j, Piece E δ (P j) (A j) (f j)) ∧ x = ∑ j, f j

def partitioned (P : J → Finset S) (A : J → Set I) : Prop :=
  ∀ i j, i ≠ j → Disjoint ((P i : Set S) ×ˢ A i) ((P j : Set S) ×ˢ A j)

omit [Algebra ℂ R] in
theorem commute_nested {x y : R} (h : Commute y x)
    (l : List R) (hl : ∀ z ∈ l, Commute y z) : Commute y (nested x l) := by
  induction l with
  | nil => exact h
  | cons z l ih =>
    have hz := hl z (List.mem_cons_self ..)
    have he := ih fun u hu => hl u (List.mem_cons_of_mem _ hu)
    exact (hz.mul_right he).sub_right (he.mul_right hz)

omit [Algebra ℂ R] in
theorem diagonal_bracket (x y : J → R) (h : ∀ i j, i ≠ j → Commute (x i) (y j)) :
    bracket (∑ i, x i) (∑ j, y j) = ∑ i, bracket (x i) (y i) := by
  rw [bracket_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bracket_sum_right, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  exact fun j _ hji => sub_eq_zero.mpr (h i j hji.symm)

theorem regroup [DecidableEq I] (hE : Laws E)
    {P : J → Finset S} {A : J → Set I} (hd : partitioned P A)
    {x : R} (hx : Group E δ P A x) (l : List R) (hl : ∀ y ∈ l, Group E δ P A y) :
    ∃ (f : J → R) (L : J → List R),
      (∀ j, Piece E δ (P j) (A j) (f j)) ∧
      (∀ j y, y ∈ L j → Piece E δ (P j) (A j) y) ∧
      (∀ j, (L j).length = l.length) ∧ nested x l = ∑ j, nested (f j) (L j) := by
  induction l with
  | nil =>
    obtain ⟨f,hf,rfl⟩ := hx
    exact ⟨f, fun _ => [], hf, by simp, fun j => rfl, rfl⟩
  | cons z l ih =>
    obtain ⟨g,hg,rfl⟩ := hl z (List.mem_cons_self ..)
    obtain ⟨f,L,hf,hL,he,hs⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    refine ⟨f,fun j => g j :: L j,hf,?_,fun j => congrArg Nat.succ (he j),?_⟩
    · intro j y hy
      rcases List.mem_cons.mp hy with rfl|h
      · exact hg j
      · exact hL j y h
    · change bracket _ (nested x l) = _
      rw [hs,diagonal_bracket]
      · rfl
      · exact fun i j hij =>
          commute_nested (commute hE (hd i j hij) (hg i) (hf j)) _
            (fun y hy => commute hE (hd i j hij) (hg i) (hL j y hy))

end FourierSchur.TransportRectangles

end
end

-- Exterior Power Moment Sites
section

/-! The simultaneous signed occupation register has one factor at each
(array,group,copy). Each collective entry acts on the r factors of a single
(array,group) pair, with the normalization used in I.1. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.ExteriorPowerMoment
open Transfer Finset
open scoped Classical

abbrev States (κ : Type) (N : ℕ) := (κ → Finset (Fin N)) → ℂ
variable {κ : Type} [DecidableEq κ] {N : ℕ}

def site (i : κ) (A : End (Test N)) : End (States κ N) where
  toFun f x := A (fun J => f (Function.update x i J)) (x i)
  map_add' f g := by
    funext x
    exact congrFun (A.map_add (fun J => f (Function.update x i J))
      (fun J => g (Function.update x i J))) (x i)
  map_smul' c f := by
    funext x
    exact congrFun (A.map_smul c (fun J => f (Function.update x i J))) (x i)

theorem site_apply (i : κ) (A : End (Test N)) (f : States κ N) (x) :
    site i A f x = A (fun J => f (Function.update x i J)) (x i) := rfl

theorem site_mul (i : κ) (A B : End (Test N)) :
    site i A * site i B = site i (A * B) := by
  apply LinearMap.ext
  intro f
  funext x
  simp only [Module.End.mul_apply,site_apply,Function.update_self,Function.update_idem]

theorem site_sub (i : κ) (A B : End (Test N)) :
    site i A - site i B = site i (A - B) := rfl

theorem site_zero (i : κ) : site (N := N) i 0 = 0 := rfl

theorem site_E (i : κ) (u v : Fin N) (f : States κ N) (x) :
    site i (E u v) f x =
      if v ∈ x i then signAt v (x i) * (if u ∈ (x i).erase v then 0
        else signAt u ((x i).erase v) * f (Function.update x i (insert u ((x i).erase v))))
      else 0 := rfl

theorem distant {i j : κ} (h : i ≠ j) (u v a b : Fin N) :
    site i (E u v) * site j (E a b) = site j (E a b) * site i (E u v) := by
  apply LinearMap.ext
  intro f
  funext x
  simp only [Module.End.mul_apply,site_E,Function.update_of_ne h,Function.update_of_ne h.symm,
    Function.update_comm h]
  split_ifs <;> ring

theorem site_lie (i j : κ) (u v a b : Fin N) :
    site i (E u v) * site j (E a b) - site j (E a b) * site i (E u v) =
      if i = j then (if u = b then site i (E a v) else 0) -
        (if a = v then site i (E u b) else 0) else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl,site_mul,site_mul,site_sub,lie]
    rw [← site_sub]
    split_ifs <;> simp only [site_zero]
  · rw [distant h,sub_self,if_neg h]

variable {G : Type} [DecidableEq G]

def total (r : ℕ) (g : G) (u v : Fin N) : End (States (G × Fin r) N) :=
  ∑ t : Fin r, site (g,t) (E u v)

def entry (r : ℕ) (g : G) (u v : Fin N) : End (States (G × Fin r) N) :=
  (r : ℂ)⁻¹ • total r g u v

theorem total_lie (r : ℕ) (g h : G) (u v a b : Fin N) :
    total r g u v * total r h a b - total r h a b * total r g u v =
      (if g = h ∧ u = b then total r h a v else 0) -
        (if g = h ∧ a = v then total r h u b else 0) := by
  unfold total
  conv_lhs => rhs; rw [mul_sum]
  rw [sum_mul,← sum_sub_distrib]
  simp only [mul_sum,sum_mul,← sum_sub_distrib,site_lie,Prod.mk.injEq]
  by_cases he : g = h
  · subst g
    simp only [true_and,sum_ite_eq,mem_univ,if_true,sum_sub_distrib]
    split_ifs <;> simp
  · simp [he]

theorem entry_lie (r : ℕ) (g h : G) (u v a b : Fin N) :
    entry r g u v * entry r h a b - entry r h a b * entry r g u v =
      (r : ℂ)⁻¹ • ((if g = h ∧ u = b then entry r h a v else 0) -
        (if g = h ∧ a = v then entry r h u b else 0)) := by
  unfold entry
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm]
  have aux := congrArg (fun U : End (States (G × Fin r) N) => (r : ℂ)⁻¹ • (r : ℂ)⁻¹ • U) (total_lie r g h u v a b)
  split_ifs at aux ⊢ <;> simpa only [smul_sub,smul_zero] using aux

end FourierSchur.ExteriorPowerMoment

end
end

-- Twist Flat Defect
section

/-! # F.2. Uniform first-order estimates on a compact transverse interval -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistFlat
open Set Filter
open scoped Topology

variable {A : Type*} [CStarAlgebra A]
variable {I J K : Set ℝ} {x y t : ℝ}

theorem slice {F : ℝ → ℝ → A} (hf : ContinuousOn (Function.uncurry F) (I ×ˢ J))
    (hx : x ∈ I) :
    ContinuousOn (fun p : ℝ × ℝ => F x p.2) (I ×ˢ J) :=
  hf.comp (s := I ×ˢ J) (f := fun p : ℝ × ℝ => (x,p.2)) (continuous_const.prodMk continuous_snd).continuousOn
    (fun _ h => ⟨hx,h.2⟩)

def defect (F G H : ℝ → ℝ → A) (x y t : ℝ) : A :=
  F x t - F y t + (y-x) • (H x t + (F x t - F y t) * G x t)

def defectD (F G H : ℝ → ℝ → A) (x y t : ℝ) : A :=
  -H y t + ((y-x) • (-H y t * G x t) + (H x t + (F x t - F y t) * G x t))

variable {F G H : ℝ → ℝ → A}

theorem defect_deriv (x : ℝ) (h : HasDerivAt (fun r => F r t) (H y t) y) :
    HasDerivAt (fun r => defect F G H x r t) (defectD F G H x y t) y := by
  have hF := h.const_sub (F x t)
  have hd := hF.add (((hasDerivAt_id' y).sub_const x).smul
    ((hF.mul_const (G x t)).const_add (H x t)))
  rw [one_smul] at hd
  exact hd

theorem defect_continuous (hx : x ∈ I)
    (hf : ContinuousOn (Function.uncurry F) (I ×ˢ J))
    (hg : ContinuousOn (Function.uncurry G) (I ×ˢ J))
    (hh : ContinuousOn (Function.uncurry H) (I ×ˢ J)) :
    ContinuousOn (Function.uncurry (defectD F G H x)) (I ×ˢ J) :=
  hh.neg.add (((continuous_fst.continuousOn.sub continuousOn_const).smul
    (hh.neg.mul (slice hg hx))).add
      ((slice hh hx).add (((slice hf hx).sub hf).mul (slice hg hx))))

theorem uniform_deriv (hoi : IsOpen I) (hoj : IsOpen J) (hx : x ∈ I)
    (hK : IsCompact K) (hKJ : K ⊆ J)
    (P Q : ℝ → ℝ → A)
    (hq : ContinuousOn (Function.uncurry Q) (I ×ˢ J))
    (hd : ∀ y ∈ I, ∀ t ∈ K, HasDerivAt (fun r => P r t) (Q y t) y)
    (h0 : ∀ t ∈ K, P x t = 0 ∧ Q x t = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ K, ‖P y t‖ ≤ ε * ‖y-x‖ := by
  let S := (I ×ˢ J) ∩ (fun z : ℝ × ℝ => ‖Q z.1 z.2‖) ⁻¹' Iio ε
  have hs : IsOpen S := hq.norm.isOpen_inter_preimage (hoi.prod hoj) isOpen_Iio
  have hsub : ({x} : Set ℝ) ×ˢ K ⊆ S := by
    rintro ⟨u,v⟩ ⟨(rfl : u = x),hv⟩
    refine ⟨⟨hx,hKJ hv⟩,?_⟩
    change ‖Q _ v‖ < ε
    rw [(h0 v hv).2,norm_zero]
    exact hε
  obtain ⟨L,T,hL,_,hxl,hkt,hlt⟩ := generalized_tube_lemma isCompact_singleton hK hs hsub
  obtain ⟨a,b,hx',hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hL.mem_nhds (hxl (mem_singleton x)))
  filter_upwards [isOpen_Ioo.mem_nhds hx'] with y hy
  intro t ht
  have h (z : ℝ) (hz : z ∈ Ioo a b) : z ∈ I ∧ ‖Q z t‖ ≤ ε := by
    have hzt : (z,t) ∈ S := hlt ⟨hab hz,hkt ht⟩
    exact ⟨hzt.1.1,le_of_lt hzt.2⟩
  have e := (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => P z t) (f' := fun z => Q z t)
    (fun z hz => (hd z (h z hz).1 t ht).hasDerivWithinAt) (fun z hz => (h z hz).2) hx' hy
  simpa only [(h0 t ht).1,sub_zero] using e

theorem defect_small (hoi : IsOpen I) (hoj : IsOpen J) (hx : x ∈ I)
    (hK : IsCompact K) (hKJ : K ⊆ J)
    (hf : ContinuousOn (Function.uncurry F) (I ×ˢ J))
    (hg : ContinuousOn (Function.uncurry G) (I ×ˢ J))
    (hh : ContinuousOn (Function.uncurry H) (I ×ˢ J))
    (hd : ∀ y ∈ I, ∀ t ∈ J, HasDerivAt (fun r => F r t) (H y t) y)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ K, ‖defect F G H x y t‖ ≤ ε * ‖y-x‖ :=
  uniform_deriv hoi hoj hx hK hKJ _ _ (defect_continuous hx hf hg hh)
    (fun y hy t ht => defect_deriv x (hd y hy t (hKJ ht)))
    (fun t _ => by simp [defect,defectD]) hε

end FourierSchur.TwistFlat

end
end

-- Twist Near
section

/-! # Norm estimates for the path comparisons in Lemma F.2 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistNear

open Filter Topology Set
open FourierSchur.Connection FourierSchur.Infinity

variable {A : Type*} [CStarAlgebra A] {f g h k : ℝ → A} {X Y : A}

def UnitPath (f : ℝ → A) : Prop := ∀ᶠ t in atTop, f t ∈ unitary A

structure Near (f g : ℝ → A) : Prop where
  left : UnitPath f
  right : UnitPath g
  small : Tendsto (fun t => f t - g t) atTop (𝓝 0)

theorem UnitPath.const (hx : X ∈ unitary A) : UnitPath (fun _ => X) :=
  Eventually.of_forall fun _ => hx

theorem UnitPath.mul (hf : UnitPath f) (hg : UnitPath g) : UnitPath (fun t => f t * g t) :=
  (hf.and hg).mono fun _ h => (unitary A).mul_mem h.1 h.2

theorem UnitPath.star (hf : UnitPath f) : UnitPath (fun t => star (f t)) :=
  hf.mono fun _ h => Unitary.star_mem h

theorem Near.refl (hf : UnitPath f) : Near f f :=
  ⟨hf,hf,by simpa using (tendsto_const_nhds (x:=(0:A)) (f:=atTop (α:=ℝ)))⟩

theorem Near.const (hx : X ∈ unitary A) : Near (fun _ => X) (fun _ => X) :=
  Near.refl (UnitPath.const hx)

theorem Near.limit (hf : UnitPath f) (hx : X ∈ unitary A) (ht : Tendsto f atTop (𝓝 X)) :
    Near f (fun _ => X) := by
  exact ⟨hf,UnitPath.const hx,by simpa using ht.sub (tendsto_const_nhds (x:=X))⟩

theorem Near.eq (h : Near (fun _ => X) (fun _ => Y)) : X = Y :=
  sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h.small)

theorem Near.congr (ha : Near f g) (hh : f =ᶠ[atTop] h) (hk : g =ᶠ[atTop] k) : Near h k := by
  refine ⟨(ha.left.and hh).mono (fun _ hi => hi.2 ▸ hi.1),
    (ha.right.and hk).mono (fun _ hi => hi.2 ▸ hi.1),ha.small.congr' ?_⟩
  filter_upwards [hh,hk] with t hh' hk'
  rw [hh',hk']

theorem Near.symm (ha : Near f g) : Near g f := by
  exact ⟨ha.right,ha.left,by simpa using ha.small.neg⟩

theorem Near.trans (ha : Near f g) (hb : Near g h) : Near f h :=
  ⟨ha.left,hb.right,by simpa using ha.small.add hb.small⟩

theorem Near.star (ha : Near f g) : Near (fun t => star (f t)) (fun t => star (g t)) :=
  ⟨ha.left.star,ha.right.star,by simpa [star_sub] using ha.small.star⟩

theorem Near.mul (ha : Near f g) (hb : Near h k) :
    Near (fun t => f t * h t) (fun t => g t * k t) := by
  refine ⟨ha.left.mul hb.left,ha.right.mul hb.right,?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := (tendsto_zero_iff_norm_tendsto_zero.mp ha.small).add
    (tendsto_zero_iff_norm_tendsto_zero.mp hb.small)
  rw [zero_add] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [ha.right,hb.left] with t hg hh
  have he : f t * h t - g t * k t = (f t-g t) * h t + g t * (h t-k t) := by
    rw [sub_mul,mul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans_eq ?_
  rw [CStarRing.norm_mul_mem_unitary _ hh,CStarRing.norm_mem_unitary_mul _ hg]

theorem Near.bound (hf : UnitPath f) (hg : UnitPath g) (C : ℝ)
    (he : ∀ᶠ t in atTop, ‖f t - g t‖ ≤ C*t⁻¹) : Near f g := by
  refine ⟨hf,hg,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) he
    (by simpa using (tendsto_const_nhds (x:=C)).mul (tendsto_inv_atTop_zero (𝕜:=ℝ)))

theorem frame_units (hx : star X = -X) (a : ℝ → ℝ) : UnitPath (fun t => frame X (a t)) :=
  Eventually.of_forall fun _ => frame_unitary X hx _

def seg (U : ℝ → A) (a b : ℝ) : A := U b * star (U a)

theorem seg_unit {U : ℝ → A} {a b : ℝ} (ha : U a ∈ unitary A) (hb : U b ∈ unitary A) :
    seg U a b ∈ unitary A := (unitary A).mul_mem hb (Unitary.star_mem ha)

theorem seg_star (U : ℝ → A) (a b : ℝ) : star (seg U a b) = seg U b a := by
  rw [seg,star_mul,star_star,seg]

theorem seg_split {U : ℝ → A} {c : ℝ} (hc : U c ∈ unitary A) (a b : ℝ) :
    seg U c b * seg U a c = seg U a b := by
  rw [seg,seg,seg,mul_assoc,← mul_assoc (star (U c)),(Unitary.mem_iff.mp hc).1,one_mul]

theorem seg_dist {U V : ℝ → A} {a b : ℝ} (ha : U a ∈ unitary A) (hb : V b ∈ unitary A) :
    ‖seg U a b - seg V a b‖ = ‖star (V b)*U b - star (V a)*U a‖ := by
  rw [← CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hb),
    ← CStarRing.norm_mul_mem_unitary _ ha,seg,seg,mul_sub,sub_mul,
    mul_assoc,← mul_assoc (star (V b)) (V b),(Unitary.mem_iff.mp hb).1,one_mul]
  simp only [mul_assoc,(Unitary.mem_iff.mp ha).1,mul_one]

end FourierSchur.TwistNear

end
end

-- Phase Log Line
section

/-!
# The holomorphic line in Lemma 6.4

The hypotheses are expressed using the matrix family from 6.3 and the
growth and holomorphy from F.4. No continuous choice of eigenphase is
required. Continuity of the real output column removes the square-root
ambiguity of the scalar quadratic form.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PhaseLogLine
open Transport PhaseLog PhaseLogBounds Set Matrix Finset
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K M : ℝ}
  {S : ℂ → Matrix ι ι ℂ} {v : ι → ℂ} {w : ℝ → ι → ℂ}

structure AnalyticPath (K M : ℝ) (S : ℂ → Matrix ι ι ℂ) : Prop where
  entries : ∀ i j, DifferentiableOn ℂ (fun z => S z i j) (Ω K)
  growth : ∀ z ∈ Ω K, ∀ u : ι → ℂ, (∑ i, ‖u i‖^2) = 1 →
    (∑ i, ‖((S z) *ᵥ u) i‖^2) ≤ Real.exp M
  isometry : ∀ a ∈ Icc (-1:ℝ) 0, (S a)ᴴ * S a = 1
  zero : S 0 = 1

structure Line (S : ℂ → Matrix ι ι ℂ) (v : ι → ℂ) (w : ℝ → ι → ℂ) : Prop where
  start : w 0 = v
  continuous : ContinuousOn w (Icc (-1:ℝ) 0)
  real : ∀ a ∈ Icc (-1:ℝ) 0, star (w a) = w a
  normal : ∀ a ∈ Icc (-1:ℝ) 0, (∑ i, ‖w a i‖^2) = 1
  lines : ∀ a ∈ Icc (-1:ℝ) 0, ∃ c : ℂ, ‖c‖ = 1 ∧ (S a) *ᵥ v = c • w a

def quadratic (S : ℂ → Matrix ι ι ℂ) (v : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ i, ((S z *ᵥ v) i)^2

def overlap (S : ℂ → Matrix ι ι ℂ) (v : ι → ℂ) (w : ℝ → ι → ℂ) (a : ℝ) : ℂ :=
  ∑ i, w a i * (S a *ᵥ v) i

theorem action_diff (h : AnalyticPath K M S) (v : ι → ℂ) (i : ι) :
    DifferentiableOn ℂ (fun z => (S z *ᵥ v) i) (Ω K) := by
  simp only [mulVec,dotProduct]
  exact DifferentiableOn.fun_sum fun j _ => (h.entries i j).mul_const _

theorem quadratic_diff (h : AnalyticPath K M S) (v : ι → ℂ) :
    DifferentiableOn ℂ (quadratic S v) (Ω K) := by
  exact DifferentiableOn.fun_sum fun i _ => (action_diff h v i).pow 2

theorem quadratic_growth (h : AnalyticPath K M S) (hv : (∑ i, ‖v i‖^2) = 1) :
    ∀ z ∈ Ω K, ‖quadratic S v z‖ ≤ Real.exp M := by
  intro z hz
  apply (norm_sum_le _ _).trans
  simpa only [norm_pow] using h.growth z hz v hv

omit [DecidableEq ι] in
theorem Line.squares (g : Line S v w) {a : ℝ} (ha : a ∈ Icc (-1:ℝ) 0) :
    (∑ i, w a i ^ 2) = 1 := by
  calc
    _ = ∑ i, (↑(‖w a i‖^2) : ℂ) := by
      refine sum_congr rfl fun i _ => ?_
      have hr : conj (w a i) = w a i := congrFun (g.real a ha) i
      rw [Complex.ofReal_pow, ← Complex.conj_mul',hr,sq]
    _ = _ := by rw [← Complex.ofReal_sum,g.normal a ha,Complex.ofReal_one]

omit [DecidableEq ι] in
theorem Line.base_real (g : Line S v w) : star v = v := by
  rw [← g.start]
  exact g.real 0 (by simp)

omit [DecidableEq ι] in
theorem Line.base_normal (g : Line S v w) : (∑ i, ‖v i‖^2) = 1 := by
  rw [← g.start]
  exact g.normal 0 (by simp)

theorem quadratic_base (h : AnalyticPath K M S) (g : Line S v w) : quadratic S v 0 = 1 := by
  rw [quadratic,h.zero,one_mulVec,← g.start]
  exact g.squares (by simp)

omit [DecidableEq ι] in
theorem Line.doubled (g : Line S v w) {a : ℝ} (ha : a ∈ Icc (-1:ℝ) 0)
    {c : ℂ} (hc : S a *ᵥ v = c • w a) : quadratic S v a = c^2 := by
  simp only [quadratic,hc,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum,g.squares ha,mul_one]

omit [DecidableEq ι] in
theorem Line.scalar (g : Line S v w) {a : ℝ} (ha : a ∈ Icc (-1:ℝ) 0)
    {c : ℂ} (hc : S a *ᵥ v = c • w a) : overlap S v w a = c := by
  simp only [overlap,hc,Pi.smul_apply,smul_eq_mul]
  calc
    _ = ∑ i, c * w a i ^ 2 := sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [← mul_sum,g.squares ha,mul_one]

omit [DecidableEq ι] in
theorem Line.unit_modulus (g : Line S v w) : ∀ a ∈ Icc (-1:ℝ) 0, ‖quadratic S v a‖ = 1 := by
  intro a ha
  obtain ⟨c,hc,he⟩ := g.lines a ha
  rw [g.doubled ha he,norm_pow,hc,one_pow]

theorem overlap_continuous (hK : 0 < K) (h : AnalyticPath K M S) (g : Line S v w) :
    ContinuousOn (overlap S v w) (Icc (-1:ℝ) 0) := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  exact ((continuous_apply i).comp_continuousOn g.continuous).mul
    ((action_diff h v i).continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun _ ha => omega_real hK ha)

theorem same_root {f g : ℝ → ℂ} (hc : ContinuousOn f (Icc (-1:ℝ) 0))
    (hd : ContinuousOn g (Icc (-1:ℝ) 0)) (h₀ : f 0 = g 0)
    (hn : ∀ a ∈ Icc (-1:ℝ) 0, g a ≠ 0)
    (he : ∀ a ∈ Icc (-1:ℝ) 0, f a ^ 2 = g a ^ 2) :
    EqOn f g (Icc (-1:ℝ) 0) := by
  let P := fun t => (f t / g t + 1) / 2
  have hp : ContinuousOn P (Icc (-1:ℝ) 0) :=
    ((hc.div hd hn).add continuousOn_const).div_const _
  have hid (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 0) : P t * P t = P t := by
    have hx : (f t / g t)^2 = 1 := by
      rw [div_pow,he t ht,div_self (pow_ne_zero _ (hn t ht))]
    unfold P
    linear_combination hx / 4
  have hz : P 0 = 1 := by
    unfold P
    rw [h₀,div_self (hn 0 (by simp))]
    norm_num
  intro a ha
  have hx := prefix_identity isPreconnected_Icc P hp hid (by simp : (0:ℝ) ∈ Icc (-1:ℝ) 0) ha hz
  unfold P at hx
  have ht : f a / g a = 1 := by linear_combination 2 * hx
  exact (div_eq_one_iff_eq (hn _ ha)).mp ht

theorem line_phase (hK : 0 < K) (h : AnalyticPath K M S) (g : Line S v w) :
    ∃ L, Branch K M (quadratic S v) L ∧
      ∀ a ∈ Icc (-1:ℝ) 0, S a *ᵥ v = cis (phase L a) • w a := by
  obtain ⟨L,hL⟩ := branch hK (quadratic_diff h v) (quadratic_base h g)
    g.unit_modulus (quadratic_growth h g.base_normal)
  refine ⟨L,hL,?_⟩
  have hc : ContinuousOn (fun a => cis (phase L a)) (Icc (-1:ℝ) 0) := by
    exact Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn (hL.phase_continuous hK)).mul continuousOn_const)
  have he : EqOn (overlap S v w) (fun a => cis (phase L a)) (Icc (-1:ℝ) 0) := by
    refine same_root (overlap_continuous hK h g) hc ?_ (fun _ _ => Complex.exp_ne_zero _) ?_
    · simp only [hL.phase_zero,cis,Complex.ofReal_zero,zero_mul,Complex.exp_zero]
      exact g.scalar (a := 0) (by simp) (by simp [h.zero,g.start])
    · intro a ha
      obtain ⟨c,_,hs⟩ := g.lines a ha
      rw [g.scalar ha hs,hL.phase_value hK a ha,g.doubled ha hs]
  intro a ha
  obtain ⟨c,_,hs⟩ := g.lines a ha
  rw [hs,← show overlap S v w a = cis (phase L a) from he ha, g.scalar ha hs]

end FourierSchur.PhaseLogLine

end
end
