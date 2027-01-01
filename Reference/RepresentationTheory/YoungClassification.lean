import Reference.Foundations.GateBounds
import Mathlib.LinearAlgebra.Dual.Lemmas
import Reference.Uniformity.ReversibleEvaluation
import Reference.Discretization.GridGroverInput
import Reference.QueryCircuits.QueryKeyBase
import Reference.Synthesis.DenseLibrary
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Data.Nat.Log
import Reference.Discretization.GridCutoffKernel
import Reference.Fourier.BinaryTransform
import Mathlib.Data.Nat.Choose.Sum
import Reference.Uniformity.GeneratedCircuits
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Reference.Interactions.TwoGroupLaplacian
import Mathlib.Algebra.BigOperators.Module
import Reference.Interactions.PhaseLogBounds

-- Young Classification
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ∑ g, φ (σ g⁻¹ v) * complexify R.rho s g U T := by sorry

/-- Every complex irreducible is equivalent to a Young summand. This follows
from inversion by testing rank-one maps against a nonzero matrix coefficient. -/
theorem classification [σ.IsIrreducible] : ∃ s : Shape k, Nonempty (σ.Equiv (Y R s)) := by sorry

theorem exhaustive : Exhaustive (complexify R.rho) := by sorry

end Classification

end FourierSchur.YoungClassification

end
end

-- SK Decompose Spectral
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
Reduction of the small special-unitary problem to the two-coordinate
problem, with explicit dimension and the last coordinate as pivot.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKDecompose
open Model

variable {n : ℕ}

theorem dimension (n : ℕ) : Module.finrank ℂ (Space n) = 2^n := by sorry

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
      ∀ x, ‖x‖ = 1 → ‖U x - run l x‖ ≤ (↑(2^n-1 : ℕ) : ℝ) * (100*δ^3) := by sorry

theorem widen {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (↑(2^n-1 : ℕ) : ℝ) * (100*δ^3) ≤ (2:ℝ)^n * 100 * δ^3 := by sorry

end FourierSchur.SKDecompose

end
end

-- Uniform Digit Coin
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    join x y = join x' y' ↔ x = x' ∧ y = y' := by sorry

theorem join_surj (s : Bits (n+a)) : ∃ x y, join (n := n) (m := a) x y = s := by sorry

def coin (n : ℕ) : Gate (n+1) := ⟨1,.inl rfl,n,last n,hadamard⟩

theorem coin_at (ψ : Space (n+1)) (i : Bits n) (t : Bits 1) :
    (coin n).act ψ (join i t) =
      (ψ (join i (oneBit false)) + (-1:ℂ)^(t 0).toNat * ψ (join i (oneBit true))) /
        (Real.sqrt 2 : ℂ) := by sorry

theorem coin_basis (i : Bits n) (t : Bits 1) :
    split (flat n 1) ((coin n).act (ket (join i (zeros 1)))) t =
      (Real.sqrt 2 : ℂ)⁻¹ • ket i := by sorry

/-- Positive coherent averaging of two circuits, including their phases. -/
theorem average (c d : Circuit n) (hc : c.length ≤ k) (hd : d.length ≤ k) :
    ∃ u : Circuit (n+1), u.length ≤ 44*k+2 ∧
      ∀ i j : Bits n, run u (ket (join i (zeros 1))) (join j (zeros 1)) =
        (run c (ket i) j + run d (ket i) j) / 2 := by sorry

theorem pad_at (x : Bits n) (a : ℕ) (i : Fin (n+a)) :
    join x (zeros a) i = if h : i.val < n then x ⟨i.val,h⟩ else false := by sorry

theorem pad_succ (x : Bits n) (a : ℕ) :
    join x (zeros (a+1)) = join (join x (zeros a)) (zeros 1) := by sorry

end FourierSchur.UniformDigitCoin

end
end

-- MPS Compression
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem packed_trivial (ψ : Space n) : Packed (flat n 0) ψ := by sorry

theorem pack_origin (e : Layout n k a) :
    pack e (zeroBits a) (zeroBits k) = zeroBits n := by sorry

theorem pack_origin_iff (e : Layout n k a) (t : Bits a) (x : Bits k) :
    pack e t x = zeroBits n ↔ t = zeroBits a ∧ x = zeroBits k := by sorry

theorem packed_norm (e : Layout n k a) (ψ : Space n) (h : Packed e ψ) :
    ‖split e ψ (zeroBits a)‖ = ‖ψ‖ := by sorry

theorem unpack_origin (e : Layout n k a) (ψ : Space n) (h : Packed e ψ)
    (h₀ : split e ψ (zeroBits a) = ket (zeroBits k)) : ψ = ket (zeroBits n) := by sorry

theorem cell_split (f : ℕ → ℂ) (m j : ℕ) (t : Bits 1) :
    split (flat m 1) (cell f (m+1) j) t = cell f m ((t 0).toNat + 2*j) := by sorry

/-- A rank bound gives an isometric embedding into the live register. -/
theorem small_isometry (K : Submodule ℂ (Space n)) (hK : finrank ℂ K ≤ 2^b) :
    Nonempty (K →ₗᵢ[ℂ] Space b) := by sorry

theorem compress_one (K : Submodule ℂ (Space (b+1))) (hK : finrank ℂ K ≤ 2^b) :
    ∃ U : UnitaryOn (b+1), ∀ v ∈ K, Packed (flat b 1) (U v) := by sorry

theorem rotate_one (x : Space n) (hx : ‖x‖ = 1) :
    ∃ U : UnitaryOn n, U x = ket (zeroBits n) := by sorry

theorem pack_last (u : Bits a) (t : Bits 1) :
    pack (last a) u t = pack (flat a 1) t u := by sorry

/-- Add the new high bit to the live register. -/
def incoming (e : Layout m b a) : Layout (m+1) (b+1) a :=
  promote (nest (flat m 1) e) (last a)

theorem packed_incoming (e : Layout m b a) (ψ : Space (m+1))
    (h : ∀ t, Packed e (split (flat m 1) ψ t)) :
    Packed (incoming e) ψ := by sorry

theorem packed_local (e : Layout n k a) (ψ : Space n) (h : Packed e ψ)
    (c : Circuit k) : Packed e (run (place e c) ψ) := by sorry

theorem packed_nest (e : Layout n k a) (l : Layout k b m) (ψ : Space n)
    (h : Packed e ψ) (h₀ : Packed l (split e ψ (zeroBits a))) : Packed (nest e l) ψ := by sorry

/-- The local basis change can be synthesized on each consecutive
window of size `b+1`. The separate synthesis theorem supplies this
interface with `cost s = 256 ^ s`. -/
def Compiler (cost : ℕ → ℕ) : Prop :=
  ∀ {q : ℕ}, 0 < q → ∀ U : UnitaryOn q, ∃ c : Circuit q, c.length ≤ cost q ∧ run c = U

theorem sweep {cost : ℕ → ℕ} (compile : Compiler cost) (f : ℕ → ℂ)
    (hf : Thin f n D) (hb : D ≤ 2^b) (t : ℕ) (ht : b+t ≤ n) :
    ∃ (c : Circuit (b+t)) (a : ℕ) (e : Layout (b+t) b a),
      c.length ≤ t * cost (b+1) ∧
        ∀ j < 2^(n-(b+t)), Packed e (run c (cell f (b+t) j)) := by sorry

theorem finish {cost : ℕ → ℕ} (compile : Compiler cost)
    (e : Layout n b a) (hb : 0 < b) (ψ : Space n) (h : Packed e ψ) (hnorm : ‖ψ‖ = 1) :
    ∃ c : Circuit n, c.length ≤ cost b ∧ run c ψ = ket (zeroBits n) := by sorry

/-- The whole circuit includes the final exact phase correction. -/
theorem prepare_with {cost : ℕ → ℕ} (compile : Compiler cost) (hcost : Monotone cost)
    (f : ℕ → ℂ) (hf : Thin f n D) (hn : 0 < n)
    (hb : D ≤ 2^b) (hb' : 0 < b) (hne : cell f n 0 ≠ 0) :
    ∃ c : Circuit n, c.length ≤ (n+1) * cost (b+1) ∧
      run c (ket (zeroBits n)) = ‖cell f n 0‖⁻¹ • cell f n 0 := by sorry

/-- Exactly synthesized low-rank states have polynomial gate complexity.
The chosen live register has ceiling log width and at least one bit. -/
theorem poly_cost (D : ℕ) :
    256^(Nat.clog 2 (D+2)+1) ≤ (4*(D+2))^8 := by sorry

theorem polynomial_bound
    (f : ℕ → ℂ) (hf : Thin f n D) (hn : 0 < n) (hne : cell f n 0 ≠ 0) :
    ∃ c : Circuit n, c.length ≤ (n+1) * (4*(D+2))^8 ∧
      run c (ket (zeroBits n)) = ‖cell f n 0‖⁻¹ • cell f n 0 := by sorry

/-- Preparation works even when the approximation vanishes. In that
case a norm-one fallback vector costs no gates. -/
theorem radius (f : ℕ → ℂ) (hf : Thin f n D) (hn : 0 < n) :
    ∃ c : Circuit n, c.length ≤ (n+1) * (4*(D+2))^8 ∧
      ‖cell f n 0‖ • run c (ket (zeroBits n)) = cell f n 0 := by sorry

theorem preparation_error (f : ℕ → ℂ) (hf : Thin f n D) (hn : 0 < n) (y : Space n) :
    ∃ c : Circuit n, c.length ≤ (n+1) * (4*(D+2))^8 ∧
      ‖run c (ket (zeroBits n)) - y‖ ≤ 2*‖cell f n 0 - y‖ + |1 - ‖y‖| := by sorry

end FourierSchur.MPSCompression

end
end

-- Tensor Match Orbit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ∃ σ : Perm k, move σ r = r ∧ move σ z = w := by sorry

theorem sort_iff {I : Type} [LinearOrder I] (z w : Fin k → I) :
    sort z = sort w ↔ ∃ σ : Perm k, move σ z = w := by sorry

theorem sort_pairs_iff (r : RowWord k a) (z w : Data k a) :
    sort (put r z) = sort (put r w) ↔
      ∃ σ : Perm k, move σ r = r ∧ move σ z = w := by sorry

theorem joint_counts_iff (r : RowWord k a) (z w : Data k a) :
    sort (put r z) = sort (put r w) ↔
    ∀ i : Fin (a+1), ∀ j : Fin a,
      (Finset.univ.filter fun b => r b = i ∧ z b = j).card =
      (Finset.univ.filter fun b => r b = i ∧ w b = j).card := by sorry

theorem same_fiber {m : Tags k a} {f : Data k a → ℂ} (hf : TensorFiber.Fixed m f)
    (z w : Data k a) (h : sort (put m.val z) = sort (put m.val w)) : f z = f w := by sorry

end FourierSchur.TensorMatch

end
end

-- Duhamel Transfer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖logarithm F w u v - approxLog X L w u v‖ ≤ W*K*(|s| * K)^L := by sorry

theorem coefficient_bound (hW : 0 ≤ W) (hM : 0 ≤ M) (_hK : 0 ≤ K)
    (_hρ : 0 ≤ ρ) (hm : M ≤ K*ρ) (hτ : 0 ≤ τ)
    {u : ℝ} {v : E} (h : Moment F L N τ W M u v)
    {n : ℕ} (hn : n < L) {p : Poly ι} {A : End E} (hp : Realizes X (n+1) p A) :
    ‖A v‖ ≤ K^(n+1) * (W * (ρ^(n+1) * mass p)) := by sorry

theorem relative_expansion (F : Flow X) (w : Word ι)
    {y : ℝ → E} (A : ℕ → End E) {t : ℝ} {z : E}
    (hy : HasDerivAt y ((∑ n ∈ range L, t^n • A n (y t)) + z) t) :
    HasDerivAt (fun u => pull F w u (y u))
      ((∑ n ∈ range L, t^n • pull F w t ((A n - logJet X w n) (y t))) +
        pull F w t (z - (logarithm F w t (y t) - approxLog X L w t (y t)))) t := by sorry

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
      (K * (W * discrepancy L ρ w p) + 2*W*K*(|s| * K)^L) * |s| := by sorry

end FourierSchur.DuhamelTransfer

end
end

-- Duhamel Power
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem constant_series (w : Word ι) : constantCoeff (series w) = 1 := by sorry

theorem coeff_radial (w : Word ι) (n : ℕ) :
    coeff (n+1) (radial w) = logJet letter w n := by sorry

theorem transform_cons (i j : ι) (b : ℝ) (w : Word ι) (p : List ι) :
    transform ((i,b)::w) p j = collect
      (fun k => (factor b k : ℂ) • transform w (List.replicate k i ++ p) j) := by sorry

theorem adj_collect (i j : ι) (b : ℝ) (p : List ι) :
    adjSeries i b p j = collect (fun k => (factor b k : ℂ) •
      (C (nest letter (List.replicate k i ++ p) j) : Series ι)) := by sorry

theorem intertwine (w : Word ι) (p : List ι) (j : ι) :
    transform w p j * series w = series w * C (nest letter p j) := by sorry

theorem radial_cons (i : ι) (b : ℝ) (w : Word ι) :
    radial ((i,b)::w) = radial w + (b:ℂ) • (X * transform w [] i) := by sorry

theorem degree_series (w : Word ι) : degree (series w) = radial w * series w := by sorry

theorem radial_deriv (w : Word ι) (n : ℕ) :
    coeff n (radial w * series w) = n • coeff n (series w) := by sorry

end FourierSchur.DuhamelPower

end
end

-- Free Words Majorant
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ∑ i ∈ range N, x^i ≤ 2 := by sorry

/-- Static version of the word coefficient estimate for each w^j. -/
def Majorized (M : ℝ) (j : ℕ) (x : Jet ι L) : Prop :=
  ∃ u : Series ι, cut L u = x ∧ coeff 0 u = 0 ∧
    ∀ l, 0 < l → l ≤ L → mass (coeff l u) ≤ M^(j+l)

theorem Majorized.order {j : ℕ} {x : Jet ι L} (h : Majorized M j x) : Order 1 x := by sorry

theorem Majorized.bound {j : ℕ} {x : Jet ι L} (h : Majorized M j x)
    (hM : 0 ≤ M) (hρ : 0 ≤ ρ) (hsmall : ρ*M ≤ 1/2) :
    jetMass ρ x ≤ M^j * (ρ*M) * 2 := by sorry

/-- Both the nilpotent filtration and the small-norm hypotheses on the
endpoints follow from the same finite coefficient estimates. -/
theorem endpoint_majorant (hM : 0 ≤ M) (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (hsmall : ρ*M ≤ 1/8) (hw : r*M ≤ 1/2) {p : PowerSeries (Jet ι L)}
    (hp : Bounded N p) (h : ∀ j ≤ N, Majorized M j (coeff j (1-p))) :
    AllOrder 1 (1-p) ∧ auxBudget N ρ r (1-p) ≤ 1/2 := by sorry

/-- For a pure homogeneous expansion, summing the modes first is valid
in the presence of cancellation. -/
theorem fourier_bound {α : Type*} (s : Finset α) (f : α → Poly ι) (z : α → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) :
    mass (∑ i ∈ s, z i • f i) ≤ ∑ i ∈ s, mass (f i) := by sorry

end FourierSchur.FreeWords

end
end

-- Recursion Node Tensor Live
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ((tensorRows s tensors).map Prod.snd).sum = (tensors.map (· ^ 2)).sum := by sorry

theorem row_count (zs : List (ℕ × ℕ)) :
    (zs.filter (fun z => decide (0 < z.2))).length ≤ (zs.map Prod.snd).sum := by sorry

theorem live_bound (D : Node m W B) (X : ℝ) {tensors : List ℕ}
    (ht : List.ofFn D.a = tensors) :
    ((liveRows (segmentSize (radius m W) X) tensors).length:ℝ) ≤ m * B := by sorry

theorem live_error (D : Node m W B) (X A : ℝ) {tensors : List ℕ}
    (ht : List.ofFn D.a = tensors) (hm : (m:ℝ) ≤ Real.exp (c*L)) (hb : B ≤ Real.exp (c*L)) :
    ((liveRows (segmentSize (radius m W) X) tensors).length:ℝ) *
      Real.exp (-(A+2*c)*L) ≤ Real.exp (-A*L) := by sorry

theorem filter_reserve (hb : 0 ≤ B) (p : ℝ) (g : ℕ → ℕ → ℝ) (zs : List (ℕ × ℕ)) :
    ((zs.filter (fun z => decide (0 < z.2))).map (reserve B p g)).sum ≤
      (zs.map (reserve B p g)).sum := by sorry

/-- Replace the padded budget with the positive-length table, allowing
any set of ordinary gates within the m B bound. -/
theorem live_bill (D : Node m W B) (p X : ℝ) (g : ℕ → ℕ → ℝ)
    {calls tensors : List ℕ} (hc : List.ofFn D.d = calls) (ht : List.ofFn D.a = tensors)
    (hb : 0 ≤ B) {G : ℝ} (hg : G ≤ m * B) :
    G + invoice g (calls.map (fun c => (c,min W c))) +
      ((liveRows (segmentSize (radius m W) X) tensors).map (reserve B p g)).sum ≤
      D.work p X + D.children X g := by sorry

end FourierSchur.RecursionNode

end
end

-- Schur Trim Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    source h s (Fin.castLE h i) = old h (rowMajor s i) := by sorry

theorem source_new (j : Fin (n-k)) :
    source h s (slots h (.inr j)) = extra h s j := by sorry

theorem source_of_lt (i : Fin n) (hi : i.val < k) :
    source h s i = old h (rowMajor s ⟨i.val,hi⟩) := by sorry

theorem source_of_ge (i : Fin n) (hi : k ≤ i.val) :
    source h s i = extra h s ⟨i.val-k,by omega⟩ := by sorry

def perm : Equiv.Perm (Fin n) := (rowMajor (shape h s)).trans (source h s).symm

theorem address_eq (i : Fin n) :
    rowMajor (shape h s) ((perm h s).symm i) = source h s i := by sorry

theorem source_perm (i : Fin n) :
    source h s (perm h s i) = rowMajor (shape h s) i := by sorry

theorem group_order {i j : Fin n} (hij : i < j)
    (hg : i.val < k ↔ j.val < k) :
    toLex (source h s i).val < toLex (source h s j).val := by sorry

theorem tie_order {i j : Fin n} (hij : i < j)
    (he : row (source h s i) = row (source h s j)) :
    toLex (source h s i).val < toLex (source h s j).val := by sorry

theorem sort_rows :
    Tuple.sort (fun i => row (source h s i)) = perm h s := by sorry

theorem sort_flags (flag : Fin n → Bool)
    (hf : ∀ i, flag ((perm h s).symm i) = decide (k ≤ i.val)) :
    Tuple.sort flag = (perm h s).symm := by sorry

theorem rank_new (i : Fin n) (hi : k ≤ i.val) :
    (perm h s).symm i = col (source h s i) := by sorry

end FourierSchur.SchurTrim

end
end

-- Grid Cutoff Bounds
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖iteratedDeriv p (poly (4*L) f) t‖ ≤ P^(p+1) * (4*(L:ℝ)+1) := by sorry

theorem scaled_bound (hL : 4 ≤ L) (hi : i ≤ p) (hp : p ≤ 4*L)
    (hP : 0 < P) (t : ℝ) :
    ‖iteratedDeriv i (fun x => g L (P*x)) t‖ ≤ P^i * (L:ℝ)^(4*(p+1)) := by sorry

theorem product_formula {g : ℝ → ℝ} {f : ℝ → E} (hg : ContDiff ℝ p g) (hf : ContDiff ℝ p f)
    (t : ℝ) :
    iteratedDeriv p (g • f) t = ∑ i ∈ range (p + 1),
      p.choose i • iteratedDeriv i g t • iteratedDeriv (p-i) f t := by sorry

def fee (L p : ℕ) (P : ℝ) := (2:ℝ)^p * (P^(p+1) * (L:ℝ)^(4*(p+1)) * (4*L+1))

theorem tail_bound (hL : 4 ≤ L) (hp : p ≤ 4*L) (hP : 0 < P) (ht : t ≤ 0)
    (f : ℝ → E) (hf : ∀ j ≤ 4*L, ‖iteratedDerivWithin j f (Set.Icc 0 1) 0‖ ≤ P^(j+1)) :
    ‖iteratedDeriv p (tail L P f) t‖ ≤ fee L p P := by sorry

theorem extend_bound (hL : 4 ≤ L) (hp : p ≤ 4*L) (hP : 0 < P) (ht : t ∈ Set.Icc (-1) 1)
    {f : ℝ → E} (hf : ContDiffOn ℝ (4*L:ℕ) f (Set.Icc 0 1))
    (hb : ∀ j ≤ 4*L, ∀ x ∈ Set.Icc (0:ℝ) 1, ‖iteratedDerivWithin j f (Set.Icc 0 1) x‖ ≤ P^(j+1)) :
    ‖iteratedDerivWithin p (extend L P f) (Set.Icc (-1) 1) t‖ ≤ fee L p P := by sorry

theorem fee_le (hL : 4 ≤ L) (hP : 0 < P) (p : ℕ) :
    fee L p P ≤ (P*(L:ℝ)^8)^(p+1) := by sorry

theorem extended_power (hL : 4 ≤ L) (hp : p ≤ 4*L) (hP : 0 < P) (ht : t ∈ Set.Icc (-1) 1)
    {f : ℝ → E} (hf : ContDiffOn ℝ (4*L:ℕ) f (Set.Icc 0 1))
    (hb : ∀ j ≤ 4*L, ∀ x ∈ Set.Icc (0:ℝ) 1, ‖iteratedDerivWithin j f (Set.Icc 0 1) x‖ ≤ P^(j+1)) :
    ‖iteratedDerivWithin p (extend L P f) (Set.Icc (-1) 1) t‖ ≤ (P*(L:ℝ)^8)^(p+1) := by sorry

end FourierSchur.GridCutoff

end
end

-- Grid Seed Extend
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ContDiffAt ℝ n (below n f) t := by sorry

def globalRep (n : ℕ) (f : ℝ → E) (t : ℝ) :=
  if t < 0 then below n (fun u => f (u-1)) (t+1) else below n (fun u => f (1-u)) (1-t)

theorem global_eq (n : ℕ) (f : ℝ → E) : EqOn (globalRep n f) f (Icc (-1) 1) := by sorry

theorem global_smooth (hs : ContDiffOn ℝ n f (Icc (-1) 1)) :
    ContDiff ℝ n (globalRep n f) := by sorry

theorem global_derivative (hs : ContDiffOn ℝ n f (Icc (-1) 1)) (hp : p ≤ n)
    (ht : t ∈ Icc (-1:ℝ) 1) :
    iteratedDeriv p (globalRep n f) t = iteratedDerivWithin p f (Icc (-1) 1) t := by sorry

end FourierSchur.GridSeed

end
end

-- Grid Primitive Mean
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Mean equation and leading characteristic for Lemma G.3 -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.GridPrimitive
open Finset MeasureTheory
variable {ν w B C : ℝ} {f : ℝ → ℂ} {N d : ℕ}

theorem partial_at_zero (ν : ℝ) (m : ℤ) (hd : 0 < d) (f : ℝ → ℂ) :
    partialSum ν m d f 0 = base (freq ν m) f := by sorry

theorem partial_along (_hν : 0 ≤ ν) (m : ℤ) (hd : 0 < d)
    (f : ℝ → ℂ) (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.exp ((m:ℂ)*Complex.I*(↑(ν*u) : ℂ)) *
      partialSum ν m d f 0 u) (Complex.exp ((m:ℂ)*Complex.I*(↑(ν*t) : ℂ))*f t) t := by sorry

theorem profile_last (hν : 0 ≤ ν) (hB : 1 ≤ B) (hd : 0 < d) (hd' : 2*d ≤ N)
    (hf : GridSymbol.Profile N B True C f) (m : ℤ) (u : ℝ) (hu : u ≤ 1) :
    ‖deriv (J ν m (d-1) f) u - (if d = 1 then f u else 0)‖ ≤
      C * (24*((N:ℝ)*B)^2)^d := by sorry

theorem mean_of_deriv {g F D : ℝ → ℂ} {c : ℂ}
    (hF : Continuous F) (hD : Continuous D) (hd : ∀ s, HasDerivAt g (D s) s)
    (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖D s - c * F s‖ ≤ C) :
    ‖g 1 - g 0 - c * (∫ s : ℝ in 0..1, F s)‖ ≤ C := by sorry

theorem mean (hν : 0 ≤ ν) (hB : 1 ≤ B) (hd : 0 < d) (hd' : 2*d ≤ N)
    (hf : GridSymbol.Profile N B True C f) (m : ℤ) (t θ h : ℝ)
    (hw : 0 ≤ w) (hh : 0 ≤ h) (hh' : h ≤ 1) (ht : t + h*(a ν+w) ≤ 1) :
    ‖Complex.exp ((m:ℂ)*Complex.I*↑(θ+h*b ν)) * partialSum ν m d f w (t+h*(a ν+w)) -
      Complex.exp ((m:ℂ)*Complex.I*↑θ)*partialSum ν m d f w t -
      (↑(h*(a ν+w)):ℂ) * (∫ s:ℝ in 0..1,
        Complex.exp ((m:ℂ)*Complex.I*↑(θ+s*h*b ν)) * f (t+s*h*(a ν+w)))‖ ≤
      C * (24*((N:ℝ)*B)^2)^d * w^d := by sorry

end FourierSchur.GridPrimitive

end
end

-- Cell Permutation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    {f : α → ℂ} (hf : MemLp f 2 volume) : IntegrableOn f s := by sorry

theorem energy_integrable {f : α → ℂ} (hf : MemLp f 2 volume) : Integrable (energy f) := by sorry

theorem sample_error {v : ℝ} (hv : 0 < v) {s : Set α} (hs : MeasurableSet s)
    (hs' : volume s ≠ ⊤) (hm : volume.real s = v^2)
    {f g : α → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ‖sample v s f - sample v s g‖ ^ 2 ≤ ∫ x in s, energy (f - g) x := by sorry

theorem sample_tail {v : ℝ} (hv : 0 < v) {s : Set α} (hs : MeasurableSet s)
    (hs' : volume s ≠ ⊤) (hm : volume.real s = v^2)
    {f : α → ℂ} (hf : MemLp f 2 volume)
    {w : α → ℝ} {M : ℝ} (hi : Integrable (weighted w f))
    (h : ∀ x ∈ s, 1 ≤ M * w x) :
    ‖sample v s f‖ ^ 2 ≤ M * ∫ x in s, weighted w f x := by sorry

theorem square_difference (u v : ℂ) :
    ‖u-v‖^2 ≤ 2 * (‖u‖^2 + ‖v‖^2) := by sorry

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
      2 * M * ((∫ x, weighted w f x) + ∫ x, weighted w g x) := by sorry

end FourierSchur.CellPermutation

end
end

-- Grid Polynomial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (primitivePoly P).eval (b:ℂ) - (primitivePoly P).eval (a:ℂ) := by sorry

theorem degree_primitive (P : ℂ[X]) :
    (primitivePoly P).natDegree ≤ P.natDegree + 1 := by sorry

def cellPoly (m : ℕ) (h : ℝ) (P : ℂ[X]) : ℂ[X] :=
  (primitivePoly P).comp ((X - C (m:ℂ)) * C (h:ℂ) + C (h:ℂ)) -
  (primitivePoly P).comp ((X - C (m:ℂ)) * C (h:ℂ))

theorem cellPoly_eval (m : ℕ) {h : ℝ} (hh : 0 < h) (P : ℂ[X]) (j : ℕ) :
    (∫ x in cell h (index m j), P.eval (x:ℂ)) = (cellPoly m h P).eval (j:ℂ) := by sorry

theorem degree_cellPoly (m : ℕ) (h : ℝ) (P : ℂ[X]) :
    (cellPoly m h P).natDegree ≤ P.natDegree + 1 := by sorry

theorem line_approximation (N κ m : ℕ) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    ∃ P : ℂ[X], P.natDegree ≤ 2 * terms κ 0 + 1 ∧
      ∑ j : Fin N, ‖lineSample m h j -
        (if lower κ 0 m h ≤ j.val ∧ j.val < upper κ 0 m h then P.eval (j.val:ℂ) else 0)‖^2
          ≤ tolerance κ ^ 2 := by sorry

def monoPoly (κ u i : ℕ) : ℂ[X] := X^i * gaussianPolynomial κ u

def weight (u i : ℕ) : ℂ :=
  Complex.I^(u-i) * (Nat.choose u i:ℂ) / (Real.sqrt (π * u.factorial) : ℂ)

theorem plane_expansion (κ u : ℕ) (p : ℝ × ℝ) :
    planePolynomial κ u p = ∑ i ∈ range (u+1), weight u i *
      ((monoPoly κ u i).eval (p.1:ℂ) * (monoPoly κ u (u-i)).eval (p.2:ℂ)) := by sorry

def component (κ u m : ℕ) (h : ℝ) (i : ℕ) : ℂ[X] :=
  cellPoly m h (monoPoly κ u i)

theorem degree_component (κ u m : ℕ) (h : ℝ) {i : ℕ} (hi : i ≤ u) :
    (component κ u m h i).natDegree ≤ u + 2 * terms κ u + 1 := by sorry

def expansion (κ u m : ℕ) (h : ℝ) : (ℂ[X])[X] :=
  ∑ i ∈ range (u+1), (component κ u m h i).map C *
    C (C ((h:ℂ)⁻¹ * weight u i) * component κ u m h (u-i))

theorem degree_expansion (κ u m : ℕ) (h : ℝ) :
    (expansion κ u m h).natDegree ≤ u + 2 * terms κ u + 1 := by sorry

theorem degree_coeff (κ u m : ℕ) (h : ℝ) (j : ℕ) :
    ((expansion κ u m h).coeff j).natDegree ≤ u + 2 * terms κ u + 1 := by sorry

theorem plane_integral (κ u m : ℕ) {h : ℝ} (hh : 0 < h) (j k : ℕ) :
    (h:ℂ)⁻¹ * (∫ p in rectangle m h j k, planePolynomial κ u p) =
      ((expansion κ u m h).eval (C (j:ℂ))).eval (k:ℂ) := by sorry

theorem plane_approximation (N κ u m : ℕ) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    ∃ P : (ℂ[X])[X], P.natDegree ≤ u + 2 * terms κ u + 1 ∧
      (∀ i : ℕ, (P.coeff i).natDegree ≤ u + 2 * terms κ u + 1) ∧
      ∑ ij : Fin N × Fin N, ‖planeSample u m h ij.1 ij.2 -
        (if lower κ u m h ≤ ij.1.val ∧ ij.1.val < upper κ u m h ∧
          lower κ u m h ≤ ij.2.val ∧ ij.2.val < upper κ u m h then
          (P.eval (C (ij.1.val:ℂ))).eval (ij.2.val:ℂ) else 0)‖^2 ≤ tolerance κ ^ 2 := by sorry

theorem linear_degree (κ u : ℕ) : u + 2 * terms κ u + 1 ≤ 122 * (κ + u + 3) := by sorry

end FourierSchur.GridPolynomial

end
end

-- Grid Variance
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ‖(h:ℂ)⁻¹ * (∫ p in rectangle m h j k, f p)‖^2 := by sorry

theorem mean_jensen (hh : 0 < h) (hf : Continuous f) (m j k : ℕ) (p : ℝ × ℝ) :
    h^2 * ‖f p - rectMean m h j k f‖^2 ≤
      ∫ q in rectangle m h j k, ‖f p - f q‖^2 := by sorry

theorem fiber_bound {A B : Set ℝ} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (ha' : volume A ≠ ⊤) (hb' : volume B ≠ ⊤)
    (ha₀ : volume.real A = h) (hb₀ : volume.real B = h)
    {F G : ℝ × ℝ → ℝ} {c : ℝ}
    (hf : Integrable F ((volume.restrict A).prod (volume.restrict B)))
    (hg : Integrable G ((volume.restrict A).prod (volume.restrict B)))
    (he : ∀ x ∈ A, ∀ y ∈ B, F (x,y) ≤ c + 2*h * (∫ t in B, G (x,t))) :
    (∫ p, F p ∂(volume.restrict A).prod (volume.restrict B)) ≤
      h^2*c + 2*h^2 * (∫ p, G p ∂(volume.restrict A).prod (volume.restrict B)) := by sorry

theorem rect_prod (m : ℕ) (h : ℝ) (j k : ℕ) :
    volume.restrict (rectangle m h j k) =
      (volume.restrict (cell h (index m j))).prod (volume.restrict (cell h (index m k))) := by sorry

theorem pointwise_variation (hh : 0 < h)
    (hx : Continuous dx) (hy : Continuous dy)
    (hdx : ∀ x y : ℝ, HasDerivAt (fun t => f (t,y)) (dx (x,y)) x)
    (hdy : ∀ x y : ℝ, HasDerivAt (fun t => f (x,t)) (dy (x,y)) y)
    {p q : ℝ × ℝ} (hp : p ∈ rectangle m h j k) (hq : q ∈ rectangle m h j k) :
    ‖f p - f q‖^2 ≤ 2*h * (∫ x in cell h (index m j), ‖dx (x,p.2)‖^2) +
      2*h * (∫ y in cell h (index m k), ‖dy (q.1,y)‖^2) := by sorry

theorem fluctuation (hh : 0 < h) (hf : Continuous f)
    (hx : Continuous dx) (hy : Continuous dy)
    (hdx : ∀ x y : ℝ, HasDerivAt (fun t => f (t,y)) (dx (x,y)) x)
    (hdy : ∀ x y : ℝ, HasDerivAt (fun t => f (x,t)) (dy (x,y)) y)
    (m j k : ℕ) :
    (∫ p in rectangle m h j k, ‖f p - rectMean m h j k f‖^2) ≤
      2*h^2 * ((∫ p in rectangle m h j k, ‖dx p‖^2) +
        (∫ p in rectangle m h j k, ‖dy p‖^2)) := by sorry

end Rectangles

end FourierSchur.GridVariance

end
end

-- Transport Rectangles
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Generator E δ (t • x) := by sorry

theorem generator {P : Finset S} {A : Set I} {x : R} (h : Piece E δ P A x) :
    Generator E δ x := by sorry

theorem restrict_mask {P : Finset S} {p : S → ℂ} (hp : ∀ i ∉ P, p i = 0)
    {F : S → I → I → R} (he : ∀ i ∈ P, E i = F i) :
    mask E Finset.univ p = mask F Finset.univ p := by sorry

theorem restrict {P : Finset S} {A : Set I} {x : R} (h : Piece E δ P A x)
    {F : S → I → I → R} (he : ∀ i ∈ P, E i = F i) :
    Generator F δ x := by sorry

theorem commute [DecidableEq I] (hE : Laws E)
    {P Q : Finset S} {A B : Set I} {x y : R}
    (hd : Disjoint ((P : Set S) ×ˢ A) ((Q : Set S) ×ˢ B))
    (h : Piece E δ P A x) (g : Piece E δ Q B y) : Commute x y := by sorry

variable [Fintype J]

def Group (E : S → I → I → R) (δ : ℂ) (P : J → Finset S) (A : J → Set I)
    (x : R) : Prop :=
  ∃ f : J → R, (∀ j, Piece E δ (P j) (A j) (f j)) ∧ x = ∑ j, f j

def partitioned (P : J → Finset S) (A : J → Set I) : Prop :=
  ∀ i j, i ≠ j → Disjoint ((P i : Set S) ×ˢ A i) ((P j : Set S) ×ˢ A j)

omit [Algebra ℂ R] in
theorem commute_nested {x y : R} (h : Commute y x)
    (l : List R) (hl : ∀ z ∈ l, Commute y z) : Commute y (nested x l) := by sorry

omit [Algebra ℂ R] in
theorem diagonal_bracket (x y : J → R) (h : ∀ i j, i ≠ j → Commute (x i) (y j)) :
    bracket (∑ i, x i) (∑ j, y j) = ∑ i, bracket (x i) (y i) := by sorry

theorem regroup [DecidableEq I] (hE : Laws E)
    {P : J → Finset S} {A : J → Set I} (hd : partitioned P A)
    {x : R} (hx : Group E δ P A x) (l : List R) (hl : ∀ y ∈ l, Group E δ P A y) :
    ∃ (f : J → R) (L : J → List R),
      (∀ j, Piece E δ (P j) (A j) (f j)) ∧
      (∀ j y, y ∈ L j → Piece E δ (P j) (A j) y) ∧
      (∀ j, (L j).length = l.length) ∧ nested x l = ∑ j, nested (f j) (L j) := by sorry

end FourierSchur.TransportRectangles

end
end

-- Exterior Power Moment Sites
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    site i A f x = A (fun J => f (Function.update x i J)) (x i) := by sorry

theorem site_mul (i : κ) (A B : End (Test N)) :
    site i A * site i B = site i (A * B) := by sorry

theorem site_sub (i : κ) (A B : End (Test N)) :
    site i A - site i B = site i (A - B) := by sorry

theorem site_zero (i : κ) : site (N := N) i 0 = 0 := by sorry

theorem site_E (i : κ) (u v : Fin N) (f : States κ N) (x) :
    site i (E u v) f x =
      if v ∈ x i then signAt v (x i) * (if u ∈ (x i).erase v then 0
        else signAt u ((x i).erase v) * f (Function.update x i (insert u ((x i).erase v))))
      else 0 := by sorry

theorem distant {i j : κ} (h : i ≠ j) (u v a b : Fin N) :
    site i (E u v) * site j (E a b) = site j (E a b) * site i (E u v) := by sorry

theorem site_lie (i j : κ) (u v a b : Fin N) :
    site i (E u v) * site j (E a b) - site j (E a b) * site i (E u v) =
      if i = j then (if u = b then site i (E a v) else 0) -
        (if a = v then site i (E u b) else 0) else 0 := by sorry

variable {G : Type} [DecidableEq G]

def total (r : ℕ) (g : G) (u v : Fin N) : End (States (G × Fin r) N) :=
  ∑ t : Fin r, site (g,t) (E u v)

def entry (r : ℕ) (g : G) (u v : Fin N) : End (States (G × Fin r) N) :=
  (r : ℂ)⁻¹ • total r g u v

theorem total_lie (r : ℕ) (g h : G) (u v a b : Fin N) :
    total r g u v * total r h a b - total r h a b * total r g u v =
      (if g = h ∧ u = b then total r h a v else 0) -
        (if g = h ∧ a = v then total r h u b else 0) := by sorry

theorem entry_lie (r : ℕ) (g h : G) (u v a b : Fin N) :
    entry r g u v * entry r h a b - entry r h a b * entry r g u v =
      (r : ℂ)⁻¹ • ((if g = h ∧ u = b then entry r h a v else 0) -
        (if g = h ∧ a = v then entry r h u b else 0)) := by sorry

end FourierSchur.ExteriorPowerMoment

end
end

-- Twist Flat Defect
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ContinuousOn (fun p : ℝ × ℝ => F x p.2) (I ×ˢ J) := by sorry

def defect (F G H : ℝ → ℝ → A) (x y t : ℝ) : A :=
  F x t - F y t + (y-x) • (H x t + (F x t - F y t) * G x t)

def defectD (F G H : ℝ → ℝ → A) (x y t : ℝ) : A :=
  -H y t + ((y-x) • (-H y t * G x t) + (H x t + (F x t - F y t) * G x t))

variable {F G H : ℝ → ℝ → A}

theorem defect_deriv (x : ℝ) (h : HasDerivAt (fun r => F r t) (H y t) y) :
    HasDerivAt (fun r => defect F G H x r t) (defectD F G H x y t) y := by sorry

theorem defect_continuous (hx : x ∈ I)
    (hf : ContinuousOn (Function.uncurry F) (I ×ˢ J))
    (hg : ContinuousOn (Function.uncurry G) (I ×ˢ J))
    (hh : ContinuousOn (Function.uncurry H) (I ×ˢ J)) :
    ContinuousOn (Function.uncurry (defectD F G H x)) (I ×ˢ J) := by sorry

theorem uniform_deriv (hoi : IsOpen I) (hoj : IsOpen J) (hx : x ∈ I)
    (hK : IsCompact K) (hKJ : K ⊆ J)
    (P Q : ℝ → ℝ → A)
    (hq : ContinuousOn (Function.uncurry Q) (I ×ˢ J))
    (hd : ∀ y ∈ I, ∀ t ∈ K, HasDerivAt (fun r => P r t) (Q y t) y)
    (h0 : ∀ t ∈ K, P x t = 0 ∧ Q x t = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ K, ‖P y t‖ ≤ ε * ‖y-x‖ := by sorry

theorem defect_small (hoi : IsOpen I) (hoj : IsOpen J) (hx : x ∈ I)
    (hK : IsCompact K) (hKJ : K ⊆ J)
    (hf : ContinuousOn (Function.uncurry F) (I ×ˢ J))
    (hg : ContinuousOn (Function.uncurry G) (I ×ˢ J))
    (hh : ContinuousOn (Function.uncurry H) (I ×ˢ J))
    (hd : ∀ y ∈ I, ∀ t ∈ J, HasDerivAt (fun r => F r t) (H y t) y)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ K, ‖defect F G H x y t‖ ≤ ε * ‖y-x‖ := by sorry

end FourierSchur.TwistFlat

end
end

-- Twist Near
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem UnitPath.const (hx : X ∈ unitary A) : UnitPath (fun _ => X) := by sorry

theorem UnitPath.mul (hf : UnitPath f) (hg : UnitPath g) : UnitPath (fun t => f t * g t) := by sorry

theorem UnitPath.star (hf : UnitPath f) : UnitPath (fun t => star (f t)) := by sorry

theorem Near.refl (hf : UnitPath f) : Near f f := by sorry

theorem Near.const (hx : X ∈ unitary A) : Near (fun _ => X) (fun _ => X) := by sorry

theorem Near.limit (hf : UnitPath f) (hx : X ∈ unitary A) (ht : Tendsto f atTop (𝓝 X)) :
    Near f (fun _ => X) := by sorry

theorem Near.eq (h : Near (fun _ => X) (fun _ => Y)) : X = Y := by sorry

theorem Near.congr (ha : Near f g) (hh : f =ᶠ[atTop] h) (hk : g =ᶠ[atTop] k) : Near h k := by sorry

theorem Near.symm (ha : Near f g) : Near g f := by sorry

theorem Near.trans (ha : Near f g) (hb : Near g h) : Near f h := by sorry

theorem Near.star (ha : Near f g) : Near (fun t => star (f t)) (fun t => star (g t)) := by sorry

theorem Near.mul (ha : Near f g) (hb : Near h k) :
    Near (fun t => f t * h t) (fun t => g t * k t) := by sorry

theorem Near.bound (hf : UnitPath f) (hg : UnitPath g) (C : ℝ)
    (he : ∀ᶠ t in atTop, ‖f t - g t‖ ≤ C*t⁻¹) : Near f g := by sorry

theorem frame_units (hx : star X = -X) (a : ℝ → ℝ) : UnitPath (fun t => frame X (a t)) := by sorry

def seg (U : ℝ → A) (a b : ℝ) : A := U b * star (U a)

theorem seg_unit {U : ℝ → A} {a b : ℝ} (ha : U a ∈ unitary A) (hb : U b ∈ unitary A) :
    seg U a b ∈ unitary A := by sorry

theorem seg_star (U : ℝ → A) (a b : ℝ) : star (seg U a b) = seg U b a := by sorry

theorem seg_split {U : ℝ → A} {c : ℝ} (hc : U c ∈ unitary A) (a b : ℝ) :
    seg U c b * seg U a c = seg U a b := by sorry

theorem seg_dist {U V : ℝ → A} {a b : ℝ} (ha : U a ∈ unitary A) (hb : V b ∈ unitary A) :
    ‖seg U a b - seg V a b‖ = ‖star (V b)*U b - star (V a)*U a‖ := by sorry

end FourierSchur.TwistNear

end
end

-- Phase Log Line
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    DifferentiableOn ℂ (fun z => (S z *ᵥ v) i) (Ω K) := by sorry

theorem quadratic_diff (h : AnalyticPath K M S) (v : ι → ℂ) :
    DifferentiableOn ℂ (quadratic S v) (Ω K) := by sorry

theorem quadratic_growth (h : AnalyticPath K M S) (hv : (∑ i, ‖v i‖^2) = 1) :
    ∀ z ∈ Ω K, ‖quadratic S v z‖ ≤ Real.exp M := by sorry

omit [DecidableEq ι] in
theorem Line.squares (g : Line S v w) {a : ℝ} (ha : a ∈ Icc (-1:ℝ) 0) :
    (∑ i, w a i ^ 2) = 1 := by sorry

omit [DecidableEq ι] in
theorem Line.base_real (g : Line S v w) : star v = v := by sorry

omit [DecidableEq ι] in
theorem Line.base_normal (g : Line S v w) : (∑ i, ‖v i‖^2) = 1 := by sorry

theorem quadratic_base (h : AnalyticPath K M S) (g : Line S v w) : quadratic S v 0 = 1 := by sorry

omit [DecidableEq ι] in
theorem Line.doubled (g : Line S v w) {a : ℝ} (ha : a ∈ Icc (-1:ℝ) 0)
    {c : ℂ} (hc : S a *ᵥ v = c • w a) : quadratic S v a = c^2 := by sorry

omit [DecidableEq ι] in
theorem Line.scalar (g : Line S v w) {a : ℝ} (ha : a ∈ Icc (-1:ℝ) 0)
    {c : ℂ} (hc : S a *ᵥ v = c • w a) : overlap S v w a = c := by sorry

omit [DecidableEq ι] in
theorem Line.unit_modulus (g : Line S v w) : ∀ a ∈ Icc (-1:ℝ) 0, ‖quadratic S v a‖ = 1 := by sorry

theorem overlap_continuous (hK : 0 < K) (h : AnalyticPath K M S) (g : Line S v w) :
    ContinuousOn (overlap S v w) (Icc (-1:ℝ) 0) := by sorry

theorem same_root {f g : ℝ → ℂ} (hc : ContinuousOn f (Icc (-1:ℝ) 0))
    (hd : ContinuousOn g (Icc (-1:ℝ) 0)) (h₀ : f 0 = g 0)
    (hn : ∀ a ∈ Icc (-1:ℝ) 0, g a ≠ 0)
    (he : ∀ a ∈ Icc (-1:ℝ) 0, f a ^ 2 = g a ^ 2) :
    EqOn f g (Icc (-1:ℝ) 0) := by sorry

theorem line_phase (hK : 0 < K) (h : AnalyticPath K M S) (g : Line S v w) :
    ∃ L, Branch K M (quadratic S v) L ∧
      ∀ a ∈ Icc (-1:ℝ) 0, S a *ᵥ v = cis (phase L a) • w a := by sorry

end FourierSchur.PhaseLogLine

end
end
