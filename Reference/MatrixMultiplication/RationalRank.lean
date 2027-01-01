import Reference.Foundations.MatrixMultiplication
import Mathlib.Data.BitVec
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Encodable.Pi
import Vendor.CslibFrontier.Foundations.LinearAlgebra.Tensor.Round
import Reference.Discretization.GridCutoffKernel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Reference.Foundations.ErrorBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas

-- Recursion Node Tensor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Proposition 3.2, tensor dimensions and multiplicities in the list of
requests. A chunk records the local scale from (5.4), including requests
from permutation conversions at a transposed rectangle. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.RecursionNode
open Recursion

structure Chunk where
  cap : ℕ
  D : ℕ
  tensors : List ℕ
  gates : ℕ

structure Good (m W P : ℕ) (q : Chunk) : Prop where
  pos : 1 ≤ q.D
  size : q.cap ≤ m
  width : q.cap ≤ q.D * W
  area : q.cap ≤ 3 * q.D ^ 2
  mass : (q.tensors.map (· ^ 2)).sum ≤ q.cap * P
  work : q.gates ≤ q.cap * P
  bound : ∀ a ∈ q.tensors, (a : ℝ) ≤ max 1 ((q.cap : ℝ) / q.D) * P

variable {m W P K : ℕ} {q : Chunk} {xs : List Chunk}

/-- The local dimension factor is bounded by both twice the external
width and twice the square root of the external capacity. -/
theorem scale_radius (hm : 1 ≤ m) (hw : 1 ≤ W) (hg : Good m W P q) :
    max 1 ((q.cap : ℝ) / q.D) ≤ 2 * radius m W := by sorry

theorem tensor_bound (hm : 1 ≤ m) (hw : 1 ≤ W) (hk : 1 ≤ K)
    (hg : ∀ q ∈ xs, Good m W P q) :
    ∀ a ∈ xs.flatMap Chunk.tensors, (a:ℝ) ≤ radius m W * (2*(K:ℝ)*P) := by sorry

theorem tensor_totals (hg : ∀ q ∈ xs, Good m W P q) :
    ((xs.flatMap Chunk.tensors).map (· ^ 2)).sum ≤ (xs.map Chunk.cap).sum * P ∧
    (xs.map Chunk.gates).sum ≤ (xs.map Chunk.cap).sum * P := by sorry

theorem chunk_cost (hg : ∀ q ∈ xs, Good m W P q) (ha : (xs.map Chunk.cap).sum ≤ K*m) :
    ((xs.flatMap Chunk.tensors).map (· ^ 2)).sum ≤ m * (2*K*P) ∧
    (xs.map Chunk.gates).sum ≤ 2*K*P*m := by sorry

theorem sum_list_get {α : Type} [AddCommMonoid α] (l : List ℕ) (f : ℕ → α) :
    ∑ i, f (l.get i) = (l.map f).sum := by sorry

theorem tensor_node (calls : List ℕ) (xs : List Chunk)
    (hm : 1 ≤ m) (hw : 1 ≤ W) (hk : 1 ≤ K)
    (hc : ∀ c ∈ calls, 2 ≤ c) (hh : 2*calls.sum ≤ m)
    (hg : ∀ q ∈ xs, Good m W P q) (ha : (xs.map Chunk.cap).sum ≤ K*m) :
    ∃ D : Node m W (2*(K:ℝ)*P), List.ofFn D.d = calls ∧
      List.ofFn D.a = xs.flatMap Chunk.tensors ∧ (xs.map Chunk.gates).sum ≤ 2*K*P*m := by sorry

end FourierSchur.RecursionNode

end
end

-- Modular Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 8.2. Fixed-width version of the recursive integer product

Each level leaves the common positive denominator in the result. A depth k
product therefore returns d^k times the answer, modulo the fixed register
modulus. This avoids divisions or intermediate overflow checks at inner nodes.
-/

set_option autoImplicit false
namespace FourierSchur.ModularProduct
open FourierSchur.Rank

abbrev Words (n w : ℕ) := Fin n → Fin n → BitVec w
abbrev Inputs (n w : ℕ) := Words n w × Words n w
variable {n v R w d p : ℕ}

def bits (w : ℕ) (X : ZMat n) : Words n w := fun i j => (X i j : BitVec w)
def signed (X : Words n w) : ZMat n := Matrix.of fun i j => (X i j).toInt

def linear {I : Type} [Fintype I] (f : I → ℤ) (x : I → BitVec w) : BitVec w :=
  ∑ i, (f i : BitVec w) * x i

def block {k : ℕ} (a : ZMat v) (X : Words (v^(k+1)) w) : Words (v^k) w :=
  let e := indexEquiv v k
  fun i j => linear (fun u : Fin v × Fin v => a u.1 u.2)
    (fun u => X (e (u.1,i)) (e (u.2,j)))

def merge {k : ℕ} (c : Fin R → ZMat v) (P : Fin R → Words (v^k) w) :
    Words (v^(k+1)) w :=
  let e := indexEquiv v k
  fun i j => linear (fun r => c r (e.symm i).1 (e.symm j).1)
    (fun r => P r (e.symm i).2 (e.symm j).2)

def recursive (a b c : Fin R → ZMat v) (w : ℕ) :
    (k : ℕ) → Inputs (v ^ k) w → Words (v ^ k) w
  | 0, XY => fun i j => XY.1 i j * XY.2 i j
  | k+1, XY => merge c (fun r => recursive a b c w k (block (a r) XY.1, block (b r) XY.2))

theorem block_bits {k : ℕ} (a : ZMat v) (X : ZMat (v ^ (k+1))) :
    block a (bits w X) =
      bits w (zCombine a (X.submatrix (indexEquiv v k) (indexEquiv v k))) := by sorry

theorem recursive_correct {a b c : Fin R → ZMat v} (h : ZIdentity d a b c)
    (w k : ℕ) (X Y : ZMat (v ^ k)) :
    recursive a b c w k (bits w X, bits w Y) =
      fun i j => (((d : ℤ)^k * (X * Y) i j : ℤ) : BitVec w) := by sorry

def outWidth (n p : ℕ) := 2*p + Nat.clog 2 n + 2

def extend (N w : ℕ) (X : Words n p) : Words N w := fun i j =>
  if h : i.val < n ∧ j.val < n then
    (X ⟨i.val,h.1⟩ ⟨j.val,h.2⟩).signExtend w
  else 0

def scaled (hv : 2 ≤ v) (a b c : Fin R → ZMat v) (w : ℕ) (x : Inputs n p) :
    Words n w :=
  let k := Nat.clog v n
  let emb := Fin.castLE (Nat.le_pow_clog hv n)
  let f := recursive a b c w k (extend (v^k) w x.1, extend (v^k) w x.2)
  fun i j => f (emb i) (emb j)

theorem extend_eq (N w : ℕ) (X : Words n p) :
    extend N w X = bits w (zPad N (signed X)) := by sorry

theorem scaled_correct {a b c : Fin R → ZMat v} (h : ZIdentity d a b c) (hv : 2 ≤ v)
    (w : ℕ) (x : Inputs n p) (i j : Fin n) :
    scaled hv a b c w x i j =
      BitVec.ofInt w ((d:ℤ)^Nat.clog v n * (signed x.1 * signed x.2) i j) := by sorry

def product (x : Inputs n p) : Words n (outWidth n p) :=
  bits (outWidth n p) (signed x.1 * signed x.2)

theorem entry_size (x : Inputs n p) (i j : Fin n) :
    |(signed x.1 * signed x.2) i j| < (2 : ℤ)^(outWidth n p - 1) := by sorry

theorem product_exact (x : Inputs n p) :
    signed (product x) = signed x.1 * signed x.2 := by sorry

end FourierSchur.ModularProduct

end

-- Nine Quarters
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The finite rank identity in Lemma 8.3

The polynomial packing proof of Pass, implemented by CslibFrontier,
operates on structure constants. Here we prove that a restriction of
the diagonal tensor yields the two rational linear encoders and the
matrix decoder of (2.2). We work over ℚ throughout.
-/

set_option autoImplicit false

namespace FourierSchur.NineQuarters
open FourierSchur.Rank

noncomputable def encode {v : ℕ} (w : Fin v × Fin v → ℚ) : Mat v →ₗ[ℚ] ℚ where
  toFun X := ∑ p, w p * X p.1 p.2
  map_add' X Y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem of_tensor_rank {v r : ℕ}
    (h : Cslib.Tensor.Rank r (Cslib.Tensor.mm v v v : Cslib.Tensor ℚ _ _ _)) :
    HasAlgorithm v r := by sorry

/-- Lemma 8.3. The rational bilinear rank estimate holds without an external
rank hypothesis. The witness has a finite rational table on each leg. -/
theorem nine_quarters : RankEstimate (9 / 4) := by sorry

theorem omega_bound : omega ≤ 9 / 4 := by sorry

/-- For any rational exponent above the bound, the strict rank test can be
performed with natural powers. The tensor identity is an equality of finite
tables over the rationals. -/
theorem rational_margin {p q : ℕ} (hq : 0 < q) (hp : 9 * q < 4 * p) :
    ∃ v r : ℕ, 2 ≤ v ∧ r ^ q < v ^ p ∧
      Cslib.Tensor.Rank r (Cslib.Tensor.mm v v v : Cslib.Tensor ℚ _ _ _) := by sorry

/-- Encode the two dimensions and three rational coefficient tables by one
natural number. Every candidate can be checked by finite rational arithmetic. -/
abbrev Candidate :=
  Σ v : ℕ, Σ r : ℕ, (Fin r → Fin v × Fin v → ℚ) ×
    (Fin r → Fin v × Fin v → ℚ) × (Fin v × Fin v → Fin r → ℚ)

def readCandidate (n : ℕ) : Candidate :=
  (Encodable.decode n : Option Candidate).getD
    ⟨0, 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩

def valid (p q : ℕ) (x : Candidate) : Prop :=
  2 ≤ x.1 ∧ x.2.1 ^ q < x.1 ^ p ∧
    Cslib.Tensor.restrict (Matrix.of x.2.2.1) (Matrix.of x.2.2.2.1) (Matrix.of x.2.2.2.2)
      (Cslib.Tensor.unit x.2.1) = Cslib.Tensor.mm x.1 x.1 x.1

instance decidableValid (p q : ℕ) (x : Candidate) : Decidable (valid p q x) := by
  unfold valid
  infer_instance

theorem search_terminates {p q : ℕ} (hq : 0 < q) (hp : 9 * q < 4 * p) :
    ∃ n : ℕ, valid p q (readCandidate n) := by sorry

/-- A terminating search at any rational margin p/q > 9/4. This is a
computability result and has no practical running-time guarantee. -/
def search (p q : ℕ) (hq : 0 < q) (hp : 9 * q < 4 * p) : Candidate :=
  readCandidate (Nat.find (search_terminates hq hp))

theorem search_spec {p q : ℕ} (hq : 0 < q) (hp : 9 * q < 4 * p) :
    valid p q (search p q hq hp) := by sorry

theorem search_correct {p q : ℕ} (hq : 0 < q) (hp : 9 * q < 4 * p) :
    let x := search p q hq hp
    2 ≤ x.1 ∧ x.2.1 ^ q < x.1 ^ p ∧ HasAlgorithm x.1 x.2.1 := by sorry

/-- Every real exponent in Lemma 8.3 admits a rational margin at which
the computable search returns a suitable identity. -/
theorem effective_witness {τ : ℝ} (hτ : 9 / 4 < τ) :
    ∃ p q : ℕ, ∃ (hq : 0 < q) (hp : 9 * q < 4 * p),
      let x := search p q hq hp
      2 ≤ x.1 ∧ HasAlgorithm x.1 x.2.1 ∧ (x.2.1 : ℝ) < (x.1 : ℝ) ^ τ := by sorry

end FourierSchur.NineQuarters

end

-- Grid Cutoff
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.1–G.3. The normalized cutoff and its polynomial derivative bounds

Multiplication of the integrand by 4^(5L) cancels in the normalization.
The degree is taken at least one to give a continuous density even for
the unused parameter L = 0.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridCutoff
open GridCutoffKernel Set MeasureTheory
variable {L p : ℕ} {t : ℝ}

def degree (L : ℕ) := max 1 (5*L)
def density (L : ℕ) := term 0 (degree L)
def mass (L : ℕ) := ∫ t in (-1:ℝ)..0, density L t
def g (L : ℕ) (t : ℝ) := (mass L)⁻¹ * ∫ x in (-1:ℝ)..t, density L x

theorem degree_pos (L : ℕ) : 0 < degree L := by sorry

theorem form (L : ℕ) (t : ℝ) :
    density L t = (max 0 (1-(1+2*t)^2))^(degree L) := by sorry

theorem density_cont (L : ℕ) : Continuous (density L) := by sorry

theorem density_nonneg (L : ℕ) (t : ℝ) : 0 ≤ density L t := by sorry

theorem off (L : ℕ) (h : t ≤ -1 ∨ 0 ≤ t) : density L t = 0 := by sorry

theorem on (hL : 1 ≤ L) (ht : t ∈ Icc (-1:ℝ) 0) :
    density L t = (-4*t*(1+t))^(5*L) := by sorry

theorem mass_pos (L : ℕ) : 0 < mass L := by sorry

theorem left (L : ℕ) (ht : t ≤ -1) : g L t = 0 := by sorry

theorem right (L : ℕ) (ht : 0 ≤ t) : g L t = 1 := by sorry

theorem g_deriv (L : ℕ) (t : ℝ) : HasDerivAt (g L) ((mass L)⁻¹ * density L t) t := by sorry

theorem mono (L : ℕ) : Monotone (g L) := by sorry

theorem nonneg (L : ℕ) (t : ℝ) : 0 ≤ g L t := by sorry

theorem le_one (L : ℕ) (t : ℝ) : g L t ≤ 1 := by sorry

theorem mass_lower (hL : 1 ≤ L) : 1 / (10*Real.sqrt L) ≤ mass L := by sorry

theorem norm_reciprocal (hL : 1 ≤ L) : ‖(mass L)⁻¹‖ ≤ 10*(L:ℝ) := by sorry

theorem deriv_eq (L : ℕ) : deriv (g L) = fun t => (mass L)⁻¹ * density L t := by sorry

theorem smooth_to (hp : p ≤ degree L) : ContDiff ℝ (p:ℕ) (g L) := by sorry

theorem smooth (hL : 4 ≤ L) : ContDiff ℝ (4*L:ℕ) (g L) := by sorry

theorem derivative_bound (hL : 4 ≤ L) (hp : p ≤ 4*L) (t : ℝ) :
    ‖iteratedDeriv p (g L) t‖ ≤ (L:ℝ) ^ (4*(p+1)) := by sorry

end FourierSchur.GridCutoff

end
end

-- Grid Primitive Bounds
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Uniform estimates for the oscillatory integral

Instead of splitting at ν = 1, bound the two summands in (1 + ν)J
separately. Bound J by the interval length and νJ by integration by
parts with |m| ≥ 1. This gives 5 as the one-step constant.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.GridPrimitive
variable {f : ℝ → ℂ} {p : ℕ} {M ν : ℝ} {m : ℤ}

theorem norm_wave (ν : ℝ) (m : ℤ) (t : ℝ) : ‖wave (freq ν m) t‖ = 1 := by sorry

theorem norm_wave_neg (ν : ℝ) (m : ℤ) (t : ℝ) : ‖wave (-freq ν m) t‖ = 1 := by sorry

theorem freq_lower (hν : 0 ≤ ν) (hm : m ≠ 0) : ν ≤ ‖freq ν m‖ := by sorry

theorem norm_base (ν : ℝ) (m : ℤ) (hz : ∀ t ≤ -1, f t = 0)
    (hM : ∀ t ≤ 1, ‖f t‖ ≤ M) :
    ∀ t ≤ 1, ‖base (freq ν m) f t‖ ≤ 2*M := by sorry

theorem norm_base_scale (hν : 0 ≤ ν) (hm : m ≠ 0) (hf : ContDiff ℝ 1 f)
    (hz : ∀ t ≤ -1, f t = 0) (hM : ∀ t ≤ 1, ‖f t‖ ≤ M)
    (hM' : ∀ t ≤ 1, ‖deriv f t‖ ≤ M) :
    ∀ t ≤ 1, ‖((1+ν : ℝ) : ℂ) * base (freq ν m) f t‖ ≤ 5*M := by sorry

theorem norm_base_scale_iterated (hν : 0 ≤ ν) (hm : m ≠ 0)
    (hf : ContDiff ℝ (p+1 : ℕ) f) (hz : ∀ t ≤ -1, f t = 0)
    (hM : ∀ q ≤ p+1, ∀ t ≤ 1, ‖iteratedDeriv q f t‖ ≤ M) :
    ∀ t ≤ 1, ‖iteratedDeriv p (fun u => ((1+ν : ℝ) : ℂ) * base (freq ν m) f u) t‖ ≤ 5*M := by sorry

end FourierSchur.GridPrimitive

end
end

-- Grid Primitive Jet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Polynomial coefficients of the Fourier primitive

The order zero primitive has phase mν. Each subsequent coefficient solves
the same transport equation with source given by the previous time derivative.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.GridPrimitive
variable {f : ℝ → ℂ} {p : ℕ}

def scaled (ν : ℝ) (m : ℤ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((1 + ν : ℝ) : ℂ) * base (freq ν m) g t

def J (ν : ℝ) (m : ℤ) : ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0, f => base (freq ν m) f
  | j+1, f => scaled ν m ((if j = 0 then f else 0) - deriv (J ν m j f))

theorem J_zero (ν : ℝ) (m : ℤ) (j : ℕ) (hz : ∀ t ≤ -1, f t = 0) :
    ∀ t ≤ -1, J ν m j f t = 0 := by sorry

theorem J_smooth (ν : ℝ) (m : ℤ) (j : ℕ) (hf : ContDiff ℝ p f) :
    ContDiff ℝ (p+1 : ℕ) (J ν m j f) := by sorry

theorem J_integral (ν : ℝ) (m : ℤ) (f : ℝ → ℂ) (t : ℝ) :
    J ν m 0 f t = ∫ u in (-1:ℝ)..t,
      Complex.exp (-freq ν m * (↑t - ↑u)) * f u := by sorry

theorem phase_eq (ν : ℝ) (m : ℤ) :
    (m : ℂ) * Complex.I * (b ν : ℂ) = (a ν : ℂ) * freq ν m := by sorry

theorem J_eq_zero (ν : ℝ) (m : ℤ) (hf : Continuous f) (t : ℝ) :
    (a ν : ℂ) * deriv (J ν m 0 f) t + (m : ℂ) * Complex.I * (b ν : ℂ) * J ν m 0 f t =
      (a ν : ℂ) * f t := by sorry

theorem scaled_eq {ν : ℝ} (hν : 0 ≤ ν) (m : ℤ) (hf : Continuous f) (t : ℝ) :
    (a ν : ℂ) * deriv (scaled ν m f) t + (m : ℂ) * Complex.I * (b ν : ℂ) * scaled ν m f t =
      f t := by sorry

theorem J_eq_succ {ν : ℝ} (hν : 0 ≤ ν) (m : ℤ) (j : ℕ) (hf : Continuous f) (t : ℝ) :
    (a ν : ℂ) * deriv (J ν m (j+1) f) t +
      (m : ℂ) * Complex.I * (b ν : ℂ) * J ν m (j+1) f t =
        (if j = 0 then f t else 0) - deriv (J ν m j f) t := by sorry

theorem J_mode_zero (ν : ℝ) (j : ℕ) (hf : Continuous f) : J ν 0 (j+1) f = 0 := by sorry

end FourierSchur.GridPrimitive

end
end

-- Grid Probe
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Taylor expansion of a one-step average

A probe is a linear observation of a trajectory with norm at most one
on the unit time interval. Subtracting the mean and integrating once
reduces evaluation to the mean plus a bounded observation of the first
derivative. Iteration gives the same inverse averaging expansion as
χ(hD) in (G.3), with an explicit integral remainder at each stage.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSymbol

open Set MeasureTheory intervalIntegral

structure Probe where
  read : (ℝ → ℂ) → ℂ
  add : ∀ f g, Continuous f → Continuous g → read (f+g) = read f + read g
  scale : ∀ z : ℂ, ∀ f, Continuous f → read (fun t => z*f t) = z * read f
  norm : ∀ (f : ℝ → ℂ) (C : ℝ), Continuous f → (∀ t ∈ Icc (0:ℝ) 1, ‖f t‖ ≤ C) → ‖read f‖ ≤ C

namespace Probe

variable {f g : ℝ → ℂ} {C : ℝ}

def start : Probe where
  read f := f 0
  add _ _ _ _ := rfl
  scale _ _ _ := rfl
  norm f C _ h := h 0 (left_mem_Icc.mpr zero_le_one)

def prim (f : ℝ → ℂ) (t : ℝ) := ∫ u in (0:ℝ)..t, f u

theorem prim_cont (hf : Continuous f) : Continuous (prim f) := by sorry

theorem prim_add (hf : Continuous f) (hg : Continuous g) : prim (f+g) = prim f + prim g := by sorry

theorem prim_scale (z : ℂ) (f : ℝ → ℂ) :
    prim (fun t => z*f t) = (fun t => z*prim f t) := by sorry

theorem prim_norm (h : ∀ t ∈ Icc (0:ℝ) 1, ‖f t‖ ≤ C) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖prim f t‖ ≤ C := by sorry

def mean : Probe where
  read f := prim f 1
  add _ _ hf hg := congrFun (prim_add hf hg) 1
  scale z f _ := congrFun (prim_scale z f) 1
  norm _ _ _ h := prim_norm h 1 (right_mem_Icc.mpr zero_le_one)

def c (P : Probe) := P.read 1

theorem c_norm (P : Probe) : ‖P.c‖ ≤ 1 := by sorry

theorem const_read (P : Probe) (z : ℂ) : P.read (fun _ => z) = z*P.c := by sorry

/-- The next normalized remainder functional. -/
def nextProbe (P : Probe) : Probe where
  read f := (P.read (prim f) - P.c*mean.read (prim f))/2
  add f g hf hg := by
    rw [prim_add hf hg, P.add _ _ (prim_cont hf) (prim_cont hg),
      mean.add _ _ (prim_cont hf) (prim_cont hg)]
    ring
  scale z f hf := by
    rw [prim_scale, P.scale _ _ (prim_cont hf), mean.scale _ _ (prim_cont hf)]
    ring
  norm f C hf h := by
    have h₁ := P.norm _ C (prim_cont hf) (prim_norm h)
    have h₂ := mean.norm _ C (prim_cont hf) (prim_norm h)
    have h₃ := (norm_mul_le P.c (mean.read (prim f))).trans
      ((mul_le_of_le_one_left (norm_nonneg _) P.c_norm).trans h₂)
    rw [norm_div,Complex.norm_ofNat]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      ((norm_sub_le _ _).trans ((add_le_add h₁ h₃).trans (le_of_eq (by ring))))

theorem fundamental (P : Probe) (h : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g) :
    P.read f = P.c * mean.read f + 2*P.nextProbe.read g := by sorry

end Probe
end FourierSchur.GridSymbol

end
end

-- Grid Gaussian
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Analytic part of the piecewise polynomial preparation in Appendix E.1.
Taylor polynomials are used only on a cell-aligned window of radius
O(√(κ+u+1)). Relative error on that window avoids dependence on the size of
the monomial coefficient or the number of grid points. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Finset Polynomial
open scoped Real
namespace FourierSchur.GridGaussian

open FourierSchur.Grid FourierSchur.Shears

def tolerance (κ : ℕ) : ℝ := ((2:ℝ)^κ)⁻¹

def budget (κ u : ℕ) : ℕ := 2*κ+u+4

def terms (κ u : ℕ) : ℕ := 30 * budget κ u + κ + 3

def gaussianPolynomial (κ u : ℕ) : ℂ[X] :=
  ∑ j ∈ range (terms κ u), C ((j.factorial:ℂ)⁻¹) * (C (-1/2) * X^2)^j

def envelope (x : ℝ) : ℂ := Real.exp (-x^2/2)

def gaussian (x : ℝ) : ℂ := envelope x / (√(√π):ℂ)

theorem gaussian_norm_sq (x : ℝ) : ‖gaussian x‖^2 = Real.exp (-x^2) / √π := by sorry

theorem gaussian_norm_integral : (∫ x, ‖gaussian x‖^2) = 1 := by sorry

theorem degree_gaussian (κ u : ℕ) :
    (gaussianPolynomial κ u).natDegree ≤ 2 * terms κ u := by sorry

theorem gaussian_eval (κ u : ℕ) (x : ℝ) :
    (gaussianPolynomial κ u).eval (x:ℂ) =
      ∑ j ∈ range (terms κ u), ((↑((-x^2/2):ℝ) : ℂ)^j / (j.factorial:ℂ)) := by sorry

theorem exp_power_two (n : ℕ) : Real.exp n ≤ (2:ℝ)^(2*n) := by sorry

theorem exp_decay (n : ℕ) : Real.exp (-(n:ℝ)) ≤ tolerance n := by sorry

/-- Relative approximation of exp(-s) by n terms whenever 3s ≤ B.
We use (2s)^n/n! ≤ exp(2s) together with a geometric tail. -/
theorem relative_taylor {s : ℝ} (hs : 0 ≤ s) (B κ : ℕ) (hb : 3*s ≤ B) :
    let n := 2*B + κ + 1
    ‖(Real.exp (-s) : ℂ) - ∑ j ∈ range n, ((↑(-s) : ℂ)^j / (j.factorial:ℂ))‖ ≤
      tolerance κ * Real.exp (-s) := by sorry

theorem envelope_error (κ u : ℕ) {x : ℝ} (hx : x^2 ≤ 10 * (budget κ u : ℝ)) :
    ‖envelope x - (gaussianPolynomial κ u).eval (x:ℂ)‖ ≤ tolerance (κ+2) * ‖envelope x‖ := by sorry

theorem tolerance_pos (κ : ℕ) : 0 < tolerance κ := by sorry

theorem tolerance_le_one (κ : ℕ) : tolerance κ ≤ 1 := by sorry

theorem tolerance_succ (κ : ℕ) : tolerance (κ+2) = tolerance κ / 4 := by sorry

theorem envelope_product_error (κ u : ℕ) {x y : ℝ}
    (hx : x^2 ≤ 10 * (budget κ u : ℝ)) (hy : y^2 ≤ 10 * (budget κ u : ℝ)) :
    ‖envelope x * envelope y -
      (gaussianPolynomial κ u).eval (x:ℂ) * (gaussianPolynomial κ u).eval (y:ℂ)‖ ≤
      (3 * tolerance (κ+2)) * ‖envelope x * envelope y‖ := by sorry

def reference (x : ℝ) : ℝ := Real.exp (-x^2 / 4) / √π

theorem reference_pos (x : ℝ) : 0 < reference x := by sorry

theorem reference_integral : (∫ x, reference x) = 2 := by sorry

theorem power_tail (κ u : ℕ) :
    (2:ℝ)^u * Real.exp (-(budget κ u:ℝ)) ≤ tolerance (κ+2)^2 := by sorry

theorem outside_real (κ : ℕ) (x : ℝ) (hx : 4*(budget κ 0:ℝ) ≤ x^2) :
    ‖gaussian x‖^2 ≤ tolerance (κ+2)^2 * reference x := by sorry

theorem complex_radius (x y : ℝ) : ‖Complex.mk x y‖^2 = x^2+y^2 := by sorry

theorem outside_complex (κ u : ℕ) (x y : ℝ) (hx : 4*(budget κ u:ℝ) ≤ x^2+y^2) :
    ‖occupation u (Complex.mk x y)‖^2 ≤
      tolerance (κ+2)^2 * (reference x * reference y) := by sorry

def wave (u : ℕ) (p : ℝ × ℝ) : ℂ := occupation u (Complex.mk p.1 p.2)

theorem wave_integral (u : ℕ) : (∫ p, ‖wave u p‖^2) = 1 := by sorry

def planePolynomial (κ u : ℕ) (p : ℝ × ℝ) : ℂ :=
  Complex.mk p.1 p.2 ^ u *
    ((gaussianPolynomial κ u).eval (p.1:ℂ) * (gaussianPolynomial κ u).eval (p.2:ℂ))
    / (Real.sqrt (π * u.factorial) : ℂ)

def linePolynomial (κ : ℕ) : ℂ[X] :=
  C ((√(√π):ℂ)⁻¹) * gaussianPolynomial κ 0

theorem wave_formula (u : ℕ) (p : ℝ × ℝ) :
    wave u p = Complex.mk p.1 p.2 ^ u * (envelope p.1 * envelope p.2)
      / (Real.sqrt (π * u.factorial) : ℂ) := by sorry

theorem plane_relative (κ u : ℕ) (p : ℝ × ℝ)
    (hx : p.1^2 ≤ 10 * (budget κ u : ℝ)) (hy : p.2^2 ≤ 10 * (budget κ u : ℝ)) :
    ‖wave u p - planePolynomial κ u p‖ ≤ 3 * tolerance (κ+2) * ‖wave u p‖ := by sorry

theorem line_relative (κ : ℕ) (x : ℝ) (hx : x^2 ≤ 10 * (budget κ 0 : ℝ)) :
    ‖gaussian x - (linePolynomial κ).eval (x:ℂ)‖ ≤ 3 * tolerance (κ+2) * ‖gaussian x‖ := by sorry

def majorant {α : Type*} (κ : ℕ) (f : α → ℂ) (w : α → ℝ) (x : α) : ℝ :=
  (3*tolerance (κ+2))^2 * ‖f x‖^2 + tolerance (κ+2)^2 * w x

theorem majorant_nonneg {α : Type*} (κ : ℕ) (f : α → ℂ)
    {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (x : α) : 0 ≤ majorant κ f w x := by sorry

theorem majorant_integral {α : Type*} [MeasureSpace α] (κ : ℕ)
    (f : α → ℂ) (w : α → ℝ) (hf : (∫ x, ‖f x‖^2) = 1)
    (hw : (∫ x, w x) ∈ Set.Ioc (0:ℝ) 4) :
    Integrable (majorant κ f w) ∧ (∫ x, majorant κ f w x) ≤ tolerance κ ^ 2 := by sorry

def planeRef (p : ℝ × ℝ) : ℝ := reference p.1 * reference p.2

theorem planeRef_integral : (∫ p, planeRef p) = 4 := by sorry

theorem line_budget (κ : ℕ) :
    Integrable (majorant κ gaussian reference) ∧
    (∫ x, majorant κ gaussian reference x) ≤ tolerance κ ^ 2 := by sorry

theorem plane_budget (κ u : ℕ) :
    Integrable (majorant κ (wave u) planeRef) ∧
    (∫ p, majorant κ (wave u) planeRef p) ≤ tolerance κ ^ 2 := by sorry

end FourierSchur.GridGaussian

end
end

-- Rounded Taylor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix E.3, rounded matrix exponential

The control approximation uses nearest-integer rounding of the real and
imaginary parts after each factorial recurrence step. We give an explicit
fractional precision and a uniform bound in spectral norm.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.RoundedTaylor

open Finset NormedSpace Shears
open scoped Matrix.Norms.L2Operator

def dyadic (b : ℕ) (x : ℝ) : ℝ := (round (x * 2^b) : ℝ) / 2^b

theorem dyadic_error (b : ℕ) (x : ℝ) :
    |dyadic b x - x| ≤ (1 / 2) * ((2:ℝ)^b)⁻¹ := by sorry

def nearest (b : ℕ) (z : ℂ) : ℂ := Complex.mk (dyadic b z.re) (dyadic b z.im)

theorem nearest_error (b : ℕ) (z : ℂ) :
    ‖nearest b z - z‖ ≤ ((2:ℝ)^b)⁻¹ := by sorry

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem entry_error (D : Matrix I I ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i j, ‖D i j‖ ≤ δ) :
    ‖D‖ ≤ (Fintype.card I : ℝ) * δ := by sorry

def roundMatrix (b : ℕ) (D : Matrix I I ℂ) : Matrix I I ℂ := D.map (nearest b)

theorem roundMatrix_error (b : ℕ) (D : Matrix I I ℂ) :
    ‖roundMatrix b D - D‖ ≤ (Fintype.card I : ℝ) * ((2:ℝ)^b)⁻¹ := by sorry

def rounded (b : ℕ) (X : Matrix I I ℂ) : ℕ → Matrix I I ℂ
  | 0 => 1
  | n + 1 => roundMatrix b (nextTerm X n (rounded b X n))

theorem round_step (b : ℕ) (X : Matrix I I ℂ) (n : ℕ) :
    ‖rounded b X (n+1) - nextTerm X n (rounded b X n)‖ ≤
      (Fintype.card I : ℝ) * ((2:ℝ)^b)⁻¹ := by sorry

def precision (κ a : ℕ) : ℕ := 3*κ + 4 + Nat.clog 2 a

theorem precision_error (κ a : ℕ) :
    (((2*κ+1 : ℕ) : ℝ) + 2) * (2 * (a * ((2:ℝ)^precision κ a)⁻¹)) ≤
      (2 : ℝ)⁻¹ ^ (2*κ + 1) := by sorry

def control (κ : ℕ) (H : Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ n ∈ range (2*κ+1+2), rounded (precision κ (Fintype.card I)) (Complex.I • H) n

theorem control_error [Nonempty I] (κ : ℕ) (H : Matrix I I ℂ) (hH : ‖H‖ ≤ 1) :
    ‖control κ H - exp (Complex.I • H)‖ ≤ ((2 : ℝ)⁻¹ ^ κ) ^ 2 := by sorry

end FourierSchur.RoundedTaylor

end
end

-- Shear Gradient
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Partial derivatives of Gaussian occupation arrays (E.3)

The derivative in any real unit direction of a complex coordinate is the
difference of a lowering term and a coordinate times the original wave.
Both terms have dimension-independent bounds on each occupation subspace.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.ShearGradient

open MeasureTheory Finset Shears
open scoped InnerProductSpace

theorem lower_coefficient (u : ℕ) (z : ℂ) :
    (u : ℂ) * z ^ (u - 1) * (Real.exp (-‖z‖ ^ 2 / 2) : ℂ) /
      (Real.sqrt (Real.pi * u.factorial) : ℂ) =
      (Real.sqrt (u : ℝ) : ℂ) * occupation (u - 1) z := by sorry

theorem occupation_derivative (u : ℕ) (z v : ℂ) :
    HasDerivAt (fun t : ℝ => occupation u (z + t * v))
      (v * (Real.sqrt (u : ℝ) : ℂ) * occupation (u-1) z -
        (⟪z,v⟫_ℝ : ℂ) * occupation u z) 0 := by sorry

variable {I : Type*} [Fintype I] [DecidableEq I]

def lowerAt (i : I) (u : I → ℕ) : I → ℕ := fun j => u j - if j = i then 1 else 0

def path (i : I) (v : ℂ) (z : I → ℂ) (t : ℝ) : I → ℂ :=
  Function.update z i (z i + t * v)

theorem array_derivative (i : I) (v : ℂ) (u : I → ℕ) (z : I → ℂ) :
    HasDerivAt (fun t : ℝ => array u (path i v z t))
      (v * (Real.sqrt (u i : ℝ) : ℂ) * array (lowerAt i u) z -
        (⟪z i,v⟫_ℝ : ℂ) * array u z) 0 := by sorry

def wave (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) (z : I → ℂ) :=
  ∑ u ∈ s, x u * array u z

def lowerWave (i : I) (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) (z : I → ℂ) :=
  ∑ u ∈ s, x u * (Real.sqrt (u i : ℝ) : ℂ) * array (lowerAt i u) z

theorem wave_derivative (i : I) (v : ℂ) (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) (z : I → ℂ) :
    HasDerivAt (fun t : ℝ => wave s x (path i v z t))
      (v * lowerWave i s x z - (⟪z i,v⟫_ℝ : ℂ) * wave s x z) 0 := by sorry

def lowered (i : I) (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) :
    Lp ℂ 2 (volume : Measure (I → ℂ)) :=
  ∑ u ∈ s, (x u * (Real.sqrt (u i : ℝ) : ℂ)) • basisWave (lowerAt i u)

theorem lowered_representative (i : I) (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) :
    ⇑(lowered i s x) =ᵐ[volume] lowerWave i s x := by sorry

omit [Fintype I] in
theorem lower_eq {u v : I → ℕ} {i : I} (hu : u i ≠ 0) (hv : v i ≠ 0)
    (h : lowerAt i u = lowerAt i v) : u = v := by sorry

theorem lowered_norm (i : I) (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) :
    ‖lowered i s x‖ ^ 2 = ∑ u ∈ s, ‖x u‖ ^ 2 * (u i : ℝ) := by sorry

theorem lower_radius (i : I) (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) :
    ‖lowered i s x‖ ^ 2 ≤ ‖shiftedWave i s x‖ ^ 2 := by sorry

omit [DecidableEq I] in
theorem integral_square (f : Lp ℂ 2 (volume : Measure (I → ℂ))) :
    (∫ z, ‖f z‖ ^ 2) = ‖f‖ ^ 2 := by sorry

def partialWave (i : I) (v : ℂ) (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) (z : I → ℂ) :=
  deriv (fun t : ℝ => wave s x (path i v z t)) 0

theorem partial_estimate (i : I) {v : ℂ} (hv : ‖v‖ = 1)
    (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) :
    ∀ᵐ z ∂volume, ‖partialWave i v s x z‖ ^ 2 ≤
      2 * (‖lowered i s x z‖ ^ 2 + ‖shiftedWave i s x z‖ ^ 2) := by sorry

theorem partial_integrable (i : I) {v : ℂ} (hv : ‖v‖ = 1)
    (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) :
    Integrable (fun z => ‖partialWave i v s x z‖ ^ 2) volume ∧
    (∫ z, ‖partialWave i v s x z‖ ^ 2) ≤ 4 * ‖shiftedWave i s x‖ ^ 2 := by sorry

theorem gradient_bound (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l) :
    (∑ i, ((∫ z, ‖partialWave i 1 s x z‖ ^ 2) +
      (∫ z, ‖partialWave i Complex.I s x z‖ ^ 2))) ≤
        8 * ((Fintype.card I : ℝ) + l) := by sorry

end FourierSchur.ShearGradient

end
end

-- Tensor Action Span
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 8.1. Pure powers span every complex symmetric power -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorAction
open Finset Shears
open scoped Classical
variable {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def purePower (m : ℕ) (v : I → ℂ) (s : Fin m → I) : ℂ := ∏ j, v (s j)

theorem linear_sum (φ : Module.Dual ℂ ((Fin m → I) → ℂ)) (x : (Fin m → I) → ℂ) :
    φ x = ∑ t, x t * φ (Pi.single t 1) := by sorry

theorem pure_vanish (φ : Module.Dual ℂ ((Fin m → I) → ℂ))
    (hφ : ∀ v : I → ℂ, φ (purePower m v) = 0) (u : I → ℕ) :
    ∑ t ∈ words m u, φ (Pi.single t 1) = 0 := by sorry

theorem pure_span (x : (Fin m → I) → ℂ) :
    x ∈ Submodule.span ℂ (Set.range (purePower m (I := I))) ↔ SymmetricRow x := by sorry

end FourierSchur.TensorAction

end
end
