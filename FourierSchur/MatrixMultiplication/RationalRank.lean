import FourierSchur.Foundations.MatrixMultiplication
import Mathlib.Data.BitVec
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Encodable.Pi
import Vendor.CslibFrontier.Foundations.LinearAlgebra.Tensor.Round
import FourierSchur.Discretization.GridCutoffKernel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import FourierSchur.Foundations.ErrorBounds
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
    max 1 ((q.cap : ℝ) / q.D) ≤ 2 * radius m W := by
  have hD : (0:ℝ) < q.D := by exact_mod_cast Nat.lt_of_succ_le hg.pos
  have hc : (q.cap:ℝ) * q.cap ≤ (m:ℝ) * (3 * (q.D : ℝ)^2) := by
    exact_mod_cast Nat.mul_le_mul hg.size hg.area
  have hv : (q.cap:ℝ) / q.D ≤ W := by
    rw [div_le_iff₀ hD, mul_comm]
    exact_mod_cast hg.width
  have hs : (q.cap:ℝ) / q.D ≤ 2 * Real.sqrt m := by
    rw [div_le_iff₀ hD]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq (q.cap:ℝ)]
    nlinarith only [hc, show 0 ≤ (m:ℝ) * (q.D:ℝ)^2 by positivity]
  refine max_le (by linarith [radius_one hm hw]) ?_
  unfold radius
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact le_min (by linarith [Nat.cast_nonneg (α:=ℝ) W]) hs

theorem tensor_bound (hm : 1 ≤ m) (hw : 1 ≤ W) (hk : 1 ≤ K)
    (hg : ∀ q ∈ xs, Good m W P q) :
    ∀ a ∈ xs.flatMap Chunk.tensors, (a:ℝ) ≤ radius m W * (2*(K:ℝ)*P) := by
  intro a ha
  obtain ⟨u,hu,ha⟩ := List.mem_flatMap.mp ha
  have h := hg u hu
  have hr := radius_nonneg m W
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  calc
    _ ≤ 2 * radius m W * P := (h.bound a ha).trans
      (mul_le_mul_of_nonneg_right (scale_radius hm hw h) (Nat.cast_nonneg _))
    _ ≤ 2 * radius m W * P * K := le_mul_of_one_le_right (by positivity) hk'
    _ = _ := by ring

theorem tensor_totals (hg : ∀ q ∈ xs, Good m W P q) :
    ((xs.flatMap Chunk.tensors).map (· ^ 2)).sum ≤ (xs.map Chunk.cap).sum * P ∧
    (xs.map Chunk.gates).sum ≤ (xs.map Chunk.cap).sum * P := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    have h := hg q (List.mem_cons_self ..)
    obtain ⟨hs,hw⟩ := ih (fun r hr => hg r (List.mem_cons_of_mem q hr))
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons, add_mul]
    exact ⟨Nat.add_le_add h.mass hs,Nat.add_le_add h.work hw⟩

theorem chunk_cost (hg : ∀ q ∈ xs, Good m W P q) (ha : (xs.map Chunk.cap).sum ≤ K*m) :
    ((xs.flatMap Chunk.tensors).map (· ^ 2)).sum ≤ m * (2*K*P) ∧
    (xs.map Chunk.gates).sum ≤ 2*K*P*m := by
  have h : (xs.map Chunk.cap).sum * P ≤ m * (2*K*P) := by
    calc
      _ ≤ K*m*P := Nat.mul_le_mul_right _ ha
      _ ≤ 2*(K*m*P) := Nat.le_mul_of_pos_left _ (by decide)
      _ = _ := by ring
  obtain ⟨hs,hw⟩ := tensor_totals hg
  exact ⟨hs.trans h,(hw.trans h).trans_eq (Nat.mul_comm _ _)⟩

theorem sum_list_get {α : Type} [AddCommMonoid α] (l : List ℕ) (f : ℕ → α) :
    ∑ i, f (l.get i) = (l.map f).sum := by
  have h := congrArg (fun t => (t.map f).sum) (List.ofFn_get l)
  simpa only [List.map_ofFn, List.sum_ofFn] using! h

theorem tensor_node (calls : List ℕ) (xs : List Chunk)
    (hm : 1 ≤ m) (hw : 1 ≤ W) (hk : 1 ≤ K)
    (hc : ∀ c ∈ calls, 2 ≤ c) (hh : 2*calls.sum ≤ m)
    (hg : ∀ q ∈ xs, Good m W P q) (ha : (xs.map Chunk.cap).sum ≤ K*m) :
    ∃ D : Node m W (2*(K:ℝ)*P), List.ofFn D.d = calls ∧
      List.ofFn D.a = xs.flatMap Chunk.tensors ∧ (xs.map Chunk.gates).sum ≤ 2*K*P*m := by
  obtain ⟨hs,hw'⟩ := chunk_cost hg ha
  let a := xs.flatMap Chunk.tensors
  have h₁ : (∑ i, (calls.get i:ℝ)) ≤ (m:ℝ) / 2 := by
    have h : ∑ i, calls.get i = calls.sum := by simp
    rw [← Nat.cast_sum, h, le_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm]
    exact_mod_cast hh
  have h₂ : (∑ i, (a.get i:ℝ)^2) ≤ (m:ℝ) * (2*K*P) := by
    have h : (∑ i, (a.get i)^2) ≤ m * (2*K*P) :=
      (sum_list_get a (· ^ 2)).trans_le hs
    exact_mod_cast h
  have h₃ : ∀ i, (a.get i:ℝ) ≤ radius m W * (2*(K:ℝ)*P) :=
    fun i => tensor_bound hm hw hk hg _ (List.get_mem a i)
  exact ⟨⟨calls.length,calls.get,a.length,a.get,fun i => hc _ (List.get_mem calls i),h₁,h₂,h₃⟩,
    List.ofFn_get calls,List.ofFn_get a,hw'⟩

end FourierSchur.RecursionNode

end
end

-- Modular Product
section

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
      bits w (zCombine a (X.submatrix (indexEquiv v k) (indexEquiv v k))) := by
  funext i j
  simp only [bits, block, linear, zCombine, dot, zSlice, Matrix.of_apply, Matrix.submatrix_apply,
    Int.cast_sum, Int.cast_mul, Fintype.sum_prod_type]

theorem recursive_correct {a b c : Fin R → ZMat v} (h : ZIdentity d a b c)
    (w k : ℕ) (X Y : ZMat (v ^ k)) :
    recursive a b c w k (bits w X, bits w Y) =
      fun i j => (((d : ℤ)^k * (X * Y) i j : ℤ) : BitVec w) := by
  induction k with
  | zero =>
    funext i j
    change ZMat 1 at X Y
    change Fin 1 at i j
    change (X i j : BitVec w) * (Y i j : BitVec w) = (((d:ℤ)^0 * (X * Y) i j : ℤ) : BitVec w)
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i j
    simp [Matrix.mul_apply]
  | succ k ih =>
    let e := indexEquiv v k
    funext i j
    obtain ⟨⟨s,i⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨t,j⟩, rfl⟩ := e.surjective j
    have he := integer_block h (X.submatrix e e) (Y.submatrix e e) i j s t
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_apply] at he
    simp only [recursive, merge, linear, block_bits, ih, show indexEquiv v k = e from rfl,
      Equiv.symm_apply_apply]
    rw [pow_succ (d:ℤ), mul_assoc ((d:ℤ)^k), he, Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Int.cast_mul]
    ring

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
    extend N w X = bits w (zPad N (signed X)) := by
  funext i j
  simp only [extend, bits, zPad, signed, Matrix.of_apply]
  split
  · rfl
  · exact (Int.cast_zero).symm

theorem scaled_correct {a b c : Fin R → ZMat v} (h : ZIdentity d a b c) (hv : 2 ≤ v)
    (w : ℕ) (x : Inputs n p) (i j : Fin n) :
    scaled hv a b c w x i j =
      BitVec.ofInt w ((d:ℤ)^Nat.clog v n * (signed x.1 * signed x.2) i j) := by
  simp only [scaled, extend_eq, recursive_correct h]
  have hc := congrArg (fun A : ZMat n => A i j)
    (zCrop_product (Nat.le_pow_clog hv n) (signed x.1) (signed x.2))
  simp only [Matrix.submatrix_apply] at hc
  rw [hc]
  rfl

def product (x : Inputs n p) : Words n (outWidth n p) :=
  bits (outWidth n p) (signed x.1 * signed x.2)

theorem entry_size (x : Inputs n p) (i j : Fin n) :
    |(signed x.1 * signed x.2) i j| < (2 : ℤ)^(outWidth n p - 1) := by
  have habs (y : BitVec p) : |y.toInt| ≤ (2:ℤ)^p := by
    refine (abs_le.mpr ⟨BitVec.le_toInt y, BitVec.toInt_lt.le⟩).trans ?_
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le ..)
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k, |signed x.1 i k * signed x.2 k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, ((2:ℤ)^p * 2^p) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul]
      exact mul_le_mul (habs _) (habs _) (abs_nonneg _) (by positivity)
    _ = (n:ℤ) * (2^(2*p)) := by simp [two_mul, pow_add]
    _ ≤ (2:ℤ)^Nat.clog 2 n * 2^(2*p) := by
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n) (by positivity)
    _ < _ := by
      rw [← pow_add]
      exact pow_lt_pow_right₀ (by decide) (by unfold outWidth; omega)

theorem product_exact (x : Inputs n p) :
    signed (product x) = signed x.1 * signed x.2 := by
  ext i j
  change (BitVec.ofInt (outWidth n p) _).toInt = _
  exact BitVec.toInt_ofInt_eq_self (by unfold outWidth; omega)
    (abs_lt.mp (entry_size x i j)).1.le (abs_lt.mp (entry_size x i j)).2

end FourierSchur.ModularProduct

end

-- Nine Quarters
section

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
    HasAlgorithm v r := by
  obtain ⟨α, β, γ, h⟩ := h
  refine ⟨fun t => encode (α t), fun t => encode (β t),
    fun t => Matrix.of (fun i j => γ (i,j) t), ?_⟩
  intro X Y
  let A := fun p : Fin v × Fin v => X p.1 p.2
  let B := fun p : Fin v × Fin v => Y p.1 p.2
  ext i j
  have he := Cslib.Tensor.bil_mm v v v A B (i,j)
  rw [← h, Cslib.Tensor.bil_restrict] at he
  refine he.symm.trans ?_
  simp only [Matrix.mulVec, dotProduct, Cslib.Tensor.bil_unit, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, encode, LinearMap.coe_mk,
    AddHom.coe_mk, A, B]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Lemma 8.3. The rational bilinear rank estimate holds without an external
rank hypothesis. The witness has a finite rational table on each leg. -/
theorem nine_quarters : RankEstimate (9 / 4) := by
  intro τ hτ
  obtain ⟨v, r, hv, hr, ht⟩ := Cslib.Tensor.exists_rank_mm_lt_rpow (K := ℚ) hτ
  exact ⟨v, r, hv, of_tensor_rank ht, hr⟩

theorem omega_bound : omega ≤ 9 / 4 :=
  omega_le_nine_quarters nine_quarters

/-- For any rational exponent above the bound, the strict rank test can be
performed with natural powers. The tensor identity is an equality of finite
tables over the rationals. -/
theorem rational_margin {p q : ℕ} (hq : 0 < q) (hp : 9 * q < 4 * p) :
    ∃ v r : ℕ, 2 ≤ v ∧ r ^ q < v ^ p ∧
      Cslib.Tensor.Rank r (Cslib.Tensor.mm v v v : Cslib.Tensor ℚ _ _ _) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hτ : (9:ℝ) / 4 < p / (q:ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num) hq', mul_comm (p : ℝ)]
    exact_mod_cast hp
  obtain ⟨v, r, hv, hr, ht⟩ := Cslib.Tensor.exists_rank_mm_lt_rpow (K := ℚ) hτ
  refine ⟨v, r, hv, ?_, ht⟩
  have hh := pow_lt_pow_left₀ hr (Nat.cast_nonneg _) hq.ne'
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), div_mul_cancel₀ _ hq'.ne',
    Real.rpow_natCast] at hh
  exact_mod_cast hh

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
    ∃ n : ℕ, valid p q (readCandidate n) := by
  obtain ⟨v, r, hv, hr, α, β, γ, h⟩ := rational_margin hq hp
  let x : Candidate := ⟨v, r, (fun i j => α i j), (fun i j => β i j), (fun i j => γ i j)⟩
  have hx : readCandidate (Encodable.encode x) = x := by simp [readCandidate]
  refine ⟨Encodable.encode x, ?_⟩
  rw [hx]
  exact ⟨hv, hr, h⟩

/-- A terminating search at any rational margin p/q > 9/4. This is a
computability result and has no practical running-time guarantee. -/
def search (p q : ℕ) (hq : 0 < q) (hp : 9 * q < 4 * p) : Candidate :=
  readCandidate (Nat.find (search_terminates hq hp))

theorem search_spec {p q : ℕ} (hq : 0 < q) (hp : 9 * q < 4 * p) :
    valid p q (search p q hq hp) :=
  Nat.find_spec (search_terminates hq hp)

theorem search_correct {p q : ℕ} (hq : 0 < q) (hp : 9 * q < 4 * p) :
    let x := search p q hq hp
    2 ≤ x.1 ∧ x.2.1 ^ q < x.1 ^ p ∧ HasAlgorithm x.1 x.2.1 := by
  let x := search p q hq hp
  obtain ⟨hv, hr, h⟩ := search_spec hq hp
  exact ⟨hv, hr, of_tensor_rank ⟨Matrix.of x.2.2.1, Matrix.of x.2.2.2.1,
    Matrix.of x.2.2.2.2, h⟩⟩

/-- Every real exponent in Lemma 8.3 admits a rational margin at which
the computable search returns a suitable identity. -/
theorem effective_witness {τ : ℝ} (hτ : 9 / 4 < τ) :
    ∃ p q : ℕ, ∃ (hq : 0 < q) (hp : 9 * q < 4 * p),
      let x := search p q hq hp
      2 ≤ x.1 ∧ HasAlgorithm x.1 x.2.1 ∧ (x.2.1 : ℝ) < (x.1 : ℝ) ^ τ := by
  have ht : 0 < 4 * τ - 9 := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (4 * τ - 9))
  have hkp : 0 < k := by exact_mod_cast lt_trans (by positivity : (0:ℝ) < 1 / (4 * τ - 9)) hk
  let p := 9 * k + 1
  let q := 4 * k
  have hq : 0 < q := by unfold q; omega
  have hp : 9 * q < 4 * p := by unfold p q; omega
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hpt : (p:ℝ) / q < τ := by
    rw [div_lt_iff₀ hq']
    unfold p q
    push_cast
    linarith [(div_lt_iff₀ ht).mp hk]
  let x := search p q hq hp
  obtain ⟨hv, hr, ha⟩ := search_correct hq hp
  refine ⟨p, q, hq, hp, hv, ha, ?_⟩
  have hv' : (1 : ℝ) < x.1 := by exact_mod_cast show 1 < x.1 from hv
  refine lt_trans ?_ (Real.rpow_lt_rpow_of_exponent_lt hv' hpt)
  by_contra! h
  have hle := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) h q
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), div_mul_cancel₀ _ hq'.ne',
    Real.rpow_natCast] at hle
  exact (not_lt_of_ge hle) (by exact_mod_cast hr)

end FourierSchur.NineQuarters

end

-- Grid Cutoff
section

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

theorem degree_pos (L : ℕ) : 0 < degree L := by unfold degree; omega

theorem form (L : ℕ) (t : ℝ) :
    density L t = (max 0 (1-(1+2*t)^2))^(degree L) := by
  simp [density,term,clipped,q,u]

theorem density_cont (L : ℕ) : Continuous (density L) := continuous_term _ _

theorem density_nonneg (L : ℕ) (t : ℝ) : 0 ≤ density L t := by
  rw [form]
  exact pow_nonneg (le_max_left _ _) _

theorem off (L : ℕ) (h : t ≤ -1 ∨ 0 ≤ t) : density L t = 0 := by
  have hx : 1-(1+2*t)^2 ≤ 0 := by rcases h with h|h <;> nlinarith
  rw [form,max_eq_left hx,zero_pow (degree_pos L).ne']

theorem on (hL : 1 ≤ L) (ht : t ∈ Icc (-1:ℝ) 0) :
    density L t = (-4*t*(1+t))^(5*L) := by
  have h : 1-(1+2*t)^2 = -4*t*(1+t) := by ring
  have hn : 0 ≤ -4*t*(1+t) := mul_nonneg (by linarith [ht.2]) (by linarith [ht.1])
  rw [form,h,max_eq_right hn,degree,max_eq_right (by omega)]

theorem mass_pos (L : ℕ) : 0 < mass L := by
  apply intervalIntegral.integral_pos (by norm_num : (-1:ℝ)<0) (density_cont L).continuousOn
    (fun t _ => density_nonneg L t)
  refine ⟨-1/2,by constructor <;> norm_num,?_⟩
  rw [form]
  norm_num

theorem left (L : ℕ) (ht : t ≤ -1) : g L t = 0 := by
  have e : EqOn (density L) (fun _ => (0:ℝ)) (uIcc (-1) t) := by
    rw [uIcc_of_ge ht]
    exact fun x hx => off L (.inl hx.2)
  rw [g,intervalIntegral.integral_congr e]
  simp

theorem right (L : ℕ) (ht : 0 ≤ t) : g L t = 1 := by
  have e : EqOn (density L) (fun _ => (0:ℝ)) (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    exact fun x hx => off L (.inr hx.1)
  rw [g,← intervalIntegral.integral_add_adjacent_intervals
    ((density_cont L).intervalIntegrable (-1) 0) ((density_cont L).intervalIntegrable 0 t),
    intervalIntegral.integral_congr e]
  simpa only [intervalIntegral.integral_zero,add_zero,mass] using inv_mul_cancel₀ (mass_pos L).ne'

theorem g_deriv (L : ℕ) (t : ℝ) : HasDerivAt (g L) ((mass L)⁻¹ * density L t) t := by
  have h := density_cont L
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable (-1) t)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_mul _

theorem mono (L : ℕ) : Monotone (g L) := by
  apply monotone_of_deriv_nonneg (fun t => (g_deriv L t).differentiableAt)
  intro t
  rw [(g_deriv L t).deriv]
  exact mul_nonneg (inv_nonneg.mpr (mass_pos L).le) (density_nonneg L t)

theorem nonneg (L : ℕ) (t : ℝ) : 0 ≤ g L t := by
  rcases le_total t (-1) with ht|ht
  · exact (left L ht).ge
  exact (left L le_rfl).symm.le.trans (mono L ht)

theorem le_one (L : ℕ) (t : ℝ) : g L t ≤ 1 := by
  rcases le_total t 0 with ht|ht
  · exact (mono L ht).trans (right L le_rfl).le
  exact (right L ht).le

theorem mass_lower (hL : 1 ≤ L) : 1 / (10*Real.sqrt L) ≤ mass L := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hs := Real.sq_sqrt (by positivity : 0 ≤ (L:ℝ))
  have hs' : 1 ≤ Real.sqrt L := by nlinarith [Real.sqrt_nonneg (L:ℝ)]
  let r := 1 / (10*Real.sqrt L)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1/10 := by
    unfold r
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hr₂ : r^2 * (L:ℝ) = 1/100 := by
    have hpos : 0 < Real.sqrt L := by linarith
    unfold r
    field_simp
    nlinarith
  let a := -1/2-r
  let b := -1/2+r
  have ha : -1 ≤ a := by unfold a; linarith
  have hab : a ≤ b := by unfold a b; linarith
  have hb : b ≤ 0 := by unfold b; linarith
  have hx : ∀ t ∈ Icc a b, (1:ℝ)/2 ≤ density L t := by
    intro t ht
    have ht₁ := ht.1
    have ht₂ := ht.2
    unfold a at ht₁
    unfold b at ht₂
    have hq : (1+2*t)^2 ≤ 4*r^2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2*r-(1+2*t))
        (by linarith : 0 ≤ 2*r+(1+2*t))]
    have ht' : -2 ≤ -(1+2*t)^2 := by nlinarith
    rw [form,degree,max_eq_right (show 1 ≤ 5*L by omega)]
    refine le_trans ?_ ((one_add_mul_le_pow ht' (5*L)).trans
      (pow_le_pow_left₀ (by nlinarith) (show 1+ -(1+2*t)^2 ≤ max 0 (1-(1+2*t)^2)
        from le_max_right _ _) _))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ (L:ℝ) by positivity)]
  calc
    _ = ∫ _ in a..b, (1:ℝ)/2 := by
      rw [intervalIntegral.integral_const,smul_eq_mul]
      unfold a b r
      ring
    _ ≤ ∫ t in a..b, density L t := intervalIntegral.integral_mono_on hab
      intervalIntegrable_const ((density_cont L).intervalIntegrable _ _) hx
    _ ≤ mass L := intervalIntegral.integral_mono_interval ha hab hb
      (ae_of_all _ (density_nonneg L)) ((density_cont L).intervalIntegrable _ _)

theorem norm_reciprocal (hL : 1 ≤ L) : ‖(mass L)⁻¹‖ ≤ 10*(L:ℝ) := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hb : Real.sqrt L ≤ (L:ℝ) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (L:ℝ) by positivity)]
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (mass_pos L).le)]
  have hm := mass_lower hL
  rw [one_div] at hm
  exact (inv_le_of_inv_le₀ (by positivity) hm).trans (by linarith)

theorem deriv_eq (L : ℕ) : deriv (g L) = fun t => (mass L)⁻¹ * density L t :=
  funext fun t => (g_deriv L t).deriv

theorem smooth_to (hp : p ≤ degree L) : ContDiff ℝ (p:ℕ) (g L) := by
  cases p with
  | zero =>
    have h : Differentiable ℝ (g L) := fun t => (g_deriv L t).differentiableAt
    simpa using h.continuous
  | succ p =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t => (g_deriv L t).differentiableAt,by simp,?_⟩
    rw [deriv_eq]
    exact contDiff_const.mul (smooth_term hp 0)

theorem smooth (hL : 4 ≤ L) : ContDiff ℝ (4*L:ℕ) (g L) :=
  smooth_to (by unfold degree; omega)

theorem derivative_bound (hL : 4 ≤ L) (hp : p ≤ 4*L) (t : ℝ) :
    ‖iteratedDeriv p (g L) t‖ ≤ (L:ℝ) ^ (4*(p+1)) := by
  have hl : 4 ≤ (L:ℝ) := by exact_mod_cast hL
  have h₁ : 1 ≤ (L:ℝ) := by linarith
  cases p with
  | zero =>
    rw [iteratedDeriv_zero,Real.norm_of_nonneg (nonneg L t)]
    exact (le_one L t).trans (one_le_pow₀ h₁)
  | succ p =>
    have h₂ : 20*(L:ℝ) ≤ (L:ℝ)^4 := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right
        ((by norm_num : (20:ℝ) ≤ 4^3).trans (pow_le_pow_left₀ (by norm_num) hl 3))
        (by positivity)
    have h₃ := bound (k:=0) (n:=degree L) (N:=5*L) (p:=p)
      (by unfold degree; omega) (by unfold degree; omega) t
    rw [iteratedDeriv_succ',deriv_eq,iteratedDeriv_const_mul_field,norm_mul]
    refine (mul_le_mul (norm_reciprocal (L:=L) (by omega)) h₃ (norm_nonneg _)
      (by positivity)).trans ?_
    push_cast
    calc
      _ ≤ (L:ℝ)^4 * ((L:ℝ)^4)^p := mul_le_mul (by linarith)
        (pow_le_pow_left₀ (by positivity) (by linarith) p) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← pow_mul,← pow_add]
        exact pow_le_pow_right₀ h₁ (by omega)

end FourierSchur.GridCutoff

end
end

-- Grid Primitive Bounds
section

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

theorem norm_wave (ν : ℝ) (m : ℤ) (t : ℝ) : ‖wave (freq ν m) t‖ = 1 := by
  simp [wave,Complex.norm_exp,freq]

theorem norm_wave_neg (ν : ℝ) (m : ℤ) (t : ℝ) : ‖wave (-freq ν m) t‖ = 1 := by
  simp [wave,Complex.norm_exp,freq]

theorem freq_lower (hν : 0 ≤ ν) (hm : m ≠ 0) : ν ≤ ‖freq ν m‖ := by
  have hm' : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm
  rw [freq,norm_mul,norm_mul,Complex.norm_I,Complex.norm_intCast,mul_one,
    Complex.norm_real,Real.norm_of_nonneg hν]
  simpa using mul_le_mul_of_nonneg_right hm' hν

theorem norm_base (ν : ℝ) (m : ℤ) (hz : ∀ t ≤ -1, f t = 0)
    (hM : ∀ t ≤ 1, ‖f t‖ ≤ M) :
    ∀ t ≤ 1, ‖base (freq ν m) f t‖ ≤ 2*M := by
  intro t ht
  have hM₀ : 0 ≤ M := le_trans (norm_nonneg _) (hM t ht)
  rcases le_total t (-1) with h|h
  · rw [base_zero _ hz _ h,norm_zero]
    positivity
  rw [base,norm_mul,norm_wave_neg,one_mul]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans ?_
  · intro u hu
    rw [norm_mul,norm_wave,one_mul]
    exact hM _ (hu.2.trans (max_le (by norm_num) ht))
  · rw [abs_of_nonneg (sub_nonneg.mpr h),mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) hM₀

theorem norm_base_scale (hν : 0 ≤ ν) (hm : m ≠ 0) (hf : ContDiff ℝ 1 f)
    (hz : ∀ t ≤ -1, f t = 0) (hM : ∀ t ≤ 1, ‖f t‖ ≤ M)
    (hM' : ∀ t ≤ 1, ‖deriv f t‖ ≤ M) :
    ∀ t ≤ 1, ‖((1+ν : ℝ) : ℂ) * base (freq ν m) f t‖ ≤ 5*M := by
  intro t ht
  have h := base_parts (freq ν m) hf (hz _ le_rfl) t
  have h₁ := norm_base ν m hz hM t ht
  have h₂ := norm_base ν m (flat_deriv hz) hM' t ht
  have h₃ : ν * ‖base (freq ν m) f t‖ ≤ M + 2*M := by
    refine le_trans (mul_le_mul_of_nonneg_right (freq_lower hν hm) (norm_nonneg _)) ?_
    rw [← norm_mul,eq_sub_iff_add_eq.mpr h]
    exact (norm_sub_le _ _).trans (add_le_add (hM _ ht) h₂)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),add_mul,one_mul]
  linarith

theorem norm_base_scale_iterated (hν : 0 ≤ ν) (hm : m ≠ 0)
    (hf : ContDiff ℝ (p+1 : ℕ) f) (hz : ∀ t ≤ -1, f t = 0)
    (hM : ∀ q ≤ p+1, ∀ t ≤ 1, ‖iteratedDeriv q f t‖ ≤ M) :
    ∀ t ≤ 1, ‖iteratedDeriv p (fun u => ((1+ν : ℝ) : ℂ) * base (freq ν m) f u) t‖ ≤ 5*M := by
  intro t ht
  have h₁ : ContDiff ℝ 1 (iteratedDeriv p f) :=
    (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hf).2
  rw [iteratedDeriv_const_mul_field,base_iterated _ (diff_le hf (Nat.le_succ p)) hz]
  apply norm_base_scale hν hm h₁ (flat_iterated hz p) (hM _ (Nat.le_succ _)) _ t ht
  rw [← iteratedDeriv_succ]
  exact hM _ le_rfl

end FourierSchur.GridPrimitive

end
end

-- Grid Primitive Jet
section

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
    ∀ t ≤ -1, J ν m j f t = 0 := by
  induction j with
  | zero => exact base_zero _ hz
  | succ j ih =>
    have hs : ∀ t ≤ -1, ((if j = 0 then f else 0) - deriv (J ν m j f)) t = 0 := by
      intro t ht
      split <;> rw [Pi.sub_apply,flat_deriv ih _ ht] <;> simp [hz _ ht]
    intro t ht
    rw [J,scaled,base_zero _ hs _ ht,mul_zero]

theorem J_smooth (ν : ℝ) (m : ℤ) (j : ℕ) (hf : ContDiff ℝ p f) :
    ContDiff ℝ (p+1 : ℕ) (J ν m j f) := by
  induction j with
  | zero => exact base_smooth _ hf
  | succ j ih =>
    have hs : ContDiff ℝ p (if j = 0 then f else 0) := by
      split
      · exact hf
      exact contDiff_const
    exact contDiff_const.mul (base_smooth _ (hs.sub (diff_deriv ih)))

theorem J_integral (ν : ℝ) (m : ℤ) (f : ℝ → ℂ) (t : ℝ) :
    J ν m 0 f t = ∫ u in (-1:ℝ)..t,
      Complex.exp (-freq ν m * (↑t - ↑u)) * f u := base_integral _ _ _

theorem phase_eq (ν : ℝ) (m : ℤ) :
    (m : ℂ) * Complex.I * (b ν : ℂ) = (a ν : ℂ) * freq ν m := by
  unfold a b freq
  push_cast
  rw [div_eq_mul_inv,div_eq_mul_inv]
  ring

theorem J_eq_zero (ν : ℝ) (m : ℤ) (hf : Continuous f) (t : ℝ) :
    (a ν : ℂ) * deriv (J ν m 0 f) t + (m : ℂ) * Complex.I * (b ν : ℂ) * J ν m 0 f t =
      (a ν : ℂ) * f t := by
  rw [J,(base_deriv _ hf t).deriv,phase_eq]
  ring

theorem scaled_eq {ν : ℝ} (hν : 0 ≤ ν) (m : ℤ) (hf : Continuous f) (t : ℝ) :
    (a ν : ℂ) * deriv (scaled ν m f) t + (m : ℂ) * Complex.I * (b ν : ℂ) * scaled ν m f t =
      f t := by
  have he : (a ν : ℂ) * ((1+ν : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul,a,one_div,inv_mul_cancel₀ (by positivity),Complex.ofReal_one]
  unfold scaled
  rw [((base_deriv (freq ν m) hf t).const_mul ((1+ν : ℝ) : ℂ)).deriv,phase_eq]
  calc
    _ = ((a ν : ℂ) * ((1+ν : ℝ) : ℂ)) * f t := by ring
    _ = f t := by rw [he,one_mul]

theorem J_eq_succ {ν : ℝ} (hν : 0 ≤ ν) (m : ℤ) (j : ℕ) (hf : Continuous f) (t : ℝ) :
    (a ν : ℂ) * deriv (J ν m (j+1) f) t +
      (m : ℂ) * Complex.I * (b ν : ℂ) * J ν m (j+1) f t =
        (if j = 0 then f t else 0) - deriv (J ν m j f) t := by
  have hf₀ : ContDiff ℝ (0 : ℕ) f := by simpa using hf
  have hs : Continuous (if j = 0 then f else 0) := by
    split
    · exact hf
    exact continuous_const
  have hd := (diff_deriv (J_smooth ν m j hf₀)).continuous
  rw [J,scaled_eq hν m (hs.sub hd),Pi.sub_apply]
  split <;> rfl

theorem J_mode_zero (ν : ℝ) (j : ℕ) (hf : Continuous f) : J ν 0 (j+1) f = 0 := by
  induction j with
  | zero =>
    funext t
    have h : deriv (base (freq ν 0) f) = f := by
      funext u
      rw [(base_deriv _ hf _).deriv]
      simp [freq]
    rw [J,J,h]
    simp [scaled,base]
  | succ j ih =>
    funext t
    rw [J,ih]
    simp [scaled,base]

end FourierSchur.GridPrimitive

end
end

-- Grid Probe
section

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

theorem prim_cont (hf : Continuous f) : Continuous (prim f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).continuousAt

theorem prim_add (hf : Continuous f) (hg : Continuous g) : prim (f+g) = prim f + prim g := by
  funext t
  exact integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem prim_scale (z : ℂ) (f : ℝ → ℂ) :
    prim (fun t => z*f t) = (fun t => z*prim f t) := by
  funext t
  exact integral_const_mul z f

theorem prim_norm (h : ∀ t ∈ Icc (0:ℝ) 1, ‖f t‖ ≤ C) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖prim f t‖ ≤ C := by
  have hC := (norm_nonneg _).trans (h _ (left_mem_Icc.mpr zero_le_one))
  refine (norm_integral_le_of_norm_le_const (a := 0) (b := t) (f := f) (C := C) ?_).trans ?_
  · intro u hu
    rw [Set.uIoc_of_le ht.1] at hu
    exact h u ⟨hu.1.le, hu.2.trans ht.2⟩
  · rw [sub_zero, abs_of_nonneg ht.1]
    first | exact mul_le_of_le_one_right hC ht.2 | exact mul_le_of_le_one_left hC ht.2

def mean : Probe where
  read f := prim f 1
  add _ _ hf hg := congrFun (prim_add hf hg) 1
  scale z f _ := congrFun (prim_scale z f) 1
  norm _ _ _ h := prim_norm h 1 (right_mem_Icc.mpr zero_le_one)

def c (P : Probe) := P.read 1

theorem c_norm (P : Probe) : ‖P.c‖ ≤ 1 :=
  P.norm 1 1 continuous_const (by intro t _; simp)

theorem const_read (P : Probe) (z : ℂ) : P.read (fun _ => z) = z*P.c := by
  simpa [c] using P.scale z 1 continuous_const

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
    P.read f = P.c * mean.read f + 2*P.nextProbe.read g := by
  have he : f = (fun _ => f 0) + prim g := by
    funext t
    have h' : prim g t = f t - f 0 := integral_eq_sub_of_hasDerivAt (fun s _ => h s)
      (hg.intervalIntegrable _ _)
    rw [Pi.add_apply, h', add_sub_cancel]
  have hm : mean.c = 1 := by simp [c,mean,prim]
  conv_lhs => rw [he,P.add _ _ continuous_const (prim_cont hg),const_read]
  have hm' := congrArg mean.read he
  rw [mean.add _ _ continuous_const (prim_cont hg),const_read,hm,mul_one] at hm'
  rw [hm', nextProbe]
  ring

end Probe
end FourierSchur.GridSymbol

end
end

-- Grid Gaussian
section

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

theorem gaussian_norm_sq (x : ℝ) : ‖gaussian x‖^2 = Real.exp (-x^2) / √π := by
  rw [gaussian, envelope, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (by positivity), sq,
    ← Real.exp_add]
  ring_nf

theorem gaussian_norm_integral : (∫ x, ‖gaussian x‖^2) = 1 := by
  simp_rw [gaussian_norm_sq]
  rw [integral_div]
  have h : (∫ x : ℝ, Real.exp (-x^2)) = √π := by simpa using integral_gaussian 1
  rw [h, div_self (by positivity)]

theorem degree_gaussian (κ u : ℕ) :
    (gaussianPolynomial κ u).natDegree ≤ 2 * terms κ u := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_pow]
  have h : (C (-1/2:ℂ) * X^2).natDegree ≤ 2 := by
    simp
  have hj' := (mem_range.mp hj).le
  exact (Nat.mul_le_mul hj' h).trans_eq (Nat.mul_comm _ _)

theorem gaussian_eval (κ u : ℕ) (x : ℝ) :
    (gaussianPolynomial κ u).eval (x:ℂ) =
      ∑ j ∈ range (terms κ u), ((↑((-x^2/2):ℝ) : ℂ)^j / (j.factorial:ℂ)) := by
  rw [gaussianPolynomial, eval_finsetSum]
  apply sum_congr rfl
  intro j _
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  push_cast
  rw [show (-1/2:ℂ) * x^2 = -(x:ℂ)^2 / 2 by ring]
  ring

theorem exp_power_two (n : ℕ) : Real.exp n ≤ (2:ℝ)^(2*n) := by
  rw [pow_mul, show Real.exp n = Real.exp 1 ^ n by rw [← Real.exp_nat_mul, mul_one]]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _

theorem exp_decay (n : ℕ) : Real.exp (-(n:ℝ)) ≤ tolerance n := by
  rw [Real.exp_neg, tolerance]
  apply inv_anti₀ (by positivity)
  simpa only [← Real.exp_nat_mul, mul_one] using
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le n

/-- Relative approximation of exp(-s) by n terms whenever 3s ≤ B.
We use (2s)^n/n! ≤ exp(2s) together with a geometric tail. -/
theorem relative_taylor {s : ℝ} (hs : 0 ≤ s) (B κ : ℕ) (hb : 3*s ≤ B) :
    let n := 2*B + κ + 1
    ‖(Real.exp (-s) : ℂ) - ∑ j ∈ range n, ((↑(-s) : ℂ)^j / (j.factorial:ℂ))‖ ≤
      tolerance κ * Real.exp (-s) := by
  intro n
  have hn : s / (n.succ:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    unfold n
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) κ]
  have hz : ‖(↑(-s) : ℂ)‖ = s := by simp [abs_of_nonneg hs]
  rw [Complex.ofReal_exp]
  refine (Complex.exp_bound' (n := n) (by rw [hz]; exact hn)).trans ?_
  rw [hz]
  have h₁ : (2:ℝ)^n * (s^n / n.factorial) ≤ Real.exp (2*s) := by
    rw [← mul_div_assoc, ← mul_pow]
    exact Real.pow_div_factorial_le_exp (2*s) (by positivity) n
  have h₂ : Real.exp (2*s) ≤ 2^(2*B) * Real.exp (-s) := by
    calc
      _ = Real.exp (3*s) * Real.exp (-s) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hb).trans (exp_power_two B))
        (Real.exp_pos _).le
  have h₃ := h₁.trans h₂
  rw [show n = 2*B + κ + 1 from rfl, pow_succ, pow_add] at h₃
  rw [tolerance, le_inv_mul_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(2*B))
  convert h₃ using 1; ring

theorem envelope_error (κ u : ℕ) {x : ℝ} (hx : x^2 ≤ 10 * (budget κ u : ℝ)) :
    ‖envelope x - (gaussianPolynomial κ u).eval (x:ℂ)‖ ≤ tolerance (κ+2) * ‖envelope x‖ := by
  rw [gaussian_eval, envelope, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have ht := relative_taylor (s := x^2/2) (by positivity) (15*budget κ u) (κ+2)
    (by push_cast; linarith)
  have he : terms κ u = 2 * (15 * budget κ u) + (κ+2) + 1 := by unfold terms; omega
  rw [he, neg_div]
  exact ht

theorem tolerance_pos (κ : ℕ) : 0 < tolerance κ := by unfold tolerance; positivity

theorem tolerance_le_one (κ : ℕ) : tolerance κ ≤ 1 := by
  unfold tolerance
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem tolerance_succ (κ : ℕ) : tolerance (κ+2) = tolerance κ / 4 := by
  unfold tolerance
  rw [pow_add]
  ring

theorem envelope_product_error (κ u : ℕ) {x y : ℝ}
    (hx : x^2 ≤ 10 * (budget κ u : ℝ)) (hy : y^2 ≤ 10 * (budget κ u : ℝ)) :
    ‖envelope x * envelope y -
      (gaussianPolynomial κ u).eval (x:ℂ) * (gaussianPolynomial κ u).eval (y:ℂ)‖ ≤
      (3 * tolerance (κ+2)) * ‖envelope x * envelope y‖ := by
  let P := gaussianPolynomial κ u
  have ha := envelope_error κ u hx
  have hb := envelope_error κ u hy
  have hp : ‖P.eval (x:ℂ)‖ ≤ 2 * ‖envelope x‖ := by
    have he := (norm_sub_norm_le (P.eval (x:ℂ)) (envelope x))
    rw [norm_sub_rev] at he
    unfold P at *
    nlinarith [tolerance_le_one (κ+2), norm_nonneg (envelope x)]
  calc
    _ = ‖(envelope x - P.eval (x:ℂ)) * envelope y + P.eval (x:ℂ) * (envelope y - P.eval (y:ℂ))‖ := by
      unfold P
      congr 1
      ring
    _ ≤ _ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul]
      have ht := mul_le_mul hp hb (norm_nonneg _) (by positivity)
      unfold P at *
      linarith only [ht, mul_le_mul_of_nonneg_right ha (norm_nonneg (envelope y))]

def reference (x : ℝ) : ℝ := Real.exp (-x^2 / 4) / √π

theorem reference_pos (x : ℝ) : 0 < reference x := by unfold reference; positivity

theorem reference_integral : (∫ x, reference x) = 2 := by
  have he : (∫ x : ℝ, Real.exp (-x^2 / 4)) = √(π/(1/4)) := by
    have hh (x : ℝ) : -x^2 / 4 = -(1/4)*x^2 := by ring
    simp_rw [hh]
    exact integral_gaussian (1/4)
  unfold reference
  rw [integral_div, he, show π/(1/4) = 4*π by ring, Real.sqrt_mul (by norm_num)]
  have hs : Real.sqrt 4 = 2 := by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs]
  field_simp

theorem power_tail (κ u : ℕ) :
    (2:ℝ)^u * Real.exp (-(budget κ u:ℝ)) ≤ tolerance (κ+2)^2 := by
  refine (mul_le_mul_of_nonneg_left (exp_decay _) (by positivity : (0:ℝ) ≤ 2^u)).trans_eq ?_
  unfold tolerance
  rw [show budget κ u = u + 2*(κ+2) by unfold budget; omega, pow_add,
    mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
    Nat.mul_comm 2 (κ+2), pow_mul, inv_pow]

theorem outside_real (κ : ℕ) (x : ℝ) (hx : 4*(budget κ 0:ℝ) ≤ x^2) :
    ‖gaussian x‖^2 ≤ tolerance (κ+2)^2 * reference x := by
  have ht : Real.exp (-(budget κ 0 : ℝ)) ≤ tolerance (κ+2)^2 := by
    simpa only [pow_zero, one_mul] using power_tail κ 0
  rw [gaussian_norm_sq, reference, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Real.exp_le_exp.mpr (show -x^2 ≤ -(budget κ 0 : ℝ) + (-x^2/4) by linarith)).trans ?_
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le

theorem complex_radius (x y : ℝ) : ‖Complex.mk x y‖^2 = x^2+y^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change x*x + y*y = _
  ring

theorem outside_complex (κ u : ℕ) (x y : ℝ) (hx : 4*(budget κ u:ℝ) ≤ x^2+y^2) :
    ‖occupation u (Complex.mk x y)‖^2 ≤
      tolerance (κ+2)^2 * (reference x * reference y) := by
  let t := x^2+y^2
  have ht : 0 ≤ t := by unfold t; positivity
  have hk : t^u / (u.factorial : ℝ) ≤ (2:ℝ)^u * Real.exp (t/2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.pow_div_factorial_le_exp (t/2) (by positivity) u) (by positivity : 0 ≤ (2:ℝ)^u))
    rw [← mul_div_assoc, ← mul_pow, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hu : (t^u / (u.factorial:ℝ)) * Real.exp (-t) ≤
      tolerance (κ+2)^2 * Real.exp (-(t/4)) := by
    refine (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    calc
      _ ≤ (2:ℝ)^u * Real.exp (-(budget κ u : ℝ) + -(t/4)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        unfold t
        linarith
      _ ≤ _ := by
        rw [Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (power_tail κ u) (Real.exp_pos _).le
  rw [occupation_norm_sq, pow_mul, complex_radius, reference, reference,
    div_mul_div_comm, ← Real.exp_add, ← sq, Real.sq_sqrt Real.pi_pos.le,
    ← mul_div_assoc, show -x^2/4 + -y^2/4 = -(t/4) by unfold t; ring]
  convert! div_le_div_of_nonneg_right hu Real.pi_pos.le using 1
  unfold t
  ring

def wave (u : ℕ) (p : ℝ × ℝ) : ℂ := occupation u (Complex.mk p.1 p.2)

theorem wave_integral (u : ℕ) : (∫ p, ‖wave u p‖^2) = 1 := by
  exact ((Complex.volume_preserving_equiv_real_prod.symm).integral_comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding
    (fun z => ‖occupation u z‖^2)).trans (occupation_norm_integral u)

def planePolynomial (κ u : ℕ) (p : ℝ × ℝ) : ℂ :=
  Complex.mk p.1 p.2 ^ u *
    ((gaussianPolynomial κ u).eval (p.1:ℂ) * (gaussianPolynomial κ u).eval (p.2:ℂ))
    / (Real.sqrt (π * u.factorial) : ℂ)

def linePolynomial (κ : ℕ) : ℂ[X] :=
  C ((√(√π):ℂ)⁻¹) * gaussianPolynomial κ 0

theorem wave_formula (u : ℕ) (p : ℝ × ℝ) :
    wave u p = Complex.mk p.1 p.2 ^ u * (envelope p.1 * envelope p.2)
      / (Real.sqrt (π * u.factorial) : ℂ) := by
  rw [wave, occupation, complex_radius, envelope, envelope, ← Complex.ofReal_mul, ← Real.exp_add]
  ring_nf

theorem plane_relative (κ u : ℕ) (p : ℝ × ℝ)
    (hx : p.1^2 ≤ 10 * (budget κ u : ℝ)) (hy : p.2^2 ≤ 10 * (budget κ u : ℝ)) :
    ‖wave u p - planePolynomial κ u p‖ ≤ 3 * tolerance (κ+2) * ‖wave u p‖ := by
  rw [planePolynomial, wave_formula, ← sub_div, ← mul_sub, norm_div, norm_mul,
    norm_div, norm_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (envelope_product_error κ u hx hy) (norm_nonneg _)) (norm_nonneg _)).trans_eq ?_
  ring

theorem line_relative (κ : ℕ) (x : ℝ) (hx : x^2 ≤ 10 * (budget κ 0 : ℝ)) :
    ‖gaussian x - (linePolynomial κ).eval (x:ℂ)‖ ≤ 3 * tolerance (κ+2) * ‖gaussian x‖ := by
  rw [gaussian, linePolynomial, eval_mul, eval_C, mul_comm, ← div_eq_mul_inv, ← sub_div,
    norm_div, norm_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (envelope_error κ 0 hx).trans (mul_le_mul_of_nonneg_right
    (by linarith [tolerance_pos (κ+2)]) (norm_nonneg _))

def majorant {α : Type*} (κ : ℕ) (f : α → ℂ) (w : α → ℝ) (x : α) : ℝ :=
  (3*tolerance (κ+2))^2 * ‖f x‖^2 + tolerance (κ+2)^2 * w x

theorem majorant_nonneg {α : Type*} (κ : ℕ) (f : α → ℂ)
    {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (x : α) : 0 ≤ majorant κ f w x := by
  unfold majorant
  have := hw x
  positivity

theorem majorant_integral {α : Type*} [MeasureSpace α] (κ : ℕ)
    (f : α → ℂ) (w : α → ℝ) (hf : (∫ x, ‖f x‖^2) = 1)
    (hw : (∫ x, w x) ∈ Set.Ioc (0:ℝ) 4) :
    Integrable (majorant κ f w) ∧ (∫ x, majorant κ f w x) ≤ tolerance κ ^ 2 := by
  have hi : Integrable (fun x => ‖f x‖^2) := Integrable.of_integral_ne_zero (by rw [hf]; simp)
  have hj : Integrable w := Integrable.of_integral_ne_zero hw.1.ne'
  have h₁ := hi.const_mul ((3*tolerance (κ+2))^2)
  have h₂ := hj.const_mul (tolerance (κ+2)^2)
  refine ⟨h₁.add h₂, ?_⟩
  unfold majorant
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul, hf, tolerance_succ]
  nlinarith [mul_le_mul_of_nonneg_left hw.2 (sq_nonneg (tolerance κ))]

def planeRef (p : ℝ × ℝ) : ℝ := reference p.1 * reference p.2

theorem planeRef_integral : (∫ p, planeRef p) = 4 := by
  unfold planeRef
  rw [Measure.volume_eq_prod, integral_prod_mul, reference_integral]
  norm_num

theorem line_budget (κ : ℕ) :
    Integrable (majorant κ gaussian reference) ∧
    (∫ x, majorant κ gaussian reference x) ≤ tolerance κ ^ 2 :=
  majorant_integral κ _ _ gaussian_norm_integral (by rw [reference_integral]; norm_num)

theorem plane_budget (κ u : ℕ) :
    Integrable (majorant κ (wave u) planeRef) ∧
    (∫ p, majorant κ (wave u) planeRef p) ≤ tolerance κ ^ 2 :=
  majorant_integral κ _ _ (wave_integral u) (by rw [planeRef_integral]; norm_num)

end FourierSchur.GridGaussian

end
end

-- Rounded Taylor
section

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
    |dyadic b x - x| ≤ (1 / 2) * ((2:ℝ)^b)⁻¹ := by
  have hp : 0 < (2:ℝ)^b := by positivity
  rw [dyadic, abs_sub_comm, ← mul_div_cancel_right₀ x hp.ne']
  generalize hx : x * 2 ^ b = t
  rw [div_mul_cancel₀ t hp.ne', div_sub_div_same, abs_div, abs_of_pos hp, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (abs_sub_round _) (by positivity)

def nearest (b : ℕ) (z : ℂ) : ℂ := Complex.mk (dyadic b z.re) (dyadic b z.im)

theorem nearest_error (b : ℕ) (z : ℂ) :
    ‖nearest b z - z‖ ≤ ((2:ℝ)^b)⁻¹ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |dyadic b z.re - z.re| + |dyadic b z.im - z.im| ≤ _
  linarith [dyadic_error b z.re, dyadic_error b z.im]

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem entry_error (D : Matrix I I ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i j, ‖D i j‖ ≤ δ) :
    ‖D‖ ≤ (Fintype.card I : ℝ) * δ := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖Matrix.toEuclideanLin D v‖ ≤ _
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : I, ((Fintype.card I : ℝ) * δ ^ 2) * ‖v‖ ^ 2 := by
      refine sum_le_sum fun i _ => ?_
      change ‖∑ j, D i j * v j‖ ^ 2 ≤ _
      have hr : ‖∑ j, D i j * v j‖ ≤ ∑ j, δ * ‖v j‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (h i j) (norm_nonneg _)
      refine (pow_le_pow_left₀ (norm_nonneg _) hr 2).trans ?_
      simpa only [sum_const, card_univ, nsmul_eq_mul, EuclideanSpace.norm_sq_eq] using
        sum_mul_sq_le_sq_mul_sq univ (fun _ : I => δ) (fun j => ‖v j‖)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

def roundMatrix (b : ℕ) (D : Matrix I I ℂ) : Matrix I I ℂ := D.map (nearest b)

theorem roundMatrix_error (b : ℕ) (D : Matrix I I ℂ) :
    ‖roundMatrix b D - D‖ ≤ (Fintype.card I : ℝ) * ((2:ℝ)^b)⁻¹ := by
  exact entry_error _ (by positivity) fun i j => nearest_error b (D i j)

def rounded (b : ℕ) (X : Matrix I I ℂ) : ℕ → Matrix I I ℂ
  | 0 => 1
  | n + 1 => roundMatrix b (nextTerm X n (rounded b X n))

theorem round_step (b : ℕ) (X : Matrix I I ℂ) (n : ℕ) :
    ‖rounded b X (n+1) - nextTerm X n (rounded b X n)‖ ≤
      (Fintype.card I : ℝ) * ((2:ℝ)^b)⁻¹ := by
  rw [rounded]
  exact roundMatrix_error b _

def precision (κ a : ℕ) : ℕ := 3*κ + 4 + Nat.clog 2 a

theorem precision_error (κ a : ℕ) :
    (((2*κ+1 : ℕ) : ℝ) + 2) * (2 * (a * ((2:ℝ)^precision κ a)⁻¹)) ≤
      (2 : ℝ)⁻¹ ^ (2*κ + 1) := by
  have ha : (a : ℝ) ≤ 2 ^ Nat.clog 2 a := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) a
  have hk : ((((2*κ+1 : ℕ) : ℝ) + 2)) ≤ 2 ^ (κ + 2) := by
    have he : 2*κ+1+2 ≤ 2^(κ+2) := by
      rw [pow_add]
      have h := Nat.lt_two_pow_self (n := κ)
      norm_num
      omega
    exact_mod_cast he
  calc
    _ ≤ 2^(κ + 2) * (2 * ((2 : ℝ) ^ Nat.clog 2 a * (2^precision κ a)⁻¹)) := by gcongr
    _ = _ := by
      rw [show precision κ a = (2*κ+1) + ((κ+2)+1 + Nat.clog 2 a) by unfold precision; omega]
      rw [inv_pow]
      simp only [pow_add, pow_one]
      field_simp

def control (κ : ℕ) (H : Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ n ∈ range (2*κ+1+2), rounded (precision κ (Fintype.card I)) (Complex.I • H) n

theorem control_error [Nonempty I] (κ : ℕ) (H : Matrix I I ℂ) (hH : ‖H‖ ≤ 1) :
    ‖control κ H - exp (Complex.I • H)‖ ≤ ((2 : ℝ)⁻¹ ^ κ) ^ 2 := by
  have h : ‖Complex.I • H‖ ≤ 1 := by rw [norm_smul, Complex.norm_I, one_mul]; exact hH
  let b := precision κ (Fintype.card I)
  refine (rounded_sum h (ξ := (Fintype.card I : ℝ) * ((2:ℝ)^b)⁻¹) (by positivity)
    (rounded b (Complex.I • H)) rfl (2*κ+1) (fun i _ => round_step b _ i)).trans ?_
  refine (add_le_add_left (precision_error κ (Fintype.card I)) _).trans ?_
  rw [pow_succ, ← pow_mul, Nat.mul_comm κ 2]
  apply le_of_eq
  ring

end FourierSchur.RoundedTaylor

end
end

-- Shear Gradient
section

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
      (Real.sqrt (u : ℝ) : ℂ) * occupation (u - 1) z := by
  cases u with
  | zero => simp
  | succ u =>
    rw [occupation, Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one,
      mul_left_comm Real.pi, Real.sqrt_mul (by positivity), Complex.ofReal_mul]
    have hn : (Real.sqrt ((u : ℝ) + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs : (Real.sqrt ((u : ℝ) + 1) : ℂ) ^ 2 = u + 1 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      push_cast
      rfl
    field_simp
    rw [hs, mul_comm ((u : ℂ) + 1)]

theorem occupation_derivative (u : ℕ) (z v : ℂ) :
    HasDerivAt (fun t : ℝ => occupation u (z + t * v))
      (v * (Real.sqrt (u : ℝ) : ℂ) * occupation (u-1) z -
        (⟪z,v⟫_ℝ : ℂ) * occupation u z) 0 := by
  have h : HasDerivAt (fun t : ℝ => z + t * v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const v).const_add z)
  have hg := (h.norm_sq.neg.div_const 2).exp.ofReal_comp
  have hh := ((h.fun_pow u).mul hg).div_const (Real.sqrt (Real.pi * u.factorial) : ℂ)
  simp only [Pi.neg_apply, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_ofNat] at hh
  convert! hh using 1
  rw [mul_assoc v, ← lower_coefficient, occupation]
  ring

variable {I : Type*} [Fintype I] [DecidableEq I]

def lowerAt (i : I) (u : I → ℕ) : I → ℕ := fun j => u j - if j = i then 1 else 0

def path (i : I) (v : ℂ) (z : I → ℂ) (t : ℝ) : I → ℂ :=
  Function.update z i (z i + t * v)

theorem array_derivative (i : I) (v : ℂ) (u : I → ℕ) (z : I → ℂ) :
    HasDerivAt (fun t : ℝ => array u (path i v z t))
      (v * (Real.sqrt (u i : ℝ) : ℂ) * array (lowerAt i u) z -
        (⟪z i,v⟫_ℝ : ℂ) * array u z) 0 := by
  let p := ∏ j ∈ univ.erase i, occupation (u j) (z j)
  have hp (t : ℝ) : array u (path i v z t) = occupation (u i) (z i + t * v) * p := by
    rw [array, ← mul_prod_erase _ _ (mem_univ i)]
    simp only [path, Function.update_self]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  have hl : array (lowerAt i u) z = occupation (u i - 1) (z i) * p := by
    rw [array, ← mul_prod_erase _ _ (mem_univ i)]
    have hi : lowerAt i u i = u i - 1 := by simp [lowerAt]
    rw [hi]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    simp [lowerAt, (mem_erase.mp hj).1]
  simp_rw [hp, hl]
  rw [show array u z = occupation (u i) (z i) * p from
    (mul_prod_erase univ (fun j => occupation (u j) (z j)) (mem_univ i)).symm,
    ← mul_assoc _ (occupation _ _) p, ← mul_assoc _ (occupation _ _) p, ← sub_mul]
  exact (occupation_derivative _ _ _).mul_const _

def wave (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) (z : I → ℂ) :=
  ∑ u ∈ s, x u * array u z

def lowerWave (i : I) (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) (z : I → ℂ) :=
  ∑ u ∈ s, x u * (Real.sqrt (u i : ℝ) : ℂ) * array (lowerAt i u) z

theorem wave_derivative (i : I) (v : ℂ) (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) (z : I → ℂ) :
    HasDerivAt (fun t : ℝ => wave s x (path i v z t))
      (v * lowerWave i s x z - (⟪z i,v⟫_ℝ : ℂ) * wave s x z) 0 := by
  simp only [lowerWave, wave, mul_sum, ← sum_sub_distrib]
  apply HasDerivAt.fun_sum
  intro u _
  convert! (array_derivative i v u z).const_mul (x u) using 1
  ring

def lowered (i : I) (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) :
    Lp ℂ 2 (volume : Measure (I → ℂ)) :=
  ∑ u ∈ s, (x u * (Real.sqrt (u i : ℝ) : ℂ)) • basisWave (lowerAt i u)

theorem lowered_representative (i : I) (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) :
    ⇑(lowered i s x) =ᵐ[volume] lowerWave i s x := by
  let f := fun u : I → ℕ => (x u * (Real.sqrt (u i : ℝ) : ℂ)) • basisWave (lowerAt i u)
  have h (u : I → ℕ) :
      ∀ᵐ z ∂volume, f u z = x u * (Real.sqrt (u i : ℝ) : ℂ) * array (lowerAt i u) z := by
    filter_upwards [Lp.coeFn_smul (x u * (Real.sqrt (u i : ℝ) : ℂ))
        (basisWave (lowerAt i u)), (array_memLp (lowerAt i u)).coeFn_toLp] with z hz hb
    change (basisWave (lowerAt i u)) z = _ at hb
    change ((x u * (Real.sqrt (u i : ℝ) : ℂ)) • basisWave (lowerAt i u)) z = _
    rw [hz, Pi.smul_apply, smul_eq_mul, hb]
  filter_upwards [Lp.coeFn_fun_finsetSum s f, ae_all_iff.mpr h] with z hz h'
  change (∑ u ∈ s, f u) z = _
  rw [hz]
  exact sum_congr rfl fun u _ => h' u

omit [Fintype I] in
theorem lower_eq {u v : I → ℕ} {i : I} (hu : u i ≠ 0) (hv : v i ≠ 0)
    (h : lowerAt i u = lowerAt i v) : u = v := by
  funext j
  have he := congrFun h j
  by_cases hij : j = i
  · subst j
    simp [lowerAt] at he
    omega
  · simpa [lowerAt, hij] using he

theorem lowered_norm (i : I) (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) :
    ‖lowered i s x‖ ^ 2 = ∑ u ∈ s, ‖x u‖ ^ 2 * (u i : ℝ) := by
  apply Complex.ofReal_injective
  have hs : ⟪lowered i s x, lowered i s x⟫_ℂ = (‖lowered i s x‖ : ℂ) ^ 2 :=
    inner_self_eq_norm_sq_to_K _
  rw [Complex.ofReal_pow, ← hs, lowered, sum_inner, Complex.ofReal_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [inner_sum, sum_eq_single_of_mem u hu]
  · rw [inner_smul_left, inner_smul_right,
      (orthonormal_iff_ite.mp array_orthonormal), if_pos rfl, mul_one,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (by positivity)]
  · intro v _ hv
    by_cases h₁ : u i = 0
    · simp [h₁]
    by_cases h₂ : v i = 0
    · simp [h₂]
    rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp array_orthonormal),
      if_neg (fun h => hv (lower_eq h₁ h₂ h).symm), mul_zero, mul_zero]

theorem lower_radius (i : I) (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) :
    ‖lowered i s x‖ ^ 2 ≤ ‖shiftedWave i s x‖ ^ 2 := by
  rw [lowered_norm, shifted_norm]
  refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact le_add_of_nonneg_right zero_le_one

omit [DecidableEq I] in
theorem integral_square (f : Lp ℂ 2 (volume : Measure (I → ℂ))) :
    (∫ z, ‖f z‖ ^ 2) = ‖f‖ ^ 2 := by
  apply Complex.ofReal_injective
  have h : ⟪f, f⟫_ℂ = (‖f‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  rw [Complex.ofReal_pow, ← h, L2.inner_def, ← integral_complex_ofReal]
  simp only [RCLike.inner_apply', ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

def partialWave (i : I) (v : ℂ) (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) (z : I → ℂ) :=
  deriv (fun t : ℝ => wave s x (path i v z t)) 0

theorem partial_estimate (i : I) {v : ℂ} (hv : ‖v‖ = 1)
    (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) :
    ∀ᵐ z ∂volume, ‖partialWave i v s x z‖ ^ 2 ≤
      2 * (‖lowered i s x z‖ ^ 2 + ‖shiftedWave i s x z‖ ^ 2) := by
  filter_upwards [lowered_representative i s x, shifted_representative i s x] with z hl hr
  rw [partialWave, (wave_derivative i v s x z).deriv, hl, hr]
  change _ ≤ 2 * (‖lowerWave i s x z‖ ^ 2 + ‖z i * wave s x z‖ ^ 2)
  have ht : ‖(⟪z i, v⟫_ℝ : ℂ)‖ ≤ ‖z i‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    simpa [hv] using abs_real_inner_le_norm (z i) v
  have h : ‖v * lowerWave i s x z - (⟪z i, v⟫_ℝ : ℂ) * wave s x z‖ ≤
      ‖lowerWave i s x z‖ + ‖z i * wave s x z‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, hv, one_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (by nlinarith [sq_nonneg (‖lowerWave i s x z‖ - ‖z i * wave s x z‖)])

theorem partial_integrable (i : I) {v : ℂ} (hv : ‖v‖ = 1)
    (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) :
    Integrable (fun z => ‖partialWave i v s x z‖ ^ 2) volume ∧
    (∫ z, ‖partialWave i v s x z‖ ^ 2) ≤ 4 * ‖shiftedWave i s x‖ ^ 2 := by
  have hi (f : Lp ℂ 2 (volume : Measure (I → ℂ))) : Integrable (fun z => ‖f z‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hg := ((hi (lowered i s x)).add (hi (shiftedWave i s x))).const_mul 2
  have hc : Continuous (partialWave i v s x) := by
    unfold partialWave
    simp_rw [(wave_derivative i v s x _).deriv]
    unfold lowerWave wave array occupation
    fun_prop
  have hf : Integrable (fun z => ‖partialWave i v s x z‖ ^ 2) volume := by
    refine hg.mono' (hc.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [partial_estimate i hv s x] with z hz
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine ⟨hf, (integral_mono_ae hf hg (partial_estimate i hv s x)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (hi _) (hi _), integral_square, integral_square]
  linarith [lower_radius i s x]

theorem gradient_bound (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l) :
    (∑ i, ((∫ z, ‖partialWave i 1 s x z‖ ^ 2) +
      (∫ z, ‖partialWave i Complex.I s x z‖ ^ 2))) ≤
        8 * ((Fintype.card I : ℝ) + l) := by
  calc
    _ ≤ ∑ i, 8 * ‖shiftedWave i s x‖ ^ 2 := by
      refine sum_le_sum fun i _ => ?_
      linarith [(partial_integrable i (norm_one : ‖(1 : ℂ)‖ = 1) s x).2,
        (partial_integrable i Complex.norm_I s x).2]
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (radius_bound s x hx l hl) (by norm_num)

end FourierSchur.ShearGradient

end
end

-- Tensor Action Span
section

/-! # Lemma 8.1. Pure powers span every complex symmetric power -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorAction
open Finset Shears
open scoped Classical
variable {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def purePower (m : ℕ) (v : I → ℂ) (s : Fin m → I) : ℂ := ∏ j, v (s j)

theorem linear_sum (φ : Module.Dual ℂ ((Fin m → I) → ℂ)) (x : (Fin m → I) → ℂ) :
    φ x = ∑ t, x t * φ (Pi.single t 1) := by
  have he : x = ∑ t, x t • (Pi.single t (1:ℂ) : (Fin m → I) → ℂ) := by
    funext u
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  conv_lhs => rw [he,map_sum]
  simp only [map_smul,smul_eq_mul]

theorem pure_vanish (φ : Module.Dual ℂ ((Fin m → I) → ℂ))
    (hφ : ∀ v : I → ℂ, φ (purePower m v) = 0) (u : I → ℕ) :
    ∑ t ∈ words m u, φ (Pi.single t 1) = 0 := by
  let e := (Finsupp.equivFunOnFinite (α := I) (M := ℕ)).symm
  let P : MvPolynomial I ℂ := ∑ t : Fin m → I,
    MvPolynomial.monomial (e (counts t)) (φ (Pi.single t 1))
  have hp : P = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_zero,← hφ v,linear_sum]
    unfold P
    rw [map_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [MvPolynomial.eval_monomial,Finsupp.prod_pow,purePower,Shears.word_monomial]
    exact mul_comm _ _
  have h := congrArg (MvPolynomial.coeff (e u)) hp
  simpa only [P,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,e.injective.eq_iff,
    MvPolynomial.coeff_zero,words,sum_filter] using h

theorem pure_span (x : (Fin m → I) → ℂ) :
    x ∈ Submodule.span ℂ (Set.range (purePower m (I := I))) ↔ SymmetricRow x := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v,rfl⟩ := hy
      intro t p
      exact Equiv.prod_comp p (fun j => v (t j))
    | zero => exact fun _ _ => rfl
    | add a b _ _ ha hb =>
      intro t p
      rw [Pi.add_apply,Pi.add_apply,ha t p,hb t p]
    | smul c a _ ha =>
      intro t p
      rw [Pi.smul_apply,Pi.smul_apply,ha t p]
  · intro hx
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro φ hφ
    have hp (v : I → ℂ) : φ (purePower m v) = 0 :=
      (Submodule.mem_dualAnnihilator φ).mp hφ _
        (Submodule.subset_span (Set.mem_range_self v))
    have h : ∀ t ∈ (univ : Finset (Fin m → I)), counts t ∈ patterns m I :=
      fun t ht => mem_image_of_mem counts ht
    rw [linear_sum,← sum_fiberwise_of_maps_to h]
    refine Finset.sum_eq_zero fun u hu => ?_
    obtain ⟨t,_,rfl⟩ := mem_image.mp hu
    rw [← mul_zero (x t),← pure_vanish φ hp (counts t),Finset.mul_sum]
    refine sum_congr rfl fun s hs => ?_
    obtain ⟨p,rfl⟩ := equal_counts_perm (s := t) (t := s) (mem_filter.mp hs).2
    rw [hx t p]

end FourierSchur.TensorAction

end
end
