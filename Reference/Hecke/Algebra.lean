import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.Trace
import Mathlib.Order.Preorder.Finite
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

-- Hecke
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The Hecke operators of Appendix D

Letters can form any linearly ordered alphabet. Sites can be arbitrary distinct
indices, so all the local identities apply also in the presence of spectators.
The coordinate convention is (D.2) acting on amplitudes, with the exchange
term always included and the diagonal corrected on equal letters.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Hecke

section Tensor
variable {ι α : Type} [DecidableEq ι] [LinearOrder α]

def diagonal (t : ℂ) (a b : α) : ℂ :=
  if a = b then t - 1 else if b < a then t - t⁻¹ else 0

def exchange (i j : ι) (x : ι → α) : ι → α := x ∘ Equiv.swap i j

def tensor (t : ℂ) (i j : ι) : Module.End ℂ ((ι → α) → ℂ) where
  toFun f x := f (exchange i j x) + diagonal t (x i) (x j) * f x
  map_add' f g := by funext x; simp only [Pi.add_apply]; ring
  map_smul' a f := by funext x; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem tensor_apply (t : ℂ) (i j : ι) (f : (ι → α) → ℂ) (x : ι → α) :
    tensor t i j f x = f (exchange i j x) + diagonal t (x i) (x j) * f x := by sorry

omit [LinearOrder α] in
theorem exchange_equal (i j : ι) (x : ι → α) (h : x i = x j) :
    exchange i j x = x := by sorry

theorem tensor_eq (t : ℂ) (i j : ι) (f : (ι → α) → ℂ) (x : ι → α)
    (h : x i = x j) : tensor t i j f x = t * f x := by sorry

theorem tensor_ne (t : ℂ) (i j : ι) (f : (ι → α) → ℂ) (x : ι → α)
    (h : x i ≠ x j) : tensor t i j f x =
      f (exchange i j x) + (if x j < x i then t - t⁻¹ else 0) * f x := by sorry

omit [LinearOrder α] in
theorem exchange_twice (i j : ι) (x : ι → α) :
    exchange i j (exchange i j x) = x := by sorry

theorem tensor_quadratic {t : ℂ} (ht : t ≠ 0) (i j : ι) (f : (ι → α) → ℂ) :
    tensor t i j (tensor t i j f) = (t - t⁻¹) • tensor t i j f + f := by sorry

omit [LinearOrder α] in
theorem exchange_far (i j k l : ι) (x : ι → α)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    exchange k l (exchange i j x) = exchange i j (exchange k l x) := by sorry

theorem tensor_far (t : ℂ) (i j k l : ι) (f : (ι → α) → ℂ)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    tensor t i j (tensor t k l f) = tensor t k l (tensor t i j f) := by sorry

omit [LinearOrder α] in
theorem exchange_braid (i j k : ι) (x : ι → α)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    exchange i j (exchange j k (exchange i j x)) =
    exchange j k (exchange i j (exchange j k x)) := by sorry

-- The terms other than the common longest exchange and the two length-two words.
set_option maxHeartbeats 1200000 in
theorem braid_coefficients {t : ℂ} (ht : t ≠ 0) (a b c : α) (f g h : ℂ)
    (hg : a = b → g = f) (hh : b = c → h = f) :
    diagonal t a c * diagonal t b a * g + diagonal t a b * diagonal t a c * h +
        diagonal t a b * diagonal t b c * g + diagonal t a b ^ 2 * diagonal t b c * f =
    diagonal t a c * diagonal t c b * h + diagonal t b c * diagonal t a c * g +
        diagonal t a b * diagonal t b c * h + diagonal t b c ^ 2 * diagonal t a b * f := by sorry

theorem tensor_braid {t : ℂ} (ht : t ≠ 0) (i j k : ι) (f : (ι → α) → ℂ)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    tensor t i j (tensor t j k (tensor t i j f)) =
    tensor t j k (tensor t i j (tensor t j k f)) := by sorry

def weight [Fintype ι] (d : α → ℂ) (x : ι → α) : ℂ := ∏ p, d (x p)

theorem tensor_weight [Fintype ι] (d : α → ℂ) (t : ℂ) (i j : ι) (f : (ι → α) → ℂ) :
    tensor t i j (weight d * f) = weight d * tensor t i j f := by sorry

end Tensor

section Seminormal

/-- The quantum integer including the removable point at one. -/
def qInteger (t : ℝ) (a : ℤ) : ℝ :=
  if t = 1 then a else (t ^ a - t ^ (-a)) / (t - t⁻¹)

def p (t : ℝ) (a : ℤ) : ℝ := t ^ a / qInteger t a

def offDiag (t : ℝ) (a : ℤ) : ℝ := Real.sqrt (1 - (qInteger t a)⁻¹ ^ 2)

theorem qInteger_neg (t : ℝ) (a : ℤ) : qInteger t (-a) = -qInteger t a := by sorry

theorem qInteger_mul {t : ℝ} (ht : 0 < t) (a : ℤ) :
    qInteger t a * (t - t⁻¹) = t ^ a - t ^ (-a) := by sorry

theorem qInteger_gt_one {t : ℝ} {a : ℤ} (ht : 0 < t) (ha : 1 < a) :
    1 < qInteger t a := by sorry

theorem p_sum {t : ℝ} {a : ℤ} (ht : 0 < t) (hq : qInteger t a ≠ 0) :
    p t a + p t (-a) = t - t⁻¹ := by sorry

theorem p_product {t : ℝ} (ht : 0 < t) (a : ℤ) :
    p t a * p t (-a) = -((qInteger t a)⁻¹ ^ 2) := by sorry

theorem opposite_product {t : ℝ} {a : ℤ} (ht : 0 < t) (hq : qInteger t a ≠ 0) :
    (t⁻¹ + p t a) * (t⁻¹ + p t (-a)) = 1 - (qInteger t a)⁻¹ ^ 2 := by sorry

theorem positive_exchanges {t : ℝ} {a : ℤ} (ht : 0 < t) (ha : 1 < a) :
    0 < t⁻¹ + p t a ∧ 0 < t⁻¹ + p t (-a) ∧
    (t⁻¹ + p t a) * (t⁻¹ + p t (-a)) = offDiag t a ^ 2 := by sorry

/-- The normalized two-dimensional block satisfies the same quadratic as (D.2). -/
theorem seminormal_quadratic {t : ℝ} {a : ℤ} (ht : 0 < t) (ha : 1 < a)
    (x y : ℝ) :
    p t a * (p t a * x + offDiag t a * y) +
      offDiag t a * (offDiag t a * x + p t (-a) * y) =
    (t - t⁻¹) * (p t a * x + offDiag t a * y) + x := by sorry

theorem at_one (a : ℤ) :
    p 1 a = 1 / (a : ℝ) ∧ offDiag 1 a = Real.sqrt (1 - (a : ℝ)⁻¹ ^ 2) := by sorry

theorem qInteger_zero (t : ℝ) : qInteger t 0 = 0 := by sorry

theorem qInteger_succ {t : ℝ} (ht : 0 < t) (a : ℤ) :
    qInteger t (a + 1) = t * qInteger t a + t ^ (-a) := by sorry

theorem qInteger_nat_cont (n : ℕ) :
    ContinuousOn (fun t => qInteger t n) (Set.Ioi 0) := by sorry

/-- In particular the values at t=1 are continuous, despite the quotient
in the defining formula being 0 / 0 there. -/
theorem qInteger_cont (a : ℤ) :
    ContinuousOn (fun t => qInteger t a) (Set.Ioi 0) := by sorry

theorem qInteger_ne_zero {a : ℤ} {t : ℝ} (ha : a ≠ 0) (ht : 0 < t) :
    qInteger t a ≠ 0 := by sorry

theorem seminormal_cont {a : ℤ} (ha : a ≠ 0) :
    ContinuousOn (fun t => p t a) (Set.Ioi 0) ∧
    ContinuousOn (fun t => offDiag t a) (Set.Ioi 0) := by sorry

end Seminormal

section Paired
open Matrix
variable {n ι : Type} [Fintype n]

/-- The two word coordinates in Definition 5.1 are the matrix row and column. -/
def vec (M : Matrix n n ℂ) (w : n × n) : ℂ := M w.1 w.2

theorem vec_inner (M N : Matrix n n ℂ) :
    (∑ w : n × n, star (vec M w) * vec N w) = (Mᴴ * N).trace := by sorry

/-- A single path block, possibly with multiplicity, on the word space. -/
structure PathBlock (ι n : Type) [Fintype n] where
  E : ι → ι → Matrix n n ℂ
  adj : ∀ i j, (E i j)ᴴ = E j i
  compose : ∀ i j k, E i j * E j k = E i k
  vanish : ∀ i j k l, j ≠ k → E i j * E k l = 0

/-- Here B is the square root of the tensor weight, so Z is the
specialized Schur trace on a single copy of the multiplicity space. -/
def weighted (B : Matrix n n ℂ) (Z : ℝ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  ((Real.sqrt Z : ℂ)⁻¹) • (X * B)

theorem weighted_inner (B : Matrix n n ℂ) (Z Z' : ℝ) (X Y : Matrix n n ℂ) :
    (∑ w : n × n, star (vec (weighted B Z X) w) * vec (weighted B Z' Y) w) =
      (Real.sqrt Z : ℂ)⁻¹ * ((Real.sqrt Z' : ℂ)⁻¹ * ((Xᴴ * Y) * (B * Bᴴ)).trace) := by sorry

theorem PathBlock.off_trace (S : PathBlock ι n) (D : Matrix n n ℂ)
    (hD : ∀ i j, S.E i j * D = D * S.E i j) (i j : ι) (hne : i ≠ j) :
    (S.E i j * D).trace = 0 := by sorry

/-- Gram identity for (5.2) within a shape. The inputs are the
matrix-unit identities and the D.2 diagonal character evaluation. -/
theorem weighted_gram [DecidableEq ι] (S : PathBlock ι n)
    (B : Matrix n n ℂ) {Z : ℝ} (hZ : 0 < Z)
    (hD : ∀ i j, S.E i j * (B * Bᴴ) = (B * Bᴴ) * S.E i j)
    (htrace : ∀ i, (S.E i i * (B * Bᴴ)).trace = (Z : ℂ)) (i j k l : ι) :
    (∑ w : n × n, star (vec (weighted B Z (S.E i j)) w) *
      vec (weighted B Z (S.E k l)) w) = if i = k ∧ j = l then 1 else 0 := by sorry

theorem weighted_orthogonal (B : Matrix n n ℂ) (Z Z' : ℝ)
    (X Y : Matrix n n ℂ) (h : Xᴴ * Y = 0) :
    (∑ w : n × n, star (vec (weighted B Z X) w) * vec (weighted B Z' Y) w) = 0 := by sorry

/-- At unit deformation, the matrix unit in a Schur basis is the sum
of outer products over all multiplicity labels G. -/
theorem weighted_at_one [DecidableEq n] {γ : Type} [Fintype γ]
    (v : γ → ι → n → ℂ) (i j : ι) (w : n × n) :
    vec (weighted 1 (Fintype.card γ)
      (∑ g, Matrix.vecMulVec (v g i) (fun a => star (v g j a)))) w =
    (∑ g, v g i w.1 * star (v g j w.2)) / (Real.sqrt (Fintype.card γ) : ℂ) := by sorry

end Paired

section Factor
open Matrix
variable {d a b c : Type} [Fintype d] [Fintype b] [Fintype c] [DecidableEq c]

/-- The unique factor in (5.6), with W the split encoding and R the
residual encoder including the identity on retained data. -/
theorem split_unique [DecidableEq a] [DecidableEq b] (W : Matrix d a ℂ) (R : Matrix d b ℂ)
    (hW : Wᴴ * W = 1) (hR : Rᴴ * R = 1) (hrange : R * (Rᴴ * W) = W) :
    ∃! U : Matrix b a ℂ, R * U = W ∧ Uᴴ * U = 1 := by sorry

/-- Successive residual factorizations equal the combined one. -/
theorem split_compose (R : Matrix d c ℂ) (W : Matrix d a ℂ) (S : Matrix d b ℂ)
    (U : Matrix b a ℂ) (V : Matrix c b ℂ) (T : Matrix c a ℂ)
    (hR : Rᴴ * R = 1) (hU : S * U = W) (hV : R * V = S) (hT : R * T = W) :
    V * U = T := by sorry

end Factor

section Masks

variable {ι κ α β γ : Type} [LinearOrder ι] [LinearOrder κ] [LinearOrder α] [LinearOrder β]

/-- Two consecutive places in a word. -/
def Next {u : Type} [LinearOrder u] (i j : u) : Prop :=
  i < j ∧ ∀ k, i < k → k < j → False

/-- A retained mask labels each site by a retained letter or by its slot
in the residual subsequence. The latter labels are ordered and exhaustive. -/
structure MaskOK (u : ι → γ ⊕ κ) : Prop where
  ordered : ∀ {i j p q}, i < j → u i = .inr p → u j = .inr q → p < q
  full : ∀ p : κ, ∃ i, u i = .inr p

theorem MaskOK.slot_lt {u : ι → γ ⊕ κ} (hu : MaskOK u) {i j : ι} {p q : κ}
    (hi : u i = .inr p) (hj : u j = .inr q) (hpq : p < q) : i < j := by sorry

theorem MaskOK.slot_eq {u : ι → γ ⊕ κ} (hu : MaskOK u) {i j : ι} {p : κ}
    (hi : u i = .inr p) (hj : u j = .inr p) : i = j := by sorry

theorem MaskOK.next {u : ι → γ ⊕ κ} (hu : MaskOK u) {i j : ι} {p q : κ}
    (hij : Next i j) (hi : u i = .inr p) (hj : u j = .inr q) : Next p q := by sorry

theorem swap_order {i j a b : ι} (hij : Next i j) (hab : a < b)
    (h : ¬(a = i ∧ b = j)) : Equiv.swap i j a < Equiv.swap i j b := by sorry

theorem MaskOK.move {u : ι → γ ⊕ κ} (hu : MaskOK u) {i j : ι} (hij : Next i j)
    (hm : ∀ p q, u i = .inr p → u j = .inr q → False) :
    MaskOK (u ∘ Equiv.swap i j) := by sorry

def fill (l : γ → α) (r : β → α) (u : ι → γ ⊕ κ) (x : κ → β) (i : ι) : α :=
  Sum.elim l (r ∘ x) (u i)

omit [LinearOrder α] [LinearOrder β] in
theorem MaskOK.exchange_fill {u : ι → γ ⊕ κ} (hu : MaskOK u) {i j : ι} {p q : κ}
    (l : γ → α) (r : β → α) (x : κ → β)
    (hi : u i = .inr p) (hj : u j = .inr q) :
    exchange i j (fill l r u x) = fill l r u (exchange p q x) := by sorry

/-- The diagonal mixed coefficient is independent of the residual value.
Disjoint intervals can occur in either order. -/
def Separated (l : γ → α) (r : β → α) : Prop :=
  (∀ c b, l c < r b) ∨ (∀ c b, r b < l c)

omit [LinearOrder β] in
theorem mixed_constants (t : ℂ) {l : γ → α} {r : β → α} (h : Separated l r) (c : γ) :
    ∃ a b : ℂ, ∀ z, diagonal t (l c) (r z) = a ∧ diagonal t (r z) (l c) = b := by sorry

/-- Linear span of products of adjacent Hecke generators.
No classification of simple modules is used here. -/
inductive Span (t : ℂ) {ι α : Type} [LinearOrder ι] [LinearOrder α] :
    (((ι → α) → ℂ) → (ι → α) → ℂ) → Prop
  | zero : Span t (fun _ _ => 0)
  | one : Span t (fun f => f)
  | add {A B} : Span t A → Span t B → Span t (fun f x => A f x + B f x)
  | scale (c : ℂ) {A} : Span t A → Span t (fun f x => c * A f x)
  | step (i j : ι) (h : Next i j) {A} : Span t A → Span t (fun f => tensor t i j (A f))

/-- The populated masks in a residual block can be arbitrary linear
combinations of smaller-alphabet generators. This property is preserved
by multiplication on the left by any Hecke element. -/
theorem residual_span (t : ℂ) (l : γ → α) (r : β → α)
    (hr : StrictMono r) (hsep : Separated l r)
    (F : ((κ → β) → ℂ) → (ι → α) → ℂ)
    (hF : ∀ u : ι → γ ⊕ κ, MaskOK u → Span t (fun f x => F f (fill l r u x)))
    (A : ((ι → α) → ℂ) → (ι → α) → ℂ) (hA : Span t A) :
    ∀ u : ι → γ ⊕ κ, MaskOK u → Span t (fun f x => A (F f) (fill l r u x)) := by sorry

omit [LinearOrder β] in
theorem Separated.ne {l : γ → α} {r : β → α} (h : Separated l r) (c : γ) (b : β) :
    l c ≠ r b := by sorry

/-- A split with retained positions and letters determines the original word
and the residual list, and conversely. Finiteness only enters in rigidity of
strictly increasing self-maps of the residual slots. -/
theorem fill_unique [Finite κ] {l : γ → α} {r : β → α} (hl : Function.Injective l)
    (hr : StrictMono r) (hsep : Separated l r) {u v : ι → γ ⊕ κ} (hu : MaskOK u)
    (hv : MaskOK v) {x y : κ → β} (h : fill l r u x = fill l r v y) :
    u = v ∧ x = y := by sorry

/-- Extend amplitudes by zero away from the chosen input mask. -/
def injectMask [Fintype κ] [Fintype β] (l : γ → α) (r : β → α)
    (u : ι → γ ⊕ κ) (f : (κ → β) → ℂ) (y : ι → α) : ℂ := by
  classical
  exact ∑ x, if fill l r u x = y then f x else 0

theorem injectMask_same [Fintype κ] [Fintype β] {l : γ → α} {r : β → α}
    (hl : Function.Injective l) (hr : StrictMono r) (hsep : Separated l r)
    {u : ι → γ ⊕ κ} (hu : MaskOK u) (f : (κ → β) → ℂ) (x : κ → β) :
    injectMask l r u f (fill l r u x) = f x := by sorry

theorem injectMask_other [Fintype κ] [Fintype β] {l : γ → α} {r : β → α}
    (hl : Function.Injective l) (hr : StrictMono r) (hsep : Separated l r)
    {u v : ι → γ ⊕ κ} (hu : MaskOK u) (hv : MaskOK v) (hne : u ≠ v)
    (f : (κ → β) → ℂ) (x : κ → β) :
    injectMask l r u f (fill l r v x) = 0 := by sorry

/-- D.3, unweighted matrix block statement. Fix an arbitrary pair of
masks with the same residual length. The corresponding block of every
Hecke element belongs to the smaller Hecke span. This covers retaining
either the smallest or the largest letters. -/
theorem split_block [Fintype κ] [Fintype β] (t : ℂ) {l : γ → α} {r : β → α}
    (hl : Function.Injective l) (hr : StrictMono r) (hsep : Separated l r)
    {u v : ι → γ ⊕ κ} (hu : MaskOK u) (hv : MaskOK v)
    {A : ((ι → α) → ℂ) → (ι → α) → ℂ} (hA : Span t A) :
    Span t (fun f x => A (injectMask l r u f) (fill l r v x)) := by sorry

section Weighted
variable [Fintype ι] [Fintype κ]

/-- Scalar factor from the retained letters of a mask. -/
def retainedWeight (d : α → ℂ) (l : γ → α) (u : ι → γ ⊕ κ) : ℂ :=
  ∏ i, Sum.elim (d ∘ l) (fun _ => (1 : ℂ)) (u i)

omit [LinearOrder α] [LinearOrder β] in
theorem weight_fill (d : α → ℂ) (l : γ → α) (r : β → α)
    {u : ι → γ ⊕ κ} (hu : MaskOK u) (x : κ → β) :
    weight d (fill l r u x) = retainedWeight d l u * weight (d ∘ r) x := by sorry

omit [LinearOrder β] in
theorem weight_inject [Fintype β] (d : α → ℂ) (l : γ → α) (r : β → α)
    {u : ι → γ ⊕ κ} (hu : MaskOK u) (f : (κ → β) → ℂ) :
    weight d * injectMask l r u f =
    retainedWeight d l u • injectMask l r u (weight (d ∘ r) * f) := by sorry

omit [Fintype ι] in
theorem Span.scalar {t : ℂ} {A : ((ι → α) → ℂ) → (ι → α) → ℂ} (hA : Span t A)
    (z : ℂ) (g : (ι → α) → ℂ) : A (z • g) = z • A g := by sorry

/-- D.3 with multiplicative weights, including the principal specialization.
On the residual alphabet one may take d(r+b)=q^r d(b) and absorb the
constant q^(r·length) into the smaller-alphabet operator. -/
theorem split_weighted_block [Fintype β] (t : ℂ) {l : γ → α} {r : β → α}
    (hl : Function.Injective l) (hr : StrictMono r) (hsep : Separated l r)
    {u v : ι → γ ⊕ κ} (hu : MaskOK u) (hv : MaskOK v)
    {A : ((ι → α) → ℂ) → (ι → α) → ℂ} (hA : Span t A) (d : α → ℂ) :
    ∃ C : ((κ → β) → ℂ) → (κ → β) → ℂ, Span t C ∧
    ∀ f x, A (weight d * injectMask l r u f) (fill l r v x) = C (weight (d ∘ r) * f) x := by sorry

theorem Span.weight_support {t : ℂ} {A : ((ι → α) → ℂ) → (ι → α) → ℂ} (hA : Span t A)
    (d : α → ℂ) (f : (ι → α) → ℂ) (z : ℂ) (hf : ∀ x, weight d x ≠ z → f x = 0) :
    ∀ x, weight d x ≠ z → A f x = 0 := by sorry

omit [LinearOrder α] [LinearOrder β] in
theorem weight_mask_count {l : γ → α} {r : β → α} (d : α → ℂ)
    (hl : ∀ c, d (l c) = 1) (hr : ∀ b, d (r b) = 2)
    {u : ι → γ ⊕ κ} (hu : MaskOK u) (x : κ → β) :
    weight d (fill l r u x) = 2 ^ Fintype.card κ := by sorry

omit [LinearOrder β] in
/-- D.3, blocks with inconsistent residual lengths vanish. -/
theorem split_different_lengths [Fintype β] {κ' : Type} [Fintype κ'] [LinearOrder κ']
    (t : ℂ) {l : γ → α} {r : β → α} (hsep : Separated l r)
    {u : ι → γ ⊕ κ} {v : ι → γ ⊕ κ'} (hu : MaskOK u) (hv : MaskOK v)
    (hne : Fintype.card κ ≠ Fintype.card κ')
    {A : ((ι → α) → ℂ) → (ι → α) → ℂ} (hA : Span t A)
    (f : (κ → β) → ℂ) (x : κ' → β) :
    A (injectMask l r u f) (fill l r v x) = 0 := by sorry

end Weighted

end Masks

section Characters

open LinearMap Module

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The rank-continuity argument of D.2 on each weight space. In fact only
continuity of the trace of the path projection is needed. -/
theorem projector_trace (P : ℝ → Module.End ℂ V)
    (hp : ∀ t > 0, IsIdempotentElem (P t))
    (hc : ContinuousOn (fun t => LinearMap.trace ℂ V (P t)) (Set.Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    LinearMap.trace ℂ V (P t) = LinearMap.trace ℂ V (P 1) := by sorry

/-- Specialize the trace at t=1 after decomposing into weight spaces. -/
theorem character_from_one {μ : Type} [Fintype μ]
    (P : μ → ℝ → Module.End ℂ V) (w : μ → ℂ)
    (hp : ∀ i t, 0 < t → IsIdempotentElem (P i t))
    (hc : ∀ i, ContinuousOn (fun t => LinearMap.trace ℂ V (P i t)) (Set.Ioi 0))
    (Z : ℂ) (h1 : (∑ i, w i * LinearMap.trace ℂ V (P i 1)) = Z)
    {t : ℝ} (ht : 0 < t) :
    (∑ i, w i * LinearMap.trace ℂ V (P i t)) = Z := by sorry

end Characters

section Assembly
open Matrix
variable {m a : Type} [Fintype m] [DecidableEq m] [DecidableEq a]
    {d b : m → Type} [∀ i, Fintype (d i)] [∀ i, Fintype (b i)]
    [∀ i, DecidableEq (b i)]

/-- Direct sum over the retained data, allowing different residual lengths
in different summands. The local premise is a column expansion, without
norm or consistency requirements on the coefficients. -/
theorem split_blocks (R : ∀ i, Matrix (d i) (b i) ℂ)
    (W : Matrix (Σ i, d i) a ℂ) (hW : Wᴴ * W = 1) (hR : ∀ i, (R i)ᴴ * R i = 1)
    (hex : ∀ i j, ∃ c : b i → ℂ, ∀ x, W ⟨i,x⟩ j = ∑ p, R i x p * c p) :
    ∃! U : Matrix (Σ i, b i) a ℂ, blockDiagonal' R * U = W ∧ Uᴴ * U = 1 := by sorry

end Assembly

section BlockColumns
variable {ι κ α β γ ν : Type} [LinearOrder ι] [LinearOrder κ] [LinearOrder α]
    [LinearOrder β] [Fintype ι] [Fintype κ] [Fintype β] [Fintype ν]

/-- (5.6) at one mask pair. The residual basis premise concerns only
the *smaller* alphabet and does not mention the parent or either mask. -/
theorem split_column (t : ℂ) {l : γ → α} {r : β → α}
    (hl : Function.Injective l) (hr : StrictMono r) (hsep : Separated l r)
    {u v : ι → γ ⊕ κ} (hu : MaskOK u) (hv : MaskOK v)
    {A : ((ι → α) → ℂ) → (ι → α) → ℂ} (hA : Span t A) (d : α → ℂ)
    (R : Matrix ((κ → β) × (κ → β)) ν ℂ)
    (hbasis : ∀ B : ((κ → β) → ℂ) → (κ → β) → ℂ, Span t B →
      ∃ c : ν → ℂ, ∀ w : (κ → β) × (κ → β),
        B (weight (d ∘ r) * Pi.single w.2 1) w.1 = ∑ p, R w p * c p) :
    ∃ c : ν → ℂ, ∀ w : (κ → β) × (κ → β),
      A (weight d * injectMask l r u (Pi.single w.2 1)) (fill l r v w.1) =
      ∑ p, R w p * c p := by sorry

end BlockColumns

section Rescale
variable {I J : Type} [Fintype I] [LinearOrder J]

/-- Cell pairs oriented towards the larger content. Only legal exchanges
(|content difference| > 1) need a rescaling. -/
abbrev Crossing (c : I → ℤ) := {w : I × I // 1 < c w.2 - c w.1}

def diff {c : I → ℤ} (w : Crossing c) : ℤ := c w.val.2 - c w.val.1

def ratio (t : ℝ) (a : ℤ) : ℝ := (t⁻¹ + p t a) / offDiag t a

def crossingFactor (t : ℝ) {c : I → ℤ} (pos : I → J) (w : Crossing c) : ℝ :=
  if pos w.val.2 < pos w.val.1 then ratio t (diff w) else 1

/-- The product is over cells, so its value is independent of the
chosen sequence of exchanges from a reference order. -/
def rescale (t : ℝ) (c : I → ℤ) (pos : I → J) : ℝ :=
  ∏ w : Crossing c, crossingFactor t pos w

theorem offDiag_pos {t : ℝ} {a : ℤ} (ht : 0 < t) (ha : 1 < a) : 0 < offDiag t a := by sorry

theorem rescale_pos {t : ℝ} (ht : 0 < t) (c : I → ℤ) (pos : I → J) :
    0 < rescale t c pos := by sorry

omit [Fintype I] in
theorem crossing_unchanged (t : ℝ) {c : I → ℤ} (pos : I → J)
    (hinj : Function.Injective pos) (w z : Crossing c)
    (h : Next (pos w.val.1) (pos w.val.2)) (hne : z ≠ w) :
    crossingFactor t (Equiv.swap (pos w.val.1) (pos w.val.2) ∘ pos) z =
    crossingFactor t pos z := by sorry

theorem rescale_step (t : ℝ) {c : I → ℤ} (pos : I → J)
    (hinj : Function.Injective pos) (w : Crossing c)
    (h : Next (pos w.val.1) (pos w.val.2)) :
    rescale t c (Equiv.swap (pos w.val.1) (pos w.val.2) ∘ pos) =
    ratio t (diff w) * rescale t c pos := by sorry

/-- D.1. A single global diagonal basis change makes both orientations
of every legal adjacent exchange have the claimed positive coefficient. -/
theorem normalize_exchange {t : ℝ} (ht : 0 < t) {c : I → ℤ} (pos : I → J)
    (hinj : Function.Injective pos) (w : Crossing c)
    (h : Next (pos w.val.1) (pos w.val.2)) :
    let y := Equiv.swap (pos w.val.1) (pos w.val.2) ∘ pos
    (t⁻¹ + p t (diff w)) * rescale t c pos / rescale t c y = offDiag t (diff w) ∧
    (t⁻¹ + p t (-(diff w))) * rescale t c y / rescale t c pos = offDiag t (diff w) := by sorry

end Rescale

end FourierSchur.Hecke

end
end
