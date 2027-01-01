import Mathlib.GroupTheory.Perm.DomMulAct
import Reference.Foundations.CircuitModel
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Semiring
import Reference.Foundations.Encodings
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Equiv.Fin.Basic
import Reference.Foundations.PulseOperations
import Mathlib.Algebra.FreeMonoid.UniqueProds
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
set_option Elab.async true

-- Coset Circuits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Concrete Hilbert-space encodings and physical gate reductions for Sections 3 and 4. -/
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
namespace FourierSchur.Coset
variable {k : ℕ} {D : Type} [LinearOrder D]

section Blocks

/-- Equal-letter positions are contiguous in the sorted word. -/
theorem contiguous (μ : Sorted k D) {i j l : Fin k} (hij : i ≤ j) (hjl : j ≤ l)
    (he : μ.val i = μ.val l) : μ.val j = μ.val l := by sorry

abbrev Block (μ : Sorted k D) (c : D) := {i : Fin k // μ.val i = c}

def stabilizeRight (μ : Sorted k D) :
    Stabilizer μ ≃ {g : Perm k // μ.val ∘ g = μ.val} :=
  Equiv.subtypeEquiv (Equiv.inv (Perm k)) (fun _ => Iff.rfl)

/-- Independent orders of all equal-letter blocks are exactly a
stabilizer element. Empty blocks have a unique order. -/
def blockOrders (μ : Sorted k D) :
    Stabilizer μ ≃ (∀ c : D, Equiv.Perm (Block μ c)) :=
  let t := MulAction.stabilizer (DomMulAct (Perm k)) μ.val
  let e : {g : Perm k // μ.val ∘ g = μ.val} ≃ t :=
    Equiv.subtypeEquiv DomMulAct.mk (fun _ => Iff.rfl)
  (stabilizeRight μ).trans (e.trans
    (MulOpposite.opEquiv.trans (DomMulAct.stabilizerMulEquiv μ.val).toEquiv))

theorem stabilizer_size (μ : Sorted k D) :
    Fintype.card (Stabilizer μ) =
      ∏ c ∈ Finset.univ.image μ.val, Nat.factorial (Fintype.card (Block μ c)) := by sorry

theorem orders_factor (μ : Sorted k D) :
    amp (Stabilizer μ) = ∏ c ∈ Finset.univ.image μ.val, amp (Equiv.Perm (Block μ c)) := by sorry

theorem occupied_lengths (μ : Sorted k D) :
    (∑ c ∈ Finset.univ.image μ.val, Fintype.card (Block μ c)) = k := by sorry

end Blocks

section Hilbert

open WithLp

abbrev State (X : Type) := EuclideanSpace ℂ X

theorem inner_ip {X : Type} [Fintype X] (ψ φ : State X) :
    inner ℂ ψ φ = ip (ofLp ψ) (ofLp φ) := by sorry

/-- Uniform superposition in every fiber of a surjection. -/
def spread {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (f : X → Y) (hf : Function.Surjective f) :
    State Y →ₗᵢ[ℂ] State X :=
  let a (y : Y) := amp {x : X // f x = y}
  let F : State Y →ₗ[ℂ] State X :=
    { toFun := fun ψ => toLp 2 (fun x : X => a (f x) * ψ (f x))
      map_add' := by
        intro ψ φ
        apply PiLp.ext
        intro x
        exact mul_add _ _ _
      map_smul' := by
        intro c ψ
        apply PiLp.ext
        intro x
        exact mul_left_comm _ _ _ }
  F.isometryOfInner (by
    intro ψ φ
    rw [inner_ip, inner_ip]
    change (∑ x : X, conj (a (f x) * ψ (f x)) * (a (f x) * φ (f x))) =
      ∑ y : Y, conj (ψ y) * φ y
    rw [← Fintype.sum_fiberwise f]
    apply Finset.sum_congr rfl
    intro y _
    obtain ⟨z, hz⟩ := hf y
    let _ : Nonempty {x : X // f x = y} := ⟨⟨z, hz⟩⟩
    have hy : ∀ x : {x : X // f x = y}, f x.val = y := fun x => x.property
    simp only [hy, a, map_mul, amp_real, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      _ = (amp {x : X // f x = y} * amp {x : X // f x = y} * Fintype.card {x : X // f x = y}) *
          (conj (ψ y) * φ y) := by ac_rfl
      _ = _ := by rw [amp_sq, one_mul])

variable [Fintype D]

abbrev Output (k : ℕ) (D : Type) [LinearOrder D] := Sorted k D × Perm k
abbrev Packed (k : ℕ) (D : Type) [LinearOrder D] := Σ μ : Sorted k D, Orbit μ × Stabilizer μ

/-- All sorted contents are simultaneously allowed. -/
def embedding (k : ℕ) (D : Type) [LinearOrder D] [Fintype D] :
    State (Word k D) →ₗᵢ[ℂ] State (Output k D) :=
  let F : State (Word k D) →ₗ[ℂ] State (Output k D) :=
    { toFun := fun ψ => toLp 2 (fun p => fullJ (ofLp ψ) p.1 p.2)
      map_add' := by
        intro ψ φ
        apply PiLp.ext
        intro p
        exact mul_add _ _ _
      map_smul' := by
        intro c ψ
        apply PiLp.ext
        intro p
        exact mul_left_comm _ _ _ }
  F.isometryOfInner (by
    intro ψ φ
    rw [inner_ip, inner_ip]
    unfold ip
    rw [Fintype.sum_prod_type]
    exact fullJ_inner (ofLp ψ) (ofLp φ))

def symmetric (k : ℕ) (D : Type) [LinearOrder D] [Fintype D] :
    State (Sorted k D) →ₗᵢ[ℂ] State (Word k D) :=
  spread sort (fun μ => ⟨μ.val, sort_id μ⟩)

theorem symmetric_apply (ψ : State (Sorted k D)) (x : Word k D) :
    symmetric k D ψ x = amp (Orbit (sort x)) * ψ (sort x) := by sorry

def uniform (k : ℕ) (D : Type) [LinearOrder D] [Fintype D] :
    State (Sorted k D) →ₗᵢ[ℂ] State (Output k D) :=
  (embedding k D).comp (symmetric k D)

/-- Coherent version of Lemma 4.4. In the image of the symmetric
superposition the permutation register is uniform, independent of μ. -/
theorem uniform_apply (ψ : State (Sorted k D)) (μ : Sorted k D) (g : Perm k) :
    uniform k D ψ (μ, g) = amp (Perm k) * ψ μ := by sorry

/-- Keep the sorted content in an explicit second register alongside
the word. On one orbit this register is constant. -/
def retain (k : ℕ) (D : Type) [LinearOrder D] [Fintype D] :
    State (Word k D) →ₗᵢ[ℂ] State (Sorted k D × Word k D) :=
  let F : State (Word k D) →ₗ[ℂ] State (Sorted k D × Word k D) :=
    { toFun := fun ψ => toLp 2 (fun p => if p.1 = sort p.2 then ψ p.2 else 0)
      map_add' := by
        intro ψ φ
        apply PiLp.ext
        intro p
        change (if p.1 = sort p.2 then ψ p.2 + φ p.2 else 0) =
          (if p.1 = sort p.2 then ψ p.2 else 0) + (if p.1 = sort p.2 then φ p.2 else 0)
        split_ifs <;> simp
      map_smul' := by
        intro c ψ
        apply PiLp.ext
        intro p
        change (if p.1 = sort p.2 then c * ψ p.2 else 0) =
          c * (if p.1 = sort p.2 then ψ p.2 else 0)
        split_ifs <;> simp }
  F.isometryOfInner (by
    intro ψ φ
    rw [inner_ip, inner_ip]
    unfold ip
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    change (∑ μ : Sorted k D, conj (if μ = sort x then ψ x else 0) *
      (if μ = sort x then φ x else 0)) = _
    rw [Finset.sum_eq_single (sort x)]
    · simp
    · intro μ _ hn
      simp [hn]
    · simp)

theorem retained_shuffle (ψ : State (Sorted k D)) (μ : Sorted k D) (x : Word k D) :
    retain k D (symmetric k D ψ) (μ,x) =
      if μ = sort x then amp (Orbit μ) * ψ μ else 0 := by sorry

def routing (k : ℕ) (D : Type) [LinearOrder D] : Packed k D ≃ Output k D :=
  (Equiv.sigmaCongrRight route).trans (Equiv.sigmaEquivProd _ _)

omit [Fintype D] in
theorem routing_apply (μ : Sorted k D) (x : Orbit μ) (h : Stabilizer μ) :
    routing k D ⟨μ,x,h⟩ = (μ, h.val * sorter x.val) := by sorry

def permute (k : ℕ) (D : Type) [LinearOrder D] [Fintype D] :
    State (Packed k D) ≃ₗᵢ[ℂ] State (Output k D) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (routing k D)

def orders (k : ℕ) (D : Type) [LinearOrder D] [Fintype D] :
    State (Word k D) →ₗᵢ[ℂ] State (Packed k D) :=
  (permute k D).symm.toLinearIsometry.comp (embedding k D)

/-- Before reversible routing, the state has precisely the amplitudes
of the input word tensored with uniform orders on its equal-letter blocks. -/
theorem orders_apply (ψ : State (Word k D)) (μ : Sorted k D) (x : Orbit μ) (h : Stabilizer μ) :
    orders k D ψ ⟨μ, x, h⟩ = amp (Stabilizer μ) * ψ x.val := by sorry

theorem orders_amplitudes (ψ : State (Word k D)) (μ : Sorted k D)
    (x : Orbit μ) (h : Stabilizer μ) :
    orders k D ψ ⟨μ, x, h⟩ =
      (∏ c ∈ Finset.univ.image μ.val, amp (Equiv.Perm (Block μ c))) * ψ x.val := by sorry

theorem permute_orders : (permute k D).toLinearIsometry.comp (orders k D) = embedding k D := by sorry

end Hilbert

/-- Least binary key parameter N = 2^r from Lemma 4.1. -/
def keyBits (k : ℕ) (δ : ℝ) : ℕ := Nat.clog 2 ⌈32 * k / δ⌉₊

theorem keyBits_iff (k m : ℕ) (δ : ℝ) : keyBits k δ ≤ m ↔ 32 * k / δ ≤ (2 : ℝ) ^ m := by sorry

theorem keyBits_size (k : ℕ) (δ : ℝ) : 32 * k / δ ≤ (2 : ℝ) ^ keyBits k δ := by sorry

theorem keyBits_error (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    2 * k / ((2 : ℝ) ^ keyBits k δ) ^ 2 ≤ δ := by sorry

theorem keyBits_bound (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    Nat.clog 2 k ≤ keyBits k δ ∧
    keyBits k δ ≤ Nat.clog 2 ⌈((k : ℝ) + 2) / δ⌉₊ + 5 := by sorry

section Physical

open FourierSchur.Model

variable {n : ℕ} {δ ε b₁ b₂ : ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem restrict_budget {i o : E →ₗᵢ[ℂ] Space n} (h : Within i o b₁ δ) (j : F →ₗᵢ[ℂ] E) :
    Within (i.comp j) (o.comp j) b₁ δ := by sorry

variable [Fintype D]

/-- Lemma 4.1 as a circuit reduction. The two inputs are uniform
equal-block orders and the reversible classical permutation of basis
states. Each is charged, and routing is exact. -/
theorem coset_circuit (input : State (Word k D) →ₗᵢ[ℂ] Space n)
    (pk : State (Packed k D) →ₗᵢ[ℂ] Space n) (pg : State (Output k D) →ₗᵢ[ℂ] Space n)
    (h₁ : Within input (pk.comp (orders k D)) b₁ δ)
    (h₂ : Within pk (pg.comp (permute k D).toLinearIsometry) b₂ 0) :
    Within input (pg.comp (embedding k D)) (b₁ + b₂) δ := by sorry

/-- Lemma 4.4 as a circuit reduction. Inverse erasure uses the same
gate budget and error, with ideal image as its promise. -/
theorem shuffle_circuit (input : State (Sorted k D) →ₗᵢ[ℂ] Space n)
    (pw : State (Word k D) →ₗᵢ[ℂ] Space n) (pg : State (Output k D) →ₗᵢ[ℂ] Space n)
    (h₁ : Within input (pg.comp (uniform k D)) b₁ (δ / 2))
    (h₂ : Within pw (pg.comp (embedding k D)) b₂ (δ / 2)) :
    Within input (pw.comp (symmetric k D)) (b₁ + b₂) δ ∧
      Within (pw.comp (symmetric k D)) input (b₁ + b₂) δ := by sorry

/-- Lemma 4.4 including the retained content register, with no
assumption on the superposition across different contents. -/
theorem shuffle_with_control (input : State (Sorted k D) →ₗᵢ[ℂ] Space n)
    (pc : State (Sorted k D × Word k D) →ₗᵢ[ℂ] Space n)
    (pg : State (Output k D) →ₗᵢ[ℂ] Space n)
    (h₁ : Within input (pg.comp (uniform k D)) b₁ (δ / 2))
    (h₂ : Within (pc.comp (retain k D)) (pg.comp (embedding k D)) b₂ (δ / 2)) :
    Within input (pc.comp ((retain k D).comp (symmetric k D))) (b₁ + b₂) δ ∧
      Within (pc.comp ((retain k D).comp (symmetric k D))) input (b₁ + b₂) δ := by sorry

/-- Lemma 3.1: a list of physical gates with one explicit Fourier
sublist and only the two non-Fourier calls charged to overhead.
E may be the whole direct sum of the promised lengths. -/
theorem schur_circuit {input j f output : E →ₗᵢ[ℂ] Space n} (qft : Circuit n)
    (hj : Within input j b₁ (ε / 3))
    (hf : Implements qft j f (ε / 3))
    (hd : Within f output b₂ (ε / 3)) :
    ∃ pre post : Circuit n,
      ((pre ++ qft ++ post).length : ℝ) ≤ qft.length + (b₁ + b₂) ∧
      Implements (pre ++ qft ++ post) input output ε ∧
      Implements (dagger (pre ++ qft ++ post)) output input ε ∧
      (dagger (pre ++ qft ++ post)).length = (pre ++ qft ++ post).length := by sorry

/-- With the uniform-order and reversible-routing gate bounds as input,
the overhead depends only logarithmically on the key precision. -/
theorem coset_budget {d : ℕ} (hd : 2 ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (C₁ C₂ p : ℕ) (input : State (Word k (Fin d)) →ₗᵢ[ℂ] Space n)
    (pk : State (Packed k (Fin d)) →ₗᵢ[ℂ] Space n)
    (pg : State (Output k (Fin d)) →ₗᵢ[ℂ] Space n)
    (h₁ : Within input (pk.comp (orders k (Fin d)))
      ((C₁ * k * (keyBits k δ) ^ p : ℕ) : ℝ) (2 * k / ((2 : ℝ) ^ keyBits k δ) ^ 2))
    (h₂ : Within pk (pg.comp (permute k (Fin d)).toLinearIsometry)
      ((C₂ * k * Nat.clog 2 d * (Nat.clog 2 k) ^ p : ℕ) : ℝ) 0) :
    Within input (pg.comp (embedding k (Fin d)))
      (((C₁ + C₂) * k * Nat.clog 2 d * (Nat.clog 2 ⌈((k : ℝ) + 2) / δ⌉₊ + 5) ^ p : ℕ) : ℝ)
      δ := by sorry

end Physical
end FourierSchur.Coset

end
end

-- Coset Pad
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Theorem 3.1. Pad a short word with distinct new letters. The padded
output permutation fixes every new position. All identities hold also
for k = 0 and k = n. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CosetPad
open Coset
open scoped Classical

variable {k n d : ℕ} (h : k ≤ n)

def pad (_h : k ≤ n) (x : Word k (Fin d)) : Word n (Fin (d+n)) :=
  fun i => if hi : i.val < k then Fin.castLE (Nat.le_add_right d n) (x ⟨i.val,hi⟩)
    else Fin.natAdd d i

theorem pad_lt (x : Word k (Fin d)) (i : Fin n) (hi : i.val < k) :
    (pad h x i).val = (x ⟨i.val,hi⟩).val := by sorry

theorem pad_ge (x : Word k (Fin d)) (i : Fin n) (hi : k ≤ i.val) :
    (pad h x i).val = d+i.val := by sorry

theorem pad_at (x : Word k (Fin d)) (i : Fin k) :
    (pad h x (Fin.castLE h i)).val = (x i).val := by sorry

theorem pad_injective : Function.Injective (pad (d:=d) h) := by sorry

def sorted (μ : Sorted k (Fin d)) : Sorted n (Fin (d+n)) :=
  ⟨pad h μ.val,by
    intro i j hij
    rw [Fin.le_def] at hij ⊢
    by_cases hj : j.val < k
    · rw [pad_lt _ _ _ hj,pad_lt _ _ _ (hij.trans_lt hj)]
      exact μ.property (show (⟨i.val,hij.trans_lt hj⟩ : Fin k) ≤ ⟨j.val,hj⟩ from hij)
    rw [pad_ge _ _ _ (le_of_not_gt hj)]
    by_cases hi : i.val < k
    · rw [pad_lt _ _ _ hi]; omega
    · rw [pad_ge _ _ _ (le_of_not_gt hi)]; omega⟩

theorem sorted_injective : Function.Injective (sorted (d:=d) h) := by sorry

def act (g : Perm k) (i : Fin n) : Fin n :=
  if hi : i.val < k then Fin.castLE h (g ⟨i.val,hi⟩) else i

theorem act_at (g : Perm k) (i : Fin k) :
    act h g (Fin.castLE h i) = Fin.castLE h (g i) := by sorry

theorem act_inv (g : Perm k) (i : Fin n) : act h g⁻¹ (act h g i) = i := by sorry

def perm (g : Perm k) : Perm n where
  toFun := act h g
  invFun := act h g⁻¹
  left_inv := act_inv h g
  right_inv := by
    intro i
    simpa only [inv_inv] using act_inv h g⁻¹ i

theorem perm_lt (g : Perm k) (i : Fin n) (hi : i.val < k) :
    (perm h g i).val = (g ⟨i.val,hi⟩).val := by sorry

theorem perm_ge (g : Perm k) (i : Fin n) (hi : k ≤ i.val) :
    (perm h g i).val = i.val := by sorry

theorem perm_at (g : Perm k) (i : Fin k) :
    perm h g (Fin.castLE h i) = Fin.castLE h (g i) := by sorry

theorem perm_injective : Function.Injective (perm h) := by sorry

theorem pad_comp (x : Word k (Fin d)) (g : Perm k) :
    pad h x ∘ perm h g = pad h (x ∘ g) := by sorry

theorem pad_move (x : Word k (Fin d)) (g : Perm k) :
    move (perm h g) (pad h x) = pad h (move g x) := by sorry

theorem sort_pad (x : Word k (Fin d)) : sort (pad h x) = sorted h (sort x) := by sorry

theorem recover_pad (μ : Sorted k (Fin d)) (g : Perm k) :
    (recover (sorted h μ) (perm h g)).val = pad h (recover μ g).val := by sorry

theorem fixes (x y : Word k (Fin d)) (f : Perm n) (e : pad h x ∘ f = pad h y)
    (i : Fin n) (hi : k ≤ i.val) : f i = i := by sorry

theorem factors (f : Perm n) (hf : ∀ i : Fin n, k ≤ i.val → f i = i) :
    ∃ g, perm h g = f := by sorry

theorem stabilize (μ : Sorted k (Fin d)) (g : Stabilizer μ) :
    move (perm h g.val) (sorted h μ).val = (sorted h μ).val := by sorry

def stab (μ : Sorted k (Fin d)) : Stabilizer μ → Stabilizer (sorted h μ) :=
  fun g => ⟨perm h g.val,stabilize h μ g⟩

theorem stab_bijective (μ : Sorted k (Fin d)) : Function.Bijective (stab h μ) := by sorry

theorem amp_pad (μ : Sorted k (Fin d)) :
    amp (Stabilizer (sorted h μ)) = amp (Stabilizer μ) := by sorry

/-- Zero-extension from the short word space to the padded word space. -/
def input (a : Word k (Fin d) → ℂ) (y : Word n (Fin (d+n))) : ℂ :=
  if e : y ∈ Set.range (pad h) then a e.choose else 0

theorem input_pad (a : Word k (Fin d) → ℂ) (x : Word k (Fin d)) :
    input h a (pad h x) = a x := by sorry

theorem fullJ_pad (a : Word k (Fin d) → ℂ) (μ : Sorted k (Fin d)) (g : Perm k) :
    fullJ (input h a) (sorted h μ) (perm h g) = fullJ a μ g := by sorry

theorem covered (μ : Sorted n (Fin (d+n))) (g : Perm n)
    (he : (recover μ g).val ∈ Set.range (pad h)) :
    ∃ (ν : Sorted k (Fin d)) (f : Perm k), sorted h ν = μ ∧ perm h f = g := by sorry

theorem fullJ_zero (a : Word k (Fin d) → ℂ) (μ : Sorted n (Fin (d+n))) (g : Perm n)
    (he : ¬∃ (ν : Sorted k (Fin d)) (f : Perm k), sorted h ν = μ ∧ perm h f = g) :
    fullJ (input h a) μ g = 0 := by sorry

variable {E : Type} [AddCommMonoid E] [Module ℂ E]

theorem sum_input (a : Word k (Fin d) → ℂ) (v : Word n (Fin (d+n)) → E) :
    ∑ x, input h a x • v x = ∑ x, a x • v (pad h x) := by sorry

theorem sum_output (a : Word k (Fin d) → ℂ)
    (v : Sorted n (Fin (d+n)) → Perm n → E) :
    ∑ μ, ∑ g, fullJ (input h a) μ g • v μ g =
    ∑ μ, ∑ g, fullJ a μ g • v (sorted h μ) (perm h g) := by sorry

end FourierSchur.CosetPad

end
end

-- Row Recursion Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit integer schedules of Lemma 5.5.  Each occurrence in Algorithm 5.2
is counted, even when different requests have identical numerical parameters.
The supplied encoder E is displayed separately from the boundary Fourier calls. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace FourierSchur.RowRecursionPrice
open Encoding (up up_bounds up_pos)
variable {L M u s w : ℕ}

abbrev delta (L u : ℕ) := up u (L^5)
abbrev retained (L u : ℕ) := u - 2 * delta L u
abbrev rows (L u s : ℕ) := s - retained L u
abbrev width (M u w : ℕ) := min w (up (2*M) u)
abbrev boundary (L M u w : ℕ) := 2 * delta L u * width M u w
abbrev child (L M u s w : ℕ) := min M (rows L u s * width M u w)

structure Input (L M u s w : ℕ) : Prop where
  scale : 2 ≤ L
  large : (L^5)^2 ≤ 4*u
  extend : u < s
  upper : s ≤ 2*u
  narrow : w ≤ 3*u
  site : u ≤ M
  area : M ≤ s*w

theorem scale (h : Input L M u s w) :
    32 ≤ L^5 ∧ L^5 ≤ u ∧ 1 ≤ w ∧ 1 ≤ M := by sorry

theorem cut_ok (h : Input L M u s w) :
    L^2 ≤ delta L u ∧ 1 ≤ delta L u ∧ 8*delta L u ≤ u ∧
    retained L u + 2*delta L u = u ∧ 1 ≤ retained L u ∧
    rows L u s = s-u + 2*delta L u ∧ retained L u + rows L u s = s ∧
    2*delta L u < rows L u s ∧ rows L u s ≤ 2*u := by sorry

theorem width_ok (h : Input L M u s w) :
    1 ≤ width M u w ∧ width M u w ≤ w ∧ u * width M u w ≤ 3*M := by sorry

theorem boundary_ok (h : Input L M u s w) :
    1 ≤ boundary L M u w ∧ L^5 * boundary L M u w ≤ 12*M ∧ boundary L M u w ≤ M := by sorry

/-- The supplied child uses exactly the proposed rectangle. Its own work
is charged to the recursive node. The capped input size fits all old wires. -/
theorem child_ok (h : Input L M u s w) :
    1 ≤ rows L u s ∧ 1 ≤ child L M u s w ∧ child L M u s w ≤ M ∧
    child L M u s w ≤ rows L u s * width M u w ∧ rows L u s * width M u w ≤ 6*M ∧
    rows L u s * width M u w ≤ s*w := by sorry

/-- Four Hecke transforms all use capacity M and external scale D = s + w.
The separate Rect and E calls have the smaller boundary and child capacities.
Inverse is true precisely at the decoder and final change of basis. -/
structure Change where
  cap : ℕ
  alphabet : ℕ
  limit : ℕ
  inverse : Bool
  deriving DecidableEq

def changes (L M u s w : ℕ) : List Change :=
  [⟨M,u,w,false⟩,
   ⟨M,2 * delta L u,width M u w,true⟩,
   ⟨M,rows L u s,width M u w,false⟩,
   ⟨M,s,w,true⟩]

/-- Three available width-v Fourier invocations of Rect, before charging E. -/
def fourier (L M u w : ℕ) : List (ℕ × ℕ) :=
  List.replicate 3 (boundary L M u w,width M u w)

theorem fourier_budget (h : Input L M u s w) :
    (fourier L M u w).length = 3 ∧
    (∀ c ∈ fourier L M u w, 1 ≤ c.2 ∧ c.2 ≤ w ∧ c.2 ≤ c.1 ∧ c.1 ≤ M) ∧
    L^5 * ((fourier L M u w).map Prod.fst).sum ≤ 36*M := by sorry

theorem changes_budget (h : Input L M u s w) :
    (changes L M u s w).length = 4 ∧
    ((changes L M u s w).map Change.cap).sum ≤ 4*M ∧
    ∀ c ∈ changes L M u s w, 1 ≤ c.cap ∧ c.cap ≤ M ∧
      1 ≤ c.alphabet ∧ c.alphabet ≤ s ∧ 1 ≤ c.limit ∧ c.limit ≤ w := by sorry

end FourierSchur.RowRecursionPrice

end

-- Design Walk Net
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Comparing word displacement with generator energies -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignWalk
open Finset
open scoped InnerProductSpace

variable {G E I : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (ρ : G →* (E ≃ₗᵢ[ℂ] E)) (S : I → G) {K : ℕ}

def Net (K : ℕ) : Prop :=
  ∀ g : G, ∃ w : List I, w.length ≤ K ∧ ∀ x : E,
    ‖ρ g x - ρ (w.map S).prod x‖ ≤ ‖x‖/4

def EvenNet (K : ℕ) : Prop :=
  Net ρ (fun p : I × I => S p.1 * S p.2) K

def InverseClosed : Prop :=
  ∀ i, ∃ j, S j = (S i)⁻¹

theorem telescope (x : E) {d : ℝ} (hd : ∀ i, ‖ρ (S i) x - x‖ ≤ d) (w : List I) :
    ‖ρ (w.map S).prod x - x‖ ≤ (w.length:ℝ) * d := by sorry

variable [CompleteSpace E]

instance fixed_complete : CompleteSpace (fixed ρ) := by
  apply completeSpace_coe_iff_isComplete.mpr
  apply IsClosed.isComplete
  change IsClosed {x : E | ∀ g, ρ g x = x}
  rw [Set.setOf_forall]
  exact isClosed_iInter fun g => isClosed_eq (ρ g).continuous continuous_id

theorem compare_displacement (h : Net ρ S K) (x : E) {d : ℝ} (hd : 0 ≤ d)
    (hS : ∀ i, ‖ρ (S i) x - x‖ ≤ d) :
    ‖x - (fixed ρ).starProjection x‖ ≤ 2*(K:ℝ)*d := by sorry

variable [Fintype I]

omit [CompleteSpace E] in
theorem radius (x y : E) (i : I) :
    ‖ρ (S i) x - y‖ ≤ Real.sqrt (∑ j, ‖ρ (S j) x - y‖^2) := by sorry

theorem compare (h : Net ρ S K) (x : E) :
    ‖x - (fixed ρ).starProjection x‖^2 ≤ (4*(K:ℝ)^2) * ∑ i, ‖ρ (S i) x - x‖^2 := by sorry

omit [CompleteSpace E] in
theorem pair_bound (hinv : InverseClosed S) (x y : E) (p : I × I) :
    ‖ρ (S p.1 * S p.2) x - x‖ ≤ 2 * Real.sqrt (∑ j, ‖ρ (S j) x - y‖^2) := by sorry

theorem compare_even (h : EvenNet ρ S K) (hinv : InverseClosed S) (x y : E) :
    ‖x - (fixed ρ).starProjection x‖^2 ≤ (16*(K:ℝ)^2) * ∑ i, ‖ρ (S i) x - y‖^2 := by sorry

end FourierSchur.DesignWalk

end
end

-- Design Slice Norm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Orthogonal projection and energy on external-register slices -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.DesignInterval
open scoped Classical InnerProductSpace

variable {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η]
  (e : ι ≃ κ × η)

theorem norm_sq (x : EuclideanSpace ℂ ι) :
    ‖x‖^2 = ∑ r, ‖slice e r x‖^2 := by sorry

theorem inner_sum (x y : EuclideanSpace ℂ ι) :
    ⟪x,y⟫_ℂ = ∑ r, ⟪slice e r x,slice e r y⟫_ℂ := by sorry

def isolate (r : η) (y : EuclideanSpace ℂ κ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => if (e i).2 = r then y (e i).1 else 0

omit [Fintype ι] [Fintype κ] [Fintype η] in
theorem slice_isolate (r s : η) (y : EuclideanSpace ℂ κ) :
    slice e s (isolate e r y) = if s = r then y else 0 := by sorry

variable (K : Submodule ℂ (EuclideanSpace ℂ κ))

theorem orthogonal_iff (x : EuclideanSpace ℂ ι) :
    x ∈ (slices e K)ᗮ ↔ ∀ r, slice e r x ∈ Kᗮ := by sorry

theorem slice_projection (x : EuclideanSpace ℂ ι) (r : η) :
    slice e r ((slices e K).starProjection x) = K.starProjection (slice e r x) := by sorry

theorem distance (x : EuclideanSpace ℂ ι) :
    ‖x - (slices e K).starProjection x‖^2 =
      ∑ r, ‖slice e r x - K.starProjection (slice e r x)‖^2 := by sorry

end FourierSchur.DesignInterval

end
end

-- Design Gap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. A cubic loss from local interval estimates to the full chain -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.DesignGap
open scoped InnerProductSpace
open Finset

abbrev Family (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  ℕ → ℕ → E →L[ℂ] E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {n ℓ : ℕ} {P : Family E}

def Projections (P : Family E) (n : ℕ) : Prop :=
  ∀ i j, i+2 ≤ j → j ≤ n → Projection (P i j)

/-- Fixed vectors on a larger interval are fixed on the smaller one. -/
def Nested (P : Family E) (n : ℕ) : Prop :=
  ∀ i a j b, i ≤ a → a+2 ≤ j → j ≤ b → b ≤ n → ∀ x, P a j (P i b x) = P i b x

def Angle (P : Family E) (n ℓ : ℕ) : Prop :=
  ∀ i a j b, i < a → a < j → j < b → b ≤ n → ℓ ≤ j-a →
    Separated (P i j) (P a b) (P i b)

def Product (P : Family E) (n ℓ : ℕ) : Prop :=
  ∀ i a j b, i < a → a < j → j < b → b ≤ n → ℓ ≤ j-a →
    ∀ x, ‖P i j (P a b x) - P i b x‖ ≤ 1/4 * ‖x‖

theorem Product.angle (hp : Product P n ℓ) (hP : Projections P n) : Angle P n ℓ := by sorry

theorem angle_of_fifteen
    (h : ∀ i a j b, i < a → a < j → j < b → b ≤ n → ℓ ≤ j-a →
      ∀ u v, P i j u = u → P a b v = v → P i b u = 0 →
      ‖⟪u,v⟫_ℂ‖ ≤ (‖u‖^2+‖v‖^2)/15) : Angle P n ℓ := by sorry

theorem interval (hℓ : 1 ≤ ℓ) (hp : Projections P n) (hnest : Nested P n)
    (ha : ∀ i a j b, i+ℓ ≤ a → a+ℓ = j → j+ℓ ≤ b → b ≤ n →
      Separated (P i j) (P a b) (P i b)) (x : E) {D : ℝ} (hD : 0 ≤ D)
    (hs : ∀ i j, i+2 ≤ j → j ≤ n → j-i ≤ 4*ℓ → ‖x - P i j x‖^2 ≤ D)
    {i b : ℕ} (hib : i+2 ≤ b) (hb : b ≤ n) :
    ‖x - P i b x‖^2 ≤ ((b-i:ℕ):ℝ)^3 * D := by sorry

theorem bound (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ) (hp : Projections P n) (hnest : Nested P n)
    (ha : Angle P n ℓ) (x : E) {D : ℝ} (hD : 0 ≤ D)
    (hs : ∀ i j, i+2 ≤ j → j ≤ n → j-i ≤ 4*ℓ → ‖x - P i j x‖^2 ≤ D) :
    ‖x - P 0 n x‖^2 ≤ (n:ℝ)^3*D := by sorry

/- Each edge is indexed by its left endpoint. -/
def Local (P : Family E) (n ℓ : ℕ) (C : ℝ) (energy : ℕ → E → ℝ) : Prop :=
  ∀ i j, i+2 ≤ j → j ≤ n → j-i ≤ 4*ℓ → ∀ x,
    ‖x - P i j x‖^2 ≤ C * ∑ k ∈ Ico i (j-1), energy k x

theorem full (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ) (hp : Projections P n) (hnest : Nested P n)
    (ha : Angle P n ℓ) {C : ℝ} (hC : 0 ≤ C) {energy : ℕ → E → ℝ}
    (he : ∀ k, k < n-1 → ∀ x, 0 ≤ energy k x) (hs : Local P n ℓ C energy) (x : E) :
    ‖x - P 0 n x‖^2 ≤ (n:ℝ)^3 * C * ∑ k ∈ range (n-1), energy k x := by sorry

end FourierSchur.DesignGap

end
end

-- Design Overlap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Almost orthogonality from the middle register -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignOverlap
open Finset
open scoped InnerProductSpace Classical

variable {I : Type} [Fintype I] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Small (g : I → I → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ g i j
  symm : ∀ i j, g i j = g j i
  rows : ∀ i, ∑ j, g i j ≤ 1/16

omit [InnerProductSpace ℂ E] in
theorem Small.energy {g : I → I → ℝ} (h : Small g) (u : I → E) :
    ∑ i, ∑ j, g i j * ‖u i‖^2 ≤ (∑ i, ‖u i‖^2) / 16 := by sorry

omit [InnerProductSpace ℂ E] in
theorem Small.cross {g : I → I → ℝ} (h : Small g) (u v : I → E) :
    ∑ i, ∑ j, g i j * ‖u i‖ * ‖v j‖ ≤
      ((∑ i, ‖u i‖^2)+(∑ j, ‖v j‖^2))/32 := by sorry

def Off (g : I → I → ℝ) (u v : I → E) :=
  ∀ i j, i ≠ j → ‖⟪u i,v j⟫_ℂ‖ ≤ g i j * ‖u i‖ * ‖v j‖

variable {g : I → I → ℝ} {u v : I → E}

theorem Small.diagonal (h : Small g) (ho : Off g u v) :
    ‖⟪∑ i, u i, ∑ j, v j⟫_ℂ - ∑ i, ⟪u i,v i⟫_ℂ‖ ≤
        ((∑ i, ‖u i‖^2)+(∑ j, ‖v j‖^2))/32 := by sorry

theorem Small.lower (h : Small g) (ho : Off g u u) :
    15 * (∑ i, ‖u i‖^2) ≤ 16 * ‖∑ i, u i‖^2 := by sorry

/-- Subtract a vector in the intersection of the two fixed spaces.  Its
diagonal entry cancels exactly, leaving only off-diagonal Gram terms. -/
theorem angle (h : Small g) (hu : Off g u u) (hv : Off g v v) (huv : Off g u v)
    (z : I → E) (hz : ∀ i, ‖z i‖ ≤ ‖v i‖) (huz : Off g u z)
    (hd : ∀ i, ⟪u i,z i⟫_ℂ = ⟪u i,v i⟫_ℂ)
    (hp : ⟪∑ i, u i, ∑ i, z i⟫_ℂ = 0) :
    ‖⟪∑ i, u i, ∑ i, v i⟫_ℂ‖ ≤ (‖∑ i, u i‖^2 + ‖∑ i, v i‖^2)/15 := by sorry

end FourierSchur.DesignOverlap

end
end

-- Design Walk Words
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Independent uniformly chosen generator locations and types -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignWalk
open Finset
open scoped InnerProductSpace

variable {G E I : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (ρ : G →* (E ≃ₗᵢ[ℂ] E)) (S : I → G)

def walk {n : ℕ} (w : Fin n → I) := (List.ofFn (fun j => S (w j))).prod

theorem walk_cons {n : ℕ} (i : I) (w : Fin n → I) :
    walk S (Fin.cons i w) = S i * walk S w := by sorry

variable [Fintype I]

theorem step_perp {x : E} (hx : x ∈ (fixed ρ)ᗮ) : step ρ S x ∈ (fixed ρ)ᗮ := by sorry

theorem pow_perp {x : E} (hx : x ∈ (fixed ρ)ᗮ) (n : ℕ) :
    (step ρ S ^ n) x ∈ (fixed ρ)ᗮ := by sorry

variable [Nonempty I]

theorem step_fixed {x : E} (hx : x ∈ fixed ρ) : step ρ S x = x := by sorry

theorem pow_fixed {x : E} (hx : x ∈ fixed ρ) (n : ℕ) : (step ρ S ^ n) x = x := by sorry

theorem sum_walk (x : E) (n : ℕ) :
    ∑ w : Fin n → I, ρ (walk S w) x =
      (Fintype.card I:ℂ)^n • (step ρ S ^ n) x := by sorry

theorem average (x : E) (n : ℕ) :
    (Fintype.card (Fin n → I):ℂ)⁻¹ • (∑ w : Fin n → I, ρ (walk S w) x) =
      (step ρ S ^ n) x := by sorry

end FourierSchur.DesignWalk

end
end

-- Duhamel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Strong differentiation on the invariant domain in Lemma G.4

The normed space E is the invariant domain with the ambient norm. In
particular neither completeness of E nor boundedness of X i is used.
The list order in this file is execution order, so a new head is the
rightmost factor of the product.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Duhamel

open FourierSchur.Pulse Filter Topology
open scoped Real

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
abbrev End (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := Module.End ℂ E

def mon (X : ι → End E) (w : List ι) : End E := (w.map X).prod

/-- The differential form of smoothness on the common domain.
For every product C of generators, the orbit α ↦ Pᵢ(α)v is differentiable
in the seminorm ‖C ·‖. Only one amplitude at a time is differentiated. -/
structure Flow (X : ι → End E) where
  P : ι → ℝ → End E
  norm : ∀ i t v, ‖P i t v‖ = ‖v‖
  zero : ∀ i, P i 0 = 1
  inv : ∀ i t, P i t * P i (-t) = 1
  smooth : ∀ w i v t, HasDerivAt (fun a => mon X w (P i a v)) (mon X w (X i (P i t v))) t
  intertwine : ∀ i t v, X i (P i t v) = P i t (X i v)

def nest {R : Type*} [Ring R] (X : ι → R) : List ι → ι → R
  | [], j => X j
  | i :: w, j => bracket (X i) (nest X w j)

variable {X : ι → End E} (F : Flow X)

theorem derivative (i : ι) (v : E) (t : ℝ) :
    HasDerivAt (fun a => F.P i a v) (X i (F.P i t v)) t := by sorry

theorem nest_deriv_general (w : List ι) (j : ι) (p q : List ι) (i : ι) (v : E) (t : ℝ) :
    HasDerivAt (fun a => mon X p (nest X w j (mon X q (F.P i a v))))
      (mon X p (nest X w j (mon X q (X i (F.P i t v))))) t := by sorry

theorem nest_deriv (w : List ι) (j i : ι) (v : E) (t : ℝ) :
    HasDerivAt (fun a => nest X w j (F.P i a v)) (nest X w j (X i (F.P i t v))) t := by sorry

/-- Strong continuity against a moving vector uses only the uniform norm bound. -/
theorem moving_limit {α : Type*} {l : Filter α} (A : α → End E) (B : End E)
    (hA : ∀ a v, ‖A a v‖ = ‖v‖) (hB : ∀ v, Tendsto (fun a => A a v) l (𝓝 (B v)))
    {f : α → E} {v : E} (hf : Tendsto f l (𝓝 v)) :
    Tendsto (fun a => A a (f a)) l (𝓝 (B v)) := by sorry

theorem real_smul (A : End E) (c : ℝ) (v : E) : A (c • v) = c • A v := by sorry

theorem moving_deriv (A : ℝ → End E) (D : End E) (t : ℝ)
    (hA : ∀ a v, ‖A a v‖ = ‖v‖)
    (hd : ∀ v, HasDerivAt (fun a => A a v) (D v) t)
    {f : ℝ → E} {v : E} (hf : HasDerivAt f v t) :
    HasDerivAt (fun a => A a (f a)) (D (f t) + A t v) t := by sorry

def evolve : Word ι → ℝ → End E
  | [], _ => 1
  | (i,b)::w, t => evolve w t * F.P i (b*t)

def pull : Word ι → ℝ → End E
  | [], _ => 1
  | (i,b)::w, t => F.P i (-(b*t)) * pull w t

def conjugate (w : Word ι) (t : ℝ) (B : End E) : End E := evolve F w t * B * pull F w t

def logarithm : Word ι → ℝ → End E
  | [], _ => 0
  | (i,b)::w, t => logarithm w t + b • conjugate F w t (X i)

theorem evolve_norm (w : Word ι) (t : ℝ) (v : E) : ‖evolve F w t v‖ = ‖v‖ := by sorry

theorem pull_norm (w : Word ι) (t : ℝ) (v : E) : ‖pull F w t v‖ = ‖v‖ := by sorry

theorem evolve_zero (w : Word ι) : evolve F w 0 = 1 := by sorry

theorem pull_zero (w : Word ι) : pull F w 0 = 1 := by sorry

theorem evolve_pull (w : Word ι) (t : ℝ) : evolve F w t * pull F w t = 1 := by sorry

theorem pull_evolve (w : Word ι) (t : ℝ) : pull F w t * evolve F w t = 1 := by sorry

theorem conjugate_zero (i : ι) (w : Word ι) (t : ℝ) (B : End E) :
    conjugate F ((i,0)::w) t B = conjugate F w t B := by sorry

theorem scaled_orbit (i : ι) (b t : ℝ) (v : E) :
    HasDerivAt (fun u => F.P i (b*u) v) (b • (X i (F.P i (b*t) v))) t := by sorry

/-- Strong derivative of the inverse-relative orbit. The ideal curve need
only have a derivative at the specified parameter. -/
theorem relative (w : Word ι) {y : ℝ → E} {z : E} {t : ℝ} (hy : HasDerivAt y z t) :
    HasDerivAt (fun u => pull F w u (y u)) (pull F w t (z - logarithm F w t (y t))) t := by sorry

/-- Duhamel differentiation of a nested bracket under a single pulse. -/
theorem pulse_deriv (i j : ι) (p : List ι) (v : E) (t : ℝ) :
    HasDerivAt (fun a => F.P i a (nest X p j (F.P i (-a) v)))
      (F.P i t (nest X (i::p) j (F.P i (-t) v))) t := by sorry

theorem conjugate_deriv (i j : ι) (p : List ι) (w : Word ι) (v : E) (u b : ℝ) :
    HasDerivAt (fun a => conjugate F ((i,a)::w) u (nest X p j) v)
      (u • conjugate F ((i,b)::w) u (nest X (i::p) j) v) b := by sorry

end FourierSchur.Duhamel

end
end

-- Free Words Local
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Appendix G. From local discrepancies to the two endpoint errors

The estimate uses only the nontrivial part of the grid. Retaining the
paper's full J in the stability bound would lose too many powers of z.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

open Pulse

variable {R : Type*} [NormedRing R] {L J : ℕ} {w z xh K C : ℝ}

theorem ordered_truncate (S : ℕ → R) (m : ℕ) (hm : m ≤ J)
    (hS : ∀ i, m ≤ i → i < J → S i = 1) : ordered S J = ordered S m := by sorry

variable [NormOneClass R]

theorem ordered_exp_bound (S : ℕ → R) (n : ℕ) (a : ℝ)
    (hS : ∀ i < n, ‖S i‖ ≤ 1+a) :
    ‖ordered S n‖ ≤ Real.exp (n * a) := by sorry

def localError (L : ℕ) (K C z : ℝ) : ℝ := 4 * Real.exp (4*K) * C * z^L

theorem active_endpoint (S E : ℕ → R) (m : ℕ) (hL : 4 ≤ L) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hw : 0 < w) (hwz : w ≤ z) (hz : z ≤ 1) (hx : w^4 ≤ xh)
    (hm : (m : ℝ)*xh ≤ 4) (hE : E m = 1)
    (hS : ∀ i < m, ‖S i‖ ≤ 1+K*xh)
    (hd : ∀ i < m, ‖E i - S i * E (i+1)‖ ≤ C*w^(2*L)) :
    ‖E 0 - ordered S m‖ ≤ localError L K C z := by sorry

/-- The finite input to the grid-product estimate. Index zero is the
final point; S i is the pulse seed one step earlier than E i. -/
structure Local (J : ℕ) (xh K ε : ℝ) (S E : ℕ → R) : Prop where
  seed : ∀ i < J, ‖S i‖ ≤ 1+K*xh
  translation : ∀ i < J, ‖E i - S i * E (i+1)‖ ≤ ε
  outside : ∀ i : ℕ, 2 ≤ (i : ℝ)*xh → E i = 1
  trivial : ∀ i < J, 2 ≤ (i : ℝ)*xh → S i = 1

/-- The actual (possibly much longer) loop can stop after ⌈2/xh⌉ steps. -/
theorem grid_endpoint (S E : ℕ → R) (hL : 4 ≤ L) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hw : 0 < w) (hwz : w ≤ z) (hz : z ≤ 1) (hx : w^4 ≤ xh) (hx' : xh ≤ 2)
    (hJ : 2 ≤ (J : ℝ) * xh) (h : Local J xh K (C*w^(2*L)) S E) :
    ‖E 0 - ordered S J‖ ≤ localError L K C z := by sorry

/-- Time step used by lines 3 and 7. -/
def spacing (k : ℕ) (ν w : ℝ) : ℝ := w^k * (1/(1+ν)+w)

theorem spacing_bounds {k : ℕ} {ν : ℝ} (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hw : 0 < w) (hw' : w ≤ 1) :
    w^4 ≤ spacing k ν w ∧ spacing k ν w ≤ 2 := by sorry

theorem sample_endpoint {k j : ℕ} {ν : ℝ} (S E : ℕ → R)
    (hL : 4 ≤ L) (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hj : 0 < j) (hj' : j < 2*L) (hK : 0 ≤ K) (hC : 0 ≤ C) (hz : 0 < z) (hz' : z ≤ 1)
    (h : Local (steps L k z) (spacing k ν (scale L j z)) K
      (C*(scale L j z)^(2*L)) S E) :
    ‖E 0 - ordered S (steps L k z)‖ ≤ localError L K C z := by sorry

end FourierSchur.FreeWords

end
end

-- Free Words Perturbation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Appendix G. Stability under perturbing every signed node

The factors need not commute. A perturbation δ ≤ 1/6 at a node whose
value and inverse have norm at most 3 costs at most 18δ after inversion.
The bound below keeps the total factor exponential in L and uniform in
all frequencies and grid spacings.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

open Pulse

variable {R : Type*} [NormedRing R] {δ : ℝ}

theorem inverse_error (q qi g gi : R) (hqi : qi*q = 1) (hgi : g*gi = 1)
    (hi : ‖qi‖ ≤ 3) (he : ‖g-q‖ ≤ δ) (hδ : δ ≤ 1/6) :
    ‖gi‖ ≤ 6 ∧ ‖gi-qi‖ ≤ 18*δ := by sorry

theorem signed_error (q qi g gi : R) (hqi : qi*q = 1) (hgi : g*gi = 1)
    (hq : ‖q‖ ≤ 3) (hi : ‖qi‖ ≤ 3) (he : ‖g-q‖ ≤ δ) (hδ : δ ≤ 1/6) (j : ℕ) :
    let S := if (j+1)%2 = 0 then gi else g
    let T := if (j+1)%2 = 0 then qi else q
    ‖S‖ ≤ 6 ∧ ‖T‖ ≤ 6 ∧ ‖S-T‖ ≤ 18*δ := by sorry

variable [NormOneClass R]

theorem ordered_norm_le (f : ℕ → R) (n : ℕ) (hf : ∀ i < n, ‖f i‖ ≤ 6) :
    ‖ordered f n‖ ≤ 6^n := by sorry

theorem ordered_error (f g : ℕ → R) (n : ℕ) (hδ : 0 ≤ δ)
    (h : ∀ i < n, ‖f i‖ ≤ 6 ∧ ‖g i‖ ≤ 6 ∧ ‖f i-g i‖ ≤ δ) :
    ‖ordered f n - ordered g n‖ ≤ n * 6^n * δ := by sorry

theorem signed_ordered_error (q qi g gi : ℕ → R) (n : ℕ)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1/6)
    (h : ∀ i < n, qi i * q i = 1 ∧ g i * gi i = 1 ∧
      ‖q i‖ ≤ 3 ∧ ‖qi i‖ ≤ 3 ∧ ‖g i - q i‖ ≤ δ) :
    ‖ordered (fun i => if (i+1)%2 = 0 then gi i else g i) n -
      ordered (fun i => if (i+1)%2 = 0 then qi i else q i) n‖ ≤
      n * 6^n * (18*δ) := by sorry

end FourierSchur.FreeWords

end
end

-- Free Words Translation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Appendix G. Matched translation in the nilpotent difference equation

Set y=hDₓ and χ(y)=y/(exp(y)−1). We construct χ as the formal inverse of
the shifted exponential series. Evaluation at y is a finite sum when
yᴺ=0. This proves the translation identity for (G.3) after applying Dₓ
to the primitive. No analytic invertibility is used.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

open PowerSeries Finset

variable {R : Type*} [Ring R] [Algebra ℂ R] {N : ℕ}

/-- Finite functional calculus on nilpotent arguments, with central scalars. -/
def atNil (N : ℕ) (y : R) (p : PowerSeries ℂ) : R :=
  ∑ i ∈ range N, coeff i p • y^i

theorem atNil_one (y : R) (hn : 0 < N) : atNil N y 1 = 1 := by sorry

theorem atNil_mul (y : R) (hy : y^N = 0) (p q : PowerSeries ℂ) :
    atNil N y (p*q) = atNil N y p * atNil N y q := by sorry

def expTail : PowerSeries ℂ := PowerSeries.mk fun i => ((i+1).factorial : ℂ)⁻¹

def chi : PowerSeries ℂ := invOfUnit expTail 1

theorem expTail_one : constantCoeff expTail = 1 := by sorry

theorem expTail_chi : expTail * chi = 1 := by sorry

def translation (N : ℕ) (y : R) : R :=
  ∑ i ∈ range (N+1), (i.factorial : ℂ)⁻¹ • y^i

theorem translation_sub (y : R) : translation N y - 1 = atNil N y expTail * y := by sorry

theorem nilpotent_chi (y : R) (hn : 0 < N) (hy : y^N = 0) :
    atNil N y expTail * atNil N y chi = 1 := by sorry

/-- In (G.3), take y=hDₓ, v=E and b=xhAE. The differential relation
y v=χ(y)b implies the matching translation through all retained powers. -/
theorem matched_translation {V : Type*} [AddCommGroup V] [Module ℂ V]
    (y : Module.End ℂ V) (hn : 0 < N) (hy : y^N = 0)
    (v b : V) (h : y v = (atNil N y chi) b) :
    (translation N y) v - v = b := by sorry

end FourierSchur.FreeWords

end
end

-- Free Words Grading
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Appendix G. Identifying the norm with the sum over words

The algebra map `grade` places a monomial of length n in coefficient n.
Consequently the weighted series seminorm agrees exactly with the paper's
sum over words of length at most L. The product of two polynomials can be
truncated either before or after multiplication without changing this sum.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

open Finset PowerSeries

variable {ι : Type*} {L : ℕ} {ρ : ℝ}

/-- Each word carries a central indeterminate to the power of its length. -/
def mark : FreeMonoid ι →* Series ι where
  toFun w := monomial w.length (MonoidAlgebra.single w 1)
  map_one' := by
    apply PowerSeries.ext
    intro n
    rw [coeff_monomial, FreeMonoid.length_one, ← MonoidAlgebra.one_def, coeff_one]
  map_mul' := by
    intro v w
    rw [monomial_mul_monomial, FreeMonoid.length_mul, MonoidAlgebra.single_mul_single, one_mul]

def grade : Poly ι →ₐ[ℂ] Series ι := MonoidAlgebra.lift ℂ _ _ mark

theorem grade_single (w : FreeMonoid ι) (z : ℂ) :
    grade (MonoidAlgebra.single w z) = monomial w.length (MonoidAlgebra.single w z) := by sorry

theorem coeff_grade (f : Poly ι) (n : ℕ) (w : FreeMonoid ι) :
    (coeff n (grade f)).coeff w = if n = w.length then f.coeff w else 0 := by sorry

/-- Truncation on the free associative algebra, with no new letters. -/
def truncate (L : ℕ) (f : Poly ι) : Poly ι :=
  MonoidAlgebra.ofCoeff (f.coeff.filter fun w => w.length ≤ L)

@[simp]
theorem coeff_truncate (f : Poly ι) (w : FreeMonoid ι) :
    (truncate L f).coeff w = if w.length ≤ L then f.coeff w else 0 := by sorry

theorem grade_truncate (f : Poly ι) (n : ℕ) :
    coeff n (grade (truncate L f)) = if n ≤ L then coeff n (grade f) else 0 := by sorry

theorem truncate_eq {f g : Poly ι} :
    truncate L f = truncate L g ↔ ∀ n ≤ L, coeff n (grade f) = coeff n (grade g) := by sorry

@[simp]
theorem truncate_truncate (f : Poly ι) : truncate L (truncate L f) = truncate L f := by sorry

theorem truncate_mul (f g : Poly ι) :
    truncate L (truncate L f * truncate L g) = truncate L (f*g) := by sorry

/-- Exactly the sum in the first display of §G.1. -/
def wordNorm (L : ℕ) (ρ : ℝ) (f : Poly ι) : ℝ :=
  ∑ w ∈ f.coeff.support with w.length ≤ L, ‖f.coeff w‖ * ρ^w.length

theorem mass_grade (f : Poly ι) (n : ℕ) :
    mass (coeff n (grade f)) = ∑ w ∈ f.coeff.support, if n = w.length then ‖f.coeff w‖ else 0 := by sorry

theorem weight_grade (f : Poly ι) : weight L ρ (grade f) = wordNorm L ρ f := by sorry

@[simp]
theorem wordNorm_truncate (f : Poly ι) : wordNorm L ρ (truncate L f) = wordNorm L ρ f := by sorry

theorem wordNorm_mul (hρ : 0 ≤ ρ) (f g : Poly ι) :
    wordNorm L ρ (truncate L (f * g)) ≤ wordNorm L ρ f * wordNorm L ρ g := by sorry

end FourierSchur.FreeWords

end
end

-- Free Words Jet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Appendix G. The normed quotient and logarithmic derivatives

Series agree if all their coefficients through degree L agree. This ring
congruence gives a quotient where the weighted mass is a genuine norm for
every positive radius. The quotient supports the analytic error estimates
in `Pulse` directly. In particular, the action of a radial derivative on
words of length ≤ L costs at most L in that norm.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

open Finset PowerSeries

variable {ι : Type*} {L : ℕ} {ρ : ℝ}

def truncCon (ι : Type*) (L : ℕ) : RingCon (Series ι) where
  r u v := ∀ i ≤ L, coeff i u = coeff i v
  iseqv := {
    refl := fun _ _ _ => rfl
    symm := fun h i hi => (h i hi).symm
    trans := fun h g i hi => (h i hi).trans (g i hi) }
  add' := by
    intro u v x y h g i hi
    rw [map_add, map_add, h i hi, g i hi]
  mul' := by
    intro u v x y h g i hi
    rw [coeff_mul, coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    have he := mem_antidiagonal.mp hp
    rw [h p.1 (by omega), g p.2 (by omega)]

abbrev Jet (ι : Type*) (L : ℕ) := (truncCon ι L).Quotient

/-- Drop terms above L. Multiplication in the quotient is truncated convolution. -/
def cut (L : ℕ) : Series ι →ₐ[ℂ] Jet ι L := RingCon.mkₐ ℂ (truncCon ι L)

theorem cut_surjective (L : ℕ) : Function.Surjective (cut (ι := ι) L) := by sorry

theorem cut_eq {u v : Series ι} :
    cut L u = cut L v ↔ ∀ i ≤ L, coeff i u = coeff i v := by sorry

def jetMass (ρ : ℝ) : Jet ι L → ℝ :=
  Quotient.lift (s := (truncCon ι L).toSetoid) (weight L ρ) (by
    intro u v h
    refine sum_congr rfl fun i hi => ?_
    have he : coeff i u = coeff i v := h i (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [he])

@[simp]
theorem jetMass_cut (u : Series ι) :
    jetMass ρ (cut L u) = weight L ρ u := by sorry

theorem weight_eq_zero (hρ : 0 < ρ) (u : Series ι) :
    weight L ρ u = 0 ↔ cut L u = 0 := by sorry

def jetNorm (ι : Type*) (L : ℕ) (hρ : 0 < ρ) : RingNorm (Jet ι L) where
  toFun := jetMass ρ
  map_zero' := weight_zero (ι := ι) (L := L) (ρ := ρ)
  add_le' := by
    intro a b
    obtain ⟨u, rfl⟩ := cut_surjective L a
    obtain ⟨v, rfl⟩ := cut_surjective L b
    exact weight_add hρ.le u v
  mul_le' := by
    intro a b
    obtain ⟨u, rfl⟩ := cut_surjective L a
    obtain ⟨v, rfl⟩ := cut_surjective L b
    exact weight_mul hρ.le u v
  neg' := by
    intro a
    obtain ⟨u, rfl⟩ := cut_surjective L a
    exact weight_neg u
  eq_zero_of_map_eq_zero' := by
    intro a
    obtain ⟨u, rfl⟩ := cut_surjective L a
    exact (weight_eq_zero (L := L) hρ u).mp

abbrev jetNormedRing (ι : Type*) (L : ℕ) (hρ : 0 < ρ) : NormedRing (Jet ι L) :=
  (jetNorm ι L hρ).toNormedRing

abbrev jetNormedAlgebra (ι : Type*) (L : ℕ) (hρ : 0 < ρ) :
    letI := jetNormedRing ι L hρ
    NormedAlgebra ℂ (Jet ι L) := by
  letI := jetNormedRing ι L hρ
  refine ⟨fun z a => ?_⟩
  obtain ⟨u, rfl⟩ := cut_surjective L a
  exact (weight_smul (L := L) (ρ := ρ) z u).le

/-- The radial derivative s d/ds, retaining the original degree. -/
def degree : Series ι →+ Series ι where
  toFun u := PowerSeries.mk fun i => i • coeff i u
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp [smul_add]

@[simp]
theorem coeff_degree (u : Series ι) (i : ℕ) :
    coeff i (degree u) = i • coeff i u := by sorry

theorem weight_degree (hρ : 0 ≤ ρ) (u : Series ι) :
    weight L ρ (degree u) ≤ L * weight L ρ u := by sorry

def jetDegree : Jet ι L →+ Jet ι L where
  toFun := Quotient.lift (s := (truncCon ι L).toSetoid) (fun u => cut L (degree u)) (by
    intro u v h
    rw [cut_eq]
    intro i hi
    rw [coeff_degree, coeff_degree, h i hi])
  map_zero' := by
    change cut L (degree (0 : Series ι)) = 0
    rw [map_zero, map_zero]
  map_add' := by
    intro a b
    obtain ⟨u, rfl⟩ := cut_surjective L a
    obtain ⟨v, rfl⟩ := cut_surjective L b
    change cut L (degree (u+v)) = cut L (degree u) + cut L (degree v)
    rw [map_add, map_add]

@[simp]
theorem jetDegree_cut (u : Series ι) :
    jetDegree (cut L u) = cut L (degree u) := by sorry

/-- The formal logarithmic derivative estimate of §G.3. Only the first L
coefficients of the derivative identities are used. Inverse products may
also be specified only in the truncated algebra. -/
theorem logarithmic_cut (hρ : 0 ≤ ρ) (u v ui vi du dv : Series ι)
    (hu : cut L (ui*u) = 1) (hur : cut L (u*ui) = 1) (hv : cut L (v*vi) = 1)
    (hu' : weight L ρ u ≤ 2) (hui : weight L ρ ui ≤ 2)
    (he : weight L ρ (v-u) ≤ 1/4)
    (hdu : ∀ i ≤ L, coeff i (du*u) = i • coeff i u)
    (hdv : ∀ i ≤ L, coeff i (dv*v) = i • coeff i v) :
    ∑ i ∈ range L, ρ^(i+1) * mass (coeff (i+1) dv - coeff (i+1) du) ≤
      20 * L * weight L ρ (v-u) := by sorry

theorem logarithmic (hρ : 0 ≤ ρ) (u v ui vi du dv : Series ι)
    (hu : ui*u = 1) (hv : v*vi = 1)
    (hu' : weight L ρ u ≤ 2) (hui : weight L ρ ui ≤ 2)
    (he : weight L ρ (v-u) ≤ 1/4)
    (hdu : ∀ i ≤ L, coeff i (du*u) = i • coeff i u)
    (hdv : ∀ i ≤ L, coeff i (dv*v) = i • coeff i v) :
    ∑ i ∈ range L, ρ^(i+1) * mass (coeff (i+1) dv - coeff (i+1) du) ≤
      20 * L * weight L ρ (v-u) := by sorry

end FourierSchur.FreeWords

end
end

-- Free Words Tail
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Appendix G. Extrapolation without an infinite series argument

For the auxiliary central variable w, use a second weighted sum over
coefficients, retaining the norm of the truncated word algebra inside it.
A uniform bound for the coefficient sums of the two endpoints minus one
bounds both directions of their quotient, the signed extrapolation word
and the tail beyond polynomial matching. All bounds hold at every finite
truncation in w, independently of that truncation.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

open Finset PowerSeries Pulse

variable {R : Type*} [NormedRing R] {ρ : ℝ} {N L : ℕ}

/-- Sum of weighted coefficient norms in the auxiliary variable w. -/
def budget (N : ℕ) (ρ : ℝ) (p : PowerSeries R) : ℝ :=
  ∑ i ∈ range (N+1), ρ^i * ‖coeff i p‖

theorem budget_nonneg (hρ : 0 ≤ ρ) (p : PowerSeries R) : 0 ≤ budget N ρ p := by sorry

theorem budget_add (hρ : 0 ≤ ρ) (p q : PowerSeries R) :
    budget N ρ (p+q) ≤ budget N ρ p + budget N ρ q := by sorry

theorem budget_sub (hρ : 0 ≤ ρ) (p q : PowerSeries R) :
    budget N ρ (p-q) ≤ budget N ρ p + budget N ρ q := by sorry

theorem budget_mul (hρ : 0 ≤ ρ) (p q : PowerSeries R) :
    budget N ρ (p*q) ≤ budget N ρ p * budget N ρ q := by sorry

@[simp]
theorem budget_const (a : R) : budget N ρ (C a) = ‖a‖ := by sorry

@[simp]
theorem budget_one [NormOneClass R] : budget N ρ (1 : PowerSeries R) = 1 := by sorry

theorem budget_constantCoeff (hρ : 0 ≤ ρ) (p : PowerSeries R) :
    ‖constantCoeff p‖ ≤ budget N ρ p := by sorry

variable [NormOneClass R]

theorem budget_endpoint (hρ : 0 ≤ ρ) {p : PowerSeries R} (hp : budget N ρ (1-p) ≤ 1/2) :
    budget N ρ p ≤ 3/2 := by sorry

theorem budget_inverse (hρ : 0 ≤ ρ) {p q : PowerSeries R} (hq : p*q = 1)
    (hp : budget N ρ (1-p) ≤ 1/2) : budget N ρ q ≤ 2 := by sorry

theorem budget_ratio (hρ : 0 ≤ ρ) {a b bi : PowerSeries R}
    (hb : b*bi = 1) (ha : budget N ρ (1-a) ≤ 1/2) (hb' : budget N ρ (1-b) ≤ 1/2) :
    budget N ρ (a*bi) ≤ 3 := by sorry

theorem budget_ordered (hρ : 0 ≤ ρ) (f : ℕ → PowerSeries R) (n : ℕ) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ i < n, budget N ρ (f i) ≤ M) :
    budget N ρ (ordered f n) ≤ M^n := by sorry

variable [NormedAlgebra ℂ R]

omit [NormOneClass R] in
theorem budget_dilate (hρ : 0 ≤ ρ) (p : PowerSeries R) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    budget N ρ (dilate c p) ≤ budget N ρ p := by sorry

theorem node_norm (L : ℕ) (t : ℝ) : ‖node L t‖ ≤ 1 := by sorry

theorem budget_extrapolate (hρ : 0 ≤ ρ) (q : PowerSeries R) (u : Rˣ)
    (hq : budget N ρ q ≤ 3) (hi : budget N ρ (invOfUnit q u) ≤ 3) :
    budget N ρ (extrapolate q u L) ≤ 3^(2*L-1) := by sorry

/-- Explicit exponential factor for the exact, signed Q-word. -/
theorem extrapolate_tail (hL : 0 < L) (hρ : 0 < ρ) {z : ℂ} (hz : ‖z‖ ≤ ρ)
    (q : PowerSeries R) (u : Rˣ) (h : constantCoeff q = u)
    (hq : budget N ρ q ≤ 3) (hi : budget N ρ (invOfUnit q u) ≤ 3) :
    ‖(∑ j ∈ range (N+1), z^j • coeff j (extrapolate q u L)) - (u : R)‖ ≤
      (‖z‖ / ρ)^L * (3^(2*L-1)+3) := by sorry

/-- Both hypotheses on Q in `extrapolate_tail` follow directly from
the two endpoint bounds; no bound on the inverse of Q is assumed. -/
theorem ratio_tail (hL : 0 < L) (hρ : 0 < ρ) {z : ℂ} (hz : ‖z‖ ≤ ρ)
    (a b ai bi : PowerSeries R) (ha : a*ai = 1) (hb : b*bi = 1) (hbi : bi*b = 1)
    (h₁ : budget N ρ (1-a) ≤ 1/2) (h₀ : budget N ρ (1-b) ≤ 1/2)
    (u : Rˣ) (h : constantCoeff (a*bi) = u) :
    ‖(∑ j ∈ range (N+1), z^j • coeff j (extrapolate (a*bi) u L)) - (u : R)‖ ≤
      (‖z‖ / ρ)^L * (3^(2*L-1)+3) := by sorry

end FourierSchur.FreeWords

end
end

-- Grid Symbol
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Finite Fourier symbols for Lemma G.3

One summand has a time profile, an integer mode, a power of the grid
parameter and a noncommutative word polynomial. We track sums of costs
of such presentations. Each power may consume two time derivatives.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSymbol

open FreeWords Finset

abbrev Field (ι : Type*) := ℝ → ℝ → ℂ → Poly ι

variable {ι : Type*} {N n n' m j : ℕ} {B C C' D r r' : ℝ} {flat flat' : Prop}
  {f g : Field ι} {a b : ℝ → ℂ}

def phase (m : ℤ) (θ : ℝ) : ℂ := Complex.exp ((m:ℂ) * Complex.I * θ)

def atom (a : ℝ → ℂ) (m : ℤ) (j : ℕ) (u : Poly ι) : Field ι :=
  fun t θ w => (w^j * phase m θ * a t) • u

structure Profile (N : ℕ) (B : ℝ) (flat : Prop) (C : ℝ) (a : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ N a
  zero : flat → ∀ t ≤ -1, a t = 0
  nonneg : 0 ≤ C
  bound : ∀ p ≤ N, ∀ t ≤ 1, ‖iteratedDeriv p a t‖ ≤ C*p.factorial*B^p

theorem Profile.norm (h : Profile N B flat C a) (t : ℝ) (ht : t ≤ 1) :
    ‖a t‖ ≤ C := by sorry

theorem Profile.mono (h : Profile N B flat C a) (hn : n ≤ N)
    (hflat : flat' → flat) : Profile n B flat' C a := by sorry

theorem Profile.smul (h : Profile N B flat C a) (z : ℂ) :
    Profile N B flat (‖z‖*C) (fun t => z * a t) := by sorry

theorem Profile.mul (ha : Profile N B flat C a) (hb : Profile N B flat' D b) (hB : 0 ≤ B) :
    Profile N B (flat ∨ flat') ((N+1:ℝ)*C*D) (a*b) := by sorry

/-- Finite presentation by atoms, summing their costs at radius r. -/
inductive Expansion (N : ℕ) (B r : ℝ) (n : ℕ) (flat : Prop) :
    ℝ → Field ι → Prop where
  | zero : Expansion N B r n flat 0 0
  | one {a : ℝ → ℂ} {m : ℤ} {j : ℕ} {u : Poly ι} {C : ℝ}
      (hu : mass u ≤ 1) (hm : m.natAbs ≤ n) (ha : Profile (N-2*j) B flat C a) :
      Expansion N B r n flat (C*r^j) (atom a m j u)
  | add {C D : ℝ} {f g : Field ι} (hf : Expansion N B r n flat C f)
      (hg : Expansion N B r n flat D g) : Expansion N B r n flat (C+D) (f+g)
  | weaken {C D : ℝ} {f : Field ι} (hf : Expansion N B r n flat C f)
      (h : C ≤ D) : Expansion N B r n flat D f

theorem Expansion.nonneg (hf : Expansion N B r n flat C f) (hr : 0 ≤ r) : 0 ≤ C := by sorry

theorem Expansion.mono (hf : Expansion N B r n flat C f)
    (hn : n ≤ n') (hflat : flat' → flat) (hC : C ≤ C') :
    Expansion N B r n' flat' C' f := by sorry

theorem Expansion.radius (hf : Expansion N B r n flat C f) (hr : 0 ≤ r') (hr' : r' ≤ r) :
    Expansion N B r' n flat C f := by sorry

theorem Expansion.smul (hf : Expansion N B r n flat C f) (z : ℂ) :
    Expansion N B r n flat (‖z‖*C) (z • f) := by sorry

theorem atom_mul (a b : ℝ → ℂ) (m p : ℤ) (j k : ℕ) (u v : Poly ι) :
    atom a m j u * atom b p k v = atom (a*b) (m+p) (j+k) (u*v) := by sorry

theorem Expansion.mul (hf : Expansion N B r n flat C f) (hg : Expansion N B r m flat' D g)
    (hB : 0 ≤ B) (hr : 0 ≤ r) :
    Expansion N B r (n+m) (flat ∨ flat') ((N+1:ℝ)*C*D) (f*g) := by sorry

/-- Seed bound before choosing the auxiliary radius. -/
def Bound (N : ℕ) (B : ℝ) (n : ℕ) (flat : Prop) (C : ℝ) (f : Field ι) : Prop :=
  Expansion N B 1 n flat C f

theorem Bound.zero (N : ℕ) (B : ℝ) (n : ℕ) (flat : Prop) :
    Bound N B n flat 0 (0 : Field ι) := by sorry

theorem Bound.single (a : ℝ → ℂ) (m : ℤ) (j : ℕ) (u : Poly ι)
    (hu : mass u ≤ 1) (hm : m.natAbs ≤ n) (hsm : ContDiff ℝ N a)
    (hz : flat → ∀ t ≤ -1, a t = 0) (hC : 0 ≤ C)
    (h : ∀ p ≤ N, ∀ t ≤ 1, ‖iteratedDeriv p a t‖ ≤ C*p.factorial*B^p) :
    Bound N B n flat C (fun t θ w => (w^j * Complex.exp ((m:ℂ)*Complex.I*θ) * a t) • u) := by sorry

theorem Bound.add (hf : Bound N B n flat C f) (hg : Bound N B n flat D g) :
    Bound N B n flat (C+D) (f+g) := by sorry

theorem Bound.mono (hf : Bound N B n flat C f) (hn : n ≤ n') (hflat : flat' → flat)
    (hC : C ≤ C') : Bound N B n' flat' C' f := by sorry

theorem Bound.smul (hf : Bound N B n flat C f) (z : ℂ) :
    Bound N B n flat (‖z‖*C) (z • f) := by sorry

theorem Bound.mul (hf : Bound N B n flat C f) (hg : Bound N B m flat' D g) (hB : 0 ≤ B) :
    Bound N B (n+m) (flat ∨ flat') ((N+1:ℝ)*C*D) (f*g) := by sorry

theorem Bound.sum {α : Type*} (s : Finset α) (F : α → Field ι) (D : α → ℝ)
    (h : ∀ i ∈ s, Bound N B n flat (D i) (F i)) :
    Bound N B n flat (∑ i ∈ s, D i) (∑ i ∈ s, F i) := by sorry

end FourierSchur.GridSymbol

end
end
