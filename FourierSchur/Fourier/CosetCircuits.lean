import Mathlib.GroupTheory.Perm.DomMulAct
import FourierSchur.Foundations.CircuitModel
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Semiring
import FourierSchur.Foundations.Encodings
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Equiv.Fin.Basic
import FourierSchur.Foundations.PulseOperations
import Mathlib.Algebra.FreeMonoid.UniqueProds
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
set_option Elab.async true

-- Coset Circuits
section

/-! Concrete Hilbert-space encodings and physical gate reductions for Sections 3 and 4. -/
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
namespace FourierSchur.Coset
variable {k : ℕ} {D : Type} [LinearOrder D]

section Blocks

/-- Equal-letter positions are contiguous in the sorted word. -/
theorem contiguous (μ : Sorted k D) {i j l : Fin k} (hij : i ≤ j) (hjl : j ≤ l)
    (he : μ.val i = μ.val l) : μ.val j = μ.val l := by
  exact le_antisymm (μ.property hjl) (he ▸ μ.property hij)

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
      ∏ c ∈ Finset.univ.image μ.val, Nat.factorial (Fintype.card (Block μ c)) := by
  exact (Fintype.card_congr (stabilizeRight μ)).trans (DomMulAct.stabilizer_card' μ.val)

theorem orders_factor (μ : Sorted k D) :
    amp (Stabilizer μ) = ∏ c ∈ Finset.univ.image μ.val, amp (Equiv.Perm (Block μ c)) := by
  unfold amp
  simp only [stabilizer_size, Fintype.card_perm, Nat.cast_prod]
  rw [Real.sqrt_prod _ (fun _ _ => Nat.cast_nonneg _), Complex.ofReal_prod,
    Finset.prod_inv_distrib]

theorem occupied_lengths (μ : Sorted k D) :
    (∑ c ∈ Finset.univ.image μ.val, Fintype.card (Block μ c)) = k := by
  let f := Set.codRestrict μ.val (Finset.univ.image μ.val : Set D) (fun i => by simp)
  have he : ∀ c : ↥(Finset.univ.image μ.val), {i // f i = c} ≃ Block μ c :=
    fun _ => Equiv.subtypeEquiv (Equiv.refl _) (fun _ => Subtype.ext_iff)
  rw [← Finset.sum_attach]
  calc
    _ = ∑ c : ↥(Finset.univ.image μ.val), Fintype.card {i // f i = c} := by
      apply Finset.sum_congr rfl
      intro c _
      exact (Fintype.card_congr (he c)).symm
    _ = k := by simpa using (Fintype.sum_fiberwise f (fun _ => 1 : Fin k → ℕ))

end Blocks

section Hilbert

open WithLp

abbrev State (X : Type) := EuclideanSpace ℂ X

theorem inner_ip {X : Type} [Fintype X] (ψ φ : State X) :
    inner ℂ ψ φ = ip (ofLp ψ) (ofLp φ) := by
  change (∑ x, φ x * conj (ψ x)) = _
  unfold ip
  exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)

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
    symmetric k D ψ x = amp (Orbit (sort x)) * ψ (sort x) := by
  rfl

def uniform (k : ℕ) (D : Type) [LinearOrder D] [Fintype D] :
    State (Sorted k D) →ₗᵢ[ℂ] State (Output k D) :=
  (embedding k D).comp (symmetric k D)

/-- Coherent version of Lemma 4.4. In the image of the symmetric
superposition the permutation register is uniform, independent of μ. -/
theorem uniform_apply (ψ : State (Sorted k D)) (μ : Sorted k D) (g : Perm k) :
    uniform k D ψ (μ, g) = amp (Perm k) * ψ μ := by
  change amp (Stabilizer μ) * symmetric k D ψ (recover μ g).val = _
  rw [symmetric_apply, (recover μ g).property, ← mul_assoc, mul_comm (amp _), ← amp_prod]
  unfold amp
  rw [Fintype.card_congr (route μ)]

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
      if μ = sort x then amp (Orbit μ) * ψ μ else 0 := by
  change (if μ = sort x then symmetric k D ψ x else 0) = _
  by_cases h : μ = sort x
  · rw [if_pos h, if_pos h, h, symmetric_apply]
  · rw [if_neg h, if_neg h]

def routing (k : ℕ) (D : Type) [LinearOrder D] : Packed k D ≃ Output k D :=
  (Equiv.sigmaCongrRight route).trans (Equiv.sigmaEquivProd _ _)

omit [Fintype D] in
theorem routing_apply (μ : Sorted k D) (x : Orbit μ) (h : Stabilizer μ) :
    routing k D ⟨μ,x,h⟩ = (μ, h.val * sorter x.val) := by
  rfl

def permute (k : ℕ) (D : Type) [LinearOrder D] [Fintype D] :
    State (Packed k D) ≃ₗᵢ[ℂ] State (Output k D) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (routing k D)

def orders (k : ℕ) (D : Type) [LinearOrder D] [Fintype D] :
    State (Word k D) →ₗᵢ[ℂ] State (Packed k D) :=
  (permute k D).symm.toLinearIsometry.comp (embedding k D)

/-- Before reversible routing, the state has precisely the amplitudes
of the input word tensored with uniform orders on its equal-letter blocks. -/
theorem orders_apply (ψ : State (Word k D)) (μ : Sorted k D) (x : Orbit μ) (h : Stabilizer μ) :
    orders k D ψ ⟨μ, x, h⟩ = amp (Stabilizer μ) * ψ x.val := by
  change (permute k D).symm (embedding k D ψ) ⟨μ,x,h⟩ = _
  unfold permute
  rw [LinearIsometryEquiv.piLpCongrLeft_symm]
  change amp (Stabilizer μ) * ψ (recover μ (route μ (x,h))).val = _
  rw [recover_route]

theorem orders_amplitudes (ψ : State (Word k D)) (μ : Sorted k D)
    (x : Orbit μ) (h : Stabilizer μ) :
    orders k D ψ ⟨μ, x, h⟩ =
      (∏ c ∈ Finset.univ.image μ.val, amp (Equiv.Perm (Block μ c))) * ψ x.val := by
  rw [orders_apply, orders_factor]

theorem permute_orders : (permute k D).toLinearIsometry.comp (orders k D) = embedding k D := by
  apply LinearIsometry.ext
  intro ψ
  exact (permute k D).apply_symm_apply _

end Hilbert

/-- Least binary key parameter N = 2^r from Lemma 4.1. -/
def keyBits (k : ℕ) (δ : ℝ) : ℕ := Nat.clog 2 ⌈32 * k / δ⌉₊

theorem keyBits_iff (k m : ℕ) (δ : ℝ) : keyBits k δ ≤ m ↔ 32 * k / δ ≤ (2 : ℝ) ^ m := by
  rw [keyBits, Nat.clog_le_iff_le_pow (by decide : 1 < (2 : ℕ)), Nat.ceil_le, Nat.cast_pow,
    Nat.cast_ofNat]

theorem keyBits_size (k : ℕ) (δ : ℝ) : 32 * k / δ ≤ (2 : ℝ) ^ keyBits k δ :=
  (keyBits_iff _ _ _).mp le_rfl

theorem keyBits_error (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    2 * k / ((2 : ℝ) ^ keyBits k δ) ^ 2 ≤ δ := by
  exact preparation_budget _ _ _ (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num)) hδ
    (keyBits_size k δ)

theorem keyBits_bound (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    Nat.clog 2 k ≤ keyBits k δ ∧
    keyBits k δ ≤ Nat.clog 2 ⌈((k : ℝ) + 2) / δ⌉₊ + 5 := by
  have hk := Nat.cast_nonneg (α := ℝ) k
  constructor
  · apply Nat.clog_mono_right
    have h : (k : ℝ) ≤ 32 * k / δ := by
      apply (le_div_iff₀ hδ).mpr
      nlinarith
    exact_mod_cast h.trans (Nat.le_ceil _)
  · apply (keyBits_iff _ _ _).mpr
    rw [pow_add]
    have hh : ((k : ℝ) + 2) / δ ≤ (2 : ℝ) ^ Nat.clog 2 ⌈((k : ℝ) + 2) / δ⌉₊ := by
      exact_mod_cast (Nat.ceil_le (a := ((k : ℝ) + 2) / δ)).mp
        (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) _)
    rw [div_le_iff₀ hδ] at hh ⊢
    nlinarith

section Physical

open FourierSchur.Model

variable {n : ℕ} {δ ε b₁ b₂ : ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem restrict_budget {i o : E →ₗᵢ[ℂ] Space n} (h : Within i o b₁ δ) (j : F →ₗᵢ[ℂ] E) :
    Within (i.comp j) (o.comp j) b₁ δ := by
  obtain ⟨c, hc, hc'⟩ := h
  exact ⟨c, hc, fun ψ hψ => hc' (j ψ) (by rw [j.norm_map, hψ])⟩

variable [Fintype D]

/-- Lemma 4.1 as a circuit reduction. The two inputs are uniform
equal-block orders and the reversible classical permutation of basis
states. Each is charged, and routing is exact. -/
theorem coset_circuit (input : State (Word k D) →ₗᵢ[ℂ] Space n)
    (pk : State (Packed k D) →ₗᵢ[ℂ] Space n) (pg : State (Output k D) →ₗᵢ[ℂ] Space n)
    (h₁ : Within input (pk.comp (orders k D)) b₁ δ)
    (h₂ : Within pk (pg.comp (permute k D).toLinearIsometry) b₂ 0) :
    Within input (pg.comp (embedding k D)) (b₁ + b₂) δ := by
  have hr : Within (pk.comp (orders k D))
      (pg.comp ((permute k D).toLinearIsometry.comp (orders k D))) b₂ 0 :=
    restrict_budget h₂ (orders k D)
  rw [permute_orders] at hr
  exact (h₁.append hr).mono le_rfl (by rw [add_zero])

/-- Lemma 4.4 as a circuit reduction. Inverse erasure uses the same
gate budget and error, with ideal image as its promise. -/
theorem shuffle_circuit (input : State (Sorted k D) →ₗᵢ[ℂ] Space n)
    (pw : State (Word k D) →ₗᵢ[ℂ] Space n) (pg : State (Output k D) →ₗᵢ[ℂ] Space n)
    (h₁ : Within input (pg.comp (uniform k D)) b₁ (δ / 2))
    (h₂ : Within pw (pg.comp (embedding k D)) b₂ (δ / 2)) :
    Within input (pw.comp (symmetric k D)) (b₁ + b₂) δ ∧
      Within (pw.comp (symmetric k D)) input (b₁ + b₂) δ := by
  have hr : Within (pg.comp (uniform k D)) (pw.comp (symmetric k D)) b₂ (δ / 2) :=
    (restrict_budget h₂ (symmetric k D)).reverse
  have hf := (h₁.append hr).mono le_rfl (show δ / 2 + δ / 2 ≤ δ by linarith)
  exact ⟨hf, hf.reverse⟩

/-- Lemma 4.4 including the retained content register, with no
assumption on the superposition across different contents. -/
theorem shuffle_with_control (input : State (Sorted k D) →ₗᵢ[ℂ] Space n)
    (pc : State (Sorted k D × Word k D) →ₗᵢ[ℂ] Space n)
    (pg : State (Output k D) →ₗᵢ[ℂ] Space n)
    (h₁ : Within input (pg.comp (uniform k D)) b₁ (δ / 2))
    (h₂ : Within (pc.comp (retain k D)) (pg.comp (embedding k D)) b₂ (δ / 2)) :
    Within input (pc.comp ((retain k D).comp (symmetric k D))) (b₁ + b₂) δ ∧
      Within (pc.comp ((retain k D).comp (symmetric k D))) input (b₁ + b₂) δ := by
  exact shuffle_circuit input (pc.comp (retain k D)) pg h₁ h₂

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
      (dagger (pre ++ qft ++ post)).length = (pre ++ qft ++ post).length := by
  obtain ⟨pre, ha, hu⟩ := hj
  obtain ⟨post, hb, hw⟩ := hd
  have hc := (hu.append hf).append hw
  rw [show ε / 3 + ε / 3 + ε / 3 = ε by linarith] at hc
  refine ⟨pre, post, ?_, hc, hc.reverse, dagger_cost _⟩
  rw [append_cost, append_cost, Nat.cast_add, Nat.cast_add]
  linarith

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
      δ := by
  apply (coset_circuit input pk pg h₁ h₂).mono _ (keyBits_error k hδ)
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  rw [add_mul, add_mul, add_mul]
  obtain ⟨hl, hu⟩ := keyBits_bound k hδ hδ'
  have hb : 1 ≤ Nat.clog 2 d := Nat.clog_pos (by decide) hd
  apply Nat.add_le_add
  · exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hb) (Nat.pow_le_pow_left hu p)
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hl.trans hu) p)

end Physical
end FourierSchur.Coset

end
end

-- Coset Pad
section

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
    (pad h x i).val = (x ⟨i.val,hi⟩).val := by rw [pad,dif_pos hi]; rfl

theorem pad_ge (x : Word k (Fin d)) (i : Fin n) (hi : k ≤ i.val) :
    (pad h x i).val = d+i.val := by rw [pad,dif_neg (not_lt.mpr hi)]; rfl

theorem pad_at (x : Word k (Fin d)) (i : Fin k) :
    (pad h x (Fin.castLE h i)).val = (x i).val := pad_lt h x _ i.isLt

theorem pad_injective : Function.Injective (pad (d:=d) h) := by
  intro x y e
  funext i
  exact Fin.ext (by rw [← pad_at h x i,← pad_at h y i,e])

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

theorem sorted_injective : Function.Injective (sorted (d:=d) h) := by
  intro μ ν e
  exact Subtype.ext (pad_injective h (congrArg Subtype.val e))

def act (g : Perm k) (i : Fin n) : Fin n :=
  if hi : i.val < k then Fin.castLE h (g ⟨i.val,hi⟩) else i

theorem act_at (g : Perm k) (i : Fin k) :
    act h g (Fin.castLE h i) = Fin.castLE h (g i) := by simp [act]

theorem act_inv (g : Perm k) (i : Fin n) : act h g⁻¹ (act h g i) = i := by
  by_cases hi : i.val < k
  · have e : act h g i = Fin.castLE h (g ⟨i.val,hi⟩) := by rw [act,dif_pos hi]
    rw [e,act_at,show (g⁻¹ : Perm k) (g ⟨i.val,hi⟩) = ⟨i.val,hi⟩ from g.symm_apply_apply _]
    rfl
  · simp [act,hi]

def perm (g : Perm k) : Perm n where
  toFun := act h g
  invFun := act h g⁻¹
  left_inv := act_inv h g
  right_inv := by
    intro i
    simpa only [inv_inv] using act_inv h g⁻¹ i

theorem perm_lt (g : Perm k) (i : Fin n) (hi : i.val < k) :
    (perm h g i).val = (g ⟨i.val,hi⟩).val := by
  change (act h g i).val = _
  rw [act,dif_pos hi]
  rfl

theorem perm_ge (g : Perm k) (i : Fin n) (hi : k ≤ i.val) :
    (perm h g i).val = i.val := by
  change (act h g i).val = _
  rw [act,dif_neg (not_lt.mpr hi)]

theorem perm_at (g : Perm k) (i : Fin k) :
    perm h g (Fin.castLE h i) = Fin.castLE h (g i) := act_at _ _ _

theorem perm_injective : Function.Injective (perm h) := by
  intro f g e
  apply Equiv.ext
  intro i
  exact Fin.ext (by
    have h₁ := perm_at h f i
    rw [e,perm_at] at h₁
    exact congrArg (@Fin.val n) h₁.symm)

theorem pad_comp (x : Word k (Fin d)) (g : Perm k) :
    pad h x ∘ perm h g = pad h (x ∘ g) := by
  funext i
  by_cases hi : i.val < k
  · let j : Fin k := ⟨i.val,hi⟩
    change pad h x (perm h g (Fin.castLE h j)) = pad h (x ∘ g) (Fin.castLE h j)
    rw [perm_at]
    exact Fin.ext (by rw [pad_at,pad_at]; rfl)
  · have he : perm h g i = i := Fin.ext (perm_ge h g i (le_of_not_gt hi))
    rw [Function.comp_apply,he]
    exact Fin.ext (by rw [pad_ge _ _ _ (le_of_not_gt hi),pad_ge _ _ _ (le_of_not_gt hi)])

theorem pad_move (x : Word k (Fin d)) (g : Perm k) :
    move (perm h g) (pad h x) = pad h (move g x) := pad_comp h x g⁻¹

theorem sort_pad (x : Word k (Fin d)) : sort (pad h x) = sorted h (sort x) := by
  rw [← sort_move (perm h (sorter x)),pad_move,sorter_spec]
  exact sort_id (sorted h (sort x))

theorem recover_pad (μ : Sorted k (Fin d)) (g : Perm k) :
    (recover (sorted h μ) (perm h g)).val = pad h (recover μ g).val := by
  simp only [recover,move,inv_inv]
  exact pad_comp h μ.val g

theorem fixes (x y : Word k (Fin d)) (f : Perm n) (e : pad h x ∘ f = pad h y)
    (i : Fin n) (hi : k ≤ i.val) : f i = i := by
  have he : (pad h x (f i)).val = (pad h y i).val := congrArg Fin.val (congrFun e i)
  rw [pad_ge _ _ _ hi] at he
  by_cases hf : (f i).val < k
  · rw [pad_lt _ _ _ hf] at he
    omega
  rw [pad_ge _ _ _ (le_of_not_gt hf)] at he
  exact Fin.ext (Nat.add_left_cancel he)

theorem factors (f : Perm n) (hf : ∀ i : Fin n, k ≤ i.val → f i = i) :
    ∃ g, perm h g = f := by
  have ha (i : Fin k) : (f (Fin.castLE h i)).val < k := by
    by_contra! he
    have hi := f.injective (hf _ he)
    exact he.not_gt (by rw [hi]; exact i.isLt)
  let u : Fin k → Fin k := fun i => ⟨_,ha i⟩
  have hu : Function.Injective u := by
    intro i j e
    have he : f (Fin.castLE h i) = f (Fin.castLE h j) := Fin.ext (congrArg (@Fin.val k) e)
    exact Fin.ext (congrArg (@Fin.val n) (f.injective he))
  let g : Perm k := Equiv.ofBijective u (Finite.injective_iff_bijective.mp hu)
  refine ⟨g,?_⟩
  apply Equiv.ext
  intro i
  by_cases hi : i.val < k
  · exact Fin.ext ((perm_lt h g i hi).trans rfl)
  · exact (Fin.ext (perm_ge h g i (le_of_not_gt hi))).trans (hf i (le_of_not_gt hi)).symm

theorem stabilize (μ : Sorted k (Fin d)) (g : Stabilizer μ) :
    move (perm h g.val) (sorted h μ).val = (sorted h μ).val := by
  change move _ (pad h μ.val) = pad h μ.val
  rw [pad_move,g.property]

def stab (μ : Sorted k (Fin d)) : Stabilizer μ → Stabilizer (sorted h μ) :=
  fun g => ⟨perm h g.val,stabilize h μ g⟩

theorem stab_bijective (μ : Sorted k (Fin d)) : Function.Bijective (stab h μ) := by
  constructor
  · exact fun _ _ e => Subtype.ext (perm_injective h (congrArg Subtype.val e))
  · intro u
    have hm := u.property
    change pad h μ.val ∘ (u.val⁻¹ : Perm n) = pad h μ.val at hm
    obtain ⟨f,hf⟩ := factors h u.val⁻¹ (fixes h _ _ _ hm)
    have he : perm h f⁻¹ = u.val := by
      apply Equiv.ext
      intro i
      change ((perm h f)⁻¹ : Perm n) i = _
      rw [hf,inv_inv]
    have hc : move f⁻¹ μ.val = μ.val := by
      apply pad_injective h
      rw [← pad_move,he]
      exact u.property
    exact ⟨⟨_,hc⟩,Subtype.ext he⟩

theorem amp_pad (μ : Sorted k (Fin d)) :
    amp (Stabilizer (sorted h μ)) = amp (Stabilizer μ) := by
  unfold amp
  rw [Fintype.card_congr (Equiv.ofBijective _ (stab_bijective h μ))]

/-- Zero-extension from the short word space to the padded word space. -/
def input (a : Word k (Fin d) → ℂ) (y : Word n (Fin (d+n))) : ℂ :=
  if e : y ∈ Set.range (pad h) then a e.choose else 0

theorem input_pad (a : Word k (Fin d) → ℂ) (x : Word k (Fin d)) :
    input h a (pad h x) = a x := by
  have he : pad h x ∈ Set.range (pad h) := ⟨x,rfl⟩
  rw [input,dif_pos he,pad_injective h he.choose_spec]

theorem fullJ_pad (a : Word k (Fin d) → ℂ) (μ : Sorted k (Fin d)) (g : Perm k) :
    fullJ (input h a) (sorted h μ) (perm h g) = fullJ a μ g := by
  rw [fullJ,J,recover_pad,input_pad,amp_pad]
  rfl

theorem covered (μ : Sorted n (Fin (d+n))) (g : Perm n)
    (he : (recover μ g).val ∈ Set.range (pad h)) :
    ∃ (ν : Sorted k (Fin d)) (f : Perm k), sorted h ν = μ ∧ perm h f = g := by
  obtain ⟨x,hx⟩ := he
  have hs : sorted h (sort x) = μ := by
    rw [← sort_pad,hx]
    exact (recover μ g).property
  have hy : pad h (sort x).val ∘ g = pad h x := by
    change (sorted h (sort x)).val ∘ g = _
    rw [hs,hx]
    simp only [recover,move,inv_inv]
  obtain ⟨f,hf⟩ := factors h g (fixes h _ _ _ hy)
  exact ⟨sort x,f,hs,hf⟩

theorem fullJ_zero (a : Word k (Fin d) → ℂ) (μ : Sorted n (Fin (d+n))) (g : Perm n)
    (he : ¬∃ (ν : Sorted k (Fin d)) (f : Perm k), sorted h ν = μ ∧ perm h f = g) :
    fullJ (input h a) μ g = 0 := by
  have hh : (recover μ g).val ∉ Set.range (pad h (d:=d)) :=
    fun he' => he (covered h μ g he')
  rw [fullJ,J,input,dif_neg hh,mul_zero]

variable {E : Type} [AddCommMonoid E] [Module ℂ E]

theorem sum_input (a : Word k (Fin d) → ℂ) (v : Word n (Fin (d+n)) → E) :
    ∑ x, input h a x • v x = ∑ x, a x • v (pad h x) := by
  symm
  refine Fintype.sum_of_injective _ (pad_injective h) _ _ ?_ ?_
  · intro x hx
    rw [input,dif_neg hx,zero_smul]
  · intro x
    rw [input_pad]

theorem sum_output (a : Word k (Fin d) → ℂ)
    (v : Sorted n (Fin (d+n)) → Perm n → E) :
    ∑ μ, ∑ g, fullJ (input h a) μ g • v μ g =
    ∑ μ, ∑ g, fullJ a μ g • v (sorted h μ) (perm h g) := by
  let embed := fun q : Sorted k (Fin d) × Perm k => (sorted h q.1,perm h q.2)
  have hi : Function.Injective embed := by
    intro x y e
    exact Prod.ext (sorted_injective h (Prod.mk.inj e).1) (perm_injective h (Prod.mk.inj e).2)
  have he := Fintype.sum_of_injective _ hi
    (fun q => fullJ a q.1 q.2 • v (sorted h q.1) (perm h q.2))
    (fun q => fullJ (input h a) q.1 q.2 • v q.1 q.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  symm
  apply he
  · rintro ⟨μ,g⟩ hm
    rw [fullJ_zero,zero_smul]
    rintro ⟨ν,f,hν,hf⟩
    exact hm ⟨(ν,f),Prod.ext hν hf⟩
  · rintro ⟨ν,f⟩
    simp only [embed,fullJ_pad]

end FourierSchur.CosetPad

end
end

-- Row Recursion Price
section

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
    32 ≤ L^5 ∧ L^5 ≤ u ∧ 1 ≤ w ∧ 1 ≤ M := by
  have hb : 32 ≤ L^5 := Nat.pow_le_pow_left h.scale 5
  have hex := h.large
  have hbu : L^5 ≤ u := by nlinarith
  have hm := h.site
  have ha := h.area
  have hw : 1 ≤ w := by
    by_contra! hn
    rw [show w = 0 by omega, mul_zero] at ha
    omega
  exact ⟨hb,hbu,hw,by omega⟩

theorem cut_ok (h : Input L M u s w) :
    L^2 ≤ delta L u ∧ 1 ≤ delta L u ∧ 8*delta L u ≤ u ∧
    retained L u + 2*delta L u = u ∧ 1 ≤ retained L u ∧
    rows L u s = s-u + 2*delta L u ∧ retained L u + rows L u s = s ∧
    2*delta L u < rows L u s ∧ rows L u s ≤ 2*u := by
  obtain ⟨hb,hbu,_,_⟩ := scale h
  have hp : 1 ≤ delta L u := up_pos (by omega) (by omega)
  have hd : 8 * delta L u ≤ u := (Encoding.boundary (v:=w) (by omega : 16 ≤ L^5) hbu h.site).1
  have hl : 4 * L^2 ≤ L^5 := by
    have hh : 4 ≤ L^3 := (by decide : 4 ≤ 2^3).trans (Nat.pow_le_pow_left h.scale 3)
    exact (Nat.mul_le_mul_right _ hh).trans_eq (by ring)
  have hi : L^2 ≤ delta L u := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 4 * L^5)
    calc
      4 * L^5 * L^2 = L^5 * (4 * L^2) := by ring
      _ ≤ L^5 * L^5 := Nat.mul_le_mul_left _ hl
      _ ≤ 4 * u := by simpa only [sq] using h.large
      _ ≤ 4 * L^5 * delta L u := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (up_bounds u (L^5) (by omega)).1
  have hs := h.extend
  have hs' := h.upper
  unfold rows retained
  exact ⟨hi,hp,hd,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem width_ok (h : Input L M u s w) :
    1 ≤ width M u w ∧ width M u w ≤ w ∧ u * width M u w ≤ 3*M := by
  obtain ⟨hb,hbu,hw,hm⟩ := scale h
  refine ⟨le_min hw (up_pos (by omega) (by omega)),min_le_left _ _,?_⟩
  refine (Nat.mul_le_mul_left _ (min_le_right _ _)).trans ?_
  have := (up_bounds (2*M) u (by omega)).2
  have hu := h.site
  omega

theorem boundary_ok (h : Input L M u s w) :
    1 ≤ boundary L M u w ∧ L^5 * boundary L M u w ≤ 12*M ∧ boundary L M u w ≤ M := by
  obtain ⟨hb,hbu,_,_⟩ := scale h
  have hp := (cut_ok h).2.1
  have hw := (width_ok h).1
  have ha : L^5 * boundary L M u w ≤ 12*M := by
    have hq : L^5 * (3 * delta L u * width M u w) ≤ 18*M :=
      (Encoding.boundary (v:=w) (by omega : 16 ≤ L^5) hbu h.site).2
    unfold boundary
    linarith only [hq]
  have hk := Nat.mul_le_mul_right (boundary L M u w) hb
  exact ⟨Nat.mul_pos (by omega) hw,ha,by omega⟩

/-- The supplied child uses exactly the proposed rectangle. Its own work
is charged to the recursive node. The capped input size fits all old wires. -/
theorem child_ok (h : Input L M u s w) :
    1 ≤ rows L u s ∧ 1 ≤ child L M u s w ∧ child L M u s w ≤ M ∧
    child L M u s w ≤ rows L u s * width M u w ∧ rows L u s * width M u w ≤ 6*M ∧
    rows L u s * width M u w ≤ s*w := by
  obtain ⟨_,_,_,_,_,_,hr,hpos,hmax⟩ := cut_ok h
  obtain ⟨hw,hww,hw'⟩ := width_ok h
  have hq : 1 ≤ rows L u s := by omega
  refine ⟨hq, le_min (scale h).2.2.2 (Nat.mul_pos hq hw), min_le_left _ _,
    min_le_right _ _, ?_, Nat.mul_le_mul (by omega) hww⟩
  apply (Nat.mul_le_mul_right (width M u w) hmax).trans
  rw [mul_assoc]
  omega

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
    L^5 * ((fourier L M u w).map Prod.fst).sum ≤ 36*M := by
  obtain ⟨_,ha,hb⟩ := boundary_ok h
  obtain ⟨hw,hw',_⟩ := width_ok h
  refine ⟨rfl,?_,?_⟩
  · intro c hc
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hc
    have ht := (cut_ok h).2.1
    exact ⟨hw,hw',Nat.le_mul_of_pos_left _ (by omega),hb⟩
  · change L^5 * (boundary L M u w + (boundary L M u w + (boundary L M u w + 0))) ≤ _
    rw [add_zero,mul_add,mul_add]
    omega

theorem changes_budget (h : Input L M u s w) :
    (changes L M u s w).length = 4 ∧
    ((changes L M u s w).map Change.cap).sum ≤ 4*M ∧
    ∀ c ∈ changes L M u s w, 1 ≤ c.cap ∧ c.cap ≤ M ∧
      1 ≤ c.alphabet ∧ c.alphabet ≤ s ∧ 1 ≤ c.limit ∧ c.limit ≤ w := by
  obtain ⟨_,hp,hd,_,_,_,hr,_,_⟩ := cut_ok h
  obtain ⟨hw,hw',_⟩ := width_ok h
  have hr' := (child_ok h).1
  obtain ⟨_,_,hw0,hm⟩ := scale h
  have hs := h.extend
  refine ⟨rfl,?_,?_⟩
  · simp only [changes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  · intro c he
    simp only [changes,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;> dsimp only <;> omega

end FourierSchur.RowRecursionPrice

end

-- Design Walk Net
section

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
    ‖ρ (w.map S).prod x - x‖ ≤ (w.length:ℝ) * d := by
  induction w with
  | nil => simp only [List.map_nil,List.prod_nil,act_one,sub_self,norm_zero,List.length_nil,
      Nat.cast_zero,zero_mul,le_refl]
  | cons i w ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one,act]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (ρ (S i) x) _).trans
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    linarith only [ih,hd i]

variable [CompleteSpace E]

instance fixed_complete : CompleteSpace (fixed ρ) := by
  apply completeSpace_coe_iff_isComplete.mpr
  apply IsClosed.isComplete
  change IsClosed {x : E | ∀ g, ρ g x = x}
  rw [Set.setOf_forall]
  exact isClosed_iInter fun g => isClosed_eq (ρ g).continuous continuous_id

theorem compare_displacement (h : Net ρ S K) (x : E) {d : ℝ} (hd : 0 ≤ d)
    (hS : ∀ i, ‖ρ (S i) x - x‖ ≤ d) :
    ‖x - (fixed ρ).starProjection x‖ ≤ 2*(K:ℝ)*d := by
  let p := (fixed ρ).starProjection x
  have hp : ∀ g, ρ g p = p := (fixed ρ).starProjection_apply_mem x
  have hv : x-p ∈ (fixed ρ)ᗮ := (fixed ρ).sub_starProjection_mem_orthogonal x
  by_cases hz : x-p = 0
  · change ‖x-p‖ ≤ _
    rw [hz,norm_zero]
    positivity
  obtain ⟨g,hg⟩ := far ρ hv hz
  obtain ⟨w,hw,he⟩ := h g
  have hm : ‖ρ (w.map S).prod (x-p) - (x-p)‖ ≤ (K:ℝ)*d := by
    rw [map_sub,hp,sub_sub_sub_cancel_right]
    exact (telescope ρ S x hS w).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) hd)
  have ht := norm_sub_le_norm_sub_add_norm_sub (ρ g (x-p)) (ρ (w.map S).prod (x-p)) (x-p)
  change ‖x-p‖ ≤ _
  linarith only [ht,hg,hm,he (x-p)]

variable [Fintype I]

omit [CompleteSpace E] in
theorem radius (x y : E) (i : I) :
    ‖ρ (S i) x - y‖ ≤ Real.sqrt (∑ j, ‖ρ (S j) x - y‖^2) := by
  apply Real.le_sqrt_of_sq_le
  exact single_le_sum (f:=fun j => ‖ρ (S j) x - y‖^2)
    (fun j _ => sq_nonneg _) (mem_univ i)

theorem compare (h : Net ρ S K) (x : E) :
    ‖x - (fixed ρ).starProjection x‖^2 ≤ (4*(K:ℝ)^2) * ∑ i, ‖ρ (S i) x - x‖^2 := by
  have he := compare_displacement ρ S h x (Real.sqrt_nonneg _) (radius ρ S x x)
  apply (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

omit [CompleteSpace E] in
theorem pair_bound (hinv : InverseClosed S) (x y : E) (p : I × I) :
    ‖ρ (S p.1 * S p.2) x - x‖ ≤ 2 * Real.sqrt (∑ j, ‖ρ (S j) x - y‖^2) := by
  obtain ⟨j,hj⟩ := hinv p.1
  have e : ρ (S p.1) (ρ (S j) x) = x := by rw [← act,hj,mul_inv_cancel,act_one]
  rw [act]
  calc
    _ = ‖ρ (S p.2) x - ρ (S j) x‖ := by
      rw [← (ρ (S p.1)).norm_map (ρ (S p.2) x - _),map_sub,e]
    _ ≤ ‖ρ (S p.2) x - y‖ + ‖y - ρ (S j) x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      rw [norm_sub_rev y,two_mul]
      exact add_le_add (radius ρ S x y p.2) (radius ρ S x y j)

theorem compare_even (h : EvenNet ρ S K) (hinv : InverseClosed S) (x y : E) :
    ‖x - (fixed ρ).starProjection x‖^2 ≤ (16*(K:ℝ)^2) * ∑ i, ‖ρ (S i) x - y‖^2 := by
  have he := compare_displacement ρ (fun p : I × I => S p.1 * S p.2) h x
    (d:=2 * Real.sqrt (∑ j, ‖ρ (S j) x - y‖^2)) (by positivity) (pair_bound ρ S hinv x y)
  apply (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
  rw [mul_pow,mul_pow (2:ℝ) (Real.sqrt _),Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

end FourierSchur.DesignWalk

end
end

-- Design Slice Norm
section

/-! # Lemma 7.3. Orthogonal projection and energy on external-register slices -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.DesignInterval
open scoped Classical InnerProductSpace

variable {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η]
  (e : ι ≃ κ × η)

theorem norm_sq (x : EuclideanSpace ℂ ι) :
    ‖x‖^2 = ∑ r, ‖slice e r x‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2,slice_apply]
  rw [← e.symm.sum_comp (fun i => ‖x i‖^2),Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem inner_sum (x y : EuclideanSpace ℂ ι) :
    ⟪x,y⟫_ℂ = ∑ r, ⟪slice e r x,slice e r y⟫_ℂ := by
  simp only [PiLp.inner_apply,slice_apply]
  rw [← e.symm.sum_comp (fun i => ⟪x i,y i⟫_ℂ),Fintype.sum_prod_type]
  exact Finset.sum_comm

def isolate (r : η) (y : EuclideanSpace ℂ κ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => if (e i).2 = r then y (e i).1 else 0

omit [Fintype ι] [Fintype κ] [Fintype η] in
theorem slice_isolate (r s : η) (y : EuclideanSpace ℂ κ) :
    slice e s (isolate e r y) = if s = r then y else 0 := by
  apply PiLp.ext
  intro i
  rw [slice_apply]
  by_cases h : s = r <;> simp [isolate,h]

variable (K : Submodule ℂ (EuclideanSpace ℂ κ))

theorem orthogonal_iff (x : EuclideanSpace ℂ ι) :
    x ∈ (slices e K)ᗮ ↔ ∀ r, slice e r x ∈ Kᗮ := by
  constructor
  · intro hx r y hy
    have h : isolate e r y ∈ slices e K := by
      intro s
      rw [slice_isolate]
      split
      · exact hy
      · exact K.zero_mem
    have hi := hx _ h
    rw [inner_sum e,Finset.sum_eq_single r] at hi
    · simpa [slice_isolate] using hi
    · intro s _ hs
      rw [slice_isolate,if_neg hs,inner_zero_left]
    · simp
  · intro hx y hy
    rw [inner_sum e]
    exact Finset.sum_eq_zero fun r _ => hx r _ (hy r)

theorem slice_projection (x : EuclideanSpace ℂ ι) (r : η) :
    slice e r ((slices e K).starProjection x) = K.starProjection (slice e r x) := by
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · have h : (slices e K).starProjection x ∈ slices e K := by simp
    exact h r
  · rw [← map_sub]
    exact (orthogonal_iff e K _).mp (Submodule.sub_starProjection_mem_orthogonal x) r

theorem distance (x : EuclideanSpace ℂ ι) :
    ‖x - (slices e K).starProjection x‖^2 =
      ∑ r, ‖slice e r x - K.starProjection (slice e r x)‖^2 := by
  rw [norm_sq e]
  simp only [map_sub,slice_projection]

end FourierSchur.DesignInterval

end
end

-- Design Gap
section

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

theorem Product.angle (hp : Product P n ℓ) (hP : Projections P n) : Angle P n ℓ := by
  intro i a j b hia haj hjb hb hu
  exact separated_of_product (hP i j (by omega) (by omega)) (hP i b (by omega) hb)
    (hp i a j b hia haj hjb hb hu)

theorem angle_of_fifteen
    (h : ∀ i a j b, i < a → a < j → j < b → b ≤ n → ℓ ≤ j-a →
      ∀ u v, P i j u = u → P a b v = v → P i b u = 0 →
      ‖⟪u,v⟫_ℂ‖ ≤ (‖u‖^2+‖v‖^2)/15) : Angle P n ℓ := by
  intro i a j b hia haj hjb hb hu u v hL hR hS
  exact (h i a j b hia haj hjb hb hu u v hL hR hS).trans
    (by linarith only [sq_nonneg ‖u‖,sq_nonneg ‖v‖])

theorem interval (hℓ : 1 ≤ ℓ) (hp : Projections P n) (hnest : Nested P n)
    (ha : ∀ i a j b, i+ℓ ≤ a → a+ℓ = j → j+ℓ ≤ b → b ≤ n →
      Separated (P i j) (P a b) (P i b)) (x : E) {D : ℝ} (hD : 0 ≤ D)
    (hs : ∀ i j, i+2 ≤ j → j ≤ n → j-i ≤ 4*ℓ → ‖x - P i j x‖^2 ≤ D)
    {i b : ℕ} (hib : i+2 ≤ b) (hb : b ≤ n) :
    ‖x - P i b x‖^2 ≤ ((b-i:ℕ):ℝ)^3 * D := by
  refine recurse hℓ hD (fun i j => ‖x - P i j x‖^2) hs ?_ hib hb
  intro l u r v hlu hur hrv hv
  exact pair (hp l r (by omega) (by omega)) (hp u v (by omega) hv)
    (hp l v (by omega) hv) (hnest l l r v le_rfl (by omega) (by omega) hv)
    (hnest l u v v (by omega) (by omega) le_rfl hv)
    (ha _ _ _ _ hlu hur hrv hv) x

theorem bound (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ) (hp : Projections P n) (hnest : Nested P n)
    (ha : Angle P n ℓ) (x : E) {D : ℝ} (hD : 0 ≤ D)
    (hs : ∀ i j, i+2 ≤ j → j ≤ n → j-i ≤ 4*ℓ → ‖x - P i j x‖^2 ≤ D) :
    ‖x - P 0 n x‖^2 ≤ (n:ℝ)^3*D := by
  have ht := interval hℓ hp hnest (fun i a j b _ _ _ hb =>
    ha i a j b (by omega) (by omega) (by omega) hb (by omega))
    x hD hs (i:=0) (b:=n) (by omega) le_rfl
  simpa only [Nat.sub_zero] using ht

/- Each edge is indexed by its left endpoint. -/
def Local (P : Family E) (n ℓ : ℕ) (C : ℝ) (energy : ℕ → E → ℝ) : Prop :=
  ∀ i j, i+2 ≤ j → j ≤ n → j-i ≤ 4*ℓ → ∀ x,
    ‖x - P i j x‖^2 ≤ C * ∑ k ∈ Ico i (j-1), energy k x

theorem full (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ) (hp : Projections P n) (hnest : Nested P n)
    (ha : Angle P n ℓ) {C : ℝ} (hC : 0 ≤ C) {energy : ℕ → E → ℝ}
    (he : ∀ k, k < n-1 → ∀ x, 0 ≤ energy k x) (hs : Local P n ℓ C energy) (x : E) :
    ‖x - P 0 n x‖^2 ≤ (n:ℝ)^3 * C * ∑ k ∈ range (n-1), energy k x := by
  rw [mul_assoc]
  refine bound hn hℓ hp hnest ha x (mul_nonneg hC
    (sum_nonneg fun k hk => he k (mem_range.mp hk) x)) ?_
  intro i j hi hj ht
  apply (hs i j hi hj ht x).trans
  apply mul_le_mul_of_nonneg_left _ hC
  refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
    (fun k hk _ => he k (mem_range.mp hk) x)
  exact mem_range.mpr ((mem_Ico.mp hk).2.trans_le (Nat.sub_le_sub_right hj 1))

end FourierSchur.DesignGap

end
end

-- Design Overlap
section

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
    ∑ i, ∑ j, g i j * ‖u i‖^2 ≤ (∑ i, ‖u i‖^2) / 16 := by
  simp only [← sum_mul, sum_div]
  exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_right (h.rows i) (sq_nonneg ‖u i‖)).trans_eq
    (by ring)

omit [InnerProductSpace ℂ E] in
theorem Small.cross {g : I → I → ℝ} (h : Small g) (u v : I → E) :
    ∑ i, ∑ j, g i j * ‖u i‖ * ‖v j‖ ≤
      ((∑ i, ‖u i‖^2)+(∑ j, ‖v j‖^2))/32 := by
  have hv : ∑ i, ∑ j, g i j * ‖v j‖^2 ≤ (∑ i, ‖v i‖^2) / 16 := by
    rw [sum_comm]
    exact le_trans (le_of_eq (sum_congr rfl fun i _ =>
      sum_congr rfl fun j _ => congrArg (· * ‖v i‖^2) (h.symm j i))) (h.energy v)
  have h₁ : ∑ i, ∑ j, g i j * ‖u i‖ * ‖v j‖ ≤
      ∑ i, ∑ j, (g i j * ‖u i‖^2 + g i j * ‖v j‖^2)/2 := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    nlinarith only [mul_nonneg (h.nonneg i j) (sq_nonneg (‖u i‖-‖v j‖))]
  simp only [← sum_div,sum_add_distrib] at h₁
  linarith only [h₁,hv,h.energy u]

def Off (g : I → I → ℝ) (u v : I → E) :=
  ∀ i j, i ≠ j → ‖⟪u i,v j⟫_ℂ‖ ≤ g i j * ‖u i‖ * ‖v j‖

variable {g : I → I → ℝ} {u v : I → E}

theorem Small.diagonal (h : Small g) (ho : Off g u v) :
    ‖⟪∑ i, u i, ∑ j, v j⟫_ℂ - ∑ i, ⟪u i,v i⟫_ℂ‖ ≤
        ((∑ i, ‖u i‖^2)+(∑ j, ‖v j‖^2))/32 := by
  rw [sum_inner,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (h.cross u v)
  refine sum_le_sum fun i _ => ?_
  rw [inner_sum,← add_sum_erase _ _ (mem_univ i),add_sub_cancel_left]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset i univ)
    (fun j _ _ => mul_nonneg (mul_nonneg (h.nonneg i j) (norm_nonneg _)) (norm_nonneg _)))
  exact sum_le_sum fun j hj => ho i j (ne_of_mem_erase hj).symm

theorem Small.lower (h : Small g) (ho : Off g u u) :
    15 * (∑ i, ‖u i‖^2) ≤ 16 * ‖∑ i, u i‖^2 := by
  have hc := h.diagonal ho
  have hr := (Complex.abs_re_le_norm _).trans hc
  rw [Complex.sub_re,Complex.re_sum] at hr
  have ir (x : E) : (⟪x,x⟫_ℂ).re = ‖x‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  simp only [ir] at hr
  linarith only [(abs_le.mp hr).1]

/-- Subtract a vector in the intersection of the two fixed spaces.  Its
diagonal entry cancels exactly, leaving only off-diagonal Gram terms. -/
theorem angle (h : Small g) (hu : Off g u u) (hv : Off g v v) (huv : Off g u v)
    (z : I → E) (hz : ∀ i, ‖z i‖ ≤ ‖v i‖) (huz : Off g u z)
    (hd : ∀ i, ⟪u i,z i⟫_ℂ = ⟪u i,v i⟫_ℂ)
    (hp : ⟪∑ i, u i, ∑ i, z i⟫_ℂ = 0) :
    ‖⟪∑ i, u i, ∑ i, v i⟫_ℂ‖ ≤ (‖∑ i, u i‖^2 + ‖∑ i, v i‖^2)/15 := by
  have hc := h.diagonal huz
  simp only [hp,hd,zero_sub,norm_neg] at hc
  have hs : ∑ i, ‖z i‖^2 ≤ ∑ i, ‖v i‖^2 :=
    sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hz i) _
  have hm := norm_add_le (⟪∑ i, u i, ∑ i, v i⟫_ℂ - ∑ i, ⟪u i,v i⟫_ℂ)
    (∑ i, ⟪u i,v i⟫_ℂ)
  rw [sub_add_cancel] at hm
  linarith only [hm,hc,hs,h.lower hu,h.lower hv,h.diagonal huv]

end FourierSchur.DesignOverlap

end
end

-- Design Walk Words
section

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
    walk S (Fin.cons i w) = S i * walk S w := by
  simp [walk,List.ofFn_succ]

variable [Fintype I]

theorem step_perp {x : E} (hx : x ∈ (fixed ρ)ᗮ) : step ρ S x ∈ (fixed ρ)ᗮ := by
  rw [step_apply]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => map_perp ρ hx (S i))

theorem pow_perp {x : E} (hx : x ∈ (fixed ρ)ᗮ) (n : ℕ) :
    (step ρ S ^ n) x ∈ (fixed ρ)ᗮ := by
  induction n with
  | zero => rw [pow_zero]; exact hx
  | succ n ih => rw [pow_succ']; exact step_perp ρ S ih

variable [Nonempty I]

theorem step_fixed {x : E} (hx : x ∈ fixed ρ) : step ρ S x = x := by
  have h : (Fintype.card I:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  change ∀ g, ρ g x = x at hx
  rw [step_apply]
  simp only [hx,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
    inv_mul_cancel₀ h,one_smul]

theorem pow_fixed {x : E} (hx : x ∈ fixed ρ) (n : ℕ) : (step ρ S ^ n) x = x := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ',ContinuousLinearMap.mul_apply,ih,step_fixed ρ S hx]

theorem sum_walk (x : E) (n : ℕ) :
    ∑ w : Fin n → I, ρ (walk S w) x =
      (Fintype.card I:ℂ)^n • (step ρ S ^ n) x := by
  induction n with
  | zero =>
    simp [walk]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => I)).sum_comp
      (fun w => ρ (walk S w) x),Fintype.sum_prod_type]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,walk_cons,act,← map_sum,ih,map_smul,← smul_sum]
    rw [sum_act,smul_smul,pow_succ (Fintype.card I:ℂ),pow_succ' (step ρ S)]
    rfl

theorem average (x : E) (n : ℕ) :
    (Fintype.card (Fin n → I):ℂ)⁻¹ • (∑ w : Fin n → I, ρ (walk S w) x) =
      (step ρ S ^ n) x := by
  have h : (Fintype.card I:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [sum_walk,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,smul_smul,
    inv_mul_cancel₀ (pow_ne_zero n h),one_smul]

end FourierSchur.DesignWalk

end
end

-- Duhamel
section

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
    HasDerivAt (fun a => F.P i a v) (X i (F.P i t v)) t :=
  F.smooth [] i v t

theorem nest_deriv_general (w : List ι) (j : ι) (p q : List ι) (i : ι) (v : E) (t : ℝ) :
    HasDerivAt (fun a => mon X p (nest X w j (mon X q (F.P i a v))))
      (mon X p (nest X w j (mon X q (X i (F.P i t v))))) t := by
  induction w generalizing p q with
  | nil =>
    simpa only [nest, mon, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, Module.End.mul_apply] using F.smooth (p ++ j :: q) i v t
  | cons k w ih =>
    simpa only [nest, mon, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      List.map_nil, List.prod_nil, mul_one, bracket, LinearMap.sub_apply, map_sub,
      Module.End.mul_apply] using! (ih (p ++ [k]) q).sub (ih p (k :: q))

theorem nest_deriv (w : List ι) (j i : ι) (v : E) (t : ℝ) :
    HasDerivAt (fun a => nest X w j (F.P i a v)) (nest X w j (X i (F.P i t v))) t :=
  nest_deriv_general F w j [] [] i v t

/-- Strong continuity against a moving vector uses only the uniform norm bound. -/
theorem moving_limit {α : Type*} {l : Filter α} (A : α → End E) (B : End E)
    (hA : ∀ a v, ‖A a v‖ = ‖v‖) (hB : ∀ v, Tendsto (fun a => A a v) l (𝓝 (B v)))
    {f : α → E} {v : E} (hf : Tendsto f l (𝓝 v)) :
    Tendsto (fun a => A a (f a)) l (𝓝 (B v)) := by
  have h : Tendsto (fun a => A a (f a) - A a v) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [← map_sub, hA]
    simpa using (hf.sub_const v).norm
  simpa using h.add (hB v)

theorem real_smul (A : End E) (c : ℝ) (v : E) : A (c • v) = c • A v := by
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul]

theorem moving_deriv (A : ℝ → End E) (D : End E) (t : ℝ)
    (hA : ∀ a v, ‖A a v‖ = ‖v‖)
    (hd : ∀ v, HasDerivAt (fun a => A a v) (D v) t)
    {f : ℝ → E} {v : E} (hf : HasDerivAt f v t) :
    HasDerivAt (fun a => A a (f a)) (D (f t) + A t v) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have ha := (hasDerivAt_iff_tendsto_slope.mp (hd (f t))).add
    (moving_limit A (A t) hA (fun w => (hd w).continuousAt.continuousWithinAt)
      (hasDerivAt_iff_tendsto_slope.mp hf))
  refine ha.congr' (Eventually.of_forall fun a => ?_)
  simp only [slope_def_module, real_smul, map_sub]
  rw [← smul_add]
  congr 1
  abel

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

theorem evolve_norm (w : Word ι) (t : ℝ) (v : E) : ‖evolve F w t v‖ = ‖v‖ := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih => cases a; rw [evolve, Module.End.mul_apply, ih, F.norm]

theorem pull_norm (w : Word ι) (t : ℝ) (v : E) : ‖pull F w t v‖ = ‖v‖ := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a; rw [pull, Module.End.mul_apply, F.norm, ih]

theorem evolve_zero (w : Word ι) : evolve F w 0 = 1 := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a; rw [evolve, ih, mul_zero, F.zero, one_mul]

theorem pull_zero (w : Word ι) : pull F w 0 = 1 := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a; rw [pull, ih, mul_zero, neg_zero, F.zero, mul_one]

theorem evolve_pull (w : Word ι) (t : ℝ) : evolve F w t * pull F w t = 1 := by
  induction w with
  | nil => exact one_mul _
  | cons a w ih =>
    cases a
    rw [evolve, pull, mul_assoc, ← mul_assoc (F.P _ _), F.inv, one_mul, ih]

theorem pull_evolve (w : Word ι) (t : ℝ) : pull F w t * evolve F w t = 1 := by
  induction w with
  | nil => exact one_mul _
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    rw [pull, evolve, mul_assoc, ← mul_assoc (pull _ _ _), ih, one_mul]
    simpa only [neg_neg] using F.inv i (-(b*t))

theorem conjugate_zero (i : ι) (w : Word ι) (t : ℝ) (B : End E) :
    conjugate F ((i,0)::w) t B = conjugate F w t B := by
  rw [conjugate, conjugate, evolve, pull, zero_mul, neg_zero, F.zero, one_mul, mul_one]

theorem scaled_orbit (i : ι) (b t : ℝ) (v : E) :
    HasDerivAt (fun u => F.P i (b*u) v) (b • (X i (F.P i (b*t) v))) t := by
  simpa only [Function.comp_def, mul_one] using!
    (derivative F i v (b*t)).scomp t ((hasDerivAt_id' t).const_mul b)

/-- Strong derivative of the inverse-relative orbit. The ideal curve need
only have a derivative at the specified parameter. -/
theorem relative (w : Word ι) {y : ℝ → E} {z : E} {t : ℝ} (hy : HasDerivAt y z t) :
    HasDerivAt (fun u => pull F w u (y u)) (pull F w t (z - logarithm F w t (y t))) t := by
  induction w with
  | nil => simpa only [pull, logarithm, Module.End.one_apply, LinearMap.zero_apply, sub_zero] using hy
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    have hh := moving_deriv (fun u => F.P i (-b*u)) ((-b) • (X i * F.P i (-b*t))) t
      (fun _ _ => F.norm _ _ _) (scaled_orbit F i (-b) t) ih
    have he : pull F w t (conjugate F w t (X i) (y t)) = X i (pull F w t (y t)) := by
      change (pull F w t * (evolve F w t * X i * pull F w t)) (y t) = _
      rw [← mul_assoc, ← mul_assoc, pull_evolve, one_mul, Module.End.mul_apply]
    simp only [pull, logarithm, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      map_sub, map_add, real_smul, he, neg_mul, neg_smul, LinearMap.neg_apply, F.intertwine] at hh ⊢
    convert! hh using 1
    abel

/-- Duhamel differentiation of a nested bracket under a single pulse. -/
theorem pulse_deriv (i j : ι) (p : List ι) (v : E) (t : ℝ) :
    HasDerivAt (fun a => F.P i a (nest X p j (F.P i (-a) v)))
      (F.P i t (nest X (i::p) j (F.P i (-t) v))) t := by
  have hi := (nest_deriv F p j i v (-t)).scomp t (hasDerivAt_id' t).neg
  have hh := moving_deriv (F.P i) (X i * F.P i t) t (F.norm i) (fun v => derivative F i v t) hi
  simp only [Function.comp_def, neg_one_smul, Module.End.mul_apply,
    map_neg, F.intertwine] at hh
  simpa only [nest, bracket, LinearMap.add_apply, LinearMap.neg_apply, Module.End.mul_apply,
    map_add, map_neg, sub_eq_add_neg, F.intertwine] using! hh

theorem conjugate_deriv (i j : ι) (p : List ι) (w : Word ι) (v : E) (u b : ℝ) :
    HasDerivAt (fun a => conjugate F ((i,a)::w) u (nest X p j) v)
      (u • conjugate F ((i,b)::w) u (nest X (i::p) j) v) b := by
  have h := (pulse_deriv F i j p (pull F w u v) (b*u)).scomp b
    ((hasDerivAt_id' b).mul_const u)
  have hh := moving_deriv (fun _ => evolve F w u) 0 b
    (fun _ => evolve_norm F w u) (fun z => hasDerivAt_const b _) h
  simpa only [conjugate, evolve, pull, Module.End.mul_apply, Function.comp_def, one_mul,
    LinearMap.zero_apply, zero_add, real_smul] using! hh

end FourierSchur.Duhamel

end
end

-- Free Words Local
section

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
    (hS : ∀ i, m ≤ i → i < J → S i = 1) : ordered S J = ordered S m := by
  induction J, hm using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [ordered_add S n 1, ordered, ordered, zero_add, hS n hn (by omega), one_mul, mul_one]
    exact ih (fun i hi hi' => hS i hi (by omega))

variable [NormOneClass R]

theorem ordered_exp_bound (S : ℕ → R) (n : ℕ) (a : ℝ)
    (hS : ∀ i < n, ‖S i‖ ≤ 1+a) :
    ‖ordered S n‖ ≤ Real.exp (n * a) := by
  induction n generalizing S with
  | zero => simp [ordered]
  | succ n ih =>
    rw [ordered, Nat.cast_succ, add_mul, one_mul, Real.exp_add, mul_comm (Real.exp _)]
    have h₁ : ‖S 0‖ ≤ Real.exp a := (hS 0 (by omega)).trans (by
      simpa [add_comm] using Real.add_one_le_exp a)
    have h₂ := ih (fun i => S (i+1)) (fun i hi => hS _ (by omega))
    exact (norm_mul_le _ _).trans (mul_le_mul h₁ h₂ (norm_nonneg _) (Real.exp_pos _).le)

def localError (L : ℕ) (K C z : ℝ) : ℝ := 4 * Real.exp (4*K) * C * z^L

theorem active_endpoint (S E : ℕ → R) (m : ℕ) (hL : 4 ≤ L) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hw : 0 < w) (hwz : w ≤ z) (hz : z ≤ 1) (hx : w^4 ≤ xh)
    (hm : (m : ℝ)*xh ≤ 4) (hE : E m = 1)
    (hS : ∀ i < m, ‖S i‖ ≤ 1+K*xh)
    (hd : ∀ i < m, ‖E i - S i * E (i+1)‖ ≤ C*w^(2*L)) :
    ‖E 0 - ordered S m‖ ≤ localError L K C z := by
  have hx' : 0 < xh := lt_of_lt_of_le (by positivity) hx
  have hb : ∀ i < m, ‖ordered S i‖ ≤ Real.exp (4*K) := by
    intro i hi
    refine (ordered_exp_bound S i (K*xh) (fun j hj => hS _ (by omega))).trans ?_
    apply Real.exp_le_exp.mpr
    rw [mul_left_comm, mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) hx'.le).trans hm) hK
  have hg : w^(2*L) ≤ z^L * xh := (div_le_iff₀ hx').mp (grid_power hL hw hwz hz hx)
  have hz' := hw.trans_le hwz
  refine (grid_defect S E m (Real.exp_pos _).le hE hb hd).trans ?_
  calc
    _ ≤ m * (Real.exp (4*K) * (C * (z^L * xh))) := by gcongr
    _ = (m * xh) * (Real.exp (4*K) * C * z^L) := by ring
    _ ≤ 4 * (Real.exp (4*K) * C * z^L) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by unfold localError; ring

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
    ‖E 0 - ordered S J‖ ≤ localError L K C z := by
  have hxp : 0 < xh := lt_of_lt_of_le (by positivity) hx
  let m := ⌈2 / xh⌉₊
  have hm : m ≤ J := Nat.ceil_le.mpr ((div_le_iff₀ hxp).mpr hJ)
  have hlo : 2 ≤ (m : ℝ)*xh := (div_le_iff₀ hxp).mp (Nat.le_ceil _)
  have hhi : (m : ℝ)*xh ≤ 4 := by
    calc
      _ ≤ (2/xh + 1)*xh := mul_le_mul_of_nonneg_right
        (Nat.ceil_lt_add_one (show 0 ≤ 2/xh by positivity)).le hxp.le
      _ ≤ 4 := by rw [add_mul, div_mul_cancel₀ _ hxp.ne', one_mul]; linarith
  have hout : ∀ i, m ≤ i → i < J → S i = 1 := by
    intro i hi hi'
    exact h.trivial _ hi' (hlo.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hxp.le))
  rw [ordered_truncate S m hm hout]
  exact active_endpoint S E m hL hK hC hw hwz hz hx hhi (h.outside _ hlo)
    (fun i hi => h.seed i (hi.trans_le hm)) (fun i hi => h.translation i (hi.trans_le hm))

/-- Time step used by lines 3 and 7. -/
def spacing (k : ℕ) (ν w : ℝ) : ℝ := w^k * (1/(1+ν)+w)

theorem spacing_bounds {k : ℕ} {ν : ℝ} (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hw : 0 < w) (hw' : w ≤ 1) :
    w^4 ≤ spacing k ν w ∧ spacing k ν w ≤ 2 := by
  unfold spacing
  constructor
  · rcases hk with rfl | ⟨rfl, rfl⟩
    · rw [pow_one]
      calc
        w^4 ≤ w^2 := pow_le_pow_of_le_one hw.le hw' (by decide)
        _ = w*w := pow_two _
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hw.le
    · simp only [add_zero, div_one]
      exact le_mul_of_one_le_right (by positivity) (by linarith)
  · have h₁ : 1/(1+ν) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hw.le hw')).trans (by linarith)

theorem sample_endpoint {k j : ℕ} {ν : ℝ} (S E : ℕ → R)
    (hL : 4 ≤ L) (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hj : 0 < j) (hj' : j < 2*L) (hK : 0 ≤ K) (hC : 0 ≤ C) (hz : 0 < z) (hz' : z ≤ 1)
    (h : Local (steps L k z) (spacing k ν (scale L j z)) K
      (C*(scale L j z)^(2*L)) S E) :
    ‖E 0 - ordered S (steps L k z)‖ ≤ localError L K C z := by
  obtain ⟨hlo,hhi⟩ := scale_bounds hz hj hj'
  have hl : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hw : 0 < scale L j z := lt_of_lt_of_le (by positivity) hlo
  obtain ⟨hx,hx'⟩ := spacing_bounds hk hν hw (hhi.trans hz')
  have hJ : 2 ≤ (steps L k z : ℝ) * spacing k ν (scale L j z) := by
    have hs := grid_starts hz hν hj hj' k (e := 1) le_rfl
    rw [spacing, ← mul_assoc]
    linarith
  exact grid_endpoint S E hL hK hC hw hhi hz' hx hx' hJ h

end FourierSchur.FreeWords

end
end

-- Free Words Perturbation
section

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
    ‖gi‖ ≤ 6 ∧ ‖gi-qi‖ ≤ 18*δ := by
  have h : gi-qi = qi*(q-g)*gi := by
    rw [mul_sub, hqi, sub_mul, one_mul, mul_assoc, hgi, mul_one]
  have h0 := (norm_nonneg _).trans he
  have h₁ : ‖qi*(q-g)‖ ≤ 3*δ := by
    rw [norm_sub_rev] at he
    exact (norm_mul_le _ _).trans (mul_le_mul hi he (norm_nonneg _) (by norm_num))
  have h₂ : ‖gi-qi‖ ≤ (3*δ)*‖gi‖ := by
    rw [h]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  have h₃ : ‖gi‖ ≤ 6 := by
    have h₅ : ‖gi‖ ≤ ‖gi-qi‖ + ‖qi‖ := by simpa using norm_add_le (gi-qi) qi
    have h₆ : 3*δ*‖gi‖ ≤ (1/2)*‖gi‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  exact ⟨h₃, h₂.trans ((mul_le_mul_of_nonneg_left h₃ (by positivity)).trans (by linarith))⟩

theorem signed_error (q qi g gi : R) (hqi : qi*q = 1) (hgi : g*gi = 1)
    (hq : ‖q‖ ≤ 3) (hi : ‖qi‖ ≤ 3) (he : ‖g-q‖ ≤ δ) (hδ : δ ≤ 1/6) (j : ℕ) :
    let S := if (j+1)%2 = 0 then gi else g
    let T := if (j+1)%2 = 0 then qi else q
    ‖S‖ ≤ 6 ∧ ‖T‖ ≤ 6 ∧ ‖S-T‖ ≤ 18*δ := by
  have h0 := (norm_nonneg _).trans he
  dsimp only
  split
  · obtain ⟨h₁,h₂⟩ := inverse_error q qi g gi hqi hgi hi he hδ
    exact ⟨h₁, by linarith, h₂⟩
  · have ht : ‖g‖ ≤ ‖g-q‖ + ‖q‖ := by simpa using norm_add_le (g-q) q
    exact ⟨by linarith, by linarith, by linarith⟩

variable [NormOneClass R]

theorem ordered_norm_le (f : ℕ → R) (n : ℕ) (hf : ∀ i < n, ‖f i‖ ≤ 6) :
    ‖ordered f n‖ ≤ 6^n := by
  induction n generalizing f with
  | zero => simp [ordered]
  | succ n ih =>
    rw [ordered, pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (hf 0 (by omega))
      (ih _ (fun i hi => hf _ (by omega))) (norm_nonneg _) (by norm_num))

theorem ordered_error (f g : ℕ → R) (n : ℕ) (hδ : 0 ≤ δ)
    (h : ∀ i < n, ‖f i‖ ≤ 6 ∧ ‖g i‖ ≤ 6 ∧ ‖f i-g i‖ ≤ δ) :
    ‖ordered f n - ordered g n‖ ≤ n * 6^n * δ := by
  induction n generalizing f g with
  | zero => simp [ordered]
  | succ n ih =>
    let F := fun i => f (i+1)
    let G := fun i => g (i+1)
    have ht : ∀ i < n, ‖F i‖ ≤ 6 ∧ ‖G i‖ ≤ 6 ∧ ‖F i - G i‖ ≤ δ :=
      fun i hi => h _ (by omega)
    have he : ordered f (n+1) - ordered g (n+1) =
        f 0 * (ordered F n - ordered G n) + (f 0 - g 0) * ordered G n := by
      rw [ordered, ordered, mul_sub, sub_mul]
      unfold F G
      abel
    rw [he]
    have h0 := h 0 (by omega)
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul h0.1 (ih F G ht) (norm_nonneg _) (by norm_num)))
      ((norm_mul_le _ _).trans (mul_le_mul h0.2.2
        (ordered_norm_le G n (fun i hi => (ht i hi).2.1)) (norm_nonneg _) hδ))).trans ?_)
    rw [Nat.cast_succ, pow_succ]
    nlinarith [show 0 ≤ (6:ℝ)^n * δ by positivity]

theorem signed_ordered_error (q qi g gi : ℕ → R) (n : ℕ)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1/6)
    (h : ∀ i < n, qi i * q i = 1 ∧ g i * gi i = 1 ∧
      ‖q i‖ ≤ 3 ∧ ‖qi i‖ ≤ 3 ∧ ‖g i - q i‖ ≤ δ) :
    ‖ordered (fun i => if (i+1)%2 = 0 then gi i else g i) n -
      ordered (fun i => if (i+1)%2 = 0 then qi i else q i) n‖ ≤
      n * 6^n * (18*δ) := by
  apply ordered_error _ _ _ (by positivity)
  intro i hi
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h i hi
  exact signed_error _ _ _ _ h₁ h₂ h₃ h₄ h₅ hd i

end FourierSchur.FreeWords

end
end

-- Free Words Translation
section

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

theorem atNil_one (y : R) (hn : 0 < N) : atNil N y 1 = 1 := by
  rw [atNil, sum_eq_single_of_mem 0 (mem_range.mpr hn)]
  · simp
  · intro i _ hi
    rw [coeff_one, if_neg hi, zero_smul]

theorem atNil_mul (y : R) (hy : y^N = 0) (p q : PowerSeries ℂ) :
    atNil N y (p*q) = atNil N y p * atNil N y q := by
  let s := range N ×ˢ range N
  let F (a : ℕ × ℕ) := (coeff a.1 p • y^a.1) * (coeff a.2 q • y^a.2)
  have he (i : ℕ) (hi : i ∈ range N) : coeff i (p*q) • y^i =
      ∑ a ∈ s, if a.1+a.2 = i then F a else 0 := by
    have ht : antidiagonal i = s.filter (fun a => a.1+a.2 = i) := by
      ext ⟨j,k⟩
      simp only [s, mem_filter, mem_product, mem_range, mem_antidiagonal] at *
      omega
    rw [coeff_mul, sum_smul, ← sum_filter, ← ht]
    refine sum_congr rfl fun a ha => ?_
    unfold F
    rw [smul_mul_smul_comm, ← pow_add, mem_antidiagonal.mp ha]
  unfold atNil
  rw [sum_congr rfl he, sum_comm, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← sum_product' _ _ (fun i j => (coeff i p • y^i) * (coeff j q • y^j))]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_ite_eq]
  split
  · rfl
  · rename_i h
    have hn : N ≤ a.1+a.2 := le_of_not_gt (mt mem_range.mpr h)
    rw [smul_mul_smul_comm, ← pow_add, pow_eq_zero_of_le hn hy, smul_zero]

def expTail : PowerSeries ℂ := PowerSeries.mk fun i => ((i+1).factorial : ℂ)⁻¹

def chi : PowerSeries ℂ := invOfUnit expTail 1

theorem expTail_one : constantCoeff expTail = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, expTail, coeff_mk]
  norm_num

theorem expTail_chi : expTail * chi = 1 := by
  exact mul_invOfUnit _ 1 expTail_one

def translation (N : ℕ) (y : R) : R :=
  ∑ i ∈ range (N+1), (i.factorial : ℂ)⁻¹ • y^i

theorem translation_sub (y : R) : translation N y - 1 = atNil N y expTail * y := by
  rw [translation, sum_range_succ', atNil, Finset.sum_mul]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_right,
    expTail, coeff_mk, pow_succ, smul_mul_assoc]

theorem nilpotent_chi (y : R) (hn : 0 < N) (hy : y^N = 0) :
    atNil N y expTail * atNil N y chi = 1 := by
  rw [← atNil_mul y hy, expTail_chi, atNil_one y hn]

/-- In (G.3), take y=hDₓ, v=E and b=xhAE. The differential relation
y v=χ(y)b implies the matching translation through all retained powers. -/
theorem matched_translation {V : Type*} [AddCommGroup V] [Module ℂ V]
    (y : Module.End ℂ V) (hn : 0 < N) (hy : y^N = 0)
    (v b : V) (h : y v = (atNil N y chi) b) :
    (translation N y) v - v = b := by
  change (translation N y - 1) v = b
  rw [translation_sub, Module.End.mul_apply, h, ← Module.End.mul_apply,
    nilpotent_chi y hn hy, Module.End.one_apply]

end FourierSchur.FreeWords

end
end

-- Free Words Grading
section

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
    grade (MonoidAlgebra.single w z) = monomial w.length (MonoidAlgebra.single w z) := by
  rw [grade, MonoidAlgebra.lift_single]
  apply PowerSeries.ext
  intro n
  rw [coeff_smul]
  change z • coeff n (monomial w.length (MonoidAlgebra.single w (1 : ℂ))) = _
  rw [coeff_monomial, coeff_monomial]
  split <;> simp

theorem coeff_grade (f : Poly ι) (n : ℕ) (w : FreeMonoid ι) :
    (coeff n (grade f)).coeff w = if n = w.length then f.coeff w else 0 := by
  classical
  induction f using MonoidAlgebra.induction_on with
  | of v =>
    change (coeff n (grade (MonoidAlgebra.single v (1 : ℂ)))).coeff w =
      if n = w.length then (MonoidAlgebra.single v (1 : ℂ)).coeff w else 0
    rw [grade_single, coeff_monomial]
    by_cases h : v = w
    · subst v
      split <;> simp
    · split <;> simp [h]
  | add x y hx hy =>
    rw [map_add, map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy,
      MonoidAlgebra.coeff_add, Finsupp.add_apply]
    split <;> simp
  | smul z x hx =>
    rw [map_smul, coeff_smul, MonoidAlgebra.coeff_smul_apply, hx,
      MonoidAlgebra.coeff_smul_apply]
    split <;> simp

/-- Truncation on the free associative algebra, with no new letters. -/
def truncate (L : ℕ) (f : Poly ι) : Poly ι :=
  MonoidAlgebra.ofCoeff (f.coeff.filter fun w => w.length ≤ L)

@[simp]
theorem coeff_truncate (f : Poly ι) (w : FreeMonoid ι) :
    (truncate L f).coeff w = if w.length ≤ L then f.coeff w else 0 := by
  rw [truncate, MonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]

theorem grade_truncate (f : Poly ι) (n : ℕ) :
    coeff n (grade (truncate L f)) = if n ≤ L then coeff n (grade f) else 0 := by
  apply MonoidAlgebra.coeff_injective
  ext w
  rw [coeff_grade, coeff_truncate]
  by_cases h : n = w.length
  · subst n
    by_cases hw : w.length ≤ L <;> simp [hw, coeff_grade]
  · by_cases hn : n ≤ L <;> simp [h, hn, coeff_grade]

theorem truncate_eq {f g : Poly ι} :
    truncate L f = truncate L g ↔ ∀ n ≤ L, coeff n (grade f) = coeff n (grade g) := by
  constructor
  · intro h n hn
    have hc := congrArg (fun x => coeff n (grade x)) h
    simpa only [grade_truncate, if_pos hn] using hc
  · intro h
    apply MonoidAlgebra.coeff_injective
    ext w
    rw [coeff_truncate, coeff_truncate]
    split
    · rename_i hw
      have hc := congrArg (fun x : Poly ι => x.coeff w) (h w.length hw)
      simpa [coeff_grade] using hc
    · rfl

@[simp]
theorem truncate_truncate (f : Poly ι) : truncate L (truncate L f) = truncate L f := by
  rw [truncate_eq]
  exact fun n hn => (grade_truncate f n).trans (if_pos hn)

theorem truncate_mul (f g : Poly ι) :
    truncate L (truncate L f * truncate L g) = truncate L (f*g) := by
  rw [truncate_eq]
  intro n hn
  rw [map_mul grade, map_mul grade, coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have he := mem_antidiagonal.mp hp
  rw [grade_truncate, grade_truncate, if_pos (show p.1 ≤ L by omega),
    if_pos (show p.2 ≤ L by omega)]

/-- Exactly the sum in the first display of §G.1. -/
def wordNorm (L : ℕ) (ρ : ℝ) (f : Poly ι) : ℝ :=
  ∑ w ∈ f.coeff.support with w.length ≤ L, ‖f.coeff w‖ * ρ^w.length

theorem mass_grade (f : Poly ι) (n : ℕ) :
    mass (coeff n (grade f)) = ∑ w ∈ f.coeff.support, if n = w.length then ‖f.coeff w‖ else 0 := by
  have hs : (coeff n (grade f)).coeff.support ⊆ f.coeff.support := by
    intro w
    contrapose!
    simp only [Finsupp.notMem_support_iff, coeff_grade]
    intro hw
    simp [hw]
  rw [mass_eq_sum _ hs]
  refine sum_congr rfl fun w _ => ?_
  rw [coeff_grade]
  split <;> simp

theorem weight_grade (f : Poly ι) : weight L ρ (grade f) = wordNorm L ρ f := by
  simp only [weight, mass_grade, Finset.mul_sum, mul_ite, mul_zero]
  rw [sum_comm, wordNorm, sum_filter]
  refine sum_congr rfl fun w _ => ?_
  simp only [sum_ite_eq', mem_range, Nat.lt_succ_iff, mul_comm]

@[simp]
theorem wordNorm_truncate (f : Poly ι) : wordNorm L ρ (truncate L f) = wordNorm L ρ f := by
  rw [← weight_grade, ← weight_grade, weight, weight]
  refine sum_congr rfl fun n hn => ?_
  rw [grade_truncate, if_pos (Nat.le_of_lt_succ (mem_range.mp hn))]

theorem wordNorm_mul (hρ : 0 ≤ ρ) (f g : Poly ι) :
    wordNorm L ρ (truncate L (f * g)) ≤ wordNorm L ρ f * wordNorm L ρ g := by
  rw [wordNorm_truncate, ← weight_grade, ← weight_grade, ← weight_grade, map_mul]
  exact weight_mul hρ _ _

end FourierSchur.FreeWords

end
end

-- Free Words Jet
section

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

theorem cut_surjective (L : ℕ) : Function.Surjective (cut (ι := ι) L) := by
  exact RingCon.mkₐ_surjective (truncCon ι L)

theorem cut_eq {u v : Series ι} :
    cut L u = cut L v ↔ ∀ i ≤ L, coeff i u = coeff i v := by
  exact (truncCon ι L).eq

def jetMass (ρ : ℝ) : Jet ι L → ℝ :=
  Quotient.lift (s := (truncCon ι L).toSetoid) (weight L ρ) (by
    intro u v h
    refine sum_congr rfl fun i hi => ?_
    have he : coeff i u = coeff i v := h i (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [he])

@[simp]
theorem jetMass_cut (u : Series ι) :
    jetMass ρ (cut L u) = weight L ρ u := by
  rfl

theorem weight_eq_zero (hρ : 0 < ρ) (u : Series ι) :
    weight L ρ u = 0 ↔ cut L u = 0 := by
  constructor
  · intro h
    rw [← map_zero (cut L), cut_eq]
    intro i hi
    have he : ρ^i * mass (coeff i u) ≤ weight L ρ u := by
      refine single_le_sum (f := fun i => ρ^i * mass (coeff i u)) ?_ (mem_range.mpr (Nat.lt_succ_of_le hi))
      exact fun j _ => mul_nonneg (pow_nonneg hρ.le j) (mass_nonneg _)
    rw [map_zero, ← mass_eq_zero]
    exact le_antisymm (nonpos_of_mul_nonpos_right (he.trans h.le) (pow_pos hρ i)) (mass_nonneg _)
  · intro h
    rw [← jetMass_cut, h]
    exact weight_zero (ι := ι) (L := L) (ρ := ρ)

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
    coeff i (degree u) = i • coeff i u := by
  exact coeff_mk i (fun n => n • coeff n u)

theorem weight_degree (hρ : 0 ≤ ρ) (u : Series ι) :
    weight L ρ (degree u) ≤ L * weight L ρ u := by
  rw [weight, weight, Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [coeff_degree, mass_nsmul, mul_left_comm]
  have hi' : (i : ℝ) ≤ L := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
  exact mul_le_mul_of_nonneg_right hi' (mul_nonneg (pow_nonneg hρ _) (mass_nonneg _))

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
    jetDegree (cut L u) = cut L (degree u) := by
  rfl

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
      20 * L * weight L ρ (v-u) := by
  rcases hρ.eq_or_lt with h|hρ
  · subst ρ
    simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, sum_const_zero]
    exact mul_nonneg (by positivity) (weight_nonneg le_rfl _)
  let _ := jetNormedRing ι L hρ
  have hD : ∀ a : Jet ι L, ‖jetDegree a‖ ≤ L * ‖a‖ := by
    intro a
    obtain ⟨x, rfl⟩ := cut_surjective L a
    exact weight_degree hρ.le x
  have hu₀ : cut L ui * cut L u = 1 := by rwa [← map_mul]
  have hv₀ : cut L v * cut L vi = 1 := by rwa [← map_mul]
  have hdu₀ : jetDegree (cut L u) = cut L du * cut L u := by
    rw [jetDegree_cut, ← map_mul, cut_eq]
    intro i hi
    rw [coeff_degree, hdu i hi]
  have hdv₀ : jetDegree (cut L v) = cut L dv * cut L v := by
    rw [jetDegree_cut, ← map_mul, cut_eq]
    intro i hi
    rw [coeff_degree, hdv i hi]
  have hur₀ : cut L u * cut L ui = 1 := by rwa [← map_mul]
  have hb := Pulse.logarithmic_defect jetDegree hD (cut L u) (cut L v) (cut L ui) (cut L vi)
    hu₀ hv₀ hu' hui he
  rw [hdu₀, hdv₀, mul_assoc, mul_assoc, hur₀, hv₀, mul_one, mul_one] at hb
  change weight L ρ (dv-du) ≤ 20 * L * weight L ρ (v-u) at hb
  refine le_trans ?_ hb
  rw [weight, sum_range_succ']
  simp only [map_sub]
  exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hρ.le _) (mass_nonneg _))

theorem logarithmic (hρ : 0 ≤ ρ) (u v ui vi du dv : Series ι)
    (hu : ui*u = 1) (hv : v*vi = 1)
    (hu' : weight L ρ u ≤ 2) (hui : weight L ρ ui ≤ 2)
    (he : weight L ρ (v-u) ≤ 1/4)
    (hdu : ∀ i ≤ L, coeff i (du*u) = i • coeff i u)
    (hdv : ∀ i ≤ L, coeff i (dv*v) = i • coeff i v) :
    ∑ i ∈ range L, ρ^(i+1) * mass (coeff (i+1) dv - coeff (i+1) du) ≤
      20 * L * weight L ρ (v-u) := by
  exact logarithmic_cut hρ u v ui vi du dv (by rw [hu, map_one])
    (by rw [mul_eq_one_symm hu, map_one]) (by rw [hv, map_one]) hu' hui he hdu hdv

end FourierSchur.FreeWords

end
end

-- Free Words Tail
section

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

theorem budget_nonneg (hρ : 0 ≤ ρ) (p : PowerSeries R) : 0 ≤ budget N ρ p := by
  exact sum_nonneg fun i _ => mul_nonneg (pow_nonneg hρ i) (norm_nonneg _)

theorem budget_add (hρ : 0 ≤ ρ) (p q : PowerSeries R) :
    budget N ρ (p+q) ≤ budget N ρ p + budget N ρ q := by
  simp only [budget, ← sum_add_distrib, ← mul_add, map_add]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hρ i)

theorem budget_sub (hρ : 0 ≤ ρ) (p q : PowerSeries R) :
    budget N ρ (p-q) ≤ budget N ρ p + budget N ρ q := by
  simpa [budget, sub_eq_add_neg] using budget_add (N := N) hρ p (-q)

theorem budget_mul (hρ : 0 ≤ ρ) (p q : PowerSeries R) :
    budget N ρ (p*q) ≤ budget N ρ p * budget N ρ q := by
  let F := fun (a : PowerSeries R) n => ρ^n * ‖coeff n a‖
  have hF (a : PowerSeries R) (n : ℕ) : 0 ≤ F a n :=
    mul_nonneg (pow_nonneg hρ _) (norm_nonneg _)
  refine le_trans ?_ (triangle_sum N _ _ (hF p) (hF q))
  unfold budget
  refine sum_le_sum fun n _ => ?_
  rw [coeff_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hρ n)).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  refine (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (pow_nonneg hρ n)).trans ?_
  rw [← mem_antidiagonal.mp hi, pow_add]
  exact le_of_eq (mul_mul_mul_comm _ _ _ _)

@[simp]
theorem budget_const (a : R) : budget N ρ (C a) = ‖a‖ := by
  rw [budget, sum_range_succ']
  simp [coeff_C]

@[simp]
theorem budget_one [NormOneClass R] : budget N ρ (1 : PowerSeries R) = 1 := by
  rw [← map_one (C : R →+* PowerSeries R), budget_const, norm_one]

theorem budget_constantCoeff (hρ : 0 ≤ ρ) (p : PowerSeries R) :
    ‖constantCoeff p‖ ≤ budget N ρ p := by
  rw [budget, sum_range_succ', pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply]
  exact le_add_of_nonneg_left (sum_nonneg fun i _ => mul_nonneg (pow_nonneg hρ _) (norm_nonneg _))

variable [NormOneClass R]

theorem budget_endpoint (hρ : 0 ≤ ρ) {p : PowerSeries R} (hp : budget N ρ (1-p) ≤ 1/2) :
    budget N ρ p ≤ 3/2 := by
  have hh := budget_sub (N := N) hρ 1 (1-p)
  rw [sub_sub_cancel, budget_one] at hh
  linarith

theorem budget_inverse (hρ : 0 ≤ ρ) {p q : PowerSeries R} (hq : p*q = 1)
    (hp : budget N ρ (1-p) ≤ 1/2) : budget N ρ q ≤ 2 := by
  have he : 1 + (1-p)*q = q := by rw [sub_mul, one_mul, hq]; abel
  have hh := (budget_add (N := N) hρ 1 ((1-p)*q)).trans
    (add_le_add le_rfl ((budget_mul hρ _ _).trans
      (mul_le_mul_of_nonneg_right hp (budget_nonneg hρ _))))
  rw [he, budget_one] at hh
  linarith

theorem budget_ratio (hρ : 0 ≤ ρ) {a b bi : PowerSeries R}
    (hb : b*bi = 1) (ha : budget N ρ (1-a) ≤ 1/2) (hb' : budget N ρ (1-b) ≤ 1/2) :
    budget N ρ (a*bi) ≤ 3 := by
  refine (budget_mul hρ _ _).trans ?_
  have h := mul_le_mul (budget_endpoint hρ ha) (budget_inverse hρ hb hb')
    (budget_nonneg hρ _) (by norm_num)
  exact h.trans (by norm_num)

theorem budget_ordered (hρ : 0 ≤ ρ) (f : ℕ → PowerSeries R) (n : ℕ) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ i < n, budget N ρ (f i) ≤ M) :
    budget N ρ (ordered f n) ≤ M^n := by
  induction n generalizing f with
  | zero => simp [ordered]
  | succ n ih =>
    rw [ordered, pow_succ']
    refine (budget_mul hρ _ _).trans (mul_le_mul (hf 0 (by omega)) ?_ (budget_nonneg hρ _) hM)
    exact ih _ (fun i hi => hf _ (by omega))

variable [NormedAlgebra ℂ R]

omit [NormOneClass R] in
theorem budget_dilate (hρ : 0 ≤ ρ) (p : PowerSeries R) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    budget N ρ (dilate c p) ≤ budget N ρ p := by
  unfold budget
  refine sum_le_sum fun i _ => ?_
  rw [coeff_dilate, norm_smul, norm_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hc)) (pow_nonneg hρ i)

theorem node_norm (L : ℕ) (t : ℝ) : ‖node L t‖ ≤ 1 := by
  rw [node, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)

theorem budget_extrapolate (hρ : 0 ≤ ρ) (q : PowerSeries R) (u : Rˣ)
    (hq : budget N ρ q ≤ 3) (hi : budget N ρ (invOfUnit q u) ≤ 3) :
    budget N ρ (extrapolate q u L) ≤ 3^(2*L-1) := by
  apply budget_ordered hρ _ _ (by norm_num)
  intro j _
  refine (budget_dilate hρ _ (node_norm _ _)).trans ?_
  split <;> assumption

/-- Explicit exponential factor for the exact, signed Q-word. -/
theorem extrapolate_tail (hL : 0 < L) (hρ : 0 < ρ) {z : ℂ} (hz : ‖z‖ ≤ ρ)
    (q : PowerSeries R) (u : Rˣ) (h : constantCoeff q = u)
    (hq : budget N ρ q ≤ 3) (hi : budget N ρ (invOfUnit q u) ≤ 3) :
    ‖(∑ j ∈ range (N+1), z^j • coeff j (extrapolate q u L)) - (u : R)‖ ≤
      (‖z‖ / ρ)^L * (3^(2*L-1)+3) := by
  have ht := weighted_tail _ (extrapolate_matches q u h hL) hρ hz (range (N+1))
  have hc : ∑ j ∈ range (N+1), z^j • coeff j (C (u : R)) = (u : R) := by
    rw [sum_range_succ']
    simp [coeff_C]
  simp only [map_sub, smul_sub, sum_sub_distrib, hc] at ht
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp only [← map_sub]
  refine (budget_sub (N := N) hρ.le (extrapolate q u L) (C (u : R))).trans (add_le_add
    (budget_extrapolate hρ.le q u hq hi) ?_)
  rw [budget_const, ← h]
  exact (budget_constantCoeff hρ.le q).trans hq

/-- Both hypotheses on Q in `extrapolate_tail` follow directly from
the two endpoint bounds; no bound on the inverse of Q is assumed. -/
theorem ratio_tail (hL : 0 < L) (hρ : 0 < ρ) {z : ℂ} (hz : ‖z‖ ≤ ρ)
    (a b ai bi : PowerSeries R) (ha : a*ai = 1) (hb : b*bi = 1) (hbi : bi*b = 1)
    (h₁ : budget N ρ (1-a) ≤ 1/2) (h₀ : budget N ρ (1-b) ≤ 1/2)
    (u : Rˣ) (h : constantCoeff (a*bi) = u) :
    ‖(∑ j ∈ range (N+1), z^j • coeff j (extrapolate (a*bi) u L)) - (u : R)‖ ≤
      (‖z‖ / ρ)^L * (3^(2*L-1)+3) := by
  have hi : invOfUnit (a*bi) u = b*ai := by
    refine left_inv_eq_right_inv (invOfUnit_mul _ _ h) ?_
    rw [mul_assoc, ← mul_assoc bi, hbi, one_mul, ha]
  apply extrapolate_tail hL hρ hz _ u h (budget_ratio hρ.le hb h₁ h₀)
  rw [hi]
  exact budget_ratio hρ.le ha h₀ h₁

end FourierSchur.FreeWords

end
end

-- Grid Symbol
section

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
    ‖a t‖ ≤ C := by simpa using h.bound 0 (by omega) t ht

theorem Profile.mono (h : Profile N B flat C a) (hn : n ≤ N)
    (hflat : flat' → flat) : Profile n B flat' C a :=
  ⟨h.smooth.of_le (by exact_mod_cast hn), fun h' => h.zero (hflat h'), h.nonneg,
    fun p hp => h.bound p (hp.trans hn)⟩

theorem Profile.smul (h : Profile N B flat C a) (z : ℂ) :
    Profile N B flat (‖z‖*C) (fun t => z * a t) := by
  refine ⟨contDiff_const.mul h.smooth, ?_, mul_nonneg (norm_nonneg _) h.nonneg, ?_⟩
  · intro hf t ht
    rw [h.zero hf t ht, mul_zero]
  intro p hp t ht
  rw [iteratedDeriv_const_mul_field, norm_mul, mul_assoc, mul_assoc, ← mul_assoc C]
  exact mul_le_mul_of_nonneg_left (h.bound p hp t ht) (norm_nonneg _)

theorem Profile.mul (ha : Profile N B flat C a) (hb : Profile N B flat' D b) (hB : 0 ≤ B) :
    Profile N B (flat ∨ flat') ((N+1:ℝ)*C*D) (a*b) := by
  have hC := ha.nonneg
  have hD := hb.nonneg
  refine ⟨ha.smooth.mul hb.smooth, ?_, by positivity, ?_⟩
  · rintro (h|h) t ht
    · simp [ha.zero h t ht]
    · simp [hb.zero h t ht]
  intro p hp t ht
  have h₁ : ContDiffAt ℝ p a t := (ha.smooth.of_le (by exact_mod_cast hp)).contDiffAt
  have h₂ : ContDiffAt ℝ p b t := (hb.smooth.of_le (by exact_mod_cast hp)).contDiffAt
  rw [iteratedDeriv_mul h₁ h₂]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := ∑ _i ∈ range (p+1), C*D*p.factorial*B^p)
  · refine sum_le_sum fun i hi => ?_
    have hip : i ≤ p := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have hfact : (p.choose i:ℝ) * i.factorial * (p-i).factorial = p.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hip
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (ha.bound _ (hip.trans hp) t ht)
      (Nat.cast_nonneg _)) (hb.bound (p-i) (by omega) t ht) (norm_nonneg _) (by positivity)).trans ?_
    have he : B^i * B^(p-i) = B^p := by rw [← pow_add,Nat.add_sub_of_le hip]
    exact le_of_eq (by
      calc
        _ = C*D*((p.choose i:ℝ)*i.factorial*(p-i).factorial)*(B^i * B^(p-i)) := by ring
        _ = _ := by rw [hfact,he])
  · rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hp) (1:ℝ))
      (by positivity : 0 ≤ C*D*p.factorial*B^p)).trans (le_of_eq (by ring))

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

theorem Expansion.nonneg (hf : Expansion N B r n flat C f) (hr : 0 ≤ r) : 0 ≤ C := by
  induction hf with
  | zero => exact le_rfl
  | one _ _ h => exact mul_nonneg h.nonneg (pow_nonneg hr _)
  | add _ _ ih ig => exact add_nonneg ih ig
  | weaken _ h ih => exact ih.trans h

theorem Expansion.mono (hf : Expansion N B r n flat C f)
    (hn : n ≤ n') (hflat : flat' → flat) (hC : C ≤ C') :
    Expansion N B r n' flat' C' f := by
  apply Expansion.weaken _ hC
  clear hC
  induction hf with
  | zero => exact .zero
  | one hu hm ha => exact .one hu (hm.trans hn) (ha.mono le_rfl hflat)
  | add _ _ ih ig => exact ih.add ig
  | weaken _ h ih => exact ih.weaken h

theorem Expansion.radius (hf : Expansion N B r n flat C f) (hr : 0 ≤ r') (hr' : r' ≤ r) :
    Expansion N B r' n flat C f := by
  induction hf with
  | zero => exact .zero
  | @one a m j u c hu hm ha =>
    exact (Expansion.one hu hm ha).weaken (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr hr' _) ha.nonneg)
  | add _ _ ih ig => exact ih.add ig
  | weaken _ h ih => exact ih.weaken h

theorem Expansion.smul (hf : Expansion N B r n flat C f) (z : ℂ) :
    Expansion N B r n flat (‖z‖*C) (z • f) := by
  induction hf with
  | zero => rw [mul_zero,smul_zero]; exact .zero
  | @one a m j u c hu hm ha =>
    have he : z • atom a m j u = atom (fun t => z*a t) m j u := by
      funext t θ w
      simp only [atom,Pi.smul_apply,smul_smul]
      congr 1
      ring
    rw [he, ← mul_assoc]
    exact .one hu hm (ha.smul z)
  | add _ _ ih ig =>
    rw [mul_add, smul_add]
    exact ih.add ig
  | weaken _ h ih => exact ih.weaken (mul_le_mul_of_nonneg_left h (norm_nonneg _))

theorem atom_mul (a b : ℝ → ℂ) (m p : ℤ) (j k : ℕ) (u v : Poly ι) :
    atom a m j u * atom b p k v = atom (a*b) (m+p) (j+k) (u*v) := by
  funext t θ w
  simp only [atom, Pi.mul_apply, smul_mul_smul_comm, phase, Int.cast_add, add_mul,
    Complex.exp_add,pow_add]
  congr 1
  ring

theorem Expansion.mul (hf : Expansion N B r n flat C f) (hg : Expansion N B r m flat' D g)
    (hB : 0 ≤ B) (hr : 0 ≤ r) :
    Expansion N B r (n+m) (flat ∨ flat') ((N+1:ℝ)*C*D) (f*g) := by
  induction hf with
  | zero => rw [mul_zero, zero_mul,zero_mul]; exact .zero
  | add _ _ ih ig => rw [mul_add, add_mul, add_mul _ _ g]; exact ih.add ig
  | weaken _ h ih =>
    exact ih.weaken (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity))
      (hg.nonneg hr))
  | @one a q j u c hu hq ha =>
    induction hg with
    | zero => rw [mul_zero, mul_zero]; exact .zero
    | add _ _ ih ig => rw [mul_add, mul_add]; exact ih.add ig
    | weaken _ h ih =>
      have hc := ha.nonneg
      exact ih.weaken (mul_le_mul_of_nonneg_left h (by positivity))
    | @one b p k v d hv hp hb =>
      let S := N - 2*(j+k)
      have h' := (ha.mono (show S ≤ _ by unfold S; omega) id).mul
        (hb.mono (show S ≤ _ by unfold S; omega) id) hB
      rw [atom_mul]
      have hm := (mass_mul u v).trans ((mul_le_mul hu hv (mass_nonneg _) zero_le_one).trans
        (one_mul (1:ℝ)).le)
      refine (Expansion.one hm ((Int.natAbs_add_le _ _).trans (Nat.add_le_add hq hp)) h').weaken ?_
      have hc := ha.nonneg
      have hd := hb.nonneg
      have hs : (S:ℝ) ≤ N := Nat.cast_le.mpr (Nat.sub_le _ _)
      rw [pow_add]
      calc
        _ ≤ ((N:ℝ)+1)*c*d*(r^j*r^k) := by gcongr
        _ = _ := by ring

/-- Seed bound before choosing the auxiliary radius. -/
def Bound (N : ℕ) (B : ℝ) (n : ℕ) (flat : Prop) (C : ℝ) (f : Field ι) : Prop :=
  Expansion N B 1 n flat C f

theorem Bound.zero (N : ℕ) (B : ℝ) (n : ℕ) (flat : Prop) :
    Bound N B n flat 0 (0 : Field ι) := Expansion.zero

theorem Bound.single (a : ℝ → ℂ) (m : ℤ) (j : ℕ) (u : Poly ι)
    (hu : mass u ≤ 1) (hm : m.natAbs ≤ n) (hsm : ContDiff ℝ N a)
    (hz : flat → ∀ t ≤ -1, a t = 0) (hC : 0 ≤ C)
    (h : ∀ p ≤ N, ∀ t ≤ 1, ‖iteratedDeriv p a t‖ ≤ C*p.factorial*B^p) :
    Bound N B n flat C (fun t θ w => (w^j * Complex.exp ((m:ℂ)*Complex.I*θ) * a t) • u) := by
  have ha : Profile N B flat C a := ⟨hsm,hz,hC,h⟩
  have h' : Expansion N B 1 n flat (C*1^j) (atom a m j u) :=
    .one hu hm (ha.mono (Nat.sub_le _ _) id)
  rw [one_pow,mul_one] at h'
  exact h'

theorem Bound.add (hf : Bound N B n flat C f) (hg : Bound N B n flat D g) :
    Bound N B n flat (C+D) (f+g) := Expansion.add hf hg

theorem Bound.mono (hf : Bound N B n flat C f) (hn : n ≤ n') (hflat : flat' → flat)
    (hC : C ≤ C') : Bound N B n' flat' C' f := Expansion.mono hf hn hflat hC

theorem Bound.smul (hf : Bound N B n flat C f) (z : ℂ) :
    Bound N B n flat (‖z‖*C) (z • f) := Expansion.smul hf z

theorem Bound.mul (hf : Bound N B n flat C f) (hg : Bound N B m flat' D g) (hB : 0 ≤ B) :
    Bound N B (n+m) (flat ∨ flat') ((N+1:ℝ)*C*D) (f*g) :=
  Expansion.mul hf hg hB zero_le_one

theorem Bound.sum {α : Type*} (s : Finset α) (F : α → Field ι) (D : α → ℝ)
    (h : ∀ i ∈ s, Bound N B n flat (D i) (F i)) :
    Bound N B n flat (∑ i ∈ s, D i) (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact zero _ _ _ _
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

end FourierSchur.GridSymbol

end
end
