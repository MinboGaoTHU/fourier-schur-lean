import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.UpperLower.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.MetricSpace.Isometry

-- Model
section

/-!
# Binary circuit semantics (Definition 2.1 and equation (2.1))

Wire layouts are permutations of individual wires, never arbitrary permutations
of the computational basis. Each elementary operation is an arbitrary complex
linear unitary on one or two of these wires, acting identically at every value
of the inactive wires. Gates are listed in execution order.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Model

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Space (n : ℕ) := EuclideanSpace ℂ (Bits n)
abbrev UnitaryOn (n : ℕ) := Space n ≃ₗᵢ[ℂ] Space n
abbrev Layout (n k a : ℕ) := Fin k ⊕ Fin a ≃ Fin n
abbrev Blocks (k a : ℕ) := PiLp 2 (fun _ : Bits a => Space k)

variable {n k a : ℕ}

/-- Any ordered choice of distinct active wires can be used. -/
theorem layout_exists (w : Fin k ↪ Fin n) :
    ∃ (s : ℕ) (e : Layout n k s), ∀ i, e (Sum.inl i) = w i := by
  classical
  let c := (Set.range w)ᶜ
  let e := (Equiv.ofInjective w w.injective).sumCongr (Fintype.equivFin c).symm
  exact ⟨Fintype.card c, e.trans (Equiv.Set.sumCompl (Set.range w)), fun _ => rfl⟩

/-- Index first by inactive bits, then by active bits. -/
def splitBits (e : Layout n k a) : Bits n ≃ Σ _ : Bits a, Bits k :=
  (Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm))

theorem splitBits_active (e : Layout n k a) (b : Bits n) (i : Fin k) :
    (splitBits e b).2 i = b (e (Sum.inl i)) := by
  rfl

theorem splitBits_inactive (e : Layout n k a) (b : Bits n) (i : Fin a) :
    (splitBits e b).1 i = b (e (Sum.inr i)) := by
  rfl

def split (e : Layout n k a) : Space n ≃ₗᵢ[ℂ] Blocks k a :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitBits e)).trans
    (LinearIsometryEquiv.piLpCurry ℂ 2 (fun (_ : Bits a) (_ : Bits k) => ℂ))

theorem split_apply (e : Layout n k a) (ψ : Space n) (r : Bits a) (x : Bits k) :
    split e ψ r x = ψ ((splitBits e).symm ⟨r,x⟩) := by
  rfl

/-- A local operation extended by identity on the remaining wires. -/
def extend (e : Layout n k a) (U : UnitaryOn k) : UnitaryOn n :=
  (split e).trans ((LinearIsometryEquiv.piLpCongrRight 2
    (fun _ : Bits a => U)).trans (split e).symm)

theorem extend_block (e : Layout n k a) (U : UnitaryOn k) (ψ : Space n) (r : Bits a) :
    split e (extend e U ψ) r = U (split e ψ r) := by
  simp only [extend, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem extend_symm (e : Layout n k a) (U : UnitaryOn k) :
    extend e U.symm = (extend e U).symm := by
  simp only [extend, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.piLpCongrRight_symm]
  rfl

structure Gate (n : ℕ) where
  active : ℕ
  arity : active = 1 ∨ active = 2
  inactive : ℕ
  wires : Layout n active inactive
  U : UnitaryOn active

def Gate.act (g : Gate n) : UnitaryOn n := extend g.wires g.U

def Gate.dagger (g : Gate n) : Gate n := { g with U := g.U.symm }

theorem Gate.act_dagger (g : Gate n) : g.dagger.act = g.act.symm := by
  exact extend_symm g.wires g.U

abbrev Circuit (n : ℕ) := List (Gate n)

def run : Circuit n → UnitaryOn n
  | [] => .refl ℂ (Space n)
  | g :: gs => g.act.trans (run gs)

def dagger (c : Circuit n) : Circuit n := c.reverse.map Gate.dagger

theorem append_cost (c d : Circuit n) : (c ++ d).length = c.length + d.length := by
  exact List.length_append

theorem dagger_cost (c : Circuit n) : (dagger c).length = c.length := by
  simp [dagger]

theorem run_append (c d : Circuit n) (ψ : Space n) :
    run (c ++ d) ψ = run d (run c ψ) := by
  induction c generalizing ψ with
  | nil => rfl
  | cons g gs ih => exact ih (g.act ψ)

theorem run_dagger (c : Circuit n) : run (dagger c) = (run c).symm := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    change run (List.map Gate.dagger (g :: gs).reverse) = (g.act.trans (run gs)).symm
    rw [List.reverse_cons, List.map_append]
    apply LinearIsometryEquiv.ext
    intro ψ
    rw [run_append]
    change g.dagger.act (run (dagger gs) ψ) = g.act.symm ((run gs).symm ψ)
    rw [Gate.act_dagger, ih]

/-- Put the data in the block indexed by zero and no amplitude elsewhere. -/
def zeroBlock (n a : ℕ) : Space n →ₗᵢ[ℂ] Blocks n a where
  toFun ψ := PiLp.single 2 (fun _ : Fin a => false) ψ
  map_add' _ _ := PiLp.single_add _ _
  map_smul' c ψ := by
    ext r
    by_cases h : r = (fun _ : Fin a => false)
    · subst r
      simp
    · simp [h]
  norm_map' _ := PiLp.norm_single _ _ _ _

def clean (n a : ℕ) : Space n →ₗᵢ[ℂ] Space (n + a) :=
  (split finSumFinEquiv).symm.toLinearIsometry.comp (zeroBlock n a)

theorem clean_block (ψ : Space n) (r : Bits a) :
    split finSumFinEquiv (clean n a ψ) r = if r = (fun _ => false) then ψ else 0 := by
  change split _ ((split finSumFinEquiv).symm (zeroBlock n a ψ)) r = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change (PiLp.single 2 (fun _ : Fin a => false) ψ : Blocks n a) r = _
  simp only [PiLp.single_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The logical domain may itself be a subspace. Input and ideal output are
isometric embeddings of this same domain into the entire physical register. -/
def Implements (c : Circuit n) (input output : E →ₗᵢ[ℂ] Space n) (δ : ℝ) : Prop :=
  ∀ ψ : E, ‖ψ‖ = 1 → ‖run c (input ψ) - output ψ‖ ≤ δ

/-- Equation (2.1), with `C` the promised input subspace. -/
def CleanImplements (c : Circuit (n + a)) (C : Submodule ℂ (Space n))
    (V : C →ₗᵢ[ℂ] Space n) (δ : ℝ) : Prop :=
  Implements c ((clean n a).comp C.subtypeₗᵢ) ((clean n a).comp V) δ

variable {c d : Circuit n} {input middle output : E →ₗᵢ[ℂ] Space n} {δ η : ℝ}

theorem Implements.append (hc : Implements c input middle δ)
    (hd : Implements d middle output η) : Implements (c ++ d) input output (δ + η) := by
  intro ψ hψ
  rw [run_append]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (run d (middle ψ)) _).trans (add_le_add ?_ (hd ψ hψ))
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  exact hc ψ hψ

theorem Implements.reverse (hc : Implements c input output δ) :
    Implements (dagger c) output input δ := by
  intro ψ hψ
  rw [run_dagger, ← LinearIsometryEquiv.norm_map (run c), map_sub,
    LinearIsometryEquiv.apply_symm_apply, norm_sub_rev]
  exact hc ψ hψ

/-- Unit-sphere and operator-norm error bounds agree even on proper subspaces. -/
theorem implements_iff_opNorm (hδ : 0 ≤ δ) :
    Implements c input output δ ↔
    ‖(run c).toContinuousLinearEquiv.toContinuousLinearMap.comp input.toContinuousLinearMap -
      output.toContinuousLinearMap‖ ≤ δ := by
  constructor
  · intro h
    exact ContinuousLinearMap.opNorm_le_of_unit_norm hδ h
  · intro h ψ hψ
    exact ((ContinuousLinearMap.le_opNorm _ ψ).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg ψ))).trans_eq (by rw [hψ, mul_one])

/-- Reversing a clean circuit approximates the inverse on the promised image,
including the requirement that all work bits be zero. -/
theorem CleanImplements.reverse {c : Circuit (n + a)} {C : Submodule ℂ (Space n)}
    {V : C →ₗᵢ[ℂ] Space n} (hc : CleanImplements c C V δ) (ψ : C) (hψ : ‖ψ‖ = 1) :
    ‖run (dagger c) (clean n a (V ψ)) - clean n a ψ‖ ≤ δ := by
  exact Implements.reverse hc ψ hψ

/-- A physical gate budget bounds an explicit list of one- and two-qubit gates. -/
def Within (input output : E →ₗᵢ[ℂ] Space n) (budget δ : ℝ) : Prop :=
  ∃ c : Circuit n, (c.length : ℝ) ≤ budget ∧ Implements c input output δ

variable {b b' : ℝ}

theorem Within.reverse (h : Within input output b δ) : Within output input b δ := by
  obtain ⟨c, hb, hc⟩ := h
  exact ⟨dagger c, by rw [dagger_cost]; exact hb, hc.reverse⟩

theorem Within.append (h : Within input middle b δ) (h' : Within middle output b' η) :
    Within input output (b + b') (δ + η) := by
  obtain ⟨c, hc, h₁⟩ := h
  obtain ⟨d, hd, h₂⟩ := h'
  exact ⟨c ++ d, by rw [append_cost, Nat.cast_add]; exact add_le_add hc hd, h₁.append h₂⟩

theorem Within.mono (h : Within input output b δ) (hb : b ≤ b') (hδ : δ ≤ η) :
    Within input output b' η := by
  obtain ⟨c, hc, h₁⟩ := h
  exact ⟨c, hc.trans hb, fun ψ hψ => (h₁ ψ hψ).trans hδ⟩

theorem Within.refl (input : E →ₗᵢ[ℂ] Space n) : Within input input 0 0 := by
  refine ⟨[], by simp, ?_⟩
  intro ψ _
  change ‖input ψ - input ψ‖ ≤ 0
  simp

/-- Coherent conditional application, defined on all label values. -/
def multiplex (e : Layout n k a) (U : Bits a → UnitaryOn k) : UnitaryOn n :=
  (split e).trans ((LinearIsometryEquiv.piLpCongrRight 2 U).trans (split e).symm)

theorem multiplex_block (e : Layout n k a) (U : Bits a → UnitaryOn k)
    (ψ : Space n) (r : Bits a) :
    split e (multiplex e U ψ) r = U r (split e ψ r) := by
  simp only [multiplex, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem multiplex_single (e : Layout n k a) (U : Bits a → UnitaryOn k)
    (ψ : Space k) (r : Bits a) :
    split e (multiplex e U ((split e).symm (PiLp.single 2 r ψ))) =
      PiLp.single 2 r (U r ψ) := by
  apply PiLp.ext
  intro s
  rw [multiplex_block, LinearIsometryEquiv.apply_symm_apply]
  by_cases h : s = r
  · subst s
    simp
  · simp [h]

theorem extend_clean (U : UnitaryOn k) (ψ : Space k) :
    extend (finSumFinEquiv : Layout (k+a) k a) U (clean k a ψ) = clean k a (U ψ) := by
  apply (split (finSumFinEquiv : Layout (k+a) k a)).injective
  apply PiLp.ext
  intro s
  rw [extend_block, clean_block, clean_block]
  split_ifs <;> simp

def difference (U V : UnitaryOn n) : Space n →L[ℂ] Space n :=
  U.toContinuousLinearEquiv.toContinuousLinearMap - V.toContinuousLinearEquiv.toContinuousLinearMap

theorem difference_apply (U V : UnitaryOn n) (ψ : Space n) :
    difference U V ψ = U ψ - V ψ := by
  rfl

/-- The exact block diagonal norm identity, expressed as equality of upper bounds. -/
theorem multiplex_norm_le_iff (e : Layout n k a) (U V : Bits a → UnitaryOn k) (δ : ℝ) :
    ‖difference (multiplex e U) (multiplex e V)‖ ≤ δ ↔
      ∀ r, ‖difference (U r) (V r)‖ ≤ δ := by
  constructor
  · intro h r
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans h)
    intro ψ
    have h' := (ContinuousLinearMap.le_opNorm (difference (multiplex e U) (multiplex e V))
      ((split e).symm (PiLp.single 2 r ψ))).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    rw [← LinearIsometryEquiv.norm_map (split e) (difference _ _ _), difference_apply, map_sub,
      multiplex_single, multiplex_single, ← PiLp.single_sub, PiLp.norm_single,
      LinearIsometryEquiv.norm_map, PiLp.norm_single] at h'
    exact h'
  · intro h
    have hδ := (norm_nonneg _).trans (h (fun _ => false))
    apply ContinuousLinearMap.opNorm_le_bound _ hδ
    intro ψ
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mp
    rw [← LinearIsometryEquiv.norm_map (split e) (difference _ _ _),
      ← LinearIsometryEquiv.norm_map (split e) ψ, difference_apply, map_sub, mul_pow,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [PiLp.sub_apply, multiplex_block, multiplex_block, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (((difference (U r) (V r)).le_opNorm (split e ψ r)).trans
        (mul_le_mul_of_nonneg_right (h r) (norm_nonneg _))) _

/-- The idle reference system can have any number of qubits. -/
theorem extend_error (e : Layout n k a) (U V : UnitaryOn k) :
    ‖difference (extend e U) (extend e V)‖ = ‖difference U V‖ := by
  have h := multiplex_norm_le_iff e (fun _ => U) (fun _ => V)
  exact le_antisymm ((h _).mpr (fun _ => le_rfl)) ((h _).mp le_rfl (fun _ => false))

/-- On the full data register no splitting of amplitudes occurs. -/
theorem whole_split (ψ : Space n) (r : Bits 0) :
    split (Equiv.sumEmpty (Fin n) (Fin 0)) ψ r = ψ := by
  apply PiLp.ext
  intro x
  rw [split_apply]
  refine congrArg (fun y : Bits n => ψ y) ?_
  funext i
  change (splitBits (Equiv.sumEmpty (Fin n) (Fin 0))
    ((splitBits (Equiv.sumEmpty (Fin n) (Fin 0))).symm ⟨r,x⟩)).2 i = x i
  rw [Equiv.apply_symm_apply]

theorem elementary (h : n = 1 ∨ n = 2) (U : UnitaryOn n) :
    ∃ c : Circuit n, c.length = 1 ∧ run c = U := by
  let e := Equiv.sumEmpty (Fin n) (Fin 0)
  let g : Gate n := ⟨n, h, 0, e, U⟩
  refine ⟨[g], rfl, ?_⟩
  apply LinearIsometryEquiv.ext
  intro ψ
  change extend e U ψ = U ψ
  have h' := extend_block e U ψ (fun _ => false)
  rw [whole_split, whole_split] at h'
  exact h'

/-- A.3, first case. Both senses of the control preserve the specified phase. -/
theorem controlled_one (U : UnitaryOn 1) (flag : Bool) :
    ∃ c : Circuit 2, c.length = 1 ∧
      ∀ (ψ : Space 2) (r : Bits 1),
        split (finSumFinEquiv : Layout 2 1 1) (run c ψ) r =
          if r 0 = flag then U (split finSumFinEquiv ψ r) else split finSumFinEquiv ψ r := by
  let e : Layout 2 1 1 := finSumFinEquiv
  let B := fun r : Bits 1 => if r 0 = flag then U else .refl ℂ (Space 1)
  obtain ⟨c, h, hc⟩ := elementary (Or.inr rfl) (multiplex e B)
  refine ⟨c, h, ?_⟩
  intro ψ r
  rw [hc, multiplex_block]
  dsimp [B]
  split_ifs <;> rfl

/-- Local replacement on a common initialized workspace. The error of the
resulting circuit is measured on its full output, including that workspace.
The per-gate hypothesis is needed only on the clean input subspace. -/
theorem synthesize (c : Circuit n) (s : Gate n → Circuit (n + a)) (b : ℕ) (δ : ℝ)
    (h : ∀ g ∈ c, (s g).length ≤ b ∧
      Implements (s g) (clean n a) ((clean n a).comp g.act.toLinearIsometry) δ) :
    (c.flatMap s).length ≤ c.length * b ∧
    Implements (c.flatMap s) (clean n a) ((clean n a).comp (run c).toLinearIsometry)
      (c.length * δ) := by
  induction c with
  | nil =>
    constructor
    · simp
    · intro ψ _
      change ‖clean n a ψ - clean n a ψ‖ ≤ (([] : Circuit n).length : ℝ) * δ
      simp
  | cons g gs ih =>
    obtain ⟨hg, eg⟩ := h g (List.mem_cons_self ..)
    obtain ⟨ht, et⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rw [List.flatMap_cons, List.length_cons]
    constructor
    · rw [List.length_append, Nat.add_mul, one_mul, add_comm]
      exact Nat.add_le_add ht hg
    · intro ψ hψ
      change ‖run (s g ++ gs.flatMap s) (clean n a ψ) -
        clean n a (run gs (g.act ψ))‖ ≤ _
      rw [run_append, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_comm ((gs.length : ℝ) * δ) δ]
      refine (norm_sub_le_norm_sub_add_norm_sub _
        (run (gs.flatMap s) (clean n a (g.act ψ))) _).trans (add_le_add ?_ ?_)
      · rw [← map_sub, LinearIsometryEquiv.norm_map]
        exact eg ψ hψ
      · exact et (g.act ψ) (by rw [LinearIsometryEquiv.norm_map, hψ])

/-- A.6: using a bounded synthesis from a prescribed gate set for every
elementary operation, with local accuracy δ/T, produces total accuracy δ. -/
theorem synthesize_target (c : Circuit n) (hc : c.length ≠ 0) (b : ℕ) (δ : ℝ)
    (allowed : Set (Gate (n+a)))
    (h : ∀ g : Gate n, ∃ s : Circuit (n+a), (∀ u ∈ s, u ∈ allowed) ∧
      s.length ≤ b ∧ Implements s (clean n a) ((clean n a).comp g.act.toLinearIsometry)
        (δ / c.length)) :
    ∃ t : Circuit (n+a), (∀ u ∈ t, u ∈ allowed) ∧ t.length ≤ c.length * b ∧
      Implements t (clean n a) ((clean n a).comp (run c).toLinearIsometry) δ := by
  choose s hs using h
  have hr := synthesize c s b (δ / c.length) (fun g _ => (hs g).2)
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hc)] at hr
  refine ⟨c.flatMap s, ?_, hr⟩
  intro u hu
  obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp hu
  exact (hs g).1 u hg

/-- Overwrite only the active coordinates of a computational basis string. -/
def overwrite (e : Layout n k a) (b : Bits n) (x : Bits k) : Bits n :=
  (splitBits e).symm ⟨(splitBits e b).1, x⟩

theorem overwrite_active (e : Layout n k a) (b : Bits n) (x : Bits k) (i : Fin k) :
    overwrite e b x (e (.inl i)) = x i := by
  rw [← splitBits_active e (overwrite _ _ _) i, overwrite, Equiv.apply_symm_apply]

theorem overwrite_inactive (e : Layout n k a) (b : Bits n) (x : Bits k) (j : Fin a) :
    overwrite e b x (e (.inr j)) = b (e (.inr j)) := by
  rw [← splitBits_inactive e (overwrite _ _ _) j, overwrite, Equiv.apply_symm_apply]
  rfl

theorem overwrite_eq {a' : ℕ} {e : Layout n k a} {f : Layout n k a'}
    (h : ∀ i, e (.inl i) = f (.inl i)) (b : Bits n) (x : Bits k) :
    overwrite e b x = overwrite f b x := by
  funext i
  obtain ⟨u, rfl⟩ := e.surjective i
  cases u with
  | inl j => rw [overwrite_active, h, overwrite_active]
  | inr j =>
    rw [overwrite_inactive]
    obtain ⟨v, hv⟩ := f.surjective (e (.inr j))
    cases v with
    | inl l =>
      rw [← h] at hv
      cases e.injective hv
    | inr l => rw [← hv, overwrite_inactive]

theorem extend_apply (e : Layout n k a) (U : UnitaryOn k) (ψ : Space n) (b : Bits n) :
    extend e U ψ b = U (split e ψ (splitBits e b).1) ((splitBits e b).2) := by
  rw [← extend_block e U ψ, split_apply]
  simp

/-- Permuting the unrecorded, inactive wire list leaves the circuit unchanged. -/
theorem extend_eq_of_active {a' : ℕ} {e : Layout n k a} {f : Layout n k a'}
    (h : ∀ i, e (.inl i) = f (.inl i)) (U : UnitaryOn k) : extend e U = extend f U := by
  apply LinearIsometryEquiv.ext
  intro ψ
  apply PiLp.ext
  intro b
  have hi : (splitBits e b).2 = (splitBits f b).2 := by
    funext i
    rw [splitBits_active, splitBits_active, h]
  have hb : split e ψ (splitBits e b).1 = split f ψ (splitBits f b).1 := by
    apply PiLp.ext
    intro x
    change ψ (overwrite e b x) = ψ (overwrite f b x)
    rw [overwrite_eq h]
  rw [extend_apply, extend_apply, hi, hb]

open Computability

abbrev Generation.Tape := List Γ'

open Generation

/-- Binary magnitude with explicit sign. The separator ends each integer. -/
def Generation.signed (z : ℤ) : Tape :=
  Γ'.bit (decide (z < 0)) :: ((encodeNat z.natAbs).map Γ'.bit ++ [Γ'.comma])

def Generation.unsigned (n : ℕ) : Tape := (encodeNat n).map Γ'.bit ++ [Γ'.comma]

/-- One signed dyadic numerator per real and imaginary coordinate. -/
abbrev Generation.Numerators (k : ℕ) := Bits k → Bits k → ℤ × ℤ

def Generation.entry (k : ℕ) (U : UnitaryOn k) (i j : Bits k) : ℂ :=
  U (EuclideanSpace.single j 1) i

def Generation.AccurateReal (x : ℝ) (u : ℤ) (p : ℕ) : Prop :=
  |x * 2 ^ p - (u : ℝ)| ≤ 1

def Generation.Accurate {k : ℕ} (U : UnitaryOn k) (A : Numerators k) (p : ℕ) : Prop :=
  ∀ i j, AccurateReal (entry k U i j).re (A i j).1 p ∧
    AccurateReal (entry k U i j).im (A i j).2 p

theorem Generation.accurateReal_iff (x : ℝ) (u : ℤ) (p : ℕ) :
    AccurateReal x u p ↔ |x - (u : ℝ) / 2 ^ p| ≤ 1 / 2 ^ p := by
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  rw [sub_div' hp.ne', abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp]
  rfl

theorem Generation.floor_accurate (x : ℝ) (p : ℕ) : AccurateReal x ⌊x * 2 ^ p⌋ p := by
  rw [AccurateReal, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le

theorem Generation.accurate_exists {k : ℕ} (U : UnitaryOn k) (p : ℕ) :
    ∃ A : Numerators k, Accurate U A p := by
  exact ⟨fun i j => (⌊(entry k U i j).re * 2 ^ p⌋, ⌊(entry k U i j).im * 2 ^ p⌋),
    fun _ _ => ⟨floor_accurate _ _, floor_accurate _ _⟩⟩

/-- The inverse gate uses the same dyadic precision. -/
theorem Generation.entry_symm {k : ℕ} (U : UnitaryOn k) (i j : Bits k) :
    entry k U.symm i j = starRingEnd ℂ (entry k U j i) := by
  have h := U.inner_map_eq_flip (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left, map_one,
    one_mul, one_mul] at h
  exact h.symm

def Generation.adjoint {k : ℕ} (A : Numerators k) : Numerators k :=
  fun i j => ((A j i).1, -(A j i).2)

theorem Generation.Accurate.symm {k p : ℕ} {U : UnitaryOn k} {A : Numerators k}
    (h : Accurate U A p) : Accurate U.symm (adjoint A) p := by
  intro i j
  obtain ⟨h₁, h₂⟩ := h j i
  rw [entry_symm, Complex.conj_re, Complex.conj_im]
  refine ⟨h₁, ?_⟩
  change |-(entry k U j i).im * 2 ^ p - ((-(A j i).2 : ℤ) : ℝ)| ≤ 1
  rw [Int.cast_neg, neg_mul, neg_sub_neg, abs_sub_comm]
  exact h₂

/-- Only two fixed enumerations (arity one or two) are used. -/
def Generation.bitOrder (k : ℕ) : List (Bits k) := List.ofFn (Fintype.equivFin (Bits k)).symm

theorem Generation.mem_bitOrder {k : ℕ} (x : Bits k) : x ∈ bitOrder k := by
  rw [bitOrder, List.mem_ofFn]
  exact (Fintype.equivFin (Bits k)).symm.surjective x

/-- Addresses are active wire indices, followed by all entries in row order. -/
def Generation.record (g : Gate n) (A : Numerators g.active) : Tape :=
  [Γ'.bra] ++ unsigned g.active ++
    (List.finRange g.active).flatMap (fun i => unsigned (g.wires (.inl i)).val) ++
    (bitOrder g.active).flatMap (fun i => (bitOrder g.active).flatMap (fun j =>
      signed (A i j).1 ++ signed (A i j).2)) ++ [Γ'.ket]

def Generation.Describes (p : ℕ) (g : Gate n) (t : Tape) : Prop :=
  ∃ A : Numerators g.active, Accurate g.U A p ∧ t = record g A

theorem Generation.descriptions_exist (c : Circuit n) (p : ℕ) :
    ∃ ts, List.Forall₂ (Describes p) c ts := by
  induction c with
  | nil => exact ⟨[], .nil⟩
  | cons g gs ih =>
    obtain ⟨ts, ht⟩ := ih
    obtain ⟨A, hA⟩ := accurate_exists g.U p
    exact ⟨record g A :: ts, .cons ⟨A, hA, rfl⟩ ht⟩

/-- The machine receives the actual instance bits and requested precision.
All stack alphabets, including internal alphabets, must be finite.
Time is polynomial in output gate count, precision and instance length. -/
def Generation.Uniform {ι : Type} (params : Computability.Encoding ι Bool)
    (width : ι → ℕ) (family : ∀ x, Circuit (width x)) : Prop :=
  ∃ (M : Turing.TM2ComputableAux Γ' Γ') (P : Polynomial ℕ),
    (∀ i, Finite (M.tm.Γ i)) ∧
    ∀ x p, ∃ ts : List Tape, List.Forall₂ (Describes p) (family x) ts ∧
      Nonempty (Turing.TM2OutputsInTime M.tm
        (((params.encode x).map Γ'.bit ++ [Γ'.comma] ++ unsigned p).map M.inputAlphabet.invFun)
        (some ((unsigned (width x) ++ ts.flatten).map M.outputAlphabet.invFun))
        (P.eval ((family x).length + p + (params.encode x).length)))

end FourierSchur.Model

end
end

-- Branching
section

/-! Algebraic parts of Appendix B. We work over arbitrary commutative rings when
proving polynomial identities, so no genericity assumption on the variables is needed. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Branching

open Finset Equiv
variable {d k : ℕ}

section Word

variable {R : Type*} [CommRing R]

/-- Coefficients of the simultaneous letter rotation in the word basis. -/
def tensorPower (U : Matrix (Fin d) (Fin d) R) (x y : Fin k → Fin d) : R :=
  ∏ i, U (x i) (y i)

theorem tensorPower_reindex (U : Matrix (Fin d) (Fin d) R) (σ : Perm (Fin k))
    (x y : Fin k → Fin d) :
    tensorPower U (x ∘ σ) (y ∘ σ) = tensorPower U x y :=
  Equiv.prod_comp σ (fun i => U (x i) (y i))

/-- Lemma B.3, commutation on arbitrary superpositions. -/
theorem slot_commutes (U : Matrix (Fin d) (Fin d) R) (σ : Perm (Fin k))
    (ψ : (Fin k → Fin d) → R) (x : Fin k → Fin d) :
    ∑ y, tensorPower U x y * ψ (y ∘ σ) =
    ∑ y, tensorPower U (x ∘ σ) y * ψ y := by
  let e : Perm (Fin k → Fin d) := {
    toFun y := y ∘ σ
    invFun y := y ∘ σ.symm
    left_inv y := by ext i; simp
    right_inv y := by ext i; simp }
  exact Fintype.sum_equiv e _ _ fun y => by
    change _ = tensorPower U (x ∘ σ) (y ∘ σ) * ψ (y ∘ σ)
    rw [tensorPower_reindex]

end Word

section Casimir

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
local notation "EndV" => Module.End ℂ V

/-- Defining relations of the complexified Lie algebra of U(d). -/
def MatrixUnitRelations (E : Fin d → Fin d → EndV) : Prop :=
  ∀ a b i j, E a b * E i j - E i j * E a b =
    (if b = i then E a j else 0) - (if a = j then E i b else 0)

def casimir (E : Fin d → Fin d → EndV) : EndV :=
  ∑ i, ∑ j, E i j * E j i

/-- The quadratic element commutes with each matrix unit. -/
theorem casimir_central {E : Fin d → Fin d → EndV} (h : MatrixUnitRelations E)
    (a b : Fin d) : E a b * casimir E = casimir E * E a b := by
  apply sub_eq_zero.mp
  unfold casimir
  simp only [mul_sum, sum_mul, ← sum_sub_distrib]
  have aux (i j : Fin d) :
      E a b * (E i j * E j i) - E i j * E j i * E a b =
      (E a b * E i j - E i j * E a b) * E j i +
        E i j * (E a b * E j i - E j i * E a b) := by noncomm_ring
  unfold MatrixUnitRelations at h
  simp only [aux, h, sub_mul, mul_sub, ite_mul, mul_ite, zero_mul, mul_zero,
    sum_add_distrib, sum_sub_distrib]
  rw [sum_comm (f := fun i j => if b = i then E a j * E j i else 0),
    sum_comm (f := fun i j => if a = i then E i j * E j b else 0)]
  simp

/-- Formula (B.5) with zero-based Lean indices. -/
def casimirScalar (l : Fin d → ℤ) : ℂ :=
  ∑ i, (l i : ℂ) * ((l i : ℂ) + d + 1 - 2 * ((i.val : ℂ) + 1))

def contribution (l : Fin d → ℤ) (i j : Fin d) : ℂ :=
  (if i = j then (l i : ℂ)^2 else 0) +
    (if i < j then (l i : ℂ) else 0) - (if i < j then (l j : ℂ) else 0)

theorem sum_contribution (l : Fin d → ℤ) :
    ∑ i, ∑ j, contribution l i j = casimirScalar l := by
  unfold contribution casimirScalar
  simp only [sum_sub_distrib, sum_add_distrib]
  rw [sum_comm (f := fun i j : Fin d => if i < j then (l j : ℂ) else 0),
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, ← sum_filter, ← sum_filter]
  have h : d - 1 - i.val + i.val + 1 = d := by omega
  have hc : ((d - 1 - i.val : ℕ) : ℂ) + (i.val : ℂ) + 1 = (d : ℂ) := by
    exact_mod_cast h
  simp only [filter_lt_eq_Ioi, filter_gt_eq_Iio, sum_const, Fin.card_Ioi, Fin.card_Iio,
    nsmul_eq_mul, filter_eq, mem_univ, if_true, card_singleton, Nat.cast_one]
  rw [← hc]
  ring

theorem casimir_on_highest {E : Fin d → Fin d → EndV} (h : MatrixUnitRelations E)
    (l : Fin d → ℤ) (v : V) (hdiag : ∀ i, E i i v = (l i : ℂ) • v)
    (hraise : ∀ i j, i < j → E i j v = 0) :
    casimir E v = casimirScalar l • v := by
  rw [← sum_contribution]
  unfold casimir
  simp only [LinearMap.sum_apply, sum_smul, Module.End.mul_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij | hij | hij
  · have h' := DFunLike.congr_fun (h i j j i) v
    simpa [contribution, hij.ne, hij, hraise i j hij, hdiag, sub_smul] using h'
  · subst j
    simp [contribution, hdiag, pow_two, mul_smul]
  · simp [contribution, hraise j i hij, hij.ne', hij.not_gt]

/-- Irreducibility for the action of the matrix units. -/
def IrreducibleUnits (E : Fin d → Fin d → EndV) : Prop :=
  ∀ W : Submodule ℂ V, (∀ i j v, v ∈ W → E i j v ∈ W) → W = ⊥ ∨ W = ⊤

/-- Lemma B.8 for an irreducible highest-weight module of the complexified Lie algebra. -/
theorem quadratic_casimir {E : Fin d → Fin d → EndV} (h : MatrixUnitRelations E)
    (hirr : IrreducibleUnits E) (l : Fin d → ℤ) (v : V) (hv : v ≠ 0)
    (hdiag : ∀ i, E i i v = (l i : ℂ) • v)
    (hraise : ∀ i j, i < j → E i j v = 0) :
    (∑ i, ∑ j, E i j * E j i) = casimirScalar l • (1 : EndV) := by
  let W := Module.End.eigenspace (casimir E) (casimirScalar l)
  have hw : v ∈ W := Module.End.mem_eigenspace_iff.mpr (casimir_on_highest h l v hdiag hraise)
  have stable (i j : Fin d) (w : V) (hw' : w ∈ W) : E i j w ∈ W := by
    rw [Module.End.mem_eigenspace_iff] at hw' ⊢
    change (casimir E * E i j) w = _
    rw [← casimir_central h, Module.End.mul_apply, hw', map_smul]
  have htop : W = ⊤ := (hirr W stable).resolve_left fun hbot =>
    hv (Submodule.mem_bot ℂ |>.mp (hbot ▸ hw))
  ext w
  exact Module.End.mem_eigenspace_iff.mp (show w ∈ W by rw [htop]; exact Submodule.mem_top)

end Casimir

section Branching

variable {R : Type*} [CommRing R]

/-- All possible next shapes in the Gelfand–Tsetlin chain. -/
def below (l : Fin (d + 1) → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun j => Icc (l j.succ) (l j.castSucc)

theorem mem_below {l : Fin (d + 1) → ℕ} {m : Fin d → ℕ} :
    m ∈ below l ↔ ∀ j, l j.succ ≤ m j ∧ m j ≤ l j.castSucc := by
  simp [below, Fintype.mem_piFinset]

theorem dominant_below {l : Fin (d + 1) → ℕ} (hl : Antitone l)
    {m : Fin d → ℕ} (hm : m ∈ below l) : Antitone m := by
  refine antitone_iff_forall_lt.mpr fun i j hij => ?_
  exact (mem_below.mp hm j).2.trans
    ((hl (Fin.succ_le_castSucc_iff.mpr hij)).trans (mem_below.mp hm i).1)

def stripWeight (l : Fin (d + 1) → ℕ) (m : Fin d → ℕ) (y : R) : R :=
  y ^ l (Fin.last d) * ∏ j, y ^ (l j.castSucc - m j)

theorem stripWeight_eq {l : Fin (d + 1) → ℕ} {m : Fin d → ℕ} (hm : m ∈ below l)
    (y : R) : stripWeight l m y = y ^ ((∑ i, l i) - ∑ j, m j) := by
  unfold stripWeight
  rw [prod_pow_eq_pow_sum, ← pow_add, Fin.sum_univ_castSucc]
  congr 1
  rw [sum_tsub_distrib _ (fun i _ => (mem_below.mp hm i).2)]
  have := sum_le_sum (s := univ) (fun i _ => (mem_below.mp hm i).2)
  omega

/-- Schur polynomial evaluated by interlacing patterns. -/
def schur : {n : ℕ} → (Fin n → ℕ) → (Fin n → R) → R
  | 0, _, _ => 1
  | n+1, l, x => ∑ m ∈ below l, stripWeight l m (x (Fin.last n)) *
      schur m (fun i => x i.castSucc)

/-- Lemma B.4 at the torus character level. -/
theorem restrict_schur (l : Fin (d+1) → ℕ) (x : Fin d → R) :
    schur l (Fin.snoc x 1) = ∑ m ∈ below l, schur m x := by
  simp [schur, stripWeight]

def alternantMatrix (l : Fin d → ℕ) (x : Fin d → R) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => x i ^ (l j + (d - 1 - j.val))

def alternant (l : Fin d → ℕ) (x : Fin d → R) : R := (alternantMatrix l x).det

theorem col_diff_det {A B : Matrix (Fin (d+1)) (Fin (d+1)) R}
    (c : Fin d → R) (hl : ∀ i, B i (Fin.last d) = A i (Fin.last d))
    (h : ∀ i (j : Fin d), B i j.castSucc = A i j.castSucc - c j * A i j.succ) :
    A.det = B.det := by
  have hrev : (A.submatrix id Fin.revPerm).det = (B.submatrix id Fin.revPerm).det := by
    apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun j => c j.rev)
    · intro i
      simp [hl]
    · intro i j
      simp only [Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, Fin.rev_succ,
        Fin.rev_castSucc, h, sub_add_cancel]
  have hh := congrArg (fun M : R => ((Perm.sign (@Fin.revPerm (d+1)) : ℤ) : R) * M) hrev
  simp only [← Matrix.det_permute', Matrix.submatrix_submatrix, Function.comp_def,
    Fin.revPerm_apply, Fin.rev_rev, id_eq] at hh
  change (A.submatrix id id).det = (B.submatrix id id).det at hh
  simpa using hh

theorem last_expansion {B : Matrix (Fin (d+1)) (Fin (d+1)) R}
    (h : ∀ j : Fin d, B (Fin.last d) j.castSucc = 0) :
    B.det = B (Fin.last d) (Fin.last d) * (B.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_row _ (Fin.last d), Fin.sum_univ_castSucc]
  simp [h, ← two_mul, pow_mul]

theorem diff_entry (a b p : ℕ) (hab : b ≤ a) (x y : R) :
    x ^ (a + (p + 1)) - y ^ (a + 1 - b) * x ^ (b + p) =
    (x - y) * ∑ v ∈ Icc b a, x ^ (v + p) * y ^ (a - v) := by
  have hc : Icc b a = Ico b (a+1) := by ext i; simp
  rw [hc]
  simp_rw [pow_add _ _ p, mul_right_comm _ (x ^ p), ← sum_mul]
  have hg := mul_geom_sum₂_Ico x y (show b ≤ a + 1 by omega)
  rw [Nat.add_sub_cancel] at hg
  rw [← mul_assoc (x - y), hg]
  rw [show a + (p + 1) = a + 1 + p by omega, pow_add x (a+1)]
  ring

def downMatrix (l : Fin (d+1) → ℕ) (x : Fin d → R) (y : R) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => ∑ v ∈ Icc (l j.succ) (l j.castSucc),
    x i ^ (v + (d - 1 - j.val)) * y ^ (l j.castSucc - v)

theorem downMatrix_det (l : Fin (d+1) → ℕ) (x : Fin d → R) (y : R) :
    (downMatrix l x y).det =
      ∑ m ∈ below l, (∏ j, y ^ (l j.castSucc - m j)) * alternant m x := by
  simp only [downMatrix, alternant, alternantMatrix, Matrix.det_apply', Matrix.of_apply]
  simp_rw [prod_univ_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun σ _ => ?_
  rw [prod_mul_distrib]
  ring

def decrement (l : Fin (d+1) → ℕ) (x : Fin (d+1) → R) :
    Matrix (Fin (d+1)) (Fin (d+1)) R :=
  Matrix.of fun i => Fin.snoc (fun j : Fin d =>
    (x i - x (Fin.last d)) * (∑ v ∈ Icc (l j.succ) (l j.castSucc),
      x i ^ (v + (d - 1 - j.val)) * x (Fin.last d) ^ (l j.castSucc - v)))
    (x i ^ l (Fin.last d))

theorem decrement_det (l : Fin (d+1) → ℕ) (hl : Antitone l) (x : Fin (d+1) → R) :
    alternant l x = (decrement l x).det := by
  apply col_diff_det (fun j => x (Fin.last d) ^ (l j.castSucc + 1 - l j.succ))
  · intro i
    simp [decrement, alternantMatrix]
  · intro i j
    simp only [decrement, Matrix.of_apply, Fin.snoc_castSucc, alternantMatrix,
      Fin.val_castSucc, Fin.val_succ]
    rw [← diff_entry _ _ _ (hl Fin.castSucc_lt_succ.le)]
    rw [show d + 1 - 1 - j.val = d - 1 - j.val + 1 by omega,
      show d + 1 - 1 - (j.val + 1) = d - 1 - j.val by omega]

theorem alternant_expand (l : Fin (d+1) → ℕ) (hl : Antitone l) (x : Fin (d+1) → R) :
    alternant l x = (∏ i : Fin d, (x i.castSucc - x (Fin.last d))) *
      ∑ m ∈ below l, stripWeight l m (x (Fin.last d)) *
        alternant m (fun i => x i.castSucc) := by
  have hz : ∀ j : Fin d, decrement l x (Fin.last d) j.castSucc = 0 := by
    intro j
    simp [decrement]
  have hm : (decrement l x).submatrix Fin.castSucc Fin.castSucc =
      Matrix.of (fun i j : Fin d => (x i.castSucc - x (Fin.last d)) *
        downMatrix l (fun r => x r.castSucc) (x (Fin.last d)) i j) := by
    ext i j
    simp [decrement, downMatrix]
  rw [decrement_det l hl, last_expansion hz, hm, Matrix.det_mul_column, downMatrix_det]
  simp only [decrement, Matrix.of_apply, Fin.snoc_last, stripWeight, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem zero_alternant_expand (x : Fin (d+1) → R) :
    alternant 0 x = (∏ i : Fin d, (x i.castSucc - x (Fin.last d))) *
      alternant 0 (fun i => x i.castSucc) := by
  have hb : below (0 : Fin (d+1) → ℕ) = {0} := by
    ext m
    simp [mem_below, funext_iff]
  rw [alternant_expand _ (fun _ _ _ => le_rfl) x, hb, sum_singleton]
  simp [stripWeight]

/-- The polynomial identity underlying (B.4). This includes repeated variables
and zero coordinates, because the proof uses no division. -/
theorem schur_alternant (l : Fin d → ℕ) (hl : Antitone l) (x : Fin d → R) :
    alternant l x = alternant 0 x * schur l x := by
  induction d with
  | zero =>
    simp [alternant, schur]
  | succ n ih =>
    rw [alternant_expand l hl x, zero_alternant_expand, schur, mul_assoc]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun m hm => ?_
    rw [ih m (dominant_below hl hm)]
    ring

/-- Weyl quotient where the denominator is invertible. -/
theorem schur_quotient {K : Type*} [Field K] (l : Fin d → ℕ) (hl : Antitone l)
    (x : Fin d → K) (hx : alternant 0 x ≠ 0) :
    schur l x = alternant l x / alternant 0 x := by
  rw [schur_alternant l hl x, mul_div_cancel_left₀ _ hx]

end Branching

section Pieri
variable {K : Type*} [Field K]

/-- The numerator of (B.4), allowing arbitrary integral highest weights. -/
def laurentMatrix (l : Fin d → ℤ) (x : Fin d → K) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j => x i ^ (l j + ((d - 1 - j.val : ℕ) : ℤ))

def laurent (l : Fin d → ℤ) (x : Fin d → K) : K := (laurentMatrix l x).det

def weyl (l : Fin d → ℤ) (x : Fin d → K) : K := laurent l x / laurent 0 x

theorem laurent_nat (l : Fin d → ℕ) (x : Fin d → K) :
    laurent (fun i => (l i : ℤ)) x = alternant l x := by
  unfold laurent alternant
  congr 1
  ext i j
  simp only [laurentMatrix, Matrix.of_apply, alternantMatrix, ← Nat.cast_add, zpow_natCast]

theorem schur_eq_weyl (l : Fin d → ℕ) (hl : Antitone l) (x : Fin d → K)
    (hx : alternant 0 x ≠ 0) : schur l x = weyl (fun i => (l i : ℤ)) x := by
  have hz : laurent 0 x = alternant 0 x := by
    change laurent (fun _ => 0) x = _
    simpa using laurent_nat 0 x
  rw [schur_quotient l hl x hx, weyl, laurent_nat, hz]

/-- Exterior-power weights, with step +1 or -1 for the dual. -/
def bump (s : Finset (Fin d)) (z : ℤ) (i : Fin d) : ℤ :=
  if i ∈ s then z else 0

def subsets (d r : ℕ) : Finset (Finset (Fin d)) :=
  univ.filter fun s => s.card = r

def exterior (x : Fin d → K) (z : ℤ) (r : ℕ) : K :=
  ∑ s ∈ subsets d r, ∏ i, x i ^ bump s z i

theorem exterior_reindex (x : Fin d → K) (z : ℤ) (r : ℕ) (σ : Perm (Fin d)) :
    exterior (x ∘ σ) z r = exterior x z r := by
  refine Finset.sum_equiv σ.finsetCongr ?_ ?_
  · intro s
    simp [subsets]
  · intro s _
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    simp only [bump, Function.comp_apply, Equiv.finsetCongr_apply, mem_map_equiv,
      Equiv.symm_apply_apply]

theorem pieri_numerator (l : Fin d → ℤ) (x : Fin d → K) (hx : ∀ i, x i ≠ 0)
    (z : ℤ) (r : ℕ) :
    laurent l x * exterior x z r =
    ∑ s ∈ subsets d r, laurent (l + bump s z) x := by
  simp only [laurent, laurentMatrix, Matrix.det_apply', Matrix.of_apply, sum_mul, Pi.add_apply]
  rw [sum_comm (s := subsets d r)]
  refine sum_congr rfl fun σ _ => ?_
  rw [← exterior_reindex x z r σ, exterior, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [Function.comp_apply, ← zpow_add₀ (hx _), add_right_comm]

/-- Any forbidden exterior move makes two adjacent columns identical. -/
theorem pieri_nondominant (l : Fin d → ℤ) (hl : Antitone l) (x : Fin d → K)
    (s : Finset (Fin d)) (z : ℤ) (hz : z = 1 ∨ z = -1)
    (hn : ¬Antitone (l + bump s z)) :
    laurent (l + bump s z) x = 0 := by
  cases d with
  | zero => exact (hn (fun {i} => Fin.elim0 i)).elim
  | succ n =>
    rw [Fin.antitone_iff_succ_le] at hn
    obtain ⟨j,hj⟩ := not_forall.mp hn
    have hj' := hl (j.castSucc_lt_succ).le
    apply Matrix.det_zero_of_column_eq (M := laurentMatrix (l + bump s z) x)
      (j.castSucc_lt_succ).ne
    intro i
    simp only [laurentMatrix, Matrix.of_apply, Pi.add_apply, bump,
      Fin.val_castSucc, Fin.val_succ] at hj ⊢
    congr 1
    split_ifs at * <;> omega

/-- Each admissible highest weight arises from exactly one subset. -/
theorem bump_injective (l : Fin d → ℤ) {z : ℤ} (hz : z ≠ 0) :
    Function.Injective (fun s => l + bump s z) := by
  intro s t h
  ext i
  have h' := congrFun h i
  simp only [Pi.add_apply, bump, add_right_inj] at h'
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all

/-- Lemma B.7, both exterior Pieri rules in the algebra of torus characters. -/
theorem exterior_pieri (l : Fin d → ℤ) (hl : Antitone l) (x : Fin d → K)
    (hx : ∀ i, x i ≠ 0) (z : ℤ) (hz : z = 1 ∨ z = -1) (r : ℕ) :
    weyl l x * exterior x z r =
    ∑ s ∈ (subsets d r).filter (fun s => Antitone (l + bump s z)), weyl (l + bump s z) x := by
  unfold weyl
  rw [div_mul_eq_mul_div, pieri_numerator l x hx]
  simp only [div_eq_mul_inv, ← sum_mul]
  congr 1
  exact (sum_subset (filter_subset _ _) fun s hs hn =>
    pieri_nondominant l hl x s z hz fun ha => hn (mem_filter.mpr ⟨hs,ha⟩)).symm

theorem weyl_det_twist (l : Fin d → ℤ) (x : Fin d → K) (hx : ∀ i, x i ≠ 0)
    (c : ℤ) : weyl (fun i => c + l i) x = (∏ i, x i) ^ c * weyl l x := by
  have h : laurentMatrix (fun i => c + l i) x = Matrix.of
      (fun i j => x i ^ c * laurentMatrix l x i j) := by
    ext i j
    simp only [laurentMatrix, Matrix.of_apply, add_assoc, zpow_add₀ (hx i) c]
  unfold weyl laurent
  rw [h, Matrix.det_mul_column, prod_zpow, mul_div_assoc]

def dualWeight (l : Fin d → ℤ) (i : Fin d) : ℤ := -l i.rev

theorem dualWeight_dominant (l : Fin d → ℤ) (hl : Antitone l) :
    Antitone (dualWeight l) := by
  intro i j hij
  exact neg_le_neg (hl (Fin.rev_le_rev.mpr hij))

theorem laurent_dual (l : Fin d → ℤ) (x : Fin d → K) (hx : ∀ i, x i ≠ 0) :
    laurent (dualWeight l) x =
    (∏ i, x i ^ (d-1)) * (((Perm.sign (@Fin.revPerm d) : ℤ) : K) *
      laurent l (fun i => (x i)⁻¹)) := by
  have h : laurentMatrix (dualWeight l) x = Matrix.of
      (fun i j => x i ^ (d-1) *
        ((laurentMatrix l (fun a => (x a)⁻¹)).submatrix id Fin.revPerm) i j) := by
    ext i j
    simp only [laurentMatrix, Matrix.of_apply, Matrix.submatrix_apply, id_eq,
      Fin.revPerm_apply, dualWeight, inv_zpow']
    rw [← zpow_natCast, ← zpow_add₀ (hx i)]
    congr 1
    have hj : j.rev.val = d - (j.val + 1) := rfl
    omega
  unfold laurent
  rw [h, Matrix.det_mul_column, Matrix.det_permute']

theorem weyl_dual (l : Fin d → ℤ) (x : Fin d → K) (hx : ∀ i, x i ≠ 0) :
    weyl (dualWeight l) x = weyl l (fun i => (x i)⁻¹) := by
  have h : dualWeight (0 : Fin d → ℤ) = 0 := by ext i; simp [dualWeight]
  have h0 := laurent_dual 0 x hx
  rw [h] at h0
  have hs : ((Perm.sign (@Fin.revPerm d) : ℤ) : K) ≠ 0 :=
    (Units.map (Int.castRingHom K).toMonoidHom (Perm.sign (@Fin.revPerm d))).ne_zero
  have hp : (∏ i, x i ^ (d-1)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i)
  rw [weyl, laurent_dual l x hx, h0, mul_div_mul_left _ _ hp, mul_div_mul_left _ _ hs]
  rfl

theorem alternant_zero_ne_zero (x : Fin d → K) (hinj : Function.Injective x) :
    alternant 0 x ≠ 0 := by
  induction d with
  | zero => simp [alternant]
  | succ n ih =>
    rw [zero_alternant_expand]
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => ?_) (ih _ ?_)
    · exact sub_ne_zero.mpr (hinj.ne (Fin.castSucc_lt_last i).ne)
    · intro i j hij
      exact Fin.castSucc_injective n (hinj hij)

theorem weyl_zero (x : Fin d → K) (hinj : Function.Injective x) :
    weyl 0 x = 1 := by
  have h : laurent 0 x = alternant 0 x := by
    change laurent (fun _ => 0) x = _
    simpa using laurent_nat 0 x
  rw [weyl, h, div_self (alternant_zero_ne_zero x hinj)]

theorem exterior_one (x : Fin d → K) : exterior x 1 1 = ∑ i, x i := by
  have h : subsets d 1 = powersetCard 1 (univ : Finset (Fin d)) := by
    ext s
    simp [subsets]
  rw [exterior, h, powersetCard_one, sum_map]
  refine sum_congr rfl fun i _ => ?_
  rw [prod_eq_single i]
  · simp [bump]
  · intro j _ hji
    simp [bump, hji]
  · simp

/-- Sum over chains of single-box additions. The final character occurs
once for each chain ending at that shape, retaining the tableau multiplicity. -/
def pathSum (x : Fin d → K) : ℕ → (Fin d → ℤ) → K
  | 0, l => weyl l x
  | k+1, l => ∑ s ∈ (subsets d 1).filter (fun s => Antitone (l + bump s 1)),
      pathSum x k (l + bump s 1)

theorem pathSum_eq (x : Fin d → K) (hx : ∀ i, x i ≠ 0) (k : ℕ)
    (l : Fin d → ℤ) (hl : Antitone l) :
    pathSum x k l = weyl l x * (∑ i, x i)^k := by
  induction k generalizing l with
  | zero => simp [pathSum]
  | succ k ih =>
    rw [pathSum, pow_succ', ← mul_assoc, ← exterior_one,
      exterior_pieri l hl x hx 1 (Or.inl rfl), sum_mul, exterior_one]
    exact sum_congr rfl fun s hs => ih _ (mem_filter.mp hs).2

/-- Torus-character identity in (B.2) on the regular torus, using one
summand per chain of Young diagrams. -/
theorem word_character (x : Fin d → K) (hx : ∀ i, x i ≠ 0)
    (hinj : Function.Injective x) (k : ℕ) :
    (∑ w : Fin k → Fin d, ∏ i, x (w i)) = pathSum x k 0 := by
  rw [← Fintype.sum_pow, pathSum_eq x hx k _ (fun _ _ _ => le_rfl),
    weyl_zero x hinj, one_mul]

end Pieri

section GT
variable {l : Fin d → ℕ}

/-- Semistandard tableaux, zero-based: the label in a cell lies in [0,d). -/
def Semistandard (l : Fin d → ℕ) (t : ∀ i, Fin (l i) → ℕ) : Prop :=
  (∀ i, Monotone (t i)) ∧ (∀ i j, t i j < d) ∧
    ∀ i i' (j : Fin (l i)) (j' : Fin (l i')), i < i' → j.val = j'.val → t i j < t i' j'

/-- Padded interlacing prefixes at all levels. -/
def Pattern (l : Fin d → ℕ) (m : Fin (d+1) → Fin d → ℕ) : Prop :=
  (∀ i, m 0 i = 0) ∧ (∀ i, m (Fin.last d) i = l i) ∧
    (∀ i, Monotone (fun k => m k i)) ∧
      ∀ (k : Fin d) i i', i < i' → m k.succ i' ≤ m k.castSucc i

def levels (l : Fin d → ℕ) (t : ∀ i, Fin (l i) → ℕ) (k : Fin (d+1)) (i : Fin d) : ℕ :=
  #{j | t i j < k.val}

def recover (l : Fin d → ℕ) (m : Fin (d+1) → Fin d → ℕ) (i : Fin d) (j : Fin (l i)) : ℕ :=
  #{k : Fin d | m k.succ i ≤ j.val}

theorem levels_mem {t : ∀ i, Fin (l i) → ℕ} (ht : Semistandard l t)
    (k : Fin (d+1)) (i : Fin d) (j : Fin (l i)) :
    j.val < levels l t k i ↔ t i j < k.val :=
  Fin.lt_card_filter_univ_iff_apply_of_imp (fun r => t i r < k.val)
    (fun _ _ h h' => lt_of_le_of_lt (ht.1 i h) h')

theorem pattern_of_tableau (hl : Antitone l) {t : ∀ i, Fin (l i) → ℕ}
    (ht : Semistandard l t) : Pattern l (levels l t) := by
  refine ⟨fun i => by simp [levels], fun i => ?_, fun i a b hab => ?_, ?_⟩
  · simp [levels, ht.2.1]
  · apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hj).2 hab⟩
  · intro k i i' hii'
    by_contra! h
    have hle : levels l t k.succ i' ≤ l i' := by
      simpa [levels] using card_le_univ (univ.filter fun j => t i' j < k.succ.val)
    let j' : Fin (l i') := ⟨_, h.trans_le hle⟩
    let j : Fin (l i) := ⟨j'.val, j'.isLt.trans_le (hl hii'.le)⟩
    have hlt := (levels_mem ht k.succ i' j').mp h
    have hcol := ht.2.2 i i' j j' hii' rfl
    have hbad : j.val < levels l t k.castSucc i :=
      (levels_mem ht k.castSucc i j).mpr (hcol.trans_le (Nat.le_of_lt_succ hlt))
    exact (lt_irrefl _) hbad

theorem recover_mem {m : Fin (d+1) → Fin d → ℕ} (hm : Pattern l m)
    (k : Fin (d+1)) (i : Fin d) (j : Fin (l i)) :
    recover l m i j < k.val ↔ j.val < m k i := by
  cases k using Fin.cases with
  | zero => simp [hm.1]
  | succ k =>
    have hmono : Monotone (fun r : Fin d => m r.succ i) :=
      fun _ _ h => hm.2.2.1 i (Fin.succ_le_succ_iff.mpr h)
    rw [Fin.val_succ, Nat.lt_succ_iff, ← not_lt, recover,
      Fin.lt_card_filter_univ_iff_apply_of_imp (fun r : Fin d => m r.succ i ≤ j.val)
        (fun _ _ h h' => (hmono h).trans h'), not_le]

theorem tableau_of_pattern {m : Fin (d+1) → Fin d → ℕ} (hm : Pattern l m) :
    Semistandard l (recover l m) := by
  have hbound (i : Fin d) (j : Fin (l i)) : recover l m i j < d :=
    (recover_mem hm (Fin.last d) i j).mpr (by rw [hm.2.1]; exact j.isLt)
  refine ⟨fun i a b hab => ?_, hbound, ?_⟩
  · apply card_le_card
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _, le_trans (mem_filter.mp hk).2 hab⟩
  · intro i i' j j' hii' hj
    let k : Fin d := ⟨_, hbound i' j'⟩
    have hh : j'.val < m k.succ i' := (recover_mem hm k.succ i' j').mp (Nat.lt_succ_self _)
    exact (recover_mem hm k.castSucc i j).mpr (hj.trans_lt (hh.trans_le (hm.2.2.2 k i i' hii')))

theorem tableau_pattern_bijective (hl : Antitone l) :
    Function.Bijective
      (fun t : {t // Semistandard l t} =>
        (⟨levels l t.val, pattern_of_tableau hl t.property⟩ : {m // Pattern l m})) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun m => ⟨recover l m.val, tableau_of_pattern m.property⟩, ?_, ?_⟩
  · intro t
    apply Subtype.ext
    funext i j
    change recover l (levels l t.val) i j = t.val i j
    unfold recover
    have he : univ.filter (fun k : Fin d => levels l t.val k.succ i ≤ j.val) =
        univ.filter (fun k : Fin d => k.val < t.val i j) := by
      ext k
      simp only [mem_filter, mem_univ, true_and, ← not_lt, levels_mem t.property,
        Fin.val_succ]
      omega
    rw [he, Fin.card_filter_val_lt, min_eq_right (t.property.2.1 i j).le]
  · intro m
    apply Subtype.ext
    funext k i
    change levels l (recover l m.val) k i = m.val k i
    have hle : m.val k i ≤ l i := (m.property.2.2.1 i (Fin.le_last k)).trans
      (m.property.2.1 i).le
    unfold levels
    simp only [recover_mem m.property]
    rw [Fin.card_filter_val_lt, min_eq_right hle]

end GT

section Torus

variable {R : Type*} [CommRing R]
open scoped Classical

/-- Iterated branching labels with exactly one copy of each interlacing step. -/
def Chain : {n : ℕ} → (Fin n → ℕ) → Type
  | 0, _ => Unit
  | _n+1, l => Σ m : ↥(below l), Chain m.val

@[instance_reducible] def chainFintype : {n : ℕ} → (l : Fin n → ℕ) → Fintype (Chain l)
  | 0, _ => inferInstanceAs (Fintype Unit)
  | _n+1, l =>
    letI : ∀ m : ↥(below l), Fintype (Chain m.val) := fun m => chainFintype m.val
    inferInstanceAs (Fintype (Σ m : ↥(below l), Chain m.val))

attribute [local instance] chainFintype

def chainWeight : {n : ℕ} → (l : Fin n → ℕ) → (Fin n → R) → Chain l → R
  | 0, _, _, _ => 1
  | n+1, l, x, c => stripWeight l c.1.val (x (Fin.last n)) *
      chainWeight c.1.val (fun i => x i.castSucc) c.2

theorem chainWeight_one (l : Fin d → ℕ) (c : Chain l) :
    chainWeight l (1 : Fin d → R) c = 1 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    change (stripWeight l c.1.val (1 : R)) * chainWeight c.1.val 1 c.2 = 1
    simp [stripWeight, ih]

theorem chainWeight_mul (l : Fin d → ℕ) (x y : Fin d → R) (c : Chain l) :
    chainWeight l (x*y) c = chainWeight l x c * chainWeight l y c := by
  induction d with
  | zero => simp [chainWeight]
  | succ n ih =>
    let a : Fin n → R := fun i => x i.castSucc
    let b : Fin n → R := fun i => y i.castSucc
    change stripWeight l c.1.val (x (Fin.last n) * y (Fin.last n)) *
      chainWeight c.1.val (a*b) c.2 =
      (stripWeight l c.1.val (x (Fin.last n)) * chainWeight c.1.val a c.2) *
      (stripWeight l c.1.val (y (Fin.last n)) * chainWeight c.1.val b c.2)
    rw [ih]
    simp only [stripWeight, mul_pow, prod_mul_distrib]
    ring

theorem sum_chainWeight (l : Fin d → ℕ) (x : Fin d → R) :
    ∑ c, chainWeight l x c = schur l x := by
  induction d with
  | zero =>
    change (∑ _ : Unit, (1 : R)) = 1
    simp
  | succ n ih =>
    change (∑ c : Σ m : ↥(below l), Chain m.val,
       stripWeight l c.1.val (x (Fin.last n)) *
       chainWeight c.1.val (fun i => x i.castSucc) c.2) = _
    rw [Fintype.sum_sigma, schur]
    simp_rw [← mul_sum, ih]
    exact sum_coe_sort (below l) (fun m =>
      stripWeight l m (x (Fin.last n)) * schur m (fun i => x i.castSucc))

/-- Representation of the diagonal monoid on interlacing chains. -/
def torus (l : Fin d → ℕ) : (Fin d → R) →* Matrix (Chain l) (Chain l) R where
  toFun x := Matrix.diagonal (chainWeight l x)
  map_one' := by
    simp only [show chainWeight l (1 : Fin d → R) = fun _ => 1 by
      funext c; exact chainWeight_one l c, Matrix.diagonal_one]
  map_mul' x y := by
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext (chainWeight_mul l x y))

theorem torus_trace (l : Fin d → ℕ) (x : Fin d → R) :
    Matrix.trace (torus l x) = schur l x := by
  rw [← sum_chainWeight]
  exact Matrix.trace_diagonal _

/-- Restricting the torus action to d variables leaves one invariant
coordinate block for every interlacing child shape. -/
theorem chainWeight_restrict (l : Fin (d+1) → ℕ) (x : Fin d → R)
    (m : ↥(below l)) (c : Chain m.val) :
    chainWeight l (Fin.snoc x 1) (Sigma.mk m c) = chainWeight m.val x c := by
  let y : Fin (d+1) → R := Fin.snoc x 1
  change stripWeight l m.val (y (Fin.last d)) *
      chainWeight m.val (fun i : Fin d => y i.castSucc) c = _
  simp [y, stripWeight]

/-- The branching decomposition on diagonal elements, with each interlacing shape once. -/
theorem torus_restriction (l : Fin (d+1) → ℕ) (x : Fin d → R) :
    Matrix.trace (torus l (Fin.snoc x 1)) = ∑ m ∈ below l, Matrix.trace (torus m x) := by
  simp only [torus_trace, restrict_schur]

/-- Cleared determinant formula for the character at all diagonal monoid elements. -/
theorem torus_character (l : Fin d → ℕ) (hl : Antitone l) (x : Fin d → R) :
    alternant 0 x * Matrix.trace (torus l x) = alternant l x := by
  rw [torus_trace, ← schur_alternant l hl x]

end Torus

end FourierSchur.Branching

end
end

-- Tableaux
section

/-!
Concrete labels for §§2.1,4.1 and Appendix B. Both coordinates start at zero,
so the content is column minus row without a translation. All shapes of size
k fit in the k × k square, including the empty shape.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.Tableaux

abbrev Shape (k : ℕ) :=
  {s : Finset (Fin k × Fin k) // s.card = k ∧ IsLowerSet (s : Set (Fin k × Fin k))}

variable {k d : ℕ} {s : Shape k}

abbrev Cell (s : Shape k) := ↥s.val
abbrev row (c : Cell s) := c.val.1
abbrev col (c : Cell s) := c.val.2

def width (s : Shape k) : ℕ := s.val.sup fun c => c.2.val + 1
def height (s : Shape k) : ℕ := s.val.sup fun c => c.1.val + 1
abbrev SYT (s : Shape k) := {T : Cell s ≃ Fin k // StrictMono T}
abbrev SSYT (s : Shape k) (d : ℕ) :=
  {G : Cell s → Fin d // Monotone G ∧ ∀ a b, col a = col b → row a < row b → G a < G b}

abbrev Perm (k : ℕ) := Equiv.Perm (Fin k)
abbrev Word (k d : ℕ) := Fin k → Fin d
abbrev FourierLabel (k : ℕ) := Σ s : Shape k, SYT s × SYT s
abbrev SchurLabel (k d : ℕ) := Σ s : Shape k, SSYT s d × SYT s

/-- The subdiagram after reading the first j letters, represented in the parent shape. -/
def gt (G : SSYT s d) (j : ℕ) : Finset (Cell s) :=
  Finset.univ.filter (fun c => (G.val c).val < j)

theorem gt_mem (G : SSYT s d) (j : ℕ) (c : Cell s) :
    c ∈ gt G j ↔ (G.val c).val < j := by
  simp [gt]

theorem gt_nested (G : SSYT s d) : Monotone (gt G) := by
  intro i j h c hc
  exact (gt_mem G j c).mpr (lt_of_lt_of_le ((gt_mem G i c).mp hc) h)

theorem gt_lower (G : SSYT s d) (j : ℕ) : IsLowerSet (gt G j : Set (Cell s)) := by
  intro b a h hb
  exact (gt_mem G j a).mpr (lt_of_le_of_lt (G.property.1 h) ((gt_mem G j b).mp hb))

theorem gt_injective : Function.Injective (gt (s := s) (d := d)) := by
  intro G H e
  apply Subtype.ext
  funext c
  have h : ∀ j, (G.val c).val < j ↔ (H.val c).val < j := by
    intro j
    rw [← gt_mem, ← gt_mem, e]
  have h₁ := h (G.val c).val
  have h₂ := h (H.val c).val
  exact Fin.ext (by omega)

theorem equal_letter_strip (G : SSYT s d) (a b : Cell s) (he : G.val a = G.val b)
    (hc : col a = col b) : a = b := by
  rcases lt_trichotomy (row a) (row b) with h|h|h
  · exact (ne_of_lt (G.property.2 a b hc h) he).elim
  · exact Subtype.ext (Prod.ext h hc)
  · exact (ne_of_lt (G.property.2 b a hc.symm h) he.symm).elim

theorem row_le_letter (G : SSYT s d) (a : Cell s) : (row a).val ≤ (G.val a).val := by
  suffices ∀ i : ℕ, ∀ b : Cell s, (row b).val = i → i ≤ (G.val b).val from
    this _ a rfl
  intro i
  induction i with
  | zero => intros; exact Nat.zero_le _
  | succ i ih =>
    intro b hb
    let r : Fin k := ⟨i, by have := (row b).isLt; omega⟩
    have hr : r < row b := show i < (row b).val by omega
    let c : Cell s := ⟨(r, col b), s.property.2
      (show (r, col b) ≤ b.val from ⟨hr.le, le_rfl⟩) b.property⟩
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih c rfl) (G.property.2 c b rfl hr))

/-- Height promise used in the Schur reduction. -/
theorem height_le (G : SSYT s d) : height s ≤ d := by
  apply Finset.sup_le
  intro x hx
  let a : Cell s := ⟨x,hx⟩
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (row_le_letter G a) (G.val a).isLt)

def enumerate (s : Shape k) : Cell s ≃ Fin k :=
  Fintype.equivFinOfCardEq (by exact (Fintype.card_coe s.val).trans s.property.1)

def sorted (x : Word k d) : Word k d := x ∘ Tuple.sort x

def letters (G : SSYT s d) : Word k d := sorted (G.val ∘ (enumerate s).symm)

def Refines (G : SSYT s d) (T : SYT s) : Prop :=
  ∀ c, letters G (T.val c) = G.val c

def key (G : SSYT s d) (c : Cell s) : Fin d ×ₗ (Fin k ×ₗ Fin k) :=
  toLex (G.val c, toLex c.val)

theorem key_strict (G : SSYT s d) : StrictMono (key G) := by
  intro a b h
  exact Prod.Lex.toLex_lt_toLex'.mpr ⟨G.property.1 h.le,
    fun _ => Prod.Lex.toLex_strictMono (show a.val < b.val from h)⟩

/-- Stable refinement by sorting letters, breaking ties in row-major order. -/
def refineOrder (G : SSYT s d) : Cell s ≃ Fin k :=
  (enumerate s).trans (Tuple.sort (key G ∘ (enumerate s).symm)).symm

theorem refineOrder_mono (G : SSYT s d) :
    Monotone (key G ∘ (refineOrder G).symm) := by
  exact Tuple.monotone_sort (key G ∘ (enumerate s).symm)

def standardize (G : SSYT s d) : SYT s :=
  ⟨refineOrder G, by
    intro a b h
    by_contra! h'
    have hn := refineOrder_mono G h'
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at hn
    exact (key_strict G h).not_ge hn⟩

theorem standardize_refines (G : SSYT s d) : Refines G (standardize G) := by
  have hf : Monotone (G.val ∘ (refineOrder G).symm) := by
    intro i j h
    exact (Prod.Lex.toLex_le_toLex'.mp (refineOrder_mono G h)).1
  have hu : G.val ∘ (refineOrder G).symm = letters G :=
    Tuple.unique_monotone (f := G.val ∘ (enumerate s).symm)
      (σ := Tuple.sort (key G ∘ (enumerate s).symm)) hf (Tuple.monotone_sort _)
  intro c
  rw [← hu]
  exact congrArg G.val ((refineOrder G).symm_apply_apply c)

theorem refinement_decodes {G H : SSYT s d} (T : SYT s) (hg : Refines G T)
    (hh : Refines H T) (he : letters G = letters H) : G = H := by
  apply Subtype.ext
  funext c
  rw [← hg c, ← hh c, he]

/-! ### Young's local action, equation (B.1) -/

def content (a : Cell s) : ℤ := (col a).val - ((row a).val : ℤ)

def axial (T : SYT s) (i j : Fin k) : ℤ :=
  content (T.val.symm j) - content (T.val.symm i)

def CanSwap (T : SYT s) (i j : Fin k) : Prop :=
  StrictMono (T.val.trans (Equiv.swap i j))

theorem adjacent_order {i j x y : Fin k} (h : i.val + 1 = j.val)
    (hxy : x < y) (hne : ¬ (x = i ∧ y = j)) :
    Equiv.swap i j x < Equiv.swap i j y := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

theorem canSwap_iff (T : SYT s) {i j : Fin k} (h : i.val + 1 = j.val) :
    CanSwap T i j ↔ ¬ T.val.symm i ≤ T.val.symm j := by
  have hij : i < j := by omega
  constructor
  · intro hw hle
    have hne := T.val.symm.injective.ne hij.ne
    have ht := hw (lt_of_le_of_ne hle hne)
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right] at ht
    exact hij.not_ge ht.le
  · intro hw a b hab
    apply adjacent_order h (T.property hab)
    rintro ⟨ha,hb⟩
    apply hw
    rw [← ha, ← hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hab.le

theorem adjacent_comparable (T : SYT s) (a b : Cell s)
    (h : (T.val a).val + 1 = (T.val b).val) (hle : a ≤ b) :
    (row a = row b ∧ (col a).val + 1 = (col b).val) ∨
    (col a = col b ∧ (row a).val + 1 = (row b).val) := by
  have hr : row a ≤ row b := hle.1
  have hc : col a ≤ col b := hle.2
  have next : ∀ c : Cell s, a < c → c ≤ b → c = b := by
    intro c hac hcb
    have h₁ := T.property hac
    have h₂ := T.property.monotone hcb
    exact T.val.injective (by omega)
  by_cases hrow : row a = row b
  · have hc' : col a < col b := lt_of_le_of_ne hc (by
      intro he
      have he' : a = b := Subtype.ext (Prod.ext hrow he)
      rw [he'] at h
      omega)
    let j : Fin k := ⟨(col a).val + 1, by have := (col b).isLt; omega⟩
    have hj : j ≤ col b := hc'
    have hj' : col a < j := Nat.lt_succ_self _
    have hl : (row a, j) ≤ b.val := ⟨hr, hj⟩
    let c : Cell s := ⟨(row a,j), s.property.2 hl b.property⟩
    have he : c = b := next c (lt_of_le_not_ge ⟨le_rfl, hj'.le⟩
      (fun hn => hj'.not_ge hn.2)) hl
    exact Or.inl ⟨hrow, congrArg (fun x : Cell s => (col x).val) he⟩
  · have hr' := lt_of_le_of_ne hr hrow
    let i : Fin k := ⟨(row a).val + 1, by have := (row b).isLt; omega⟩
    have hi : i ≤ row b := hr'
    have hi' : row a < i := Nat.lt_succ_self _
    have hl : (i,col a) ≤ b.val := ⟨hi, hc⟩
    let c : Cell s := ⟨(i,col a), s.property.2 hl b.property⟩
    have he : c = b := next c (lt_of_le_not_ge ⟨hi'.le, le_rfl⟩
      (fun hn => hi'.not_ge hn.1)) hl
    exact Or.inr ⟨(show col c = col b from congrArg (fun x : Cell s => col x) he),
      congrArg (fun x : Cell s => (row x).val) he⟩

/-- Nonstandard exchanges are exactly the row and column cases of (B.1). -/
theorem blocked_axial (T : SYT s) {i j : Fin k} (h : i.val + 1 = j.val)
    (hb : ¬ CanSwap T i j) :
    (row (T.val.symm i) = row (T.val.symm j) ∧ axial T i j = 1) ∨
    (col (T.val.symm i) = col (T.val.symm j) ∧ axial T i j = -1) := by
  have hl := not_not.mp (mt (canSwap_iff T h).mpr hb)
  have hh := adjacent_comparable T _ _ (by simp only [Equiv.apply_symm_apply]; exact h) hl
  unfold axial content
  rcases hh with ⟨he, hn⟩|⟨he,hn⟩
  · exact Or.inl ⟨he, by omega⟩
  · exact Or.inr ⟨he, by omega⟩

theorem allowed_axial (T : SYT s) {i j : Fin k} (h : i.val + 1 = j.val)
    (hw : CanSwap T i j) : axial T i j ≤ -2 ∨ 2 ≤ axial T i j := by
  have hn := (canSwap_iff T h).mp hw
  have hr : ¬ T.val.symm j ≤ T.val.symm i := by
    intro he
    have hh := T.property.monotone he
    simp only [Equiv.apply_symm_apply] at hh
    omega
  change ¬ (row (T.val.symm i) ≤ row (T.val.symm j) ∧
    col (T.val.symm i) ≤ col (T.val.symm j)) at hn
  change ¬ (row (T.val.symm j) ≤ row (T.val.symm i) ∧
    col (T.val.symm j) ≤ col (T.val.symm i)) at hr
  unfold axial content
  omega

theorem axial_ne_zero (T : SYT s) {i j : Fin k} (h : i.val + 1 = j.val) :
    axial T i j ≠ 0 := by
  by_cases hw : CanSwap T i j
  · have := allowed_axial T h hw
    omega
  · have := blocked_axial T h hw
    omega

def generator (s : Shape k) (i j : Fin k) : Matrix (SYT s) (SYT s) ℝ :=
  Matrix.of fun U T =>
    (if U = T then (axial T i j : ℝ)⁻¹ else 0) +
    if U.val = T.val.trans (Equiv.swap i j) then
      Real.sqrt (1 - ((axial T i j : ℝ)⁻¹)^2) else 0

theorem generator_blocked (T : SYT s) {i j : Fin k} (h : i.val + 1 = j.val)
    (hb : ¬ CanSwap T i j) (U : SYT s) :
    generator s i j U T = if U = T then (axial T i j : ℝ) else 0 := by
  have he : U.val ≠ T.val.trans (Equiv.swap i j) := by
    intro he
    apply hb
    rw [CanSwap, ← he]
    exact U.property
  rcases blocked_axial T h hb with ⟨_,hh⟩|⟨_,hh⟩ <;> simp [generator,he,hh]

theorem swap_back (U T : SYT s) (i j : Fin k)
    (he : U.val = T.val.trans (Equiv.swap i j)) :
    T.val = U.val.trans (Equiv.swap i j) := by
  rw [he, Equiv.trans_assoc, Equiv.swap_swap, Equiv.trans_refl]

theorem axial_swap (U T : SYT s) (i j : Fin k)
    (he : U.val = T.val.trans (Equiv.swap i j)) :
    axial U i j = -axial T i j := by
  simp [axial, he, sub_eq_add_neg, add_comm]

theorem generator_symmetric (s : Shape k) (i j : Fin k) (U T : SYT s) :
    generator s i j U T = generator s i j T U := by
  by_cases he : U = T
  · rw [he]
  by_cases hs : U.val = T.val.trans (Equiv.swap i j)
  · simp only [generator, Matrix.of_apply, if_neg he, if_neg (Ne.symm he), if_pos hs,
      if_pos (swap_back U T i j hs), axial_swap U T i j hs, Int.cast_neg, inv_neg, neg_sq]
  · have hs' := mt (swap_back T U i j) hs
    simp [generator, he, Ne.symm he, hs, hs']

theorem coeff_unit (t : ℤ) (hn : t ≠ 0) :
    ((t : ℝ)⁻¹)^2 + (Real.sqrt (1 - ((t : ℝ)⁻¹)^2))^2 = 1 := by
  have h : 1 ≤ (t : ℝ)^2 := by
    have ht : (1 : ℤ) ≤ t ^ 2 := by
      have : 0 < t ^ 2 := sq_pos_of_ne_zero hn
      omega
    exact_mod_cast ht
  rw [Real.sq_sqrt, add_sub_cancel]
  rw [inv_pow]
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h)

theorem generator_apply_swappable (T U : SYT s) (i j : Fin k)
    (he : U.val = T.val.trans (Equiv.swap i j)) (f : SYT s → ℝ) :
    (∑ V, f V * generator s i j V T) =
    f T * (axial T i j : ℝ)⁻¹ + f U * Real.sqrt (1 - ((axial T i j : ℝ)⁻¹)^2) := by
  have hiff : ∀ V : SYT s, V.val = T.val.trans (Equiv.swap i j) ↔ V = U := by
    intro V
    rw [← he, Subtype.val_inj]
  simp [generator, hiff, mul_add, Finset.sum_add_distrib]

/-- Every adjacent generator squares to the identity, without assuming
existence of the global symmetric-group representation. -/
theorem generator_involution (s : Shape k) (i j : Fin k) (h : i.val + 1 = j.val) :
    generator s i j * generator s i j = 1 := by
  ext V T
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hs : CanSwap T i j
  · let U : SYT s := ⟨_, hs⟩
    have he : U.val = T.val.trans (Equiv.swap i j) := rfl
    have hb := swap_back U T i j he
    rw [generator_apply_swappable T U i j he (fun X => generator s i j V X)]
    have hiff : ∀ A B : SYT s, A.val = B.val ↔ A = B := fun A B => Subtype.val_inj
    simp only [generator, Matrix.of_apply, ← he, ← hb, hiff, axial_swap U T i j he, Int.cast_neg,
      inv_neg, neg_sq]
    have heq := coeff_unit (axial T i j) (axial_ne_zero T h)
    split_ifs <;> linarith
  · simp_rw [generator_blocked T h hs]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      generator_blocked T h hs]
    rcases blocked_axial T h hs with ⟨_,hh⟩|⟨_,hh⟩ <;> split <;> simp [hh]

/-! ### Young orthogonal matrices, QFT and Schur phase convention -/

/-- The representation-theoretic data of Lemma B.1. -/
structure YoungSystem (k : ℕ) where
  rho : ∀ s : Shape k, Perm k →* Matrix (SYT s) (SYT s) ℝ
  inverse : ∀ s g T U, rho s (g⁻¹) T U = rho s g U T
  adjacent : ∀ s (i j : Fin k), i.val + 1 = j.val →
    rho s (Equiv.swap i j) = generator s i j

def fourier (R : YoungSystem k) : Matrix (FourierLabel k) (Perm k) ℝ :=
  Matrix.of fun l g =>
    Real.sqrt (Fintype.card (SYT l.1) / (Nat.factorial k : ℝ)) * R.rho l.1 g l.2.1 l.2.2

theorem fourier_inverse_entry (R : YoungSystem k) (g : Perm k) (P Q : SYT s) :
    fourier R ⟨s,P,Q⟩ g⁻¹ = fourier R ⟨s,Q,P⟩ g := by
  simp [fourier, R.inverse]

theorem fourier_generator_entry (R : YoungSystem k) (i j : Fin k)
    (h : i.val + 1 = j.val) (P Q : SYT s) :
    fourier R ⟨s,P,Q⟩ (Equiv.swap i j) =
      Real.sqrt (Fintype.card (SYT s) / (Nat.factorial k : ℝ)) * generator s i j P Q := by
  simp [fourier, R.adjacent s i j h]

def WidthSupport (w : ℕ) (φ : FourierLabel k → ℝ) : Prop :=
  ∀ l, w < width l.1 → φ l = 0

def HeightSupport (w : ℕ) (φ : FourierLabel k → ℝ) : Prop :=
  ∀ l, w < height l.1 → φ l = 0

def WordSupport (w : ℕ) (φ : SchurLabel k d → ℝ) : Prop :=
  ∀ l, w < width l.1 → φ l = 0

theorem schur_height (l : SchurLabel k d) : height l.1 ≤ d := height_le l.2.1

abbrev stabilizer (μ : Word k d) := {h : Perm k // μ ∘ (h⁻¹ : Perm k) = μ}

def coset (k d : ℕ) : Matrix (Word k d × Perm k) (Word k d) ℝ :=
  Matrix.of fun l x => if sorted x = l.1 ∧ x ∘ (l.2⁻¹ : Perm k) = l.1 then
      (Real.sqrt (Fintype.card (stabilizer l.1)))⁻¹ else 0

/-- The positive equal-letter invariant unit vector of §2.1. -/
structure Positive (R : YoungSystem k) (G : SSYT s d) where
  coeff : SYT s → ℝ
  positive : ∀ T, Refines G T → 0 < coeff T
  support : ∀ T, ¬ Refines G T → coeff T = 0
  norm_sq : ∑ T, coeff T ^ 2 = 1
  fixed : ∀ (h : Perm k), letters G ∘ (h⁻¹ : Perm k) = letters G →
    ∀ U, (∑ T, R.rho s h U T * coeff T) = coeff U

theorem positive_coefficient_iff (R : YoungSystem k) (G : SSYT s d) (v : Positive R G)
    (T : SYT s) : v.coeff T ≠ 0 ↔ Refines G T := by
  constructor
  · exact fun h => Classical.byContradiction (fun hn => h (v.support T hn))
  · exact fun h => ne_of_gt (v.positive T h)

/-- Refinement vectors of distinct equal-content labels have disjoint supports. -/
theorem orthogonal_refinements (R : YoungSystem k) {G H : SSYT s d}
    (v : Positive R G) (w : Positive R H) (e : letters G = letters H) (hn : G ≠ H) :
    (∑ T, v.coeff T * w.coeff T) = 0 := by
  apply Finset.sum_eq_zero
  intro T _
  by_cases hg : Refines G T
  · have hh : ¬ Refines H T := fun hh => hn (refinement_decodes T hg hh e)
    rw [w.support T hh, mul_zero]
  · rw [v.support T hg, zero_mul]

/-- Coherent overlap decoder on a fixed sorted-word and shape block. -/
def decode (R : YoungSystem k) (V : ∀ G : SSYT s d, Positive R G)
    (μ : Word k d) (ψ : SYT s → ℝ) (H : SSYT s d) : ℝ :=
  if letters H = μ then ∑ T, (V H).coeff T * ψ T else 0

theorem decode_positive (R : YoungSystem k) (V : ∀ G : SSYT s d, Positive R G)
    (G H : SSYT s d) : decode R V (letters G) (V G).coeff H = if H = G then 1 else 0 := by
  unfold decode
  by_cases he : H = G
  · subst H
    simpa only [if_true, sq] using (V G).norm_sq
  · rw [if_neg he]
    split
    · exact orthogonal_refinements R _ _ (by assumption) he
    · rfl

/-- A standard tableau path determines its entries, even for zero cells. -/
def path (T : SYT s) (i : ℕ) : Finset (Cell s) :=
  Finset.univ.filter fun c => (T.val c).val < i

theorem path_injective : Function.Injective (path (s := s)) := by
  intro P Q hp
  apply Subtype.ext
  apply Equiv.ext
  intro c
  have h : ∀ i, (P.val c).val < i ↔ (Q.val c).val < i := by
    intro i
    have he : c ∈ path P i ↔ c ∈ path Q i := by rw [hp]
    simpa [path] using he
  have h₁ := h (P.val c).val
  have h₂ := h (Q.val c).val
  exact Fin.ext (by omega)

theorem path_lower (T : SYT s) (i : ℕ) : IsLowerSet (path T i : Set (Cell s)) := by
  intro b a h hb
  have hv : (T.val b).val < i := (Finset.mem_filter.mp hb).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (T.property.monotone h) hv⟩

theorem path_size (T : SYT s) (i : ℕ) (hi : i ≤ k) : (path T i).card = i := by
  let e : Fin i ↪ Cell s := (Fin.castLEEmb hi).trans T.val.symm.toEmbedding
  have he : path T i = Finset.univ.map e := by
    ext a
    rw [path, Finset.mem_filter, Finset.mem_map]
    constructor
    · intro ha
      refine ⟨⟨(T.val a).val,ha.2⟩, Finset.mem_univ _, ?_⟩
      exact T.val.symm_apply_apply a
    · rintro ⟨b,_,rfl⟩
      refine ⟨Finset.mem_univ _,?_⟩
      change (T.val (T.val.symm (Fin.castLE hi b))).val < i
      rw [Equiv.apply_symm_apply]
      exact b.isLt
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The identity at length zero in (2.3). -/
theorem fourier_zero (R : YoungSystem 0) (l : FourierLabel 0) (g : Perm 0) :
    fourier R l g = 1 := by
  have h : Subsingleton (SYT l.1) := by
    refine ⟨fun a b => Subtype.ext (Equiv.ext fun c => ?_)⟩
    exact Fin.elim0 (a.val c)
  have he : g = 1 := Subsingleton.elim _ _
  have hh : l.2.1 = l.2.2 := Subsingleton.elim _ _
  simp [fourier, he, hh, Fintype.card_eq_one_iff.mpr ⟨l.2.1, fun _ => Subsingleton.elim _ _⟩]

/-- Coherent direct sum, retaining the length as a separate register. -/
def coherent {m : ℕ} (R : ∀ i : Fin (m+1), YoungSystem i.val)
    (ψ : ∀ i : Fin (m+1), Perm i.val → ℝ) (i : Fin (m+1)) (l : FourierLabel i.val) : ℝ :=
  ∑ g, fourier (R i) l g * ψ i g

theorem coherent_support {m : ℕ} (R : ∀ i : Fin (m+1), YoungSystem i.val)
    (ψ : ∀ i : Fin (m+1), Perm i.val → ℝ) (i : Fin (m+1)) (h : ψ i = 0) :
    coherent R ψ i = 0 := by
  funext l
  simp [coherent,h]

/-- Equal-letter adjacent exchanges preserve a refinement. -/
theorem exchange_refines {G : SSYT s d} {T U : SYT s} (i j : Fin k)
    (he : U.val = T.val.trans (Equiv.swap i j))
    (hs : letters G i = letters G j) (ht : Refines G T) : Refines G U := by
  intro c
  rw [he, Equiv.trans_apply, ← ht c, Equiv.swap_apply_def]
  split_ifs with h h'
  · rw [h, hs]
  · rw [h', hs]
  · rfl

theorem stabilizes_swap {μ : Word k d} {i j : Fin k} (he : μ i = μ j) :
    μ ∘ ((Equiv.swap i j)⁻¹ : Perm k) = μ := by
  funext l
  change μ ((Equiv.swap i j).symm l) = μ l
  rw [Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs with h h'
  · rw [h, he]
  · rw [h', he]
  · rfl

/-- The two-term fixed-vector equation at adjacent entries of a strip. -/
theorem strip_equation {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    {T U : SYT s} {i j : Fin k} (h : i.val + 1 = j.val)
    (he : U.val = T.val.trans (Equiv.swap i j)) (hs : letters G i = letters G j) :
    v.coeff T * (axial T i j : ℝ)⁻¹ +
    v.coeff U * Real.sqrt (1 - ((axial T i j : ℝ)⁻¹)^2) = v.coeff T := by
  rw [← generator_apply_swappable T U i j he v.coeff]
  have hv := v.fixed (Equiv.swap i j) (stabilizes_swap hs) T
  rw [R.adjacent s i j h] at hv
  refine Eq.trans (Finset.sum_congr rfl ?_) hv
  intro X _
  rw [mul_comm, generator_symmetric s i j X T]

theorem strip_blocked {G : SSYT s d} {T : SYT s} (ht : Refines G T)
    {i j : Fin k} (h : i.val + 1 = j.val) (hs : letters G i = letters G j)
    (hb : ¬ CanSwap T i j) : axial T i j = 1 := by
  rcases blocked_axial T h hb with ⟨_,ha⟩|⟨hc,_⟩
  · exact ha
  · have he : G.val (T.val.symm i) = G.val (T.val.symm j) := by
      rw [← ht, ← ht, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hs]
    have hh := T.val.symm.injective (equal_letter_strip G _ _ he hc)
    omega

end FourierSchur.Tableaux

end
end

-- Coset
section

/-!
# Sorted words, the coset transform and the Schur reduction

This file works in the amplitude basis over ℂ. Each sorted content μ is
a separate block. Permutations act on positions on the left, so that
the output permutation register transforms by *right* translation.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators ComplexConjugate
namespace FourierSchur.Coset

abbrev Perm (k : ℕ) := Equiv.Perm (Fin k)
abbrev Word (k : ℕ) (D : Type) := Fin k → D
abbrev Sorted (k : ℕ) (D : Type) [LinearOrder D] := { x : Word k D // Monotone x }

variable {k : ℕ} {D : Type}

def move (g : Perm k) (x : Word k D) : Word k D := x ∘ (g⁻¹ : Perm k)

theorem move_mul (g h : Perm k) (x : Word k D) : move (g * h) x = move g (move h x) := by
  unfold move
  rw [mul_inv_rev]
  rfl

theorem move_one (x : Word k D) : move 1 x = x := rfl

theorem move_cancel (g : Perm k) (x : Word k D) : move g⁻¹ (move g x) = x := by
  rw [← move_mul, inv_mul_cancel, move_one]

variable [LinearOrder D]

def sort (x : Word k D) : Sorted k D := ⟨x ∘ Tuple.sort x, Tuple.monotone_sort x⟩

def sorter (x : Word k D) : Perm k := (Tuple.sort x)⁻¹

theorem sorter_spec (x : Word k D) : move (sorter x) x = (sort x).val := by
  unfold move sorter
  rw [inv_inv]
  rfl

theorem sorter_stable (x : Word k D) (i j : Fin k) (hij : i < j)
    (he : (sort x).val i = (sort x).val j) :
    (sorter x)⁻¹ i < (sorter x)⁻¹ j := by
  unfold sorter
  rw [inv_inv]
  exact (Tuple.eq_sort_iff.mp (rfl : Tuple.sort x = Tuple.sort x)).2 i j hij he

theorem sort_move (g : Perm k) (x : Word k D) : sort (move g x) = sort x := by
  apply Subtype.ext
  exact Tuple.comp_perm_comp_sort_eq_comp_sort (f := x) (σ := g⁻¹)

theorem sort_id (μ : Sorted k D) : sort μ.val = μ := by
  apply Subtype.ext
  change μ.val ∘ Tuple.sort μ.val = μ.val
  rw [Tuple.sort_eq_refl_iff_monotone.mpr μ.property]
  rfl

abbrev Orbit (μ : Sorted k D) := { x : Word k D // sort x = μ }
abbrev Stabilizer (μ : Sorted k D) := { h : Perm k // move h μ.val = μ.val }

def recover (μ : Sorted k D) (g : Perm k) : Orbit μ :=
  ⟨move g⁻¹ μ.val, (sort_move _ _).trans (sort_id μ)⟩

theorem send_to_sorted {μ : Sorted k D} (x : Orbit μ) : move (sorter x.val) x.val = μ.val := by
  rw [sorter_spec, x.property]

theorem recover_eq {μ : Sorted k D} (x : Orbit μ) (g : Perm k) :
    recover μ g = x ↔ move g x.val = μ.val := by
  constructor
  · intro he
    rw [← he]
    change move g (move g⁻¹ μ.val) = _
    rw [← move_mul, mul_inv_cancel, move_one]
  · intro he
    apply Subtype.ext
    change move g⁻¹ μ.val = x.val
    rw [← he, move_cancel]

def unscramble (μ : Sorted k D) (g : Perm k) : Stabilizer μ :=
  ⟨g * (sorter (recover μ g).val)⁻¹, by
    let x := recover μ g
    have hs : move (sorter x.val)⁻¹ μ.val = x.val := by
      rw [← send_to_sorted x, move_cancel]
    rw [move_mul, hs]
    exact (recover_eq x g).mp rfl⟩

/-- The reversible map in Lemma 4.1, with the sorted word retained. -/
def route (μ : Sorted k D) : Orbit μ × Stabilizer μ ≃ Perm k where
  toFun p := p.2.val * sorter p.1.val
  invFun g := (recover μ g, unscramble μ g)
  left_inv := by
    rintro ⟨x,h⟩
    have hr : recover μ (h.val * sorter x.val) = x := by
      apply (recover_eq _ _).mpr
      rw [move_mul, send_to_sorted, h.property]
    apply Prod.ext
    · exact hr
    · apply Subtype.ext
      change (h.val * sorter x.val) * (sorter (recover μ (h.val * sorter x.val)).val)⁻¹ = h.val
      rw [hr, mul_inv_cancel_right]
  right_inv := by
    intro g
    exact inv_mul_cancel_right g _

theorem recover_route (μ : Sorted k D) (x : Orbit μ) (h : Stabilizer μ) :
    recover μ (route μ (x,h)) = x := by
  exact congrArg Prod.fst ((route μ).symm_apply_apply (x,h))

theorem route_formula (μ : Sorted k D) (x : Orbit μ) (h : Stabilizer μ) :
    route μ (x,h) = h.val * sorter x.val := rfl

def amp (X : Type) [Fintype X] : ℂ := ((Real.sqrt (Fintype.card X) : ℝ) : ℂ)⁻¹

theorem amp_real (X : Type) [Fintype X] : conj (amp X) = amp X := by
  simp [amp]

theorem amp_sq (X : Type) [Fintype X] [Nonempty X] :
    amp X * amp X * (Fintype.card X : ℂ) = 1 := by
  have hp : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold amp
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast, inv_mul_cancel₀ hp]

theorem amp_prod (X Y : Type) [Fintype X] [Fintype Y] :
    amp (X × Y) = amp X * amp Y := by
  simp [amp, Fintype.card_prod, Real.sqrt_mul (Nat.cast_nonneg _), mul_comm]

theorem stab_nonempty (μ : Sorted k D) : Nonempty (Stabilizer μ) := ⟨⟨1, move_one _⟩⟩

/-- (2.5), on one content block. -/
def J (μ : Sorted k D) (ψ : Orbit μ → ℂ) (g : Perm k) : ℂ :=
  amp (Stabilizer μ) * ψ (recover μ g)

theorem J_basis (μ : Sorted k D) (x : Orbit μ) (g : Perm k) :
    J μ (fun y => if y = x then 1 else 0) g =
      if move g x.val = μ.val then amp (Stabilizer μ) else 0 := by
  simp [J, recover_eq]

def adj (μ : Sorted k D) (f : Perm k → ℂ) (x : Orbit μ) : ℂ :=
  amp (Stabilizer μ) * ∑ h : Stabilizer μ, f (route μ (x,h))

def ip {X : Type} [Fintype X] (ψ φ : X → ℂ) : ℂ := ∑ x, conj (ψ x) * φ x

theorem orbit_size [Fintype D] (μ : Sorted k D) :
    Fintype.card (Orbit μ) * Fintype.card (Stabilizer μ) = Nat.factorial k := by
  rw [← Fintype.card_prod, Fintype.card_congr (route μ), Fintype.card_perm, Fintype.card_fin]

theorem J_adj [Fintype D] (μ : Sorted k D) (ψ : Orbit μ → ℂ) (f : Perm k → ℂ) :
    ip (J μ ψ) f = ip ψ (adj μ f) := by
  unfold ip
  rw [← Equiv.sum_comp (route μ) (fun g => conj (J μ ψ g) * f g), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp only [J, recover_route, map_mul, amp_real, adj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  ac_rfl

theorem adj_J (μ : Sorted k D) (ψ : Orbit μ → ℂ) : adj μ (J μ ψ) = ψ := by
  let _ := stab_nonempty μ
  funext x
  simp only [adj, J, recover_route, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    _ = (amp (Stabilizer μ) * amp (Stabilizer μ) * Fintype.card (Stabilizer μ)) * ψ x := by ac_rfl
    _ = ψ x := by rw [amp_sq, one_mul]

theorem J_inner [Fintype D] (μ : Sorted k D) (ψ φ : Orbit μ → ℂ) :
    ip (J μ ψ) (J μ φ) = ip ψ φ := by
  rw [J_adj, adj_J]

/-- Lemma 4.4, including zero and one letter. -/
theorem J_shuffle [Fintype D] (μ : Sorted k D) :
    J μ (fun _ => amp (Orbit μ)) = fun _ => amp (Perm k) := by
  funext g
  change amp (Stabilizer μ) * amp (Orbit μ) = _
  rw [mul_comm, ← amp_prod]
  unfold amp
  rw [Fintype.card_congr (route μ)]

theorem adj_shuffle [Fintype D] (μ : Sorted k D) :
    adj μ (fun _ => amp (Perm k)) = fun _ => amp (Orbit μ) := by
  rw [← J_shuffle μ, adj_J]

/-- Actual (2.5) with every sorted output included. -/
def fullJ (ψ : Word k D → ℂ) (μ : Sorted k D) : Perm k → ℂ :=
  J μ (fun x => ψ x.val)

theorem fullJ_inner [Fintype D] (ψ φ : Word k D → ℂ) :
    (∑ μ : Sorted k D, ip (fullJ ψ μ) (fullJ φ μ)) = ip ψ φ := by
  simp only [fullJ, J_inner]
  exact Fintype.sum_fiberwise sort (fun x => conj (ψ x) * φ x)

/-- The range of a block is exactly the left-invariant subspace. -/
def LeftFixed (μ : Sorted k D) (f : Perm k → ℂ) : Prop :=
  ∀ h : Stabilizer μ, ∀ g, f (h.val * g) = f g

theorem J_leftFixed (μ : Sorted k D) (ψ : Orbit μ → ℂ) : LeftFixed μ (J μ ψ) := by
  intro h g
  have hr : recover μ (h.val * g) = recover μ g := by
    apply (recover_eq _ _).mpr
    rw [move_mul, (recover_eq (recover μ g) g).mp rfl, h.property]
  simp only [J, hr]

theorem J_adj_fixed (μ : Sorted k D) (f : Perm k → ℂ) (hf : LeftFixed μ f) :
    J μ (adj μ f) = f := by
  let _ := stab_nonempty μ
  funext g
  have he : f (sorter (recover μ g).val) = f g := by
    rw [← hf (unscramble μ g) (sorter (recover μ g).val)]
    exact congrArg f ((route μ).apply_symm_apply g)
  unfold LeftFixed at hf
  simp only [J, adj, route_formula, hf, he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, amp_sq, one_mul]

theorem J_range (μ : Sorted k D) (f : Perm k → ℂ) : (∃ ψ, J μ ψ = f) ↔ LeftFixed μ f := by
  constructor
  · rintro ⟨ψ, rfl⟩
    exact J_leftFixed μ ψ
  · exact fun hf => ⟨adj μ f, J_adj_fixed μ f hf⟩

/-- Slot action on input amplitudes. -/
def slots (μ : Sorted k D) (π : Perm k) (ψ : Orbit μ → ℂ) (x : Orbit μ) : ℂ :=
  ψ ⟨move π⁻¹ x.val, (sort_move _ _).trans x.property⟩

theorem J_slots (μ : Sorted k D) (π : Perm k) (ψ : Orbit μ → ℂ) (g : Perm k) :
    J μ (slots μ π ψ) g = J μ ψ (g * π) := by
  unfold J slots
  congr 2

section Fourier
variable {Λ : Type} {T : Λ → Type} [∀ a, Fintype (T a)]

/-- Algebraic data of (B.1) used in the index conventions. -/
structure Orthogonal (k : ℕ) (T : Λ → Type) [∀ a, Fintype (T a)] where
  ρ : ∀ a, Perm k → T a → T a → ℂ
  mul : ∀ a g h i j, ρ a (g * h) i j = ∑ l, ρ a g i l * ρ a h l j
  transpose : ∀ a g i j, ρ a g⁻¹ i j = ρ a g j i
  real : ∀ a g i j, conj (ρ a g i j) = ρ a g i j

abbrev Spectrum (T : Λ → Type) := ∀ a, T a → T a → ℂ

def fourier (R : Orthogonal k T) (f : Perm k → ℂ) : Spectrum T :=
  fun a i j => (Real.sqrt (Fintype.card (T a) / (Nat.factorial k : ℝ)) : ℂ) *
    ∑ g, R.ρ a g i j * f g

theorem fourier_inv (R : Orthogonal k T) (f : Perm k → ℂ) (a : Λ) (i j : T a) :
    fourier R (fun g => f g⁻¹) a i j = fourier R f a j i := by
  unfold fourier
  congr 1
  refine Fintype.sum_equiv (Equiv.inv (Perm k)) _ _ (fun g => ?_)
  change _ = R.ρ a g⁻¹ j i * f g⁻¹
  rw [R.transpose]

theorem fourier_left (R : Orthogonal k T) (f : Perm k → ℂ) (h : Perm k)
    (a : Λ) (i j : T a) :
    fourier R (fun g => f (h⁻¹ * g)) a i j = ∑ l, R.ρ a h i l * fourier R f a l j := by
  unfold fourier
  rw [← Equiv.sum_comp (Equiv.mulLeft h) (fun g => R.ρ a g i j * f (h⁻¹ * g))]
  simp only [show ∀ u, Equiv.mulLeft h u = h * u from fun _ => rfl, inv_mul_cancel_left, R.mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro g _
  ac_rfl

theorem fourier_right (R : Orthogonal k T) (f : Perm k → ℂ) (π : Perm k)
    (a : Λ) (i j : T a) :
    fourier R (fun g => f (g * π)) a i j = ∑ l, R.ρ a π j l * fourier R f a i l := by
  unfold fourier
  rw [← Equiv.sum_comp (Equiv.mulRight π⁻¹) (fun g => R.ρ a g i j * f (g * π))]
  simp only [show ∀ u, Equiv.mulRight π⁻¹ u = u * π⁻¹ from fun _ => rfl, inv_mul_cancel_right, R.mul, R.transpose,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro g _
  ac_rfl

theorem second_index (R : Orthogonal k T) (μ : Sorted k D) (π : Perm k)
    (ψ : Orbit μ → ℂ) (a : Λ) (i j : T a) :
    fourier R (J μ (slots μ π ψ)) a i j =
      ∑ l, R.ρ a π j l * fourier R (J μ ψ) a i l := by
  rw [show J μ (slots μ π ψ) = fun g => J μ ψ (g * π) from funext (J_slots μ π ψ),
      fourier_right]

def Fixed (R : Orthogonal k T) (μ : Sorted k D) (a : Λ) (v : T a → ℂ) : Prop :=
  ∀ h : Stabilizer μ, ∀ i, (∑ l, R.ρ a h.val i l * v l) = v i

theorem first_index (R : Orthogonal k T) (μ : Sorted k D) (ψ : Orbit μ → ℂ)
    (a : Λ) (j : T a) : Fixed R μ a (fun i => fourier R (J μ ψ) a i j) := by
  intro h i
  have he : (fun g => J μ ψ (h.val⁻¹ * g)) = J μ ψ := by
    funext g
    rw [← J_leftFixed μ ψ h (h.val⁻¹ * g), mul_inv_cancel_left]
  rw [← fourier_left, he]

theorem height_support (R : Orthogonal k T) (μ : Sorted k D) (ψ : Orbit μ → ℂ)
    (a : Λ) (hzero : ∀ v, Fixed R μ a v → v = 0) (i j : T a) :
    fourier R (J μ ψ) a i j = 0 := by
  exact congrFun (hzero _ (first_index R μ ψ a j)) i

theorem fixed_preimage (R : Orthogonal k T) (hF : Function.Injective (fourier R))
    (μ : Sorted k D) (f : Perm k → ℂ)
    (hf : ∀ a j, Fixed R μ a (fun i => fourier R f a i j)) : LeftFixed μ f := by
  intro h g
  have he : (fun u => f (h.val⁻¹ * u)) = f := by
    apply hF
    funext a i j
    rw [fourier_left]
    exact hf a j h i
  simpa only [inv_mul_cancel_left] using (congrFun he (h.val * g)).symm

/-- Complete range characterization, using Fourier bijectivity from B.2. -/
theorem fourier_range (R : Orthogonal k T) (hF : Function.Bijective (fourier R))
    (μ : Sorted k D) (w : Spectrum T) :
    (∃! ψ, fourier R (J μ ψ) = w) ↔ (∀ a j, Fixed R μ a (fun i => w a i j)) := by
  constructor
  · rintro ⟨ψ, rfl, _⟩
    exact first_index R μ ψ
  · intro hw
    obtain ⟨f, rfl⟩ := hF.surjective w
    have hf := fixed_preimage R hF.injective μ f hw
    refine ⟨adj μ f, congrArg (fourier R) (J_adj_fixed μ f hf), ?_⟩
    intro ψ he
    rw [← hF.injective he, adj_J]

/-- Matrix with one nonzero shape and one nonzero column. -/
def column (a : Λ) (v : T a → ℂ) (j : T a) : Spectrum T :=
  fun b i l => if h : b = a then if (h ▸ l : T a) = j then v (h ▸ i) else 0 else 0

theorem column_fixed (R : Orthogonal k T) (μ : Sorted k D)
    (a : Λ) (v : T a → ℂ) (hv : Fixed R μ a v) (j : T a) (b : Λ) (l : T b) :
    Fixed R μ b (fun i => column a v j b i l) := by
  intro h i
  by_cases hb : b = a
  · subst b
    by_cases hl : l = j
    · simpa [column, hl] using hv h i
    · simp [column, hl]
  · simp [column, hb]

/-- (2.6): each invariant refinement column has one and only one word
preimage. Its phase is fixed, with no free phase factor. -/
theorem schur_preimage (R : Orthogonal k T) (hF : Function.Bijective (fourier R))
    (μ : Sorted k D) (a : Λ) (v : T a → ℂ) (hv : Fixed R μ a v) (j : T a) :
    ∃! ψ, fourier R (J μ ψ) = column a v j := by
  exact (fourier_range R hF μ _).mpr (column_fixed R μ a v hv j)

/-- The ideal forward and reverse maps of Algorithm 4.1, per content.
The decoder may write an arbitrary collection of output registers. -/
theorem algorithm41 {Y : Type} (R : Orthogonal k T)
    (F : (Perm k → ℂ) ≃ Spectrum T) (hF : ⇑F = fourier R)
    (μ : Sorted k D) (a : Λ) (v : T a → ℂ) (hv : Fixed R μ a v) (j : T a)
    (decode : Spectrum T → Y) (encode : Y → Spectrum T) (y : Y)
    (hd : decode (column a v j) = y) (he : encode y = column a v j) :
    ∃ ψ, fourier R (J μ ψ) = column a v j ∧
      decode (F (J μ ψ)) = y ∧ adj μ (F.symm (encode y)) = ψ := by
  have hbij : Function.Bijective (fourier R) := hF ▸ F.bijective
  obtain ⟨ψ, hw, _⟩ := schur_preimage R hbij μ a v hv j
  have hs : F (J μ ψ) = column a v j := (congrFun hF _).trans hw
  refine ⟨ψ, hw, ?_, ?_⟩
  · rw [hs, hd]
  · rw [he, ← hs, F.symm_apply_apply, adj_J]

end Fourier

section Accuracy
variable {A B C E : Type} [MetricSpace A] [MetricSpace B] [MetricSpace C] [MetricSpace E]

/-- Error is evaluated on the ideal images, even when inputs are entangled
with idle workspace. No success projection occurs. -/
theorem forward_reverse_error (U : A ≃ᵢ B) (x : A) (y : B) :
    dist (U.symm y) x = dist (U x) y := by
  rw [← U.dist_eq, U.apply_symm_apply, dist_comm]

/-- Error accounting for both calls of Lemma 4.4. -/
theorem shuffle_error (orders : A ≃ᵢ B) (coset : C ≃ᵢ B) (x : A) (u : B) (s : C) (δ : ℝ)
    (ho : dist (orders x) u ≤ δ / 2) (hc : dist (coset s) u ≤ δ / 2) :
    dist (coset.symm (orders x)) s ≤ δ ∧ dist (orders.symm (coset s)) x ≤ δ := by
  rw [forward_reverse_error, forward_reverse_error, dist_comm (orders x) (coset s)]
  have hd := dist_triangle (coset s) u (orders x)
  rw [dist_comm u] at hd
  exact ⟨by linarith, by linarith⟩

/-- The three calls in Lemma 3.1 incur one third of the budget each.
The same estimate applies to the inverse on the ideal output. -/
theorem schur_error (U : A ≃ᵢ B) (V : B ≃ᵢ C) (W : C ≃ᵢ E)
    (x : A) (j : B) (f : C) (y : E) (ε : ℝ)
    (hj : dist (U x) j ≤ ε / 3) (hf : dist (V j) f ≤ ε / 3) (hd : dist (W f) y ≤ ε / 3) :
    dist (W (V (U x))) y ≤ ε ∧ dist (U.symm (V.symm (W.symm y))) x ≤ ε := by
  have h₁ := dist_triangle (V (U x)) (V j) f
  rw [V.dist_eq] at h₁
  have h₂ := dist_triangle (W (V (U x))) (W f) y
  rw [W.dist_eq] at h₂
  have h : dist (W (V (U x))) y ≤ ε := by linarith
  exact ⟨h, (forward_reverse_error ((U.trans V).trans W) x y).le.trans h⟩

/-- Quantitative choice of N in Lemma 4.1. -/
theorem preparation_budget (k N δ : ℝ) (hk : 0 ≤ k) (hN : 1 ≤ N)
    (hδ : 0 < δ) (hsize : 32 * k / δ ≤ N) : 2 * k / N ^ 2 ≤ δ := by
  have hkN := (div_le_iff₀ hδ).mp hsize
  have hnon : 0 < N := lt_of_lt_of_le zero_lt_one hN
  apply (div_le_iff₀ (pow_pos hnon 2)).mpr
  have hsq : N ≤ N ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hsq hδ.le]

end Accuracy

end FourierSchur.Coset

end
end
