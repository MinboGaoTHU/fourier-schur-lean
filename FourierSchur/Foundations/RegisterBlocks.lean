import FourierSchur.Foundations.GateBounds
import FourierSchur.Foundations.CircuitModel
import FourierSchur.Foundations.MatrixMultiplication
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RepresentationTheory.Character
import Mathlib.Analysis.Calculus.Deriv.ZPow

-- Slot Blocks
section

/-! The symmetric-group decomposition in (B.2). Arbitrary letter matrices
act on the semistandard index and leave the standard index untouched. -/
set_option autoImplicit false
open scoped Classical
noncomputable section
open FourierSchur.Tableaux FourierSchur.SchurBasis
namespace FourierSchur.SlotBlocks

variable {k d : ℕ} {s t : Shape k}
abbrev words (k d : ℕ) := Word k d → ℂ
abbrev labels (k d : ℕ) := SchurLabel k d → ℂ
abbrev Y (s : Shape k) := YoungIrrep.Y (YoungForm.young k) s

def S (k d : ℕ) : words k d ≃ₗ[ℂ] labels k d :=
  schurEquiv (YoungForm.young k) Canonical.vectors (SchurAssembly.irreps _)
    (Canonical.complete k) (Identification.separation _ _)

def slots (g : Perm k) (x : words k d) : words k d := fun w => x (w ∘ g)

def readBlock (G : SSYT s d) : labels k d →ₗ[ℂ] (SYT s → ℂ) where
  toFun x P := x ⟨s,G,P⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem slot_action (g : Perm k) (x : words k d) (G : SSYT s d) :
    readBlock G (S k d (slots g x)) = Y s g (readBlock G (S k d x)) := by
  let R := YoungForm.young k
  let φ := fun w : Coset.Orbit (μ G) => x w.val
  have h : Coset.fullJ (slots g x) (μ G) = Coset.J (μ G) (Coset.slots (μ G) g φ) := by
    unfold Coset.fullJ
    apply congrArg (Coset.J (μ G))
    funext w
    simp only [Coset.slots, Coset.move, slots, inv_inv, φ]
  funext P
  change (∑ T, coeff R (Canonical.vectors s G) T *
        Coset.fourier (action R) (Coset.fullJ (slots g x) (μ G)) s T P) =
    ∑ Q, (action R).ρ s g P Q * ∑ T, coeff R (Canonical.vectors s G) T *
        Coset.fourier (action R) (Coset.J (μ G) φ) s T Q
  rw [h]
  simp only [Coset.second_index, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl

def oneBlock (G : SSYT s d) (v : SYT s → ℂ) (l : SchurLabel k d) : ℂ :=
  if h : l.1 = s then
    if (h ▸ l.2.1 : SSYT s d) = G then v (h ▸ l.2.2) else 0
  else 0

def injectBlock (G : SSYT s d) : (SYT s → ℂ) →ₗ[ℂ] labels k d where
  toFun := oneBlock G
  map_add' v w := by
    funext l
    rcases l with ⟨a,H,P⟩
    by_cases h : a = s
    · subst a
      by_cases h' : H = G <;> simp [oneBlock,h']
    · simp [oneBlock,h]
  map_smul' c v := by
    funext l
    rcases l with ⟨a,H,P⟩
    by_cases h : a = s
    · subst a
      by_cases h' : H = G <;> simp [oneBlock,h']
    · simp [oneBlock,h]

theorem read_self (G : SSYT s d) (v : SYT s → ℂ) :
    readBlock G (injectBlock G v) = v := by
  ext P
  simp [readBlock,injectBlock,oneBlock]

theorem read_distinct (G H : SSYT s d) (hne : H ≠ G) (v : SYT s → ℂ) :
    readBlock H (injectBlock G v) = 0 := by
  ext P
  simp [readBlock,injectBlock,oneBlock,hne]

theorem read_other (G : SSYT s d) (H : SSYT t d) (hne : t ≠ s) (v : SYT s → ℂ) :
    readBlock H (injectBlock G v) = 0 := by
  ext P
  simp [readBlock,injectBlock,oneBlock,hne]

def liftBlock (G : SSYT s d) : (SYT s → ℂ) →ₗ[ℂ] words k d :=
  (S k d).symm.toLinearMap.comp (injectBlock G)

theorem apply_lift (G : SSYT s d) (v : SYT s → ℂ) :
    S k d (liftBlock G v) = injectBlock G v :=
  (S k d).apply_symm_apply _

theorem lift_slots (G : SSYT s d) (g : Perm k) (v : SYT s → ℂ) :
    liftBlock G (Y s g v) = slots g (liftBlock G v) := by
  apply (S k d).injective
  funext l
  rcases l with ⟨a,H,P⟩
  change readBlock H (S k d (liftBlock G (Y s g v))) P =
    readBlock H (S k d (slots g (liftBlock G v))) P
  rw [slot_action, apply_lift, apply_lift]
  by_cases h : a = s
  · subst a
    by_cases h' : H = G
    · subst H
      rw [read_self, read_self]
    · rw [read_distinct _ _ h', read_distinct _ _ h', map_zero]
  · rw [read_other _ _ h, read_other _ _ h, map_zero]

def tensor (k : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) : words k d →ₗ[ℂ] words k d :=
  (Matrix.of (fun x y : Word k d => Branching.tensorPower U x y)).toLin'

theorem tensor_slots (U : Matrix (Fin d) (Fin d) ℂ) (g : Perm k) (x : words k d) :
    tensor k U (slots g x) = slots g (tensor k U x) :=
  funext (Branching.slot_commutes U g x)

def component (U : Matrix (Fin d) (Fin d) ℂ) (G : SSYT s d) (H : SSYT t d) :
    (Y s).IntertwiningMap (Y t) where
  toLinearMap := (readBlock H).comp ((S k d).toLinearMap.comp
      ((tensor k U).comp (liftBlock G)))
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    change readBlock H (S k d (tensor k U (liftBlock G (Y s g v)))) =
      Y t g (readBlock H (S k d (tensor k U (liftBlock G v))))
    rw [lift_slots, tensor_slots, slot_action]

theorem no_mixing (U : Matrix (Fin d) (Fin d) ℂ) (G : SSYT s d) (H : SSYT t d)
    (hne : s ≠ t) (v : SYT s → ℂ) :
    readBlock H (S k d (tensor k U (liftBlock G v))) = 0 := by
  letI : (Y s).IsIrreducible := YoungIrrep.irreducible _ _
  letI : (Y t).IsIrreducible := YoungIrrep.irreducible _ _
  have h := Orthogonality.inter_zero (YoungIrrep.inequivalent (YoungForm.young k) hne)
    (component U G H)
  exact congrArg (fun f : (Y s).IntertwiningMap (Y t) => f.toLinearMap v) h

theorem multiplicity_action (U : Matrix (Fin d) (Fin d) ℂ) (G H : SSYT s d) :
    ∃ c : ℂ, ∀ v : SYT s → ℂ,
      readBlock H (S k d (tensor k U (liftBlock G v))) = c • v := by
  letI : (Y s).IsIrreducible := YoungIrrep.irreducible _ _
  obtain ⟨c,h⟩ := Orthogonality.inter_scalar (component U G H)
  exact ⟨c, fun v => congrArg (fun f => f v) h⟩

end FourierSchur.SlotBlocks

end
end

-- Letter Action
section

/-! Letter action on arbitrary Schur superpositions. The coefficients are
independent of the standard tableau. -/
set_option autoImplicit false
open scoped Classical
open FourierSchur.Tableaux FourierSchur.SlotBlocks
noncomputable section
namespace FourierSchur.LetterAction

variable {k d : ℕ} {s t : Shape k}

theorem decomposition (x : words k d) :
    ∑ a : Shape k, ∑ G : SSYT a d, liftBlock G (readBlock G (S k d x)) = x := by
  apply (S k d).injective
  simp only [map_sum, apply_lift]
  funext l
  rcases l with ⟨s,H,P⟩
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single H]
    · exact congrFun (read_self H (readBlock H (S k d x))) P
    · intro G _ h
      exact congrFun (read_distinct G H (Ne.symm h) (readBlock G (S k d x))) P
    · simp
  · intro t _ h
    exact Finset.sum_eq_zero fun G _ =>
      congrFun (read_other G H (Ne.symm h) (readBlock G (S k d x))) P
  · simp

def matrix (s : Shape k) (U : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (SSYT s d) (SSYT s d) ℂ :=
  Matrix.of fun H G => Classical.choose (multiplicity_action U G H)

theorem action (U : Matrix (Fin d) (Fin d) ℂ) (x : words k d) (H : SSYT s d) (P : SYT s) :
    Canonical.transform (tensor k U x) ⟨s,H,P⟩ =
      ∑ G : SSYT s d, matrix s U H G * Canonical.transform x ⟨s,G,P⟩ := by
  change readBlock H (S k d (tensor k U x)) P =
    ∑ G : SSYT s d, matrix s U H G * readBlock G (S k d x) P
  conv_lhs => rw [← decomposition x]
  simp only [map_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single s]
  · exact Finset.sum_congr rfl fun G _ =>
      congrFun (Classical.choose_spec (multiplicity_action U G H)
        (readBlock G (S k d x))) P
  · intro t _ h
    exact Finset.sum_eq_zero fun G _ =>
      congrFun (no_mixing U G H h (readBlock G (S k d x))) P
  · simp

theorem width_preserved (U : Matrix (Fin d) (Fin d) ℂ) (x : words k d) (w : ℕ)
    (h : ∀ l : SchurLabel k d, w < width l.1 → Canonical.transform x l = 0) :
    ∀ l : SchurLabel k d, w < width l.1 → Canonical.transform (tensor k U x) l = 0 := by
  rintro ⟨s,H,P⟩ hw
  rw [action]
  exact Finset.sum_eq_zero fun G _ => by rw [h ⟨s,G,P⟩ hw,mul_zero]

end FourierSchur.LetterAction

end
end

-- Double Centralizer
section

/-!
# The commutant of the slot action, Lemma B.3

The matrix coefficients of tensor powers, considered as functions on
pairs of words, contain the constant one and are closed under pointwise
products. Their common fibers are exactly the simultaneous slot orbits.
Finite interpolation therefore gives every matrix commuting with slots.
-/
set_option autoImplicit false
open scoped Classical
open FourierSchur.Tableaux FourierSchur.SlotBlocks
noncomputable section
namespace FourierSchur.DoubleCentralizer

section Interpolate
variable {A I : Type*} (F : A → I → ℂ)

theorem shifted_sum (s : Finset I) (c f g : I → ℂ) (z : ℂ) :
    ∑ i ∈ s, (c i * (f i - z)) * g i =
      (∑ i ∈ s, c i * (f i * g i)) - z * ∑ i ∈ s, c i * g i := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Finite interpolation in dual form. Each induction step kills one
sample by subtracting its value times the constant function. -/
theorem interpolate (hone : ∃ a, ∀ i, F a i = 1)
    (hmul : ∀ a b, ∃ e, ∀ i, F e i = F a i * F b i)
    (f : I → ℂ) (hsep : ∀ i j, (∀ a, F a i = F a j) → f i = f j)
    (s : Finset I) (c : I → ℂ) (hc : ∀ a, ∑ i ∈ s, c i * F a i = 0) :
    ∑ i ∈ s, c i * f i = 0 := by
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases h : ∀ i ∈ s, ∀ j ∈ s, f i = f j
    · obtain ⟨a,ha⟩ := hone
      rcases s.eq_empty_or_nonempty with rfl|⟨j,hj⟩
      · simp
      have hz : ∑ i ∈ s, c i = 0 := by simpa only [ha, mul_one] using hc a
      calc
        _ = ∑ i ∈ s, c i * f j := Finset.sum_congr rfl fun i hi => by rw [h i hi j hj]
        _ = 0 := by rw [← Finset.sum_mul, hz, zero_mul]
    push Not at h
    obtain ⟨x,hx,y,hy,hxy⟩ := h
    obtain ⟨a,ha⟩ := not_forall.mp (mt (hsep x y) hxy)
    have reduced (j : I) (hj : j ∈ s) :
        ∑ i ∈ s, (c i * (F a i - F a j)) * f i = 0 := by
      rw [← Finset.add_sum_erase _ _ hj, sub_self, mul_zero, zero_mul, zero_add]
      refine ih _ (Finset.erase_ssubset hj) (fun i => c i * (F a i - F a j)) ?_
      intro b
      obtain ⟨e,he⟩ := hmul a b
      rw [Finset.sum_erase_eq_sub hj, sub_self, mul_zero, zero_mul, sub_zero, shifted_sum]
      simp only [← he, hc, mul_zero, sub_zero]
    have hx' := reduced x hx
    have hy' := reduced y hy
    rw [shifted_sum, sub_eq_zero] at hx' hy'
    exact (mul_eq_mul_right_iff.mp (hx'.symm.trans hy')).resolve_left ha
end Interpolate

variable {k d : ℕ}

abbrev LetterMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Operator (k d : ℕ) := Module.End ℂ (words k d)
abbrev Pair (k d : ℕ) := Word k d × Word k d

def probe (M : LetterMatrix d) (p : Pair k d) : ℂ :=
  Branching.tensorPower M p.1 p.2

theorem probe_one (k d : ℕ) : ∃ M : LetterMatrix d, ∀ p : Pair k d, probe M p = 1 := by
  exact ⟨Matrix.of (fun _ _ => 1), fun p => by simp [probe, Branching.tensorPower]⟩

theorem probe_product (k : ℕ) (A B : LetterMatrix d) :
    ∃ M : LetterMatrix d, ∀ p : Pair k d, probe M p = probe A p * probe B p := by
  refine ⟨Matrix.of (fun i j => A i j * B i j), fun p => ?_⟩
  simp [probe, Branching.tensorPower, Finset.prod_mul_distrib]

def pairWord (p : Pair k d) : Fin k → Fin d × Fin d := fun i => (p.1 i, p.2 i)

def countProbe (z : Fin d × Fin d) : LetterMatrix d :=
  Matrix.of fun i j => if (i,j) = z then 2 else 1

theorem probe_count (p : Pair k d) (z : Fin d × Fin d) :
    probe (countProbe z) p = (2 : ℂ) ^ Fintype.card {i // pairWord p i = z} := by
  change (∏ i, if pairWord p i = z then (2 : ℂ) else 1) = _
  rw [← Finset.prod_filter, Finset.prod_const, Fintype.card_subtype]

/-- Equality of all monomials forces equality of each letter-pair
multiplicity. Permuting within fibers then gives one common slot permutation. -/
theorem orbit_of_monomials (p q : Pair k d)
    (h : ∀ M : LetterMatrix d, probe M p = probe M q) :
    ∃ g : Perm k, p.1 ∘ g = q.1 ∧ p.2 ∘ g = q.2 := by
  have hc (z : Fin d × Fin d) :
      Fintype.card {i // pairWord q i = z} = Fintype.card {i // pairWord p i = z} := by
    have he := (h (countProbe z)).symm
    rw [probe_count, probe_count] at he
    apply pow_right_injective₀ (by norm_num : (0 : ℕ) < 2) (by norm_num)
    exact_mod_cast he
  let e := fun z => (Fintype.card_eq.mp (hc z)).some
  refine ⟨Equiv.ofFiberEquiv e, ?_, ?_⟩
  · exact funext fun i => congrArg Prod.fst (Equiv.ofFiberEquiv_map e i)
  · exact funext fun i => congrArg Prod.snd (Equiv.ofFiberEquiv_map e i)

def SlotCommutant (T : Operator k d) : Prop :=
  ∀ (g : Perm k) (x : words k d), T (slots g x) = slots g (T x)

theorem slot_single (g : Perm k) (y : Word k d) :
    slots g (Pi.single (y ∘ g) (1 : ℂ)) = Pi.single y 1 := by
  funext w
  have he : w ∘ g = y ∘ g ↔ w = y := ⟨fun h => funext fun i => by
    simpa using congrFun h (g.symm i), fun h => by rw [h]⟩
  simp only [slots, Pi.single_apply, he]

theorem entry_invariant {T : Operator k d} (hT : SlotCommutant T) (g : Perm k)
    (x y : Word k d) :
    LinearMap.toMatrix' T (x ∘ g) (y ∘ g) = LinearMap.toMatrix' T x y := by
  exact (congrFun (hT g (Pi.single (y ∘ g) 1)) x).symm.trans
    (congrArg (fun w => T w x) (slot_single g y))

def dualEntry (f : Operator k d →ₗ[ℂ] ℂ) (x y : Word k d) : ℂ :=
  f (Matrix.single x y (1 : ℂ)).toLin'

theorem dual_expansion (f : Operator k d →ₗ[ℂ] ℂ) (T : Operator k d) :
    f T = ∑ x, ∑ y, dualEntry f x y * LinearMap.toMatrix' T x y := by
  conv_lhs =>
    rw [← Matrix.toLin'_toMatrix' T, Matrix.matrix_eq_sum_single (LinearMap.toMatrix' T)]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  let a := LinearMap.toMatrix' T x y
  have he : Matrix.single x y a = a • Matrix.single x y (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [he, map_smul, map_smul, smul_eq_mul, mul_comm]
  rfl

theorem tensor_expansion (k : ℕ) (f : Operator k d →ₗ[ℂ] ℂ) (M : LetterMatrix d) :
    f (tensor k M) = ∑ x, ∑ y, dualEntry f x y * ∏ i : Fin k, M (x i) (y i) := by
  rw [dual_expansion f (tensor k M)]
  simp only [tensor, LinearMap.toMatrix'_toLin', Matrix.of_apply]
  rfl

theorem annihilator_commutant {T : Operator k d} (hT : SlotCommutant T)
    (f : Operator k d →ₗ[ℂ] ℂ) (hf : ∀ M : LetterMatrix d, f (tensor k M) = 0) : f T = 0 := by
  rw [dual_expansion f T, ← Fintype.sum_prod_type']
  refine interpolate (probe (k := k) (d := d)) (probe_one k d) (probe_product k)
    (fun p => LinearMap.toMatrix' T p.1 p.2) ?_ Finset.univ
    (fun p => dualEntry f p.1 p.2) ?_
  · intro p q h
    obtain ⟨g, hx, hy⟩ := orbit_of_monomials p q h
    rw [← hx, ← hy, entry_invariant hT]
  · intro M
    rw [Fintype.sum_prod_type, ← hf M]
    exact (tensor_expansion k f M).symm

def unitarySpan (k d : ℕ) : Submodule ℂ (Operator k d) :=
  Submodule.span ℂ (Set.range fun U : unitary (LetterMatrix d) => tensor k U.val)

theorem commutant_unitary_span {T : Operator k d} (hT : SlotCommutant T) :
    T ∈ unitarySpan k d := by
  by_contra h
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem h
  apply hf
  apply annihilator_commutant hT f
  apply UnitaryDensity.unitary_density (fun M => f (tensor k M)) (dualEntry f)
    (tensor_expansion k f)
  exact fun U => hker (Submodule.subset_span ⟨U,rfl⟩)

end FourierSchur.DoubleCentralizer

end
end

-- Highest Weight
section

/-! The multiplicity action in (B.2) extends to the full matrix monoid.
We use the upper-triangular Borel with rows and letters numbered from zero. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Tableaux FourierSchur.SlotBlocks FourierSchur.LetterAction
open Matrix ComplexConjugate
namespace FourierSchur.HighestWeight

variable {k d : ℕ} {s : Shape k}
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def powerMatrix (k : ℕ) (U : Mat d) : Matrix (Word k d) (Word k d) ℂ :=
  Matrix.of (Branching.tensorPower U)

theorem powerMatrix_diagonal (k : ℕ) (v : Fin d → ℂ) :
    powerMatrix k (diagonal v) = diagonal (fun w => ∏ i, v (w i)) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [powerMatrix, Branching.tensorPower]
  · rw [diagonal_apply_ne _ h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (diagonal_apply_ne _ hi)

theorem powerMatrix_one (k d : ℕ) : powerMatrix k (1 : Mat d) = 1 := by
  rw [← diagonal_one, powerMatrix_diagonal]
  simp

theorem powerMatrix_mul (k : ℕ) (U V : Mat d) :
    powerMatrix k (U * V) = powerMatrix k U * powerMatrix k V := by
  ext x z
  simp only [powerMatrix, Matrix.of_apply, Branching.tensorPower, Matrix.mul_apply,
    Fintype.prod_sum, Finset.prod_mul_distrib]

theorem powerMatrix_adjoint (k : ℕ) (U : Mat d) :
    powerMatrix k Uᴴ = (powerMatrix k U)ᴴ := by
  ext x y
  simp [powerMatrix, Branching.tensorPower]

theorem tensor_eq (k : ℕ) (U : Mat d) :
    tensor k U = (powerMatrix k U).toLin' := rfl

theorem tensor_one (k d : ℕ) (x : words k d) : tensor k (1 : Mat d) x = x := by
  rw [tensor_eq, powerMatrix_one, toLin'_one]
  rfl

theorem tensor_mul (k : ℕ) (U V : Mat d) (x : words k d) :
    tensor k (U*V) x = tensor k U (tensor k V x) := by
  simp only [tensor_eq, powerMatrix_mul, toLin'_mul]
  rfl

theorem entry (U : Mat d) (G H : SSYT s d) (P : SYT s) :
    Canonical.transform (tensor k U (Canonical.basis ⟨s,G,P⟩)) ⟨s,H,P⟩ =
      matrix s U H G := by
  rw [LetterAction.action]
  simp [Canonical.decode]

theorem inner_entry (U : Mat d) (G H : SSYT s d) (P : SYT s) :
    Coset.ip (Canonical.basis ⟨s,H,P⟩) (tensor k U (Canonical.basis ⟨s,G,P⟩)) =
      matrix s U H G :=
  (SchurBasis.schur_entry (YoungForm.young k) Canonical.vectors
    (SchurAssembly.irreps _) (Canonical.complete k) _ _).trans (entry U G H P)

theorem matrix_one (s : Shape k) (d : ℕ) : matrix s (1 : Mat d) = 1 := by
  obtain ⟨P⟩ := YoungIrrep.nonempty_syt s
  ext H G
  rw [← entry _ G H P, tensor_one, Canonical.decode]
  simp [Matrix.one_apply]

theorem matrix_mul (s : Shape k) (U V : Mat d) :
    matrix s (U * V) = matrix s U * matrix s V := by
  obtain ⟨P⟩ := YoungIrrep.nonempty_syt s
  ext H G
  rw [← entry _ G H P, tensor_mul, LetterAction.action, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun A _ => congrArg (matrix s U H A * ·) (entry V G A P)

theorem matrix_adjoint (s : Shape k) (U : Mat d) :
    matrix s Uᴴ = (matrix s U)ᴴ := by
  obtain ⟨P⟩ := YoungIrrep.nonempty_syt s
  ext H G
  rw [conjTranspose_apply, ← inner_entry _ G H P, ← inner_entry _ H G P]
  simp only [Coset.ip, tensor_eq, powerMatrix_adjoint, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Matrix.conjTranspose_apply, starRingEnd_apply, star_sum, star_mul,
    star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl

def monoidRep (s : Shape k) (d : ℕ) : Representation ℂ (Mat d) (SSYT s d → ℂ) where
  toFun U := (matrix s U).toLin'
  map_one' := by rw [matrix_one, toLin'_one]; rfl
  map_mul' U V := by rw [matrix_mul, toLin'_mul]; rfl

def unitaryRep (s : Shape k) (d : ℕ) :
    Representation ℂ (unitary (Mat d)) (SSYT s d → ℂ) where
  toFun U := (matrix s U.val).toLin'
  map_one' := (monoidRep s d).map_one
  map_mul' U V := (monoidRep s d).map_mul U.val V.val

theorem matrix_unitary (s : Shape k) (U : unitary (Mat d)) :
    matrix s U.val ∈ unitary (Matrix (SSYT s d) (SSYT s d) ℂ) := by
  change (matrix s U.val)ᴴ * matrix s U.val = 1 ∧ matrix s U.val * (matrix s U.val)ᴴ = 1
  rw [← matrix_adjoint, ← matrix_mul, ← matrix_mul]
  have h : U.valᴴ * U.val = 1 ∧ U.val * U.valᴴ = 1 := U.property
  rw [h.1, h.2, matrix_one]
  exact ⟨rfl,rfl⟩

/-- Multiplicities of the individual letters. -/
def weight (G : SSYT s d) (j : Fin d) : ℕ :=
  (Finset.univ.filter (fun c => G.val c = j)).card

/-- Row lengths padded with zeros up to the ambient alphabet size. -/
def shapeWeight (s : Shape k) (d : ℕ) (i : Fin d) : ℕ :=
  (Finset.univ.filter (fun c : Cell s => (row c).val = i.val)).card

/-- The row-filled semistandard tableau. -/
def highest (s : Shape k) (hd : height s ≤ d) : SSYT s d :=
  ⟨fun c => ⟨(row c).val, lt_of_lt_of_le
    (show (row c).val < height s from Finset.le_sup
      (f := fun z : Fin k × Fin k => z.1.val + 1) c.property) hd⟩,
    fun _ _ h => h.1, fun _ _ _ h => h⟩

theorem highest_weight (s : Shape k) (hd : height s ≤ d) :
    weight (highest s hd) = shapeWeight s d := by
  funext j
  unfold weight shapeWeight
  congr 1
  ext c
  simp [highest, Fin.ext_iff]

theorem weight_sum (G : SSYT s d) : ∑ i, weight G i = k := by
  simpa [weight, Fintype.card_coe, s.property.1] using
    (Finset.sum_fiberwise Finset.univ G.val (fun _ => (1 : ℕ)))

theorem weight_first (G : SSYT s d) (j : Fin d) :
    ∑ i ∈ Finset.Iic j, weight G i =
      (Finset.univ.filter (fun c => G.val c ≤ j)).card := by
  simpa only [weight, Finset.card_eq_sum_ones, Finset.mem_Iic] using
    (Finset.sum_fiberwise_eq_sum_filter Finset.univ (Finset.Iic j) G.val (fun _ => (1 : ℕ)))

/-- Every other weight is below the shape in dominance order. -/
theorem weight_dominance (G : SSYT s d) (j : Fin d) :
    ∑ i ∈ Finset.Iic j, weight G i ≤ ∑ i ∈ Finset.Iic j, shapeWeight s d i := by
  rw [← highest_weight s (height_le G), weight_first, weight_first]
  apply Finset.card_le_card
  intro c hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans
    (show (highest s (height_le G)).val c ≤ G.val c from row_le_letter G c)
    (Finset.mem_filter.mp hc).2⟩

theorem shapeWeight_antitone (s : Shape k) (d : ℕ) : Antitone (shapeWeight s d) := by
  intro i j hij
  let cols (r : Fin d) := (Finset.univ.filter
    (fun c : Cell s => (row c).val = r.val)).image Tableaux.col
  have hcard (r : Fin d) : shapeWeight s d r = (cols r).card := by
    symm
    apply Finset.card_image_iff.mpr
    intro c hc e he h
    exact Subtype.ext (Prod.ext (Fin.ext (((Finset.mem_filter.mp hc).2).trans
      ((Finset.mem_filter.mp he).2).symm)) h)
  rw [hcard, hcard]
  apply Finset.card_le_card
  intro b hb
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
  have hj : (row c).val = j.val := (Finset.mem_filter.mp hc).2
  let a : Fin k := ⟨i.val, by omega⟩
  have hle : a ≤ row c := show i.val ≤ (row c).val by omega
  let e : Cell s := ⟨(a,Tableaux.col c),s.property.2
    (show (a,Tableaux.col c) ≤ c.val from ⟨hle,le_rfl⟩) c.property⟩
  exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩

theorem label_degree (G : SSYT s d) :
    ∑ c, (G.val c).val = ∑ i, weight G i * i.val := by
  simpa [weight] using
    (Finset.sum_fiberwise' Finset.univ G.val (fun j => j.val)).symm

theorem degree_min (G : SSYT s d) :
    ∑ c : Cell s, (row c).val ≤ ∑ c, (G.val c).val :=
  Finset.sum_le_sum fun c _ => row_le_letter G c

theorem degree_strict (G : SSYT s d) (hd : height s ≤ d) (h : G ≠ highest s hd) :
    ∑ c : Cell s, (row c).val < ∑ c, (G.val c).val := by
  obtain ⟨c,hc⟩ := Function.ne_iff.mp (show G.val ≠ (highest s hd).val from
    fun he => h (Subtype.ext he))
  apply Finset.sum_lt_sum (fun c _ => row_le_letter G c)
  exact ⟨c,Finset.mem_univ _,lt_of_le_of_ne (row_le_letter G c) (fun he => hc (Fin.ext he.symm))⟩

theorem unique_highest (G : SSYT s d) (hd : height s ≤ d)
    (h : weight G = shapeWeight s d) : G = highest s hd := by
  by_contra hne
  have hlt := degree_strict G hd hne
  change ∑ c, ((highest s hd).val c).val < ∑ c, (G.val c).val at hlt
  rw [label_degree, label_degree, highest_weight, h] at hlt
  exact lt_irrefl _ hlt

theorem basis_support (G : SSYT s d) (P : SYT s) (x : Word k d)
    (hx : Canonical.basis ⟨s,G,P⟩ x ≠ 0) : Coset.sort x = SchurBasis.μ G := by
  by_contra he
  apply hx
  simp [Canonical.basis, SchurBasis.schurBasis, SchurBasis.extend, he]

theorem word_reindex (G : SSYT s d) (x : Word k d)
    (h : Coset.sort x = SchurBasis.μ G) :
    ∃ e : Cell s ≃ Fin k, ∀ c, x (e c) = G.val c := by
  let T := standardize G
  have hs : x ∘ Tuple.sort x = letters G := congrArg Subtype.val h
  exact ⟨T.val.trans (Tuple.sort x), fun c =>
    (congrFun hs (T.val c)).trans (standardize_refines G c)⟩

theorem basis_degree (G : SSYT s d) (P : SYT s) (x : Word k d)
    (hx : Canonical.basis ⟨s,G,P⟩ x ≠ 0) :
    ∑ i, (x i).val = ∑ c, (G.val c).val := by
  obtain ⟨e,he⟩ := word_reindex G x (basis_support G P x hx)
  exact (Fintype.sum_equiv e _ _ fun c => congrArg (fun x : Fin d => x.val) (he c).symm).symm

theorem basis_monomial (G : SSYT s d) (P : SYT s) (x : Word k d)
    (hx : Canonical.basis ⟨s,G,P⟩ x ≠ 0) (v : Fin d → ℂ) :
    ∏ i, v (x i) = ∏ j, v j ^ weight G j := by
  obtain ⟨e,he⟩ := word_reindex G x (basis_support G P x hx)
  calc
    _ = ∏ c, v (G.val c) := (Fintype.prod_equiv e _ _ fun c => congrArg v (he c).symm).symm
    _ = _ := by simpa [weight] using (Finset.prod_fiberwise' Finset.univ G.val v).symm

theorem diagonal_basis (G : SSYT s d) (P : SYT s) (v : Fin d → ℂ) :
    tensor k (diagonal v) (Canonical.basis ⟨s,G,P⟩) =
      (∏ j, v j ^ weight G j) • Canonical.basis ⟨s,G,P⟩ := by
  funext x
  rw [tensor_eq, powerMatrix_diagonal, Matrix.toLin'_apply, Matrix.mulVec_diagonal,
    Pi.smul_apply, smul_eq_mul]
  by_cases hx : Canonical.basis ⟨s,G,P⟩ x = 0
  · simp [hx]
  · rw [basis_monomial G P x hx v]

theorem matrix_diagonal (s : Shape k) (v : Fin d → ℂ) :
    matrix s (diagonal v) = diagonal (fun G => ∏ j, v j ^ weight G j) := by
  obtain ⟨P⟩ := YoungIrrep.nonempty_syt s
  ext H G
  rw [← inner_entry _ G H P, diagonal_basis, diagonal_apply]
  have hs (c : ℂ) (x y : words k d) : Coset.ip x (c • y) = c * Coset.ip x y := by
    simp only [Coset.ip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ac_rfl
  rw [hs, Canonical.orthonormal]
  by_cases h : H = G <;> simp [h]

/-- A nonconstant upper-triangular transition strictly lowers the sum of
the zero-based letters. -/
theorem upper_power {U : Mat d} (hu : U.IsUpperTriangular) (x y : Word k d)
    (h : ∑ i, (y i).val ≤ ∑ i, (x i).val) :
    powerMatrix k U x y = powerMatrix k (diagonal U.diag) x y := by
  by_cases he : x = y
  · subst y
    simp [powerMatrix, Branching.tensorPower]
  have hx : ∃ i, y i < x i := by
    by_contra! hn
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact h.not_gt (Finset.sum_lt_sum (fun j _ => show (x j).val ≤ (y j).val from hn j)
      ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hn i) (fun heq => hi (Fin.ext heq))⟩)
  obtain ⟨i, hi⟩ := hx
  rw [powerMatrix_diagonal, diagonal_apply_ne _ he]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hu hi)

theorem upper_entry {U : Mat d} (hu : U.IsUpperTriangular) (G H : SSYT s d)
    (h : ∑ i, weight G i * i.val ≤ ∑ i, weight H i * i.val) :
    matrix s U H G = matrix s (diagonal U.diag) H G := by
  obtain ⟨P⟩ := YoungIrrep.nonempty_syt s
  rw [← inner_entry _ G H P, ← inner_entry _ G H P]
  unfold Coset.ip
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : Canonical.basis ⟨s,H,P⟩ x = 0
  · simp [hx]
  apply congrArg (conj (Canonical.basis ⟨s,H,P⟩ x) * ·)
  simp only [tensor_eq, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : Canonical.basis ⟨s,G,P⟩ y = 0
  · simp [hy]
  rw [upper_power hu x y]
  rw [basis_degree _ _ _ hx, basis_degree _ _ _ hy, label_degree, label_degree]
  exact h

def e (G : SSYT s d) : SSYT s d → ℂ := Pi.single G 1

theorem e_ne_zero (G : SSYT s d) : e G ≠ 0 := by
  intro h
  have he := congrFun h G
  simp [e] at he

theorem diagonal_action (G : SSYT s d) (v : Fin d → ℂ) :
    monoidRep s d (diagonal v) (e G) = (∏ i, v i ^ weight G i) • e G := by
  change matrix s (diagonal v) *ᵥ Pi.single G 1 = _
  rw [matrix_diagonal, Matrix.diagonal_mulVec_single]
  ext H
  by_cases h : H = G <;> simp [e, h]

theorem rep_e (s : Shape k) (U : Mat d) (G H : SSYT s d) :
    monoidRep s d U (e G) H = matrix s U H G := by
  change (matrix s U *ᵥ Pi.single G 1) H = _
  rw [Matrix.mulVec_single_one]
  rfl

theorem upper_top {U : Mat d} (hu : U.IsUpperTriangular) (G : SSYT s d)
    (hmin : ∀ H : SSYT s d, ∑ c, (G.val c).val ≤ ∑ c, (H.val c).val) :
    monoidRep s d U (e G) = monoidRep s d (diagonal U.diag) (e G) := by
  funext H
  rw [rep_e, rep_e]
  exact upper_entry hu G H (by rw [← label_degree, ← label_degree]; exact hmin H)

/-- The row-filled line is a Borel eigenline, including singular upper-triangular matrices. -/
theorem highest_line {U : Mat d} (hu : U.IsUpperTriangular) (s : Shape k)
    (hd : height s ≤ d) :
    monoidRep s d U (e (highest s hd)) =
      (∏ i, U i i ^ shapeWeight s d i) • e (highest s hd) := by
  rw [upper_top hu (highest s hd) (fun H => degree_min H),
    diagonal_action, highest_weight]
  rfl

theorem highest_unipotent {U : Mat d} (hu : U.IsUpperTriangular)
    (hdiag : ∀ i, U i i = 1) (s : Shape k) (hd : height s ≤ d) :
    monoidRep s d U (e (highest s hd)) = e (highest s hd) := by
  rw [highest_line hu s hd]
  simp [hdiag]

/-- Every raising root subgroup fixes the vector, for arbitrary complex parameter. -/
theorem no_raising (s : Shape k) (hd : height s ≤ d) {i j : Fin d} (hij : i < j)
    (t : ℂ) :
    monoidRep s d (transvection i j t) (e (highest s hd)) = e (highest s hd) := by
  apply highest_unipotent
  · intro a b hab
    change b < a at hab
    simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> first | omega | simp
  · intro a
    simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> first | omega | simp

theorem diagonal_unitary (v : Fin d → ℂ) (hv : ∀ i, ‖v i‖ = 1) :
    diagonal v ∈ unitary (Mat d) := by
  have ha : (diagonal v)ᴴ = diagonal (fun i => conj (v i)) := by
    ext i j
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  change (diagonal v)ᴴ * diagonal v = 1 ∧ diagonal v * (diagonal v)ᴴ = 1
  rw [ha, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  simp [Complex.conj_mul', Complex.mul_conj', hv]

def HasWeight (s : Shape k) (a : Fin d → ℕ) (w : SSYT s d → ℂ) : Prop :=
  ∀ (v : Fin d → ℂ) (hv : ∀ i, ‖v i‖ = 1),
    unitaryRep s d ⟨diagonal v,diagonal_unitary v hv⟩ w = (∏ i, v i ^ a i) • w

theorem hasWeight_e (G : SSYT s d) : HasWeight s (weight G) (e G) :=
  fun v _ => diagonal_action G v

theorem hasWeight_highest (s : Shape k) (hd : height s ≤ d) :
    HasWeight s (shapeWeight s d) (e (highest s hd)) := by
  rw [← highest_weight s hd]
  exact hasWeight_e _

theorem character_separation (a b : Fin d → ℕ)
    (he : ∀ (v : Fin d → ℂ), (∀ i, ‖v i‖ = 1) →
      ∏ i, v i ^ a i = ∏ i, v i ^ b i) : a = b := by
  funext i
  let n := a i + b i + 1
  have hn : n ≠ 0 := by unfold n; omega
  let z := Complex.exp (2 * Real.pi * Complex.I / n)
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn
  let v : Fin d → ℂ := fun j => if j = i then z else 1
  have hv (j : Fin d) : ‖v j‖ = 1 := by
    unfold v
    split
    · exact hz.norm'_eq_one hn
    · exact norm_one
  apply hz.pow_inj (by unfold n; omega) (by unfold n; omega)
  have h (c : Fin d → ℕ) : ∏ j, v j ^ c j = z ^ c i := by
    rw [Finset.prod_eq_single i]
    · simp [v]
    · intro j _ hji; simp [v, hji]
    · simp
  exact (h a).symm.trans ((he v hv).trans (h b))

theorem weight_support {a : Fin d → ℕ} {w : SSYT s d → ℂ} (hw : HasWeight s a w)
    (G : SSYT s d) (hg : w G ≠ 0) : weight G = a := by
  apply character_separation
  intro v hv
  have h := congrFun (hw v hv) G
  change (matrix s (diagonal v) *ᵥ w) G = _ at h
  rw [matrix_diagonal, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h
  exact mul_right_cancel₀ hg h

theorem highest_eigenspace (s : Shape k) (hd : height s ≤ d) (w : SSYT s d → ℂ)
    (hw : HasWeight s (shapeWeight s d) w) :
    w = w (highest s hd) • e (highest s hd) := by
  funext G
  by_cases h : G = highest s hd
  · simp [h, e]
  · have hz : w G = 0 := by
      by_contra hn
      exact h (unique_highest G hd (weight_support hw G hn))
    simp [e, h, hz]

theorem dominant_weight {a : Fin d → ℕ} {w : SSYT s d → ℂ} (hw : HasWeight s a w)
    (hne : w ≠ 0) (j : Fin d) :
    ∑ i ∈ Finset.Iic j, a i ≤ ∑ i ∈ Finset.Iic j, shapeWeight s d i := by
  obtain ⟨G,hg⟩ := Function.ne_iff.mp hne
  rw [← weight_support hw G hg]
  exact weight_dominance G j

end FourierSchur.HighestWeight

end
end

-- Partition
section

/-! Padded partitions and lower-set shapes, including the empty diagram. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Partition
open Tableaux HighestWeight
open scoped Classical
variable {d k : ℕ}

abbrev Addr (l : Fin d → ℕ) := Σ i, Fin (l i)

theorem in_row (s : Shape k) (i : Fin d) (j : ℕ) :
    j < shapeWeight s d i ↔ ∃ c : Cell s, (row c).val = i.val ∧ (col c).val = j := by
  let p (a : Fin k) := ∃ c : Cell s, (row c).val = i.val ∧ col c = a
  have hc : shapeWeight s d i = (Finset.univ.filter p).card := by
    rw [shapeWeight]
    have he : Finset.univ.filter p =
        (Finset.univ.filter (fun c : Cell s => (row c).val = i.val)).image col := by
      ext a
      simp [p]
    rw [he]
    symm
    apply Finset.card_image_iff.mpr
    intro a ha b hb he'
    exact Subtype.ext (Prod.ext (Fin.ext ((Finset.mem_filter.mp ha).2.trans
      (Finset.mem_filter.mp hb).2.symm)) he')
  have hp : ∀ a b : Fin k, a ≤ b → p b → p a := by
    rintro a b hab ⟨c,hr,rfl⟩
    exact ⟨⟨(row c,a),s.property.2 (show (row c,a) ≤ c.val from ⟨le_rfl,hab⟩) c.property⟩,hr,rfl⟩
  rw [hc]
  constructor
  · intro h
    have hj : j < k := h.trans_le ((Finset.card_filter_le _ _).trans_eq (by simp))
    obtain ⟨c,hc',hc''⟩ := (Fin.lt_card_filter_univ_iff_apply_of_imp p (fun i j => hp j i) (j := ⟨j,hj⟩)).mp h
    exact ⟨c,hc',congrArg Fin.val hc''⟩
  · rintro ⟨c,hr,rfl⟩
    exact (Fin.lt_card_filter_univ_iff_apply_of_imp p (fun i j => hp j i) (j := col c)).mpr ⟨c,hr,rfl⟩

def box (s : Shape k) (d : ℕ) (a : Addr (shapeWeight s d)) : Cell s :=
  Classical.choose ((in_row s a.1 a.2.val).mp a.2.isLt)

theorem box_specs (s : Shape k) (d : ℕ) (a : Addr (shapeWeight s d)) :
    (row (box s d a)).val = a.1.val ∧ (col (box s d a)).val = a.2.val :=
  Classical.choose_spec ((in_row s a.1 a.2.val).mp a.2.isLt)

theorem addr_ext {l : Fin d → ℕ} {a b : Addr l} (hi : a.1.val = b.1.val)
    (hj : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨i',j'⟩
  have he : i = i' := Fin.ext hi
  subst i'
  exact congrArg (Sigma.mk i) (Fin.ext hj)

theorem box_bijective (s : Shape k) (hd : height s ≤ d) :
    Function.Bijective (box s d) := by
  constructor
  · intro a b h
    apply addr_ext
    · rw [← (box_specs s d a).1,← (box_specs s d b).1,h]
    · rw [← (box_specs s d a).2,← (box_specs s d b).2,h]
  · intro c
    let i : Fin d := ⟨(row c).val, lt_of_lt_of_le (show (row c).val < height s from
      Finset.le_sup (f := fun z : Fin k × Fin k => z.1.val + 1) c.property) hd⟩
    let a : Addr (shapeWeight s d) := ⟨i,⟨(col c).val,(in_row s i _).mpr ⟨c,rfl,rfl⟩⟩⟩
    exact ⟨a,Subtype.ext (Prod.ext (Fin.ext (box_specs s d a).1) (Fin.ext (box_specs s d a).2))⟩

theorem row_bound (l : Fin d → ℕ) (hl : Antitone l) (a : Addr l) :
    a.1.val < ∑ i, l i := by
  have he : (∑ _i ∈ Finset.Iic a.1, (1 : ℕ)) = a.1.val + 1 := by simp
  apply Nat.lt_of_succ_le
  rw [Nat.succ_eq_add_one, ← he]
  refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  intro i hi
  exact (Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt a.2.isLt)).trans (hl (Finset.mem_Iic.mp hi))

def location (l : Fin d → ℕ) (hl : Antitone l) (a : Addr l) :
    Fin (∑ i, l i) × Fin (∑ i, l i) :=
  (⟨a.1.val,row_bound l hl a⟩,⟨a.2.val,a.2.isLt.trans_le
    (Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))⟩)

theorem location_injective (l : Fin d → ℕ) (hl : Antitone l) :
    Function.Injective (location l hl) := by
  intro a b h
  exact addr_ext (congrArg (fun z => z.1.val) h) (congrArg (fun z => z.2.val) h)

def diagram (l : Fin d → ℕ) (hl : Antitone l) : Shape (∑ i, l i) :=
  ⟨Finset.univ.image (location l hl), by
    rw [Finset.card_image_of_injective _ (location_injective l hl), Finset.card_univ,
      Fintype.card_sigma]; simp, by
    intro b a hab hb
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hb
    have h₁ : a.1.val ≤ c.1.val := hab.1
    have h₂ : a.2.val ≤ c.2.val := hab.2
    let i : Fin d := ⟨a.1.val,h₁.trans_lt c.1.isLt⟩
    let j : Fin (l i) := ⟨a.2.val,(h₂.trans_lt c.2.isLt).trans_le (hl (show i ≤ c.1 from h₁))⟩
    exact Finset.mem_image.mpr ⟨⟨i,j⟩,Finset.mem_univ _,rfl⟩⟩

theorem diagram_height (l : Fin d → ℕ) (hl : Antitone l) : height (diagram l hl) ≤ d := by
  apply Finset.sup_le
  intro x hx
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  exact a.1.isLt

theorem diagram_weight (l : Fin d → ℕ) (hl : Antitone l) :
    shapeWeight (diagram l hl) d = l := by
  funext i
  have he (j : ℕ) : j < shapeWeight (diagram l hl) d i ↔ j < l i := by
    rw [in_row]
    constructor
    · rintro ⟨⟨c,hc⟩,hr,hj⟩
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hc
      have h : a.1 = i := Fin.ext hr
      change a.2.val = j at hj
      rw [← h, ← hj]
      exact a.2.isLt
    · intro hj
      let a : Addr l := ⟨i,⟨j,hj⟩⟩
      exact ⟨⟨location l hl a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩,rfl,rfl⟩
  exact le_antisymm (le_of_not_gt (fun h => lt_irrefl _ ((he _).mp h)))
    (le_of_not_gt (fun h => lt_irrefl _ ((he _).mpr h)))

theorem shape_of_partition (l : Fin d → ℕ) (hl : Antitone l) :
    ∃ s : Shape (∑ i, l i), height s ≤ d ∧ shapeWeight s d = l :=
  ⟨diagram l hl,diagram_height l hl,diagram_weight l hl⟩

end FourierSchur.Partition

end
end

-- Unitary Irrep
section

/-!
# Irreducibility and separation of the letter action, Lemma B.3

The slot commutant contains matrix units between the tableau multiplicity
copies. Its equality with the linear span of the unitary tensor powers
therefore supplies the full endomorphism algebra on each multiplicity
space, with independent actions on distinct shapes.
-/
set_option autoImplicit false
open scoped Classical
open FourierSchur.Tableaux FourierSchur.SlotBlocks FourierSchur.DoubleCentralizer
open FourierSchur.LetterAction FourierSchur.HighestWeight
noncomputable section
namespace FourierSchur.UnitaryIrrep

variable {k d : ℕ} {s t : Shape k}

/-- Carries the entire standard-tableau copy G to the copy H. -/
def copyUnit (H G : SSYT s d) : Operator k d :=
  (liftBlock H).comp ((readBlock G).comp (S k d).toLinearMap)

theorem copyUnit_commutes (H G : SSYT s d) : SlotCommutant (copyUnit H G) := by
  intro g x
  change liftBlock H (readBlock G (S k d (slots g x))) =
    slots g (liftBlock H (readBlock G (S k d x)))
  rw [slot_action, lift_slots]

theorem copyUnit_mem (H G : SSYT s d) : copyUnit H G ∈ unitarySpan k d :=
  commutant_unitary_span (copyUnit_commutes H G)

/-- Compression to the multiplicity matrix at one fixed standard tableau. -/
def compress (P : SYT s) (d : ℕ) :
    Operator k d →ₗ[ℂ] Matrix (SSYT s d) (SSYT s d) ℂ where
  toFun T := Matrix.of fun H G => readBlock H (S k d (T (liftBlock G (fun _ => 1)))) P
  map_add' T T' := by ext; simp
  map_smul' c T := by ext; simp

theorem compress_apply (P : SYT s) (T : Operator k d) (H G : SSYT s d) :
    compress P d T H G = readBlock H (S k d (T (liftBlock G (fun _ => 1)))) P := rfl

theorem compress_tensor (P : SYT s) (M : Mat d) :
    compress P d (tensor k M) = matrix s M := by
  ext H G
  rw [compress_apply, Classical.choose_spec (multiplicity_action M G H) (fun _ => 1)]
  simp [matrix]

theorem compress_copy (P : SYT s) (H G : SSYT s d) :
    compress P d (copyUnit H G) = Matrix.single H G 1 := by
  ext X Y
  rw [compress_apply, Matrix.single_apply]
  change readBlock X (S k d (liftBlock H (readBlock G (S k d
    (liftBlock Y (fun _ => 1)))))) P = _
  rw [apply_lift, apply_lift]
  by_cases h : X = H
  · subst X
    rw [read_self]
    by_cases g : G = Y
    · subst Y
      simp [read_self]
    · simp [read_distinct Y G g, g]
  · simp [read_distinct H X h, Ne.symm h]

theorem compress_other (P : SYT t) (H G : SSYT s d) (h : s ≠ t) :
    compress P d (copyUnit H G) = 0 := by
  ext X Y
  rw [compress_apply]
  change readBlock X (S k d (liftBlock H _)) P = 0
  rw [apply_lift, read_other H X h.symm]
  rfl

def matrixSpan (s : Shape k) (d : ℕ) : Submodule ℂ (Matrix (SSYT s d) (SSYT s d) ℂ) :=
  Submodule.span ℂ (Set.range fun U : unitary (Mat d) => matrix s U.val)

theorem matrix_unit_mem (H G : SSYT s d) : Matrix.single H G 1 ∈ matrixSpan s d := by
  obtain ⟨P⟩ := YoungIrrep.nonempty_syt s
  rw [← compress_copy P H G]
  have hmap : unitarySpan k d ≤ (matrixSpan s d).comap (compress P d) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨U,rfl⟩
    change compress P d (tensor k U.val) ∈ matrixSpan s d
    rw [compress_tensor]
    exact Submodule.subset_span ⟨U,rfl⟩
  exact hmap (copyUnit_mem H G)

theorem matrix_span_top (s : Shape k) (d : ℕ) : matrixSpan s d = ⊤ := by
  apply top_unique
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  apply Submodule.sum_mem
  intro H _
  apply Submodule.sum_mem
  intro G _
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using
    (matrixSpan s d).smul_mem (M H G) (matrix_unit_mem H G)

/-- The invariant subspace is stable under all complex endomorphisms. -/
theorem invariant (W : Subrepresentation (unitaryRep s d))
    {x : SSYT s d → ℂ} (hx : x ∈ W.toSubmodule)
    (M : Matrix (SSYT s d) (SSYT s d) ℂ) : M.toLin' x ∈ W.toSubmodule := by
  have hm : M ∈ matrixSpan s d := by rw [matrix_span_top]; trivial
  unfold matrixSpan at hm
  induction hm using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨U,rfl⟩ := h
    exact W.apply_mem_toSubmodule U hx
  | zero => rw [map_zero,LinearMap.zero_apply]; exact W.toSubmodule.zero_mem
  | add _ _ _ _ h h' => rw [map_add]; exact W.toSubmodule.add_mem h h'
  | smul c _ _ h => rw [map_smul]; exact W.toSubmodule.smul_mem c h

theorem irreducible (s : Shape k) (d : ℕ) [Nonempty (SSYT s d)] :
    (unitaryRep s d).IsIrreducible := by
  have hnt : (⊤ : Subrepresentation (unitaryRep s d)) ≠ ⊥ := by
    intro h
    exact top_ne_bot (α := Submodule ℂ (SSYT s d → ℂ)) (congrArg Subrepresentation.toSubmodule h)
  let : Nontrivial (Subrepresentation (unitaryRep s d)) := ⟨⊤,⊥,hnt⟩
  apply IsSimpleOrder.of_forall_eq_top
  intro W hw
  have hw' : W.toSubmodule ≠ ⊥ := fun h => hw (Subrepresentation.toSubmodule_injective h)
  obtain ⟨x,hx,hne⟩ := W.toSubmodule.ne_bot_iff.mp hw'
  obtain ⟨G,hG⟩ := Function.ne_iff.mp hne
  change x G ≠ 0 at hG
  apply Subrepresentation.toSubmodule_injective
  change W.toSubmodule = ⊤
  apply top_unique
  intro y _
  let M : Matrix (SSYT s d) (SSYT s d) ℂ :=
    Matrix.of fun H J => if J = G then y H / x G else 0
  have hy : M.toLin' x = y := by
    funext H
    simp [M,Matrix.mulVec,dotProduct,ite_mul,hG]
  exact hy ▸ invariant W hx M

theorem irreducible_height (s : Shape k) (hd : height s ≤ d) :
    (unitaryRep s d).IsIrreducible := by
  let : Nonempty (SSYT s d) := ⟨highest s hd⟩
  exact irreducible s d

/-- The isotypic projector lies in the same span, acting independently
of all other shapes. -/
def shapeProjection (s : Shape k) (d : ℕ) : Operator k d :=
  ∑ G : SSYT s d, copyUnit G G

theorem shapeProjection_mem (s : Shape k) (d : ℕ) :
    shapeProjection s d ∈ unitarySpan k d :=
  Submodule.sum_mem _ fun G _ => copyUnit_mem G G

theorem compress_identity (P : SYT s) (d : ℕ) :
    compress P d (shapeProjection s d) = 1 := by
  simp only [shapeProjection,map_sum,compress_copy,Matrix.sum_single_one]

theorem compress_zero (P : SYT t) (d : ℕ) (hne : s ≠ t) :
    compress P d (shapeProjection s d) = 0 := by
  simp [shapeProjection,compress_other P _ _ hne]

theorem compressed_intertwiner (f : (unitaryRep s d).IntertwiningMap (unitaryRep t d))
    (P : SYT s) (Q : SYT t) {T : Operator k d} (hT : T ∈ unitarySpan k d)
    (v : SSYT s d → ℂ) :
    f ((compress P d T).toLin' v) = (compress Q d T).toLin' (f v) := by
  unfold unitarySpan at hT
  induction hT using Submodule.span_induction with
  | mem T h =>
    obtain ⟨U,rfl⟩ := h
    rw [compress_tensor, compress_tensor]
    exact Representation.IntertwiningMap.isIntertwining _ _ f U v
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, map_add, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, map_add, ha, hb]
  | smul c _ _ h => rw [map_smul, map_smul, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul, h]

theorem inter_zero (hne : s ≠ t)
    (f : (unitaryRep s d).IntertwiningMap (unitaryRep t d)) (v : SSYT s d → ℂ) : f v = 0 := by
  obtain ⟨P⟩ := YoungIrrep.nonempty_syt s
  obtain ⟨Q⟩ := YoungIrrep.nonempty_syt t
  have h := compressed_intertwiner f P Q (shapeProjection_mem s d) v
  rw [compress_identity, compress_zero _ _ hne, Matrix.toLin'_one,
    LinearMap.id_apply, map_zero, LinearMap.zero_apply] at h
  exact h

theorem inequivalent (hd : height s ≤ d) (hne : s ≠ t) :
    ¬ Nonempty ((unitaryRep s d).Equiv (unitaryRep t d)) := by
  rintro ⟨f⟩
  let v : SSYT s d → ℂ := fun _ => 1
  have hz : f v = 0 := inter_zero hne f.toIntertwiningMap v
  have he : v = 0 := f.injective (hz.trans (map_zero f).symm)
  exact one_ne_zero (congrFun he (highest s hd))

/-- The simultaneous action on arbitrary word superpositions. -/
theorem joint_action (U : Mat d) (g : Perm k) (x : words k d) (H : SSYT s d) (P : SYT s) :
    S k d (tensor k U (slots g x)) ⟨s,H,P⟩ =
      ∑ G : SSYT s d, matrix s U H G * (Y s g (readBlock G (S k d x))) P := by
  refine (LetterAction.action U (slots g x) H P).trans ?_
  apply Finset.sum_congr rfl
  intro G _
  exact congrArg (matrix s U H G * ·) (congrFun (slot_action g x G) P)

/-- Lemma B.3, in coordinates on the direct sum over shapes.
The linear equivalence S has one summand per shape, indexed by pairs
of semistandard and standard tableaux. The two actions are irreducible
on their respective indices, and the highest-weight line is specified
by its torus character and the upper-triangular character. -/
theorem schur_weyl (k d : ℕ) :
    (∀ (x y : words k d), Coset.ip (S k d x) (S k d y) = Coset.ip x y) ∧
    (∀ (U : unitary (Mat d)) (g : Perm k) (x : words k d),
      tensor k U.val (slots g x) = slots g (tensor k U.val x)) ∧
    (∀ (U : unitary (Mat d)) (g : Perm k) (x : words k d)
      (s : Shape k) (H : SSYT s d) (P : SYT s),
      S k d (tensor k U.val (slots g x)) ⟨s,H,P⟩ =
        ∑ G : SSYT s d, matrix s U.val H G * (Y s g (readBlock G (S k d x))) P) ∧
    (∀ s : Shape k, Nonempty (SSYT s d) ↔ height s ≤ d) ∧
    (∀ s : Shape k, height s ≤ d →
      (unitaryRep s d).IsIrreducible ∧ (Y s).IsIrreducible ∧
      (∃ v : SSYT s d → ℂ, v ≠ 0 ∧ HasWeight s (shapeWeight s d) v ∧
        (∀ U : Mat d, U.IsUpperTriangular →
          monoidRep s d U v = (∏ i, U i i ^ shapeWeight s d i) • v))) ∧
    (∀ s t : Shape k, height s ≤ d → s ≠ t →
      ¬ Nonempty ((unitaryRep s d).Equiv (unitaryRep t d)) ∧
      ¬ Nonempty ((Y s).Equiv (Y t))) := by
  refine ⟨Canonical.inner, fun U => tensor_slots U.val, fun U g x _ => joint_action U.val g x,
    fun a => ⟨fun ⟨G⟩ => height_le G, fun h => ⟨highest a h⟩⟩, ?_, ?_⟩
  · intro a ha
    exact ⟨irreducible_height a ha, YoungIrrep.irreducible _ _,
      e (highest a ha), e_ne_zero _, hasWeight_highest a ha, fun _ h => highest_line h a ha⟩
  · intro a b ha h
    exact ⟨inequivalent ha h, YoungIrrep.inequivalent _ h⟩

end FourierSchur.UnitaryIrrep

end
end

-- Casimir
section

/-!
Lemma B.8 on the actual Schur multiplicity spaces.  We differentiate the
polynomial extension of the unitary action.  The identity obtained by
moving a tangent vector past a matrix gives the bracket upon a second
differentiation and proves conjugation covariance for invertible matrices.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix Matrix.Norms.Operator
open Matrix Finset
namespace FourierSchur.Casimir
open Tableaux LetterAction HighestWeight SlotBlocks

variable {k d : ℕ} {s : Shape k}

abbrev Block (s : Shape k) (d : ℕ) := Matrix (SSYT s d) (SSYT s d) ℂ
abbrev Space (s : Shape k) (d : ℕ) := SSYT s d → ℂ

theorem entry_diff (G H : SSYT s d) : Differentiable ℂ (fun U : Mat d => matrix s U H G) := by
  obtain ⟨P⟩ := YoungIrrep.nonempty_syt s
  simp_rw [← inner_entry _ G H P]
  simp only [Coset.ip, tensor, Matrix.toLin'_apply, Matrix.mulVec_apply_eq_sum, Matrix.of_apply,
    Branching.tensorPower]
  apply Differentiable.fun_sum
  intro x _
  apply Differentiable.const_mul
  apply Differentiable.fun_sum
  intro y _
  apply Differentiable.mul_const
  generalize (univ : Finset (Fin k)) = u
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (Matrix.entryLinearMap ℂ ℂ (x i) (y i)).toContinuousLinearMap.differentiable.mul ih

theorem matrix_diff (s : Shape k) (d : ℕ) :
    Differentiable ℂ (matrix s : Mat d → Block s d) := by
  have he : (matrix s : Mat d → Block s d) =
      fun U => ∑ H, ∑ G, matrix s U H G • Matrix.single H G (1 : ℂ) := by
    funext U
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single (matrix s U)
  rw [he]
  exact Differentiable.fun_sum fun H _ => Differentiable.fun_sum fun G _ =>
    (entry_diff G H).smul (differentiable_const _)

def D (s : Shape k) (d : ℕ) : Mat d →L[ℂ] Block s d :=
  fderiv ℂ (matrix s) (1 : Mat d)

def curve (X : Mat d) (t : ℂ) := 1 + t • X

theorem curve_diff (X : Mat d) : HasDerivAt (curve X) X 0 := by
  simpa only [one_smul] using! (((hasDerivAt_id' (0 : ℂ)).smul_const X).const_add (1 : Mat d))

theorem derived (s : Shape k) (X : Mat d) :
    HasDerivAt (fun t => matrix s (curve X t)) (D s d X) 0 := by
  exact ((matrix_diff s d 1).hasFDerivAt).comp_hasDerivAt_of_eq 0 (curve_diff X) (by simp [curve])

theorem tangent (s : Shape k) (X U : Mat d) :
    D s d (U * X) * matrix s U = matrix s U * D s d (X * U) := by
  have h := (derived s (U * X)).mul_const (matrix s U)
  have h' := (derived s (X * U)).const_mul (matrix s U)
  have e : (fun t => matrix s (curve (U * X) t) * matrix s U) =
      fun t => matrix s U * matrix s (curve (X * U) t) := by
    funext t
    rw [← matrix_mul, ← matrix_mul]
    simp [curve, mul_add, add_mul, mul_assoc]
  rw [e] at h
  exact h.unique h'

theorem bracket (s : Shape k) (X Y : Mat d) :
    D s d X * D s d Y - D s d Y * D s d X = D s d (X * Y - Y * X) := by
  have hd (Z : Mat d) : HasDerivAt (fun t : ℂ => D s d X + t • D s d Z) (D s d Z) 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0 : ℂ)).smul_const (D s d Z)).const_add (D s d X))
  have h := (hd (Y * X)).mul (derived s Y)
  have h' := (derived s Y).mul (hd (X * Y))
  have e : ((fun t : ℂ => D s d X + t • D s d (Y * X)) * (fun t => matrix s (curve Y t))) =
      (fun t => matrix s (curve Y t)) * (fun t : ℂ => D s d X + t • D s d (X * Y)) := by
    funext t
    simpa [curve, mul_add, add_mul] using tangent s X (curve Y t)
  rw [e] at h
  have eq := h.unique h'
  simp only [curve, zero_smul, add_zero, matrix_one, mul_one, one_mul] at eq
  rw [map_sub]
  rw [sub_eq_sub_iff_add_eq_add, add_comm, eq, add_comm]

def unit (s : Shape k) (a b : Fin d) : Module.End ℂ (Space s d) :=
  (D s d (Matrix.single a b 1)).toLin'

theorem relations (s : Shape k) (d : ℕ) :
    Branching.MatrixUnitRelations (unit s (d := d)) := by
  intro a b i j
  unfold unit
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
    ← Matrix.toLin'_mul, ← map_sub, bracket, map_sub, map_sub]
  by_cases h : b = i
  · subst i
    by_cases h' : a = j
    · subst j
      simp [single_mul_single_same]
    · simp [single_mul_single_same, single_mul_single_of_ne _ _ _ _ (Ne.symm h'), h']
  · by_cases h' : a = j
    · subst j
      simp [single_mul_single_same, single_mul_single_of_ne _ _ _ _ h, h]
    · simp [single_mul_single_of_ne _ _ _ _ h, single_mul_single_of_ne _ _ _ _ (Ne.symm h'), h, h']

theorem derived_entry (s : Shape k) (X : Mat d) (H G : SSYT s d) :
    HasDerivAt (fun t => matrix s (curve X t) H G) (D s d X H G) 0 :=
  (Matrix.entryLinearMap ℂ ℂ H G).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (derived s X)

theorem derived_basis (X : Mat d) (G : SSYT s d) :
    HasDerivAt (fun t => monoidRep s d (curve X t) (e G)) ((D s d X).toLin' (e G)) 0 := by
  apply hasDerivAt_pi.mpr
  intro H
  simp_rw [rep_e]
  change HasDerivAt _ ((D s d X *ᵥ Pi.single G 1) H) _
  rw [mulVec_single_one]
  exact derived_entry s X H G

theorem raising (s : Shape k) (hd : height s ≤ d) (i j : Fin d) (hij : i < j) :
    unit s i j (e (highest s hd)) = 0 := by
  have h := derived_basis (Matrix.single i j 1) (highest s hd)
  have he (t : ℂ) : curve (Matrix.single i j 1) t = transvection i j t := by
    simp [curve, transvection, Matrix.smul_single]
  simp_rw [he, no_raising s hd hij] at h
  exact h.unique (hasDerivAt_const _ _)

theorem diagonal_curve (i : Fin d) (t : ℂ) :
    curve (Matrix.single i i 1) t = diagonal (fun j => if j = i then 1 + t else 1) := by
  ext a b
  by_cases h : a = b
  · subst b
    by_cases e : a = i <;> simp [curve, e, Ne.symm]
  · simp [curve, Matrix.single_apply, h]
    grind

theorem diagonal (G : SSYT s d) (i : Fin d) :
    unit s i i (e G) = (weight G i : ℂ) • e G := by
  have h := derived_basis (Matrix.single i i 1) G
  have he (t : ℂ) : monoidRep s d (curve (Matrix.single i i 1) t) (e G) =
      (1 + t) ^ weight G i • e G := by
    rw [diagonal_curve, diagonal_action, Finset.prod_eq_single_of_mem i (mem_univ _)]
    · simp
    · intro j _ hji
      simp [hji]
  simp_rw [he] at h
  apply h.unique
  simpa only [add_zero, one_pow, mul_one] using!
    ((((hasDerivAt_id' (0 : ℂ)).const_add 1).pow (weight G i)).smul_const (e G))

theorem expansion (s : Shape k) (U V : Mat d) (i j : Fin d) :
    (D s d (U * Matrix.single i j 1 * V)).toLin' =
      ∑ a, ∑ b, (U a i * V j b) • unit s a b := by
  have he (a b : Fin d) : (U * Matrix.single i j 1 * V : Mat d) a b = U a i * V j b := by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    · intro t _ ht
      rw [mul_single_apply_of_ne _ _ _ _ _ ht, zero_mul]
  rw [Matrix.matrix_eq_sum_single (U * Matrix.single i j 1 * V)]
  simp only [map_sum, he]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  unfold unit
  rw [← map_smul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

theorem left_move (s : Shape k) (U V : Mat d) (h : U * V = 1) (i j : Fin d) :
    unit s i j * monoidRep s d U =
    ∑ a, ∑ b, (V a i * U j b) • (monoidRep s d U * unit s a b) := by
  have he := tangent s (V * Matrix.single i j 1) U
  rw [← mul_assoc, h, one_mul] at he
  have q := congrArg Matrix.toLin' he
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, expansion] at q
  change unit s i j * monoidRep s d U =
    monoidRep s d U * (∑ a, ∑ b, (V a i * U j b) • unit s a b) at q
  simpa only [mul_sum, mul_smul_comm] using q

theorem right_move (s : Shape k) (U V : Mat d) (h : V * U = 1) (i j : Fin d) :
    monoidRep s d U * unit s i j =
    ∑ a, ∑ b, (U a i * V j b) • (unit s a b * monoidRep s d U) := by
  have he := (tangent s (Matrix.single i j 1 * V) U).symm
  rw [mul_assoc, h, mul_one, ← mul_assoc] at he
  have q := congrArg Matrix.toLin' he
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, expansion] at q
  change monoidRep s d U * unit s i j =
    (∑ a, ∑ b, (U a i * V j b) • unit s a b) * monoidRep s d U at q
  simpa only [sum_mul, smul_mul_assoc] using q

theorem sum_swap {R : Type*} [AddCommMonoid R] (f : Fin d → Fin d → Fin d → Fin d → R) :
    (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := (Finset.univ : Finset (Fin d × Fin d)))
      (t := (Finset.univ : Finset (Fin d × Fin d))) (f := fun x y => f x.1 x.2 y.1 y.2))

theorem central (s : Shape k) (U : unitary (Mat d)) :
    Branching.casimir (unit s) * unitaryRep s d U =
      unitaryRep s d U * Branching.casimir (unit s) := by
  let V := U.valᴴ
  have hv : V * U.val = 1 := U.property.1
  have hu : U.val * V = 1 := U.property.2
  change Branching.casimir (unit s) * monoidRep s d U.val =
      monoidRep s d U.val * Branching.casimir (unit s)
  unfold Branching.casimir
  rw [sum_mul, mul_sum]
  conv_lhs =>
    simp only [sum_mul, mul_assoc, left_move s U.val V hu, mul_sum, mul_smul_comm]
  conv_rhs =>
    simp only [mul_sum]
    rw [sum_comm]
    simp only [mul_sum, ← mul_assoc, right_move s U.val V hv, sum_mul, smul_mul_assoc]
  rw [sum_swap]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm (V a j), mul_assoc]

def shapeIntegral (s : Shape k) (d : ℕ) : Fin d → ℤ := fun i => shapeWeight s d i

theorem highest_eigenvalue (s : Shape k) (hd : height s ≤ d) :
    Branching.casimir (unit s (d := d)) (e (highest s hd)) =
      Branching.casimirScalar (shapeIntegral s d) • e (highest s hd) := by
  refine Branching.casimir_on_highest (relations s d) _ _ ?_ (raising s hd)
  intro i
  simp [diagonal, highest_weight, shapeIntegral]

/-- Formula (B.5) in the concrete unitary Schur representation of weight s. -/
theorem quadratic (s : Shape k) (hd : height s ≤ d) :
    (∑ i : Fin d, ∑ j, unit s i j * unit s j i) =
      Branching.casimirScalar (shapeIntegral s d) • (1 : Module.End ℂ (Space s d)) := by
  let f : (unitaryRep s d).IntertwiningMap (unitaryRep s d) :=
    { toLinearMap := Branching.casimir (unit s)
      isIntertwining' := central s }
  let := UnitaryIrrep.irreducible_height s hd
  obtain ⟨c,hc⟩ := Orthogonality.inter_scalar f
  change Branching.casimir (unit s (d := d)) = c • (1 : Module.End ℂ (Space s d)) at hc
  have h := highest_eigenvalue s hd
  rw [hc] at h
  have he : c = Branching.casimirScalar (shapeIntegral s d) := by
    simpa [e] using congrFun h (highest s hd)
  rw [← he]
  exact hc

end FourierSchur.Casimir

end
end

-- Integral Weight
section

/-! Integral highest weights via the determinant character. -/
set_option autoImplicit false
open scoped Classical Matrix
noncomputable section
open FourierSchur.Tableaux FourierSchur.LaurentCharacter FourierSchur.HighestWeight
namespace FourierSchur.IntegralWeight

variable {d : ℕ} {I : Type} [Fintype I]

abbrev UGroup (d : ℕ) := unitary (Mat d)

def twist (c : ℤ) (ρ : Representation ℂ (UGroup d) (I → ℂ)) :
    Representation ℂ (UGroup d) (I → ℂ) where
  toFun U := (U.val.det ^ c) • ρ U
  map_one' := by
    rw [map_one,show (1 : UGroup d).val = 1 from rfl, Matrix.det_one,one_zpow, one_smul]
  map_mul' U V := by
    rw [map_mul, show (U * V).val = U.val * V.val from rfl, Matrix.det_mul, mul_zpow,
      smul_mul_assoc, mul_smul_comm, smul_smul]

def shape (l : Fin d → ℤ) (hl : Antitone l) :=
  Partition.diagram (partition l) (partition_dominant l hl)

theorem height_bound (l : Fin d → ℤ) (hl : Antitone l) : height (shape l hl) ≤ d :=
  Partition.diagram_height _ _

theorem weight_eq (l : Fin d → ℤ) (hl : Antitone l) :
    shapeWeight (shape l hl) d = partition l := Partition.diagram_weight _ _

abbrev Label (l : Fin d → ℤ) (hl : Antitone l) := SSYT (shape l hl) d

def rep (l : Fin d → ℤ) (hl : Antitone l) :
    Representation ℂ (UGroup d) (Label l hl → ℂ) :=
  twist (-shift l) (unitaryRep (shape l hl) d)

theorem rep_apply (l : Fin d → ℤ) (hl : Antitone l) (U : UGroup d) :
    rep l hl U = (U.val.det ^ (-shift l)) • unitaryRep (shape l hl) d U := rfl

theorem det_ne_zero (U : UGroup d) : U.val.det ≠ 0 :=
  (Matrix.UnitaryGroup.det_isUnit U).ne_zero

omit [Fintype I] in
theorem twist_character (c : ℤ) (ρ : Representation ℂ (UGroup d) (I → ℂ)) (U : UGroup d) :
    (twist c ρ).character U = U.val.det ^ c * ρ.character U := by
  change LinearMap.trace ℂ (I → ℂ) ((U.val.det ^ c) • ρ U) = _
  rw [map_smul, smul_eq_mul]
  rfl

theorem twist_unitary [DecidableEq I] (c : ℤ) (ρ : Representation ℂ (UGroup d) (I → ℂ))
    (hρ : ∀ U, LinearMap.toMatrix' (ρ U) ∈ unitary (Matrix I I ℂ)) (U : UGroup d) :
    LinearMap.toMatrix' (twist c ρ U) ∈ unitary (Matrix I I ℂ) := by
  let A := LinearMap.toMatrix' (ρ U)
  let z := U.val.det ^ c
  have ha : Aᴴ * A = 1 ∧ A * Aᴴ = 1 := hρ U
  have hz : star z * z = 1 := by
    rw [show z = U.val.det ^ c from rfl,star_zpow₀,← mul_zpow,
      show star U.val.det * U.val.det = 1 from (Matrix.det_of_mem_unitary U.property).1,
      one_zpow]
  change LinearMap.toMatrix' (z • ρ U) ∈ unitary (Matrix I I ℂ)
  rw [map_smul]
  change (z • A)ᴴ * (z • A) = 1 ∧ (z • A) * (z • A)ᴴ = 1
  rw [Matrix.conjTranspose_smul,smul_mul_assoc,mul_smul_comm,smul_smul,hz,one_smul,
    smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm z,hz,one_smul]
  exact ha

theorem rep_unitary (l : Fin d → ℤ) (hl : Antitone l) (U : UGroup d) :
    LinearMap.toMatrix' (rep l hl U) ∈ unitary (Matrix (Label l hl) (Label l hl) ℂ) := by
  apply twist_unitary
  intro V
  change LinearMap.toMatrix' (LetterAction.matrix (shape l hl) V.val).toLin' ∈ _
  rw [LinearMap.toMatrix'_toLin']
  exact matrix_unitary _ V

theorem twist_irreducible [Nonempty I] (c : ℤ) (ρ : Representation ℂ (UGroup d) (I → ℂ))
    (hρ : ρ.IsIrreducible) : (twist c ρ).IsIrreducible := by
  have hnt : (⊤ : Subrepresentation (twist c ρ)) ≠ ⊥ := by
    intro h
    exact top_ne_bot (α := Submodule ℂ (I → ℂ)) (congrArg Subrepresentation.toSubmodule h)
  let : Nontrivial (Subrepresentation (twist c ρ)) := ⟨⊤,⊥,hnt⟩
  apply IsSimpleOrder.of_forall_eq_top
  intro W hw
  let B : Subrepresentation ρ := {
    toSubmodule := W.toSubmodule
    apply_mem_toSubmodule := by
      intro U x hx
      have h : U.val.det ^ c • ρ U x ∈ W.toSubmodule := W.apply_mem_toSubmodule U hx
      have he := W.toSubmodule.smul_mem (U.val.det ^ c)⁻¹ h
      rwa [inv_smul_smul₀ (zpow_ne_zero c (det_ne_zero U))] at he }
  rcases eq_bot_or_eq_top B with h|h
  · have hb := congrArg Subrepresentation.toSubmodule h
    exact (hw (Subrepresentation.toSubmodule_injective hb)).elim
  · have hb := congrArg Subrepresentation.toSubmodule h
    exact Subrepresentation.toSubmodule_injective hb

theorem rep_irreducible (l : Fin d → ℤ) (hl : Antitone l) : (rep l hl).IsIrreducible := by
  let : Nonempty (Label l hl) := ⟨highest _ (height_bound l hl)⟩
  exact twist_irreducible _ _ (UnitaryIrrep.irreducible_height _ (height_bound l hl))

end FourierSchur.IntegralWeight

end
end

-- Casimir Twist
section

/-!
The determinant twist supplies every integral dominant weight, including
those with a negative last component. This module differentiates that
action and proves the Casimir identity on the twisted representation.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
open Matrix Finset
namespace FourierSchur.CasimirTwist
open Tableaux LetterAction HighestWeight Casimir

variable {k d : ℕ} {s : Shape k}

def unit (s : Shape k) (z : ℤ) (i j : Fin d) : Module.End ℂ (Space s d) :=
  Casimir.unit s i j + if i = j then (z : ℂ) • (1 : Module.End ℂ (Space s d)) else 0

theorem det_deriv (z : ℤ) (i j : Fin d) :
    HasDerivAt (fun t => (curve (Matrix.single i j 1) t).det ^ z)
      (if i = j then (z : ℂ) else 0) 0 := by
  by_cases h : i = j
  · subst j
    have eh (t : ℂ) : (curve (Matrix.single i i 1) t).det = 1 + t := by
      rw [diagonal_curve, det_diagonal]
      simp
    simp_rw [eh]
    rw [if_true]
    have hg := (hasDerivAt_id' (0 : ℂ)).const_add 1
    have hf := hasDerivAt_zpow z ((1 : ℂ) + 0) (Or.inl (by simp))
    simpa only [add_zero, one_zpow, mul_one] using! hf.comp 0 hg
  · have eh (t : ℂ) : (curve (Matrix.single i j 1) t).det = 1 := by
      simpa [transvection, curve, Matrix.smul_single] using det_transvection_of_ne i j h t
    simp [eh, h]
    exact hasDerivAt_const _ _

theorem vector_deriv (X : Mat d) (v : Space s d) :
    HasDerivAt (fun t => monoidRep s d (curve X t) v) ((D s d X).toLin' v) 0 := by
  apply hasDerivAt_pi.mpr
  intro H
  change HasDerivAt (fun t => (matrix s (curve X t) *ᵥ v) H) ((D s d X *ᵥ v) H) 0
  simp only [mulVec_apply_eq_sum]
  exact HasDerivAt.fun_sum fun G _ => (derived_entry s X H G).mul_const (v G)

def extension (s : Shape k) (z : ℤ) (M : Mat d) : Module.End ℂ (Space s d) :=
  M.det ^ z • monoidRep s d M

theorem extension_unitary (s : Shape k) (z : ℤ) (U : unitary (Mat d)) :
    extension s z U.val = U.val.det ^ z • unitaryRep s d U := rfl

theorem derivative (s : Shape k) (z : ℤ) (i j : Fin d) (v : Space s d) :
    HasDerivAt (fun t => extension s z (curve (Matrix.single i j 1) t) v)
      (unit s z i j v) 0 := by
  have h := (det_deriv z i j).smul (vector_deriv (Matrix.single i j 1) v)
  have he : curve (Matrix.single i j 1) 0 = 1 := by simp [curve]
  rw [he, det_one, one_zpow, one_smul, map_one, Module.End.one_apply] at h
  by_cases e : i = j
  · rw [if_pos e] at h
    rw [unit, if_pos e, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply]
    exact h
  · rw [if_neg e, zero_smul, add_zero] at h
    simpa only [unit, if_neg e, add_zero] using! h

theorem trace_units (s : Shape k) (d : ℕ) :
    (∑ i : Fin d, Casimir.unit s i i) = (k : ℂ) • (1 : Module.End ℂ (Space s d)) := by
  have he (G : SSYT s d) : (∑ i : Fin d, Casimir.unit s i i) (e G) = (k : ℂ) • e G := by
    simp only [LinearMap.sum_apply, Casimir.diagonal, ← Finset.sum_smul, ← Nat.cast_sum, weight_sum]
  apply LinearMap.ext
  intro v
  have hv : v = ∑ G : SSYT s d, v G • e G := by
    funext H
    simp [e, Finset.sum_apply, Pi.single_apply]
  rw [hv]
  simp only [map_sum, map_smul, he, LinearMap.smul_apply, Module.End.one_apply]

theorem unit_product (s : Shape k) (z : ℤ) (i j : Fin d) :
    unit s z i j * unit s z j i =
      Casimir.unit s i j * Casimir.unit s j i +
        if i = j then (2 * (z : ℂ)) • Casimir.unit s i i +
          ((z : ℂ)^2) • (1 : Module.End ℂ (Space s d)) else 0 := by
  by_cases h : i = j
  · subst j
    rw [unit, if_pos rfl, if_pos rfl]
    apply LinearMap.ext
    intro v
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.one_apply, map_add, map_smul, smul_add, smul_smul, sq, two_mul, add_smul]
    abel
  · simp [unit, h, Ne.symm h]

theorem scalar_shift (z : ℤ) (l : Fin d → ℤ) :
    Branching.casimirScalar (fun i => l i + z) =
      Branching.casimirScalar l + (2 * (z : ℂ) * (∑ i, (l i : ℂ)) + d * (z : ℂ)^2) := by
  rw [← Branching.sum_contribution, ← Branching.sum_contribution]
  have he (i j : Fin d) :
      Branching.contribution (fun i => l i + z) i j = Branching.contribution l i j +
        if i = j then 2 * (z : ℂ) * (l i : ℂ) + (z : ℂ)^2 else 0 := by
    simp only [Branching.contribution, Int.cast_add]
    split_ifs <;> ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem shifted (s : Shape k) (hd : height s ≤ d) (z : ℤ) :
    (∑ i : Fin d, ∑ j, unit s z i j * unit s z j i) =
      Branching.casimirScalar (fun i => shapeIntegral s d i + z) •
        (1 : Module.End ℂ (Space s d)) := by
  have hw : (∑ i, (shapeIntegral s d i : ℂ)) = (k : ℂ) := by
    simp only [shapeIntegral, Int.cast_natCast, ← Nat.cast_sum, ← highest_weight s hd, weight_sum]
  simp only [unit_product, Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ, if_true,
    ← Finset.smul_sum, Casimir.quadratic s hd, trace_units, scalar_shift z, hw, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_smul, add_smul]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm ((z : ℂ)^2) (d : ℂ)]

open LaurentCharacter

open IntegralWeight (shape)

theorem extension_rep (l : Fin d → ℤ) (hl : Antitone l) (U : unitary (Mat d)) :
    extension (shape l hl) (-shift l) U.val = IntegralWeight.rep l hl U := rfl

theorem integral_derivative (l : Fin d → ℤ) (hl : Antitone l) (i j : Fin d)
    (v : IntegralWeight.Label l hl → ℂ) :
    HasDerivAt (fun t => extension (shape l hl) (-shift l) (curve (Matrix.single i j 1) t) v)
      (unit (shape l hl) (-shift l) i j v) 0 :=
  derivative _ _ _ _ _

/-- Lemma B.8, with no Lie bracket, highest-vector or irreducibility assumptions. -/
theorem lemma_B_8 (l : Fin d → ℤ) (hl : Antitone l) :
    let E := unit (shape l hl) (-shift l) (d := d)
    (∑ i, ∑ j, E i j * E j i) = Branching.casimirScalar l •
      (1 : Module.End ℂ (Space (shape l hl) d)) := by
  have e : (fun i => shapeIntegral (shape l hl) d i + -shift l) = l := by
    funext i
    rw [shapeIntegral, shape, Partition.diagram_weight, partition_cast]
    omega
  have h := shifted (shape l hl) (Partition.diagram_height _ _) (-shift l)
  rw [e] at h
  exact h

/-- The full Casimir difference for a one-box perturbation. -/
theorem scalar_step (l : Fin d → ℤ) (i : Fin d) (z : ℤ) :
    Branching.casimirScalar (l + Branching.bump {i} z) - Branching.casimirScalar l =
      (z : ℂ) * (2 * (l i : ℂ) + z + d + 1 - 2 * ((i.val : ℂ) + 1)) := by
  rw [Branching.casimirScalar, Branching.casimirScalar, ← sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (mem_univ _)]
  · simp [Branching.bump]
    ring
  · intro j _ hji
    simp [Branching.bump, hji]

/-- The two cross-term eigenvalues used by the proof of Lemma F.5. -/
theorem cross_eigenvalues (l : Fin d → ℤ) (i : Fin d) :
    (Branching.casimirScalar (l + Branching.bump {i} 1) - Branching.casimirScalar l - d =
        2 * ((l i : ℂ) - i.val)) ∧
    (Branching.casimirScalar (l + Branching.bump {i} (-1)) - Branching.casimirScalar l - d =
        -2 * ((l i : ℂ) + d - (i.val + 1 : ℂ))) := by
  rw [scalar_step, scalar_step]
  push_cast
  constructor <;> ring

end FourierSchur.CasimirTwist

end
end
