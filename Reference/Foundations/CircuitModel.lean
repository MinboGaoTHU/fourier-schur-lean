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
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ∃ (s : ℕ) (e : Layout n k s), ∀ i, e (Sum.inl i) = w i := by sorry

/-- Index first by inactive bits, then by active bits. -/
def splitBits (e : Layout n k a) : Bits n ≃ Σ _ : Bits a, Bits k :=
  (Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm))

theorem splitBits_active (e : Layout n k a) (b : Bits n) (i : Fin k) :
    (splitBits e b).2 i = b (e (Sum.inl i)) := by sorry

theorem splitBits_inactive (e : Layout n k a) (b : Bits n) (i : Fin a) :
    (splitBits e b).1 i = b (e (Sum.inr i)) := by sorry

def split (e : Layout n k a) : Space n ≃ₗᵢ[ℂ] Blocks k a :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitBits e)).trans
    (LinearIsometryEquiv.piLpCurry ℂ 2 (fun (_ : Bits a) (_ : Bits k) => ℂ))

theorem split_apply (e : Layout n k a) (ψ : Space n) (r : Bits a) (x : Bits k) :
    split e ψ r x = ψ ((splitBits e).symm ⟨r,x⟩) := by sorry

/-- A local operation extended by identity on the remaining wires. -/
def extend (e : Layout n k a) (U : UnitaryOn k) : UnitaryOn n :=
  (split e).trans ((LinearIsometryEquiv.piLpCongrRight 2
    (fun _ : Bits a => U)).trans (split e).symm)

theorem extend_block (e : Layout n k a) (U : UnitaryOn k) (ψ : Space n) (r : Bits a) :
    split e (extend e U ψ) r = U (split e ψ r) := by sorry

theorem extend_symm (e : Layout n k a) (U : UnitaryOn k) :
    extend e U.symm = (extend e U).symm := by sorry

structure Gate (n : ℕ) where
  active : ℕ
  arity : active = 1 ∨ active = 2
  inactive : ℕ
  wires : Layout n active inactive
  U : UnitaryOn active

def Gate.act (g : Gate n) : UnitaryOn n := extend g.wires g.U

def Gate.dagger (g : Gate n) : Gate n := { g with U := g.U.symm }

theorem Gate.act_dagger (g : Gate n) : g.dagger.act = g.act.symm := by sorry

abbrev Circuit (n : ℕ) := List (Gate n)

def run : Circuit n → UnitaryOn n
  | [] => .refl ℂ (Space n)
  | g :: gs => g.act.trans (run gs)

def dagger (c : Circuit n) : Circuit n := c.reverse.map Gate.dagger

theorem append_cost (c d : Circuit n) : (c ++ d).length = c.length + d.length := by sorry

theorem dagger_cost (c : Circuit n) : (dagger c).length = c.length := by sorry

theorem run_append (c d : Circuit n) (ψ : Space n) :
    run (c ++ d) ψ = run d (run c ψ) := by sorry

theorem run_dagger (c : Circuit n) : run (dagger c) = (run c).symm := by sorry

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
    split finSumFinEquiv (clean n a ψ) r = if r = (fun _ => false) then ψ else 0 := by sorry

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
    (hd : Implements d middle output η) : Implements (c ++ d) input output (δ + η) := by sorry

theorem Implements.reverse (hc : Implements c input output δ) :
    Implements (dagger c) output input δ := by sorry

/-- Unit-sphere and operator-norm error bounds agree even on proper subspaces. -/
theorem implements_iff_opNorm (hδ : 0 ≤ δ) :
    Implements c input output δ ↔
    ‖(run c).toContinuousLinearEquiv.toContinuousLinearMap.comp input.toContinuousLinearMap -
      output.toContinuousLinearMap‖ ≤ δ := by sorry

/-- Reversing a clean circuit approximates the inverse on the promised image,
including the requirement that all work bits be zero. -/
theorem CleanImplements.reverse {c : Circuit (n + a)} {C : Submodule ℂ (Space n)}
    {V : C →ₗᵢ[ℂ] Space n} (hc : CleanImplements c C V δ) (ψ : C) (hψ : ‖ψ‖ = 1) :
    ‖run (dagger c) (clean n a (V ψ)) - clean n a ψ‖ ≤ δ := by sorry

/-- A physical gate budget bounds an explicit list of one- and two-qubit gates. -/
def Within (input output : E →ₗᵢ[ℂ] Space n) (budget δ : ℝ) : Prop :=
  ∃ c : Circuit n, (c.length : ℝ) ≤ budget ∧ Implements c input output δ

variable {b b' : ℝ}

theorem Within.reverse (h : Within input output b δ) : Within output input b δ := by sorry

theorem Within.append (h : Within input middle b δ) (h' : Within middle output b' η) :
    Within input output (b + b') (δ + η) := by sorry

theorem Within.mono (h : Within input output b δ) (hb : b ≤ b') (hδ : δ ≤ η) :
    Within input output b' η := by sorry

theorem Within.refl (input : E →ₗᵢ[ℂ] Space n) : Within input input 0 0 := by sorry

/-- Coherent conditional application, defined on all label values. -/
def multiplex (e : Layout n k a) (U : Bits a → UnitaryOn k) : UnitaryOn n :=
  (split e).trans ((LinearIsometryEquiv.piLpCongrRight 2 U).trans (split e).symm)

theorem multiplex_block (e : Layout n k a) (U : Bits a → UnitaryOn k)
    (ψ : Space n) (r : Bits a) :
    split e (multiplex e U ψ) r = U r (split e ψ r) := by sorry

theorem multiplex_single (e : Layout n k a) (U : Bits a → UnitaryOn k)
    (ψ : Space k) (r : Bits a) :
    split e (multiplex e U ((split e).symm (PiLp.single 2 r ψ))) =
      PiLp.single 2 r (U r ψ) := by sorry

theorem extend_clean (U : UnitaryOn k) (ψ : Space k) :
    extend (finSumFinEquiv : Layout (k+a) k a) U (clean k a ψ) = clean k a (U ψ) := by sorry

def difference (U V : UnitaryOn n) : Space n →L[ℂ] Space n :=
  U.toContinuousLinearEquiv.toContinuousLinearMap - V.toContinuousLinearEquiv.toContinuousLinearMap

theorem difference_apply (U V : UnitaryOn n) (ψ : Space n) :
    difference U V ψ = U ψ - V ψ := by sorry

/-- The exact block diagonal norm identity, expressed as equality of upper bounds. -/
theorem multiplex_norm_le_iff (e : Layout n k a) (U V : Bits a → UnitaryOn k) (δ : ℝ) :
    ‖difference (multiplex e U) (multiplex e V)‖ ≤ δ ↔
      ∀ r, ‖difference (U r) (V r)‖ ≤ δ := by sorry

/-- The idle reference system can have any number of qubits. -/
theorem extend_error (e : Layout n k a) (U V : UnitaryOn k) :
    ‖difference (extend e U) (extend e V)‖ = ‖difference U V‖ := by sorry

/-- On the full data register no splitting of amplitudes occurs. -/
theorem whole_split (ψ : Space n) (r : Bits 0) :
    split (Equiv.sumEmpty (Fin n) (Fin 0)) ψ r = ψ := by sorry

theorem elementary (h : n = 1 ∨ n = 2) (U : UnitaryOn n) :
    ∃ c : Circuit n, c.length = 1 ∧ run c = U := by sorry

/-- A.3, first case. Both senses of the control preserve the specified phase. -/
theorem controlled_one (U : UnitaryOn 1) (flag : Bool) :
    ∃ c : Circuit 2, c.length = 1 ∧
      ∀ (ψ : Space 2) (r : Bits 1),
        split (finSumFinEquiv : Layout 2 1 1) (run c ψ) r =
          if r 0 = flag then U (split finSumFinEquiv ψ r) else split finSumFinEquiv ψ r := by sorry

/-- Local replacement on a common initialized workspace. The error of the
resulting circuit is measured on its full output, including that workspace.
The per-gate hypothesis is needed only on the clean input subspace. -/
theorem synthesize (c : Circuit n) (s : Gate n → Circuit (n + a)) (b : ℕ) (δ : ℝ)
    (h : ∀ g ∈ c, (s g).length ≤ b ∧
      Implements (s g) (clean n a) ((clean n a).comp g.act.toLinearIsometry) δ) :
    (c.flatMap s).length ≤ c.length * b ∧
    Implements (c.flatMap s) (clean n a) ((clean n a).comp (run c).toLinearIsometry)
      (c.length * δ) := by sorry

/-- A.6: using a bounded synthesis from a prescribed gate set for every
elementary operation, with local accuracy δ/T, produces total accuracy δ. -/
theorem synthesize_target (c : Circuit n) (hc : c.length ≠ 0) (b : ℕ) (δ : ℝ)
    (allowed : Set (Gate (n+a)))
    (h : ∀ g : Gate n, ∃ s : Circuit (n+a), (∀ u ∈ s, u ∈ allowed) ∧
      s.length ≤ b ∧ Implements s (clean n a) ((clean n a).comp g.act.toLinearIsometry)
        (δ / c.length)) :
    ∃ t : Circuit (n+a), (∀ u ∈ t, u ∈ allowed) ∧ t.length ≤ c.length * b ∧
      Implements t (clean n a) ((clean n a).comp (run c).toLinearIsometry) δ := by sorry

/-- Overwrite only the active coordinates of a computational basis string. -/
def overwrite (e : Layout n k a) (b : Bits n) (x : Bits k) : Bits n :=
  (splitBits e).symm ⟨(splitBits e b).1, x⟩

theorem overwrite_active (e : Layout n k a) (b : Bits n) (x : Bits k) (i : Fin k) :
    overwrite e b x (e (.inl i)) = x i := by sorry

theorem overwrite_inactive (e : Layout n k a) (b : Bits n) (x : Bits k) (j : Fin a) :
    overwrite e b x (e (.inr j)) = b (e (.inr j)) := by sorry

theorem overwrite_eq {a' : ℕ} {e : Layout n k a} {f : Layout n k a'}
    (h : ∀ i, e (.inl i) = f (.inl i)) (b : Bits n) (x : Bits k) :
    overwrite e b x = overwrite f b x := by sorry

theorem extend_apply (e : Layout n k a) (U : UnitaryOn k) (ψ : Space n) (b : Bits n) :
    extend e U ψ b = U (split e ψ (splitBits e b).1) ((splitBits e b).2) := by sorry

/-- Permuting the unrecorded, inactive wire list leaves the circuit unchanged. -/
theorem extend_eq_of_active {a' : ℕ} {e : Layout n k a} {f : Layout n k a'}
    (h : ∀ i, e (.inl i) = f (.inl i)) (U : UnitaryOn k) : extend e U = extend f U := by sorry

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
    AccurateReal x u p ↔ |x - (u : ℝ) / 2 ^ p| ≤ 1 / 2 ^ p := by sorry

theorem Generation.floor_accurate (x : ℝ) (p : ℕ) : AccurateReal x ⌊x * 2 ^ p⌋ p := by sorry

theorem Generation.accurate_exists {k : ℕ} (U : UnitaryOn k) (p : ℕ) :
    ∃ A : Numerators k, Accurate U A p := by sorry

/-- The inverse gate uses the same dyadic precision. -/
theorem Generation.entry_symm {k : ℕ} (U : UnitaryOn k) (i j : Bits k) :
    entry k U.symm i j = starRingEnd ℂ (entry k U j i) := by sorry

def Generation.adjoint {k : ℕ} (A : Numerators k) : Numerators k :=
  fun i j => ((A j i).1, -(A j i).2)

theorem Generation.Accurate.symm {k p : ℕ} {U : UnitaryOn k} {A : Numerators k}
    (h : Accurate U A p) : Accurate U.symm (adjoint A) p := by sorry

/-- Only two fixed enumerations (arity one or two) are used. -/
def Generation.bitOrder (k : ℕ) : List (Bits k) := List.ofFn (Fintype.equivFin (Bits k)).symm

theorem Generation.mem_bitOrder {k : ℕ} (x : Bits k) : x ∈ bitOrder k := by sorry

/-- Addresses are active wire indices, followed by all entries in row order. -/
def Generation.record (g : Gate n) (A : Numerators g.active) : Tape :=
  [Γ'.bra] ++ unsigned g.active ++
    (List.finRange g.active).flatMap (fun i => unsigned (g.wires (.inl i)).val) ++
    (bitOrder g.active).flatMap (fun i => (bitOrder g.active).flatMap (fun j =>
      signed (A i j).1 ++ signed (A i j).2)) ++ [Γ'.ket]

def Generation.Describes (p : ℕ) (g : Gate n) (t : Tape) : Prop :=
  ∃ A : Numerators g.active, Accurate g.U A p ∧ t = record g A

theorem Generation.descriptions_exist (c : Circuit n) (p : ℕ) :
    ∃ ts, List.Forall₂ (Describes p) c ts := by sorry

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
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    tensorPower U (x ∘ σ) (y ∘ σ) = tensorPower U x y := by sorry

/-- Lemma B.3, commutation on arbitrary superpositions. -/
theorem slot_commutes (U : Matrix (Fin d) (Fin d) R) (σ : Perm (Fin k))
    (ψ : (Fin k → Fin d) → R) (x : Fin k → Fin d) :
    ∑ y, tensorPower U x y * ψ (y ∘ σ) =
    ∑ y, tensorPower U (x ∘ σ) y * ψ y := by sorry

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
    (a b : Fin d) : E a b * casimir E = casimir E * E a b := by sorry

/-- Formula (B.5) with zero-based Lean indices. -/
def casimirScalar (l : Fin d → ℤ) : ℂ :=
  ∑ i, (l i : ℂ) * ((l i : ℂ) + d + 1 - 2 * ((i.val : ℂ) + 1))

def contribution (l : Fin d → ℤ) (i j : Fin d) : ℂ :=
  (if i = j then (l i : ℂ)^2 else 0) +
    (if i < j then (l i : ℂ) else 0) - (if i < j then (l j : ℂ) else 0)

theorem sum_contribution (l : Fin d → ℤ) :
    ∑ i, ∑ j, contribution l i j = casimirScalar l := by sorry

theorem casimir_on_highest {E : Fin d → Fin d → EndV} (h : MatrixUnitRelations E)
    (l : Fin d → ℤ) (v : V) (hdiag : ∀ i, E i i v = (l i : ℂ) • v)
    (hraise : ∀ i j, i < j → E i j v = 0) :
    casimir E v = casimirScalar l • v := by sorry

/-- Irreducibility for the action of the matrix units. -/
def IrreducibleUnits (E : Fin d → Fin d → EndV) : Prop :=
  ∀ W : Submodule ℂ V, (∀ i j v, v ∈ W → E i j v ∈ W) → W = ⊥ ∨ W = ⊤

/-- Lemma B.8 for an irreducible highest-weight module of the complexified Lie algebra. -/
theorem quadratic_casimir {E : Fin d → Fin d → EndV} (h : MatrixUnitRelations E)
    (hirr : IrreducibleUnits E) (l : Fin d → ℤ) (v : V) (hv : v ≠ 0)
    (hdiag : ∀ i, E i i v = (l i : ℂ) • v)
    (hraise : ∀ i j, i < j → E i j v = 0) :
    (∑ i, ∑ j, E i j * E j i) = casimirScalar l • (1 : EndV) := by sorry

end Casimir

section Branching

variable {R : Type*} [CommRing R]

/-- All possible next shapes in the Gelfand–Tsetlin chain. -/
def below (l : Fin (d + 1) → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun j => Icc (l j.succ) (l j.castSucc)

theorem mem_below {l : Fin (d + 1) → ℕ} {m : Fin d → ℕ} :
    m ∈ below l ↔ ∀ j, l j.succ ≤ m j ∧ m j ≤ l j.castSucc := by sorry

theorem dominant_below {l : Fin (d + 1) → ℕ} (hl : Antitone l)
    {m : Fin d → ℕ} (hm : m ∈ below l) : Antitone m := by sorry

def stripWeight (l : Fin (d + 1) → ℕ) (m : Fin d → ℕ) (y : R) : R :=
  y ^ l (Fin.last d) * ∏ j, y ^ (l j.castSucc - m j)

theorem stripWeight_eq {l : Fin (d + 1) → ℕ} {m : Fin d → ℕ} (hm : m ∈ below l)
    (y : R) : stripWeight l m y = y ^ ((∑ i, l i) - ∑ j, m j) := by sorry

/-- Schur polynomial evaluated by interlacing patterns. -/
def schur : {n : ℕ} → (Fin n → ℕ) → (Fin n → R) → R
  | 0, _, _ => 1
  | n+1, l, x => ∑ m ∈ below l, stripWeight l m (x (Fin.last n)) *
      schur m (fun i => x i.castSucc)

/-- Lemma B.4 at the torus character level. -/
theorem restrict_schur (l : Fin (d+1) → ℕ) (x : Fin d → R) :
    schur l (Fin.snoc x 1) = ∑ m ∈ below l, schur m x := by sorry

def alternantMatrix (l : Fin d → ℕ) (x : Fin d → R) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => x i ^ (l j + (d - 1 - j.val))

def alternant (l : Fin d → ℕ) (x : Fin d → R) : R := (alternantMatrix l x).det

theorem col_diff_det {A B : Matrix (Fin (d+1)) (Fin (d+1)) R}
    (c : Fin d → R) (hl : ∀ i, B i (Fin.last d) = A i (Fin.last d))
    (h : ∀ i (j : Fin d), B i j.castSucc = A i j.castSucc - c j * A i j.succ) :
    A.det = B.det := by sorry

theorem last_expansion {B : Matrix (Fin (d+1)) (Fin (d+1)) R}
    (h : ∀ j : Fin d, B (Fin.last d) j.castSucc = 0) :
    B.det = B (Fin.last d) (Fin.last d) * (B.submatrix Fin.castSucc Fin.castSucc).det := by sorry

theorem diff_entry (a b p : ℕ) (hab : b ≤ a) (x y : R) :
    x ^ (a + (p + 1)) - y ^ (a + 1 - b) * x ^ (b + p) =
    (x - y) * ∑ v ∈ Icc b a, x ^ (v + p) * y ^ (a - v) := by sorry

def downMatrix (l : Fin (d+1) → ℕ) (x : Fin d → R) (y : R) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => ∑ v ∈ Icc (l j.succ) (l j.castSucc),
    x i ^ (v + (d - 1 - j.val)) * y ^ (l j.castSucc - v)

theorem downMatrix_det (l : Fin (d+1) → ℕ) (x : Fin d → R) (y : R) :
    (downMatrix l x y).det =
      ∑ m ∈ below l, (∏ j, y ^ (l j.castSucc - m j)) * alternant m x := by sorry

def decrement (l : Fin (d+1) → ℕ) (x : Fin (d+1) → R) :
    Matrix (Fin (d+1)) (Fin (d+1)) R :=
  Matrix.of fun i => Fin.snoc (fun j : Fin d =>
    (x i - x (Fin.last d)) * (∑ v ∈ Icc (l j.succ) (l j.castSucc),
      x i ^ (v + (d - 1 - j.val)) * x (Fin.last d) ^ (l j.castSucc - v)))
    (x i ^ l (Fin.last d))

theorem decrement_det (l : Fin (d+1) → ℕ) (hl : Antitone l) (x : Fin (d+1) → R) :
    alternant l x = (decrement l x).det := by sorry

theorem alternant_expand (l : Fin (d+1) → ℕ) (hl : Antitone l) (x : Fin (d+1) → R) :
    alternant l x = (∏ i : Fin d, (x i.castSucc - x (Fin.last d))) *
      ∑ m ∈ below l, stripWeight l m (x (Fin.last d)) *
        alternant m (fun i => x i.castSucc) := by sorry

theorem zero_alternant_expand (x : Fin (d+1) → R) :
    alternant 0 x = (∏ i : Fin d, (x i.castSucc - x (Fin.last d))) *
      alternant 0 (fun i => x i.castSucc) := by sorry

/-- The polynomial identity underlying (B.4). This includes repeated variables
and zero coordinates, because the proof uses no division. -/
theorem schur_alternant (l : Fin d → ℕ) (hl : Antitone l) (x : Fin d → R) :
    alternant l x = alternant 0 x * schur l x := by sorry

/-- Weyl quotient where the denominator is invertible. -/
theorem schur_quotient {K : Type*} [Field K] (l : Fin d → ℕ) (hl : Antitone l)
    (x : Fin d → K) (hx : alternant 0 x ≠ 0) :
    schur l x = alternant l x / alternant 0 x := by sorry

end Branching

section Pieri
variable {K : Type*} [Field K]

/-- The numerator of (B.4), allowing arbitrary integral highest weights. -/
def laurentMatrix (l : Fin d → ℤ) (x : Fin d → K) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j => x i ^ (l j + ((d - 1 - j.val : ℕ) : ℤ))

def laurent (l : Fin d → ℤ) (x : Fin d → K) : K := (laurentMatrix l x).det

def weyl (l : Fin d → ℤ) (x : Fin d → K) : K := laurent l x / laurent 0 x

theorem laurent_nat (l : Fin d → ℕ) (x : Fin d → K) :
    laurent (fun i => (l i : ℤ)) x = alternant l x := by sorry

theorem schur_eq_weyl (l : Fin d → ℕ) (hl : Antitone l) (x : Fin d → K)
    (hx : alternant 0 x ≠ 0) : schur l x = weyl (fun i => (l i : ℤ)) x := by sorry

/-- Exterior-power weights, with step +1 or -1 for the dual. -/
def bump (s : Finset (Fin d)) (z : ℤ) (i : Fin d) : ℤ :=
  if i ∈ s then z else 0

def subsets (d r : ℕ) : Finset (Finset (Fin d)) :=
  univ.filter fun s => s.card = r

def exterior (x : Fin d → K) (z : ℤ) (r : ℕ) : K :=
  ∑ s ∈ subsets d r, ∏ i, x i ^ bump s z i

theorem exterior_reindex (x : Fin d → K) (z : ℤ) (r : ℕ) (σ : Perm (Fin d)) :
    exterior (x ∘ σ) z r = exterior x z r := by sorry

theorem pieri_numerator (l : Fin d → ℤ) (x : Fin d → K) (hx : ∀ i, x i ≠ 0)
    (z : ℤ) (r : ℕ) :
    laurent l x * exterior x z r =
    ∑ s ∈ subsets d r, laurent (l + bump s z) x := by sorry

/-- Any forbidden exterior move makes two adjacent columns identical. -/
theorem pieri_nondominant (l : Fin d → ℤ) (hl : Antitone l) (x : Fin d → K)
    (s : Finset (Fin d)) (z : ℤ) (hz : z = 1 ∨ z = -1)
    (hn : ¬Antitone (l + bump s z)) :
    laurent (l + bump s z) x = 0 := by sorry

/-- Each admissible highest weight arises from exactly one subset. -/
theorem bump_injective (l : Fin d → ℤ) {z : ℤ} (hz : z ≠ 0) :
    Function.Injective (fun s => l + bump s z) := by sorry

/-- Lemma B.7, both exterior Pieri rules in the algebra of torus characters. -/
theorem exterior_pieri (l : Fin d → ℤ) (hl : Antitone l) (x : Fin d → K)
    (hx : ∀ i, x i ≠ 0) (z : ℤ) (hz : z = 1 ∨ z = -1) (r : ℕ) :
    weyl l x * exterior x z r =
    ∑ s ∈ (subsets d r).filter (fun s => Antitone (l + bump s z)), weyl (l + bump s z) x := by sorry

theorem weyl_det_twist (l : Fin d → ℤ) (x : Fin d → K) (hx : ∀ i, x i ≠ 0)
    (c : ℤ) : weyl (fun i => c + l i) x = (∏ i, x i) ^ c * weyl l x := by sorry

def dualWeight (l : Fin d → ℤ) (i : Fin d) : ℤ := -l i.rev

theorem dualWeight_dominant (l : Fin d → ℤ) (hl : Antitone l) :
    Antitone (dualWeight l) := by sorry

theorem laurent_dual (l : Fin d → ℤ) (x : Fin d → K) (hx : ∀ i, x i ≠ 0) :
    laurent (dualWeight l) x =
    (∏ i, x i ^ (d-1)) * (((Perm.sign (@Fin.revPerm d) : ℤ) : K) *
      laurent l (fun i => (x i)⁻¹)) := by sorry

theorem weyl_dual (l : Fin d → ℤ) (x : Fin d → K) (hx : ∀ i, x i ≠ 0) :
    weyl (dualWeight l) x = weyl l (fun i => (x i)⁻¹) := by sorry

theorem alternant_zero_ne_zero (x : Fin d → K) (hinj : Function.Injective x) :
    alternant 0 x ≠ 0 := by sorry

theorem weyl_zero (x : Fin d → K) (hinj : Function.Injective x) :
    weyl 0 x = 1 := by sorry

theorem exterior_one (x : Fin d → K) : exterior x 1 1 = ∑ i, x i := by sorry

/-- Sum over chains of single-box additions. The final character occurs
once for each chain ending at that shape, retaining the tableau multiplicity. -/
def pathSum (x : Fin d → K) : ℕ → (Fin d → ℤ) → K
  | 0, l => weyl l x
  | k+1, l => ∑ s ∈ (subsets d 1).filter (fun s => Antitone (l + bump s 1)),
      pathSum x k (l + bump s 1)

theorem pathSum_eq (x : Fin d → K) (hx : ∀ i, x i ≠ 0) (k : ℕ)
    (l : Fin d → ℤ) (hl : Antitone l) :
    pathSum x k l = weyl l x * (∑ i, x i)^k := by sorry

/-- Torus-character identity in (B.2) on the regular torus, using one
summand per chain of Young diagrams. -/
theorem word_character (x : Fin d → K) (hx : ∀ i, x i ≠ 0)
    (hinj : Function.Injective x) (k : ℕ) :
    (∑ w : Fin k → Fin d, ∏ i, x (w i)) = pathSum x k 0 := by sorry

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
    j.val < levels l t k i ↔ t i j < k.val := by sorry

theorem pattern_of_tableau (hl : Antitone l) {t : ∀ i, Fin (l i) → ℕ}
    (ht : Semistandard l t) : Pattern l (levels l t) := by sorry

theorem recover_mem {m : Fin (d+1) → Fin d → ℕ} (hm : Pattern l m)
    (k : Fin (d+1)) (i : Fin d) (j : Fin (l i)) :
    recover l m i j < k.val ↔ j.val < m k i := by sorry

theorem tableau_of_pattern {m : Fin (d+1) → Fin d → ℕ} (hm : Pattern l m) :
    Semistandard l (recover l m) := by sorry

theorem tableau_pattern_bijective (hl : Antitone l) :
    Function.Bijective
      (fun t : {t // Semistandard l t} =>
        (⟨levels l t.val, pattern_of_tableau hl t.property⟩ : {m // Pattern l m})) := by sorry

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
    chainWeight l (1 : Fin d → R) c = 1 := by sorry

theorem chainWeight_mul (l : Fin d → ℕ) (x y : Fin d → R) (c : Chain l) :
    chainWeight l (x*y) c = chainWeight l x c * chainWeight l y c := by sorry

theorem sum_chainWeight (l : Fin d → ℕ) (x : Fin d → R) :
    ∑ c, chainWeight l x c = schur l x := by sorry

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
    Matrix.trace (torus l x) = schur l x := by sorry

/-- Restricting the torus action to d variables leaves one invariant
coordinate block for every interlacing child shape. -/
theorem chainWeight_restrict (l : Fin (d+1) → ℕ) (x : Fin d → R)
    (m : ↥(below l)) (c : Chain m.val) :
    chainWeight l (Fin.snoc x 1) (Sigma.mk m c) = chainWeight m.val x c := by sorry

/-- The branching decomposition on diagonal elements, with each interlacing shape once. -/
theorem torus_restriction (l : Fin (d+1) → ℕ) (x : Fin d → R) :
    Matrix.trace (torus l (Fin.snoc x 1)) = ∑ m ∈ below l, Matrix.trace (torus m x) := by sorry

/-- Cleared determinant formula for the character at all diagonal monoid elements. -/
theorem torus_character (l : Fin d → ℕ) (hl : Antitone l) (x : Fin d → R) :
    alternant 0 x * Matrix.trace (torus l x) = alternant l x := by sorry

end Torus

end FourierSchur.Branching

end
end

-- Tableaux
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    c ∈ gt G j ↔ (G.val c).val < j := by sorry

theorem gt_nested (G : SSYT s d) : Monotone (gt G) := by sorry

theorem gt_lower (G : SSYT s d) (j : ℕ) : IsLowerSet (gt G j : Set (Cell s)) := by sorry

theorem gt_injective : Function.Injective (gt (s := s) (d := d)) := by sorry

theorem equal_letter_strip (G : SSYT s d) (a b : Cell s) (he : G.val a = G.val b)
    (hc : col a = col b) : a = b := by sorry

theorem row_le_letter (G : SSYT s d) (a : Cell s) : (row a).val ≤ (G.val a).val := by sorry

/-- Height promise used in the Schur reduction. -/
theorem height_le (G : SSYT s d) : height s ≤ d := by sorry

def enumerate (s : Shape k) : Cell s ≃ Fin k :=
  Fintype.equivFinOfCardEq (by exact (Fintype.card_coe s.val).trans s.property.1)

def sorted (x : Word k d) : Word k d := x ∘ Tuple.sort x

def letters (G : SSYT s d) : Word k d := sorted (G.val ∘ (enumerate s).symm)

def Refines (G : SSYT s d) (T : SYT s) : Prop :=
  ∀ c, letters G (T.val c) = G.val c

def key (G : SSYT s d) (c : Cell s) : Fin d ×ₗ (Fin k ×ₗ Fin k) :=
  toLex (G.val c, toLex c.val)

theorem key_strict (G : SSYT s d) : StrictMono (key G) := by sorry

/-- Stable refinement by sorting letters, breaking ties in row-major order. -/
def refineOrder (G : SSYT s d) : Cell s ≃ Fin k :=
  (enumerate s).trans (Tuple.sort (key G ∘ (enumerate s).symm)).symm

theorem refineOrder_mono (G : SSYT s d) :
    Monotone (key G ∘ (refineOrder G).symm) := by sorry

def standardize (G : SSYT s d) : SYT s :=
  ⟨refineOrder G, by
    intro a b h
    by_contra! h'
    have hn := refineOrder_mono G h'
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at hn
    exact (key_strict G h).not_ge hn⟩

theorem standardize_refines (G : SSYT s d) : Refines G (standardize G) := by sorry

theorem refinement_decodes {G H : SSYT s d} (T : SYT s) (hg : Refines G T)
    (hh : Refines H T) (he : letters G = letters H) : G = H := by sorry

/-! ### Young's local action, equation (B.1) -/

def content (a : Cell s) : ℤ := (col a).val - ((row a).val : ℤ)

def axial (T : SYT s) (i j : Fin k) : ℤ :=
  content (T.val.symm j) - content (T.val.symm i)

def CanSwap (T : SYT s) (i j : Fin k) : Prop :=
  StrictMono (T.val.trans (Equiv.swap i j))

theorem adjacent_order {i j x y : Fin k} (h : i.val + 1 = j.val)
    (hxy : x < y) (hne : ¬ (x = i ∧ y = j)) :
    Equiv.swap i j x < Equiv.swap i j y := by sorry

theorem canSwap_iff (T : SYT s) {i j : Fin k} (h : i.val + 1 = j.val) :
    CanSwap T i j ↔ ¬ T.val.symm i ≤ T.val.symm j := by sorry

theorem adjacent_comparable (T : SYT s) (a b : Cell s)
    (h : (T.val a).val + 1 = (T.val b).val) (hle : a ≤ b) :
    (row a = row b ∧ (col a).val + 1 = (col b).val) ∨
    (col a = col b ∧ (row a).val + 1 = (row b).val) := by sorry

/-- Nonstandard exchanges are exactly the row and column cases of (B.1). -/
theorem blocked_axial (T : SYT s) {i j : Fin k} (h : i.val + 1 = j.val)
    (hb : ¬ CanSwap T i j) :
    (row (T.val.symm i) = row (T.val.symm j) ∧ axial T i j = 1) ∨
    (col (T.val.symm i) = col (T.val.symm j) ∧ axial T i j = -1) := by sorry

theorem allowed_axial (T : SYT s) {i j : Fin k} (h : i.val + 1 = j.val)
    (hw : CanSwap T i j) : axial T i j ≤ -2 ∨ 2 ≤ axial T i j := by sorry

theorem axial_ne_zero (T : SYT s) {i j : Fin k} (h : i.val + 1 = j.val) :
    axial T i j ≠ 0 := by sorry

def generator (s : Shape k) (i j : Fin k) : Matrix (SYT s) (SYT s) ℝ :=
  Matrix.of fun U T =>
    (if U = T then (axial T i j : ℝ)⁻¹ else 0) +
    if U.val = T.val.trans (Equiv.swap i j) then
      Real.sqrt (1 - ((axial T i j : ℝ)⁻¹)^2) else 0

theorem generator_blocked (T : SYT s) {i j : Fin k} (h : i.val + 1 = j.val)
    (hb : ¬ CanSwap T i j) (U : SYT s) :
    generator s i j U T = if U = T then (axial T i j : ℝ) else 0 := by sorry

theorem swap_back (U T : SYT s) (i j : Fin k)
    (he : U.val = T.val.trans (Equiv.swap i j)) :
    T.val = U.val.trans (Equiv.swap i j) := by sorry

theorem axial_swap (U T : SYT s) (i j : Fin k)
    (he : U.val = T.val.trans (Equiv.swap i j)) :
    axial U i j = -axial T i j := by sorry

theorem generator_symmetric (s : Shape k) (i j : Fin k) (U T : SYT s) :
    generator s i j U T = generator s i j T U := by sorry

theorem coeff_unit (t : ℤ) (hn : t ≠ 0) :
    ((t : ℝ)⁻¹)^2 + (Real.sqrt (1 - ((t : ℝ)⁻¹)^2))^2 = 1 := by sorry

theorem generator_apply_swappable (T U : SYT s) (i j : Fin k)
    (he : U.val = T.val.trans (Equiv.swap i j)) (f : SYT s → ℝ) :
    (∑ V, f V * generator s i j V T) =
    f T * (axial T i j : ℝ)⁻¹ + f U * Real.sqrt (1 - ((axial T i j : ℝ)⁻¹)^2) := by sorry

/-- Every adjacent generator squares to the identity, without assuming
existence of the global symmetric-group representation. -/
theorem generator_involution (s : Shape k) (i j : Fin k) (h : i.val + 1 = j.val) :
    generator s i j * generator s i j = 1 := by sorry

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
    fourier R ⟨s,P,Q⟩ g⁻¹ = fourier R ⟨s,Q,P⟩ g := by sorry

theorem fourier_generator_entry (R : YoungSystem k) (i j : Fin k)
    (h : i.val + 1 = j.val) (P Q : SYT s) :
    fourier R ⟨s,P,Q⟩ (Equiv.swap i j) =
      Real.sqrt (Fintype.card (SYT s) / (Nat.factorial k : ℝ)) * generator s i j P Q := by sorry

def WidthSupport (w : ℕ) (φ : FourierLabel k → ℝ) : Prop :=
  ∀ l, w < width l.1 → φ l = 0

def HeightSupport (w : ℕ) (φ : FourierLabel k → ℝ) : Prop :=
  ∀ l, w < height l.1 → φ l = 0

def WordSupport (w : ℕ) (φ : SchurLabel k d → ℝ) : Prop :=
  ∀ l, w < width l.1 → φ l = 0

theorem schur_height (l : SchurLabel k d) : height l.1 ≤ d := by sorry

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
    (T : SYT s) : v.coeff T ≠ 0 ↔ Refines G T := by sorry

/-- Refinement vectors of distinct equal-content labels have disjoint supports. -/
theorem orthogonal_refinements (R : YoungSystem k) {G H : SSYT s d}
    (v : Positive R G) (w : Positive R H) (e : letters G = letters H) (hn : G ≠ H) :
    (∑ T, v.coeff T * w.coeff T) = 0 := by sorry

/-- Coherent overlap decoder on a fixed sorted-word and shape block. -/
def decode (R : YoungSystem k) (V : ∀ G : SSYT s d, Positive R G)
    (μ : Word k d) (ψ : SYT s → ℝ) (H : SSYT s d) : ℝ :=
  if letters H = μ then ∑ T, (V H).coeff T * ψ T else 0

theorem decode_positive (R : YoungSystem k) (V : ∀ G : SSYT s d, Positive R G)
    (G H : SSYT s d) : decode R V (letters G) (V G).coeff H = if H = G then 1 else 0 := by sorry

/-- A standard tableau path determines its entries, even for zero cells. -/
def path (T : SYT s) (i : ℕ) : Finset (Cell s) :=
  Finset.univ.filter fun c => (T.val c).val < i

theorem path_injective : Function.Injective (path (s := s)) := by sorry

theorem path_lower (T : SYT s) (i : ℕ) : IsLowerSet (path T i : Set (Cell s)) := by sorry

theorem path_size (T : SYT s) (i : ℕ) (hi : i ≤ k) : (path T i).card = i := by sorry

/-- The identity at length zero in (2.3). -/
theorem fourier_zero (R : YoungSystem 0) (l : FourierLabel 0) (g : Perm 0) :
    fourier R l g = 1 := by sorry

/-- Coherent direct sum, retaining the length as a separate register. -/
def coherent {m : ℕ} (R : ∀ i : Fin (m+1), YoungSystem i.val)
    (ψ : ∀ i : Fin (m+1), Perm i.val → ℝ) (i : Fin (m+1)) (l : FourierLabel i.val) : ℝ :=
  ∑ g, fourier (R i) l g * ψ i g

theorem coherent_support {m : ℕ} (R : ∀ i : Fin (m+1), YoungSystem i.val)
    (ψ : ∀ i : Fin (m+1), Perm i.val → ℝ) (i : Fin (m+1)) (h : ψ i = 0) :
    coherent R ψ i = 0 := by sorry

/-- Equal-letter adjacent exchanges preserve a refinement. -/
theorem exchange_refines {G : SSYT s d} {T U : SYT s} (i j : Fin k)
    (he : U.val = T.val.trans (Equiv.swap i j))
    (hs : letters G i = letters G j) (ht : Refines G T) : Refines G U := by sorry

theorem stabilizes_swap {μ : Word k d} {i j : Fin k} (he : μ i = μ j) :
    μ ∘ ((Equiv.swap i j)⁻¹ : Perm k) = μ := by sorry

/-- The two-term fixed-vector equation at adjacent entries of a strip. -/
theorem strip_equation {R : YoungSystem k} {G : SSYT s d} (v : Positive R G)
    {T U : SYT s} {i j : Fin k} (h : i.val + 1 = j.val)
    (he : U.val = T.val.trans (Equiv.swap i j)) (hs : letters G i = letters G j) :
    v.coeff T * (axial T i j : ℝ)⁻¹ +
    v.coeff U * Real.sqrt (1 - ((axial T i j : ℝ)⁻¹)^2) = v.coeff T := by sorry

theorem strip_blocked {G : SSYT s d} {T : SYT s} (ht : Refines G T)
    {i j : Fin k} (h : i.val + 1 = j.val) (hs : letters G i = letters G j)
    (hb : ¬ CanSwap T i j) : axial T i j = 1 := by sorry

end FourierSchur.Tableaux

end
end

-- Coset
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem move_mul (g h : Perm k) (x : Word k D) : move (g * h) x = move g (move h x) := by sorry

theorem move_one (x : Word k D) : move 1 x = x := by sorry

theorem move_cancel (g : Perm k) (x : Word k D) : move g⁻¹ (move g x) = x := by sorry

variable [LinearOrder D]

def sort (x : Word k D) : Sorted k D := ⟨x ∘ Tuple.sort x, Tuple.monotone_sort x⟩

def sorter (x : Word k D) : Perm k := (Tuple.sort x)⁻¹

theorem sorter_spec (x : Word k D) : move (sorter x) x = (sort x).val := by sorry

theorem sorter_stable (x : Word k D) (i j : Fin k) (hij : i < j)
    (he : (sort x).val i = (sort x).val j) :
    (sorter x)⁻¹ i < (sorter x)⁻¹ j := by sorry

theorem sort_move (g : Perm k) (x : Word k D) : sort (move g x) = sort x := by sorry

theorem sort_id (μ : Sorted k D) : sort μ.val = μ := by sorry

abbrev Orbit (μ : Sorted k D) := { x : Word k D // sort x = μ }
abbrev Stabilizer (μ : Sorted k D) := { h : Perm k // move h μ.val = μ.val }

def recover (μ : Sorted k D) (g : Perm k) : Orbit μ :=
  ⟨move g⁻¹ μ.val, (sort_move _ _).trans (sort_id μ)⟩

theorem send_to_sorted {μ : Sorted k D} (x : Orbit μ) : move (sorter x.val) x.val = μ.val := by sorry

theorem recover_eq {μ : Sorted k D} (x : Orbit μ) (g : Perm k) :
    recover μ g = x ↔ move g x.val = μ.val := by sorry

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
    recover μ (route μ (x,h)) = x := by sorry

theorem route_formula (μ : Sorted k D) (x : Orbit μ) (h : Stabilizer μ) :
    route μ (x,h) = h.val * sorter x.val := by sorry

def amp (X : Type) [Fintype X] : ℂ := ((Real.sqrt (Fintype.card X) : ℝ) : ℂ)⁻¹

theorem amp_real (X : Type) [Fintype X] : conj (amp X) = amp X := by sorry

theorem amp_sq (X : Type) [Fintype X] [Nonempty X] :
    amp X * amp X * (Fintype.card X : ℂ) = 1 := by sorry

theorem amp_prod (X Y : Type) [Fintype X] [Fintype Y] :
    amp (X × Y) = amp X * amp Y := by sorry

theorem stab_nonempty (μ : Sorted k D) : Nonempty (Stabilizer μ) := by sorry

/-- (2.5), on one content block. -/
def J (μ : Sorted k D) (ψ : Orbit μ → ℂ) (g : Perm k) : ℂ :=
  amp (Stabilizer μ) * ψ (recover μ g)

theorem J_basis (μ : Sorted k D) (x : Orbit μ) (g : Perm k) :
    J μ (fun y => if y = x then 1 else 0) g =
      if move g x.val = μ.val then amp (Stabilizer μ) else 0 := by sorry

def adj (μ : Sorted k D) (f : Perm k → ℂ) (x : Orbit μ) : ℂ :=
  amp (Stabilizer μ) * ∑ h : Stabilizer μ, f (route μ (x,h))

def ip {X : Type} [Fintype X] (ψ φ : X → ℂ) : ℂ := ∑ x, conj (ψ x) * φ x

theorem orbit_size [Fintype D] (μ : Sorted k D) :
    Fintype.card (Orbit μ) * Fintype.card (Stabilizer μ) = Nat.factorial k := by sorry

theorem J_adj [Fintype D] (μ : Sorted k D) (ψ : Orbit μ → ℂ) (f : Perm k → ℂ) :
    ip (J μ ψ) f = ip ψ (adj μ f) := by sorry

theorem adj_J (μ : Sorted k D) (ψ : Orbit μ → ℂ) : adj μ (J μ ψ) = ψ := by sorry

theorem J_inner [Fintype D] (μ : Sorted k D) (ψ φ : Orbit μ → ℂ) :
    ip (J μ ψ) (J μ φ) = ip ψ φ := by sorry

/-- Lemma 4.4, including zero and one letter. -/
theorem J_shuffle [Fintype D] (μ : Sorted k D) :
    J μ (fun _ => amp (Orbit μ)) = fun _ => amp (Perm k) := by sorry

theorem adj_shuffle [Fintype D] (μ : Sorted k D) :
    adj μ (fun _ => amp (Perm k)) = fun _ => amp (Orbit μ) := by sorry

/-- Actual (2.5) with every sorted output included. -/
def fullJ (ψ : Word k D → ℂ) (μ : Sorted k D) : Perm k → ℂ :=
  J μ (fun x => ψ x.val)

theorem fullJ_inner [Fintype D] (ψ φ : Word k D → ℂ) :
    (∑ μ : Sorted k D, ip (fullJ ψ μ) (fullJ φ μ)) = ip ψ φ := by sorry

/-- The range of a block is exactly the left-invariant subspace. -/
def LeftFixed (μ : Sorted k D) (f : Perm k → ℂ) : Prop :=
  ∀ h : Stabilizer μ, ∀ g, f (h.val * g) = f g

theorem J_leftFixed (μ : Sorted k D) (ψ : Orbit μ → ℂ) : LeftFixed μ (J μ ψ) := by sorry

theorem J_adj_fixed (μ : Sorted k D) (f : Perm k → ℂ) (hf : LeftFixed μ f) :
    J μ (adj μ f) = f := by sorry

theorem J_range (μ : Sorted k D) (f : Perm k → ℂ) : (∃ ψ, J μ ψ = f) ↔ LeftFixed μ f := by sorry

/-- Slot action on input amplitudes. -/
def slots (μ : Sorted k D) (π : Perm k) (ψ : Orbit μ → ℂ) (x : Orbit μ) : ℂ :=
  ψ ⟨move π⁻¹ x.val, (sort_move _ _).trans x.property⟩

theorem J_slots (μ : Sorted k D) (π : Perm k) (ψ : Orbit μ → ℂ) (g : Perm k) :
    J μ (slots μ π ψ) g = J μ ψ (g * π) := by sorry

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
    fourier R (fun g => f g⁻¹) a i j = fourier R f a j i := by sorry

theorem fourier_left (R : Orthogonal k T) (f : Perm k → ℂ) (h : Perm k)
    (a : Λ) (i j : T a) :
    fourier R (fun g => f (h⁻¹ * g)) a i j = ∑ l, R.ρ a h i l * fourier R f a l j := by sorry

theorem fourier_right (R : Orthogonal k T) (f : Perm k → ℂ) (π : Perm k)
    (a : Λ) (i j : T a) :
    fourier R (fun g => f (g * π)) a i j = ∑ l, R.ρ a π j l * fourier R f a i l := by sorry

theorem second_index (R : Orthogonal k T) (μ : Sorted k D) (π : Perm k)
    (ψ : Orbit μ → ℂ) (a : Λ) (i j : T a) :
    fourier R (J μ (slots μ π ψ)) a i j =
      ∑ l, R.ρ a π j l * fourier R (J μ ψ) a i l := by sorry

def Fixed (R : Orthogonal k T) (μ : Sorted k D) (a : Λ) (v : T a → ℂ) : Prop :=
  ∀ h : Stabilizer μ, ∀ i, (∑ l, R.ρ a h.val i l * v l) = v i

theorem first_index (R : Orthogonal k T) (μ : Sorted k D) (ψ : Orbit μ → ℂ)
    (a : Λ) (j : T a) : Fixed R μ a (fun i => fourier R (J μ ψ) a i j) := by sorry

theorem height_support (R : Orthogonal k T) (μ : Sorted k D) (ψ : Orbit μ → ℂ)
    (a : Λ) (hzero : ∀ v, Fixed R μ a v → v = 0) (i j : T a) :
    fourier R (J μ ψ) a i j = 0 := by sorry

theorem fixed_preimage (R : Orthogonal k T) (hF : Function.Injective (fourier R))
    (μ : Sorted k D) (f : Perm k → ℂ)
    (hf : ∀ a j, Fixed R μ a (fun i => fourier R f a i j)) : LeftFixed μ f := by sorry

/-- Complete range characterization, using Fourier bijectivity from B.2. -/
theorem fourier_range (R : Orthogonal k T) (hF : Function.Bijective (fourier R))
    (μ : Sorted k D) (w : Spectrum T) :
    (∃! ψ, fourier R (J μ ψ) = w) ↔ (∀ a j, Fixed R μ a (fun i => w a i j)) := by sorry

/-- Matrix with one nonzero shape and one nonzero column. -/
def column (a : Λ) (v : T a → ℂ) (j : T a) : Spectrum T :=
  fun b i l => if h : b = a then if (h ▸ l : T a) = j then v (h ▸ i) else 0 else 0

theorem column_fixed (R : Orthogonal k T) (μ : Sorted k D)
    (a : Λ) (v : T a → ℂ) (hv : Fixed R μ a v) (j : T a) (b : Λ) (l : T b) :
    Fixed R μ b (fun i => column a v j b i l) := by sorry

/-- (2.6): each invariant refinement column has one and only one word
preimage. Its phase is fixed, with no free phase factor. -/
theorem schur_preimage (R : Orthogonal k T) (hF : Function.Bijective (fourier R))
    (μ : Sorted k D) (a : Λ) (v : T a → ℂ) (hv : Fixed R μ a v) (j : T a) :
    ∃! ψ, fourier R (J μ ψ) = column a v j := by sorry

/-- The ideal forward and reverse maps of Algorithm 4.1, per content.
The decoder may write an arbitrary collection of output registers. -/
theorem algorithm41 {Y : Type} (R : Orthogonal k T)
    (F : (Perm k → ℂ) ≃ Spectrum T) (hF : ⇑F = fourier R)
    (μ : Sorted k D) (a : Λ) (v : T a → ℂ) (hv : Fixed R μ a v) (j : T a)
    (decode : Spectrum T → Y) (encode : Y → Spectrum T) (y : Y)
    (hd : decode (column a v j) = y) (he : encode y = column a v j) :
    ∃ ψ, fourier R (J μ ψ) = column a v j ∧
      decode (F (J μ ψ)) = y ∧ adj μ (F.symm (encode y)) = ψ := by sorry

end Fourier

section Accuracy
variable {A B C E : Type} [MetricSpace A] [MetricSpace B] [MetricSpace C] [MetricSpace E]

/-- Error is evaluated on the ideal images, even when inputs are entangled
with idle workspace. No success projection occurs. -/
theorem forward_reverse_error (U : A ≃ᵢ B) (x : A) (y : B) :
    dist (U.symm y) x = dist (U x) y := by sorry

/-- Error accounting for both calls of Lemma 4.4. -/
theorem shuffle_error (orders : A ≃ᵢ B) (coset : C ≃ᵢ B) (x : A) (u : B) (s : C) (δ : ℝ)
    (ho : dist (orders x) u ≤ δ / 2) (hc : dist (coset s) u ≤ δ / 2) :
    dist (coset.symm (orders x)) s ≤ δ ∧ dist (orders.symm (coset s)) x ≤ δ := by sorry

/-- The three calls in Lemma 3.1 incur one third of the budget each.
The same estimate applies to the inverse on the ideal output. -/
theorem schur_error (U : A ≃ᵢ B) (V : B ≃ᵢ C) (W : C ≃ᵢ E)
    (x : A) (j : B) (f : C) (y : E) (ε : ℝ)
    (hj : dist (U x) j ≤ ε / 3) (hf : dist (V j) f ≤ ε / 3) (hd : dist (W f) y ≤ ε / 3) :
    dist (W (V (U x))) y ≤ ε ∧ dist (U.symm (V.symm (W.symm y))) x ≤ ε := by sorry

/-- Quantitative choice of N in Lemma 4.1. -/
theorem preparation_budget (k N δ : ℝ) (hk : 0 ≤ k) (hN : 1 ≤ N)
    (hδ : 0 < δ) (hsize : 32 * k / δ ≤ N) : 2 * k / N ^ 2 ≤ δ := by sorry

end Accuracy

end FourierSchur.Coset

end
end
