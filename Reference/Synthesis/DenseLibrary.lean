import Reference.Foundations.CircuitModel
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.DeriveCountable
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Set.Countable
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Reference.RepresentationTheory.CharacterIsomorphism
import Mathlib.Data.List.Forall2
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Complex.Polynomial.Basic

-- Dense Library
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Existence of finite inverse-closed dense gate libraries (A.6)

The construction uses one-parameter subgroups in the skew-adjoint directions
of a real matrix basis. Two times per direction suffice. A local inverse
function argument proves that the closed subgroup they generate contains a
neighborhood of the identity. Compactness supplies finitely many coset
representatives, without a connectedness assumption.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.DenseLibrary

open Filter NormedSpace
open scoped Topology

section Compact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Add representatives of the finitely many open cosets and include inverses. -/
theorem complete_library (s : Finset G)
    (ho : ((Subgroup.closure (s : Set G)).topologicalClosure : Set G) ∈ 𝓝 (1 : G)) :
    ∃ t : Finset G, (∀ g ∈ t, g⁻¹ ∈ t) ∧ Dense (Subgroup.closure (t : Set G) : Set G) := by sorry

end Compact

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Mat (ι : Type*) := Matrix ι ι ℂ
abbrev GroupU (ι : Type*) [Fintype ι] [DecidableEq ι] := unitary (Mat ι)

theorem compact_unitaries (ι : Type*) [Fintype ι] [DecidableEq ι] :
    CompactSpace (GroupU ι) := by sorry

/-- The one-parameter subgroup in a skew-adjoint direction. -/
def flow (X : skewAdjoint (Mat ι)) (t : ℝ) : GroupU ι :=
  ⟨exp (t • (X : Mat ι)), by
    let +nondep : NormedAlgebra ℚ (Mat ι) := .restrictScalars ℚ ℂ _
    exact exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem t X.property)⟩

theorem flow_zero (X : skewAdjoint (Mat ι)) : flow X 0 = 1 := by sorry

theorem flow_add (X : skewAdjoint (Mat ι)) (s t : ℝ) :
    flow X (s+t) = flow X s * flow X t := by sorry

theorem flow_neg (X : skewAdjoint (Mat ι)) (t : ℝ) :
    flow X (-t) = (flow X t)⁻¹ := by sorry

theorem flow_continuous (X : skewAdjoint (Mat ι)) : Continuous (flow X) := by sorry

/-- The elements at times 1 and √2 generate the full one-parameter group
after taking the closure. -/
theorem flow_mem (H : Subgroup (GroupU ι)) (hc : IsClosed (H : Set (GroupU ι)))
    (X : skewAdjoint (Mat ι)) (h₁ : flow X 1 ∈ H) (h₂ : flow X (Real.sqrt 2) ∈ H)
    (t : ℝ) : flow X t ∈ H := by sorry

/-- A subgroup-valued map whose derivative at zero is the given real
linear map. We use the ambient matrix space as a coordinate chart. -/
def Attained (H : Subgroup (GroupU ι)) (D : Mat ι →L[ℝ] Mat ι) : Prop :=
  ∃ p : Mat ι → GroupU ι, p 0 = 1 ∧ (∀ X, p X ∈ H) ∧
    HasStrictFDerivAt (fun X => (p X : Mat ι)) D 0

theorem attained_zero (H : Subgroup (GroupU ι)) : Attained H 0 := by sorry

theorem attained_add (H : Subgroup (GroupU ι)) {D E : Mat ι →L[ℝ] Mat ι}
    (hd : Attained H D) (he : Attained H E) : Attained H (D + E) := by sorry

theorem attained_sum (H : Subgroup (GroupU ι)) {J : Type*}
    (s : Finset J) (D : J → Mat ι →L[ℝ] Mat ι) (hd : ∀ i, Attained H (D i)) :
    Attained H (∑ i ∈ s, D i) := by sorry

theorem attained_flow (H : Subgroup (GroupU ι)) (X : skewAdjoint (Mat ι))
    (hm : ∀ t : ℝ, flow X t ∈ H) (c : Mat ι →L[ℝ] ℝ) :
    Attained H (c.smulRight (X : Mat ι)) := by sorry

/-- Projection onto the real skew-adjoint subspace. -/
def skewProj (ι : Type*) [Fintype ι] [DecidableEq ι] : Mat ι →L[ℝ] Mat ι :=
  ((skewAdjoint.submodule ℝ (Mat ι)).subtype.comp (skewAdjointPart ℝ)).toContinuousLinearMap

theorem complement_self (X : Mat ι) : star ((1 - skewProj ι) X) = (1 - skewProj ι) X := by sorry

/-- If the transverse displacement is small, the only way the output can
still be unitary is for this displacement to vanish. -/
theorem transverse_zero (U : GroupU ι) (X : Mat ι) (hs : star X = X)
    (hu : IsUnit (2 + X)) (h : (U : Mat ι) * (1 + X) ∈ unitary (Mat ι)) :
    X = 0 := by sorry

theorem neighborhood_of_attained (H : Subgroup (GroupU ι)) (h : Attained H (skewProj ι)) :
    (H : Set (GroupU ι)) ∈ 𝓝 (1 : GroupU ι) := by sorry

/-- The real matrix basis yields a finite list of one-parameter subgroups.
Their velocities add up to the skew projection. -/
theorem basis_velocity {J : Type*} [Fintype J] (b : Module.Basis J ℝ (Mat ι)) :
    (∑ i, (b.coord i).toContinuousLinearMap.smulRight (skewProj ι (b i))) = skewProj ι := by sorry

/-- A finite family of elements whose generated closed subgroup contains
a neighborhood of the identity. -/
theorem finite_open_generators (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ s : Finset (GroupU ι),
      ((Subgroup.closure (s : Set (GroupU ι))).topologicalClosure : Set (GroupU ι)) ∈
        𝓝 (1 : GroupU ι) := by sorry

/-- Existence for an arbitrary finite matrix index set, including the
zero-dimensional case. This is an existence theorem with no assertion
about computability of a dense library chosen by the user. -/
theorem exists_dense (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ s : Finset (unitary (Matrix ι ι ℂ)), (∀ g ∈ s, g⁻¹ ∈ s) ∧
      Dense (Subgroup.closure (s : Set (unitary (Matrix ι ι ℂ))) : Set (unitary (Matrix ι ι ℂ))) := by sorry

/-! ## Local words in execution order -/

open FourierSchur.Model

def gateEquiv (k : ℕ) : GroupU (Bits k) ≃* UnitaryOn k :=
  let e := Matrix.toEuclideanCLM (n := Bits k) (𝕜 := ℂ)
  let m : Mat (Bits k) ≃⋆* (Space k →L[ℂ] Space k) :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_mul' := map_mul e
      map_star' := map_star e }
  (Unitary.mapEquiv m).toMulEquiv.trans Unitary.linearIsometryEquiv

theorem gate_error {k : ℕ} (A B : GroupU (Bits k)) (x : Space k) (hx : ‖x‖ = 1) :
    ‖gateEquiv k A x - gateEquiv k B x‖ ≤ dist A B := by sorry

open scoped Pointwise in
theorem library_words {G : Type*} [Group G] (s : Finset G) (hi : ∀ g ∈ s, g⁻¹ ∈ s)
    {g : G} (hg : g ∈ Subgroup.closure (s : Set G)) :
    ∃ l : List G, (∀ y ∈ l, y ∈ s) ∧ l.prod = g := by sorry

theorem order_with_tail {k : ℕ} (L : List (UnitaryOn k)) (T : UnitaryOn k) :
    L.reverse.foldr (fun (g h : UnitaryOn k) => g.trans h) T = T * L.prod := by sorry

theorem execution_order {k : ℕ} (L : List (UnitaryOn k)) :
    L.reverse.foldr (fun (g h : UnitaryOn k) => g.trans h) (LinearIsometryEquiv.refl ℂ (Space k)) = L.prod := by sorry

theorem exists_local_library (k : ℕ) :
    ∃ s : Finset (UnitaryOn k), (∀ g ∈ s, g.symm ∈ s) ∧
      ∀ (U : UnitaryOn k) (ε : ℝ), 0 < ε →
        ∃ L : List (UnitaryOn k), (∀ g ∈ L, g ∈ s) ∧
        ∀ x : Space k, ‖x‖ = 1 →
          ‖(L.foldr (fun (g h : UnitaryOn k) => g.trans h) (LinearIsometryEquiv.refl ℂ (Space k))) x - U x‖ ≤ ε := by sorry

end FourierSchur.DenseLibrary

end
end

-- Library
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Fixed libraries of local gates and the small-register density condition of A.6. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Library
open Model

abbrev Alphabet := ∀ k : ℕ, Finset (UnitaryOn k)

def Allowed {n : ℕ} (G : Alphabet) (C : Circuit n) : Prop :=
  ∀ g ∈ C, g.U ∈ G g.active

def Closed (G : Alphabet) : Prop :=
  ∀ k, ∀ U ∈ G k, U.symm ∈ G k

def Universal (G : Alphabet) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∀ U : UnitaryOn n,
    LinearMap.det U.toLinearEquiv.toLinearMap = 1 →
    ∀ ε : ℝ, 0 < ε → ∃ C : Circuit n, Allowed G C ∧
      ∀ x : Space n, ‖x‖ = 1 → ‖run C x - U x‖ ≤ ε

end FourierSchur.Library

end
end

-- Machine Count
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Countability of generation machines up to input/output behavior

The bundled stack machines quantify over arbitrary finite types. We number
their elements, copy all primitive functions into finite tables, and prove a
step-by-step simulation. Only the syntax of the resulting programs needs to
be countable. Internal stack alphabets need not be inhabited.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Computability FourierSchur.Model.Generation
open Turing hiding Tape
namespace FourierSchur.MachineCount

abbrev Machine := TM2ComputableAux Γ' Γ'

def Runs (M : Machine) (x y : Tape) : Prop :=
  Nonempty (TM2Outputs M.tm (x.map M.inputAlphabet.invFun)
    (some (y.map M.outputAlphabet.invFun)))

def graphs : Set (Tape → Tape → Prop) :=
  {R | ∃ M : Machine, (∀ i, Finite (M.tm.Γ i)) ∧ R = Runs M}

theorem of_time {M : Machine} {x y : Tape} {t : ℕ}
    (h : Nonempty (TM2OutputsInTime M.tm (x.map M.inputAlphabet.invFun)
      (some (y.map M.outputAlphabet.invFun)) t)) : Runs M x y := by sorry

theorem terminal_unique_le {A : Type} (f : A → Option A) {x y z : A} {m n : ℕ}
    (h : (flip bind f)^[m] (some x) = some y)
    (g : (flip bind f)^[n] (some x) = some z)
    (hy : f y = none) (hle : m ≤ n) : y = z := by sorry

theorem single_valued {M : Machine} {x y z : Tape}
    (h : Runs M x y) (g : Runs M x z) : y = z := by sorry

/- Finite graphs are sufficient even when the source or target alphabet is
empty. The default in lookup is used only off the image of a real input. -/
abbrev Table (A B : Type) := Finset (A × B)

def lookup {A B : Type} (t : Table A B) (a : A) (fallback : B) : B :=
  if h : ∃ b, (a,b) ∈ t then h.choose else fallback

def tab {X A B : Type} [Finite X] (e : X → A) (f : X → B) : Table A B := by
  letI := Fintype.ofFinite X
  exact Finset.univ.image fun x => (e x, f x)

theorem lookup_tab {X A B : Type} [Finite X] {e : X → A}
    (he : Function.Injective e) (f : X → B) (x : X) (b : B) :
    lookup (tab e f) (e x) b = f x := by sorry

abbrev Cells := ℕ → List ℕ
abbrev Config := Option ℕ × ℕ × Cells
abbrev TopTable := Table (ℕ × Option ℕ) ℕ

inductive Ins where
  | push : ℕ → Table ℕ ℕ → Ins → Ins
  | peek : ℕ → TopTable → Ins → Ins
  | pop : ℕ → TopTable → Ins → Ins
  | load : Table ℕ ℕ → Ins → Ins
  | branch : Table ℕ Bool → Ins → Ins → Ins
  | goto : Table ℕ ℕ → Ins
  | halt : Ins
  deriving Countable

def exec : Ins → ℕ → Cells → Config
  | .push k t q, v, s => exec q v (Function.update s k (lookup t v 0 :: s k))
  | .peek k t q, v, s => exec q (lookup t (v, (s k).head?) 0) s
  | .pop k t q, v, s => exec q (lookup t (v, (s k).head?) 0) (Function.update s k (s k).tail)
  | .load t q, v, s => exec q (lookup t v 0) s
  | .branch t q r, v, s => cond (lookup t v false) (exec q v s) (exec r v s)
  | .goto t, v, s => (some (lookup t v 0),v,s)
  | .halt, v, s => (none,v,s)

structure Program where
  start : ℕ
  initial : ℕ
  src : ℕ
  dst : ℕ
  input : Γ' → ℕ
  output : Γ' → ℕ
  body : Table ℕ Ins
  deriving Countable

def tick (p : Program) : Option Config → Option Config
  | none => none
  | some (none,_,_) => none
  | some (some l,v,s) => some (exec (lookup p.body l .halt) v s)

def blank : Cells := fun _ => []

def accepts (p : Program) (x y : Tape) : Prop :=
  ∃ n : ℕ, (tick p)^[n] (some (some p.start, p.initial,
    Function.update blank p.src (x.map p.input))) =
    some (none, p.initial, Function.update blank p.dst (y.map p.output))

structure Names (t : FinTM2) where
  index : t.K ↪ ℕ
  letter : ∀ k, t.Γ k ↪ ℕ
  label : t.Λ ↪ ℕ
  state : t.σ ↪ ℕ

def names (t : FinTM2) (h : ∀ k, Finite (t.Γ k)) : Names t := by
  letI := t.kFin
  letI := t.ΛFin
  letI := t.σFin
  letI : ∀ k, Finite (t.Γ k) := h
  exact ⟨(nonempty_embedding_nat _).some, fun _ => (nonempty_embedding_nat _).some,
    (nonempty_embedding_nat _).some, (nonempty_embedding_nat _).some⟩

variable {t : FinTM2} (e : Names t)
abbrev Stack (t : FinTM2) := ∀ k, List (t.Γ k)

def stack (s : Stack t) : Cells := fun i =>
  if h : i ∈ Set.range e.index then (s h.choose).map (e.letter h.choose) else []

theorem stack_at (s : Stack t) (k : t.K) :
    stack e s (e.index k) = (s k).map (e.letter k) := by sorry

theorem stack_update (s : Stack t) (k : t.K) (xs : List (t.Γ k)) :
    stack e (Function.update s k xs) =
      Function.update (stack e s) (e.index k) (xs.map (e.letter k)) := by sorry

theorem stack_blank : stack e (fun _ => []) = blank := by sorry

def cfg (s : TM2.Cfg t.Γ t.Λ t.σ) : Config :=
  (s.l.map e.label,e.state s.var,stack e s.stk)

theorem cfg_injective : Function.Injective (cfg e) := by sorry

attribute [local instance] FinTM2.σFin FinTM2.ΛFin

def topKey (k : t.K) (x : t.σ × Option (t.Γ k)) : ℕ × Option ℕ :=
  (e.state x.1, x.2.map (e.letter k))

theorem topKey_injective (k : t.K) : Function.Injective (topKey e k) := by sorry

variable (h : ∀ k, Finite (t.Γ k))

def topTable (k : t.K) (f : t.σ → Option (t.Γ k) → t.σ) : TopTable := by
  letI := h k
  exact tab (topKey e k) fun x => e.state (f x.1 x.2)

theorem read_top (k : t.K) (f : t.σ → Option (t.Γ k) → t.σ) (v : t.σ) (s : Stack t) :
    lookup (topTable e h k f) (e.state v, (stack e s (e.index k)).head?) 0 =
      e.state (f v (s k).head?) := by sorry

def compile : TM2.Stmt t.Γ t.Λ t.σ → Ins
  | .push k f q => .push (e.index k) (tab e.state fun x => e.letter k (f x)) (compile q)
  | .peek k f q => .peek (e.index k) (topTable e h k f) (compile q)
  | .pop k f q => .pop (e.index k) (topTable e h k f) (compile q)
  | .load f q => .load (tab e.state fun x => e.state (f x)) (compile q)
  | .branch f q r => .branch (tab e.state f) (compile q) (compile r)
  | .goto f => .goto (tab e.state fun x => e.label (f x))
  | .halt => .halt

theorem simulation (q : TM2.Stmt t.Γ t.Λ t.σ) (v : t.σ) (s : Stack t) :
    exec (compile e h q) (e.state v) (stack e s) = cfg e (TM2.stepAux q v s) := by sorry

variable (M : Machine) (E : Names M.tm) (H : ∀ k, Finite (M.tm.Γ k))

def program : Program where
  start := E.label M.tm.main
  initial := E.state M.tm.initialState
  src := E.index M.tm.k₀
  dst := E.index M.tm.k₁
  input := fun a => E.letter M.tm.k₀ (M.inputAlphabet.invFun a)
  output := fun a => E.letter M.tm.k₁ (M.outputAlphabet.invFun a)
  body := tab E.label fun l => compile E H (M.tm.m l)

theorem one_step (x : Option M.tm.Cfg) :
    tick (program M E H) (x.map (cfg E)) = (flip bind M.tm.step x).map (cfg E) := by sorry

theorem n_steps (n : ℕ) (x : Option M.tm.Cfg) :
    (tick (program M E H))^[n] (x.map (cfg E)) =
      ((flip bind M.tm.step)^[n] x).map (cfg E) := by sorry

theorem init_encoded (x : Tape) :
    cfg E (initList M.tm (x.map M.inputAlphabet.invFun)) =
    (some (program M E H).start, (program M E H).initial,
      Function.update blank (program M E H).src (x.map (program M E H).input)) := by sorry

theorem halt_encoded (y : Tape) :
    cfg E (haltList M.tm (y.map M.outputAlphabet.invFun)) =
    (none, (program M E H).initial,
      Function.update blank (program M E H).dst (y.map (program M E H).output)) := by sorry

theorem program_correct : accepts (program M E H) = Runs M := by sorry

theorem countable_graphs : graphs.Countable := by sorry

theorem graph_functional {R : Tape → Tape → Prop} (h : R ∈ graphs) {x y z : Tape}
    (hy : R x y) (hz : R x z) : y = z := by sorry

/-- Uniform families have a single graph in the countable set, common to all
instance and precision requests. This erases just the polynomial time bound. -/
theorem uniform_graph {ι : Type} {params : Computability.Encoding ι Bool}
    {width : ι → ℕ} {family : ∀ x, Model.Circuit (width x)}
    (hu : Model.Generation.Uniform params width family) :
    ∃ R ∈ graphs, ∀ x p, ∃ ts : List Tape, List.Forall₂ (Describes p) (family x) ts ∧
      R ((params.encode x).map Γ'.bit ++ [Γ'.comma] ++ unsigned p)
        (unsigned (width x) ++ ts.flatten) := by sorry

end FourierSchur.MachineCount

end
end

-- Phase Twist
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Simultaneous rephasing of the one-state of every physical wire. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.PhaseTwist
open Model
variable {n k a : ℕ}

def tag (z : Circle) (b : Bool) : ℂ := if b then z else 1
def phase (z : Circle) (b : Bits n) : ℂ := ∏ i, tag z (b i)

theorem phase_inv_mul (z : Circle) (b : Bits n) : phase z⁻¹ b * phase z b = 1 := by sorry

theorem norm_phase (z : Circle) (b : Bits n) : ‖phase z b‖ = 1 := by sorry

def rotate (z : Circle) (x : Space n) : Space n :=
  WithLp.toLp 2 (fun b => phase z b * x b)

theorem rotate_inv (z : Circle) (x : Space n) : rotate z⁻¹ (rotate z x) = x := by sorry

def diag (z : Circle) (n : ℕ) : UnitaryOn n where
  toFun := rotate z
  invFun := rotate z⁻¹
  left_inv := rotate_inv z
  right_inv x := by simpa using rotate_inv z⁻¹ x
  map_add' x y := by
    ext b
    exact mul_add (phase z b) (x b) (y b)
  map_smul' c x := by
    ext b
    exact mul_left_comm (phase z b) c (x b)
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl (fun b _ => by
      change ‖phase z b * x b‖ ^ 2 = _
      rw [norm_mul, norm_phase, one_mul])

theorem diag_apply (z : Circle) (x : Space n) (b : Bits n) :
    diag z n x b = phase z b * x b := by sorry

theorem diag_inv (z : Circle) (n : ℕ) : diag z⁻¹ n = (diag z n).symm := by sorry

def twist (z : Circle) (U : UnitaryOn n) : UnitaryOn n :=
  (diag z n).symm.trans (U.trans (diag z n))

theorem twist_apply (z : Circle) (U : UnitaryOn n) (x : Space n) :
    twist z U (diag z n x) = diag z n (U x) := by sorry

theorem untwist (z : Circle) (U : UnitaryOn n) : twist z⁻¹ (twist z U) = U := by sorry

theorem det_twist (z : Circle) (U : UnitaryOn n) :
    LinearMap.det (twist z U).toLinearEquiv.toLinearMap =
    LinearMap.det U.toLinearEquiv.toLinearMap := by sorry

theorem phase_split (z : Circle) (e : Layout n k a) (b : Bits n) :
    phase z b = phase z (splitBits e b).1 * phase z (splitBits e b).2 := by sorry

theorem split_diag (z : Circle) (e : Layout n k a) (x : Space n) (r : Bits a) :
    split e (diag z n x) r = phase z r • diag z k (split e x r) := by sorry

def onGate (z : Circle) (g : Gate n) : Gate n := { g with U := twist z g.U }

theorem act_twist (z : Circle) (g : Gate n) (x : Space n) :
    (onGate z g).act (diag z n x) = diag z n (g.act x) := by sorry

theorem onCircuit (z : Circle) (C : Circuit n) (x : Space n) :
    run (C.map (onGate z)) (diag z n x) = diag z n (run C x) := by sorry

end FourierSchur.PhaseTwist

end
end

-- Toffoli
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Elementary reversible gates in the physical circuit model (A.1)

All gates below act on one or two actual wires, with a permutation of wire
addresses as the only routing primitive. The controlled square root of NOT
is built as a linear combination of the identity and a controlled bit flip.
The five-gate implementation restores both controls and has no extra phase.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Toffoli
open FourierSchur.Model
open scoped InnerProductSpace ComplexConjugate

variable {n m a : ℕ}

def basis (b : Bits n) : Space n := EuclideanSpace.single b 1

theorem basis_at (x y : Bits n) : basis x y = if y = x then 1 else 0 := by sorry

def perm (p : Equiv.Perm (Bits n)) : UnitaryOn n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ p

theorem perm_basis (p : Equiv.Perm (Bits n)) (b : Bits n) :
    perm p (basis b) = basis (p b) := by sorry

theorem split_basis (e : Layout n m a) (b : Bits n) (r : Bits a) :
    split e (basis b) r =
      if r = (splitBits e b).1 then basis (splitBits e b).2 else 0 := by sorry

theorem split_update (e : Layout n m a) (b : Bits n) (i : Fin m) (v : Bool) :
    splitBits e (Function.update b (e (.inl i)) v) =
      ⟨(splitBits e b).1, Function.update (splitBits e b).2 i v⟩ := by sorry

theorem extend_perm (e : Layout n m a) (p : Equiv.Perm (Bits m))
    (b c : Bits n) (h : splitBits e c = ⟨(splitBits e b).1,p (splitBits e b).2⟩) :
    extend e (perm p) (basis b) = basis c := by sorry

def α : ℂ := (1+Complex.I)/2
def β : ℂ := (1-Complex.I)/2

theorem coeff_add : α + β = 1 := by sorry

theorem coeff_diag : α*α + β*β = 0 := by sorry

theorem coeff_cross : α*β + β*α = 1 := by sorry

theorem twice (x y : Space n) :
    α • (α • x + β • y) + β • (α • y + β • x) = y := by sorry

/-- For every involutory unitary P, the two-eigenvalue interpolation polynomial
α I + β P is again unitary and squares to P. -/
theorem square_root (P : UnitaryOn n) (hP : ∀ x, P (P x) = x) :
    ∃ V : UnitaryOn n, (∀ x, V x = α • x + β • P x) ∧ ∀ x, V (V x) = P x := by sorry

theorem extend_root (e : Layout n m a) (V P : UnitaryOn m)
    (hV : ∀ x, V x = α • x + β • P x) (x : Space n) :
    extend e V x = α • x + β • extend e P x := by sorry

def flipAt (k : Fin n) (b : Bits n) : Bits n := Function.update b k (!b k)

theorem flip_twice (k : Fin n) (b : Bits n) : flipAt k (flipAt k b) = b := by sorry

theorem flip_other {i k : Fin n} (hik : i ≠ k) (b : Bits n) : flipAt k b i = b i := by sorry

theorem flip_same (k : Fin n) (b : Bits n) : flipAt k b k = (!b k) := by sorry

theorem flip_comm {j k : Fin n} (hjk : j ≠ k) (b : Bits n) :
    flipAt k (flipAt j b) = flipAt j (flipAt k b) := by sorry

def flipPerm (k : Fin n) : Equiv.Perm (Bits n) where
  toFun := flipAt k
  invFun := flipAt k
  left_inv := flip_twice k
  right_inv := flip_twice k

def controlled (i k : Fin n) (b : Bits n) : Bits n :=
  if b i then flipAt k b else b

theorem controlled_twice (i k : Fin n) (hik : i ≠ k) (b : Bits n) :
    controlled i k (controlled i k b) = b := by sorry

def controlPerm (i k : Fin n) (hik : i ≠ k) : Equiv.Perm (Bits n) where
  toFun := controlled i k
  invFun := controlled i k
  left_inv := controlled_twice i k hik
  right_inv := controlled_twice i k hik

theorem split_flip (e : Layout n m a) (k : Fin m) (b : Bits n) :
    splitBits e (flipAt (e (.inl k)) b) =
      ⟨(splitBits e b).1, flipAt k (splitBits e b).2⟩ := by sorry

/-- Single-qubit NOT at any address. -/
theorem x_gate (k : Fin n) :
    ∃ c : Circuit n, c.length ≤ 1 ∧
      ∀ b : Bits n, run c (basis b) = basis (Function.update b k (!b k)) := by sorry

theorem layout_pair (i k : Fin n) (hik : i ≠ k) :
    ∃ (a : ℕ) (e : Layout n 2 a), e (.inl 0) = i ∧ e (.inl 1) = k := by sorry

def cx : Equiv.Perm (Bits 2) := controlPerm 0 1 (by decide)

theorem lift_control (e : Layout n 2 a) (i k : Fin n)
    (hi : e (.inl 0) = i) (hk : e (.inl 1) = k) (b : Bits n) :
    extend e (perm cx) (basis b) = basis (controlled i k b) := by sorry

theorem control_gate (i k : Fin n) (hik : i ≠ k) :
    ∃ g : Gate n, ∀ b : Bits n,
      g.act (basis b) = if b i then basis (flipAt k b) else basis b := by sorry

/-- A single two-qubit controlled NOT with arbitrary distinct addresses. -/
theorem cnot (i k : Fin n) (hik : i ≠ k) :
    ∃ c : Circuit n, c.length ≤ 1 ∧
      ∀ b : Bits n, run c (basis b) = basis (Function.update b k (b k ^^ b i)) := by sorry

/-- One gate implements a controlled square root and one implements its
inverse. The qubit count does not depend on which two wires were chosen. -/
theorem controlled_roots (i k : Fin n) (hik : i ≠ k) :
    ∃ f r : Gate n,
      (∀ b : Bits n, f.act (basis b) =
        if b i then α • basis b + β • basis (flipAt k b) else basis b) ∧
      (∀ b : Bits n, r.act (basis b) =
        if b i then β • basis b + α • basis (flipAt k b) else basis b) := by sorry

theorem cancel_forward (x y : Space n) :
    α • (β • x + α • y) + β • (β • y + α • x) = x := by sorry

theorem cancel_backward (x y : Space n) :
    β • (α • x + β • y) + α • (α • y + β • x) = x := by sorry

/-- The five elementary gates, in temporal order, are controlled-V from j,
CNOT from i to j, controlled-V† from j, the same CNOT, and controlled-V
from i. Both controls are returned in their original computational states. -/
theorem toffoli (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ c : Circuit n, c.length ≤ 5 ∧ ∀ b : Bits n,
      run c (basis b) = basis (Function.update b k (b k ^^ (b i && b j))) := by sorry

end FourierSchur.Toffoli

end
end

-- Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma A.3. Exact controlled gates on arbitrary physical wires

Two active wires suffice for each step. A controlled two-qubit unitary is
diagonalized on the two data wires. The four selective phases each use three
diagonal two-qubit gates and two controlled flips. No phase is discarded.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Control
open FourierSchur.Model

variable {n k a d b : ℕ}

/-- Reassemble a bit string from spectator and active bits. -/
def pack (e : Layout n k a) (t : Bits a) (x : Bits k) : Bits n :=
  (splitBits e).symm ⟨t,x⟩

theorem pack_left (e : Layout n k a) (t : Bits a) (x : Bits k) (i : Fin k) :
    pack e t x (e (.inl i)) = x i := by sorry

theorem pack_right (e : Layout n k a) (t : Bits a) (x : Bits k) (j : Fin a) :
    pack e t x (e (.inr j)) = t j := by sorry

theorem split_pack (e : Layout n k a) (ψ : Space n) (t : Bits a) (x : Bits k) :
    split e ψ t x = ψ (pack e t x) := by sorry

/-- Compose wire selections. The spectators of the inner selection come first. -/
def nest (e : Layout n k a) (f : Layout k d b) : Layout n d (b+a) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm).trans
    ((Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumCongr f (Equiv.refl _)).trans e))

def flat (k a : ℕ) : Layout (k+a) k a := finSumFinEquiv

theorem pack_nest (e : Layout n k a) (f : Layout k d b)
    (t : Bits a) (u : Bits b) (x : Bits d) :
    pack (nest e f) (pack (flat b a) t u) x = pack e t (pack f u x) := by sorry

theorem split_nest (e : Layout n k a) (f : Layout k d b)
    (ψ : Space n) (t : Bits a) (u : Bits b) :
    split (nest e f) ψ (pack (flat b a) t u) = split f (split e ψ t) u := by sorry

theorem nested_action (e : Layout n k a) (f : Layout k d b) (U : UnitaryOn d)
    (ψ : Space n) (t : Bits a) :
    split e (extend (nest e f) U ψ) t = extend f U (split e ψ t) := by sorry

def placeGate (e : Layout n k a) (g : Gate k) : Gate n :=
  ⟨g.active, g.arity, g.inactive+a, nest e g.wires, g.U⟩

def place (e : Layout n k a) (c : Circuit k) : Circuit n := c.map (placeGate e)

theorem place_length (e : Layout n k a) (c : Circuit k) :
    (place e c).length = c.length := by sorry

theorem place_run (e : Layout n k a) (c : Circuit k) (ψ : Space n) (t : Bits a) :
    split e (run (place e c) ψ) t = run c (split e ψ t) := by sorry

theorem run_place (e : Layout n k a) (c : Circuit k) :
    run (place e c) = extend e (run c) := by sorry

/-- Promote a group of spectators to active wires. -/
def promote (e : Layout n k a) (s : Layout a d b) : Layout n (k+d) b :=
  (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) s).trans e))

theorem pack_promote (e : Layout n k a) (s : Layout a d b)
    (u : Bits b) (v : Bits d) (x : Bits k) :
    pack (promote e s) u (pack (flat k d) v x) = pack e (pack s u v) x := by sorry

theorem split_promote (e : Layout n k a) (s : Layout a d b)
    (ψ : Space n) (u : Bits b) (v : Bits d) :
    split (flat k d) (split (promote e s) ψ u) v = split e ψ (pack s u v) := by sorry

/-- Run a circuit on a data register and a single selected control wire. -/
theorem promote_control (e : Layout n k a) (s : Layout a 1 b)
    (U : UnitaryOn k) (flag : Bool) (c : Circuit (k+1))
    (h : ∀ (ψ : Space (k+1)) (v : Bits 1),
      split (flat k 1) (run c ψ) v =
        if v 0 = flag then U (split (flat k 1) ψ v) else split (flat k 1) ψ v)
    (ψ : Space n) (t : Bits a) :
    split e (run (place (promote e s) c) ψ) t =
      if t (s (.inl 0)) = flag then U (split e ψ t) else split e ψ t := by sorry

/-- One exact two-qubit primitive, as a singleton physical gate list. -/
def pairGate (e : Layout n 2 a) (V : UnitaryOn 2) : Circuit n :=
  [⟨2, Or.inr rfl, a, e, V⟩]

theorem pairGate_run (e : Layout n 2 a) (V : UnitaryOn 2) :
    run (pairGate e V) = extend e V := by sorry

theorem pairGate_length (e : Layout n 2 a) (V : UnitaryOn 2) :
    (pairGate e V).length = 1 := by sorry

/-- A single phase with its exact inverse. -/
def scalar (z : ℂ) (h : ‖z‖ = 1) : ℂ ≃ₗᵢ[ℂ] ℂ where
  toFun x := z * x
  invFun x := z⁻¹ * x
  map_add' _ _ := mul_add _ _ _
  map_smul' c x := mul_left_comm z c x
  left_inv x := inv_mul_cancel_left₀ (norm_ne_zero_iff.mp (h.symm ▸ one_ne_zero)) x
  right_inv x := mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (h.symm ▸ one_ne_zero)) x
  norm_map' x := by change ‖z * x‖ = ‖x‖; rw [norm_mul,h,one_mul]

/-- Both control senses are allowed because this gate only uses two wires. -/
def phase (r : ℂ) (hr : ‖r‖ = 1) (s t : Bool) : UnitaryOn 2 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun x : Bits 2 =>
    if x 1 = t ∧ x 0 = s then scalar r hr else .refl ℂ ℂ

theorem phase_apply (r : ℂ) (hr : ‖r‖ = 1) (s t : Bool) (ψ : Space 2) (x : Bits 2) :
    phase r hr s t ψ x =
    Primitives.controlled (Primitives.phaseEntry r s (x 0)) (decide (x 1 = t)) (ψ x) := by sorry

theorem phase_gate (e : Layout n 2 a) (r : ℂ) (hr : ‖r‖ = 1) (s t : Bool)
    (ψ : Space n) (x : Bits n) :
    run (pairGate e (phase r hr s t)) ψ x =
    Primitives.controlled (Primitives.phaseEntry r s (x (e (.inl 0))))
      (decide (x (e (.inl 1)) = t)) (ψ x) := by sorry

/-- Toggle the high bit precisely on the requested control sector. -/
def toggle (flag : Bool) (x : Bits 2) : Bits 2 :=
  ![x 0, x 1 ^^ decide (x 0 = flag)]

theorem toggle_twice (flag : Bool) (x : Bits 2) : toggle flag (toggle flag x) = x := by sorry

def toggleU (flag : Bool) : UnitaryOn 2 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (⟨toggle flag, toggle flag, toggle_twice flag, toggle_twice flag⟩ : Equiv.Perm (Bits 2))

def lc : Layout 3 2 1 := (flat 2 1).trans (Equiv.swap 1 2)
def ch : Layout 3 2 1 := (flat 2 1).trans (Equiv.swap 0 2)

def triple (l h c : Bool) : Bits 3 := ![l,h,c]

theorem toggle_gate (flag : Bool) (ψ : Space 3) (l h c : Bool) :
    run (pairGate ch (toggleU flag)) ψ (triple l h c) =
      ψ (triple l (h ^^ decide (c = flag)) c) := by sorry

/-- A pair of toggles computes and erases the parity of the two controls. -/
def selective (r : ℂ) (hr : ‖r‖ = 1) (j : Fin 4) (flag : Bool) : Circuit 3 :=
  let lo := Primitives.tagLo j
  let hi := Primitives.tagHi j
  pairGate (flat 2 1) (phase r hr lo hi) ++
    pairGate ch (toggleU flag) ++
    pairGate (flat 2 1) (phase r⁻¹ (by rw [norm_inv,hr,inv_one]) lo hi) ++
    pairGate ch (toggleU flag) ++
    pairGate lc (phase r hr lo flag)

theorem selective_length (r : ℂ) (hr : ‖r‖ = 1) (j : Fin 4) (flag : Bool) :
    (selective r hr j flag).length = 5 := by sorry

theorem eq_toggle (h t b : Bool) : decide ((h ^^ b) = t) = (decide (h = t) ^^ b) := by sorry

def address (i : Fin 4) : Bits 2 := ![Primitives.tagLo i,Primitives.tagHi i]

theorem address_injective : Function.Injective address := by sorry

theorem card_two : Fintype.card (Bits 2) = 4 := by sorry

def addressEquiv : Fin 4 ≃ Bits 2 := Equiv.ofBijective address
  ((Fintype.bijective_iff_injective_and_card address).mpr
    ⟨address_injective, by rw [Fintype.card_fin,card_two]⟩)

theorem selective_apply (r : ℂ) (hr : ‖r‖ = 1) (j : Fin 4) (flag : Bool)
    (ψ : Space 3) (i : Fin 4) (c : Bool) :
    let x := triple (Primitives.tagLo i) (Primitives.tagHi i) c
    run (selective r hr j flag) ψ x =
      Primitives.selectPhase r j (decide (c = flag)) i (ψ x) := by sorry

def diagonalCircuit (r : Fin 4 → ℂ) (hr : ∀ i, ‖r i‖ = 1) (flag : Bool) : Circuit 3 :=
  selective (r 0) (hr 0) 0 flag ++ selective (r 1) (hr 1) 1 flag ++
    selective (r 2) (hr 2) 2 flag ++ selective (r 3) (hr 3) 3 flag

theorem diagonal_length (r : Fin 4 → ℂ) (hr : ∀ i, ‖r i‖ = 1) (flag : Bool) :
    (diagonalCircuit r hr flag).length = 20 := by sorry

theorem split_address (ψ : Space 3) (i : Fin 4) (v : Bits 1) :
    split (flat 2 1) ψ v (address i) =
      ψ (triple (Primitives.tagLo i) (Primitives.tagHi i) (v 0)) := by sorry

theorem diagonal_apply (r : Fin 4 → ℂ) (hr : ∀ i, ‖r i‖ = 1) (flag : Bool)
    (ψ : Space 3) (v : Bits 1) (i : Fin 4) :
    split (flat 2 1) (run (diagonalCircuit r hr flag) ψ) v (address i) =
      Primitives.phaseCircuit r (decide (v 0 = flag)) i (split (flat 2 1) ψ v (address i)) := by sorry

/-- Binary encoding of a four-dimensional orthonormal basis. -/
def basisGate (B : OrthonormalBasis (Fin 4) ℂ (Space 2)) : UnitaryOn 2 :=
  B.repr.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ addressEquiv)

theorem basisGate_apply (B : OrthonormalBasis (Fin 4) ℂ (Space 2)) (x : Space 2) (i : Fin 4) :
    basisGate B x (address i) = B.repr x i := by sorry

def compileTwo (B : OrthonormalBasis (Fin 4) ℂ (Space 2))
    (r : Fin 4 → ℂ) (hr : ∀ i, ‖r i‖ = 1) (flag : Bool) : Circuit 3 :=
  pairGate (flat 2 1) (basisGate B) ++ diagonalCircuit r hr flag ++
    pairGate (flat 2 1) (basisGate B).symm

theorem compileTwo_length (B : OrthonormalBasis (Fin 4) ℂ (Space 2))
    (r : Fin 4 → ℂ) (hr : ∀ i, ‖r i‖ = 1) (flag : Bool) :
    (compileTwo B r hr flag).length = 22 := by sorry

theorem compileTwo_action (B : OrthonormalBasis (Fin 4) ℂ (Space 2))
    (r : Fin 4 → ℂ) (hr : ∀ i, ‖r i‖ = 1) (flag : Bool) (ψ : Space 3) (v : Bits 1) :
    split (flat 2 1) (run (compileTwo B r hr flag) ψ) v =
      B.repr.symm (WithLp.toLp 2 (fun i => Primitives.phaseCircuit r (decide (v 0 = flag))
        i (B.repr (split (flat 2 1) ψ v) i))) := by sorry

/-- A.3 for an arbitrary two-qubit unitary, including its overall phase. -/
theorem controlled_two (U : UnitaryOn 2) (flag : Bool) :
    ∃ c : Circuit 3, c.length = 22 ∧
      ∀ (ψ : Space 3) (v : Bits 1),
        split (flat 2 1) (run c ψ) v =
          if v 0 = flag then U (split (flat 2 1) ψ v) else split (flat 2 1) ψ v := by sorry

theorem controlled_local (U : UnitaryOn k) (hk : k = 1 ∨ k = 2) (flag : Bool) :
    ∃ c : Circuit (k+1), c.length ≤ 22 ∧
      ∀ (ψ : Space (k+1)) (v : Bits 1),
        split (flat k 1) (run c ψ) v =
          if v 0 = flag then U (split (flat k 1) ψ v) else split (flat k 1) ψ v := by sorry

/-- Append a control on one designated spectator wire. -/
theorem controlled_at (e : Layout n k a) (s : Layout a 1 b)
    (U : UnitaryOn k) (hk : k = 1 ∨ k = 2) (flag : Bool) :
    ∃ c : Circuit n, c.length ≤ 22 ∧
      ∀ (ψ : Space n) (t : Bits a),
        split e (run c ψ) t =
          if t (s (.inl 0)) = flag then U (split e ψ t) else split e ψ t := by sorry

def last (a : ℕ) : Layout (a+1) 1 a := (Equiv.sumComm _ _).trans (flat a 1)

/-- Lemma A.3 as a native Model.Gate program transformation. -/
theorem controlled_gate (g : Gate n) (flag : Bool) :
    ∃ c : Circuit (n+1), c.length ≤ 22 ∧
      ∀ (ψ : Space (n+1)) (v : Bits 1),
        split (flat n 1) (run c ψ) v =
          if v 0 = flag then g.act (split (flat n 1) ψ v) else split (flat n 1) ψ v := by sorry

/-- The same control bit can be shared across an entire gate list. -/
theorem controlled_circuit (c : Circuit n) (flag : Bool) :
    ∃ d : Circuit (n+1), d.length ≤ 22*c.length ∧
      ∀ (ψ : Space (n+1)) (v : Bits 1),
        split (flat n 1) (run d ψ) v =
          if v 0 = flag then run c (split (flat n 1) ψ v) else split (flat n 1) ψ v := by sorry

/-- Choose the i-th angle bit by a fixed wiring permutation. -/
def bitLayout {p : ℕ} (i : Fin p) : Layout p 1 (p-1) :=
  let h : 1 + (p-1) = p := by have := i.isLt; omega
  let f := (flat 1 (p-1)).trans (finCongr h)
  f.trans (Equiv.swap (f (.inl 0)) i)

theorem bitLayout_index {p : ℕ} (i : Fin p) : bitLayout i (.inl 0) = i := by sorry

/-- A single two-qubit unitary, acting on the data wire and angle wire i. -/
def digitGate {p : ℕ} (e : Layout n 1 p) (i : Fin p) (V : UnitaryOn 1) : Circuit n :=
  pairGate (promote e (bitLayout i)) (multiplex (flat 1 1)
    (fun t => if t 0 then V else LinearIsometryEquiv.refl ℂ (Space 1)))

theorem digitGate_run {p : ℕ} (e : Layout n 1 p) (i : Fin p) (V : UnitaryOn 1)
    (ψ : Space n) (t : Bits p) :
    split e (run (digitGate e i V) ψ) t =
      if t i then V (split e ψ t) else split e ψ t := by sorry

/-- The i-th bit contributes weight w i. Negative weights, e.g. a sign bit
in two's-complement notation, cost the same as positive weights. -/
def angle {p : ℕ} (w : Fin p → ℝ) (t : Bits p) (is : List (Fin p)) : ℝ :=
  (is.map (fun i => if t i then w i else 0)).sum

def compileAngle {p : ℕ} (e : Layout n 1 p) (R : ℝ → UnitaryOn 1)
    (w : Fin p → ℝ) (is : List (Fin p)) : Circuit n :=
  is.flatMap (fun i => digitGate e i (R (w i)))

theorem compileAngle_length {p : ℕ} (e : Layout n 1 p) (R : ℝ → UnitaryOn 1)
    (w : Fin p → ℝ) (is : List (Fin p)) :
    (compileAngle e R w is).length = is.length := by sorry

theorem compileAngle_run {p : ℕ} (e : Layout n 1 p) (R : ℝ → UnitaryOn 1)
    (h₀ : ∀ x, R 0 x = x) (hadd : ∀ s t x, R (s+t) x = R s (R t x))
    (w : Fin p → ℝ) (is : List (Fin p)) (ψ : Space n) (t : Bits p) :
    split e (run (compileAngle e R w is) ψ) t =
      R (angle w t is) (split e ψ t) := by sorry

/-- A.3 for an angle register, with exactly one fixed-angle controlled
rotation per bit, also on entangled input. -/
theorem angle_register {p : ℕ} (e : Layout n 1 p) (R : ℝ → UnitaryOn 1)
    (h₀ : ∀ x, R 0 x = x) (hadd : ∀ s t x, R (s+t) x = R s (R t x))
    (w : Fin p → ℝ) :
    ∃ c : Circuit n, c.length = p ∧
      ∀ (ψ : Space n) (t : Bits p), split e (run c ψ) t =
        R (∑ i, if t i then w i else 0) (split e ψ t) := by sorry

/-- A diagonal one-parameter group with real frequencies. -/
def wave (f : Bits 1 → ℝ) (θ : ℝ) : UnitaryOn 1 :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun x : Bits 1 =>
    scalar (Complex.exp (((f x * θ : ℝ) : ℂ) * Complex.I)) (by
      rw [Complex.norm_exp]
      simp))

theorem wave_apply (f : Bits 1 → ℝ) (θ : ℝ) (ψ : Space 1) (x : Bits 1) :
    wave f θ ψ x = Complex.exp (((f x * θ : ℝ) : ℂ) * Complex.I) * ψ x := by sorry

theorem wave_zero (f : Bits 1 → ℝ) (ψ : Space 1) : wave f 0 ψ = ψ := by sorry

theorem wave_add (f : Bits 1 → ℝ) (s t : ℝ) (ψ : Space 1) :
    wave f (s+t) ψ = wave f s (wave f t ψ) := by sorry

/-- The eigenbasis can be chosen freely. Frequencies ±1/2 specify a spin
rotation, and (0,1) specifies the phase gate with its scalar phase intact. -/
def rotation (B : UnitaryOn 1) (f : Bits 1 → ℝ) (θ : ℝ) : UnitaryOn 1 :=
  B.trans ((wave f θ).trans B.symm)

theorem rotation_zero (B : UnitaryOn 1) (f : Bits 1 → ℝ) (ψ : Space 1) :
    rotation B f 0 ψ = ψ := by sorry

theorem rotation_add (B : UnitaryOn 1) (f : Bits 1 → ℝ) (s t : ℝ) (ψ : Space 1) :
    rotation B f (s+t) ψ = rotation B f s (rotation B f t ψ) := by sorry

theorem fixed_angle_circuit {p : ℕ} (e : Layout n 1 p)
    (B : UnitaryOn 1) (f : Bits 1 → ℝ) (w : Fin p → ℝ) :
    ∃ c : Circuit n, c.length = p ∧ run c =
      multiplex e (fun t => rotation B f (∑ i, if t i then w i else 0)) := by sorry

/-- The physical operator equality includes every relative and global phase.
One may choose the zero or the one control. -/
theorem controlled_exact (g : Gate n) (flag : Bool) :
    ∃ c : Circuit (n+1), c.length ≤ 22 ∧ run c =
      multiplex (flat n 1) (fun t =>
        if t 0 = flag then g.act else LinearIsometryEquiv.refl ℂ (Space n)) := by sorry

end FourierSchur.Control

end
end

-- Flag Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Embedding arbitrary local unitaries into special unitaries

For the initialized ancilla of A.6 the data undergo the prescribed
unitary, including its phase. On the other branch the adjoint exactly
cancels its contribution to the determinant.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FlagPhase
open Model Library

variable {n : ℕ}

def flipIndex : Bits 1 ≃ Bits 1 where
  toFun b i := !(b i)
  invFun b i := !(b i)
  left_inv b := by funext i; simp
  right_inv b := by funext i; simp

abbrev layout (n : ℕ) : Layout (n + 1) n 1 := finSumFinEquiv

def flip (n : ℕ) : UnitaryOn (n + 1) :=
  (split (layout n)).trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ (Space n) flipIndex).trans (split (layout n)).symm)

theorem flip_apply (x : Space (n + 1)) (r : Bits 1) :
    split (layout n) (flip n x) r = split (layout n) x (flipIndex r) := by sorry

theorem flip_twice (x : Space (n + 1)) : flip n (flip n x) = x := by sorry

theorem flip_symm (n : ℕ) : (flip n).symm = flip n := by sorry

def zeroBranch (U : UnitaryOn n) : UnitaryOn (n + 1) :=
  multiplex (layout n) (fun r => if r 0 then .refl ℂ _ else U)

theorem zeroBranch_apply (U : UnitaryOn n) (x : Space (n + 1)) (r : Bits 1) :
    split (layout n) (zeroBranch U x) r =
      if r 0 then split (layout n) x r else U (split (layout n) x r) := by sorry

theorem zeroBranch_symm (U : UnitaryOn n) : zeroBranch U.symm = (zeroBranch U).symm := by sorry

def flagged (U : UnitaryOn n) : UnitaryOn (n + 1) :=
  ((flip n).symm.trans ((zeroBranch U.symm).trans (flip n))).trans (zeroBranch U)

theorem flagged_blocks (U : UnitaryOn n) (x : Space (n + 1)) (r : Bits 1) :
    split (layout n) (flagged U x) r =
      if r 0 then U.symm (split (layout n) x r) else U (split (layout n) x r) := by sorry

theorem commutator_det (V F : UnitaryOn n) :
    LinearMap.det ((F.symm.trans (V.symm.trans F)).trans V).toLinearEquiv.toLinearMap = 1 := by sorry

theorem flagged_det (U : UnitaryOn n) :
    LinearMap.det (flagged U).toLinearEquiv.toLinearMap = 1 := by sorry

theorem flagged_clean (U : UnitaryOn n) (x : Space n) :
    flagged U (clean n 1 x) = clean n 1 (U x) := by sorry

/-- Qualitative synthesis in any universal library, with one ancilla
and operator error including its return to zero. -/
theorem local_synthesis {G : Alphabet} (hG : Universal G) (hn : n = 1 ∨ n = 2)
    (U : UnitaryOn n) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Circuit (n+1), Allowed G C ∧
      Implements C (clean n 1) ((clean n 1).comp U.toLinearIsometry) ε := by sorry

end FourierSchur.FlagPhase

end
end

-- Special Gates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.6. A local determinant is repeated once for every assignment
of the inactive wires, for any placement of the active wires. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SpecialGates
open Model

theorem det_extend {n k a : ℕ} (e : Layout n k a) (U : UnitaryOn k) :
    LinearMap.det (extend e U).toLinearEquiv.toLinearMap =
      (LinearMap.det U.toLinearEquiv.toLinearMap) ^ (2 ^ a : ℕ) := by sorry

theorem run_special {n : ℕ} {G : Library.Alphabet}
    (hs : ∀ k, ∀ U ∈ G k, LinearMap.det U.toLinearEquiv.toLinearMap = 1)
    {C : Circuit n} (h : Library.Allowed G C) :
    LinearMap.det (run C).toLinearEquiv.toLinearMap = 1 := by sorry

end FourierSchur.SpecialGates

end
end

-- Twisted Library
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Rephasing preserves finite gate alphabets, adjoints, and physical universality. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistedLibrary
open Model PhaseTwist Library
open scoped Classical
variable {n : ℕ}

def changeBasis (z : Circle) (G : Alphabet) : Alphabet :=
  fun k => (G k).image (twist z)

theorem allowed_change (z : Circle) {G : Alphabet} {C : Circuit n} (h : Allowed G C) :
    Allowed (changeBasis z G) (C.map (onGate z)) := by sorry

theorem change_inv (z : Circle) (G : Alphabet) :
    changeBasis z⁻¹ (changeBasis z G) = G := by sorry

theorem closed_change (z : Circle) {G : Alphabet} (h : Closed G) :
    Closed (changeBasis z G) := by sorry

theorem universal_change (z : Circle) {G : Alphabet} (h : Universal G) :
    Universal (changeBasis z G) := by sorry

theorem untwist_circuit (z : Circle) (C : Circuit n) :
    (C.map (onGate z⁻¹)).map (onGate z) = C := by sorry

abbrev Symbol (G : Alphabet) (n : ℕ) :=
  Σ k : ℕ, Σ a : ℕ, Layout n k a × ↥(G k) × PLift (k = 1 ∨ k = 2)

def unpack (G : Alphabet) (s : Symbol G n) : Gate n :=
  ⟨s.1, s.2.2.2.2.down, s.2.1, s.2.2.1, s.2.2.2.1.val⟩

theorem words_countable (G : Alphabet) (n : ℕ) :
    {C : Circuit n | Allowed G C}.Countable := by sorry

end FourierSchur.TwistedLibrary

end
end

-- Flip
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A one-gate X circuit and exact binary descriptions at all precisions -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Flip
open FourierSchur.Model FourierSchur.Model.Generation FourierSchur.Toffoli
open Computability

def bitFlip : UnitaryOn 1 := perm (flipPerm 0)

def gate : Gate 1 where
  active := 1
  arity := Or.inl rfl
  inactive := 0
  wires := Equiv.sumEmpty (Fin 1) (Fin 0)
  U := bitFlip

def circuit : Circuit 1 := [gate]

theorem circuit_length : circuit.length = 1 := by sorry

theorem run_circuit : run circuit = bitFlip := by sorry

theorem flip_basis (x : Bits 1) :
    bitFlip (basis x) = basis (fun i => !x i) := by sorry

theorem flip_zero : bitFlip (basis (fun _ => false)) = basis (fun _ => true) := by sorry

theorem flip_one : bitFlip (basis (fun _ => true)) = basis (fun _ => false) := by sorry

theorem flip_entry (i j : Bits 1) : entry 1 bitFlip i j = if i = j then 0 else 1 := by sorry

/-- Real numerators are zero or 2^p and all imaginary numerators vanish. -/
def numerators (p : ℕ) : Numerators 1 :=
  fun i j => (if i = j then 0 else (2:ℤ)^p, 0)

theorem exact_description (p : ℕ) (i j : Bits 1) :
    ((numerators p i j).1 : ℂ) + ((numerators p i j).2 : ℂ)*Complex.I =
      entry 1 bitFlip i j * 2^p := by sorry

theorem accurate (p : ℕ) : Accurate bitFlip (numerators p) p := by sorry

def description (p : ℕ) : Tape := Generation.record gate (numerators p)

theorem describes (p : ℕ) : Describes p gate (description p) := by sorry

theorem circuit_description (p : ℕ) :
    List.Forall₂ (Describes p) circuit [description p] := by sorry

end FourierSchur.Flip

end
end

-- Record Unique
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Uniqueness of the physical operator specified by a generator

A tape contains no record count or record lengths. Each integer is
self-delimiting. After reading a gate's arity, the number and order
of addresses and dyadic numerators are fixed. At one precision the
entries are not unique. At all precisions the operator is unique.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RecordUnique
open Computability FourierSchur.Model FourierSchur.Model.Generation

variable {n k a b : ℕ}

/-- Prefix decoding of a comma-terminated bit string, including zero's empty string. -/
theorem bits_prefix (x y : List Bool) (s t : Tape)
    (h : x.map Γ'.bit ++ Γ'.comma :: s = y.map Γ'.bit ++ Γ'.comma :: t) :
    x = y ∧ s = t := by sorry

def PrefixUnique {V : Type} (code : V → Tape) : Prop :=
  ∀ x y s t, code x ++ s = code y ++ t → x = y ∧ s = t

theorem unsigned_prefix : PrefixUnique unsigned := by sorry

theorem signed_prefix : PrefixUnique signed := by sorry

def pairCode (z : ℤ × ℤ) : Tape := signed z.1 ++ signed z.2

theorem pair_prefix : PrefixUnique pairCode := by sorry

/-- Reading fields at a known list of positions recovers both the values
at all positions and the whole unconsumed suffix. -/
theorem flat_prefix {X V : Type} {code : V → Tape} (hc : PrefixUnique code)
    (l : List X) (f g : X → V) (s t : Tape)
    (h : l.flatMap (fun i => code (f i)) ++ s = l.flatMap (fun i => code (g i)) ++ t) :
    (∀ i ∈ l, f i = g i) ∧ s = t := by sorry

def arrayCode {X V : Type} (l : List X) (code : V → Tape) (f : X → V) : Tape :=
  l.flatMap (fun i => code (f i))

theorem array_prefix {X V : Type} {code : V → Tape} (hc : PrefixUnique code)
    {l : List X} (hl : ∀ i, i ∈ l) : PrefixUnique (arrayCode l code) := by sorry

theorem matrix_prefix (k : ℕ) :
    PrefixUnique (arrayCode (bitOrder k) (arrayCode (bitOrder k) pairCode)) := by sorry

def addresses (e : Layout n k a) : Fin k → ℕ := fun i => (e (.inl i)).val

theorem record_start (g : Gate n) (A : Numerators g.active) (s : Tape) :
    record g A ++ s = Γ'.bra :: (unsigned g.active ++
      (arrayCode (List.finRange g.active) unsigned (addresses g.wires) ++
       (arrayCode (bitOrder g.active) (arrayCode (bitOrder g.active) pairCode) A ++
        Γ'.ket :: s))) := by sorry

theorem record_arity (g h : Gate n) (A : Numerators g.active) (B : Numerators h.active)
    (s t : Tape) (he : record g A ++ s = record h B ++ t) : g.active = h.active := by sorry

theorem record_fields {hk hk' : k = 1 ∨ k = 2}
    {e : Layout n k a} {f : Layout n k b} {U V : UnitaryOn k}
    {A B : Numerators k} {s t : Tape}
    (he : record (⟨k,hk,a,e,U⟩ : Gate n) A ++ s =
      record (⟨k,hk',b,f,V⟩ : Gate n) B ++ t) :
    (∀ i, e (.inl i) = f (.inl i)) ∧ A = B ∧ s = t := by sorry

theorem record_suffix (g h : Gate n) (A : Numerators g.active) (B : Numerators h.active)
    (s t : Tape) (he : record g A ++ s = record h B ++ t) : s = t := by sorry

/-- Two real numbers with a common rounded numerator at every
precision coincide, even if rounding ties are resolved differently. -/
theorem accurate_unique (x y : ℝ)
    (h : ∀ p : ℕ, ∃ z, AccurateReal x z p ∧ AccurateReal y z p) : x = y := by sorry

theorem unitary_unique (U V : UnitaryOn k)
    (h : ∀ p : ℕ, ∃ A, Accurate U A p ∧ Accurate V A p) : U = V := by sorry

/-- The inactive wire order is deliberately absent from a record. Equality
of gate actions needs no statement about those unencoded data. -/
theorem gate_unique (g h : Gate n)
    (he : ∀ p : ℕ, ∃ (A : Numerators g.active) (B : Numerators h.active) (s t : Tape),
      Accurate g.U A p ∧ Accurate h.U B p ∧ record g A ++ s = record h B ++ t) :
    g.act = h.act := by sorry

theorem split_description (p : ℕ) (g h : Gate n) (c d : Circuit n) (ts us : List Tape)
    (hc : List.Forall₂ (Describes p) (g :: c) ts)
    (hd : List.Forall₂ (Describes p) (h :: d) us) (he : ts.flatten = us.flatten) :
    ∃ (A : Numerators g.active) (B : Numerators h.active) (vs ws : List Tape),
      Accurate g.U A p ∧ Accurate h.U B p ∧
      List.Forall₂ (Describes p) c vs ∧ List.Forall₂ (Describes p) d ws ∧
      record g A ++ vs.flatten = record h B ++ ws.flatten := by sorry

theorem nonempty_tape (p : ℕ) (g : Gate n) (c : Circuit n) (ts : List Tape)
    (hc : List.Forall₂ (Describes p) (g :: c) ts) : ts.flatten ≠ [] := by sorry

/-- Uniqueness for the actual flattened output tape, with no external
information about the gate count or the boundaries of individual records. -/
theorem run_eq (c d : Circuit n)
    (h : ∀ p : ℕ, ∃ ts us : List Tape,
      List.Forall₂ (Describes p) c ts ∧ List.Forall₂ (Describes p) d us ∧
        ts.flatten = us.flatten) : run c = run d := by sorry

end FourierSchur.RecordUnique

end
end

-- Commutator
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.6. A single commutator for each determinant-one unitary

In a spectral coordinate system the factors are a cyclic shift and a
diagonal operator with the running products of the eigenvalues. The last
coordinate uses the determinant hypothesis to close the cycle. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Commutator
open Model

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {m : ℕ}

theorem diagonal_det (U : E ≃ₗᵢ[ℂ] E) (b : OrthonormalBasis (Fin m) ℂ E)
    (z : Fin m → ℂ) (hb : ∀ x i, b.repr (U x) i = z i * b.repr x i) :
    LinearMap.det U.toLinearEquiv.toLinearMap = ∏ i, z i := by sorry

def running (z : Fin m → ℂ) (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, if h : j < m then z ⟨j,h⟩ else 1

theorem running_norm (z : Fin m → ℂ) (hz : ∀ i, ‖z i‖ = 1) (k : ℕ) :
    ‖running z k‖ = 1 := by sorry

theorem running_succ (z : Fin m → ℂ) (i : Fin m) :
    running z (i.val+1) = z i * running z i.val := by sorry

theorem running_rotate (z : Fin m → ℂ) (hdet : ∏ i, z i = 1) (i : Fin m) :
    running z (finRotate m i).val = z i * running z i.val := by sorry

theorem spectral_commutator (U : E ≃ₗᵢ[ℂ] E) (b : OrthonormalBasis (Fin m) ℂ E)
    (z : Fin m → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (hb : ∀ x i, b.repr (U x) i = z i * b.repr x i) (hdet : ∏ i, z i = 1) :
    ∃ A B : E ≃ₗᵢ[ℂ] E, ∀ x : E, U x = A (B (A.symm (B.symm x))) := by sorry

/-- The factors are unitaries on the original number of wires. -/
theorem exists_commutator {n : ℕ} (U : Model.UnitaryOn n)
    (hU : LinearMap.det U.toLinearEquiv.toLinearMap = 1) :
    ∃ A B : Model.UnitaryOn n, ∀ x : Model.Space n, U x = A (B (A.symm (B.symm x))) := by sorry

end FourierSchur.Commutator

end
end

-- Exact Three
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Three-qubit exact synthesis for Appendix A.6

Use controlled two-qubit gates to concentrate a vector on the all-zero
coordinate. To correct a column x to a target column y of the same norm,
concentrate x − y. A single selective phase then aligns those columns.
Conjugating the phase back fixes every already correct column.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.ExactThree
open FourierSchur.Model FourierSchur.Control

def zeroBits (n : ℕ) : Bits n := fun _ => false

def ket {n : ℕ} (i : Bits n) : Space n := EuclideanSpace.single i 1

theorem ket_norm {n : ℕ} (i : Bits n) : ‖ket i‖ = 1 := by sorry

theorem ket_inner {n : ℕ} (i : Bits n) (ψ : Space n) :
    inner ℂ (ket i) ψ = ψ i := by sorry

theorem vector_unitary {n : ℕ} (x : Space n) :
    ∃ U : UnitaryOn n, ∀ i, i ≠ zeroBits n → U x i = 0 := by sorry

def data : Layout 3 2 1 := flat 2 1
def flag : Layout 3 1 2 := last 2

def label (b : Bool) : Bits 1 := fun _ => b

theorem label_iff {v : Bits 1} {b : Bool} : v = label b ↔ v 0 = b := by sorry

theorem parallel_pair (U : Bits 1 → UnitaryOn 2) :
    ∃ c : Circuit 3, c.length = 44 ∧
      ∀ (ψ : Space 3) (v : Bits 1), split data (run c ψ) v = U v (split data ψ v) := by sorry

theorem pack_swap (u : Bits 2) (v : Bits 1) :
    pack flag u v = pack data v u := by sorry

theorem split_swap (ψ : Space 3) (u : Bits 2) (v : Bits 1) :
    split flag ψ u v = split data ψ v u := by sorry

theorem pack_zero : pack flag (zeroBits 2) (zeroBits 1) = zeroBits 3 := by sorry

theorem concentrate (ψ : Space 3) :
    ∃ c : Circuit 3, c.length = 45 ∧
      ∀ i, i ≠ zeroBits 3 → run c ψ i = 0 := by sorry

theorem packed_zero (v : Bits 1) (u : Bits 2) :
    pack data v u = zeroBits 3 ↔ v 0 = false ∧ u 1 = false ∧ u 0 = false := by sorry

theorem single_phase (r : ℂ) (hr : ‖r‖ = 1) :
    ∃ c : Circuit 3, c.length = 22 ∧
      ∀ (ψ : Space 3) (i : Bits 3),
        run c ψ i = if i = zeroBits 3 then r * ψ i else ψ i := by sorry

theorem equal_coordinate_norm (x y : Space 3) (i : Bits 3)
    (he : ‖x‖ = ‖y‖) (h : ∀ j, j ≠ i → x j = y j) : ‖x i‖ = ‖y i‖ := by sorry

theorem phase_factor {x y : ℂ} (he : ‖x‖ = ‖y‖) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ r * x = y := by sorry

theorem agree_orthogonal (x y z : Space 3) (i : Bits 3) (hne : x ≠ y)
    (h : ∀ j, j ≠ i → x j = y j) (hz : inner ℂ x z = inner ℂ y z) : z i = 0 := by sorry

/-- The corrective unitary sends x to y and is the identity on (x−y)ᗮ. -/
theorem align (x y : Space 3) (he : ‖x‖ = ‖y‖) :
    ∃ c : Circuit 3, c.length ≤ 112 ∧ run c x = y ∧
      ∀ z : Space 3, inner ℂ x z = inner ℂ y z → run c z = z := by sorry

theorem align_columns (U : UnitaryOn 3) (s : Finset (Bits 3)) :
    ∃ c : Circuit 3, c.length ≤ 112*s.card ∧
      ∀ i ∈ s, run c (U (ket i)) = ket i := by sorry

/-- Every three-qubit unitary has an exact ancilla-free decomposition. -/
theorem exact_three (U : UnitaryOn 3) :
    ∃ c : Circuit 3, c.length ≤ 896 ∧ run c = U := by sorry

abbrev UnitaryMatrix (n : ℕ) := unitary (Matrix (Bits n) (Bits n) ℂ)

def ofMatrix {n : ℕ} (U : UnitaryMatrix n) : UnitaryOn n :=
  let f := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n)
  let V : unitary (Space n →L[ℂ] Space n) := ⟨f U.val, Unitary.map_mem f U.property⟩
  Unitary.linearIsometryEquiv V

theorem matrix_three (U : UnitaryMatrix 3) :
    ∃ c : Circuit 3, c.length ≤ 896 ∧
      ∀ ψ : Space 3, run c ψ = Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits 3) U.val ψ := by sorry

end FourierSchur.ExactThree

end
end

-- Library Synthesis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Qualitative finite library synthesis with a single reusable flag

The existence of a precision-dependent gate bound follows by finite
covering. No effective modulus of density is required or inferred.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.LibrarySynthesis
open Model Library FlagPhase Control DenseLibrary
open scoped Matrix.Norms.L2Operator

variable {n k a : ℕ}

def Budget (G : Alphabet) (n : ℕ) (δ : ℝ) (b : ℕ) : Prop :=
  ∀ U : UnitaryOn n, LinearMap.det U.toLinearEquiv.toLinearMap = 1 →
    ∃ C : Circuit n, Allowed G C ∧ C.length ≤ b ∧
      ∀ x : Space n, ‖x‖ = 1 → ‖run C x - U x‖ ≤ δ

theorem budget_mono {G : Alphabet} {δ : ℝ} {b b' : ℕ} (h : Budget G n δ b)
    (hb : b ≤ b') : Budget G n δ b' := by sorry

/-- At each fixed positive error a single finite bound works for every
special unitary of the given size. -/
theorem finite_budget {G : Alphabet} (hG : Universal G) (hn : 1 ≤ n) (hn' : n ≤ 3)
    (δ : ℝ) (hδ : 0 < δ) : ∃ b, Budget G n δ b := by sorry

theorem common_budget {G : Alphabet} (hG : Universal G) (δ : ℝ) (hδ : 0 < δ) :
    ∃ b, ∀ k, k = 1 ∨ k = 2 → Budget G (k+1) δ b := by sorry

/-- Take the last wire as the flag, after the unselected data wires. -/
def lastFlag (a : ℕ) : Layout (a+1) 1 a :=
  (Equiv.sumComm _ _).trans (flat a 1)

theorem pack_last (u : Bits a) (v : Bits 1) :
    pack (lastFlag a) u v = pack (flat a 1) v u := by sorry

def withFlag (e : Layout n k a) : Layout (n+1) (k+1) a :=
  promote (nest (flat n 1) e) (lastFlag a)

theorem split_withFlag (e : Layout n k a) (x : Space (n+1)) (u : Bits a) (v : Bits 1) :
    split (flat k 1) (split (withFlag e) x u) v =
      split e (split (flat n 1) x v) u := by sorry

theorem split_clean (e : Layout n k a) (x : Space n) (u : Bits a) :
    split (withFlag e) (clean n 1 x) u = clean k 1 (split e x u) := by sorry

theorem extend_flagged (e : Layout n k a) (U : UnitaryOn k) (x : Space n) :
    extend (withFlag e) (flagged U) (clean n 1 x) = clean n 1 (extend e U x) := by sorry

theorem allowed_place {G : Alphabet} (e : Layout n k a) {c : Circuit k} (h : Allowed G c) :
    Allowed G (place e c) := by sorry

/-- A single synthesis step uses the selected physical wires plus
the last flag, on an arbitrary superposition of spectator states. -/
theorem lift_local {G : Alphabet} {δ : ℝ} {b : ℕ}
    (h : Budget G (k+1) δ b) (e : Layout n k a) (U : UnitaryOn k) :
    ∃ c : Circuit (n+1), Allowed G c ∧ c.length ≤ b ∧
      Implements c (clean n 1) ((clean n 1).comp (extend e U).toLinearIsometry) δ := by sorry

/-- Resource reduction with the same flag used in all T steps.
An upper bound on the required word length in dimensions 4 and 8
gives that multiplicative overhead for every physical circuit. -/
theorem from_budget {G : Alphabet} {δ : ℝ} {b : ℕ}
    (h : ∀ k, k = 1 ∨ k = 2 → Budget G (k+1) δ b) (c : Circuit n) :
    ∃ t : Circuit (n+1), Allowed G t ∧ t.length ≤ c.length * b ∧
      Implements t (clean n 1) ((clean n 1).comp (run c).toLinearIsometry) (c.length * δ) := by sorry

theorem qualitative_bound {G : Alphabet} (hG : Universal G) (δ : ℝ) (hδ : 0 < δ) :
    ∃ b : ℕ, ∀ (m : ℕ) (c : Circuit m),
      ∃ t : Circuit (m+1), Allowed G t ∧ t.length ≤ c.length * b ∧
        Implements t (clean m 1) ((clean m 1).comp (run c).toLinearIsometry) (c.length * δ) := by sorry

theorem qualitative_target {G : Alphabet} (hG : Universal G) (T : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℕ, ∀ (m : ℕ) (c : Circuit m), c.length ≤ T →
      ∃ t : Circuit (m+1), Allowed G t ∧ t.length ≤ c.length * b ∧
        Implements t (clean m 1) ((clean m 1).comp (run c).toLinearIsometry) ε := by sorry

end FourierSchur.LibrarySynthesis

end
end

-- Amplitude
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The zero-to-one entry with the entire workspace discharged. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Amplitude
open Model PhaseTwist Toffoli
variable {n a : ℕ}

theorem phase_zero (z : Circle) (n : ℕ) : phase z (fun _ : Fin n => false) = 1 := by sorry

theorem phase_one (z : Circle) : phase z (fun _ : Fin 1 => true) = (z : ℂ) := by sorry

def input (a : ℕ) : Space (1+a) := clean 1 a (basis (fun _ => false))
def output (a : ℕ) : Space (1+a) := clean 1 a (basis (fun _ => true))

theorem diag_input (z : Circle) (a : ℕ) : diag z (1+a) (input a) = input a := by sorry

def sample (x : Space (1+a)) : ℂ :=
  split finSumFinEquiv x (fun _ => false) (fun _ => true)

def amp (U : UnitaryOn (1+a)) : ℂ := sample (U (input a))

theorem sample_output (a : ℕ) : sample (output a) = 1 := by sorry

theorem sample_bound (x : Space (1+a)) : ‖sample x‖ ≤ ‖x‖ := by sorry

theorem amp_change (z : Circle) (C : Circuit (1+a)) :
    amp (run (C.map (onGate z))) = (z : ℂ) * amp (run C) := by sorry

theorem amp_ne_zero (U : UnitaryOn (1+a)) (h : ‖U (input a) - output a‖ < 1) :
    amp U ≠ 0 := by sorry

def approximates (C : Circuit (1+a)) (δ : ℝ) : Prop :=
  Implements C (clean 1 a) ((clean 1 a).comp (run Flip.circuit).toLinearIsometry) δ

theorem necessary (C : Circuit (1+a)) {δ : ℝ} (hδ : δ < 1) (h : approximates C δ) :
    amp (run C) ≠ 0 := by sorry

end FourierSchur.Amplitude

end
end

-- Flip TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform generation of the exact X gate in the TM2 model

An input consists of any binary instance, a comma, and the requested precision p
in little-endian binary with a terminal comma. The program decrements a
fixed-length binary counter, retaining leading zeroes. Each successful
decrement emits a zero in each of two stacks. These become the two runs of
p zeroes in the signed binary numerators 2^p of the two nonzero entries.
Only fixed literal strings are built into the finite program. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.FlipTM
open FourierSchur.Model FourierSchur.Model.Generation FourierSchur.Flip
open Computability Turing StateTransition

def zeros (r : ℕ) : Tape := List.replicate r (.bit false)
def ones (r : ℕ) : Tape := List.replicate r (.bit true)

theorem zero_cons (n : ℕ) : zeros (n+1) = .bit false :: zeros n := by sorry

theorem one_cons (n : ℕ) : ones (n+1) = .bit true :: ones n := by sorry

theorem positive_bits (x : PosNum) : encodeNat (x:ℕ) = encodePosNum x := by sorry

theorem pow_bits (p : ℕ) :
    encodeNat (2^p) = List.replicate p false ++ [true] := by sorry

theorem signed_pow (p : ℕ) :
    signed ((2:ℤ)^p) = [.bit false] ++ zeros p ++ [.bit true,.comma] := by sorry

theorem order_pair : ∃ a b : Bits 1, a ≠ b ∧ bitOrder 1 = [a,b] := by sorry

def pre : Tape := unsigned 1 ++ [.bra] ++ unsigned 1 ++ unsigned 0 ++
  signed 0 ++ signed 0 ++ [.bit false]
def mid : Tape := [.bit true,.comma] ++ signed 0 ++ [.bit false]
def post : Tape := [.bit true,.comma] ++ signed 0 ++ signed 0 ++ signed 0 ++ [.ket]

theorem description_layout (p : ℕ) :
    unsigned 1 ++ description p = pre ++ zeros p ++ mid ++ zeros p ++ post := by sorry

/-- Natural value of a least-significant-first bit sequence, allowing padding. -/
def value : List Bool → ℕ
  | [] => 0
  | false :: xs => 2 * value xs
  | true :: xs => 2 * value xs + 1

theorem value_pos (x : PosNum) :
    value (encodePosNum x) = (x:ℕ) ∧ (encodePosNum x).length ≤ (x:ℕ) := by sorry

theorem value_nat (p : ℕ) :
    value (encodeNat p) = p ∧ (encodeNat p).length ≤ p := by sorry

theorem borrow (r : ℕ) (ys : List Bool) :
    value (List.replicate r false ++ true::ys) =
    value (List.replicate r true ++ false::ys) + 1 := by sorry

theorem scan_bits (xs : List Bool) :
    xs = List.replicate xs.length false ∨
      ∃ r ys, xs = List.replicate r false ++ true::ys := by sorry

inductive Bank | input | marks | out | copy
  deriving DecidableEq

inductive Phase | start | scan | restore | clear | join
  deriving DecidableEq

instance : Fintype Bank := ⟨{.input,.marks,.out,.copy}, by intro b; cases b <;> simp⟩
instance : Fintype Phase := ⟨{.start,.scan,.restore,.clear,.join}, by intro b; cases b <;> simp⟩

abbrev Alphabet (_ : Bank) := Γ'
abbrev Command := TM2.Stmt Alphabet Phase (Option Γ')
abbrev Config := TM2.Cfg Alphabet Phase (Option Γ')

def tapes4 (x y z t : Tape) : Bank → Tape
  | .input => x
  | .marks => y
  | .out => z
  | .copy => t

theorem stack_i (x y z t a : Tape) :
    Function.update (tapes4 x y z t) .input a = tapes4 a y z t := by sorry

theorem stack_m (x y z t a : Tape) :
    Function.update (tapes4 x y z t) .marks a = tapes4 x a z t := by sorry

theorem stack_o (x y z t a : Tape) :
    Function.update (tapes4 x y z t) .out a = tapes4 x y a t := by sorry

theorem stack_c (x y z t a : Tape) :
    Function.update (tapes4 x y z t) .copy a = tapes4 x y z a := by sorry

def literal : Tape → Command → Command
  | [], c => c
  | b::s, c => literal s (.push .out (fun _ => b) c)

theorem literal_step (s : Tape) (c : Command) (v : Option Γ') (x y z t : Tape) :
    TM2.stepAux (literal s c) v (tapes4 x y z t) =
    TM2.stepAux c v (tapes4 x y (s ++ z) t) := by sorry

def jump (p : Phase) : Command := .load (fun _ => none) (.goto (fun _ => p))
def push0 (b : Bank) (c : Command) : Command := .push b (fun _ => .bit false) c

def program : Phase → Command
  | .start => .pop .input (fun _ x => x)
      (.branch (fun x => decide (x = some .comma)) (literal post (jump .scan)) (jump .start))
  | .scan => .pop .input (fun _ x => x)
      (.branch (fun x => decide (x = some (.bit false))) (push0 .marks (jump .scan))
        (.branch (fun x => decide (x = some (.bit true)))
          (push0 .input (push0 .out (push0 .copy (jump .restore)))) (jump .clear)))
  | .restore => .pop .marks (fun _ x => x)
      (.branch Option.isSome (.push .input (fun _ => .bit true) (jump .restore)) (jump .scan))
  | .clear => .pop .marks (fun _ x => x)
      (.branch Option.isSome (jump .clear) (literal mid (jump .join)))
  | .join => .pop .copy (fun _ x => x)
      (.branch Option.isSome (push0 .out (jump .join))
        (literal pre (.load (fun _ => none) .halt)))

def machine : FinTM2 where
  K := Bank
  k₀ := .input
  k₁ := .out
  Γ := Alphabet
  Λ := Phase
  main := .start
  σ := Option Γ'
  initialState := none
  m := program

def aux : TM2ComputableAux Γ' Γ' where
  tm := machine
  inputAlphabet := Equiv.refl Γ'
  outputAlphabet := Equiv.refl Γ'

def state (p : Phase) (x : Tape) (r : ℕ) (z : Tape) (w : ℕ) : Config :=
  ⟨some p, none, tapes4 x (zeros r) z (zeros w)⟩
def finalState (z : Tape) : Config := ⟨none,none,tapes4 [] [] z []⟩

theorem init_eq (x : Tape) :
    (initList machine x : Config) = state .start x 0 [] 0 := by sorry

theorem halt_eq (x : Tape) :
    (haltList machine x : Config) = finalState x := by sorry

def Runs (b : ℕ) (x y : Config) : Prop :=
  Nonempty (EvalsToInTime (TM2.step program) x (some y) b)

theorem refl (x : Config) : Runs 0 x x := by sorry

theorem step {x y : Config} (h : TM2.step program x = some y) : Runs 1 x y := by sorry

theorem Runs.trans {x y z : Config} {b c : ℕ} (h : Runs b x y) (g : Runs c y z) :
    Runs (b+c) x z := by sorry

theorem Runs.mono {x y : Config} {b c : ℕ} (h : Runs b x y) (hbc : b ≤ c) :
    Runs c x y := by sorry

theorem start (x : Tape) :
    Runs 1 (state .start (.comma::x) 0 [] 0) (state .scan x 0 post 0) := by sorry

theorem scan_zero (x : Tape) (r w : ℕ) (z : Tape) :
    Runs 1 (state .scan (.bit false::x) r z w) (state .scan x (r+1) z w) := by sorry

theorem scan_one (x : Tape) (r w : ℕ) (z : Tape) :
    Runs 1 (state .scan (.bit true::x) r z w)
      (state .restore (.bit false::x) r (.bit false::z) (w+1)) := by sorry

theorem scan_done (r w : ℕ) (z : Tape) :
    Runs 1 (state .scan [.comma] r z w) (state .clear [] r z w) := by sorry

theorem restore_next (x : Tape) (r w : ℕ) (z : Tape) :
    Runs 1 (state .restore x (r+1) z w) (state .restore (.bit true::x) r z w) := by sorry

theorem restore_done (x : Tape) (w : ℕ) (z : Tape) :
    Runs 1 (state .restore x 0 z w) (state .scan x 0 z w) := by sorry

theorem clear_next (r w : ℕ) (z : Tape) :
    Runs 1 (state .clear [] (r+1) z w) (state .clear [] r z w) := by sorry

theorem clear_done (w : ℕ) (z : Tape) :
    Runs 1 (state .clear [] 0 z w) (state .join [] 0 (mid ++ z) w) := by sorry

theorem join_next (w : ℕ) (z : Tape) :
    Runs 1 (state .join [] 0 z (w+1)) (state .join [] 0 (.bit false::z) w) := by sorry

theorem join_done (z : Tape) :
    Runs 1 (state .join [] 0 z 0) (finalState (pre ++ z)) := by sorry

theorem scanning (r : ℕ) (x : Tape) (q w : ℕ) (z : Tape) :
    Runs r (state .scan (zeros r ++ x) q z w) (state .scan x (q+r) z w) := by sorry

theorem restoring (r : ℕ) (x : Tape) (w : ℕ) (z : Tape) :
    Runs (r+1) (state .restore x r z w) (state .scan (ones r ++ x) 0 z w) := by sorry

theorem clearing (r w : ℕ) (z : Tape) :
    Runs (r+1) (state .clear [] r z w) (state .join [] 0 (mid ++ z) w) := by sorry

theorem joining (w : ℕ) (z : Tape) :
    Runs (w+1) (state .join [] 0 z w) (finalState (pre ++ zeros w ++ z)) := by sorry

theorem skip_bit (b : Bool) (x : Tape) :
    Runs 1 (state .start (.bit b::x) 0 [] 0) (state .start x 0 [] 0) := by sorry

theorem reading (bs : List Bool) (x : Tape) :
    Runs (bs.length+1) (state .start (bs.map Γ'.bit ++ [.comma] ++ x) 0 [] 0)
      (state .scan x 0 post 0) := by sorry

def counter (xs : List Bool) : Tape := xs.map Γ'.bit ++ [.comma]

theorem decrement (r : ℕ) (ys : List Bool) (z : Tape) (w : ℕ) :
    Runs (2*r+2)
      (state .scan (counter (List.replicate r false ++ true::ys)) 0 z w)
      (state .scan (counter (List.replicate r true ++ false::ys)) 0 (.bit false::z) (w+1)) := by sorry

theorem value_zeros (n : ℕ) : value (List.replicate n false) = 0 := by sorry

/-- A successful borrow costs at most twice the number of digits plus two.
The final scan consumes all digits and their delimiter. -/
theorem count (p : ℕ) (xs : List Bool) (hp : value xs = p) (z : Tape) (w : ℕ) :
    Runs (p * (2*xs.length+2)+xs.length+1)
      (state .scan (counter xs) 0 z w)
      (state .clear [] xs.length (zeros p ++ z) (w+p)) := by sorry

def time : Polynomial ℕ := 2*Polynomial.X^2 + 6*Polynomial.X + 6

theorem evaluation (p : ℕ) (bs : List Bool) :
    Runs (time.eval (1+p+bs.length))
      (state .start (bs.map Γ'.bit ++ [.comma] ++ unsigned p) 0 [] 0)
      (finalState (unsigned 1 ++ description p)) := by sorry

theorem outputs (bs : List Bool) (p : ℕ) :
    Nonempty (TM2OutputsInTime machine (bs.map Γ'.bit ++ [.comma] ++ unsigned p)
      (some (unsigned 1 ++ description p)) (time.eval (1+p+bs.length))) := by sorry

/-- The same finite program works for any instance encoding. The input
parameters are discarded and the requested precision determines the tape. -/
theorem uniform_for {ι : Type} (params : Computability.Encoding ι Bool) :
    Generation.Uniform params (fun _ => 1) (fun _ => circuit) := by sorry

def unitParams : Computability.Encoding Unit Bool where
  encode _ := []
  decode _ := some ()
  decode_encode _ := rfl

theorem uniform : Generation.Uniform unitParams (fun _ => 1) (fun _ => circuit) := by sorry

theorem dagger_circuit : dagger circuit = circuit := by sorry

theorem uniform_inverse {ι : Type} (params : Computability.Encoding ι Bool) :
    Generation.Uniform params (fun _ => 1) (fun _ => dagger circuit) := by sorry

end FourierSchur.FlipTM

end
end

-- Coded
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Countably many physical unitaries have machine descriptions

A machine and a fixed request prefix force the complete tape for each
precision. The same physical unitary results from any compatible circuit.
This need not identify a unique gate list or a unique generator.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Computability FourierSchur.Model FourierSchur.Model.Generation
namespace FourierSchur.Coded

def coded (n : ℕ) : Set (UnitaryOn n) :=
  {U | ∃ R ∈ MachineCount.graphs, ∃ t : Tape, ∃ C : Circuit n, U = run C ∧
    ∀ p, ∃ ts : List Tape, List.Forall₂ (Describes p) C ts ∧
      R (t ++ unsigned p) (unsigned n ++ ts.flatten)}

def fiber (n : ℕ) (R : Tape → Tape → Prop) (t : Tape) : Set (UnitaryOn n) :=
  {U | ∃ C : Circuit n, U = run C ∧
    ∀ p, ∃ ts : List Tape, List.Forall₂ (Describes p) C ts ∧
      R (t ++ unsigned p) (unsigned n ++ ts.flatten)}

theorem unique (n : ℕ) {R : Tape → Tape → Prop} (hR : R ∈ MachineCount.graphs)
    (t : Tape) : (fiber n R t).Subsingleton := by sorry

theorem countable (n : ℕ) : (coded n).Countable := by sorry

theorem uniform_mem {ι : Type} {params : Computability.Encoding ι Bool}
    {width : ι → ℕ} {family : ∀ x, Circuit (width x)}
    (hu : Model.Generation.Uniform params width family) (x : ι) :
    run (family x) ∈ coded (width x) := by sorry

end FourierSchur.Coded

end
end

-- Dense Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Local density on physical circuits

A single finite local alphabet suffices simultaneously on all layouts, with
no ancillary qubits. The approximation is on the full complex unit sphere.
The order of composition agrees with the execution order of Model.run.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DensePhysical
open Model Library

variable {n k a : ℕ}

def compose (L : List (UnitaryOn k)) : UnitaryOn k :=
  L.foldr (fun g h => g.trans h) (.refl ℂ (Space k))

def placed (e : Layout n k a) (hk : k = 1 ∨ k = 2) (L : List (UnitaryOn k)) : Circuit n :=
  L.map (fun V => ⟨k, hk, a, e, V⟩)

/-- Placing every instruction on a fixed ordered set of wires implements the
entire local product on those wires, without touching the complement. -/
theorem run_placed (e : Layout n k a) (hk : k = 1 ∨ k = 2) (L : List (UnitaryOn k)) :
    run (placed e hk L) = extend e (compose L) := by sorry

theorem allowed_placed {G : Alphabet} (e : Layout n k a) (hk : k = 1 ∨ k = 2)
    (L : List (UnitaryOn k)) (hL : ∀ g ∈ L, g ∈ G k) : Allowed G (placed e hk L) := by sorry

def LocalDense (G : Alphabet) : Prop :=
  ∀ k : ℕ, k = 1 ∨ k = 2 → ∀ U : UnitaryOn k, ∀ ε : ℝ, 0 < ε →
    ∃ L : List (UnitaryOn k), (∀ g ∈ L, g ∈ G k) ∧
      ∀ x : Space k, ‖x‖ = 1 → ‖compose L x - U x‖ ≤ ε

theorem approximate_gate {G : Alphabet} (hG : LocalDense G) (g : Gate n)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Circuit n, Allowed G C ∧ ∀ x : Space n, ‖x‖ = 1 → ‖run C x - g.act x‖ ≤ ε := by sorry

theorem allowed_append {G : Alphabet} {C D : Circuit n} (hc : Allowed G C)
    (hd : Allowed G D) : Allowed G (C ++ D) := by sorry

/-- A dense local library approximates every finite circuit, with the
same number of wires and without any phase ambiguity. -/
theorem approximate_circuit {G : Alphabet} (hG : LocalDense G) (d : Circuit n)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Circuit n, Allowed G C ∧ ∀ x : Space n, ‖x‖ = 1 → ‖run C x - run d x‖ ≤ ε := by sorry

/-- The arity restriction is imposed on the library itself, beyond the
restriction already present in the physical gate model. -/
def restrict (s : Alphabet) : Alphabet :=
  fun k => if k = 1 ∨ k = 2 then s k else ∅

theorem restrict_closed {s : Alphabet} (hs : Closed s) : Closed (restrict s) := by sorry

theorem restrict_dense {s : Alphabet} (hs : LocalDense s) : LocalDense (restrict s) := by sorry

/-- For universality it remains to decompose only the three-qubit case. -/
theorem universal_of_three {G : Alphabet} (hG : LocalDense G)
    (h₃ : ∀ U : UnitaryOn 3, ∃ c : Circuit 3, run c = U) : Universal G := by sorry

/-- The finite local libraries are chosen once and do not depend on
the target, the register size or the requested error. -/
theorem exists_local :
    ∃ G : Alphabet, Closed G ∧ LocalDense G ∧ ∀ k, k ≠ 1 → k ≠ 2 → G k = ∅ := by sorry

/-- A single inverse-closed alphabet is dense in the circuit operators
on any number of wires, including their global phases. -/
theorem exists_circuit_library :
    ∃ G : Alphabet, Closed G ∧
      (∀ k, k ≠ 1 → k ≠ 2 → G k = ∅) ∧
      ∀ (m : ℕ) (d : Circuit m) (ε : ℝ), 0 < ε →
        ∃ C : Circuit m, Allowed G C ∧
          ∀ x : Space m, ‖x‖ = 1 → ‖run C x - run d x‖ ≤ ε := by sorry

/-- Stronger than the required special-unitary density. The witness is
supported only on one- and two-qubit gates. -/
theorem exists_full :
    ∃ G : Alphabet, Closed G ∧
      (∀ k, k ≠ 1 → k ≠ 2 → G k = ∅) ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ U : UnitaryOn m, ∀ ε : ℝ, 0 < ε →
        ∃ C : Circuit m, Allowed G C ∧
          ∀ x : Space m, ‖x‖ = 1 → ‖run C x - U x‖ ≤ ε := by sorry

/-- The hypotheses on an inverse-closed finite universal alphabet in A.6
have a witness in the physical model. -/
theorem exists_library : ∃ G : Alphabet, Closed G ∧ Universal G := by sorry

end FourierSchur.DensePhysical

end
end

-- Synthesis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Ancilla-free exact synthesis on any positive number of wires

The one-wire case is elementary. Split off the last wire, concentrate each
block conditioned on that wire, and concentrate the remaining two amplitudes.
A conjugated selective phase then sends a column to its target and fixes every
previously aligned column, as in the three-wire construction in ExactThree.
-/
set_option autoImplicit false
noncomputable section
open FourierSchur.Model FourierSchur.Control
open FourierSchur.ExactThree (zeroBits ket ket_inner vector_unitary label label_iff phase_factor)
namespace FourierSchur.Synthesis
variable {n : ℕ}

def budget (n : ℕ) : ℕ := 45 ^ (n - 1)

theorem budget_pos (n : ℕ) : 0 < budget n := by sorry

theorem budget_succ (hn : 0 < n) : budget (n+1) = budget n * 45 := by sorry

theorem pack_swap (u : Bits n) (v : Bits 1) :
    pack (last n) u v = pack (flat n 1) v u := by sorry

theorem split_swap (ψ : Space (n+1)) (u : Bits n) (v : Bits 1) :
    split (last n) ψ u v = split (flat n 1) ψ v u := by sorry

theorem pack_zero (n : ℕ) :
    pack (last n) (zeroBits n) (zeroBits 1) = zeroBits (n+1) := by sorry

theorem packed_zero (v : Bits 1) (u : Bits n) :
    pack (flat n 1) v u = zeroBits (n+1) ↔ v 0 = false ∧ u = zeroBits n := by sorry

theorem parallel (c : Bits 1 → Circuit n) (hc : ∀ i, (c i).length ≤ budget n) :
    ∃ d : Circuit (n+1), d.length ≤ 44 * budget n ∧
      ∀ (ψ : Space (n+1)) (v : Bits 1),
        split (flat n 1) (run d ψ) v = run (c v) (split (flat n 1) ψ v) := by sorry

theorem concentrate (hn : 0 < n) (ψ : Space n) :
    ∃ c : Circuit n, c.length ≤ budget n ∧
      ∀ i, i ≠ zeroBits n → run c ψ i = 0 := by sorry

theorem single_phase (hn : 0 < n) (r : ℂ) (hr : ‖r‖ = 1) :
    ∃ c : Circuit n, c.length ≤ budget n ∧
      ∀ (ψ : Space n) (i : Bits n),
        run c ψ i = if i = zeroBits n then r * ψ i else ψ i := by sorry

theorem equal_coordinate_norm (x y : Space n) (i : Bits n)
    (he : ‖x‖ = ‖y‖) (h : ∀ j, j ≠ i → x j = y j) : ‖x i‖ = ‖y i‖ := by sorry

theorem agree_orthogonal (x y z : Space n) (i : Bits n) (hne : x ≠ y)
    (h : ∀ j, j ≠ i → x j = y j) (hz : inner ℂ x z = inner ℂ y z) : z i = 0 := by sorry

/-- The corrective unitary sends x to y and is the identity on (x−y)ᗮ. -/
theorem align (hn : 0 < n) (x y : Space n) (he : ‖x‖ = ‖y‖) :
    ∃ c : Circuit n, c.length ≤ 45^n ∧ run c x = y ∧
      ∀ z : Space n, inner ℂ x z = inner ℂ y z → run c z = z := by sorry

theorem align_columns (hn : 0 < n) (U : UnitaryOn n) (s : Finset (Bits n)) :
    ∃ c : Circuit n, c.length ≤ 45^n*s.card ∧
      ∀ i ∈ s, run c (U (ket i)) = ket i := by sorry

/-- Every unitary on at least one qubit has an exact ancilla-free decomposition. -/
theorem exact_bound (hn : 0 < n) (U : UnitaryOn n) :
    ∃ c : Circuit n, c.length ≤ 90^n ∧ run c = U := by sorry

theorem arbitrary (hn : 0 < n) (U : UnitaryOn n) :
    ∃ c : Circuit n, c.length ≤ 256^n ∧ run c = U := by sorry

end FourierSchur.Synthesis

end
end

-- Obstruction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A computability obstruction to the literal arbitrary-library reading of A.6. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Obstruction
open Model PhaseTwist Library TwistedLibrary Amplitude
open scoped Classical

/-- Exclude all ratios that would permit a machine-described word of nonzero
amplitude, allowing any finite number of clean ancillas and any finite cost. -/
def exceptional (G : Alphabet) : Set ℂ :=
  ⋃ a : ℕ, (fun p : UnitaryOn (1+a) × Circuit (1+a) => amp p.1 / amp (run p.2)) ''
    (Coded.coded (1+a) ×ˢ {C : Circuit (1+a) | Allowed G C})

theorem exceptional_countable (G : Alphabet) : (exceptional G).Countable := by sorry

theorem exists_phase (G : Alphabet) : ∃ z : Circle, (z : ℂ) ∉ exceptional G := by sorry

theorem exceptional_of_nonzero {G : Alphabet} {z : Circle} {a : ℕ} {C : Circuit (1+a)}
    (hG : Allowed (changeBasis z G) C) (hc : run C ∈ Coded.coded (1+a))
    (hne : amp (run C) ≠ 0) : (z : ℂ) ∈ exceptional G := by sorry

/-- No designated machine can print descriptions for *any* successful word. -/
def BlocksFlip (G : Alphabet) : Prop :=
  ∀ a : ℕ, ∀ C : Circuit (1+a), Allowed G C → run C ∈ Coded.coded (1+a) →
    ∀ δ : ℝ, δ < 1 → ¬ approximates C δ

theorem twist_obstruction (G : Alphabet) :
    ∃ z : Circle, BlocksFlip (changeBasis z G) := by sorry

theorem bad_of_good {G : Alphabet} (hc : Closed G) (hu : Universal G) :
    ∃ H : Alphabet, Closed H ∧ Universal H ∧ BlocksFlip H := by sorry

theorem no_uniform {G : Alphabet} (hb : BlocksFlip G)
    {ι : Type} {params : Computability.Encoding ι Bool}
    {aux : ι → ℕ} {family : ∀ x, Circuit (1+aux x)}
    (hu : Generation.Uniform params (fun x => 1+aux x) family) (x : ι)
    (hg : Allowed G (family x)) {δ : ℝ} (hδ : δ < 1) :
    ¬ approximates (family x) δ := by sorry

end FourierSchur.Obstruction

end
end

-- Synthesis Failure
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.6, with the uniformity requirement from Definition 2.1. We test
the conclusion on a constant one-gate target, at error 1/4. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SynthesisFailure
open Model Library Amplitude Obstruction TwistedLibrary

def Supported (G : Alphabet) : Prop := ∀ k, k ≠ 1 → k ≠ 2 → G k = ∅

theorem exists_obstruction :
    ∃ G : Alphabet, Supported G ∧ Closed G ∧ Universal G ∧ BlocksFlip G := by sorry

/-- Allow arbitrary circuit length, arbitrary ancilla count, and
a fresh machine just for this input. -/
def CanSynthesizeFlip (G : Alphabet) : Prop :=
  ∃ (a : ℕ) (C : Circuit (1+a)), Allowed G C ∧
    Generation.Uniform FlipTM.unitParams (fun _ => 1+a) (fun _ => C) ∧
    approximates C (1/4)

theorem cannot_synthesize {G : Alphabet} (hb : BlocksFlip G) :
    ¬ CanSynthesizeFlip G := by sorry

/-- All premises on the target and the alphabet hold simultaneously.
The target needs exactly one elementary gate. -/
theorem counterexample :
    Flip.circuit.length = 1 ∧
    Generation.Uniform FlipTM.unitParams (fun _ => 1) (fun _ => Flip.circuit) ∧
    (∀ p, Generation.Describes p Flip.gate (Flip.description p)) ∧
    (0 < (1/4:ℝ) ∧ (1/4:ℝ) < 1/2) ∧
    ∃ G : Alphabet, Supported G ∧ Closed G ∧ Universal G ∧ ¬ CanSynthesizeFlip G := by sorry

theorem not_for_every_library :
    ¬ (∀ G : Alphabet, Supported G → Closed G → Universal G → CanSynthesizeFlip G) := by sorry

end FourierSchur.SynthesisFailure

end
end

-- Labels
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! For gate labels alone, a single machine working to all precisions
can succeed at only one twist of a fixed library. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Labels
open Model Model.Generation PhaseTwist Library TwistedLibrary Amplitude Obstruction
open SynthesisFailure

abbrev Word (G : Alphabet) := Σ a : ℕ, {C : Circuit (1+a) // Allowed G C}
abbrev Decoder (G : Alphabet) := Tape → Word G
variable {G : Alphabet}

def success (d : Decoder G) (R : Tape → Tape → Prop) : Set Circle :=
  {z | ∀ n : ℕ, ∃ t : Tape, R (unsigned n) t ∧
      approximates ((d t).2.val.map (onGate z)) (1 / ((n:ℝ) + 3))}

theorem unphase {z : Circle} {δ : ℝ} {a : ℕ} (C : Circuit (1+a))
    (h : approximates (C.map (onGate z)) δ) :
    ‖amp (run C) - (↑z⁻¹ : ℂ)‖ ≤ δ := by sorry

theorem unique (d : Decoder G) {R : Tape → Tape → Prop} (hr : R ∈ MachineCount.graphs) :
    (success d R).Subsingleton := by sorry

theorem both_fail (hc : Closed G) (hu : Universal G) (d : Decoder G) :
    ∃ z : Circle, Closed (changeBasis z G) ∧ Universal (changeBasis z G) ∧
      BlocksFlip (changeBasis z G) ∧ ∀ R ∈ MachineCount.graphs, z ∉ success d R := by sorry

end FourierSchur.Labels

end
end

-- Normalize Det
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Determinant normalization for the gate library in A.6

Choose a phase independently for each local gate. The placement on an
arbitrary set of wires multiplies every inactive block by that same phase.
The product of these phases therefore works on the entire input space.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.SpecialNormalize
open Model Library
open scoped Classical

variable {n : ℕ}

theorem det_norm (U : UnitaryOn n) :
    ‖LinearMap.det U.toLinearEquiv.toLinearMap‖ = 1 := by sorry

theorem phase_exists (U : UnitaryOn n) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      z ^ Module.finrank ℂ (Space n) * LinearMap.det U.toLinearEquiv.toLinearMap = 1 := by sorry

def phase (U : UnitaryOn n) : ℂ := Classical.choose (phase_exists U)

theorem phase_unit (U : UnitaryOn n) : ‖phase U‖ = 1 := by sorry

def normalized (U : UnitaryOn n) : UnitaryOn n :=
  LinearIsometryEquiv.ofSurjective
    ({ toLinearMap := phase U • U.toLinearEquiv.toLinearMap
       norm_map' := by
         intro x
         change ‖phase U • U x‖ = ‖x‖
         rw [norm_smul, phase_unit, one_mul, LinearIsometryEquiv.norm_map] } :
       Space n →ₗᵢ[ℂ] Space n)
    (by
      intro y
      refine ⟨U.symm ((phase U)⁻¹ • y),?_⟩
      change phase U • U (U.symm ((phase U)⁻¹ • y)) = y
      rw [LinearIsometryEquiv.apply_symm_apply, smul_inv_smul₀]
      exact norm_ne_zero_iff.mp ((phase_unit U).trans_ne one_ne_zero))

theorem normalized_apply (U : UnitaryOn n) (x : Space n) :
    normalized U x = phase U • U x := by sorry

theorem normalized_det (U : UnitaryOn n) :
    LinearMap.det (normalized U).toLinearEquiv.toLinearMap = 1 := by sorry

theorem normalized_symm_det (U : UnitaryOn n) :
    LinearMap.det (normalized U).symm.toLinearEquiv.toLinearMap = 1 := by sorry

def library (G : Alphabet) : Alphabet := fun k =>
  (G k).image normalized ∪ (G k).image (fun U => (normalized U).symm)

theorem supported {G : Alphabet} (hs : SynthesisFailure.Supported G) :
    SynthesisFailure.Supported (library G) := by sorry

theorem closed (G : Alphabet) : Closed (library G) := by sorry

theorem special (G : Alphabet) (k : ℕ) (U : UnitaryOn k) (h : U ∈ library G k) :
    LinearMap.det U.toLinearEquiv.toLinearMap = 1 := by sorry

def onGate (g : Gate n) : Gate n := {g with U := normalized g.U}

theorem onGate_act (g : Gate n) (x : Space n) :
    (onGate g).act x = phase g.U • g.act x := by sorry

theorem allowed {G : Alphabet} {C : Circuit n} (hc : Allowed G C) :
    Allowed (library G) (C.map onGate) := by sorry

theorem same_length (C : Circuit n) : (C.map onGate).length = C.length := by sorry

theorem run_phase (C : Circuit n) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x : Space n, run (C.map onGate) x = z • run C x := by sorry

theorem normalize {G : Library.Alphabet} (hs : SynthesisFailure.Supported G) :
    ∃ H : Library.Alphabet, SynthesisFailure.Supported H ∧ Library.Closed H ∧
      (∀ k, ∀ U ∈ H k, LinearMap.det U.toLinearEquiv.toLinearMap = 1) ∧
      ∀ (n : ℕ) (C : Model.Circuit n), Library.Allowed G C →
        ∃ (D : Model.Circuit n) (z : ℂ), Library.Allowed H D ∧ ‖z‖ = 1 ∧
          ∀ x : Model.Space n, Model.run D x = z • Model.run C x := by sorry

end FourierSchur.SpecialNormalize

end
end

-- All Widths
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The obstruction holds even for dense generation of U(2^n) for every n ≥ 1. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.AllWidths
open Model Library PhaseTwist TwistedLibrary Amplitude Obstruction SynthesisFailure

def Full (G : Alphabet) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ U : UnitaryOn n, ∀ ε : ℝ, 0 < ε →
    ∃ C : Circuit n, Allowed G C ∧ ∀ x : Space n, ‖x‖ = 1 → ‖run C x - U x‖ ≤ ε

theorem base : ∃ G : Alphabet, Supported G ∧ Closed G ∧ Full G := by sorry

theorem stable {G : Alphabet} (z : Circle) (hu : Full G) : Full (changeBasis z G) := by sorry

theorem counterexample :
    ∃ G : Alphabet, Supported G ∧ Closed G ∧ Full G ∧ BlocksFlip G ∧ ¬ CanSynthesizeFlip G := by sorry

theorem label_counterexample :
    ∃ G : Alphabet, Supported G ∧ Closed G ∧ Full G ∧
      ∀ d : Labels.Decoder G, ∃ z : Circle,
        Supported (changeBasis z G) ∧ Closed (changeBasis z G) ∧ Full (changeBasis z G) ∧
        BlocksFlip (changeBasis z G) ∧ ∀ R ∈ MachineCount.graphs, z ∉ Labels.success d R := by sorry

end FourierSchur.AllWidths

end
end

-- A6
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The fixed target in the negative instance of A.6. The conclusion
spells out both density and the obstruction on an initialized input.
No restriction on gate count, work space or output precision is used. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.A6
open Model Library

/-- Density even in U(2^n), at all positive widths. For the same library
any uniformly described implementation over its gates has error at least
one on |0⟩, with all ancillas initialized and returned to zero ideally. -/
theorem uniformity_counterexample :
    Flip.circuit.length = 1 ∧
    Generation.Uniform FlipTM.unitParams (fun _ => 1) (fun _ => Flip.circuit) ∧
    (∀ p, Generation.Describes p Flip.gate (Flip.description p)) ∧
    ∃ G : ∀ k : ℕ, Finset (UnitaryOn k),
      (∀ k, k ≠ 1 → k ≠ 2 → G k = ∅) ∧
      (∀ k, ∀ U ∈ G k, U.symm ∈ G k) ∧
      (∀ n : ℕ, 0 < n → ∀ U : UnitaryOn n, ∀ ε : ℝ, 0 < ε →
        ∃ C : Circuit n, (∀ g ∈ C, g.U ∈ G g.active) ∧
          ∀ x : Space n, ‖x‖ = 1 → ‖run C x - U x‖ ≤ ε) ∧
      ∀ (ι : Type) (params : Computability.Encoding ι Bool) (aux : ι → ℕ)
        (C : ∀ i, Circuit (1 + aux i)),
        Generation.Uniform params (fun i => 1 + aux i) C →
        ∀ i, (∀ g ∈ C i, g.U ∈ G g.active) →
        let x : Space 1 := Toffoli.basis (fun _ => false)
        1 ≤ ‖run (C i) (clean 1 (aux i) x) -
             clean 1 (aux i) (run Flip.circuit x)‖ := by sorry

end FourierSchur.A6

end
end
