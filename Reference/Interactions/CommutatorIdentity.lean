import Reference.CircuitPrimitives.TwistFlatChart
import Reference.HarmonicAnalysis.FockUnitaryFlow
import Reference.Foundations.GateBounds
import Reference.Foundations.CircuitModel
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Nat.Factorial.BigOperators
import Reference.Interactions.PhaseLogBounds
import Reference.Fourier.BinaryTransform
import Reference.Foundations.FreeWords
import Reference.HarmonicAnalysis.FockExpansion
import Reference.Arithmetic.ModularOperations
import Reference.Discretization.GridGroverInput

-- Effective Library Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Concatenating two polynomial-time tape printers

The combined machine copies the request to two private machines, invokes
each once, removes specified constant prefixes from their answers, and
concatenates the remaining words under a new prefix.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FourierSchur.EffectiveLibraryJoin
open Computability Turing Model.Generation EffectiveLibraryFrame

inductive Op where
  | start | copy | strip | first | second | finish
  deriving DecidableEq

instance : Fintype Op := ⟨{.start,.copy,.strip,.first,.second,.finish},
  by intro o; cases o <;> simp⟩

variable (A B : Machine)

abbrev Bank := A.tm.K ⊕ B.tm.K ⊕ Bool
abbrev Mode := A.tm.Λ ⊕ B.tm.Λ ⊕ Op
abbrev State := A.tm.σ × B.tm.σ × Option Γ'

def alphabet : Bank A B → Type
  | .inl k => A.tm.Γ k
  | .inr (.inl k) => B.tm.Γ k
  | .inr (.inr _) => Γ'

abbrev Cmd := TM2.Stmt (alphabet A B) (Mode A B) (State A B)
abbrev Cfg := TM2.Cfg (alphabet A B) (Mode A B) (State A B)

def banks (s : Stack A.tm.Γ) (t : Stack B.tm.Γ) (x y : Tape) : Stack (alphabet A B)
  | .inl k => s k
  | .inr (.inl k) => t k
  | .inr (.inr false) => x
  | .inr (.inr true) => y

variable {A B}

theorem updateL (s : Stack A.tm.Γ) (t : Stack B.tm.Γ) (x y : Tape)
    (k : A.tm.K) (l : List (A.tm.Γ k)) :
    Function.update (banks A B s t x y) (.inl k) l =
      banks A B (Function.update s k l) t x y := by sorry

theorem updateR (s : Stack A.tm.Γ) (t : Stack B.tm.Γ) (x y : Tape)
    (k : B.tm.K) (l : List (B.tm.Γ k)) :
    Function.update (banks A B s t x y) (.inr (.inl k)) l =
      banks A B s (Function.update t k l) x y := by sorry

theorem updateX (s : Stack A.tm.Γ) (t : Stack B.tm.Γ) (x y z : Tape) :
    Function.update (banks A B s t x y) (.inr (.inr false)) z =
      banks A B s t z y := by sorry

theorem updateY (s : Stack A.tm.Γ) (t : Stack B.tm.Γ) (x y z : Tape) :
    Function.update (banks A B s t x y) (.inr (.inr true)) z =
      banks A B s t x z := by sorry

def blank {K : Type} (Γ : K → Type) : Stack Γ := fun _ => []

def single {M : FinTM2} (k : M.K) (w : List (M.Γ k)) : Stack M.Γ :=
  Function.update (blank M.Γ) k w

theorem single_get {M : FinTM2} (k : M.K) (w : List (M.Γ k)) : single k w k = w := by sorry

theorem single_update {M : FinTM2} (k : M.K) (w v : List (M.Γ k)) :
    Function.update (single k w) k v = single k v := by sorry

theorem single_nil {M : FinTM2} (k : M.K) : single k [] = blank M.Γ := by sorry

theorem init_stack (M : FinTM2) (w : List (M.Γ M.k₀)) :
    (initList M w : TM2.Cfg M.Γ M.Λ M.σ).stk = single M.k₀ w := by sorry

theorem halt_stack (M : FinTM2) (w : List (M.Γ M.k₁)) :
    (haltList M w : TM2.Cfg M.Γ M.Λ M.σ).stk = single M.k₁ w := by sorry

variable (A B)

def left : Frame A.tm (alphabet A B) (Mode A B) (State A B) where
  index := .inl
  letter _ := Equiv.refl _
  label l := match l with
    | some v => .inl v
    | none => .inr (.inl B.tm.main)
  save v := (v,B.tm.initialState,none)
  read := Prod.fst
  read_save _ := rfl

def right : Frame B.tm (alphabet A B) (Mode A B) (State A B) where
  index k := .inr (.inl k)
  letter _ := Equiv.refl _
  label l := match l with
    | some v => .inr (.inl v)
    | none => .inr (.inr .strip)
  save v := (A.tm.initialState,v,none)
  read v := v.2.1
  read_save _ := rfl

def storeL (t : Stack B.tm.Γ) : Storage (left A B) where
  store s := banks A B s t [] []
  at_index s i := by change s i = (s i).map id; rw [List.map_id]
  update s i w := by
    change _ = Function.update (banks A B s t [] []) (.inl i) (w.map id)
    rw [List.map_id,updateL]

def storeR (s : Stack A.tm.Γ) : Storage (right A B) where
  store t := banks A B s t [] []
  at_index t i := by change t i = (t i).map id; rw [List.map_id]
  update t i w := by
    change _ = Function.update (banks A B s t [] []) (.inr (.inl i)) (w.map id)
    rw [List.map_id,updateR]

def idle : State A B := (A.tm.initialState,B.tm.initialState,none)

def jump (l : Mode A B) : Cmd A B :=
  .load (fun _ => idle A B) (.goto (fun _ => l))

def loop (o : Op) : Cmd A B := jump A B (.inr (.inr o))

def takeOne (k : Bank A B) (f : alphabet A B k → Γ') (yes no : Cmd A B) : Cmd A B :=
  .pop k (fun _ a => (A.tm.initialState,B.tm.initialState,a.map f))
    (.branch (fun v => v.2.2.isSome) yes no)

def discard (k : Bank A B) : ℕ → Cmd A B → Cmd A B
  | 0, q => q
  | n+1, q => .pop k (fun v _ => v) (discard k n q)

def literal : Tape → Cmd A B → Cmd A B
  | [], q => q
  | i::is, q => literal is (.push (.inr (.inr true)) (fun _ => i) q)

def current (v : State A B) : Γ' := v.2.2.getD .comma

def program (m n : ℕ) (pre : Tape) : Mode A B → Cmd A B
  | .inl l => (left A B).translate (A.tm.m l)
  | .inr (.inl l) => (right A B).translate (B.tm.m l)
  | .inr (.inr .start) => takeOne A B (.inr (.inr false)) id
      (.push (.inr (.inr true)) (current A B) (loop A B .start)) (loop A B .copy)
  | .inr (.inr .copy) => takeOne A B (.inr (.inr true)) id
      (.push (.inl A.tm.k₀) (fun v => A.inputAlphabet.symm (current A B v))
        (.push (.inr (.inl B.tm.k₀)) (fun v => B.inputAlphabet.symm (current A B v))
          (loop A B .copy))) (jump A B (.inl A.tm.main))
  | .inr (.inr .strip) =>
      discard A B (.inl A.tm.k₁) m
        (discard A B (.inr (.inl B.tm.k₁)) n (loop A B .first))
  | .inr (.inr .first) => takeOne A B (.inl A.tm.k₁) A.outputAlphabet
      (.push (.inr (.inr false)) (current A B) (loop A B .first)) (loop A B .second)
  | .inr (.inr .second) => takeOne A B (.inr (.inl B.tm.k₁)) B.outputAlphabet
      (.push (.inr (.inr false)) (current A B) (loop A B .second)) (loop A B .finish)
  | .inr (.inr .finish) => takeOne A B (.inr (.inr false)) id
      (.push (.inr (.inr true)) (current A B) (loop A B .finish))
      (literal A B pre (.load (fun _ => idle A B) .halt))

def machine (m n : ℕ) (pre : Tape) : FinTM2 :=
  let _ := A.tm.kFin
  let _ := B.tm.kFin
  let _ := A.tm.ΛFin
  let _ := B.tm.ΛFin
  let _ := A.tm.σFin
  let _ := B.tm.σFin
  { K := Bank A B
    k₀ := .inr (.inr false)
    k₁ := .inr (.inr true)
    Γ := alphabet A B
    Γk₀Fin := inferInstanceAs (Fintype Γ')
    Λ := Mode A B
    main := .inr (.inr .start)
    σ := State A B
    initialState := idle A B
    m := program A B m n pre }

def joined (m n : ℕ) (pre : Tape) : Machine where
  tm := machine A B m n pre
  inputAlphabet := Equiv.refl Γ'
  outputAlphabet := Equiv.refl Γ'

theorem joined_finite (ha : ∀ k, Finite (A.tm.Γ k)) (hb : ∀ k, Finite (B.tm.Γ k))
    (m n : ℕ) (pre : Tape) : ∀ k, Finite ((joined A B m n pre).tm.Γ k) := by sorry

set_option maxHeartbeats 90000

variable (m n : ℕ) (pre : Tape)

def ins (x : Tape) : Stack A.tm.Γ := single A.tm.k₀ (x.map A.inputAlphabet.symm)
def outs (x : Tape) : Stack A.tm.Γ := single A.tm.k₁ (x.map A.outputAlphabet.symm)

def atOp (o : Op) (s : Stack A.tm.Γ) (t : Stack B.tm.Γ) (x y : Tape) : Cfg A B :=
  ⟨some (.inr (.inr o)), idle A B, banks A B s t x y⟩

def readState (x y : Tape) : Cfg A B := atOp A B .start (blank _) (blank _) x y
def copyState (x y : Tape) : Cfg A B := atOp A B .copy (ins A y) (ins B y) [] x

def beginA (x : Tape) : Cfg A B :=
  ⟨some (.inl A.tm.main), idle A B, banks A B (ins A x) (ins B x) [] []⟩

def pending (o : Op) (u v x : Tape) : Cfg A B :=
  atOp A B o (outs A u) (outs B v) x []

def deliver (x y : Tape) : Cfg A B := atOp A B .finish (blank _) (blank _) x y
def done (x : Tape) : Cfg A B := ⟨none,idle A B,banks A B (blank _) (blank _) [] x⟩

abbrev executes := Runs (TM2.step (program A B m n pre))

theorem ins_nil : ins A [] = blank A.tm.Γ := by sorry

theorem outs_nil : outs A [] = blank A.tm.Γ := by sorry

theorem reading (x y : Tape) :
    executes A B m n pre (x.length+1) (readState A B x y)
      (copyState A B (x.reverse ++ y) []) := by sorry

theorem copying (x y : Tape) :
    executes A B m n pre (x.length+1) (copyState A B x y)
      (beginA A B (x.reverse ++ y)) := by sorry

theorem calls {x y z : Tape} {p q : ℕ}
    (ha : Prints A x y p) (hb : Prints B x z q) :
    executes A B m n pre (p+q) (beginA A B x) (pending A B .strip y z []) := by sorry

theorem discard_left (a u v : Tape) (q : Cmd A B) :
    TM2.stepAux (discard A B (.inl A.tm.k₁) a.length q) (idle A B)
      (banks A B (outs A (a ++ u)) (outs B v) [] []) =
    TM2.stepAux q (idle A B) (banks A B (outs A u) (outs B v) [] []) := by sorry

theorem discard_right (a u v : Tape) (q : Cmd A B) :
    TM2.stepAux (discard A B (.inr (.inl B.tm.k₁)) a.length q) (idle A B)
      (banks A B (outs A u) (outs B (a ++ v)) [] []) =
    TM2.stepAux q (idle A B) (banks A B (outs A u) (outs B v) [] []) := by sorry

theorem strip (a b u v : Tape) :
    executes A B a.length b.length pre 1 (pending A B .strip (a ++ u) (b ++ v) [])
      (pending A B .first u v []) := by sorry

theorem first (u v x : Tape) :
    executes A B m n pre (u.length+1) (pending A B .first u v x)
      (pending A B .second [] v (u.reverse ++ x)) := by sorry

theorem second (v x : Tape) :
    executes A B m n pre (v.length+1) (pending A B .second [] v x)
      (deliver A B (v.reverse ++ x) []) := by sorry

theorem literal_eval (q : Cmd A B) (v : State A B) (x : Tape) :
    TM2.stepAux (literal A B pre q) v (banks A B (blank _) (blank _) [] x) =
      TM2.stepAux q v (banks A B (blank _) (blank _) [] (pre ++ x)) := by sorry

theorem finishing (x y : Tape) :
    executes A B m n pre (x.length+1) (deliver A B x y)
      (done A B (pre ++ (x.reverse ++ y))) := by sorry

theorem initial (x : Tape) :
    (initList (machine A B m n pre) x : Cfg A B) = readState A B x [] := by sorry

theorem final (x : Tape) :
    (haltList (machine A B m n pre) x : Cfg A B) = done A B x := by sorry

theorem output {x y : Tape} {b : ℕ}
    (h : executes A B m n pre b (readState A B x []) (done A B y)) :
    Prints (joined A B m n pre) x y b := by sorry

theorem concat {x a b y z : Tape} {p q : ℕ}
    (ha : Prints A x (a ++ y) p) (hb : Prints B x (b ++ z) q) :
    Prints (joined A B a.length b.length pre) x (pre ++ (y ++ z))
      (2*x.length+p+q+2*y.length+2*z.length+6) := by sorry

end FourierSchur.EffectiveLibraryJoin

end
end

-- Design Local Even
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Approximating local synthesis by words of even length -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.DesignLocal
open Model
variable {I : Type*} {b K : ℕ} {δ : ℝ}

def letter (S : I → UnitaryOn 2) (b : ℕ) (p : Fin (b-1) × I) : UnitaryOn b :=
  place b p.1 (S p.2)

def EvenCover (S : I → UnitaryOn 2) (K : ℕ) (δ : ℝ) : Prop :=
  ∀ V : UnitaryOn 2, LinearMap.det V.toLinearEquiv.toLinearMap = 1 →
    ∃ w : List (I × I), w.length ≤ K ∧
      ‖difference V (w.map (fun i => S i.1 * S i.2)).prod‖ ≤ δ

theorem mul_error (U V X Y : UnitaryOn b) :
    ‖difference (U*V) (X*Y)‖ ≤ ‖difference U X‖ + ‖difference V Y‖ := by sorry

abbrev Step (b : ℕ) (I : Type*) := (Fin (b-1) × I) × Fin (b-1) × I

def link (S : I → UnitaryOn 2) (b : ℕ) (p : Step b I) :=
  letter S b p.1 * letter S b p.2

def repeatAt (b : ℕ) (j : Fin (b-1)) (i : I × I) : Step b I :=
  ((j,i.1),(j,i.2))

theorem replicate (S : I → UnitaryOn 2) (j : Fin (b-1)) (w : List (I × I)) :
    ((w.map (repeatAt b j)).map (link S b)).prod =
      place b j (w.map (fun i => S i.1 * S i.2)).prod := by sorry

theorem local_word (S : I → UnitaryOn 2) (h : EvenCover S K δ)
    (p : Fin (b-1) × Special) :
    ∃ c : List (Step b I), c.length ≤ K ∧
      ‖difference (place b p.1 p.2.val) (c.map (link S b)).prod‖ ≤ δ := by sorry

theorem lift_word (S : I → UnitaryOn 2) (h : EvenCover S K δ)
    (w : List (Fin (b-1) × Special)) :
    ∃ c : List (Step b I), c.length ≤ w.length*K ∧
      ‖difference (w.map (fun p => place b p.1 p.2.val)).prod
        (c.map (link S b)).prod‖ ≤ (w.length:ℝ)*δ := by sorry

theorem lift_even (S : I → UnitaryOn 2) (hb : 2 ≤ b) (hδ : 0 ≤ δ)
    (h : EvenCover S K δ) (U : UnitaryOn b) :
    ∃ c : List ((Fin (b-1) × I) × (Fin (b-1) × I)), c.length ≤ 256^b*K ∧
      ∃ (V : UnitaryOn b) (z : ℂ), ‖z‖ = 1 ∧ (∀ x, V x = z • U x) ∧
        ‖difference V (c.map (fun p => letter S b p.1 * letter S b p.2)).prod‖ ≤
          (256:ℝ)^b * δ := by sorry

end FourierSchur.DesignLocal

end
end

-- Fock Interaction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.2 on a common dense domain in Hilbert space -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockInteraction

open FourierSchur.Fock FourierSchur.FockWords FourierSchur.Collective
open FourierSchur.FockCoupling FourierSchur.FockExpansion FourierSchur.FockPhysical
open FourierSchur.FockDomain

variable {S I Y : Type*} {g r : ℕ}

def addAux (S I : Type*) (y : Y) : (S → I) ↪ Space S I Y where
  toFun x := (Sum.inl ∘ x, y)
  inj' := by
    intro x z h
    funext a
    exact Sum.inl.inj (congrFun (congrArg Prod.fst h) a)

theorem embed_eq (y : Y) (v : WordSpace S I) :
    embed y v = Finsupp.embDomain (addAux S I y) v := by sorry

theorem embed_pairing (y : Y) (v w : WordSpace S I) :
    pairing (embed y v) (embed y w) = pairing v w := by sorry

def initial (v : WordSpace S (Letters g r)) : domain (Register S g r) :=
  ontoDomain _ (embed (0 : Occupation g r) v)

theorem initial_inner (v w : WordSpace S (Letters g r)) :
    inner ℂ (initial v : Hilbert (Register S g r)) (initial w : Hilbert (Register S g r)) =
      inner ℂ (inclusion _ v) (inclusion _ w) := by sorry

variable [DecidableEq S]

def target (s t : Finset S) (d : Bool) (v : WordSpace S (Letters g r)) :
    WordSpace S (Letters g r) :=
  ((g : ℂ) * r)⁻¹ • (if d then -(contractSum (units s) (units t) v)
    else swapSum (units s) (units t) v)

def coupling (g r : ℕ) (s t : Finset S) (d : Bool) : Op (Register S g r) :=
  interaction (representation g r s false) (representation g r t d)

theorem on_vacuum (hr : r ≠ 0) (s t : Finset S) (hst : Disjoint s t) (d : Bool)
    (v : WordSpace S (Letters g r)) :
    restrict (coupling g r s t d) (initial v) = initial (target s t d v) := by sorry

theorem skew_on_domain (s t : Finset S) (d : Bool) {x : Op (Register S g r)}
    (hx : elementary s t d x) (v w : domain (Register S g r)) :
    inner ℂ (restrict x v : Hilbert (Register S g r)) (w : Hilbert (Register S g r)) =
      -inner ℂ (v : Hilbert (Register S g r)) (restrict x w : Hilbert (Register S g r)) := by sorry

/-- Both signs of (7.5) and the bounded real degree-four expansion. The
Boolean d selects the defining or the contragredient second word. -/
theorem lemma_7_2 (hr : r ≠ 0) (s t : Finset S) (hst : Disjoint s t) (d : Bool) :
    Dense (domain (Register S g r) : Set (Hilbert (Register S g r))) ∧
    (∀ v : WordSpace S (Letters g r),
      restrict (coupling g r s t d) (initial v) = initial (target s t d v)) ∧
    (∀ x : Op (Register S g r), elementary s t d x → star x = -x) ∧
    ∃ (I : Type) (_ : Fintype I) (f : I → Op (Register S g r)),
      Fintype.card I = 128 ∧ (∀ i, Signed (elementary s t d) 4 (f i)) ∧
      (-Complex.I) • coupling g r s t d = (64:ℂ)⁻¹ • ∑ i, f i := by sorry

end FourierSchur.FockInteraction

end
end

-- Tensor Orbit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. Full row stabilizer on the bypassed word -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorOrbit
open Tableaux SlotBlocks Bypass
variable {k a : ℕ} {s : Shape k}

def index (s : Shape k) (i : Fin k) := row (SchurCode.rowMajor s i)

theorem monotone (s : Shape k) : Monotone (index s) := by sorry

theorem stable (x : words k a) (P : SYT s) (g : Perm k)
    (hg : Coset.move g (index s) = index s) :
    slots g (encode x P) = encode x P := by sorry

end FourierSchur.TensorOrbit

end
end

-- Refinement Pad Vector
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.1. Complex amplitudes and the height promise after padding -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RefinementPad
open Tableaux Finset

variable {k n d : ℕ} {s : Shape k} (hn : k ≤ n) (G : SSYT s d)

theorem height_bound (hs : height s ≤ d) (hd : 0 < d) :
    height (shape hn s) ≤ d := by sorry

include G in
theorem height_ssyt (hd : 0 < d) : height (shape hn s) ≤ d := by sorry

variable {R : YoungSystem k} {R' : YoungSystem n}

theorem vector_complex (v : Positive R G) (w : Positive R' (ssyt hn G))
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (F : SYT (shape hn s) → E) :
    (∑ U, (w.coeff U : ℂ) • F U) = ∑ T, (v.coeff T : ℂ) • F (syt hn T) := by sorry

theorem padded_positive (R : YoungSystem k) (R' : YoungSystem n)
    (U : SYT (shape hn s)) :
    (StripLaw.explicitPositive R' (ssyt hn G)).coeff U =
      ∑ T, if syt hn T = U then (StripLaw.explicitPositive R G).coeff T else 0 := by sorry

end FourierSchur.RefinementPad

end
end

-- Grid Centers
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix E.1. Replacing normalized cell integrals by grid centers

Quantitative bounds for the center-sampling construction described in the proof,
including the cells outside the chosen interval or square. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Finset
open scoped Real
namespace FourierSchur.GridCenters
open FourierSchur.Grid FourierSchur.GridWindow FourierSchur.GridAverages
open FourierSchur.GridGaussian FourierSchur.GridMoments FourierSchur.WaveDerivative

theorem midpoint_estimate {α ι : Type*} [MeasureSpace α] [Fintype ι]
    {t : ι → Set α} {S : Set α} {f : α → ℂ} {F : α → ℝ} {c : ι → ℂ} {v C E : ℝ}
    (ht : ∀ i, MeasurableSet (t i)) (hd : Pairwise (Function.onFun Disjoint t))
    (hv : 0 < v) (hv' : ∀ i, volume.real (t i) = v^2) (ht' : ∀ i, volume (t i) ≠ ⊤)
    (hs : MeasurableSet S) (hs' : volume S ≠ ⊤)
    (hf : ∀ i, IntegrableOn f (t i)) (hi : Integrable F) (hp : ∀ x, 0 ≤ F x) (he : 0 ≤ E)
    (hb : ∀ i, ∀ x ∈ t i, (x ∈ S ∧ ‖f x - c i‖ ≤ C) ∨ ‖f x - c i‖^2 ≤ E * F x) :
    (∑ i, ‖(v:ℂ)⁻¹ * (∫ x in t i, f x) - (v:ℂ) * c i‖^2) ≤
      volume.real S * C^2 + E * (∫ x, F x) := by sorry

def mid (h : ℝ) (i : ℤ) : ℝ := (i:ℝ)*h + h/2

theorem mid_mem {h : ℝ} (hh : 0 < h) (i : ℤ) : mid h i ∈ cell h i := by sorry

theorem cell_lipschitz {h : ℝ} (hh : 0 < h) {i : ℤ} {x : ℝ} (hx : x ∈ cell h i)
    {f g : ℝ → ℂ} (hg : Continuous g) (hd : ∀ t, HasDerivAt f (g t) t)
    {L : ℝ} (hb : ∀ t, ‖g t‖ ≤ L) :
    ‖f x - f (mid h i)‖ ≤ L*h := by sorry

theorem plane_variation (u : ℕ) {h : ℝ} (hh : 0 < h) {m j k : ℕ} {p : ℝ × ℝ}
    (hp : p ∈ rectangle m h j k) :
    ‖wave u p - wave u (mid h (index m j),mid h (index m k))‖ ≤ 4*((u:ℝ)+1)*h := by sorry

def kept (w m j : ℕ) : Prop := m-w ≤ j ∧ j < m+w

instance (w m j : ℕ) : Decidable (kept w m j) :=
  inferInstanceAs (Decidable (m-w ≤ j ∧ j < m+w))

def supportI (w : ℕ) (h : ℝ) : Set ℝ := Set.Ioc (-(w:ℝ)*h) ((w:ℝ)*h)

theorem support_volume (w : ℕ) {h : ℝ} (hh : 0 < h) :
    volume.real (supportI w h) = 2*w*h := by sorry

theorem cell_kept {w m j : ℕ} {h x : ℝ} (hh : 0 < h) (hx : x ∈ cell h (index m j))
    (hk : kept w m j) : x ∈ supportI w h := by sorry

theorem cell_lost {w m j : ℕ} {h x : ℝ} (hh : 0 < h) (hx : x ∈ cell h (index m j))
    (hk : ¬ kept w m j) : ((w:ℝ)*h)^2 ≤ x^2 := by sorry

theorem tail_weight {r t : ℝ} (hr : r^2 ≤ t) (z : ℂ) :
    ‖z‖^2 ≤ Real.exp (-r^2/2) * (Real.exp (t/2) * ‖z‖^2) := by sorry

end FourierSchur.GridCenters

end
end

-- Grid Polar
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix E.1. Stability of polar evaluation and the success flag

These estimates handle the factorial, clipping small amplitudes and the
square-root endpoint in the complementary amplitude. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Real
namespace FourierSchur.GridPolar
open FourierSchur.Shears FourierSchur.GridMoments FourierSchur.GridGaussian

def logProduct (u : ℕ) : ℝ := ∑ i ∈ range u, log ((i:ℝ)+1)

theorem log_factorial (u : ℕ) : log (u.factorial:ℝ) = logProduct u := by sorry

theorem log_sum_error (u : ℕ) {δ : ℝ} (f : ℕ → ℝ)
    (he : ∀ i < u, |f i - log ((i:ℝ)+1)| ≤ δ) :
    |(∑ i ∈ range u, f i) - log (u.factorial:ℝ)| ≤ u*δ := by sorry

def radialLog (u : ℕ) (z : ℂ) : ℝ :=
  (u:ℝ)*log ‖z‖ - ‖z‖^2/2 - (log π + logProduct u)/2

def phase (a : ℝ) : ℂ := Complex.exp (Complex.I * (a:ℂ))

def polar (x a : ℝ) : ℂ := (exp x:ℂ) * phase a

theorem phase_norm (a : ℝ) : ‖phase a‖ = 1 := by sorry

theorem polar_norm (x a : ℝ) : ‖polar x a‖ = exp x := by sorry

theorem polar_formula (u : ℕ) {z : ℂ} (hz : z ≠ 0) :
    polar (radialLog u z) ((u:ℝ)*z.arg) = occupation u z := by sorry

theorem radial_nonpos (u : ℕ) {z : ℂ} (hz : z ≠ 0) : radialLog u z ≤ 0 := by sorry

theorem polar_origin (u : ℕ) :
    occupation u 0 = if u = 0 then gaussian 0 * gaussian 0 else 0 := by sorry

theorem amplitude_error {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |exp x - exp y| ≤ |x-y| := by sorry

theorem phase_error (a b : ℝ) : ‖phase a - phase b‖ ≤ |a-b| := by sorry

theorem polar_error {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) (a b : ℝ) :
    ‖polar x a - polar y b‖ ≤ |x-y| + |a-b| := by sorry

def clipped (n : ℕ) (x a : ℝ) : ℂ :=
  if x < -(n:ℝ) then 0 else polar (min x 0) a

theorem clipped_modulus (n : ℕ) (x a : ℝ) : ‖clipped n x a‖ ≤ 1 := by sorry

theorem clipped_error (n : ℕ) {x : ℝ} (hx : x ≤ 0) (y a b : ℝ) :
    ‖polar x a - clipped n y b‖ ≤ |x-y| + |a-b| + tolerance n := by sorry

def complement (z : ℂ) : ℝ := √(1-‖z‖^2)

theorem endpoint_bound {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    (complement z - complement w)^2 ≤ 2*‖z-w‖ := by sorry

theorem flag_precision (n : ℕ) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (he : ‖z-w‖ ≤ tolerance (2*n)) :
    ‖z-w‖^2 + (complement z - complement w)^2 ≤ 3*(tolerance n)^2 := by sorry

end FourierSchur.GridPolar

end
end

-- Discrete Gaussian Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The sampled Gaussian loses only quadratic norm under cell projection.
This estimate uses the actual signed sample vector including its phase. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.DiscreteGaussianError
open MeasureTheory Grid GridGaussian GridOperators GridFourier GaussianDeficit Finset
open scoped Real InnerProductSpace

theorem resample (N : ℕ) [NeZero N] (v : Data ℂ) :
    E N ℂ (ContinuousLinearMap.adjoint (E N ℂ) (E N ℂ v)) = E N ℂ v := by sorry

theorem sampling_pythagoras (N : ℕ) [NeZero N] (v : Data ℂ) :
    ‖ContinuousLinearMap.adjoint (E N ℂ) (E N ℂ v) - v‖^2 =
    ‖v‖^2 - ‖E N ℂ v‖^2 := by sorry

def signedState (p : ℕ) := BinaryQFT.encode p (fun j => encode (spacing (2^p)) gaussian (signed j))

theorem signedState_norm_eq (p : ℕ) :
    ‖signedState p‖ = ‖E (2^p) ℂ (gaussian_lp.toLp gaussian)‖ := by sorry

theorem signedState_norm (p : ℕ) : ‖signedState p‖ ≤ 1 := by sorry

theorem deficit_sq (c : ℕ) (hc : 2 ≤ c) :
    |1 - ‖signedState (2*c)‖| ≤ (3 * spacing (2^(2*c)))^2 := by sorry

theorem twice_tolerance (c : ℕ) :
    2 * tolerance c ≤ spacing (2^(2*c)) := by sorry

end FourierSchur.DiscreteGaussianError

end
end

-- Grid Flag Aux
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Wiring identities for E.1. The reversible evaluator is used only through
its action on computational basis states with initialized scratch. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.GridFlagAux
open Model Control BitCircuit NandCompiler
open ExactThree (ket_inner)

variable {N n k m a r u q : ℕ}

def turn (e : Layout N n a) : Layout N a n := (Equiv.sumComm _ _).trans e

theorem pack_turn (e : Layout N n a) (x : Bits n) (y : Bits a) :
    pack (turn e) x y = pack e y x := by sorry

theorem pack_eq (e : Layout N n a) (y v : Bits a) (x u : Bits n) :
    pack e y x = pack e v u ↔ y = v ∧ x = u := by sorry

theorem pack_surj (e : Layout N n a) (b : Bits N) :
    ∃ y x, b = pack e y x := by sorry

theorem pack_zero (e : Layout N n a) : pack e (zeros a) (zeros n) = zeros N := by sorry

theorem code_pair {X I : Type} [Encoding X] [Encoding I] (x : X) (i : I) :
    code (x,i) = pack (flat (width X) (width I)) (code i) (code x) := by sorry

theorem split_ket (e : Layout N n a) (v t : Bits a) (x : Bits n) :
    split e (ket (pack e v x)) t = if t = v then ket x else 0 := by sorry

theorem multiplex_ket (e : Layout N n a) (t : Bits a) (x y : Bits n)
    (U : Bits a → UnitaryOn n) (h : U t (ket x) = ket y) :
    multiplex e U (ket (pack e t x)) = ket (pack e t y) := by sorry

theorem place_ket (e : Layout N n a) (t : Bits a) (x y : Bits n)
    (C : Circuit n) (h : run C (ket x) = ket y) :
    run (place e C) (ket (pack e t x)) = ket (pack e t y) := by sorry

theorem ket_conjugate (C : UnitaryOn n) (D : UnitaryOn n)
    (x y x' y' : Bits n) (hx : C (ket x) = ket x') (hy : C (ket y) = ket y') :
    C.symm (D (C (ket x))) y = D (ket x') y' := by sorry

/-- The Boolean workspace and the flag workspace are separate. -/
abbrev scratch (m u q : ℕ) := m + (u + q)

def evaluator (e : Layout N n (scratch m u q)) : Layout N (n+m+u) q :=
  promote (promote e (flat m (u+q))) (flat u q)

def flag (e : Layout N n (scratch m u q)) : Layout N (m+q) (u+n) :=
  nest (turn e) (promote (flat m (u+q)) (turn (flat u q)))

def record (e : Layout N n (scratch m u q)) (x : Bits n) (z : Bits m) : Bits N :=
  pack e (pack (flat m (u+q)) (zeros _) z) x

theorem record_eval (e : Layout N n (scratch m u q)) (x : Bits n) (z : Bits m) :
    pack (evaluator e) (zeros q) (join (join x z) (zeros u)) = record e x z := by sorry

theorem record_flag (e : Layout N n (scratch m u q)) (x : Bits n) (z : Bits m) :
    pack (flag e) (join (zeros u) x) (join z (zeros q)) = record e x z := by sorry

theorem compute_entry (e : Layout N n (scratch m u q)) (C : Circuit (n+m+u))
    (x : Bits n) (z : Bits m)
    (h : run C (ket (join (join x (zeros m)) (zeros u))) = ket (join (join x z) (zeros u))) :
    run (place (evaluator e) C) (ket (pack e (zeros _) x)) = ket (record e x z) := by sorry

theorem flag_entry (e : Layout N n (scratch m u q)) (D : Circuit (m+q))
    (x y : Bits n) (z v : Bits m) :
    run (place (flag e) D) (ket (record e x z)) (record e y v) =
      if y = x then run D (ket (join z (zeros q))) (join v (zeros q)) else 0 := by sorry

def bitXor (z : Bits N) : Equiv.Perm (Bits N) where
  toFun x i := x i ^^ z i
  invFun x i := x i ^^ z i
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

def copyOp (w : Fin a ↪ Fin N) (t : Bits a) : UnitaryOn N :=
  quantum (bitXor (Function.extend w t (zeros N)))

theorem copy (w : Fin a ↪ Fin N) :
    ∃ C : Circuit (N+a), C.length ≤ a ∧ run C = multiplex (flat N a) (copyOp w) := by sorry

def addr (n a r : ℕ) : Fin a ↪ Fin (n+(a+r)) :=
  ⟨right n (a+r) ∘ left a r, (right_inj _ _).comp (left_inj _ _)⟩

theorem copy_input (n a r : ℕ) (x : Bits n) (i : Bits a) :
    copyOp (addr n a r) i (ket (join x (zeros (a+r)))) =
      ket (join x (join i (zeros r))) := by sorry

section Count
open BinaryQFT (number number_cons number_lt)
theorem number_bit {b : ℕ} (x : Bits b) (i : Fin b) :
    (number x).testBit i.val = x i := by sorry

def bitvec (b : ℕ) : Bits b ≃ BitVec b where
  toFun x := BitVec.ofNat b (number x)
  invFun := code
  left_inv x := by
    funext i
    change (BitVec.ofNat b (number x)).toNat.testBit i.val = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (number_lt x),number_bit]
  right_inv x := by
    apply Encoding.inj
    funext i
    change (BitVec.ofNat b (number (code x : Bits b))).toNat.testBit i.val = code x i
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (number_lt (p:=b) (code x))]
    exact number_bit (b:=b) (code x) i

theorem bitvec_code {b : ℕ} (x : BitVec b) : bitvec b (code x) = x := by sorry

theorem code_bitvec {b : ℕ} (x : Bits b) : code (bitvec b x) = x := by sorry

theorem bitvec_toNat {b : ℕ} (x : Bits b) : (bitvec b x).toNat = number x := by sorry

end Count

open MPSControl
variable {b : ℕ}

theorem code_pack {X I : Type} [Encoding X] [Encoding I] (x : X) (i : I) :
    code (x,i) = pack (flat (width X) (width I)) (code i) (code x) := by sorry

theorem set_bits (s : Finset (Fin a)) :
    ∃ c : Circuit a, c.length ≤ s.card ∧
      run c (ket (zeros a)) = ket (fun i => decide (i ∈ s)) := by sorry

theorem set_bits_all (v : Bits a) :
    ∃ c : Circuit a, c.length ≤ a ∧ run c (ket (zeros a)) = ket v := by sorry

def layout (m b a : ℕ) : Layout (m+(b+a)) (a+b) m :=
  ((Equiv.sumCongr ((flat a b).symm.trans (turn (flat b a))) (Equiv.refl (Fin m)))).trans
    (turn (flat m (b+a)))

theorem layout_pack (x : Bits m) (i : Bits b) (z : Bits a) :
    pack (layout m b a) x (join z i) = join x (join i z) := by sorry

theorem lookup (m : ℕ) (f : Bits b → Bits a) :
    ∃ C : Circuit (m+(b+a)), C.length ≤ 2^b * (18*(b+2)^4*a) ∧
      ∀ (x : Bits m) (i : Bits b), run C (ket (join x (join i (zeros a)))) =
        ket (join x (join i (f i))) := by sorry

def branch (i : Bits a) : Space m →ₗ[ℂ] Space (m+a) where
  toFun v := (split (flat m a)).symm (PiLp.single 2 i v)
  map_add' x y := by rw [PiLp.single_add, map_add]
  map_smul' c x := by
    rw [RingHom.id_apply,← map_smul]
    apply congrArg
    apply PiLp.ext
    intro j
    by_cases h : j = i <;> simp [h]

theorem branch_at (i j : Bits a) (v : Space m) :
    split (flat m a) (branch i v) j = if j = i then v else 0 := by sorry

theorem branch_ket (i : Bits a) (x : Bits m) :
    branch i (ket x) = ket (join x i) := by sorry

theorem branch_action (R : Bits a → UnitaryOn m) (i : Bits a) (v : Space m) :
    multiplex (flat m a) R (branch i v) = branch i (R i v) := by sorry

theorem loaded_clean (v : Bits (b+a) → Space m) (α : Space b) :
    loaded v (clean b a α) =
      ∑ i : Bits b, α i • branch (join i (zeros a)) (v (join i (zeros a))) := by sorry

theorem wrap (f : Bits b → Bits a) (R : Bits (b+a) → UnitaryOn m)
    (c : Circuit (m+(b+a))) (h : run c = multiplex (flat m (b+a)) R) :
    ∃ c' : Circuit (m+(b+a)), c'.length ≤ c.length + 2 * (2^b * (18*(b+2)^4*a)) ∧
      ∀ α : Space b, run c' (start m (clean b a α)) =
        loaded (fun t => R (pack (flat b a) (f ((splitBits (flat b a) t).2))
          ((splitBits (flat b a) t).2)) (ket (zeros m))) (clean b a α) := by sorry

end FourierSchur.GridFlagAux

end
end

-- Occupation Preparation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix E.1. Coherent occupation-state preparation

The final estimate holds in the norm of the physical register for all
control amplitudes. The gate count is polynomial in κ and J. For fixed
polynomial cutoffs on J the dependence is bounded by J times a polynomial
in κ. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Real
namespace FourierSchur.OccupationPreparation
open FourierSchur.Model FourierSchur.MPSCoordinates FourierSchur.MPSControl
open FourierSchur.Grid FourierSchur.GridGaussian FourierSchur.GridWindow
open FourierSchur.GaussianPreparation
open FourierSchur.ExactThree (ket zeroBits)

def step (κ : ℕ) := spacing (2^(2*κ))

def family (κ a : ℕ) (i : Bits a) := occupationState κ (BinaryQFT.number i)

def Fits (κ J : ℕ) : Prop := κ * (J:ℝ) + step κ ≤ π / step κ

theorem positive_step (κ : ℕ) : 0 < step κ := by sorry

theorem deficit (κ u : ℕ) (hκ : 2 ≤ κ) :
    |1 - ‖occupationState κ u‖| ≤ 40 * step κ ^ 2 * ((u:ℝ)+1) := by sorry

theorem prepare (κ u : ℕ) (hκ : 2 ≤ κ) :
    ∃ c : Circuit (2*κ+2*κ), c.length ≤ occupationCost κ u ∧
      ‖run c (ket (zeroBits (2*κ+2*κ))) - occupationState κ u‖ ≤
        2 * step κ + 40 * step κ ^ 2 * ((u:ℝ)+1) := by sorry

theorem cost_mono (κ : ℕ) : Monotone (occupationCost κ) := by sorry

theorem coherent (κ a : ℕ) (hκ : 2 ≤ κ) :
    ∃ c : Circuit (2*κ+2*κ+a), c.length ≤ 2^a * (18*(a+2)^4*occupationCost κ (2^a)) ∧
      ∀ α : Space a,
        ‖run c (start (2*κ+2*κ) α) - loaded (family κ a) α‖ ≤
          (2*step κ + 40*step κ^2*(2:ℝ)^a) * ‖α‖ := by sorry

theorem scale_bound (κ a : ℕ) (hκ : 2 ≤ κ) (hfit : Fits κ (2^a)) :
    step κ * (2:ℝ)^a ≤ 2 ∧ a ≤ κ+1 := by sorry

/-- On the stated grid the control register is logarithmic in the grid
size and the preparation error is bounded independently of J. -/
theorem dyadic (κ a : ℕ) (hκ : 2 ≤ κ) (hfit : Fits κ (2^a)) :
    ∃ c : Circuit (2*κ+2*κ+a), c.length ≤ 2^a * (18*(κ+3)^4*occupationCost κ (2^a)) ∧
      ∀ α : Space a,
        ‖run c (start (2*κ+2*κ) α) - loaded (family κ a) α‖ ≤ 82*step κ*‖α‖ := by sorry

theorem polynomial_cutoff (κ a r : ℕ) (hκ : 2 ≤ κ) (hfit : Fits κ (2^a)) (hJ : 2^a ≤ κ^r) :
    ∃ c : Circuit (2*κ+2*κ+a), c.length ≤ 2^a * (18*(κ+3)^4*occupationCost κ (κ^r)) ∧
      ∀ α : Space a,
        ‖run c (start (2*κ+2*κ) α) - loaded (family κ a) α‖ ≤ 82*step κ*‖α‖ := by sorry

end FourierSchur.OccupationPreparation

end
end

-- Duhamel Rates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma G.4 for the two ideal evolutions

The amplitude exponent is fixed after b (word charge and generator budget),
m (moment loss per letter) and d (formal radius exponent). The target rate A
only enters the threshold on L.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelRates

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelPower
open FourierSchur.DuhamelRemainder FourierSchur.FreeWords FourierSchur.DuhamelQuartic
open FourierSchur.DuhamelTangent FourierSchur.DuhamelComparison FourierSchur.DuhamelEndpoint
open FourierSchur.DuhamelBudget FourierSchur.DuhamelLinear Set

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Y : ι → End E} (F : Flow Y) {L : ℕ} {s Z A : ℝ}

section
open Finset
variable {X : ι → End E} {G : Flow X} {N : ℕ} {τ W M K ρ r : ℝ}

/-- The constant degree-four branch. The ideal path is parameterized
by physical time, and the amplitude enters as its fourth power. -/
theorem quartic_transfer_local (hL : 4 ≤ L) (hW : 0 ≤ W) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hρ : 0 < ρ) (hm : M ≤ K*ρ) (hs : |s| * K ≤ r) (hr : r*L ≤ 1)
    (hz : 2*W*(20+1) ≤ Real.exp (Z*L)) (hA : r ≤ Real.exp (-A-Z))
    (w : Word ι) (hw : w.length ≤ N) (hc : charge id w * M ≤ K)
    (ht : |s| * charge id w ≤ τ)
    (P : LieForm ι 4) (hb : 4 * ρ^4 * mass (P.value letter) ≤ 1/3)
    (he : weight L ρ (series w - ideal (P.value letter)) ≤ 1/4)
    (hmass : weight L ρ (series w - ideal (P.value letter)) ≤ r^L)
    (y : ℝ → E)
    (hy : ∀ u, |u| ≤ |s| → HasDerivAt y (P.value X (y (u^4))) (u^4))
    (h : ∀ u, |u| ≤ |s| → Moment G L N τ W M u (y (u^4))) :
    ‖evolve G w s (y 0) - y (s^4)‖ ≤ Real.exp (-A*L) := by sorry

end

theorem lemma_G_4_quartic (b m d : ℕ) (hl : 4 ≤ L)
    (ha : Real.exp (A+(Z+11)) ≤ L)
    (hs : |s| ≤ ((L:ℝ)^(b+d+3+m+2))⁻¹)
    (w : Word ι) (hw : w.length ≤ L^b) (hc : charge id w ≤ (L:ℝ)^b)
    (P : LieForm ι 4) (hP : mass (P.value letter) ≤ (L:ℝ)^b)
    (he : weight L ((L:ℝ)^d)⁻¹ (series w - ideal (P.value letter)) ≤ ((L:ℝ)^(2*L))⁻¹)
    (y : ℝ → E) (hy : ∀ u, |u| ≤ |s| → HasDerivAt y (P.value Y (y (u^4))) (u^4))
    (h : ∀ u, |u| ≤ |s| → Moment F L (L^b) ((L:ℝ)^m)⁻¹
      (Real.exp (Z*L)) ((L:ℝ)^m) u (y (u^4))) :
    ‖evolve F w s (y 0) - y (s^4)‖ ≤ Real.exp (-A*L) := by sorry

/-- The ideal ODE in the actual truncated free word algebra, at unit
amplitude. For differentiability we use the norm of the smaller radius. -/
def FormalSolution {ρ : ℝ} (hρ : 0 < ρ) (w : ℝ → Word ι) (f : ℝ → Jet ι L) : Prop :=
  letI := jetNormedRing ι L hρ
  letI := jetNormedAlgebra ι L hρ
  f 0 = 1 ∧ ContinuousOn f (Icc 0 1) ∧
    ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt f (cut L (linear generator (w t)) * f t) t

theorem lemma_G_4_linear (b m d : ℕ) (hl : 4 ≤ L)
    (ha : Real.exp (A+(Z+11)) ≤ L)
    (hs : |s| ≤ ((L:ℝ)^(b+d+3+m+2))⁻¹)
    (a : Word ι) (hc : charge id a ≤ (L:ℝ)^b)
    (w : ℝ → Word ι) (hw : ∀ t ∈ Ico (0:ℝ) 1, charge id (w t) ≤ (L:ℝ)^b)
    (y : ℝ → E) (cy : ContinuousOn y (Icc 0 1))
    (hy : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt y (s • linear Y (w t) (y t)) t)
    (f : ℝ → Jet ι L) (hf : FormalSolution (show 0 < ((L:ℝ)^(b+d+3))⁻¹ by
      have : 0 < L := by omega
      positivity) w f)
    (he : jetMass ((L:ℝ)^d)⁻¹ (cut L (series a) - f 1) ≤ ((L:ℝ)^(2*L))⁻¹)
    (hv : ‖y 0‖ = 1) (h : Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m)) :
    ‖evolve F a s (y 0) - y 1‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.DuhamelRates

end
end

-- Free Words Accuracy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Appendix G. Accuracy of Algorithm G.1 in the weighted free word norm

This is the reduction from the pointwise endpoint Taylor estimates to
the exact formal-accuracy hypothesis in Lemma G.4. The schedule is implemented
in `Pulse.pulseWord`.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

open PowerSeries Pulse DuhamelPower

variable {ι : Type*} {L N D B c : ℕ} {ρ z ν M K C₀ : ℝ}

/-- Cancellation of the common evolution over the negative time interval. -/
theorem cancel_negative {a b : PowerSeries (Jet ι L)} (U : Series ι)
    (hb : AllOrder 1 (1-b)) (h : constantCoeff a = cut L U * constantCoeff b) :
    constantCoeff (a*geometric L b) = cut L U := by sorry

/-- The algorithm's actual pulse series, in chronological order for G.4. -/
theorem formal_accuracy {k : ℕ} (hρ : 0 < ρ) (hL : 4 ≤ L)
    (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hK : 0 ≤ K) (hC : 0 ≤ C₀) (hz : 0 < z) (hz' : z ≤ 1) (hzρ : z ≤ ρ)
    (hM : 0 ≤ M) (hs : ρ*M ≤ 1/8) {a b : PowerSeries (Jet ι L)}
    (h₁ : Bounded N a) (h₀ : Bounded N b)
    (hA : ∀ j ≤ N, Majorized M j (coeff j (1-a)))
    (hB : ∀ j ≤ N, Majorized M j (coeff j (1-b)))
    (S : Seed ι) (E₁ E₀ : ℕ → ℕ → Jet ι L)
    (hl₁ : GridLocal hρ N k z ν K C₀ a (table S L k ν z 1) E₁)
    (hl₀ : GridLocal hρ N k z ν K C₀ b (table S L k ν z 0) E₀)
    (U : Series ι) (hU : constantCoeff a = cut L U * constantCoeff b)
    (hsmall : 16 * localError L K C₀ z ≤ 1/6) :
    weight L ρ (series (pulseWord S L k ν z).reverse - U) ≤
      extrapolationError L ρ z (16 * localError L K C₀ z) := by sorry

/-- The threshold L^(-2L) of Lemma G.4. No bound on an assembled grid
or its inverse is an input. The local translation constant may be as
large as L^(cL)/(4 exp(4K)). -/
theorem formal_threshold {k : ℕ} (hL : 4 ≤ L) (hD : D+5 ≤ B) (hc : c+13 ≤ B)
    (hρ : 0 < ((L : ℝ)^D)⁻¹)
    (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hK : 0 ≤ K) (hC : 0 ≤ C₀) (hm : 4*Real.exp (4*K)*C₀ ≤ (L : ℝ)^(c*L))
    (hM : 0 ≤ M) (hs : ((L : ℝ)^D)⁻¹*M ≤ 1/8) {a b : PowerSeries (Jet ι L)}
    (h₁ : Bounded N a) (h₀ : Bounded N b)
    (hA : ∀ j ≤ N, Majorized M j (coeff j (1-a)))
    (hB : ∀ j ≤ N, Majorized M j (coeff j (1-b)))
    (S : Seed ι) (E₁ E₀ : ℕ → ℕ → Jet ι L)
    (hl₁ : GridLocal hρ N k ((L : ℝ)^B)⁻¹ ν K C₀ a (table S L k ν ((L : ℝ)^B)⁻¹ 1) E₁)
    (hl₀ : GridLocal hρ N k ((L : ℝ)^B)⁻¹ ν K C₀ b (table S L k ν ((L : ℝ)^B)⁻¹ 0) E₀)
    (U : Series ι) (hU : constantCoeff a = cut L U * constantCoeff b) :
    weight L ((L : ℝ)^D)⁻¹ (series (pulseWord S L k ν ((L : ℝ)^B)⁻¹).reverse - U) ≤
      ((L : ℝ)^(2*L))⁻¹ := by sorry

end FourierSchur.FreeWords

end
end

-- Grid Seed Lead
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.3. Exact first term of a compiled group commutator

The formal variable records word length. No generators or coefficients
commute with one another. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSeed
open Pulse FreeWords DuhamelSeries DuhamelPower DuhamelJet PowerSeries

variable {ι R : Type*} [Ring R] {n m : ℕ}

/-- A series starting with one and a designated homogeneous term. -/
def Lead (p : PowerSeries R) (n : ℕ) (a : R) : Prop :=
  constantCoeff p = 1 ∧ ∃ f, p-1 = X^n*f ∧ constantCoeff f = a

theorem lead_one (n : ℕ) : Lead (1 : PowerSeries R) n 0 := by sorry

theorem Lead.early {p : PowerSeries R} {a : R} (h : Lead p n a) (hm : m < n) :
    coeff m (p-1) = 0 := by sorry

theorem Lead.term {p : PowerSeries R} {a : R} (h : Lead p n a) (hn : 0 < n) :
    coeff n p = a := by sorry

theorem Lead.mul {p q : PowerSeries R} {a b : R} (h : Lead p n a) (g : Lead q n b) :
    Lead (p*q) n (a+b) := by sorry

theorem inv_head (p : (PowerSeries R)ˣ) (h : constantCoeff (p : PowerSeries R) = 1) :
    constantCoeff (p⁻¹ : (PowerSeries R)ˣ).val = 1 := by sorry

theorem Lead.comm (p q : (PowerSeries R)ˣ) {a b : R}
    (h : Lead (p : PowerSeries R) n a) (g : Lead (q : PowerSeries R) m b) :
    Lead (↑p * ↑q * ↑p⁻¹ * ↑q⁻¹ : PowerSeries R) (n+m) (a*b-b*a) := by sorry

def unit (i : ι) (b : ℝ) : (Series ι)ˣ where
  val := pulseSeries i b
  inv := pulseSeries i (-b)
  val_inv := pulse_inverse _ _
  inv_val := by simpa only [neg_neg] using pulse_inverse i (-b)

theorem unit_neg (i : ι) (b : ℝ) : unit i (-b) = (unit i b)⁻¹ := by sorry

theorem unit_one (i : ι) (b : ℝ) : Lead (unit i b : Series ι) 1 ((b:ℂ) • letter i) := by sorry

theorem run_series (v : Word ι) :
    (↑(run unit v) : Series ι) = series v.reverse := by sorry

end FourierSchur.GridSeed

end
end

-- Finite Shears
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix E.3, finite modular implementation and uniform approximation

The permutation acts on all codes. Its pullback uses the inverse
substitutions in reverse order. Array coordinates are (column, letter).
The finite L² error estimate allows any finite superposition in the
total-degree cutoff on both arrays and therefore includes a vacuum
second register.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.FiniteShears

open Matrix Finset ShearGradient ShearTranslation ShearCells ModularShear ThreeModular
open ShearDisplacement
open scoped Matrix.Norms.L2Operator Real

variable {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]

abbrev Signals (I : Type*) := (I × I) ⊕ (I × I)

theorem conjugate_norm (D : Matrix I I ℂ) : ‖D.map star‖ ≤ ‖D‖ := by sorry

theorem conjugate_error (A U : Matrix I I ℂ) :
    ‖-(A.map star) - -(U.map star)‖ ≤ ‖A - U‖ := by sorry

theorem transpose_error (A U : Matrix I I ℂ) : ‖Aᵀ - Uᵀ‖ ≤ ‖A - U‖ := by sorry

theorem neg_conjugate_unitary {U : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ) :
    -(U.map star) ∈ unitaryGroup I ℂ := by sorry

def rows (U : Matrix I I ℂ) : ThreeModular.Map (I × I) where
  toFun z ri := (U *ᵥ (fun j => z (ri.1,j))) ri.2
  map_add' z w := by
    funext ri
    exact congrFun (mulVec_add U (fun j => z (ri.1,j)) (fun j => w (ri.1,j))) ri.2
  map_smul' c z := by
    funext ri
    exact congrFun (mulVec_smul U c (fun j => z (ri.1,j))) ri.2

theorem rows_unitary {U : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ) (z : I × I → ℂ) :
    size (rows U z) = size z := by sorry

theorem inverse_rows {U : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ) (p : Pair (I × I)) :
    chain (rows (-(U.map star))) (rows Uᵀ) (join p) =
      join (rows Uᵀ p.1, -(rows (U.map star) p.2)) := by sorry

def digits (h : ℝ) (z : ℂ) : ℤ × ℤ :=
  (round (z / (h:ℂ)).re, round (z / (h:ℂ)).im)

theorem digits_value (h : ℝ) (z : ℂ) :
    Complex.mk ((digits h z).1 * h) ((digits h z).2 * h) = shift h z := by sorry

def displacement (N : ℕ) (A : Matrix I I ℂ) (k : Code N (I × I)) : Delta (I × I) :=
  fun i => digits (Grid.spacing N) (rows A (position ∘ k) i)

def deviation (h a : ℝ) := 3 * (2 + (2 * π) ^ 2) * (a * h) ^ 2

theorem accurate (hN : Even N) {U A : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ)
    (ha : ‖A - U‖ ≤ Grid.spacing N ^ 2) :
    Accurate (rows U) (displacement N A) (deviation (Grid.spacing N) (Fintype.card I)) := by sorry

def finitePermutation (N : ℕ) (A : Matrix I I ℂ) : Equiv.Perm (Point N (I × I)) :=
  (action (displacement N (-(A.map star))) (displacement N Aᵀ)).symm

def ideal (U : Matrix I I ℂ) (s : Finset (Signals I → ℕ))
    (x : (Signals I → ℕ) → ℂ) (p : Pair (I × I)) : ℂ :=
  wave s x (join (rows Uᵀ p.1, -(rows (U.map star) p.2)))

def input (s : Finset (Signals I → ℕ)) (x : (Signals I → ℕ) → ℂ) (p : Pair (I × I)) : ℂ :=
  wave s x (join p)

def squaredBound (a l : ℕ) (h : ℝ) : ℝ :=
  total h (deviation h a) ((2:ℝ) * a^2 + l)

theorem permutation_norm (A : Matrix I I ℂ) (f : Point N (I × I) → ℂ) :
    ∑ p, ‖f ((finitePermutation N A).symm p)‖ ^ 2 = ∑ p, ‖f p‖ ^ 2 := by sorry

theorem supplied (hn : 4 ≤ N) (he : Even N) {U A : Matrix I I ℂ}
    (hu : U ∈ unitaryGroup I ℂ) (ha : ‖A - U‖ ≤ Grid.spacing N ^ 2)
    (s : Finset (Signals I → ℕ)) (x : (Signals I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l) :
    ∑ p, ‖amplitude ((finitePermutation N A).symm p) (input s x) -
      amplitude p (ideal U s x)‖ ^ 2 ≤ squaredBound (Fintype.card I) l (Grid.spacing N) := by sorry

theorem lemma_E_3 [Nonempty I] {κ : ℕ} (hκ : 2 ≤ κ)
    (H : Matrix I I ℂ) (hH : IsSelfAdjoint H) (hm : ‖H‖ ≤ 1)
    (s : Finset (Signals I → ℕ)) (x : (Signals I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l) :
    ∑ p, ‖amplitude ((finitePermutation (2 ^ (2*κ)) (RoundedTaylor.control κ H)).symm p)
      (input s x) - amplitude p (ideal (NormedSpace.exp (Complex.I • H)) s x)‖ ^ 2 ≤
      squaredBound (Fintype.card I) l (Grid.spacing (2 ^ (2*κ))) := by sorry

end FourierSchur.FiniteShears

end
end

-- Design Interval Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Restriction of balanced tensor powers to an active wire set -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.DesignInterval
open Model Control
open MPSCoordinates (index)
open DesignWalk (asMatrix rep)
open scoped Classical

variable {t n k a : ℕ}

theorem split_single (e : Layout n k a) (r s : Bits a) (q : Bits k) :
    split e (EuclideanSpace.single (pack e s q) 1) r =
    if r = s then EuclideanSpace.single q 1 else 0 := by sorry

theorem entry (e : Layout n k a) (V : UnitaryOn k)
    (p q : Fin (2^k)) (r s : Fin (2^a)) :
    (asMatrix n (extend e V)).val ((bitBlock e).symm (p,r)) ((bitBlock e).symm (q,s)) =
      if r = s then (asMatrix k V).val p q else 0 := by sorry

theorem balanced (e : Layout n k a) (V : UnitaryOn k) (i j : Ix t k) (r s : Ix t a) :
    Haar.balanced ((block t e).symm (i,r)).1 ((block t e).symm (i,r)).2
      ((block t e).symm (j,s)).1 ((block t e).symm (j,s)).2 (asMatrix n (extend e V)) =
      if r = s then Haar.balanced i.1 i.2 j.1 j.2 (asMatrix k V) else 0 := by sorry

theorem slice_rep (e : Layout n k a) (V : UnitaryOn k) (x : Vec t n) (r : Ix t a) :
    slice (block t e) r (rep t (2^n) (asMatrix n (extend e V)) x) =
      rep t (2^k) (asMatrix k V) (slice (block t e) r x) := by sorry

end FourierSchur.DesignInterval

end
end

-- Design Triple Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. The two bracketings of three adjacent intervals

Every positive and conjugate copy uses the same physical bit order.
The prefix first and suffix first decompositions therefore produce
identical triples, even for empty end blocks.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.DesignTriple
open DesignInterval Model
open MPSCoordinates (index)

variable {t n p q k l m : ℕ}

def front (h : k + l = n) : Layout n k l :=
  finSumFinEquiv.trans (finCongr h)

def back (h : k + l = n) : Layout n l k :=
  (Equiv.sumComm _ _).trans (front h)

theorem front_left (h : k + l = n) (i : Fin k) :
    (front h (.inl i)).val = i.val := by sorry

theorem front_right (h : k + l = n) (i : Fin l) :
    (front h (.inr i)).val = k + i.val := by sorry

theorem back_left (h : k + l = n) (i : Fin l) :
    (back h (.inl i)).val = k + i.val := by sorry

theorem back_right (h : k + l = n) (i : Fin k) :
    (back h (.inr i)).val = i.val := by sorry

variable (hp : k + l = p) (hq : l + m = q) (ha : p + m = n) (hb : k + q = n)

theorem first_bit (hp : k + l = p) (ha : p + m = n) (hb : k + q = n)
    (x : Fin (2^n)) :
    (bitBlock (front hp) (bitBlock (front ha) x).1).1 = (bitBlock (back hb) x).2 := by sorry

theorem middle_bit (x : Fin (2^n)) :
    (bitBlock (front hp) (bitBlock (front ha) x).1).2 =
      (bitBlock (front hq) (bitBlock (back hb) x).1).1 := by sorry

theorem last_bit (hq : l + m = q) (ha : p + m = n) (hb : k + q = n)
    (x : Fin (2^n)) :
    (bitBlock (front ha) x).2 = (bitBlock (front hq) (bitBlock (back hb) x).1).2 := by sorry

def from_left (t : ℕ) (hp : k + l = p) (ha : p + m = n) :
    Ix t n ≃ Ix t k × Ix t l × Ix t m :=
  (block t (front ha)).trans ((Equiv.prodCongr (block t (front hp)) (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _))

def from_right (t : ℕ) (hq : l + m = q) (hb : k + q = n) :
    Ix t n ≃ Ix t k × Ix t l × Ix t m :=
  (block t (back hb)).trans ((Equiv.prodComm _ _).trans
    (Equiv.prodCongr (Equiv.refl _) (block t (front hq))))

theorem coincide (t : ℕ) :
    from_left t hp ha = from_right t hq hb := by sorry

theorem left_symm (hp : k + l = p) (ha : p + m = n)
    (A : Ix t k) (B : Ix t l) (C : Ix t m) :
    (from_left t hp ha).symm (A,B,C) =
      (block t (front ha)).symm ((block t (front hp)).symm (A,B),C) := by sorry

theorem right_symm (hq : l + m = q) (hb : k + q = n)
    (A : Ix t k) (B : Ix t l) (C : Ix t m) :
    (from_right t hq hb).symm (A,B,C) =
      (block t (back hb)).symm ((block t (front hq)).symm (B,C),A) := by sorry

end FourierSchur.DesignTriple

end
end

-- Design Walk
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. From the comparison inequality to the entrywise design estimate -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.DesignWalk
open Model (UnitaryOn)
open MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator Classical
attribute [local instance] Haar.compact_group Haar.groupMeasurable Haar.groupBorel
  Haar.probability Haar.left_invariant

theorem projection_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K L : Submodule ℂ E} [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (h : K = L) :
    K.starProjection = L.starProjection := by sorry

variable {I : Type} [Fintype I] [Nonempty I] {b : ℕ}

theorem balanced_estimate (S : I → UnitaryOn b) (t n : ℕ) (C δ : ℝ)
    (hc : 1 ≤ C) (h : Comparison (qubit t b) S C)
    (hn : 2*C*Fintype.card I * Real.log (1/δ) ≤ n) (hd : 0 < δ)
    (i j : Ind t (2^b)) :
    ‖(∑ k, ((design S n).p k : ℂ) *
      Haar.balanced i.1 i.2 j.1 j.2 ((design S n).U k)) -
      (∫ U, Haar.balanced i.1 i.2 j.1 j.2 U ∂Haar.measure (2^b))‖ ≤ δ := by sorry

theorem lemma_7_3_comparison (S : I → UnitaryOn b) (T n : ℕ) (C δ : ℝ)
    (hc : 1 ≤ C) (h : ∀ t, t ≤ T → Comparison (qubit t b) S C)
    (hn : 2*C*Fintype.card I * Real.log (1/δ) ≤ n) (hd : 0 < δ) :
    (design S n).Good T δ := by sorry

theorem lemma_7_3_positive (S : I → UnitaryOn b) (T n : ℕ) (C δ : ℝ)
    (hc : 1 ≤ C) (h : ∀ t, 1 ≤ t → t ≤ T → Comparison (qubit t b) S C)
    (hn : 2*C*Fintype.card I * Real.log (1/δ) ≤ n) (hd : 0 < δ) :
    (design S n).Good T δ := by sorry

/-- Direct corollary on a short chain. The comparison version above also
applies after the chain-length recursion. -/
theorem net_design (S : I → UnitaryOn b) (T n K : ℕ) (δ : ℝ) (hk : 1 ≤ K)
    (hinv : InverseClosed S) (h : ∀ t, 1 ≤ t → t ≤ T → EvenNet (qubit t b) S K)
    (hn : 32*(K:ℝ)^2*Fintype.card I * Real.log (1/δ) ≤ n) (hd : 0 < δ) :
    (design S n).Good T δ := by sorry

end FourierSchur.DesignWalk

end
end
