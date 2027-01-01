import Reference.Interactions.PhaseLogCalls
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import Reference.Fourier.BinaryTransform
import Reference.Synthesis.DenseLibrary
import Reference.HarmonicAnalysis.HermiteState
import Reference.Fourier.DiscreteKernel
import Mathlib.Data.Matrix.Block
import Reference.CircuitPrimitives.CFourBlocks
import Mathlib.Data.Finset.Sort
import Reference.HarmonicAnalysis.Oscillator
import Mathlib.Data.Nat.Factorial.Basic
import Reference.RepresentationTheory.TableauTransposition
import Reference.Foundations.GateBounds
import Reference.QueryCircuits.QueryKeyBase
import Reference.Uniformity.GeneratedCircuits

-- Exterior Power Moment Array
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The logarithmic rewriting of the determinant moment generating
function. The trace-log is the sum of scalar logarithms with algebraic
multiplicity. Every principal minor is nonzero near the origin. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.ExteriorPowerMoment.Minor
open Matrix Finset Filter
open scoped Classical Matrix.Norms.L2Operator Topology
variable {r d : ℕ} {G : Type} [Fintype G] [DecidableEq G]

def traceLog (A : Mat r) : ℂ := (A.charpoly.roots.map Complex.log).sum

theorem exp_sum_logs (s : Multiset ℂ) (h : s.prod ≠ 0) :
    Complex.exp (s.map Complex.log).sum = s.prod := by sorry

theorem exp_traceLog (A : Mat r) (h : A.det ≠ 0) : Complex.exp (traceLog A) = A.det := by sorry

def logarithmic (f : Fin r → Fin d) (U : G → Mat d) : ℂ :=
  Complex.exp ((r : ℂ) * ∑ g, traceLog ((U g).submatrix f f))

def Regular (f : Fin r → Fin d) (U : G → Mat d) : Prop :=
  ∀ g, ((U g).submatrix f f).det ≠ 0

omit [DecidableEq G] in
theorem logarithmic_eq (f : Fin r → Fin d) {U : G → Mat d} (h : Regular f U) :
    logarithmic f U = character f U := by sorry

omit [Fintype G] [DecidableEq G] in
theorem one_regular (f : Fin r → Fin d) (hf : Function.Injective f) :
    Regular f (1 : G → Mat d) := by sorry

theorem open_regular (f : Fin r → Fin d) {U : G → Mat d} (h : Regular f U)
    (w : ℂ) (e : Label G d) : ∀ᶠ t in 𝓝 (0:ℂ), Regular f (vary w e U t) := by sorry

theorem mixed_local (f : Fin r → Fin d) {U : G → Mat d} (h : Regular f U)
    (w : ℂ) (L : List (Label G d)) (F H : (G → Mat d) → ℂ)
    (he : ∀ V, Regular f V → F V = H V) : mixed w L F U = mixed w L H U := by sorry

theorem logarithmic_coefficient (f : Fin r → Fin d) (hf : Function.Injective f)
    (w : ℂ) (L : List (Label G d)) :
    mixed w L (logarithmic f) 1 = mixed w L (character f) 1 := by sorry

end FourierSchur.ExteriorPowerMoment.Minor

end
end

-- Exterior Power Moment Port
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Embedding a normalized auxiliary wavefunction on the word register
carrying both the data and the physical auxiliary sites. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.ExteriorPowerMoment.Port
open Finset
open scoped Classical
variable {G W : Type} [Fintype G] [DecidableEq G] [Fintype W] [DecidableEq W] {r : ℕ}

abbrev Addresses (W G : Type) (r : ℕ) := W ⊕ (G × Fin (r*r))
abbrev Letters (G : Type) (r : ℕ) := G × Fin (r+r)
abbrev Basis (G : Type) (r : ℕ) := G × Fin (r*r) → Fin (r+r)
abbrev H (G : Type) [Fintype G] [DecidableEq G] (r : ℕ) :=
  Minor.State G (r*r) (r+r)
abbrev Joint (W G : Type) [Fintype G] [DecidableEq G] [Fintype W] [DecidableEq W]
    (r : ℕ) := EuclideanSpace ℂ (Addresses W G r → Letters G r)
abbrev JointWord (W G : Type) (r : ℕ) := Addresses W G r → Letters G r

def tag (w : W → Letters G r) (x : Basis G r) : JointWord W G r :=
  Sum.elim w (fun gp => (gp.1,x gp))

def read (z : JointWord W G r) : Basis G r := fun gp => (z (.inr gp)).2

omit [Fintype G] [DecidableEq G] [Fintype W] [DecidableEq W] in
theorem read_tag (w : W → Letters G r) (x : Basis G r) : read (tag w x) = x := by sorry

omit [Fintype G] [DecidableEq G] [Fintype W] [DecidableEq W] in
theorem tag_injective (w : W → Letters G r) : Function.Injective (tag w) := by sorry

omit [Fintype G] [Fintype W] in
theorem tag_update (w : W → Letters G r) (x : Basis G r) (g : G)
    (p : Fin (r*r)) (i : Fin (r+r)) :
    Function.update (tag w x) (.inr (g,p)) (g,i) =
      tag w (Function.update x (g,p) i) := by sorry

def inject (V : H G r) (w : W → Letters G r) : Joint W G r :=
  WithLp.toLp 2 fun z => if tag w (read z) = z then V (read z) else 0

def slice (w : W → Letters G r) (F : Joint W G r) : H G r :=
  WithLp.toLp 2 fun x => F (tag w x)

variable (V : H G r)

theorem slice_vacuum (w : W → Letters G r) : slice w (inject V w) = V := by sorry

theorem inner_slice (w : W → Letters G r) (F : Joint W G r) :
    inner ℂ (inject V w) F = inner ℂ V (slice w F) := by sorry

theorem inject_norm (w : W → Letters G r) : ‖inject V w‖^2 = ‖V‖^2 := by sorry

abbrev JointOp (W G : Type) [Fintype G] [DecidableEq G] [Fintype W] [DecidableEq W]
    (r : ℕ) := Joint W G r →L[ℂ] Joint W G r

def Entries (z : ℂ) (T : Minor.Label G (r+r) → JointOp W G r) : Prop :=
  ∀ (g : G) (i j : Fin (r+r)) (F : Joint W G r) (x : JointWord W G r),
    T (g,i,j) F x = z * ∑ p, if x (.inr (g,p)) = (g,i)
      then F (Function.update x (.inr (g,p)) (g,j)) else 0

variable {z : ℂ} {T : Minor.Label G (r+r) → Minor.Operator G (r*r) (r+r)}
    {U : Minor.Label G (r+r) → JointOp W G r}

theorem slice_gate (hT : Minor.Entries z T) (hU : Entries z U)
    (w : W → Letters G r) (e : Minor.Label G (r+r)) (F : Joint W G r) :
    slice w (U e F) = T e (slice w F) := by sorry

theorem slice_product (hT : Minor.Entries z T) (hU : Entries z U) (w : W → Letters G r)
    (L : List (Minor.Label G (r+r))) (F : Joint W G r) :
    slice w ((L.map U).prod F) = (L.map T).prod (slice w F) := by sorry

theorem expectation (hT : Minor.Entries z T) (hU : Entries z U) (w : W → Letters G r)
    (L : List (Minor.Label G (r+r))) :
    inner ℂ (inject V w) ((L.map U).prod (inject V w)) =
      inner ℂ V ((L.map T).prod V) := by sorry

end FourierSchur.ExteriorPowerMoment.Port

end
end

-- SK Two
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Balanced commutator for a small diagonal special unitary

The off-diagonal parameters are δ and -i Im(z)/(2δ). The additive
commutator is exactly diag(-i Im(z), i Im(z)). The multiplicative
commutator has this increment evaluated at A⁻¹ B⁻¹ x. Replacing that
input by x costs cubic error, and ignoring Re(z) - 1 costs fourth order.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKTwo
open Model SKTwoRotation
open scoped ComplexConjugate

def skew (t : ℝ) : ℂ := -(t : ℂ) * Complex.I

theorem skew_norm (t : ℝ) : ‖skew t‖ = |t| := by sorry

theorem imaginary_bound {z : ℂ} {δ : ℝ} (he : ‖z - 1‖ ≤ δ^2) : |z.im| ≤ δ^2 := by sorry

theorem radial_bound {z : ℂ} (hz : ‖z‖ = 1) {δ : ℝ} (he : ‖z - 1‖ ≤ δ^2) :
    |1 - z.re| ≤ δ^4 / 2 := by sorry

theorem skew_parameter {z : ℂ} {δ : ℝ} (hd : 0 < δ) (he : ‖z-1‖ ≤ δ^2) :
    ‖skew (z.im / (2*δ))‖ ≤ δ := by sorry

/-- No approximation is made in the additive commutator calculation. -/
theorem additive (s t : ℝ) (hs : ‖(s : ℂ)‖ ≤ 1) (ht : ‖skew t‖ ≤ 1) (y : Space 1) :
    let A := rotation (s : ℂ) hs
    let B := rotation (skew t) ht
    A (B y) lo - B (A y) lo = -(↑(2*s*t) : ℂ) * Complex.I * y lo ∧
    A (B y) hi - B (A y) hi = (↑(2*s*t) : ℂ) * Complex.I * y hi := by sorry

def NearId (A : UnitaryOn 1) (δ : ℝ) : Prop :=
  ∀ x : Space 1, ‖x‖ = 1 → ‖A x - x‖ ≤ 4*δ

theorem near_rotation {u : ℂ} {δ : ℝ} (h : ‖u‖ ≤ δ) (hd' : δ ≤ 1) :
    NearId (rotation u (h.trans hd')) δ := by sorry

theorem near_inverse {A : UnitaryOn 1} {δ : ℝ} (h : NearId A δ) :
    NearId A.symm δ := by sorry

theorem input_error {A B : UnitaryOn 1} {δ : ℝ} (ha : NearId A δ) (hb : NearId B δ)
    (x : Space 1) (hx : ‖x‖ = 1) : ‖A.symm (B.symm x) - x‖ ≤ 8*δ := by sorry

theorem coordinate_error {u v a b : ℂ} {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hu : ‖u‖ ≤ δ^2) (hv : ‖v‖ ≤ 8*δ) (ha : ‖a‖ ≤ δ^4 / 2) (hb : ‖b‖ ≤ 1) :
    ‖u*v + a*b‖ ≤ 9*δ^3 := by sorry

def target (z : ℂ) (x : Space 1) : Space 1 :=
  WithLp.toLp 2 (fun i : Bits 1 => (if i 0 then z else z⁻¹) * x i)

theorem target_lo (z : ℂ) (hz : ‖z‖ = 1) (x : Space 1) :
    target z x lo = ((z.re : ℂ) - (z.im : ℂ) * Complex.I) * x lo := by sorry

theorem target_hi (z : ℂ) (x : Space 1) :
    target z x hi = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) * x hi := by sorry

theorem commutator_error {z : ℂ} (hz : ‖z‖ = 1) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (he : ‖z-1‖ ≤ δ^2) {A B : UnitaryOn 1} (ha : NearId A δ) (hb : NearId B δ)
    (hc : ∀ y : Space 1, A (B y) lo - B (A y) lo = -(z.im : ℂ) * Complex.I * y lo ∧
      A (B y) hi - B (A y) hi = (z.im : ℂ) * Complex.I * y hi)
    (x : Space 1) (hx : ‖x‖ = 1) :
    ‖A (B (A.symm (B.symm x))) - target z x‖ ≤ 18*δ^3 := by sorry

theorem balanced (z : ℂ) (hz : ‖z‖ = 1) (δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (he : ‖z-1‖ ≤ δ^2) :
    ∃ A B : UnitaryOn 1, LinearMap.det A.toLinearEquiv.toLinearMap = 1 ∧
      LinearMap.det B.toLinearEquiv.toLinearMap = 1 ∧
      (∀ x : Space 1, ‖x‖ = 1 → ‖A x - x‖ ≤ 4*δ) ∧
      (∀ x : Space 1, ‖x‖ = 1 → ‖B x - x‖ ≤ 4*δ) ∧
      ∀ x : Space 1, ‖x‖ = 1 → ‖A (B (A.symm (B.symm x))) -
        WithLp.toLp 2 (fun i : Bits 1 => (if i 0 then z else z⁻¹) * x i)‖ ≤ 100*δ^3 := by sorry

end FourierSchur.SKTwo

end
end

-- Fan In Two
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.1 with arbitrary binary truth tables. Expressions are used only to
replace each gate locally. The compiler preserves sharing between gates,
even when a result feeds many subsequent operations. -/

set_option autoImplicit false
open FourierSchur.Model FourierSchur.NandCompiler
namespace FourierSchur.FanInTwo

variable {n m k t u : ℕ}

def liftAddr (a : Wires n k) : Wires (n+1) (k+1) :=
  Fin.cons 0 (Fin.succ ∘ a)

def rewireOp (a : Wires n k) : Op n → Op k
  | .const b => .const b
  | .nand i j => .nand (a i) (a j)

theorem rewireOp_eval (a : Wires n k) (o : Op n) (x : Bits k) :
    (rewireOp a o).eval x = o.eval (x ∘ a) := by sorry

def rewire : {n m t k : ℕ} → Wires n k → Program n m t → Program k m t
  | _,_,_,_, a, .outputs addr => .outputs (a ∘ addr)
  | _,_,_,_, a, .step o p => .step (rewireOp a o) (rewire (liftAddr a) p)

theorem rewire_eval (a : Wires n k) (p : Program n m t) (x : Bits k) :
    (rewire a p).eval x = p.eval (x ∘ a) := by sorry

inductive Expr (n : ℕ) where
  | bit (i : Fin n)
  | const (b : Bool)
  | nand (f g : Expr n)

def Expr.cost : Expr n → ℕ
  | .bit _ => 0
  | .const _ => 1
  | .nand f g => f.cost + g.cost + 1

def Expr.eval : Expr n → Bits n → Bool
  | .bit i, x => x i
  | .const b, _ => b
  | .nand f g, x => !(f.eval x && g.eval x)

def skipTwo (k : ℕ) : Wires (k+1) (k+3) :=
  Fin.cons 0 (fun i => i.succ.succ.succ)

theorem skipTwo_eval (x : Bits k) (a b c : Bool) :
    (Fin.cons c (Fin.cons b (Fin.cons a x)) : Bits (k+3)) ∘ skipTwo k = Fin.cons c x := by sorry

/-- Place a local expression before a continuation that expects its value
as its first input. Old wire addresses are shifted, never recomputed. -/
theorem lower_expr (f : Expr n) (a : Wires n k) (p : Program (k+1) m t) :
    ∃ u, u ≤ t + f.cost ∧ ∃ q : Program k m u,
      ∀ x, q.eval x = p.eval (Fin.cons (f.eval (x ∘ a)) x) := by sorry

def mux (x a b : Expr n) : Expr n :=
  .nand (.nand x a) (.nand (.nand x x) b)

theorem mux_eval (x a b : Expr n) (s : Bits n) :
    (mux x a b).eval s = if x.eval s then a.eval s else b.eval s := by sorry

/-- A fan-in two gate is represented by its exact truth table. The constant
case also covers computations with no input wires. -/
inductive Local (n : ℕ) where
  | const (b : Bool)
  | gate (f : Bool → Bool → Bool) (i j : Fin n)

def Local.eval : Local n → Bits n → Bool
  | .const b, _ => b
  | .gate f i j, x => f (x i) (x j)

def Local.expr : Local n → Expr n
  | .const b => .const b
  | .gate f i j => mux (.bit i)
      (mux (.bit j) (.const (f true true)) (.const (f true false)))
      (mux (.bit j) (.const (f false true)) (.const (f false false)))

theorem Local.cost (o : Local n) : o.expr.cost ≤ 16 := by sorry

theorem Local.correct (o : Local n) (s : Bits n) : o.expr.eval s = o.eval s := by sorry

inductive CircuitDAG : ℕ → ℕ → ℕ → Type where
  | outputs {n m : ℕ} (addr : Fin m → Fin n) : CircuitDAG n m 0
  | step {n m t : ℕ} (o : Local n) (tail : CircuitDAG (n+1) m t) : CircuitDAG n m (t+1)

def CircuitDAG.eval : {n m t : ℕ} → CircuitDAG n m t → Bits n → Bits m
  | _,_,_, .outputs addr, x => x ∘ addr
  | _,_,_, .step o p, x => p.eval (Fin.cons (o.eval x) x)

theorem lower (d : CircuitDAG n m t) :
    ∃ u, u ≤ 16*t ∧ ∃ p : Program n m u, ∀ x, p.eval x = d.eval x := by sorry

theorem reversible (d : CircuitDAG n m t) :
    ∃ u, u ≤ 16*t ∧ ∃ c : Circuit (n+m+u), c.length ≤ 192*t + m ∧
      Bennett.BothWays c (xorPerm d.eval) ∧
      ∀ C : Submodule ℂ (Space (n+m)),
        CleanImplements c C ((quantum (xorPerm d.eval)).toLinearIsometry.comp C.subtypeₗᵢ) 0 := by sorry

theorem bijective (f : Equiv.Perm (Bits n)) (d : CircuitDAG n n t) (e : CircuitDAG n n u)
    (hd : ∀ x, d.eval x = f x) (he : ∀ y, e.eval y = f.symm y) :
    ∃ a, a ≤ n + 16*(t+u) ∧ ∃ c : Circuit (n+a), c.length ≤ 192*(t+u) + 4*n ∧
      Bennett.BothWays c f ∧ ∀ C : Submodule ℂ (Space n),
        CleanImplements c C ((quantum f).toLinearIsometry.comp C.subtypeₗᵢ) 0 := by sorry

end FourierSchur.FanInTwo

end

-- Binary Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # E.1 on physical registers

A grid label occupies arbitrary ordered wires. All remaining qubits
are an untouched coefficient space. The input may be entangled across
these two registers. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

open FourierSchur.Model FourierSchur.BinaryQFT
open SchwartzMap
open scoped Real ComplexConjugate
namespace FourierSchur.BinaryGrid

variable {p n a : ℕ}

/-- Marshal the vector-valued sample array in little-endian binary. -/
def load (e : Layout n p a) (f : ZMod (2^p) → Space a) : Space n :=
  (split e).symm (WithLp.toLp 2 (fun t => encode p (fun i => f i t)))

theorem load_block (e : Layout n p a) (f : ZMod (2^p) → Space a) (t : Bits a) :
    split e (load e f) t = encode p (fun i => f i t) := by sorry

theorem load_distance (e : Layout n p a) (f g : ZMod (2^p) → Space a) :
    ‖load e f - load e g‖ = √(∑ i, ‖f i - g i‖^2) := by sorry

/-- Extend a physical grid transform by the identity on the arbitrary
coefficient space. -/
def circuit (e : Layout n (p+1) a) : Circuit n :=
  Control.place e (gridTransform p)

theorem cost (e : Layout n (p+1) a) : (circuit e).length ≤ (p+1)^2 + 3*(p+1) + 2 := by sorry

theorem action (e : Layout n (p+1) a) (f : ZMod (2^(p+1)) → Space a) :
    run (circuit e) (load e f) = load e (fun i => ∑ j, Grid.gridDFT i j • f j) := by sorry

theorem reverse_action (e : Layout n (p+1) a) (f : ZMod (2^(p+1)) → Space a) :
    run (dagger (circuit e)) (load e f) =
      load e (fun i => ∑ j, conj (Grid.gridDFT j i) • f j) := by sorry

/-- The exact amplitudes on input to the Fourier circuit, prior to charging
any separate state-preparation errors. -/
def samples (e : Layout n p a) (f : ℝ → Space a) : Space n :=
  load e (fun i => Grid.encode (Grid.spacing (2^p)) f (Grid.signed i))

theorem sample_action (e : Layout n (p+1) a) (f : ℝ → Space a) :
    run (circuit e) (samples e f) = load e (Grid.DE f) := by sorry

/-- E.1 for an actual gate list, with the two errors in their original
norms and no dependence on the number of coefficient qubits. -/
theorem physical_error (e : Layout n (p+1) a) (hp : 4 ≤ p+1) (f : 𝓢(ℝ, Space a)) :
    ‖run (circuit e) (samples e f) - samples e (Grid.transform f)‖ +
      √(Grid.energy (⇑f - Grid.projected (2^(p+1)) f)) ≤
    12 * Grid.spacing (2^(p+1)) * (‖f.toLp 2‖ + ‖(Errors.coordinate f).toLp 2‖ +
      ‖(derivCLM ℂ (Space a) f).toLp 2‖) := by sorry

/-- Incoming encoder or arithmetic error is charged once. -/
theorem physical_error_of_input (e : Layout n (p+1) a) (hp : 4 ≤ p+1)
    (f : 𝓢(ℝ, Space a)) (ψ : Space n) :
    ‖run (circuit e) ψ - samples e (Grid.transform f)‖ +
      √(Grid.energy (⇑f - Grid.projected (2^(p+1)) f)) ≤
    ‖ψ - samples e f‖ +
      12 * Grid.spacing (2^(p+1)) * (‖f.toLp 2‖ + ‖(Errors.coordinate f).toLp 2‖ +
        ‖(derivCLM ℂ (Space a) f).toLp 2‖) := by sorry

/-- Circuit, exact action, reverse action and analytic error with the
2κ active qubits of Lemma E.1. The same gate list works for all inputs. -/
theorem finite_grid_transform (κ : ℕ) (hκ : 2 ≤ κ) (e : Layout n (2*κ) a) :
    ∃ c : Circuit n, c.length ≤ 8*κ^2 ∧ (dagger c).length ≤ 8*κ^2 ∧
      (∀ f : ZMod (2^(2*κ)) → Space a,
        run c (load e f) = load e (fun i => ∑ j, Grid.gridDFT i j • f j) ∧
        run (dagger c) (load e f) = load e (fun i => ∑ j, conj (Grid.gridDFT j i) • f j)) ∧
      ∀ f : 𝓢(ℝ, Space a),
        ‖run c (samples e f) - samples e (Grid.transform f)‖ +
          √(Grid.energy (⇑f - Grid.projected (2^(2*κ)) f)) ≤
        12 * Grid.spacing (2^(2*κ)) * (‖f.toLp 2‖ + ‖(Errors.coordinate f).toLp 2‖ +
          ‖(derivCLM ℂ (Space a) f).toLp 2‖) := by sorry

end FourierSchur.BinaryGrid

end
end

-- MPS Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix E.1. Binary matricizations of a finite sample vector -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.MPSCore
open FourierSchur.Model

/-- Column of the matricization at a cut after the first `s` low bits. -/
def cell (f : ℕ → ℂ) (s j : ℕ) : Space s :=
  WithLp.toLp 2 (fun x : Bits s => f (BinaryQFT.number x + 2^s * j))

/-- Every binary matricization has rank at most `D`. -/
def Thin (f : ℕ → ℂ) (n D : ℕ) : Prop :=
  ∀ s ≤ n, ∃ K : Submodule ℂ (Space s), Module.finrank ℂ K ≤ D ∧
    ∀ j < 2^(n-s), cell f s j ∈ K

theorem cell_apply (f : ℕ → ℂ) (s j : ℕ) (x : Bits s) :
    cell f s j x = f (BinaryQFT.number x + 2^s * j) := by sorry

end FourierSchur.MPSCore

end
end

-- Multi Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Ancilla-free, multiply controlled phases

Opposite one-qubit phases are a commutator. Split the controls evenly
between its factors and implement the controlled commutator recursively.
An arbitrary selected scalar phase then needs one such operation per level.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.MultiPhase
open FourierSchur.Model FourierSchur.Control
open FourierSchur.BinaryQFT (hadamard hAct hAct_at oneBit bitEquiv)

variable {n a : ℕ}

/-- The two diagonal entries are r and its inverse. -/
def twist (r : ℂ) (hr : ‖r‖ = 1) : UnitaryOn 1 :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i : Bits 1 =>
    if i 0 then scalar r⁻¹ (by simp [hr]) else scalar r hr)

theorem twist_apply (r : ℂ) (hr : ‖r‖ = 1) (ψ : Space 1) (i : Bits 1) :
    twist r hr ψ i = (if i 0 then r⁻¹ else r) * ψ i := by sorry

def flip : UnitaryOn 1 :=
  hadamard.trans ((twist Complex.I Complex.norm_I).trans hadamard.symm)

theorem flip_apply (ψ : Space 1) (b : Bool) :
    flip ψ (oneBit b) = Complex.I * ψ (oneBit (!b)) := by sorry

theorem flip_relation (r : ℂ) (hr : ‖r‖ = 1) (ψ : Space 1) :
    (twist r hr).symm (flip ψ) = flip (twist r hr ψ) := by sorry

theorem root_phase (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ r*r = z := by sorry

theorem double_twist (z r : ℂ) (hz : ‖z‖ = 1) (hr : ‖r‖ = 1) (he : r*r = z)
    (ψ : Space 1) :
    twist r hr (twist r hr ψ) = twist z hz ψ := by sorry

def Shows (e : Layout n 1 a) (P : Bits a → Bool) (U : UnitaryOn 1) (c : Circuit n) : Prop :=
  ∀ (ψ : Space n) (t : Bits a), split e (run c ψ) t =
    if P t then U (split e ψ t) else split e ψ t

variable {e : Layout n 1 a} {P Q : Bits a → Bool} {U : UnitaryOn 1} {c d : Circuit n}

theorem Shows.reverse (h : Shows e P U c) : Shows e P U.symm (dagger c) := by sorry

theorem shows_flip (h : Shows e P (twist Complex.I Complex.norm_I) c) :
    ∃ d : Circuit n, d.length = c.length+2 ∧ Shows e P flip d := by sorry

def comm (c d : Circuit n) : Circuit n := d ++ dagger c ++ dagger d ++ c

theorem shows_comm (z r : ℂ) (hz : ‖z‖ = 1) (hr : ‖r‖ = 1) (he : r*r = z)
    (hc : Shows e P (twist r hr) c) (hd : Shows e Q flip d) :
    Shows e (fun t => P t && Q t) (twist z hz) (comm c d) := by sorry

def hit (u : Bits a) (L : List (Fin a)) (t : Bits a) : Bool :=
  L.all (fun i => decide (t i = u i))

theorem hit_all (u t : Bits a) : hit u (List.finRange a) t = true ↔ t = u := by sorry

theorem split_budget {m l j : ℕ} (hm : 2 ≤ m) (hl : l = m / 2) (hj : j = m-l) :
    2 * (4 * l^3 + 4 * j^3) + 4 ≤ 4 * m^3 := by sorry

theorem twist_controls (e : Layout n 1 a) (u : Bits a) (L : List (Fin a))
    (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ c : Circuit n, c.length ≤ 4*(max 1 L.length)^3 ∧ Shows e (hit u L) (twist z hz) c := by sorry

theorem pack_swap {k : ℕ} (u : Bits n) (v : Bits k) :
    pack ((Equiv.sumComm _ _).trans (flat n k)) u v = pack (flat n k) v u := by sorry

theorem pack_inj {k : ℕ} (e : Layout n k a) (u v : Bits a) (x y : Bits k) :
    pack e u x = pack e v y ↔ u = v ∧ x = y := by sorry

theorem bit_eq (x y : Bits 1) : x = y ↔ x 0 = y 0 := by sorry

theorem phase_at (z r : ℂ) (hr : ‖r‖ = 1) (he : r*r = z)
    (b w : Bits 1) (x : ℂ) :
    (if b 0 then (if w 0 then r⁻¹ else r)⁻¹ else (if w 0 then r⁻¹ else r)) * (r*x) =
      if b = w then z*x else x := by sorry

/-- A scalar phase on one arbitrary bit string, exact on the entire register. -/
theorem point_phase (n : ℕ) (hn : 0 < n) (u : Bits n) (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ c : Circuit n, c.length ≤ 4*n^4 ∧
      ∀ (ψ : Space n) (i : Bits n), run c ψ i = if i = u then z * ψ i else ψ i := by sorry

end FourierSchur.MultiPhase

end
end

-- C Build Blank Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Direct sums of real systems preserve the Euclidean and inverse
bounds, with independent block sizes and an arbitrary bijective layout. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildBlank
open Interpolation CFourRoute Matrix Finset
variable {m n : ℕ}

variable {X Y K : Type} {V : K → Type} {B : ℝ}

def Bounds [Fintype X] [DecidableEq X] (M : Matrix X X ℝ) (B : ℝ) : Prop :=
  IsUnit M.det ∧ EuclideanLE M B ∧ EuclideanLE M⁻¹ B

theorem rearrange [Fintype X] [Fintype Y] {M : Matrix X X ℝ} (e : Y ≃ X)
    (h : EuclideanLE M B) : EuclideanLE (M.submatrix e e) B := by sorry

theorem rearrange_inv [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {M : Matrix X X ℝ} (e : Y ≃ X) (h : IsUnit M.det) :
    IsUnit (M.submatrix e e).det ∧ (M.submatrix e e)⁻¹ = (M⁻¹).submatrix e e := by sorry

theorem pointwise [Fintype X] {M : Matrix X X ℝ} (h : EuclideanLE M B) (i j : X) :
    |M i j| ≤ B := by sorry

theorem unlayout [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {M : Matrix Y Y ℝ} {D : Matrix X X ℝ} (e : X ≃ Y)
    (he : M.submatrix e e = D) (h : IsUnit D.det) :
    IsUnit M.det ∧ (M⁻¹).submatrix e e = D⁻¹ := by sorry

theorem unbound [Fintype X] [Fintype Y] {M : Matrix Y Y ℝ} {D : Matrix X X ℝ}
    (e : X ≃ Y) (he : M.submatrix e e = D) (h : EuclideanLE D B) :
    EuclideanLE M B := by sorry

end FourierSchur.CBuildBlank

end
end

-- C Four Slots
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4. At most three live intervals per scale. The extra slot stores
the current site until the next step, making all injections site-local. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourSlots
open Interpolation CFourKernel CFourRoute

variable {m L : ℕ} (A : Sites m L)

abbrev Code (L : ℕ) := Option (Fin (L+1) × Fin 3)

def code (L t z : ℕ) (hz : z < t) (ht : t ≤ 2^L) : Code L :=
  some (⟨level L t z,Nat.lt_succ_of_le (level_le _ _ _)⟩,
    ⟨t / 2^(level L t z) - z / 2^(level L t z) - 1,by
      have h := slot_bound hz ht
      dsimp only at h
      omega⟩)

theorem code_eq {t z y : ℕ} {hz : z < t} {hy : y < t} {ht : t ≤ 2^L} :
    code L t z hz ht = code L t y hy ht ↔
    level L t z = level L t y ∧ z/2^(level L t z) = y/2^(level L t z) := by sorry

def slot (b : Bool) (i j : Fin m) : Code L :=
  if h : rank b j < rank b i then
    code L (A.tick b i) (A.tick b j) ((A.monotone b i j).mpr h) (A.cap b i)
  else none

theorem own (b : Bool) (i : Fin m) : slot A b i i = none := by sorry

theorem before {b : Bool} {i j : Fin m} (_h : rank b j ≤ rank b i) :
    slot A b i j ≠ none ↔ rank b j < rank b i := by sorry

theorem coalesce {b : Bool} {i j k l : Fin m} (hk : rank b k ≤ rank b j)
    (hl : rank b l ≤ rank b j) (h : rank b j ≤ rank b i)
    (he : slot A b j k = slot A b j l) :
    slot A b i k = slot A b i l := by sorry

def rep (b : Bool) (i : Fin m) (s : Code L) : Fin m :=
  if h : ∃ j, rank b j ≤ rank b i ∧ slot A b i j = s then Classical.choose h else i

theorem rep_le (b : Bool) (i : Fin m) (s : Code L) :
    rank b (rep A b i s) ≤ rank b i := by sorry

theorem rep_slot {b : Bool} {i j : Fin m} (h : rank b j ≤ rank b i) :
    slot A b i (rep A b i (slot A b i j)) = slot A b i j := by sorry

theorem rep_before {b : Bool} {i j : Fin m} (h : rank b j < rank b i) :
    rank b (rep A b i (slot A b i j)) < rank b i := by sorry

theorem rep_lower {b : Bool} {i j : Fin m} (h : rank b j < rank b i) :
    lower A b i (rep A b i (slot A b i j)) = lower A b i j := by sorry

def send (b : Bool) (i j : Fin m) (s : Code L) : Code L :=
  if i = j then s else slot A b i (rep A b j s)

theorem send_slot {b : Bool} {i j k : Fin m} (hk : rank b k ≤ rank b j)
    (h : rank b j ≤ rank b i) : send A b i j (slot A b j k) = slot A b i k := by sorry

def plan (D : Type) : Plan m (Code L × D) where
  go b i j s := (send A b i j s.1,s.2)
  refl := by intro b j s; simp [send]
  trans := by
    intro b i j k s hk hj
    refine Prod.ext ?_ rfl
    change send A b i j (send A b j k s.1) = send A b i k s.1
    by_cases he : j = k
    · subst j; simp [send]
    have hne : i ≠ k := by
      intro h
      subst i
      exact he (rank_eq.mp (le_antisymm hj hk))
    rw [show send A b j k s.1 = slot A b j (rep A b k s.1) by simp [send,he],
      send_slot A ((rep_le A b k _).trans hk) hj]
    simp [send,hne]

end FourierSchur.CFourSlots

end
end

-- C Two System
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Block-tridiagonal systems used by Algorithm C.1

The bit at a site changes only its diagonal block. The coordinates of an
interval are indexed by its sites and one common finite set of lanes. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoSystem
open Matrix Finset
variable {ι : Type} {m : ℕ}

abbrev Block (ι : Type) := Matrix ι ι ℝ

structure Band (m : ℕ) (ι : Type) where
  diag : Fin m → Option Bool → Block ι
  lo : Fin m → Block ι
  hi : Fin m → Block ι

def diagonal (A : Band m ι) (p : Fin m → Bool) (U : Finset (Fin m)) (i : Fin m) : Block ι :=
  A.diag i (if i ∈ U then none else some (p i))

def entry (A : Band m ι) (p : Fin m → Bool) (U : Finset (Fin m))
    (i j : Fin m) : Block ι :=
  if i = j then diagonal A p U i else if j.val + 1 = i.val then A.lo i else
    if i.val + 1 = j.val then A.hi i else 0

def full (A : Band m ι) (p : Fin m → Bool) (U J : Finset (Fin m)) :
    Matrix (J × ι) (J × ι) ℝ :=
  Matrix.of fun i j => entry A p U i.1.val j.1.val i.2 j.2

def scale (L : ℕ) : ℝ := (2:ℝ)^(7500*L^2)

def precision (L : ℕ) : ℕ := 200000*L^2

structure Stable [Fintype ι] [DecidableEq ι] (A : Band m ι) (L : ℕ) : Prop where
  bound : ∀ (p : Fin m → Bool) (U J : Finset (Fin m)), CFourRoute.Interval J →
    IsUnit (full A p U J).det ∧ (∀ i j, |full A p U J i j| ≤ scale L) ∧
      ∀ i j, |(full A p U J)⁻¹ i j| ≤ scale L

def idx (i : Fin m) (a : ι) : (↑(univ : Finset (Fin m)) × ι) :=
  (⟨i,mem_univ _⟩,a)

def output [Fintype ι] [DecidableEq ι] (A : Band m ι) (p : Fin m → Bool)
    (i : Fin m) (a b : ι) : ℝ :=
  (full A p (Ici i) univ)⁻¹ (idx i a) (idx i b) / 2

end FourierSchur.CTwoSystem

end
end

-- C Four Coeff
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4. A dyadic-output implementation with no rounding at the moment
updates. Each expanded coefficient is quantized once on the common grid. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourCoeff
open Interpolation CFourKernel CFourPrincipal CFourPolynomial CFourNumeric Matrix Finset
variable {m L : ℕ}

abbrev Deg (L : ℕ) := Fin (degree L+1)

variable (A : Sites m L)

def power (b : Bool) (j : Fin m) (a : Deg L) :=
  (A.tick b j : ℝ)^a.val

def factor (i : Fin m) (c b : Bool) (j : Fin m) :=
  let s := scale L c
  Real.exp (logSum A i s) * s * signed 1 b / gap A b i j s

def raw (i : Fin m) (c b : Bool) (j : Fin m) (a : Deg L) :=
  factor A i c b j * poly (degree L) (lower A b i j) (gap A b i j (scale L c)) a.val

def diagonal (i : Fin m) (c : Bool) :=
  quantize (budget L) (Real.exp (logSum A i (scale L c)))

def coeff (i : Fin m) (c b : Bool) (j : Fin m) (a : Deg L) :=
  quantize (budget L) (raw A i c b j a)

def rounded : Output m :=
  of fun i j => if j = i.1 then diagonal A i.1 i.2 else
    ∑ a, coeff A i.1 i.2 (dir i.1 j) j a * power A (dir i.1 j) j a

theorem power_bound (b : Bool) (j : Fin m) (a : Deg L) :
    |power A b j a| ≤ size L^(degree L) := by sorry

theorem power_budget (b : Bool) (j : Fin m) (a : Deg L) : |power A b j a| ≤ budget L := by sorry

theorem exp_budget (i : Fin m) (c : Bool) :
    |Real.exp (logSum A i (scale L c))| ≤ budget L/2 := by sorry

theorem diag_bound (i : Fin m) (c : Bool) : |diagonal A i c| ≤ budget L := by sorry

theorem raw_bound (i : Fin m) (c b : Bool) {j : Fin m} (h : rank b j < rank b i)
    (a : Deg L) : |raw A i c b j a| ≤ budget L/2 := by sorry

theorem coeff_bound (i : Fin m) (c b : Bool) {j : Fin m} (h : rank b j < rank b i)
    (a : Deg L) : |coeff A i c b j a| ≤ budget L := by sorry

theorem raw_expansion (i : Fin m) (c : Bool) {j : Fin m} (h : j ≠ i) :
    (∑ a, raw A i c (dir i j) j a * power A (dir i j) j a) = ideal A (i,c) j := by sorry

theorem loss (hN : 32 ≤ size L) :
    ((degree L + 1:ℕ):ℝ) * ((1/budget L) * size L^(degree L)) ≤ 1/size L^90 := by sorry

theorem rounded_error (i : Fin m × Bool) (j : Fin m) :
    |rounded A i j - ideal A i j| ≤ 1/size L^90 := by sorry

end FourierSchur.CFourCoeff

end
end

-- C Four Exponent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4. Bounds on the argument of the bounded-range exponential primitive.
The lower bound uses the denominator product with shifts split symmetrically. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourExponent
open Interpolation CFourKernel CFourNumeric Finset
variable {m L : ℕ} (A : Sites m L)

theorem lower_exp (i : Fin m) {s : ℝ} (hs : |s| ≤ 1/2) :
    Real.exp (-logShift A.x i s) ≤ (size L / (1/2))^2 := by sorry

theorem exact_range (i : Fin m) {s : ℝ} (hs : |s| ≤ 1/2) :
    |logShift A.x i s| ≤ 2*((L:ℝ)+1) := by sorry

theorem argument_range (i : Fin m) {s : ℝ} (hs : |s| ≤ 1/2) :
    |logSum A i s| ≤ ((2*L+3 : ℕ):ℝ) := by sorry

def corrected (i : Fin m) (s : ℝ) (alg : ℝ → ℝ) (j : Fin m) :=
  let d := gap A (dir i j) i j s
  logarithm A i s j + (alg d - Real.log d)

def argument (i : Fin m) (s : ℝ) (alg : ℝ → ℝ) :=
  ∑ j ∈ univ.erase i, (corrected A i s alg j - corrected A i 0 alg j)

theorem argument_error (i : Fin m) {s : ℝ} (hs : |s| ≤ 1/2) {alg : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ d, 1/2 ≤ d → |alg d - Real.log d| ≤ δ) :
    |argument A i s alg - logSum A i s| ≤ size L*δ := by sorry

theorem exponential_error (i : Fin m) {s : ℝ} (hs : |s| ≤ 1/2) {alg : ℝ → ℝ} {δ v : ℝ}
    (hδ : 0 ≤ δ) (hsmall : size L*δ ≤ 1) (h : ∀ d, 1/2 ≤ d → |alg d - Real.log d| ≤ δ)
    (hv : |v - Real.exp (argument A i s alg)| ≤ δ) :
    |v - Real.exp (logSum A i s)| ≤ δ + 2*(size L*δ)*(3*size L) := by sorry

end FourierSchur.CFourExponent

end
end

-- C Four Resolvent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4 and the first step of C.2. The rectangular transferred output
has a uniform error bound for every principal query. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourResolvent
open Interpolation CFourPrincipal CFourSystem Matrix Finset

variable {m : ℕ} {x : Nodes m} {N : ℝ} {F : Output m}

theorem mul_entry {X Y Z : Type} [Fintype Y] {A : Matrix X Y ℝ} {B : Matrix Y Z ℝ}
    {a b : ℝ} (hc : (Fintype.card Y : ℝ) ≤ N) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b)
    (i : X) (j : Z) : |(A*B) i j| ≤ N*(a*b) := by sorry

theorem resolvent (gx : Geometry x N) (hN : 32 ≤ N) (hm : 2*(m : ℝ) ≤ N)
    (he : ∀ i j, |F i j - E x (shiftScale N) i j| ≤ 1/N^81)
    (p : Bits m) (U J : Finset (Fin m)) :
    let M := restricted (A x (shiftScale N) p U) J
    let B := restricted (selected p U F) J
    IsUnit B.det ∧ EuclideanLE B⁻¹ (2*N^28) ∧
    EuclideanLE (rowsOn J F * B⁻¹ - rowsOn J (E x (shiftScale N)) * M⁻¹) (1/N^20) := by sorry

end FourierSchur.CFourResolvent

end
end

-- Refine Lists Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2. Consecutive nonempty lists from sorted group labels

The number of lists counts occupied labels. It does not depend on the
size of the ambient alphabet or the number of possible prefixes. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.RefineLists
open Finset COneLaw

variable {n : ℕ} {α : Type} [LinearOrder α]

def labels (g : Fin n → α) := univ.image g
abbrev Block (g : Fin n → α) := Fin (labels g).card

def value (g : Fin n → α) (b : Block g) := ((labels g).orderIsoOfFin rfl b).val

theorem value_strict (g : Fin n → α) : StrictMono (value g) := by sorry

def fiber (g : Fin n → α) (b : Block g) := univ.filter (fun i => g i = value g b)

theorem positive (g : Fin n → α) (b : Block g) : 0 < (fiber g b).card := by sorry

abbrev Within (g : Fin n → α) (b : Block g) := Fin (fiber g b).card

def locate (g : Fin n → α) (x : Σ b, Within g b) : Fin n :=
  ((fiber g x.1).orderIsoOfFin rfl x.2).val

theorem group_locate (g : Fin n → α) (b : Block g) (i : Within g b) :
    g (locate g ⟨b,i⟩) = value g b := by sorry

theorem locate_strict (g : Fin n → α) (b : Block g) :
    StrictMono (fun i : Within g b => locate g ⟨b,i⟩) := by sorry

theorem locate_bijective (g : Fin n → α) : Function.Bijective (locate g) := by sorry

def scatter (g : Fin n → α) : (Σ b, Within g b) ≃ Fin n :=
  Equiv.ofBijective (locate g) (locate_bijective g)

theorem group_scatter (g : Fin n → α) (b : Block g) (i : Within g b) :
    g (scatter g ⟨b,i⟩) = value g b := by sorry

theorem earlier {g : Fin n → α} (hg : Monotone g) {b c : Block g} (h : c < b)
    (i : Within g b) (j : Within g c) :
    scatter g ⟨c,j⟩ < scatter g ⟨b,i⟩ := by sorry

theorem count_before (i : Fin n) : (∑ j : Fin n, if j < i then 1 else 0) = i.val := by sorry

theorem scatter_order {g : Fin n → α} (hg : Monotone g) (b : Block g) (i : Within g b) :
    (scatter g ⟨b,i⟩).val = (∑ c ∈ Iio b, (fiber g c).card) + i.val := by sorry

def grouped (g : Fin n → α) (hg : Monotone g) (p : Fin n → ℤ)
    (hp : ∀ i j, i < j → g i = g j → p i < p j)
    (hb : ∀ i, -(n:ℤ) ≤ p i ∧ p i ≤ n) : Lists n n where
  count := (labels g).card
  len b := (fiber g b).card
  positive := positive g
  ix := scatter g
  ix_order := scatter_order hg
  x b j := p (scatter g ⟨b,j⟩)
  mono b := by
    intro i j hij
    exact hp _ _ (locate_strict g b hij) ((group_scatter g b i).trans (group_scatter g b j).symm)
  bound _ _ := hb _
  le := le_rfl

theorem grouped_coord (g : Fin n → α) (hg : Monotone g) (p : Fin n → ℤ)
    (hp : ∀ i j, i < j → g i = g j → p i < p j)
    (hb : ∀ i, -(n:ℤ) ≤ p i ∧ p i ≤ n) (i : Fin n) :
    (grouped g hg p hp hb).coord i = p i := by sorry

theorem grouped_block (g : Fin n → α) (hg : Monotone g) (p : Fin n → ℤ)
    (hp : ∀ i j, i < j → g i = g j → p i < p j)
    (hb : ∀ i, -(n:ℤ) ≤ p i ∧ p i ≤ n) (i j : Fin n) :
    (grouped g hg p hp hb).block i = (grouped g hg p hp hb).block j ↔ g i = g j := by sorry

end FourierSchur.RefineLists

end
end

-- Refine Lists Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2. A product for all occupied prefix blocks

Reordering the original positions leaves the product of symmetric pair
factors unchanged. This includes factors equal to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.RefineLists
open Finset COneLaw
variable {n : ℕ}

theorem upper_extend (i : Fin n) (f : Fin n → ℝ) :
    (∏ j ∈ Ioi i, f j) = ∏ j, if i < j then f j else 1 := by sorry

theorem cross (f : Fin n → Fin n → ℝ) (h : ∀ i, f i i = 1) :
    (∏ i, ∏ j ∈ Ioi i, f i j * f j i) = ∏ i, ∏ j, f i j := by sorry

theorem prod_reorder (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin n → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    (∏ i, ∏ j ∈ Ioi i, f (σ i) (σ j)) = ∏ i, ∏ j ∈ Ioi i, f i j := by sorry

theorem grouped_prod (L : Lists n n) (F : Fin n → Fin n → ℝ) :
    (∏ b, ∏ i : Fin (L.len b), ∏ j ∈ Ioi i, F (L.ix ⟨b,i⟩) (L.ix ⟨b,j⟩)) =
    ∏ i, ∏ j ∈ Ioi i, if L.block i = L.block j then F i j else 1 := by sorry

def ratio (p : Fin n → ℤ) (z : Fin n → Bool) (i j : Fin n) : ℝ :=
  ((p j + (if z j then 1 else 0) : ℝ) - (p i + (if z i then 1 else 0) : ℝ)) /
    ((p j:ℝ) - p i)

theorem block_probability (L : Lists n n) (z : Fin n → Bool) (b : Fin L.count) :
    Refinement.prob (L.nodes b) 1 (L.read z b) = ((2:ℝ)^(L.len b))⁻¹ *
      ∏ i : Fin (L.len b), ∏ j ∈ Ioi i, ratio L.coord z (L.ix ⟨b,i⟩) (L.ix ⟨b,j⟩) := by sorry

theorem probability (L : Lists n n) (z : Fin n → Bool) :
    P L z = ((2:ℝ)^n)⁻¹ * ∏ i, ∏ j ∈ Ioi i,
      if L.block i = L.block j then ratio L.coord z i j else 1 := by sorry

end FourierSchur.RefineLists

end
end

-- C One Law Pad
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.1. Inert positions and retained boundaries

Any increasing embedding of the occupied sites into the actual tape
is allowed. All remaining sites hold zero. An impossible prefix has
zero mass, so its conditional probability is defined to be zero.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.COneLawPad
open Finset Interpolation COneLaw
open scoped Classical

variable {m n N k : ℕ} (e : Fin m ↪o Fin k)

def pad (z : Bits m) (i : Fin k) : Bool :=
  if h : i ∈ Set.range e then z h.choose else false

def take (v : Bits k) (j : Fin m) : Bool := v (e j)

theorem pad_at (z : Bits m) (j : Fin m) : pad e z (e j) = z j := by sorry

theorem pad_blank (z : Bits m) (i : Fin k) (hi : i ∉ Set.range e) :
    pad e z i = false := by sorry

theorem take_pad (z : Bits m) : take e (pad e z) = z := by sorry

theorem injective : Function.Injective (pad e) := by sorry

def lift (f : Bits m → ℝ) (y : Bits k) : ℝ :=
  if pad e (take e y) = y then f (take e y) else 0

theorem lift_pad (f : Bits m → ℝ) (z : Bits m) : lift e f (pad e z) = f z := by sorry

theorem lift_outside (f : Bits m → ℝ) (y : Bits k) (h : y ∉ Set.range (pad e)) :
    lift e f y = 0 := by sorry

theorem lift_blank (f : Bits m → ℝ) (y : Bits k) (i : Fin k) (hi : i ∉ Set.range e)
    (hy : y i = true) : lift e f y = 0 := by sorry

theorem nonnegative {f : Bits m → ℝ} (hf : ∀ z, 0 ≤ f z) (y : Bits k) :
    0 ≤ lift e f y := by sorry

theorem normalized {f : Bits m → ℝ} (hf : ∑ z, f z = 1) : ∑ y, lift e f y = 1 := by sorry

theorem distance (L : Lists m n) (h : 0<N) :
    ∑ y, (Real.sqrt (lift e (P L) y)-Real.sqrt (lift e (Q L N) y))^2 ≤
      ((n:ℝ)/(N:ℝ)^6)^2 := by sorry

theorem filtered (f : Bits m → ℝ) (p : Bits k → Prop) [DecidablePred p] :
    (∑ y with p y, lift e f y) = ∑ z with p (pad e z), f z := by sorry

/-- Remainder bits after i are irrelevant, whether occupied or blank. -/
def Valid (v : Bits k) (i : Fin k) : Prop :=
  ∀ r < i, r ∉ Set.range e → v r = false

theorem matches_live (v : Bits k) (j : Fin m) (h : Valid e v (e j)) (z : Bits m) :
    (∀ r < e j, pad e z r = v r) ↔ (∀ t < j, z t = take e v t) := by sorry

def chance (f : Bits k → ℝ) (v : Bits k) (i : Fin k) : ℝ :=
  (∑ y : Bits k with (∀ r < i, y r = v r) ∧ y i = false, f y) /
  (∑ y : Bits k with ∀ r < i, y r = v r, f y)

theorem valid_pad (z : Bits m) (i : Fin k) : Valid e (pad e z) i := by sorry

theorem conditional_live (L : Lists m n) (N : ℕ) (v : Bits k) (j : Fin m)
    (h : Valid e v (e j)) :
    chance (lift e (Q L N)) v (e j) = COneLaw.cond L N (take e v) j := by sorry

theorem conditional_invalid (f : Bits m → ℝ) (v : Bits k) (i : Fin k)
    (h : ¬Valid e v i) : chance (lift e f) v i = 0 := by sorry

theorem conditional_blank (L : Lists m n) (hN : 32*n ≤ N) (v : Bits k)
    (i : Fin k) (hi : i ∉ Set.range e) (h : Valid e v i) :
    chance (lift e (Q L N)) v i = 1 := by sorry

end FourierSchur.COneLawPad

end
end

-- Transport Growth
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit polynomial-per-bracket estimate in (G.2). -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TransportGrowth

theorem growth {B : ℝ} {L n : ℕ} (hL : 4 ≤ L) (hn : n ≤ L)
    (hB : 0 ≤ B) (hb : B ≤ 12 * L) :
    4^n * ((n+1).factorial : ℝ) * B^(n+2) ≤ (L : ℝ)^(9*(n+1)) := by sorry

theorem growth_factor {δ : ℂ} {D : ℝ} {d w K L : ℕ} (hL : 4 ≤ L) (hk : K ≤ L+2)
    (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D) (hw : (w : ℝ) ≤ 2*D) (hδ : ‖δ‖ = D⁻¹) :
    ‖δ‖ * (4 * ((d : ℝ) + w + K)) ≤ 12 * L := by sorry

end FourierSchur.TransportGrowth

end
end

-- Schur Pad Label
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma 3.1. Extend a Schur label and a Fourier label using the same
first-row tail. The old entries retain their addresses. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SchurPadLabel
open Tableaux RefinementPad
variable {k n d : ℕ}

def extend (h : k ≤ n) (l : SchurLabel k d) : SchurLabel n (d+n) :=
  ⟨shape h l.1,ssyt h l.2.1,syt h l.2.2⟩

def pair (h : k ≤ n) (L : FourierLabel k) : FourierLabel n :=
  ⟨shape h L.1,syt h L.2.1,syt h L.2.2⟩

end FourierSchur.SchurPadLabel

end
end

-- Rect Column
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # D.3 and Lemma 5.2. The unique column-antisymmetric line
Transposition converts the column sign rule to a fixed-space condition.
A nonzero component must then refine the row-filled tableau. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RectColumn
open Tableaux Transpose

variable {k : ℕ} {r : Shape k}

theorem same_rows (C U : SYT r) (hm : Monotone (fun i => row (C.val.symm i)))
    (hr : ∀ i, row (U.val.symm i) = row (C.val.symm i)) : U = C := by sorry

theorem fixed_unique (C : SYT r) (hm : Monotone (fun i => row (C.val.symm i)))
    (x : SYT r → ℂ) (hx : FixedSpace.Invariant (fun i => row (C.val.symm i)) x)
    (U : SYT r) (hu : x U ≠ 0) : U = C := by sorry

def twist (b : SYT r → ℂ) (V : SYT (shape r)) : ℂ :=
  b ((tableau r).symm V) * sigma ((tableau r).symm V)

theorem twist_apply (b : SYT r → ℂ) (T : SYT r) :
    twist b (tableau r T) = b T * sigma T := by sorry

theorem twist_invariant (C : SYT r) (b : SYT r → ℂ)
    (hb : ∀ i j : Fin k, i.val+1 = j.val → col (C.val.symm i) = col (C.val.symm j) →
      ∀ U : SYT r, (∑ T, b T * (generator r i j T U:ℂ)) = -b U) :
    FixedSpace.Invariant (fun i => col (C.val.symm i)) (twist b) := by sorry

theorem unique (C : SYT r) (hm : Monotone (fun i => col (C.val.symm i)))
    (b : SYT r → ℂ)
    (hb : ∀ i j : Fin k, i.val+1 = j.val → col (C.val.symm i) = col (C.val.symm j) →
      ∀ U : SYT r, (∑ T, b T * (generator r i j T U:ℂ)) = -b U)
    (U : SYT r) (hne : U ≠ C) : b U = 0 := by sorry

end FourierSchur.RectColumn

end
end

-- SK Decompose Assembly
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Assembling the two-coordinate corrections in a spectral basis

A non-pivot coordinate contributes its eigenvalue there and its inverse
at the pivot. The product at the pivot is forced by the determinant.
The estimates below use execution-order products on the original space.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKDecompose
open Model

variable {n m : ℕ}

/-- Determinants and distance bounds required of both recursive targets. -/
def Good (δ : ℝ) (p : UnitaryOn n × UnitaryOn n) : Prop :=
  LinearMap.det p.1.toLinearEquiv.toLinearMap = 1 ∧
  LinearMap.det p.2.toLinearEquiv.toLinearMap = 1 ∧
  (∀ x, ‖x‖ = 1 → ‖p.1 x - x‖ ≤ 4*δ) ∧ (∀ x, ‖x‖ = 1 → ‖p.2 x - x‖ ≤ 4*δ)

def entry (z : Fin m → ℂ) (i j k : Fin m) : ℂ :=
  if k = i then z i else if k = j then (z i)⁻¹ else 1

theorem entry_norm (z : Fin m → ℂ) (hz : ∀ i, ‖z i‖ = 1) (i j k : Fin m) :
    ‖entry z i j k‖ = 1 := by sorry

def spectralPair (b : OrthonormalBasis (Fin m) ℂ (Space n)) (z : Fin m → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (i j : Fin m) : UnitaryOn n :=
  b.repr.trans ((LinearIsometryEquiv.piLpCongrRight 2
    (fun k => Control.scalar (entry z i j k) (entry_norm z hz i j k))).trans b.repr.symm)

theorem repr_pair (b : OrthonormalBasis (Fin m) ℂ (Space n)) (z : Fin m → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (i j : Fin m) (x : Space n) (k : Fin m) :
    b.repr (spectralPair b z hz i j x) k = entry z i j k * b.repr x k := by sorry

theorem close_eigenvalues (U : UnitaryOn n) (b : OrthonormalBasis (Fin m) ℂ (Space n))
    (z : Fin m → ℂ) (hb : ∀ x i, b.repr (U x) i = z i * b.repr x i)
    {r : ℝ} (h : ∀ x, ‖x‖ = 1 → ‖U x - x‖ ≤ r) (i : Fin m) :
    ‖z i - 1‖ ≤ r := by sorry

theorem pivot_product (z : Fin m → ℂ) (hdet : ∏ i, z i = 1) (j k : Fin m) :
    (∏ i ∈ Finset.univ.erase j, entry z i j k) = z k := by sorry

theorem combine_error (A B V W : UnitaryOn n) {a b : ℝ}
    (ha : ∀ x, ‖x‖ = 1 → ‖A x - B x‖ ≤ a) (hb : ∀ x, ‖x‖ = 1 → ‖V x - W x‖ ≤ b)
    (x : Space n) (hx : ‖x‖ = 1) : ‖A (V x) - B (W x)‖ ≤ a+b := by sorry

theorem accumulate (b : OrthonormalBasis (Fin m) ℂ (Space n)) (z : Fin m → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (j : Fin m) (δ : ℝ)
    (hp : ∀ i : Fin m, i ≠ j → ∃ p : UnitaryOn n × UnitaryOn n, Good δ p ∧
      ∀ x, ‖x‖ = 1 → ‖comm p x - spectralPair b z hz i j x‖ ≤ 100*δ^3)
    (s : Finset (Fin m)) (hs : j ∉ s) :
    ∃ (V : UnitaryOn n) (l : List (UnitaryOn n × UnitaryOn n)),
      (∀ x k, b.repr (V x) k = (∏ i ∈ s, entry z i j k) * b.repr x k) ∧
      l.length = s.card ∧ (∀ p ∈ l, Good δ p) ∧
      (∀ x, ‖x‖ = 1 → ‖run l x - V x‖ ≤ s.card * (100*δ^3)) := by sorry

theorem assemble (U : UnitaryOn n) (b : OrthonormalBasis (Fin m) ℂ (Space n))
    (z : Fin m → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (hb : ∀ x i, b.repr (U x) i = z i * b.repr x i)
    (hU : LinearMap.det U.toLinearEquiv.toLinearMap = 1) (j : Fin m) (δ : ℝ)
    (hp : ∀ i : Fin m, i ≠ j → ∃ p : UnitaryOn n × UnitaryOn n, Good δ p ∧
      ∀ x, ‖x‖ = 1 → ‖comm p x - spectralPair b z hz i j x‖ ≤ 100*δ^3) :
    ∃ l : List (UnitaryOn n × UnitaryOn n), l.length = m-1 ∧ (∀ p ∈ l, Good δ p) ∧
      (∀ x, ‖x‖ = 1 → ‖U x - run l x‖ ≤ (↑(m-1 : ℕ) : ℝ) * (100*δ^3)) := by sorry

end FourierSchur.SKDecompose

end
end

-- Design Interval Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Physical intervals and the nesting of local gates -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignInterval
open Model Control

variable {n k a b c i j : ℕ}

theorem layout_exists (i j n : ℕ) (hi : i ≤ j) (hj : j ≤ n) :
    ∃ e : Layout n (j-i) (n-(j-i)), ∀ p : Fin (j-i), (e (.inl p)).val = i+p.val := by sorry

def layout (i j n : ℕ) (hi : i ≤ j) (hj : j ≤ n) : Layout n (j-i) (n-(j-i)) :=
  (layout_exists i j n hi hj).choose

theorem layout_val (i j n : ℕ) (hi : i ≤ j) (hj : j ≤ n) (p : Fin (j-i)) :
    (layout i j n hi hj (.inl p)).val = i+p.val := by sorry

theorem extend_nest (e : Layout n k a) (f : Layout k b c) (V : UnitaryOn b) :
    extend e (extend f V) = extend (nest e f) V := by sorry

theorem extend_full (V : UnitaryOn n) :
    extend (Equiv.sumEmpty (Fin n) (Fin 0)) V = V := by sorry

theorem extend_subinterval {s u : ℕ} (e : Layout n k a) (f : Layout n b c)
    (he : ∀ p, (e (.inl p)).val = s + p.val)
    (hf : ∀ p, (f (.inl p)).val = u + p.val)
    (hsu : s ≤ u) (hb : u + b ≤ s + k) (V : UnitaryOn b) :
    ∃ W : UnitaryOn k, extend e W = extend f V := by sorry

theorem extend_edge (e : Layout n k a) (he : ∀ p, (e (.inl p)).val = i + p.val)
    (p : Fin (k-1)) (q : Fin (n-1)) (hp : i+p.val = q.val) (V : UnitaryOn 2) :
    extend e (DesignLocal.place k p V) = DesignLocal.place n q V := by sorry

end FourierSchur.DesignInterval

end
end
