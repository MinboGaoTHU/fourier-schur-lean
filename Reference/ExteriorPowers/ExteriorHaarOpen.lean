import Reference.ExteriorPowers.ExteriorSeedOrder
import Reference.ExteriorPowers.ExteriorFlow
import Reference.HarmonicAnalysis.HaarDesign
import Reference.HarmonicAnalysis.Oscillator
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Reference.HarmonicAnalysis.HaarPolyWeight

-- Exterior Haar Open
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Closing endpoints across the adjoint and direct legs of a word. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}
open Assignment
abbrev Register (g r : ℕ) := ExteriorPulse.Register Unit (Bool × Fin g) r

def block (a idle : Bool) (x y : Alphabet g r) : Fock.Op (Register g r) :=
  ExteriorSeed.slot Unit a (flag x.1) (flag y.1) idle y.2.1 x.2.2 y.2.2

theorem block_star (a idle : Bool) (x y : Alphabet g r) (h : x.2.1 = y.2.1) :
    block a idle y x = star (block a idle x y) := by sorry

variable (P : OpenProduct b c g r n) (x y : Assignment b c g r)

def aux := ordered fun j =>
  block (P.array j) (P.idle j) (x.1 (.inr j)) (x.2 (.inr j))

def setOK : Prop :=
  ∀ j, P.idle j = true → (x.1 (.inr j)).1 = (x.2 (.inr j)).1

def legal := setOK P x ∧ P.pinOK x ∧ OpenProduct.localOK x

theorem closed_sets :
    allows P.closed (sets (blend x y)) ↔ setOK P x ∧ setOK P y := by sorry

theorem closed_legal :
    permits P.closed (blend x y) ↔ legal P x ∧ legal P y := by sorry

theorem closed_aux (hu : OpenProduct.localOK x) :
    kernel P.closed (sets (blend x y)) (lab (blend x y).1) (lab (blend x y).2) =
      ExteriorSeed.expect (ExteriorPulse.vacuum (Bool × Fin g) r ()) (star (aux P x) * aux P y) := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The quantitative transport bound for signed physical pulses.
The commutation conditions will be supplied by the two unit laws. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.ExteriorFlow
open FockUnitary
open HaarFlow (Bounded factor conjugateAct)
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {g r m : ℕ} {Ω : Seed 𝔸 g r}
   {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
   {L : 𝔸 →ₗ[ℂ] E} {R M v t δ : ℝ} {X C P H : Op E}

theorem signed_phase (t : ℝ) :
    ∃ a : ℝ, |t| *a = t ∧ ‖(a*Complex.I : ℂ)‖ ≤ 1 := by sorry

variable [NeZero g]

theorem step_at (N : NumericalAction Ω L)
    (hX : Approx Ω L m 1 R (g*v) δ X.toLinearMap)
    (hC : Approx Ω L m 0 R v δ C.toLinearMap)
    (bx : Bounded M X.toLinearMap) (bc : Bounded M C.toLinearMap)
    (hp : P.toLinearMap = N.pinch X.toLinearMap)
    (sp : IsSelfAdjoint P) (sk : IsSelfAdjoint (P+C))
    (h₁ : Commute (H+C) X) (h₂ : Commute (H+C) P) (h₃ : Commute (H+P) C)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hv : 0 ≤ v) (hd : 0 ≤ δ)
    (hs : |t| *v ≤ 1/8) (ht : |t| ≤ 1/8) :
    Approx Ω L m 1 R (g*growth v |t|) (factor g M*δ) (evolve H t X).toLinearMap ∧
    Approx Ω L m 0 R (growth v |t|) (factor g M*δ) (evolve H t C).toLinearMap := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Tensor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Entrywise realization on the finite auxiliary register and all input data. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}

open FockDomain
variable {X H : Type} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
abbrev Fibers (X H : Type) [Fintype X] [NormedAddCommGroup H] := PiLp 2 fun _ : X => H

def pureTensor (v : Fock.Vec X) (x : H) : Fibers X H :=
  WithLp.toLp 2 (fun i => v i • x)

def pair (D : Op H) (A : Fock.Op X) : Module.End ℂ (Fibers X H) where
  toFun x := WithLp.toLp 2 (fun i => ∑ j, Fock.act A (Fock.basis j) i • D (x j))
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp [smul_add,sum_add_distrib]
  map_smul' c x := by
    apply PiLp.ext
    intro i
    simp [smul_sum,smul_comm c]

theorem pair_apply (D : Op H) (A : Fock.Op X) (v : Fibers X H) (i : X) :
    pair D A v i = ∑ j, Fock.act A (Fock.basis j) i • D (v j) := by sorry

theorem pair_one : pair (1 : Op H) (1 : Fock.Op X) = 1 := by sorry

theorem pair_mul (D E : Op H) (A B : Fock.Op X) :
    pair (D*E) (A*B) = pair D A * pair E B := by sorry

theorem pair_pure (D : Op H) (A : Fock.Op X) (v : Fock.Vec X) (x : H) :
    pair D A (pureTensor v x) = pureTensor (Fock.act A v) (D x) := by sorry

theorem pure_inner (v w : Fock.Vec X) (x y : H) :
    inner ℂ (pureTensor v x) (pureTensor w y) =
      inner ℂ (inclusion X v) (inclusion X w) * inner ℂ x y := by sorry

theorem pair_inner [CompleteSpace H] (D E : Op H) (A B : Fock.Op X) (v : Fock.Vec X) (x : H) :
    inner ℂ (pair D A (pureTensor v x)) (pair E B (pureTensor v x)) =
      ExteriorSeed.expect v (star A * B) * inner ℂ x ((star D * E) x) := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Stage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Propagation along a signed physical prefix. The same time and the
same propagator transport the two words and both exterior arrays. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops
open HaarFlow (Bounded err err_nonneg factor)
variable {g r m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
   {Ω : Seed (Op E) g r} {L : Op E →ₗ[ℂ] E} {R M v t δ : ℝ}

def observe (ψ : E) : Op E →ₗ[ℂ] E := (ContinuousLinearMap.apply ℂ E ψ).toLinearMap

def action (Ω : Seed (Op E) g r) (h : ∀ a, Bounded 1 (Ω.num a).toLinearMap)
    (ψ : E) : NumericalAction Ω (observe ψ) where
  act a := (Ω.num a).toLinearMap
  bound := h
  exact_action _ _ := rfl

structure Frame (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  data : Bool → Op E
  aux : Bool → Op E

def start (Ω : Seed (Op E) g r) : Frame E := ⟨Ω.data,Ω.aux⟩
def moved (F : Frame E) (H : Op E) (t : ℝ) : Frame E :=
  ⟨fun i => evolve H t (F.data i),fun i => evolve H t (F.aux i)⟩

structure Stage (Ω : Seed (Op E) g r) (L : Op E →ₗ[ℂ] E)
    (m : ℕ) (R v δ : ℝ) (F : Frame E) : Prop where
  data : ∀ w, Approx Ω L m 1 R (g*v) δ (F.data w).toLinearMap
  aux : ∀ q, Approx Ω L m 0 R v δ (F.aux q).toLinearMap

variable {F : Frame E}

omit [CompleteSpace E] in
theorem Stage.mono {w ε : ℝ} (h : Stage Ω L m R v δ F)
    (hR : 0 ≤ R) (hv : v ≤ w) (hd : δ ≤ ε) :
    Stage Ω L m R w ε F := by sorry

variable [NeZero g] {ψ : E}

omit [CompleteSpace E] in
theorem initial_stage {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {tr : E →ₗ[ℂ] V} {ρ : ℝ} (hi : Initial Ω m ρ (observe ψ) tr) :
    Stage Ω (observe ψ) m (ρ^2) (ρ^2) (err m g r ρ) (start Ω) := by sorry

omit [NeZero g] [CompleteSpace E] in
theorem observe_pin (hn : ∀ a, Bounded 1 (Ω.num a).toLinearMap) (ψ : E) (X : Op E) :
    (Ω.pin X).toLinearMap = (action Ω hn ψ).pinch X.toLinearMap := by sorry

theorem advance {H : Op E} (hn : ∀ a, Bounded 1 (Ω.num a).toLinearMap)
    (h : Stage Ω (observe ψ) m R v δ F)
    (w q : Bool) (a b : Numerical g r)
    (ha : Commute H (Ω.num a)) (hb : Commute H (Ω.num b))
    (hcancel : Ω.num b * Ω.num a = 1)
    (hw : ∀ i, i ≠ w → Commute H (F.data i))
    (hq : ∀ i, i ≠ q → Commute H (F.aux i))
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hv : 0 ≤ v) (hd : 0 ≤ δ)
    (hs : |t| *v ≤ 1/8) (ht : |t| ≤ 1/8) :
    let X := Ω.num a * F.data w * Ω.num b
    let C := F.aux q
    let P := Ω.pin X
    Bounded M X.toLinearMap → Bounded M C.toLinearMap →
    IsSelfAdjoint P → IsSelfAdjoint (P+C) →
    Commute (H+C) X → Commute (H+C) P → Commute (H+P) C →
    Stage Ω (observe ψ) m R (growth v |t|) (factor g M*δ) (moved F H t) := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Gram
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The energy of an actual matrix word is the cyclic Gram sum. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}

open Assignment
abbrev W (k l g r : ℕ) := Fibers (Register g r) (States k l g r)
abbrev Word (k l g r : ℕ) := HaarAction.Mat g r (W k l g r)
def initial (x : States k l g r) : W k l g r :=
  pureTensor (ExteriorPulse.vacuum (Bool × Fin g) r ()) x

def value (P : OpenProduct b c g r n) (u : Assignment b c g r) (k l : ℕ) :
    Module.End ℂ (W k l g r) :=
  (if legal P u then P.weight u else 0) • pair (P.data u k l 1) (aux P u)

def matrix (P : OpenProduct b c g r n) (k l : ℕ) : Word k l g r :=
  Matrix.of fun i j => ∑ u, if P.row u = i ∧ P.col u = j then value P u k l else 0

theorem sum_norm {I J H : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (row col : J → I) (term : J → Module.End ℂ H) (x : H) :
    (∑ i, ∑ j, ‖(∑ u : J, if row u = i ∧ col u = j then term u else 0) x‖^2) =
    (∑ u, ∑ v, if row u = row v ∧ col u = col v
      then inner ℂ (term u x) (term v x) else 0).re := by sorry

theorem weighted {X H : Type} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (D E : Op H) (A B : Fock.Op X) (v : Fock.Vec X) (x : H) (z w : ℂ) :
    inner ℂ (z • pair D A (pureTensor v x)) (w • pair E B (pureTensor v x)) =
      inner ℂ x ((star z * w * ExteriorSeed.expect v (star A * B)) • (star D * E) x) := by sorry

variable (P : OpenProduct b c g r n) (x y : Assignment b c g r)
theorem gram_summand (ψ : States k l g r) :
    (if P.row x = P.row y ∧ P.col x = P.col y then
      inner ℂ (value P x k l (initial ψ)) (value P y k l (initial ψ)) else 0) =
    inner ℂ ψ (summand P.closed k l 1 (blend x y) ψ) := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Prefixes of the actual Heisenberg evolution. A physical pulse only
has to be checked on the initial operators. The transports, bounds and
matrix-unit identities are then inherited by every intermediate frame. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops NormedSpace
open HaarFlow (Bounded)
variable {g r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
   {Ω : Seed (Op E) g r} {M : ℝ}

abbrev pull (U : unitary (Op E)) := Unitary.conjStarAlgAut ℂ (Op E) U

theorem phase_star {H : Op E} (h : IsSelfAdjoint H) (t : ℝ) : star (phase H t) = phase H (-t) := by sorry

theorem pull_phase (U : unitary (Op E)) (H : Op E) (t : ℝ) :
    pull U (phase H t) = phase (pull U H) t := by sorry

theorem pull_evolve (U : unitary (Op E)) (H : Op E) (t : ℝ) (X : Op E) :
    pull U (evolve H t X) = evolve (pull U H) t (pull U X) := by sorry

theorem pull_norm (U : unitary (Op E)) (X : Op E) (x : E) :
    ‖pull U X x‖ = ‖X (star (U:Op E) x)‖ := by sorry

theorem pull_bound (U : unitary (Op E)) {X : Op E} (h : Bounded M X.toLinearMap) :
    Bounded M (pull U X).toLinearMap := by sorry

def frame (Ω : Seed (Op E) g r) (U : unitary (Op E)) : Frame E :=
  ⟨fun i => pull U (Ω.data i),fun i => pull U (Ω.aux i)⟩

structure Pulse (Ω : Seed (Op E) g r) (M : ℝ) where
  H : Op E
  self : IsSelfAdjoint H
  w : Bool
  q : Bool
  a : Numerical g r
  b : Numerical g r
  undo : Ω.num b * Ω.num a = 1
  scalar : ∀ n, Commute H (Ω.num n)
  other : ∀ i, i ≠ w → Commute H (Ω.data i)
  idle : ∀ i, i ≠ q → Commute H (Ω.aux i)
  dataBound : Bounded M (Ω.num a * Ω.data w * Ω.num b).toLinearMap
  auxBound : Bounded M (Ω.aux q).toLinearMap
  pinned : IsSelfAdjoint (Ω.pin (Ω.num a * Ω.data w * Ω.num b))
  localSelf : IsSelfAdjoint (Ω.aux q)
  dataLaw : Commute (H+Ω.aux q) (Ω.num a * Ω.data w * Ω.num b)
  pinLaw : Commute (H+Ω.aux q) (Ω.pin (Ω.num a * Ω.data w * Ω.num b))
  auxLaw : Commute (H+Ω.pin (Ω.num a * Ω.data w * Ω.num b)) (Ω.aux q)

def Pulse.gate (p : Pulse Ω M) (t : ℝ) : unitary (Op E) :=
  ⟨phase p.H t, phase_unitary _ p.self t⟩

theorem frame_gate (p : Pulse Ω M) (U : unitary (Op E)) (t : ℝ) :
    frame Ω (U * p.gate t) = moved (frame Ω U) (pull U p.H) t := by sorry

def Fixed (Ω : Seed (Op E) g r) (U : unitary (Op E)) : Prop := ∀ a, pull U (Ω.num a) = Ω.num a

theorem fixed_gate (p : Pulse Ω M) (t : ℝ) : Fixed Ω (p.gate t) := by sorry

noncomputable def prior (p : ℕ → Pulse Ω M) (t : ℕ → ℝ) : ℕ → unitary (Op E)
  | 0 => 1
  | n+1 => prior p t n * (p n).gate (t n)

theorem prior_fixed (p : ℕ → Pulse Ω M) (t : ℕ → ℝ) (n : ℕ) : Fixed Ω (prior p t n) := by sorry

theorem pull_pin {U : unitary (Op E)} (h : Fixed Ω U) (X : Op E) :
    pull U (Ω.pin X) = Ω.pin (pull U X) := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Splice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Multiplication, numerical transitions and group pinches of exterior words. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}
open Assignment
abbrev num (A : Numerical g r) (k l : ℕ) : Word k l g r := HaarAction.num (W k l g r) A

theorem num_unit : num (Numerical.unit g r) k l = 1 := by sorry

theorem num_append (A B : Numerical g r) :
    num (A.append B) k l = num A k l * num B k l := by sorry

def pinchWord (M : Word k l g r) : Word k l g r :=
  Matrix.of fun x y => if x.2.1 = y.2.1 then M x y else 0

variable {a : ℕ}
variable (P : OpenProduct a c g r n) (Q : OpenProduct b d g r m)
  (A : Numerical g r) (u : Assignment a c g r) (v : Assignment b d g r)
theorem join_aux :
    aux (P.join Q A) (splice u v) = aux P u * aux Q v := by sorry

theorem join_sets :
    setOK (P.join Q A) (splice u v) ↔ setOK P u ∧ setOK Q v := by sorry

theorem join_legal :
    legal (P.join Q A) (splice u v) ↔ legal P u ∧ legal Q v := by sorry

theorem pin_legal (h : n ≤ 1) :
    legal (P.pin h) u ↔ legal P u ∧ (P.row u).2.1 = (P.col u).2.1 := by sorry

theorem matrix_apply (i j : Alphabet g r) :
    matrix P k l i j = ∑ u, if P.row u = i ∧ P.col u = j then value P u k l else 0 := by sorry

theorem matrix_single :
    matrix P k l = ∑ u, Matrix.single (P.row u) (P.col u) (value P u k l) := by sorry

theorem join_value (hd : P.dual = Q.dual) :
    value (P.join Q A) (splice u v) k l =
      value P u k l * (num A k l (P.col u) (Q.row v)) * value Q v k l := by sorry

theorem join_matrix (hd : P.dual = Q.dual) :
    matrix (P.join Q A) k l = matrix P k l * num A k l * matrix Q k l := by sorry

theorem pin_value (h : n ≤ 1) :
    value (P.pin h) u k l =
    if (P.row u).2.1 = (P.col u).2.1 then value P u k l else 0 := by sorry

theorem pin_matrix (h : n ≤ 1) : matrix (P.pin h) k l = pinchWord (matrix P k l) := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Iterate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common prefix, including an arbitrary spectator space. The extra
factor two in the time envelope pays for the second conjugation. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops
open HaarFlow (Bounded err err_nonneg factor weights weights_nonneg weights_upper)
variable {g r m h : ℕ} [NeZero g]
   {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
   {Ω : Seed (Op E) g r} {ψ : E} {R M v t T δ : ℝ}

theorem advance_gate (p : Pulse Ω M) {U : unitary (Op E)}
    (hn : ∀ a, Bounded 1 (Ω.num a).toLinearMap) (hu : Fixed Ω U)
    (h : Stage Ω (observe ψ) m R v δ (frame Ω U))
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hv : 0 ≤ v) (hd : 0 ≤ δ)
    (hs : |t| *v ≤ 1/8) (ht : |t| ≤ 1/8) :
    Stage Ω (observe ψ) m R (growth v |t|) (factor g M*δ) (frame Ω (U * p.gate t)) := by sorry

theorem growth_upper (hv : 0 ≤ v) (ht : |t| ≤ T) :
    growth v |t| ≤ HaarFlow.growth v (2*T) := by sorry

theorem iterate (p : ℕ → Pulse Ω M) (t : ℕ → ℝ)
    (hn : ∀ a, Bounded 1 (Ω.num a).toLinearMap)
    (hR : 1 ≤ R) (hM : 0 ≤ M) (hd : 0 ≤ δ)
    (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (hs : h*(2*T*(1+8*R)) ≤ 1/2)
    (hstart : Stage Ω (observe ψ) m R R δ (start Ω)) :
    Stage Ω (observe ψ) m R (2*R) (factor g M^h*δ) (frame Ω (prior p t h)) := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Energy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Second moment in the physical seed coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}

open Assignment
variable (P : OpenProduct b c g r n)

theorem gram_cycle (ψ : States k l g r) :
    (∑ i, ∑ j, ‖matrix P k l i j (initial ψ)‖^2) =
      (inner ℂ ψ (expanded P.closed 1 k l ψ)).re := by sorry

def seed (dual : Bool) (D : Design (g*r)) (ψ : States k l g r) (z : Fin D.n) : W k l g r :=
  initial (HaarPair.basisChange k l dual (D.U z) (retained D ψ z))

def test {t : ℕ} (X : Word k l g r) (φ : Fin t → W k l g r) :=
  Real.sqrt (∑ z, ∑ i, ∑ j, ‖X i j (φ z)‖^2)

theorem physical_cycle (D : Design (g*r)) (ψ : States k l g r) :
    (∑ z, ∑ i, ∑ j, ‖matrix P k l i j (seed P.dual D ψ z)‖^2) =
    (∑ z, inner ℂ (retained D ψ z) (expanded P.closed (D.U z) k l (retained D ψ z))).re := by sorry

def Resolved (g r : ℕ) : Prop :=
  ∀ {b c n : ℕ} (Q : Closed b c g r n) z, Resolution (kernel Q z)

theorem physical_padded [NeZero g] [NeZero r]
    (hA : Resolved g r)
    (hd : 0 < d) (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ 3*d) (hb : b ≤ d) (hn : n ≤ u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 128*a ≤ C)
    {D : Design (g*r)} (hD : D.Good (4*m) (Real.exp (-(C*m*L))))
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (∑ z, ∑ i, ∑ j, ‖matrix P k l i j (seed P.dual D ψ z)‖ ^ 2) ≤
      2 * ((g*r:ℕ):ℝ) * (48*d:ℝ)^(48*d) * (g:ℝ)^(2*u) * 2^(c+c) := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Groups
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lifting the independent local exterior representations to group
matrices on the shared padded alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.ExteriorFlow
open Collective Finset
variable {I G J R : Type*} [DecidableEq I] [DecidableEq G] [DecidableEq J] [Ring R]

def grouped (f : I → G) (j : I → J) (B : G → J → J → R) (x y : I) : R :=
  if f x = f y then B (f x) (j x) (j y) else 0

theorem grouped_law {f : I → G} {j : I → J} (hj : Function.Injective fun i => (f i,j i))
    {B : G → J → J → R} (hb : ∀ z, UnitsLaw (B z))
    (hi : ∀ z w, z ≠ w → Independent (B z) (B w)) : Blocks f (grouped f j B) := by sorry

omit [DecidableEq J] [DecidableEq G] in
theorem sum_blocks {K : Type*} {f : I → G} (s : Finset K) {B : K → I → I → R}
    (h : ∀ k, Blocks f (B k)) (hi : ∀ k l, k ≠ l → Independent (B k) (B l)) :
    Blocks f (fun i j => ∑ k ∈ s, B k i j) := by sorry

open HaarLoops

theorem exterior_blocks {g r : ℕ} {B : Fin r → Fin g → (Fin 2 × Fin r) → (Fin 2 × Fin r) → R}
    (hb : ∀ k z, UnitsLaw (B k z))
    (hG : ∀ k z w, z ≠ w → Independent (B k z) (B k w))
    (hK : ∀ k l, k ≠ l → ∀ z w, Independent (B k z) (B l w)) :
    Blocks (fun i : Alphabet g r => i.2.1)
      (fun i j => ∑ k, grouped (fun x : Alphabet g r => x.2.1) (fun x => (x.1,x.2.2)) (B k) i j) := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Leaves
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Single data, exterior and identity leaves on the full physical space. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}

def dataWord (k l g r : ℕ) (dual which : Bool) : Word k l g r :=
  Matrix.of fun x y => pair (letter k l 1 dual which x y) 1

def fieldWord (k l g r : ℕ) (h : Bool) : Word k l g r :=
  Matrix.of fun x y =>
    if x.2.1 = y.2.1 then pair 1 (block h false x y) else 0

def generators (k l g r : ℕ) (dual : Bool) : ExteriorFlow.Seed (Word k l g r) g r :=
  ⟨dataWord k l g r dual,fieldWord k l g r,HaarAction.num (W k l g r)⟩

theorem pair_zero {X H : Type} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Op H) : pair D (0 : Fock.Op X) = 0 := by sorry

open OpenProduct (singleData singleAux constant)
theorem lone (P : OpenProduct b c g r n) (h : P.path = [P.plan.first]) (x y : Alphabet g r) :
    matrix P k l x y =
      if legal P (constant b c x y) then
        pair (P.data (constant b c x y) k l 1) (aux P (constant b c x y)) else 0 := by sorry

theorem lone_data (dual w : Bool) :
    matrix (singleData g r dual w) k l = dataWord k l g r dual w := by sorry

theorem lone_aux (dual q t h free : Bool) (x y : Alphabet g r) :
    matrix (singleAux g r dual q t h free) k l x y =
      if (free = true → x.1 = y.1) ∧ x.2.1 = y.2.1 then
        pair 1 (block h free x y) else 0 := by sorry

theorem lone_field (dual q t h : Bool) :
    matrix (singleAux g r dual q t h false) k l = fieldWord k l g r h := by sorry

theorem lone_identity (dual : Bool) : matrix (OpenProduct.identity g r dual) k l = 1 := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Realize
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical pulse constructor. Coordinates use the same group
projection and numerical matrices as in H.3. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.ExteriorFlow
open Collective HaarLoops Finset
open HaarFlow (Bounded projection)
variable {g r : ℕ} {R : Type} [Ring R] [Algebra ℂ R]
abbrev Mat (g r : ℕ) (R : Type) := Matrix (Alphabet g r) (Alphabet g r) R

def group (i : Alphabet g r) := i.2.1
def num (R : Type) [Ring R] [Algebra ℂ R] (a : Numerical g r) : Mat g r R :=
  Matrix.of fun i j => a.matrix i j • 1

theorem scalar_num (H : R) (a : Numerical g r) :
    Commute (Matrix.scalar (Alphabet g r) H) (num R a) := by sorry

theorem proj_matrix (u : Fin g) :
    num R (projection r u) =
      Matrix.diagonal (fun i : Alphabet g r => if group i = u then (1:R) else 0) := by sorry

omit [Algebra ℂ R] in
theorem diagonal_pin (X : Mat g r R) :
    pinch group X =
    ∑ u : Fin g, (Matrix.diagonal (fun i : Alphabet g r => if group i = u then (1:R) else 0)
      * X * Matrix.diagonal (fun i : Alphabet g r => if group i = u then (1:R) else 0)) := by sorry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
   {Ω : Seed (Op E) g r} {M : ℝ}
   {A B : Alphabet g r → Alphabet g r → R}

omit [CompleteSpace E] in
theorem realize_pin (V : Mat g r R →ₐ[ℂ] Op E)
    (hn : ∀ n, V (num R n) = Ω.num n) (X : Mat g r R) :
    V (pinch group X) = Ω.pin (V X) := by sorry

/-- The matrix-unit laws provide all three commutations in the propagation
induction. The spectral bounds here apply only to the initial matrices. -/
def Pulse.of_units (V : Mat g r R →ₐ[ℂ] Op E)
    (hA : UnitsLaw A) (hB : Blocks group B) (hi : Independent A B)
    (hn : ∀ n, V (num R n) = Ω.num n)
    (w q : Bool) (a b : Numerical g r) (hc : Ω.num b * Ω.num a = 1)
    (hX : V (entry r A) = Ω.num a * Ω.data w * Ω.num b)
    (hC : V (entry r B) = Ω.aux q)
    (hw : ∀ i, i ≠ w → Commute (V (Matrix.scalar _ (coupling r A B))) (Ω.data i))
    (hq : ∀ i, i ≠ q → Commute (V (Matrix.scalar _ (coupling r A B))) (Ω.aux i))
    (bx : Bounded M (V (entry r A)).toLinearMap)
    (bc : Bounded M (V (entry r B)).toLinearMap)
    (sp : IsSelfAdjoint (V (pinch group (entry r A))))
    (sc : IsSelfAdjoint (V (entry r B)))
    (sh : IsSelfAdjoint (V (Matrix.scalar _ (coupling r A B)))) : Pulse Ω M where
  H := V (Matrix.scalar _ (coupling r A B))
  self := sh
  w := w
  q := q
  a := a
  b := b
  undo := hc
  scalar n := by rw [← hn]; exact (scalar_num _ _).map V
  other := hw
  idle := hq
  dataBound := hX ▸ bx
  auxBound := hC ▸ bc
  pinned := by rw [realize_pin V hn,hX] at sp; exact sp
  localSelf := hC ▸ sc
  dataLaw := by simpa only [map_add,hC,hX] using (on_data r hA hi).map V
  pinLaw := by
    have e := pin_commute (auxiliary_support r hB.outside) (on_data r hA hi)
    simpa only [map_add,realize_pin V hn,hC,hX] using e.map V
  auxLaw := by
    simpa only [map_add,realize_pin V hn,hC,hX] using (on_auxiliary r hB hi).map V

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Pin
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Shared-sign representation for all retained projections. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}
theorem num_signs (σ : Signs g) (i j : Alphabet g r) :
    num (Numerical.signs σ r) k l i j =
      if i = j then sign σ i.2.1 • (1 : Module.End ℂ (W k l g r)) else 0 := by sorry

def meanWord (F : Signs g → Word k l g r) : Word k l g r :=
  (Fintype.card (Signs g):ℂ)⁻¹ • ∑ σ, F σ

theorem meanWord_apply (F : Signs g → Word k l g r) (i j : Alphabet g r) :
    meanWord F i j = (Fintype.card (Signs g):ℂ)⁻¹ • ∑ σ, F σ i j := by sorry

theorem meanWord_mul (F : Signs g → Word k l g r) (M : Word k l g r) :
    meanWord F * M = meanWord (fun σ => F σ * M) := by sorry

theorem mul_meanWord (M : Word k l g r) (F : Signs g → Word k l g r) :
    M * meanWord F = meanWord (fun σ => M * F σ) := by sorry

theorem pinch_meanWord (F : Signs g → Word k l g r) :
    pinchWord (meanWord F) = meanWord (fun σ => pinchWord (F σ)) := by sorry

theorem signs_conjugate (M : Word k l g r) (σ : Signs g) (i j : Alphabet g r) :
    (num (Numerical.signs σ r) k l * M * num (Numerical.signs σ r) k l) i j =
    (sign σ i.2.1 * sign σ j.2.1) • M i j := by sorry

theorem pinch_average (M : Word k l g r) :
    pinchWord M = meanWord (fun σ => num (Numerical.signs σ r) k l * M *
      num (Numerical.signs σ r) k l) := by sorry

theorem num_projection (a : Fin g) :
    num (HaarFlow.projection r a) k l =
    (Matrix.diagonal fun i => if i.2.1 = a then 1 else 0 : Word k l g r) := by sorry

theorem pin_eq (dual : Bool) (X : Word k l g r) :
    (generators k l g r dual).pin X = pinchWord X := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Field Map
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Representation of exterior matrix units on the physical data fibers. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarTrace Finset Collective
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ}

variable {X H : Type} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem fibersAux_add (A B : Fock.Op X) :
    pair (1 : Op H) (A+B) = pair 1 A + pair 1 B := by sorry

theorem fibersAux_mul (A B : Fock.Op X) :
    pair (1 : Op H) (A*B) = pair 1 A * pair 1 B := by sorry

theorem fibersAux_scalar (c : ℂ) :
    pair (1 : Op H) (algebraMap ℂ (Fock.Op X) c) =
      algebraMap ℂ (Module.End ℂ (Fibers X H)) c := by sorry

def fibersAux (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Fock.Op X →ₐ[ℂ] Module.End ℂ (Fibers X H) where
  toFun A := pair 1 A
  map_zero' := pair_zero 1
  map_one' := pair_one
  map_add' := fibersAux_add (H:=H)
  map_mul' := fibersAux_mul (H:=H)
  commutes' := fibersAux_scalar (H:=H) (X:=X)

theorem fibersAux_apply (A : Fock.Op X) : fibersAux H A = pair 1 A := by sorry

theorem fibersAux_commute (D : Op H) (A : Fock.Op X) :
    Commute (pair D 1) (fibersAux H A) := by sorry

theorem fibersAux_star [FiniteDimensional ℂ H] (A : Fock.Op X) :
    star (fibersAux H A) = fibersAux H (star A) := by sorry

theorem fibersAux_independent (A B : Fock.Op X) (h : Commute A B) :
    Commute (fibersAux H A) (fibersAux H B) := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Trace expressions in the transported data and exterior coordinates.
The third index counts leaves and pinchings. Every time one unpinched
data factor disappears a factor g is saved in the formal sum. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops Finset
open HaarFlow (Bounded)
variable {g r m d e u w n j : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   {Ω : Seed (Op E) g r} {ψ : E} {R M v δ : ℝ} {F : Frame E} {X Y : Op E}

inductive Word (Ω : Seed (Op E) g r) (F : Frame E) : ℕ → ℕ → ℕ → Op E → Prop
  | empty : Word Ω F 0 0 0 1
  | num (a : Numerical g r) : Word Ω F 0 0 0 (Ω.num a)
  | data (a : Bool) : Word Ω F 1 1 1 (F.data a)
  | aux (a : Bool) : Word Ω F 1 0 1 (F.aux a)
  | mul {d u n e w j : ℕ} {X Y : Op E} :
      Word Ω F d u n X → Word Ω F e w j Y → Word Ω F (d+e) (u+w) (n+j) (X*Y)
  | pin {d u n : ℕ} {X : Op E} :
      Word Ω F d u n X → u ≤ 1 → Word Ω F d 0 (n+1) (Ω.pin X)

theorem Word.power (h : Word Ω F d 0 n X) (i : ℕ) :
    Word Ω F (i*d) 0 (i*n) (X^i) := by sorry

theorem pin_bound (hn : ∀ a, Bounded 1 (Ω.num a).toLinearMap)
    (h : Bounded M X.toLinearMap) (hm : 0 ≤ M) :
    Bounded (g*M) (Ω.pin X).toLinearMap := by sorry

theorem Word.bound (h : Word Ω F d u n X)
    (hn : ∀ a, Bounded 1 (Ω.num a).toLinearMap)
    (hx : ∀ w, Bounded M (F.data w).toLinearMap)
    (hc : ∀ q, Bounded M (F.aux q).toLinearMap) (hg : (g:ℝ) ≤ M) :
    Bounded (M^n) X.toLinearMap := by sorry

theorem Poly.value_right_empty {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸]
    {Ω : Seed 𝔸 g r} (P : Poly Ω) :
    (P.times (empty Ω)).value m = P.value m := by sorry

def Match (Ω : Seed (Op E) g r) (ψ : E) (m : ℕ) (R M v δ : ℝ)
    (d u n : ℕ) (X : Op E) : Prop :=
  ∃ P : Poly Ω, P.Order d u ∧ P.mass R ≤ v^d * g^u ∧ P.mass R ≤ M^n ∧
    Defect (observe ψ) m R P X.toLinearMap (d * M^n * δ)

abbrev Poly.pinLe (P : Poly Ω) (ho : P.Order d u) (hu : u ≤ 1) :
    Poly Ω :=
  {P with term := fun i => (P.term i).pin ((ho i).2.le.trans hu)}

theorem Poly.Order.pinLe {P : Poly Ω} (ho : P.Order d u) (hu : u ≤ 1) :
    (P.pinLe ho hu).Order d 0 := by sorry

theorem Poly.mass_pinLe (P : Poly Ω) (ho : P.Order d u) (hu : u ≤ 1) (R : ℝ) :
    P.mass R = (P.pinLe ho hu).mass R * (g:ℝ)^u := by sorry

theorem Poly.value_pinLe (P S : Poly Ω) (h : P.Order d u) (hu : u ≤ 1) :
    ((P.pinLe h hu).times S).value m =
    ∑ a : Fin g, Ω.num (HaarFlow.projection r a) *
      (P.times ((numerical Ω (HaarFlow.projection r a)).times S)).value m := by sorry

namespace NumericalAction
variable {L : Op E →ₗ[ℂ] E} {P : Poly Ω} {A : Module.End ℂ E}
variable (N : NumericalAction Ω L)

theorem pinLe (h : Defect L m R P A δ) (hp : P.Order d u) (hu : u ≤ 1) :
    Defect L m R (P.pinLe hp hu) (N.pinch A) (g * δ) := by sorry

end NumericalAction

theorem Match.mul (h : Match Ω ψ m R M v δ d u n X)
    (h' : Match Ω ψ m R M v δ e w j Y) (hX : Bounded (M^n) X.toLinearMap)
    (hR : 0 ≤ R) (hm : 0 ≤ M) (hv : 0 ≤ v) (hd : 0 ≤ δ) :
    Match Ω ψ m R M v δ (d+e) (u+w) (n+j) (X*Y) := by sorry

variable [NeZero g]

theorem Match.pin (h : Match Ω ψ m R M v δ d u n X) (hu : u ≤ 1)
    (hn : ∀ a, Bounded 1 (Ω.num a).toLinearMap)
    (hR : 0 ≤ R) (hg : (g:ℝ) ≤ M) (hd : 0 ≤ δ) :
    Match Ω ψ m R M v δ d 0 (n+1) (Ω.pin X) := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Normal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reduction of all exterior products including nested pinches and arbitrary numerical factors. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}
variable {v : ℕ} {dual : Bool} {X Y : Word k l g r}

inductive Reduced (dual : Bool) : ℕ → ℕ → Word k l g r → Prop where
  | numerical (A : Numerical g r) : Reduced dual 0 0 (num A k l)
  | indexed {b c d u : ℕ} (A : Numerical g r) (P : OpenProduct b c g r u)
      (B : Numerical g r) (h : P.dual = dual) (hd : 0 < d) (hb : b ≤ d)
      (ht : b+c+2*u ≤ 3*d) :
      Reduced dual d u (num A k l * matrix P k l * num B k l)

inductive Normal (dual : Bool) (d u : ℕ) : Word k l g r → Prop where
  | base {X : Word k l g r} : Reduced dual d u X → Normal dual d u X
  | mean (F : Signs g → Word k l g r) : (∀ σ, Normal dual d u (F σ)) →
      Normal dual d u (meanWord F)

theorem Reduced.mul (hx : Reduced dual d u X) (hy : Reduced dual n m Y) :
    Reduced dual (d+n) (u+m) (X*Y) := by sorry

theorem Normal.mul (hx : Normal dual d u X) (hy : Normal dual n m Y) :
    Normal dual (d+n) (u+m) (X*Y) := by sorry

theorem Reduced.pin_one (hx : Reduced dual d 1 X) :
    Reduced dual d 0 (pinchWord X) := by sorry

theorem Normal.pin (hx : Normal dual d u X) (hu : u ≤ 1) :
    Normal dual d 0 (pinchWord X) := by sorry

theorem normalize (h : ExteriorFlow.Product (generators k l g r dual) d u X) : Normal dual d u X := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Field Units
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The alphabet block used by each auxiliary pulse, with zero entries
between groups and r unscaled exterior copies within one group. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarTrace Finset Collective
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ}

open ExteriorPulse (Row unit unit_star unit_commute)
open ExteriorFlow (group Blocks)

def rowOf (x : Alphabet g r) : Row r := ExteriorSeed.row (flag x.1) x.2.2

theorem rowOf_eq {x y : Alphabet g r} (h : group x = group y) : rowOf x = rowOf y ↔ x = y := by sorry

def sectorUnits (γ : Bool × Fin g) (i j : Row r) : Fock.Op (Register g r) :=
  ∑ t : Fin r, unit Unit (γ,t) i j

theorem sector_independent {γ η : Bool × Fin g} (h : γ ≠ η) :
    Independent (sectorUnits (r:=r) γ) (sectorUnits η) := by sorry

def rawFieldUnits (q : Bool) (i j : Alphabet g r) : Fock.Op (Register g r) :=
  if group i = group j then sectorUnits (q, group i) (rowOf i) (rowOf j) else 0

def fieldUnits (k l g r : ℕ) (q : Bool) (i j : Alphabet g r) : Module.End ℂ (W k l g r) :=
  fibersAux (States k l g r) (rawFieldUnits q i j)

theorem rawField_adj (q : Bool) : AdjointUnits (rawFieldUnits (g:=g) (r:=r) q) := by sorry

theorem rawField_independent {a b : Bool} (h : a ≠ b) :
    Independent (rawFieldUnits (g:=g) (r:=r) a) (rawFieldUnits b) := by sorry

theorem rawField_blocks (q : Bool) : Blocks group (rawFieldUnits (g:=g) (r:=r) q) := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Trace replacement for bounded exterior entries. Unlike quadratures,
each exterior entry is bounded on the full state space. Thus the defect
can be estimated directly on the ket before taking the trace. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.ExteriorFlow
open HaarLoops
open HaarFlow (Bounded)
variable {g r m d u n : ℕ} [NeZero g]
    {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {Ω : Seed (Op E) g r} {ψ : E} {R M v δ ρ : ℝ} {F : Frame E} {X : Op E}
    {tr : E →ₗ[ℂ] V}

theorem Word.matched (h : Word Ω F d u n X)
    (hn : ∀ a, Bounded 1 (Ω.num a).toLinearMap)
    (hx : ∀ w, Bounded M (F.data w).toLinearMap)
    (hc : ∀ q, Bounded M (F.aux q).toLinearMap)
    (hs : Stage Ω (observe ψ) m R v δ F)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hd : 0 ≤ δ)
    (hg : (g:ℝ) ≤ M) (hw : g*v ≤ M) :
    Match Ω ψ m R M v δ d u n X := by sorry

omit [NeZero g] in
theorem Match.trace (h : Match Ω ψ m (ρ^2) M v δ d u n X)
    (hi : Initial Ω m ρ (observe ψ) tr)
    (ht : ∀ x, ‖tr x‖ ≤ (2*((g*r:ℕ):ℝ))^2 * ‖x‖) :
    ‖tr (X ψ)‖ ≤ 2*((g*r:ℕ):ℝ) * (v^d * g^u) + (2*((g*r:ℕ):ℝ))^2*(d*M^n*δ) := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Haar Evaluate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Evaluation of a word in the true exterior vacuum and coherent seed. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 935
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate
attribute [local instance 9000] space_complete
variable {b c n g r k l d m u : ℕ} {δ : ℝ}
abbrev Total (k l g r : ℕ) (D : Design (g*r)) :=
  PiLp 2 (fun _ : Alphabet g r × Alphabet g r => PiLp 2 (fun _ : Fin D.n => W k l g r))

def evaluate (dual : Bool) (D : Design (g*r)) (ψ : States k l g r) (X : Word k l g r) :
    Total k l g r D :=
  WithLp.toLp 2 (fun ij => WithLp.toLp 2 (fun z =>
    X ij.1 ij.2 (seed dual D ψ z)))

theorem evaluate_energy (dual : Bool) (D : Design (g*r)) (ψ : States k l g r)
    (X : Word k l g r) :
    ‖evaluate dual D ψ X‖ ^ 2 =
      ∑ i, ∑ j, ∑ z, ‖X i j (seed dual D ψ z)‖ ^ 2 := by sorry

theorem evaluate_mean (dual : Bool) (D : Design (g*r)) (ψ : States k l g r)
    (F : Signs g → Word k l g r) :
    evaluate dual D ψ (meanWord F) =
    (Fintype.card (Signs g):ℂ)⁻¹ • ∑ σ, evaluate dual D ψ (F σ) := by sorry

theorem resolved [NeZero r] : Resolved g r := by sorry

theorem initial_inner (ψ φ : States k l g r) :
    inner ℂ (initial ψ) (initial φ) = inner ℂ ψ φ := by sorry

theorem seed_energy (D : Design (g*r)) (dual : Bool) (ψ : States k l g r) (h : ‖ψ‖ = 1) :
    (∑ z, ‖seed dual D ψ z‖^2) = 1 := by sorry

theorem evaluate_numerical (dual : Bool) (D : Design (g*r)) (ψ : States k l g r)
    (hψ : ‖ψ‖ = 1) (A : Numerical g r) :
    ‖evaluate dual D ψ (num A k l)‖ ^ 2 ≤ 2 * ((g*r:ℕ):ℝ) := by sorry

theorem sum_rotate {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]
    (F : I → J → Z → ℝ) :
    (∑ i, ∑ j, ∑ z, F i j z) = ∑ z, ∑ i, ∑ j, F i j z := by sorry

end FourierSchur.ExteriorHaar

end
end

-- Exterior Field Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An individual exterior site is contractive on all fibers, including
the orthogonal complement of the prepared alternating subspace. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarTrace Finset Collective
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ}

open HaarFlow (Bounded)
open ExteriorPulse (Row Slot site_star)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem partial_contract [FiniteDimensional ℂ H] {A : Module.End ℂ H}
    (h : A * star A * A = A) (x : H) : ‖A x‖ ≤ ‖x‖ := by sorry

theorem site_contract [FiniteDimensional ℂ H] {Γ : Type} [DecidableEq Γ] [Fintype Γ]
    (s : Slot Γ r) (i j : Row r)
    (x : Fibers (ExteriorPulse.Register Unit Γ r) H) :
    ‖fibersAux H (ExteriorPulse.site Unit s i j) x‖ ≤ ‖x‖ := by sorry

theorem sector_bound (γ : Bool × Fin g) (i j : Row r) [FiniteDimensional ℂ H]
    (x : Fibers (Register g r) H) :
    ‖fibersAux H (sectorUnits γ i j) x‖ ≤ (r:ℝ) * ((r:ℝ) * ‖x‖) := by sorry

theorem field_unit_bound (k l g r : ℕ) (q : Bool) (i j : Alphabet g r) :
    Bounded (E:=W k l g r) ((r:ℝ)*r) (fieldUnits k l g r q i j) := by sorry

end FourierSchur.ExteriorHaar

end
end
