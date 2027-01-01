import Reference.Arithmetic.ModularOperations
import Reference.Interactions.AlphabetTransport
import Reference.ExteriorPowers.MomentEstimates
import Reference.Interactions.QueryCapacity
import Reference.Interactions.PriceChecked
import Reference.Uniformity.LetterEncoding
import Reference.Interactions.LedgerChosen
import Reference.Interactions.ShareNarrow
import Reference.SchurTransform.RefinementCircuit
import Reference.Gaussian.Sign
import Mathlib.Logic.Equiv.Fin.Rotate
import Reference.Interactions.NextBandFinish
import Reference.AlphabetCircuits.ScheduleCutoff
import Reference.AlphabetCircuits.GridRequestTM
import Reference.Interactions.LedgerNarrow
import Reference.RowOperations.RowRecursionPathRead
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.Recursion.RecursionNodeBatch
import Reference.TensorPowers.ControlledTransform
import Mathlib.Analysis.Real.Pi.Bounds
import Reference.QueryCircuits.QueryKeyCost
import Reference.AlphabetCircuits.GridSurround
import Reference.Interactions.NextPrintGrid
import Reference.Interactions.NextTracePlan
import Reference.Interactions.LinkPlan
import Reference.CircuitPrimitives.SmallQFTLog

-- Register Bus Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit program certificates retain the actual profile, amplitude,
frequency and signed gain for every short interval. The list is in the
execution order of the circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.RegisterBus.Program
open QueryCoefficients QuerySegments Set NormedSpace

structure Segment (q : ℕ) where
  g : Fin q → Profile
  amp : Fin q → ℝ
  freq : ℝ
  gain : ℝ

variable {R : Type*} [CStarAlgebra R] {q n : ℕ} {ε : ℝ}

def Good (ε : ℝ) (s : Segment q) :=
  (∀ i, Valid (s.g i)) ∧ (∀ i, |s.amp i| ≤ 1) ∧ 0 ≤ s.freq ∧ |s.gain| ≤ ε

def signal (Z : Fin q → R) (s : Segment q) (t : ℝ) :=
  s.gain • ∑ i, (s.amp i * value (s.g i) t (s.freq*t)) • Z i

def word (L p : ℕ) (s : Segment q) :=
  QueryPulse.word L p s.g s.amp s.freq s.gain

def compile (L p : ℕ) (xs : List (Segment q)) := xs.flatMap (word L p)

inductive Run (Z : Fin q → R) (ε : ℝ) : List (Segment q) → R → Prop
| empty : Run Z ε [] 1
| one (s : Segment q) (V : ℝ → R) (hk : Good ε s) (h0 : V 0 = 1)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, V t ∈ unitary R)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt V (signal Z s t * V t) t) :
    Run Z ε [s] (V 1)
| join {u v : List (Segment q)} {U V : R} (hu : Run Z ε u U) (hv : Run Z ε v V) :
    Run Z ε (v++u) (U*V)

namespace Run
variable {Z : Fin q → R} {X W : R} {xs : List (Segment q)} {s : Segment q}

theorem uses (h : Run Z ε xs W) : Uses (Signal Z ε) xs.length W := by sorry

theorem good (h : Run Z ε xs W) : ∀ s ∈ xs, Good ε s := by sorry

theorem orbit {U : ℝ → R} (hk : Good ε s)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, U t ∈ unitary R)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt U (signal Z s t * U t) t) :
    Run Z ε [s] (U 1 * star (U 0)) := by sorry

theorem subdivision (U : ℕ → ℝ → R) (S : ℕ → Segment q)
    (hk : ∀ i < n, Good ε (S i))
    (hu : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, U i t ∈ unitary R)
    (hd : ∀ i < n, ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (U i) (signal Z (S i) t * U i t) t)
    (hc : ∀ i, U i 1 = U (i+1) 0) :
    Run Z ε ((List.range n).map S) (U n 0 * star (U 0 0)) := by sorry

theorem constant (hX : star X = -X) (hg : Good ε s) (hs : ∀ t, signal Z s t = X) :
    Run Z ε [s] (exp X) := by sorry

theorem repeat_frame (hX : star X = -X) {r : ℝ} (hg : Good ε s)
    (hs : ∀ t, signal Z s t = r • X) (n : ℕ) :
    Run Z ε (List.replicate n s) (exp (((n:ℝ)*r) • X)) := by sorry

theorem frame (hn : 0 < n) (hX : star X = -X) {r : ℝ} (hg : Good ε s)
    (hs : ∀ t, signal Z s t = (r / n) • X) :
    Run Z ε (List.replicate n s) (exp (r • X)) := by sorry

end Run

def flat (a : Fin q → ℝ) (b : ℝ) : Segment q := ⟨fun _ => .constant,a,0,b⟩

theorem flat_good (a : Fin q → ℝ) (ha : ∀ i, |a i| ≤ 1) {b : ℝ} (hb : |b| ≤ ε) :
    Good ε (flat a b) := by sorry

theorem flat_value (Z : Fin q → R) (a : Fin q → ℝ) (b t : ℝ) :
    signal Z (flat a b) t = b • ∑ i, a i • Z i := by sorry

end FourierSchur.RegisterBus.Program

end
end

-- Retained Registers Rounding
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. A single angle grid works under every admissible rescaling -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.RetainedRegisters
open QueryPulse

open GridSymbol QueryCoefficients Pulse Duhamel DuhamelTangent Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q L p m : ℕ}
  {Y : Fin q → End E} {A Z ν s : ℝ}

open QueryPrecision

theorem grid_error {f : ℝ} (hf : |f| ≤ 1) (F : Flow Y)
    (h : DuhamelComparison.Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m))
    (w : Pulse.Word (Fin q)) (hw : ∀ a ∈ w, |a.2| ≤ 1) (B : ℝ) (v : E) (hv : ‖v‖ = 1) :
    ‖evolve F (quantize (bits B L) w) f v - evolve F w f v‖ ≤
      w.length * (Real.exp (Z*L) * (L:ℝ)^m * Real.exp (-B*L)) := by sorry

theorem common_grid {f : ℝ} (hf : |f| ≤ 1) (F : Flow Y)
    (h : DuhamelComparison.Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m))
    (w : Pulse.Word (Fin q)) (hw : ∀ a ∈ w, |a.2| ≤ 1)
    (d : ℕ) (hl : w.length ≤ L^d) (A : ℝ) (v : E) (hv : ‖v‖ = 1) :
    ‖evolve F (quantize (angleBits L d m A Z) w) f v - evolve F w f v‖ ≤
      Real.exp (-A*L) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Register Bus Finite
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Three arrays of finite-chart segments, including both endpoint corrections.
Their order and all coefficients are fixed by the mesh and the scale. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.RegisterBus.Program
open Set NormedSpace Filter Topology Connection ConnectionCommute QueryCoefficients
open QuerySegments (Mesh edge cutoff location logisticField logistic_derivative edge_left
  edge_right logistic_mem scale_bound strip_star regularized_value)

variable {R : Type*} [CStarAlgebra R] {X Y W : R} {T δ ε b : ℝ} {n q : ℕ}
  {Z : Fin (q+1) → R}

def finiteEntry (q n : ℕ) (T b : ℝ) : Segment (q+1) :=
  flat (fun i => if i=0 then 0 else 1) ((-T / n)*b)

def finiteExit (q n : ℕ) (T b : ℝ) : Segment (q+1) :=
  flat (fun i => if i=0 then 1 else 0) ((T / n)*b)

def finiteCell (q n : ℕ) (T b : ℝ) (i : ℕ) : Segment (q+1) :=
  ⟨fun j => .finite (decide (j ≠ 0)) (location T n i) (2*edge T/n),
    fun _ => 1,0,(2*edge T/n)*b⟩

def finitePlan (q n : ℕ) (T b : ℝ) :=
  List.replicate n (finiteEntry q n T b) ++
    ((List.range n).map (finiteCell q n T b) ++ List.replicate n (finiteExit q n T b))

theorem finite_length (q n : ℕ) (T b : ℝ) :
    (finitePlan q n T b).length = 3*n := by sorry

theorem finite_good (h : Mesh T δ n) (hs : δ*|b| ≤ ε) (q i : ℕ) :
    Good ε (finiteCell q n T b i) := by sorry

theorem finite_signal (hX : X = b • ∑ j : Fin q, Z j.succ) (hY : Y = b • Z 0)
    (T : ℝ) (n i : ℕ) (t : ℝ) :
    signal Z (finiteCell q n T b i) t = logisticField X Y (location T n i) (2*edge T/n) t := by sorry

theorem finite_interior (h : Mesh T δ n) (hs : δ*|b| ≤ ε)
    (hX : X = b • ∑ j : Fin q, Z j.succ) (hY : Y = b • Z 0) {U : ℝ → R}
    (hu : ∀ x ∈ Ioo (0:ℝ) 1, U x ∈ unitary R)
    (hd : ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt U (phi X Y y * U y) y) :
    Run Z ε ((List.range n).map (finiteCell q n T b))
      (U (1-cutoff T) * star (U (cutoff T))) := by sorry

theorem finite (h : Mesh T δ n) (hs : δ*|b| ≤ ε)
    (hX : X = b • ∑ j : Fin q, Z j.succ) (hY : Y = b • Z 0) (hw : Phi X Y W) :
    ∃ V, Run Z ε (finitePlan q n T b) V ∧ ‖V-W‖ ≤ (2*‖Y‖+2*‖X‖) * cutoff T := by sorry

end FourierSchur.RegisterBus.Program

end
end

-- Register Bus Split
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Four arrays for the oscillatory chart. The two central arrays form one
geometric progression of twice the mesh length. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.RegisterBus.Program
open Set NormedSpace Filter Topology Connection ConnectionCommute QueryCoefficients
open QuerySegments (Mesh cutoff start stretch oscillatory oscillatory_deriv sample
  interpolate average scale_bound strip_star regularized_value stretch_end)
open Transport (cis)
variable {R : Type*} [CStarAlgebra R] {B P Q W : R} {T δ ε b : ℝ} {n : ℕ}
  {Z : Fin 3 → R}

def splitEntry (n : ℕ) (T b : ℝ) : Segment 3 :=
  flat (fun i => if i=0 then 1 else 0) ((-T / n)*b)

def splitExit (n : ℕ) (T b : ℝ) : Segment 3 :=
  flat (fun _ => 1/3) ((-T / n)*b)

def splitCell (n : ℕ) (T b : ℝ) (i : ℕ) : Segment 3 :=
  ⟨fun j => .infinite (start T n i) (sample j) (stretch T n),
    fun _ => 1,start T n i*stretch T n,stretch T n*b⟩

def splitPlan (n : ℕ) (T b : ℝ) :=
  List.replicate n (splitEntry n T b) ++
    ((List.range (2*n)).map (splitCell n T b) ++ List.replicate n (splitExit n T b))

theorem split_length (n : ℕ) (T b : ℝ) :
    (splitPlan n T b).length = 4*n := by sorry

theorem split_good (h : Mesh T δ n) (hs : δ*|b| ≤ ε) (i : ℕ) :
    Good ε (splitCell n T b i) := by sorry

theorem split_signal (hZ : ∀ i, Infinity.field B P Q (sample i) = b • Z i)
    (T : ℝ) (n i : ℕ) (t : ℝ) :
    signal Z (splitCell n T b i) t = oscillatory B P Q (start T n i) (stretch T n) t := by sorry

theorem split_interior (h : Mesh T δ n) (hs : δ*|b| ≤ ε)
    (hZ : ∀ i, Infinity.field B P Q (sample i) = b • Z i) {U : ℝ → R}
    (hu : ∀ x > 0, U x ∈ unitary R)
    (hd : ∀ y > 0, HasDerivAt U (twist B P Q y * U y) y) :
    Run Z ε ((List.range (2*n)).map (splitCell n T b))
      (U (cutoff T)⁻¹ * star (U (cutoff T))) := by sorry

theorem split_plan (h : Mesh T δ n) (hs : δ*|b| ≤ ε)
    (hZ : ∀ i, Infinity.field B P Q (sample i) = b • Z i) (hw : Split B P Q W) :
    ∃ V, Run Z ε (splitPlan n T b) V ∧ ‖V-W‖ ≤ twistCost B P Q * cutoff T := by sorry

end FourierSchur.RegisterBus.Program

end
end

-- Retained Registers Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All legal clock labels can be treated at once in a finite product
C*-algebra. This synchronizes connection subdivision before a word is
chosen and never amounts to a separate physical program per value. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open Set Filter Connection ConnectionCommute
open scoped Topology
variable {J A : Type} [Fintype J] [CStarAlgebra A] {X Y W B P Q : J → A}

theorem exp_apply (x : J → A) (j : J) :
    (NormedSpace.exp x) j = NormedSpace.exp (x j) := by sorry

omit [Fintype J] in
theorem joint_unit (h : ∀ j, W j ∈ unitary A) : W ∈ unitary (J → A) := by sorry

omit [Fintype J] in
theorem eval_unit (h : W ∈ unitary (J → A)) (j : J) : W j ∈ unitary A := by sorry

theorem joint_phi (h : ∀ j, Phi (X j) (Y j) (W j)) : Phi X Y W := by sorry

theorem joint_split (h : ∀ j, Split (B j) (P j) (Q j) (W j)) : Split B P Q W := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Segments
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Synchronization of the G.1 pulse formula. A single unrounded word
is selected before quantifying over the digital input. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QueryPulse QuerySegments QueryCoefficients Pulse Duhamel DuhamelTangent Set
variable {E U J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Fintype J] [CompleteSpace U]
    {q L p m n : ℕ} {Y : Fin q → End E} {A C : ℝ}
    {Z : Fin q → (U →L[ℂ] U)} {W : J → (U →L[ℂ] U)}
    {e : E →ₗᵢ[ℂ] U} {f : J → ℝ}

def batch (f : J → ℝ) (Z : Fin q → (U →L[ℂ] U)) (i : Fin q) (j : J) :=
  f j • Z i

omit [Fintype J] in
theorem speed (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z Y)
    (g : Fin q → Profile) (α : Fin q → ℝ) (ν s : ℝ) (j : J) (t : ℝ) (v : E) :
    ((s • ∑ i, (α i * value (g i) t (ν*t)) • batch f Z i) j) (e v) =
      e (((f j*s:ℝ):ℂ) • velocity Y g α ν t v) := by sorry

variable [CompleteSpace E]

theorem analog (F : Flow Y) (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (h : DuhamelComparison.Uniform Y L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z Y) (hf : ∀ j, |f j| ≤ 1)
    (g : Fin q → Profile) (α : Fin q → ℝ) (ν s : ℝ)
    (hg : ∀ i, Valid (g i)) (ha : ∀ i, |α i| ≤ 1)
    (hν : 0 ≤ ν) (hs : |s| ≤ allowance L p m A C)
    {H V : ℝ → J → (U →L[ℂ] U)}
    (hi : ∀ t, H t = s • ∑ i, (α i * value (g i) t (ν*t)) • batch f Z i)
    (h0 : V 0 = 1) (hV : ∀ t ∈ Icc (0:ℝ) 1, V t ∈ unitary (J → (U →L[ℂ] U)))
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt V (H t * V t) t)
    (j : J) (v : E) (hv : ‖v‖ = 1) :
    ‖e (evolve F (QueryPulse.word L p g α ν s) (f j) v) - V 1 j (e v)‖ ≤
      Real.exp (-A*L) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bounds for the program before and after rounding. The same concrete
list of coefficient profiles works simultaneously for all signs and
clock labels, including the zero value. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QueryPulse QuerySegments QueryCoefficients Pulse Duhamel DuhamelTangent Set
open RegisterBus
open RegisterBus.Program (Segment Run)
variable {E U J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Fintype J] [CompleteSpace U]
    {q L p m n : ℕ} {Y : Fin q → End E} {A C : ℝ}
    {Z : Fin q → (U →L[ℂ] U)} {W : J → (U →L[ℂ] U)}
    {e : E →ₗᵢ[ℂ] U} {f : J → ℝ} {xs : List (Segment q)}

theorem precise (F : Flow Y) (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (h : DuhamelComparison.Uniform Y L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z Y) (hf : ∀ j, |f j| ≤ 1)
    (hu : Run (batch f Z) (allowance L p m A C) xs W) :
    let w := Program.compile L p xs
    w.map Prod.fst = pattern L p q xs.length ∧
    w.length ≤ xs.length * L^(expn p) ∧ (∀ a ∈ w, |a.2| ≤ 1) ∧
    ∀ j v, ‖v‖ = 1 →
      ‖e (evolve F w (f j) v) - W j (e v)‖ ≤ (xs.length:ℝ) * Real.exp (-A*L) := by sorry

theorem backwards (r : ℝ) (w : Pulse.Word (Fin q)) :
    reverseWord (scaled r w) = scaled r (reverseWord w) := by sorry

theorem rounded (F : Flow Y) (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (h : DuhamelComparison.Uniform Y L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z Y) (hf : ∀ j, |f j| ≤ 1)
    (hu : Run (batch f Z) (allowance L p m (A+1) C) xs W)
    (hd : xs.length ≤ L^n) (ht : 2 * Nat.factorial (n+1) ≤ L) :
    let w := Program.compile L p xs
    w.map Prod.fst = pattern L p q xs.length ∧
    w.length ≤ L^(n + expn p) ∧ (∀ a ∈ w, |a.2| ≤ 1) ∧
    let z := quantize (angleBits L (n + expn p) m (A+1) C) w
    (∀ a ∈ z, |a.2| ≤ 1) ∧ (∀ a ∈ reverseWord z, |a.2| ≤ 1) ∧
    ∀ j v, ‖e (evolve F z (f j) v) - W j (e v)‖ ≤ Real.exp (-A*L) * ‖v‖ ∧
      ‖e (evolve F (reverseWord z) (f j) v) - star (W j) (e v)‖ ≤
        Real.exp (-A*L) * ‖v‖ := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A polynomial bound for the common register word and its inverse,
including the endpoint tail of the connection. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QueryPulse QuerySegments Pulse Duhamel RegisterBus
open RegisterBus.Program (Segment Run)
variable {E U J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Fintype J] [CompleteSpace U]
    {q L p m n r : ℕ} {Y : Fin q → End E} {A C K : ℝ}
    {Z : Fin q → (U →L[ℂ] U)} {W V : J → (U →L[ℂ] U)}
    {e : E →ₗᵢ[ℂ] U} {f : J → ℝ} {xs : List (Segment q)}

def Grid (f : J → ℝ) (e : E →ₗᵢ[ℂ] U) {Y : Fin q → End E}
    (F : Flow Y) (L p m r n : ℕ) (A C : ℝ) (W : J → (U →L[ℂ] U))
    (w : Pulse.Word (Fin q)) : Prop :=
  w.map Prod.fst = pattern L p q (n * meshSize L p m r A C) ∧
  w.length ≤ L^lengthExponent p m r A C ∧ (∀ a ∈ w, |a.2| ≤ 1) ∧
  let z := quantize (angleBits L (lengthExponent p m r A C) m (A+1) C) w
  (∀ a ∈ z, |a.2| ≤ 1) ∧ (∀ a ∈ reverseWord z, |a.2| ≤ 1) ∧
  ∀ j v, ‖e (evolve F z (f j) v) - W j (e v)‖ ≤ 2 * Real.exp (-A*L) * ‖v‖ ∧
    ‖e (evolve F (reverseWord z) (f j) v) - star (W j) (e v)‖ ≤
      2 * Real.exp (-A*L) * ‖v‖

theorem finish (F : Flow Y) (hl : Parameters L p m r A C K) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (h : DuhamelComparison.Uniform Y L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z Y) (hf : ∀ j, |f j| ≤ 1)
    (hu : Run (batch f Z) (allowance L p m (A+1) C) xs V)
    (hn : n ≤ 4) (hd : xs.length = n * meshSize L p m r A C)
    (he : ‖V-W‖ ≤ Real.exp (-(A+1)*L)) :
    Grid f e F L p m r n A C W (Program.compile L p xs) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Plan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit profile arrays and certified common-angle grids for (6.2)
and (6.3) with a coherent retained clock label. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QuerySegments Connection ConnectionCommute Pulse Duhamel RegisterBus
variable {E U J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Fintype J] [CompleteSpace U]
    {q L p m r : ℕ} {A C K b : ℝ} {X Y B P Q : J → (U →L[ℂ] U)}
    {W : J → (U →L[ℂ] U)} {e : E →ₗᵢ[ℂ] U} {f : J → ℝ}

def finiteWord (q L p m r : ℕ) (A C K b : ℝ) :=
  Program.compile L p
    (Program.finitePlan q (meshSize L p m r A C) (horizon L A K) b)

def splitWord (L p m r : ℕ) (A C K b : ℝ) :=
  Program.compile L p (Program.splitPlan (meshSize L p m r A C) (horizon L A K) b)

theorem finite_grid {Z : Fin (q+1) → (U →L[ℂ] U)} {G : Fin (q+1) → End E}
    (F : Flow G) (hl : Parameters L p m r A C K)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z G) (hf : ∀ j, |f j| ≤ 1)
    (hb : |b| ≤ (L:ℝ)^r) (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp (K*L))
    (hX : X = b • ∑ i : Fin q, batch f Z i.succ) (hY : Y = b • batch f Z 0)
    (hw : ∀ j, Phi (X j) (Y j) (W j)) :
    Grid f e F L p m r 3 A C W (finiteWord q L p m r A C K b) := by sorry

theorem split_grid {Z : Fin 3 → (U →L[ℂ] U)} {G : Fin 3 → End E}
    (F : Flow G) (hl : Parameters L p m r A C K)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z G) (hf : ∀ j, |f j| ≤ 1)
    (hb : |b| ≤ (L:ℝ)^r) (ht : twistCost B P Q ≤ Real.exp (K*L))
    (hZ : ∀ i, Infinity.field B P Q (sample i) = b • batch f Z i)
    (hw : ∀ j, Split (B j) (P j) (Q j) (W j)) :
    Grid f e F L p m r 4 A C W (splitWord L p m r A C K b) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Form
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Specialize the product estimate before instantiating generators. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QueryFlow QuerySegments QuerySegmentsFlow MixedConnection WordCasimir
open ConnectionCommute Connection
attribute [local instance 2500] InnerProductSpace.toNormedSpace

variable {J S : Type} [Fintype J] [Fintype S] [DecidableEq S]
    {k d q w L p r : ℕ} {C D A h : ℝ}
    {f : J → ℝ} {X Y B P Q W : J → HilbertConnection.Op (Space S (Fin d))}

theorem finite_form {T : Submodule ℂ (V k d)}
    (e : Sector T →ₗᵢ[ℂ] Space S (Fin d))
    (G : Fin (q+1) → Duhamel.End (Sector T)) (F : Duhamel.Flow G)
    (Z : Fin (q+1) → HilbertConnection.Op (Space S (Fin d)))
    (hd : Data k d w L p r C D A h)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform (E:=Sector T) G L
      (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (hr : Realizes (E:=Sector T) (U:=Space S (Fin d))
      (AlgHom.id ℂ (HilbertConnection.Op (Space S (Fin d)))) e Z G)
    (hf : ∀ j, |f j| ≤ 1)
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp ((1+12*C)*L))
    (hx : X = (-D*h) • ∑ i : Fin q, batch f Z i.succ)
    (hy : Y = (-D*h) • batch f Z 0)
    (hw : ∀ j, Phi (X j) (Y j) (W j)) :
    Grid (E:=Sector T) (U:=Space S (Fin d)) (Y:=G)
      f e F L p 9 r 3 A (5*C+1) W (finiteWord q L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by sorry

theorem split_form {T : Submodule ℂ (V k d)}
    (e : Sector T →ₗᵢ[ℂ] Space S (Fin d))
    (G : Fin 3 → Duhamel.End (Sector T)) (F : Duhamel.Flow G)
    (Z : Fin 3 → HilbertConnection.Op (Space S (Fin d)))
    (hd : Data k d w L p r C D A h)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform (E:=Sector T) G L
      (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (hr : Realizes (E:=Sector T) (U:=Space S (Fin d))
      (AlgHom.id ℂ (HilbertConnection.Op (Space S (Fin d)))) e Z G)
    (hf : ∀ j, |f j| ≤ 1)
    (ht : twistCost B P Q ≤ Real.exp ((1+12*C)*L))
    (hz : ∀ i, Infinity.field B P Q (sample i) = (-D*h) • batch f Z i)
    (hw : ∀ j, Split (B j) (P j) (Q j) (W j)) :
    Grid (E:=Sector T) (U:=Space S (Fin d)) (Y:=G)
      f e F L p 9 r 4 A (5*C+1) W (splitWord L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Bit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single selected wire controls an entire physically billed pulse.
Its query list occurs once, independently of the number of labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model Control GridFlagAux SchurControl ShuffleLift
open QueryPhysical (Library Extended Billed)
open InteractionLayerLedger (Guard control)
open InteractionLayerPrice (Paid)
open SmallCycleControl (tagged)
variable {n N a B F g : ℕ} {X J : Type} [Fintype J] {H δ : ℝ}
  {lib : Library} {l : List ℕ} {τ : J → Bits a}

theorem wire (i : Fin a) {c : Circuit N} (hc : Billed (Extended lib) c g l) :
    ∃ d : Circuit (a+N), ∃ f ≤ 22*g, Billed (Extended (Guard lib)) d f l ∧
    ∀ (u : Bits a) (x : Space N),
      run d (tagged u x) = tagged u (if u i then run c x else x) := by sorry

def choose (τ : J → Bits a) (i : Fin a) (x y : X → J → Space n) (z : X) (j : J) :=
  if τ j i then y z j else x z j

theorem wire_error (ht : Function.Injective τ) (i : Fin a) (h : n ≤ N)
    {c : Circuit N} {d : Circuit (a+N)}
    (hw : ∀ (u : Bits a) (x : Space N),
      run d (tagged u x) = tagged u (if u i then run c x else x))
    (x y : J → Space n) (he : ∀ j, τ j i = true →
      ‖run c (ReachPad h (x j)) - ReachPad h (y j)‖ ≤ δ * ‖x j‖)
    (hδ : 0 ≤ δ) (hx : ‖store τ x‖ ≤ 1) :
    ‖run d (ReachPad (Nat.add_le_add_left h a) (store τ x)) -
      ReachPad (Nat.add_le_add_left h a)
        (store τ (fun j => if τ j i then y j else x j))‖ ≤ δ := by sorry

def weight (x : Space n) : ℂ := (‖x‖ : ℂ)

theorem restore (x y : Space n) (h : ‖y‖ ≤ ‖x‖) :
    weight x • ((weight x)⁻¹ • y) = y := by sorry

theorem normalized (x : Space n) : ‖(weight x)⁻¹ • x‖ ≤ 1 := by sorry

theorem one (ht : Function.Injective τ) (i : Fin a) (x y : X → J → Space n)
    (hδ : 0 ≤ δ) (hx : ∀ z, ‖store τ (x z)‖ ≤ 1)
    (hy : ∀ z j, ‖y z j‖ ≤ ‖x z j‖)
    (hp : Paid lib (fun z : X × J => (weight (x z.1 z.2))⁻¹ • x z.1 z.2)
      (fun z => (weight (x z.1 z.2))⁻¹ • y z.1 z.2) B F H δ) :
    Paid (Guard lib) (fun z => store τ (x z))
      (fun z => store τ (choose τ i x y z)) (22*B) F H δ := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Regroup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Equality of physically padded vectors under the two parenthesizations
of the same bit string. No implicit casts of kets. -/
set_option autoImplicit false
set_option maxHeartbeats 360000
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model InteractionLayerNext
open NandCompiler (ket join join_left join_right left right)
variable {a b c d n : ℕ}

def readAt (x : Bits a) (j : ℕ) := if h : j < a then x ⟨j,h⟩ else false

theorem read_join (x : Bits a) (y : Bits b) (i : ℕ) :
    readAt (join x y) i = if i < a then readAt x i else readAt y (i-a) := by sorry

theorem regroup (s : Bits a) (x : Bits b) (y : Bits c) (z : Bits d)
    (h : ((a+b)+c)+d ≤ n) (h' : a+((b+c)+d) ≤ n) :
    ReachPad h (ket (join (join (join s x) y) z)) =
      ReachPad h' (ket (join s (join (join x y) z))) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Register Bus Fire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Indexed action of one band. The predicate remembers the enabled flag
and the exact numerical value encoded in both signed time fields. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.RegisterBus
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed
open InteractionLayerLedger.Comb (Band Dyadic rotations tree turnAt)
open InteractionLayerNext.BandTree (Complete)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {M k d : ℕ} {X : Type}

def Action (w m : ℕ) (s : Stage k d) (i : Fin s.q) (τ : ℝ) (x y : X → Full k d) :=
  ∃ (hi : ∀ j, Preserves (s.T w) (s.H j)) (ha : ∀ j, TransportAdjoint.Adj (s.H j) (s.H j))
      (t : W m) (_ : val t = τ) (_ : |val t| ≤ 1) (u : X → Sector (s.T w)),
    x = (fun a => embed (source k) (s.T w) (u a)) ∧
    y = (fun a => embed (source k) (s.T w) ((pulses s.H hi ha).P i (val t) (u a)))

def Turn (D w m : ℕ) (b : Bool) (e j : ℕ) (τ : ℝ) (x y : X → Full k d) :=
  ∃ z ∈ rotations k, ∃ hl : z.n ≤ 2^Nat.clog 2 k, z.Valid (QueryCapacity.zone k z.b) ∧
    z.b = b ∧ Dyadic z e ∧
    ∃ i : Fin (Nat.clog 2 k + 1), i.val = j ∧ Action w m (turnAt D d z hl) i τ x y

def Cut (D w m i : ℕ) (j : Fin 3) (τ : ℝ) (x y : X → Full k d) :=
  ∃ xs, QueryCutLevelRows.Cuts xs ∧ i < (Nat.clog 2 k+2)*Nat.clog 2 d ∧
    Complete (tree k) (Nat.clog 2 d) i xs ∧ Action w m (cut D xs) j τ x y

def Fired (D w m : ℕ) (b : Band M d) (on : Bool) (τ : ℝ) (x y : X → Full k d) :=
  if on then Nat.clog 2 k = b.1.val ∧
    match b.2 with
    | .inl (side,e,j) => Turn D w m side e.val j.val τ x y
    | .inr (i,j) => Cut D w m i.val j τ x y
  else x = y

variable {D w m : ℕ} {b : Band M d} {on : Bool} {τ : ℝ} {x y : X → Full k d}

theorem Action.norm {s : Stage k d} {i : Fin s.q} (h : Action w m s i τ x y) (a : X) :
    ‖y a‖ = ‖x a‖ := by sorry

theorem Action.forget {s : Stage k d} {i : Fin s.q} (h : Action w m s i τ x y) :
    InteractionLayerLedger.Comb.Run w m s i x y := by sorry

theorem Fired.norm (h : Fired D w m b on τ x y) (a : X) : ‖y a‖ = ‖x a‖ := by sorry

theorem Fired.forget (h : Fired D w m b on τ x y) :
    InteractionLayerNext.BandTree.Slot D w m b x y := by sorry

end FourierSchur.RegisterBus

end
end

-- Register Bus Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Deterministic row positions. Both the side and dyadic scale are fixed
by the row number. Every cut row is timed at its own list index. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.InteractionLayerLedger.Comb
open Finset TwistTree TwistSites PrefixCoordinates QueryCapacity

variable {k n e : ℕ} {b : Bool} {xs : List (Site (Sites k))}

theorem row_count (xs : List (Site (Sites k))) (b : Bool) (n : ℕ) :
    (balance b xs n).length = n := by sorry

theorem level_at (h : Chunks b xs e) (n i : ℕ) (hi : i < (balance b xs n).length) :
    (balance b xs n)[i].b = b ∧ Dyadic (balance b xs n)[i] (e+i) := by sorry

theorem arm_count (k : ℕ) (b : Bool) : (armRows k b).length = Nat.clog 2 k := by sorry

theorem rotation_count (k : ℕ) : (rotations k).length = 2*Nat.clog 2 k := by sorry

theorem arm_at (k : ℕ) (b : Bool) (i : ℕ) (hi : i < (armRows k b).length) :
    (armRows k b)[i].b = b ∧ Dyadic (armRows k b)[i] i := by sorry

theorem rotation_at (k i : ℕ) (hi : i < (rotations k).length) :
    let g := Nat.clog 2 k
    let z := (rotations k)[i]
    ∃ e < g, i = (finTwoEquiv.symm z.b).val*g+e ∧ Dyadic z e := by sorry

end FourierSchur.InteractionLayerLedger.Comb

namespace FourierSchur.InteractionLayerNext.BandTree
open InteractionLayerLedger.Comb (tree template rotations)
open QuerySegmentsAncestry
open Finset PrefixCoordinates TwistTree QueryCutLevel
open QueryCapacity (Rect Wire plan plan_length zone)
open QueryCutTemplate (Matches)
open TwoGroupsCoherent (canonical family)

theorem factor_at (k d : ℕ) [Nonempty (Fin d)] :
    ∃ (rs : List (QueryCapacity.Row (Sites k))) (rows : List (QueryCutLevel.Row (Sites k) d)),
      rs = rotations k ∧ rs.length = 2 * Nat.clog 2 k ∧
      (∀ r ∈ rs, r.n ≤ 2^Nat.clog 2 k ∧ r.Valid (zone k r.b)) ∧
      rows.length = (Nat.clog 2 k+2) * Nat.clog 2 d ∧
      (∀ row ∈ rows, ∃ n ≤ Nat.clog 2 d, Level n row) ∧ Later rows ∧
      (∀ i (hi : i < rows.length), Complete (tree k) (Nat.clog 2 d) i rows[i]) ∧
      ∀ h : ℝ, ∃ (ls : List (List (O k d))) (zs : List (List (Wire (Sites k) (Fin d)))),
        List.Forall₂ (QueryCapacity.Row.matches Prod.fst univ h) rs ls ∧
        List.Forall₂ (List.Forall₂ (Matches Prod.fst h)) rows zs ∧
        List.Forall₂ (QueryCut.Batch Prod.fst h univ univ) (plan (canonical d) (Nat.clog 2 k+2)) zs ∧
        (zs.map fun row => (row.map Prod.snd).prod).reverse.prod * ls.flatten.reverse.prod =
          op k d (family k d h) := by sorry

end FourierSchur.InteractionLayerNext.BandTree

end
end

-- Retained Registers Digit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact binary splitting of a single already-rounded pulse time.
The extra fractional places allow each bit slice to be exact, including
the negative endpoint. No digital input precision is charged per value. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model ElementaryFixed QueryFlow
open InteractionLayerNext.BandTree (Tick Chosen)
open QuerySegmentsRotation (source)
open QuerySegmentsLayer (Full)
open QuerySegmentsRows (Stage)
open TransportAdjoint (Adj)
variable {a m n d w : ℕ} {X J : Type} {D : ℝ}

def placeValue (i : Fin a) := ((2:ℝ)^i.val)⁻¹

def digit (t : W m) (i : Fin a) : W (m+a) :=
  BitVec.ofInt (2*(m+a)+4) (t.toInt * 2^(a-i.val))

theorem fraction (i : Fin a) : 0 ≤ placeValue i ∧ placeValue i ≤ 1 := by sorry

theorem digit_value {t : W m} (h : |val t| ≤ 1) (i : Fin a) :
    val (digit t i) = placeValue i * val t ∧ |val (digit t i)| ≤ 1 := by sorry

theorem pulse_add {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) (t u : ℝ) :
    pulse A t * pulse A u = pulse A (t+u) := by sorry

def frac (τ : J → Bits a) (j : J) (S : Finset (Fin a)) : ℝ :=
  ∑ i ∈ S, if τ j i then placeValue i else 0

attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

def ScaledTick (τ : J → Bits a) (D : ℝ) (w m : ℕ) (x y : X × J → Full n d) : Prop :=
  x = y ∨ ∃ (s : Stage n d) (_ : Chosen D s)
      (hi : ∀ i, Preserves (s.T w) (s.H i)) (ha : ∀ i, Adj (s.H i) (s.H i))
      (i : Fin s.q) (t : W m) (_ : |val t| ≤ 1) (u : X × J → Sector (s.T w)),
    x = (fun z => embed (source n) (s.T w) (u z)) ∧
    y = (fun z => embed (source n) (s.T w)
      ((pulses s.H hi ha).P i (frac τ z.2 Finset.univ * val t) (u z)))

theorem expand {τ : J → Bits a} {x y : X × J → Full n d}
    (h : ScaledTick τ D w m x y) :
    ∃ v : Finset (Fin a) → X × J → Full n d,
    v ∅ = x ∧ v Finset.univ = y ∧
    ∀ (S : Finset (Fin a)) (i : Fin a), i ∉ S →
      ∃ z, Tick D w (m+a) (v S) z ∧
      v (insert i S) = (fun b => if τ b.2 i then z b else v S b) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The permitted magnitudes of h can occupy only a short initial
interval. A cyclic permutation of the wires removes the common zero
prefix, so the reference amplitude also meets the time bound. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model
variable {J : Type} {a : ℕ} {τ : J → Bits a}

def magnitude (τ : J → Bits a) (j : J) := frac τ j Finset.univ

theorem magnitude_pos (τ : J → Bits a) (j : J) : 0 ≤ magnitude τ j := by sorry

theorem roll (j : J) (h : magnitude τ j < 1) :
    magnitude (fun z => τ z ∘ finRotate a) j = 2 * magnitude τ j := by sorry

theorem reference {q B : ℝ} {n : ℕ} (hq : 0 ≤ q) (hB : 0 < B)
    (hn : q ≤ 2^n * B) :
    ∃ (σ : Equiv.Perm (Fin a)) (u : ℝ), 0 < u ∧ u ≤ 1 ∧ q*u ≤ 2*B ∧
      ∀ (τ : J → Bits a), (∀ j, magnitude τ j ≤ 1) →
      (∀ j, q * magnitude τ j ≤ B) → ∀ j,
        magnitude (fun z => τ z ∘ σ) j ≤ 1 ∧
        u * magnitude (fun z => τ z ∘ σ) j = magnitude τ j := by sorry

theorem perm_inj (hτ : Function.Injective τ) (σ : Equiv.Perm (Fin a)) :
    Function.Injective (fun z => τ z ∘ σ) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Row
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single concrete register word, with both directions available,
feeds the bitwise execution relation for all digital labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation
open InteractionLayerLedger (Path)
open InteractionLayerNext.BandTree (Chosen)
open QueryFlow QueryPulse QuerySegments Duhamel
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {X J : Type} {a m n k d w L p r : ℕ} {D A C : ℝ}
    {τ : J → Bits a}

def clock (τ : J → Bits a) (j : J) := frac τ j Finset.univ

theorem tick_script (τ : J → Bits a) (s : Stage k d) (hs : Chosen D s)
    (hi : ∀ i, Preserves (s.T w) (s.H i)) (ha : ∀ i, TransportAdjoint.Adj (s.H i) (s.H i))
    (z : RegisterWord s.q m) (hz : ∀ a ∈ decode z, |a.2| ≤ 1)
    (u : X × J → Sector (s.T w)) :
    Path (ScaledTick τ D w m) z.length (fun a => embed (source k) (s.T w) (u a))
      (fun a => embed (source k) (s.T w)
        (evolve (pulses s.H hi ha) (decode z) (clock τ a.2) (u a))) := by sorry

def ClockRow (τ : J → Bits a) (D : ℝ) (w m n : ℕ) (ε : ℝ)
    (x y : X × J → Full k d) : Prop :=
  ∃ z, Path (ScaledTick τ D w m) n x z ∧
    (∀ a, ‖z a - y a‖ ≤ ε * ‖x a‖) ∧ ∀ a, ‖y a‖ = ‖x a‖

def Ready (τ : J → Bits a) (w L p r : ℕ) (A C : ℝ)
    (s : Stage k d) (T : J → Full k d →L[ℂ] Full k d) : Prop :=
  (∀ j, T j ∈ unitary (Full k d →L[ℂ] Full k d)) ∧
  ∃ (hi : ∀ i, Preserves (s.T w) (s.H i)) (ha : ∀ i, TransportAdjoint.Adj (s.H i) (s.H i))
    (z : Pulse.Word (Fin s.q)),
    Grid (E:=Sector (s.T w)) (U:=Full k d) (Y:=QueryFlow.Y s.H hi)
      (clock τ) (embed (source k) (s.T w)) (pulses s.H hi ha)
      L p 9 r s.g A (5*C+1) T z

theorem actual_row (s : Stage k d) (hs : Chosen D s)
    {T : J → Full k d →L[ℂ] Full k d} (hw : Ready τ w L p r (A+1) C s T)
    (v : X × J → Full k d) (hv : ∀ a, ∃ u, embed (source k) (s.T w) u = v a) :
    ClockRow τ D w (QuerySegmentsLayer.bits L p r A C) (L^exponent p r A C)
      (2*Real.exp (-(A+1)*L)) v (fun a => T a.2 (v a)) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Sector
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Transfer the synchronized program to the promised word sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation QuerySegmentsFlow
open QueryFlow QuerySegments TransportBlocks TransportLevel TransportAdjoint
open ConnectionCommute Connection TransportRectangles WordCasimir
open QueryCapacity (zone)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {J : Type} [Fintype J] {a k d w L p r : ℕ} {C D A h : ℝ}
    {τ : J → Bits a} {X Y B P Q W : J → Full k d →L[ℂ] Full k d}

theorem turn_grid (z : Bool) {H : Fin (Nat.clog 2 k+1) → Module.End ℂ (V (2*k) d)}
    (hd : Data (2*k) d w L p r C D A h) (htime : ∀ j, |clock τ j| ≤ 1)
    (hq : ((Nat.clog 2 k+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hf : ∀ j, Fixed ((zone k z).map (source k).symm.toEmbedding)
      (Prod.fst ∘ source k) (D:ℂ)⁻¹ (H j))
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp ((1+12*C)*L))
    (hx : X = (-D*h) • ∑ i : Fin (Nat.clog 2 k),
      batch (clock τ) (fun j => Complex.I • global (source k) (H j)) i.succ)
    (hy : Y = (-D*h) • batch (clock τ) (fun j => Complex.I • global (source k) (H j)) 0)
    (hw : ∀ j, Phi (X j) (Y j) (W j)) :
    Ready τ w L p r A C (turn z H) W := by sorry

theorem cut_grid {ι I : Type} [Fintype ι] [Fintype I]
    {T : ι → Finset (Fin (2*k))} {o : ι → Bool}
    {U : I → Finset ι} {Z : I → Set (Fin d)}
    {H : Fin 3 → Module.End ℂ (V (2*k) d)}
    (hd : Data (2*k) d w L p r C D A h) (htime : ∀ j, |clock τ j| ≤ 1)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hst : Separate T) (hpart : partitioned U Z) (hsize : ∀ j, (U j).card ≤ 4)
    (hne : ∀ j, ∃ a ∈ U j, (T a).Nonempty ∧ (Z j).Nonempty)
    (hf : ∀ j, Adj (H j) (H j) ∧ Group (parts T o) (D:ℂ)⁻¹ U Z (H j))
    (ht : twistCost B P Q ≤ Real.exp ((1+12*C)*L))
    (hz : ∀ i, Infinity.field B P Q (sample i) =
      (-D*h) • batch (clock τ) (fun j => Complex.I • global (source k) (H j)) i)
    (hw : ∀ j, Split (B j) (P j) (Q j) (W j)) :
    Ready τ w L p r A C ⟨3,4,familySpace T d,H⟩ W := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Delay
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Splitting a coherent, signed pulse into a chronological sequence of
bit-controlled pulses leaves the slot and its two arms unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters.Selection
open Model QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation
open QueryFlow ElementaryFixed RegisterBus
open InteractionLayerLedger.Comb (Band)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

def delay (s : Bool) (l : ℕ) (r : ℝ) := if s then ((2:ℝ)^l)⁻¹ * r else 0

variable {X J : Type} {M k d D w a m q : ℕ} {τ : J → Bits a}
  {x y : X → Full k d} {t : ℝ} {on : Bool}

def seen (a i : ℕ) := Finset.univ.filter (fun j : Fin a => j.val < i)

theorem initial (a : ℕ) : seen a 0 = ∅ := by sorry

theorem terminal (a : ℕ) : seen a a = Finset.univ := by sorry

theorem more (i : Fin a) : seen a (i.val+1) = insert i (seen a i.val) := by sorry

theorem delay_word (z : W m) (i : Fin a) (s : Bool) (hz : |val z| ≤ 1) :
    ∃ b : W (m+a), val b = delay s i.val (val z) ∧ |val b| ≤ 1 := by sorry

theorem more_time (τ : J → Bits a) (j : J) (i : Fin a) (t : ℝ) :
    frac τ j (seen a (i.val+1)) * t =
      delay (τ j i) i.val t + frac τ j (seen a i.val) * t := by sorry

theorem split_action {s : Stage k d} {p : Fin s.q} (j : J)
    (hs : Action w q s p (clock τ j * t) x y)
    (hz : ∃ z : W m, val z = t ∧ |t| ≤ 1) :
    ∃ f : ℕ → X → Full k d, f 0 = x ∧ f a = y ∧
      ∀ i : Fin a, Action w (m+a) s p (delay (τ j i) i.val t) (f i.val) (f (i.val+1)) := by sorry

theorem split_fired {b : Band M d} (j : J)
    (h : Fired D w q b on (clock τ j * t) x y)
    (hz : on = true → ∃ z : W m, val z = t ∧ |t| ≤ 1) :
    ∃ f : ℕ → X → Full k d, f 0 = x ∧ f a = y ∧
      ∀ i : Fin a, Fired D w (m+a) b on (delay (τ j i) i.val t) (f i.val) (f (i.val+1)) := by sorry

end FourierSchur.RetainedRegisters.Selection

end
end

-- Exact Panel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The instruction at a wire is a lookup in the stack of actual joins.
An unpaired tail is passed through without adding a stack frame. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.ExactPanel
open InteractionLayerRoute (Instruction)
open InteractionLayerPanel (offset)

abbrev Code := ℕ × Bool × Bool × Bool

def val {n : ℕ} (v : Instruction n) : Code := (v.1.val,v.2)

def empty (M : ℕ) : Code := (2*M,false,false,false)

noncomputable def stack (M k x : ℕ) (b : Bool) : ℕ → ℕ → Code
  | 0,_ => empty M
  | e+1,d =>
    if (2*(x/2^(e+1))+1)*2^e < k then
      if d=0 then
        (offset M b (2*(x/2^(e+1))*2^e),true,decide (x/2^e=2*(x/2^(e+1))+1) ^^ b,false)
      else stack M k x b e (d-1)
    else stack M k x b e d

def eval (M k x : ℕ) (b : Bool) (n d : ℕ) : Code :=
  if x < k then
    if d=0 then (0,true,b,true)
    else if d=1 then empty M else stack M k x b n (d-2)
  else empty M

end FourierSchur.ExactPanel

end
end

-- Retained Registers Turn
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A concrete balancing rotation for the retained digital parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QuerySegmentsRotation (source rescale)
open QuerySegmentsRows QueryCapacity QuerySegmentsTail QuerySegmentsFlow PrefixCoordinates
open Finset MixedConnection WordCasimir TwistSites InteractionLayerLedger
open InteractionLayerNext.BandTree (Chosen)
open QuerySegmentsLayer (Full)
variable {J : Type} [Fintype J] {a k d w L p r : ℕ}
    {C D A h : ℝ} {τ : J → Model.Bits a}

omit [Fintype J] in
theorem times {s : ℝ} (hs : |s| ≤ 1) (ht : ∀ j, |clock τ j| ≤ 1) (j : J) :
    |s*clock τ j| ≤ 1 := by sorry

theorem turn_ready (hk : 0 < k) (hd' : 0 < d) (hd : Data (2*k) d w L p r C D A h)
    (ht : ∀ j, |clock τ j| ≤ 1) (cap : Capacity k L p)
    (z : QueryCapacity.Row (Sites k)) (hz : z ∈ Comb.rotations k)
    (hl : z.n ≤ 2^Nat.clog 2 k) (hv : z.Valid (zone k z.b))
    {fs : J → List (Full k d →L[ℂ] Full k d)}
    (hfs : ∀ j, z.matches Prod.fst univ (h * clock τ j) (fs j)) :
    Chosen D (Comb.turnAt D d z hl) ∧
    Ready τ w L p r A C (Comb.turnAt D d z hl) (fun j => (fs j).reverse.prod) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Exact Panel Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Invariant for a partially folded side of the tree. The only
possible view at each depth comes from the wire's own child. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical
namespace FourierSchur.ExactPanel
open Finset TwistTree
open PrefixCoordinates (Sites)
open InteractionLayerShare (Clock addSites)
open InteractionLayerRoute (Instruction)
open InteractionLayerPanel
open InteractionLayerLedger.Comb (Chunks)
variable {M e i d : ℕ} {k : Clock M} {a : Sites M} {b : Bool}
  {s t : Site (Sites k.val)} {xs : List (Site (Sites k.val))} {u : Code}

def Witness (k : Clock M) (a : Sites M) (s : Site (Sites k.val)) (d : ℕ) (u : Code) :=
  (u = empty M ∧ ∀ v, ¬ View k a s d v) ∨
    ∃ v, View k a s d v ∧ val v = u

theorem Witness.change {j : ℕ} (h : Witness k a s d u)
    (he : ∀ v, View k a t j v ↔ View k a s d v) : Witness k a t j u := by sorry

theorem no_view (ha : a ∉ addSites k s.support) (d : ℕ) (v : Instruction (2*M)) :
    ¬ View k a s d v := by sorry

theorem siblings {v : Instruction (2*M)} :
    View k a (joinSide b s t) (d+1) v ↔ View k a s d v ∨ View k a t d v := by sorry

theorem halves {x : ℕ} (hi : x/2^(e+1) = i) :
    x/2^e = 2*i ∨ x/2^e = 2*i+1 := by sorry

theorem joined (ha : a.2.val < k.val) (hb : a.1 = b)
    (hi : a.2.val/2^(e+1) = i)
    (hs : Cell b e (2*i) s) (ht : Cell b e (2*i+1) t)
    (hk : (2*i+1)*2^e < k.val) :
    Witness k a (joinSide b s t) 0
      (offset M b (2*i*2^e),true,decide (a.2.val/2^e=2*i+1) ^^ b,false) := by sorry

def Tracks (k : Clock M) (a : Sites M) (b : Bool) (e : ℕ) (xs : List (Site (Sites k.val))) :=
  ∀ i, a.2.val / 2^e = i → ∀ s, xs[i]? = some s → ∀ d,
    Witness k a s d (stack M k.val a.2.val b e d)

theorem stack_succ (M k x : ℕ) (b : Bool) (e d : ℕ) :
    stack M k x b (e+1) d =
    if (2*(x/2^(e+1))+1)*2^e < k then
      if d=0 then
        (offset M b (2*(x/2^(e+1))*2^e),true,decide (x/2^e=2*(x/2^(e+1))+1) ^^ b,false)
      else stack M k x b e (d-1)
    else stack M k x b e d := by sorry

theorem Tracks.pair (h : Tracks k a b e xs) (hx : Chunks b xs e)
    (ha : a.2.val < k.val) (hb : a.1 = b) :
    Tracks k a b (e+1) (pairSites b xs) := by sorry

end FourierSchur.ExactPanel

end
end

-- Retained Registers Cut
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Static masks, common grouping and product-norm tails for each
alphabet cut across all coherent values of h. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QuerySegmentsStatic QueryCapacity QuerySegmentsWire QuerySegmentsTail QuerySegmentsParents
open Finset TwistSites MixedConnection ModeDecomposition QueryCut QuerySegmentsTemplate
open QuerySegmentsFlow QuerySegments TransportBlocks PrefixCoordinates QuerySegmentsRows
open QuerySegmentsRotation (source)
open QueryCutTemplate (Matches)
open QueryCutLevelRows (Cuts)
variable {J : Type} [Fintype J] {a k d w L p r : ℕ}
  {C D A h : ℝ} {τ : J → Model.Bits a}

theorem cut_ready (hd : Data (2*k) d w L p r C D A h)
    (htime : ∀ j, |clock τ j| ≤ 1) (hcapa : Capacity k L p)
    {xs : List (Tile k d)} (hcuts : Cuts xs)
    {ys : J → List (Wire (Sites k) (Fin d))} {sizes : J → Finset ℕ}
    (hm : ∀ j, List.Forall₂ (Matches Prod.fst (h * clock τ j)) xs (ys j))
    (hy : ∀ j, QueryCut.Batch Prod.fst (h * clock τ j) univ univ (sizes j) (ys j)) :
    Ready τ w L p r A C (cut D xs) (fun j => ((ys j).map Prod.snd).prod) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Exact Panel Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The root separates the two arms. Each arm has an empty stem before
the genuine joins. Every complete wide cut reads the resulting stack. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.ExactPanel
open Finset TwistTree
open PrefixCoordinates (Sites)
open InteractionLayerShare (Clock addSites)
open InteractionLayerRoute (Instruction)
open InteractionLayerPanel
open InteractionLayerLedger.Comb (Chunks chunks_word root branch tree branch_zone)
open InteractionLayerNext.BandTree (Complete)
open QueryCapacity (zone)
open QueryKey (Layer interval)
open QueryCutLevelRows (Cuts)
variable {M e d m n i : ℕ} {k : Clock M} {a : Sites M} {b : Bool}
  {s : Site (Sites k.val)} {xs : List (Site (Sites k.val))}
  {rs : Layer (Sites k.val) d}

theorem stem_view (h : ∀ j, Witness k a s j (stack M k.val a.2.val b e j)) (j : ℕ) :
    Witness k a (joinSide b .empty s) j
      (if j=0 then empty M else stack M k.val a.2.val b e (j-1)) := by sorry

theorem Tracks.finish (h : Tracks k a b e xs) (hx : Chunks b xs e)
    (ha : a.2.val < k.val) (hb : a.1 = b) (hn : xs.length ≤ 2^n)
    (j : ℕ) : Witness k a (root b xs n) j
      (if j=0 then empty M else stack M k.val a.2.val b (e+n) (j-1)) := by sorry

theorem branch_eval (ha : a.2.val < k.val) (hb : a.1 = b)
    (hn : Nat.clog 2 k.val = n) (j : ℕ) :
    Witness k a (branch k.val b) j
      (if j=0 then empty M else stack M k.val a.2.val b n (j-1)) := by sorry

theorem other (hb : a.1 ≠ b) (j : ℕ) (v : Instruction (2*M)) :
    ¬ View k a (branch k.val b) j v := by sorry

theorem tree_eval (hk : 0 < k.val) (hn : Nat.clog 2 k.val = n) (a : Sites M) (j : ℕ) :
    Witness k a (tree k.val) j (eval M k.val a.2.val a.1 n j) := by sorry

theorem read_eq (hk : 0 < k.val) (hn : Nat.clog 2 k.val = n)
    (ht : Complete (tree k.val) m i rs) (hc : Cuts rs)
    (hw : ∃ j : Fin d, 2 ≤ (interval (i%m) j).card) (a : Sites M) :
    val (read k rs a) = eval M k.val a.2.val a.1 n (i/m) := by sorry

end FourierSchur.ExactPanel

end
end

-- Retained Registers Arrange
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bundle the exact row operators over a single parameter-independent
factorization. The bundled Layer is used for exact supports only.
Its common register word is certified by Ready. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QueryNarrow
open Finset PrefixCoordinates QuerySegmentsFlow QuerySegmentsRows QuerySegmentsLayer
open QuerySegmentsAncestry QueryCutLevelRows
open QueryCutTemplate (Matches)
open QuerySegmentsRotation (source)
open QueryCapacity (Wire)
open InteractionLayerLedger.Comb (rotations turnAt)
open InteractionLayerNext.BandTree (Chosen)
variable {J X : Type} [Fintype J] {a n k d w L p r : ℕ} {A C D h : ℝ}
    {τ : J → Model.Bits a}

theorem arrange_turns (hk : 0 < k) (hd' : 0 < d)
    (hd : Data (2*k) d w L p r C D (A+1) h)
    (ht : ∀ j, |clock τ j| ≤ 1) (hc : Capacity k L p)
    {rs : List (QueryCapacity.Row (Sites k))}
    (hz : ∀ z ∈ rs, z ∈ rotations k)
    (hr : ∀ z ∈ rs, z.n ≤ 2^Nat.clog 2 k ∧ z.Valid (QueryCapacity.zone k z.b))
    {ls : J → List (List (O k d))}
    (hl : ∀ j, List.Forall₂ (QueryCapacity.Row.matches Prod.fst univ (h*clock τ j)) rs (ls j)) :
    ∃ (ss : List (Stage k d)) (ys : List (Layer J k d w (bits L p r A C))),
      ss.length = rs.length ∧ List.Forall₂ (BuiltOn id (fun _ => Keeps w)) ss ys ∧
      (∀ s ∈ ss, IsTurn s ∧ Chosen D s) ∧
      (∀ y ∈ ys, Ready τ w L p r (A+1) C y.s y.T) ∧
      ∀ j, total ys j = (ls j).flatten.reverse.prod := by sorry

theorem arrange_cuts (hd : Data (2*k) d w L p r C D (A+1) h)
    (ht : ∀ j, |clock τ j| ≤ 1) (hc : Capacity k L p)
    {rows : List (List (Tile k d))}
    (hcuts : ∀ xs ∈ rows, Cuts xs)
    {zs : J → List (List (Wire (Sites k) (Fin d)))} {sizes : J → List (Finset ℕ)}
    (hm : ∀ j, List.Forall₂ (List.Forall₂ (Matches Prod.fst (h*clock τ j))) rows (zs j))
    (hb : ∀ j, List.Forall₂ (QueryCut.Batch Prod.fst (h*clock τ j) univ univ) (sizes j) (zs j)) :
    ∃ ys : List (Layer J k d w (bits L p r A C)),
      List.Forall₂ (BuiltOn (cut D) (Protects (source k) Prod.fst w)) rows ys ∧
      (∀ y ∈ ys, Ready τ w L p r (A+1) C y.s y.T) ∧
      ∀ j, total ys j = ((zs j).map fun z => (z.map Prod.snd).prod).reverse.prod := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Execute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The original connection, on the entire promised sector of each
positive length and all legal clock labels at once. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QueryNarrow
open Finset PrefixCoordinates QuerySegmentsFlow QuerySegmentsRows QuerySegmentsLayer
open QuerySegmentsAncestry QueryCutLevelRows
open QuerySegmentsRotation (source)
open TwoGroupsCoherent (family)
open InteractionLayerNext.BandTree (Chosen factor_complete chosen_rows)
open InteractionLayerLedger (Path)
open QueryPulseThreshold (pulseDegree threshold)
variable {J X : Type} [Fintype J] {a n k d w L p r : ℕ}
    {A C D h : ℝ} {τ : J → Model.Bits a}

omit [Fintype J] in
theorem execute_rows {ys : List (Layer J k d w (bits L p r A C))}
    (ha : ∀ y ∈ ys, Chosen D y.s)
    (hy : ∀ y ∈ ys, Ready τ w L p r (A+1) C y.s y.T)
    (v : X → J → Full k d) (hw : Width ys v) :
    Path (ClockRow τ D w (bits L p r A C) (L^exponent p r A C) (2*Real.exp (-(A+1)*L)))
      ys.length (fun x => v x.1 x.2) (fun x => total ys x.2 (v x.1 x.2)) := by sorry

omit [Fintype J] in
theorem idle (τ : J → Model.Bits a) (D : ℝ) (w m n : ℕ) {ε : ℝ} (he : 0 ≤ ε)
    (x : X × J → Full k d) : ClockRow τ D w m n ε x x := by sorry

theorem execute [Nonempty (Fin d)] (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    {N : ℕ} (hk : 0 < k) (hd : 0 < d) (hdN : d ≤ N) (hkN : k ≤ N^2) (hw : w ≤ N)
    (hk' : (k:ℝ) ≤ Real.exp L) (hN : (N:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ N * |h| ≤ (L:ℝ)^r) (ht : ∀ j, |clock τ j| ≤ 1)
    (v : X × J → Full k d) (hv : ∀ x, Supported w (v x)) :
    Path (ClockRow τ N w (bits L 2 r (A+6) (1+1)) (L^pulseDegree (A+6) 1 r)
        (2*Real.exp (-(A+6+1)*L))) (L^6) v
      (fun x => op k d (family k d (h * clock τ x.2)) (v x)) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Register Bus Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Direct binary addressing of Algorithm G.1 in a regularized query
segment. Both orders of traversal and both signs are resolved before the
retained scale is supplied. No seed value is used to choose the index. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RegisterBus.PulseTable
open GridSymbol Pulse DuhamelTangent
open OriginalAlphabet.PulseAddress (reverseIndex endpoint returning reflect startsAtOne
  row_size row_at paired reflected_lt reverse_append reverse_twice reversed_size right_pos)
open QueryCoefficients (Profile)

variable {L p q i J : ℕ}

def zeta (L p : ℕ) := ((L:ℝ)^(gridExponent (p+4)))⁻¹
def iterations (L p : ℕ) := 2*(L^2 * L^(gridExponent (p+4)))^2
def width (J q : ℕ) := J*q + J*q
def total (L p q : ℕ) := (2*L-1)*width (iterations L p) q
def vertex (L p j : ℕ) := scale L (j+1) (zeta L p)

theorem iterations_eq (L p : ℕ) : steps L 1 (zeta L p) = iterations L p := by sorry

def x (ν w : ℝ) := 1/(1+ν) + w
def arg (e : Bool) (ν w : ℝ) (m : ℕ) :=
  max (-1) ((if e then 1 else 0) - (m+1:ℝ)*w*x ν w)
def theta (e : Bool) (ν w : ℝ) (m : ℕ) :=
  ν*(if e then 1 else 0) - (m+1:ℝ)*w*(ν/(1+ν))

def seed (L : ℕ) (g : Fin q → Profile) (a : Fin q → ℝ) :=
  linearSeed (GridCutoff.g L) (QueryPulse.signal g a) (indices q)
def part (L : ℕ) (g : Fin q → Profile) (a : Fin q → ℝ) (ν w : ℝ) (e : Bool) (m : ℕ) :=
  seed L g a (arg e ν w m) (theta e ν w m) (x ν w) w
def segment (L J : ℕ) (g : Fin q → Profile) (a : Fin q → ℝ) (ν w : ℝ) (e : Bool) :=
  gridWord (seed L g a) J 1 ν (if e then 1 else 0) w
def roundWord (L p : ℕ) (g : Fin q → Profile) (a : Fin q → ℝ) (ν : ℝ) (j : ℕ) :=
  let G := segment L (iterations L p) g a ν (vertex L p j)
  G (startsAtOne j) ++ reverseWord (G (!startsAtOne j))

variable (g : Fin q → Profile) (a : Fin q → ℝ)

theorem part_len (L : ℕ) (ν w : ℝ) (e : Bool) (m : ℕ) :
    (part L g a ν w e m).length = q := by sorry

theorem segment_eq (L J : ℕ) (ν w : ℝ) (e : Bool) :
    segment L J g a ν w e = (List.range J).flatMap (part L g a ν w e) := by sorry

theorem segment_len (L J : ℕ) (ν w : ℝ) (e : Bool) :
    (segment L J g a ν w e).length = J*q := by sorry

theorem round_len (L p : ℕ) (ν : ℝ) (j : ℕ) :
    (roundWord L p g a ν j).length = width (iterations L p) q := by sorry

theorem expansion (L p : ℕ) (ν s : ℝ) :
    QueryPulse.word L p g a ν s =
      scaled s ((List.range (2*L-1)).flatMap (roundWord L p g a ν)).reverse := by sorry

theorem count (L p : ℕ) (g : Fin q → Profile) (a : Fin q → ℝ) (ν s : ℝ) :
    (QueryPulse.word L p g a ν s).length = total L p q := by sorry

abbrev Address := ℕ × ℕ × Bool × Bool × ℕ

def item (J q j i : ℕ) : Address :=
  let r := reverseIndex (J*q) i
  (j,r/q,endpoint (startsAtOne j) (J*q) i,returning (J*q) i,r%q)

def select (L p q i : ℕ) : Address :=
  let z := total L p q-1-i
  let J := iterations L p
  item J q (z/width J q) (z%width J q)

def letter (hq : 0 < q) (u : Address) : Fin q :=
  ⟨u.2.2.2.2 % q,Nat.mod_lt _ hq⟩

def duration (L p : ℕ) (g : Fin q → Profile) (a : Fin q → ℝ)
    (ν : ℝ) (hq : 0 < q) (u : Address) : ℝ :=
  let w := vertex L p u.1
  let t := arg u.2.2.1 ν w u.2.1
  let θ := theta u.2.2.1 ν w u.2.1
  let b := x ν w * w * GridCutoff.g L t * QueryPulse.signal g a (letter hq u) t θ
  if u.2.2.2.1 then -b else b

theorem part_at (L : ℕ) (ν w : ℝ) (e : Bool) (m : ℕ) (hi : i < q) :
    (part L g a ν w e m)[i]? =
      some (⟨i,hi⟩,x ν w * w * GridCutoff.g L (arg e ν w m) *
        QueryPulse.signal g a ⟨i,hi⟩ (arg e ν w m) (theta e ν w m)) := by sorry

theorem round_at (L p j : ℕ) (ν : ℝ) (hq : 0 < q) (hi : i < width (iterations L p) q) :
    let u := item (iterations L p) q j i
    (roundWord L p g a ν j)[i]? = some (letter hq u,duration L p g a ν hq u) := by sorry

theorem at_slot (hq : 0 < q) (g : Fin q → Profile) (a : Fin q → ℝ) (ν s : ℝ)
    (hi : i < total L p q) :
    (QueryPulse.word L p g a ν s)[i]? = some (letter hq (select L p q i),
      duration L p g a ν hq (select L p q i) * s) := by sorry

end FourierSchur.RegisterBus.PulseTable

end
end

-- Register Bus Program Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The pulse address determines both the generator and the exact, unrounded
coefficient of the lemma. The same formulas include the entrance and exit
frames. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RegisterBus.Program
open OriginalAlphabet.PulseAddress (row_size row_at right_pos)
variable {q L p i n m : ℕ}

def piece (n m : ℕ) (a : Segment q) (mid : ℕ → Segment q) (b : Segment q)
    (i : ℕ) : Segment q :=
  if i < n then a else if i-n < m then mid (min (i-n) (m-1)) else b

def finiteAt (q n : ℕ) (T b : ℝ) :=
  piece n n (finiteEntry q n T b) (finiteCell q n T b) (finiteExit q n T b)

def splitAt (n : ℕ) (T b : ℝ) :=
  piece n (2*n) (splitEntry n T b) (splitCell n T b) (splitExit n T b)

theorem pieces (n m : ℕ) (a : Segment q) (mid : ℕ → Segment q) (b : Segment q) :
    List.replicate n a ++ ((List.range m).map mid ++ List.replicate n b) =
      (List.range (n+(m+n))).map (piece n m a mid b) := by sorry

theorem finite_eq (q n : ℕ) (T b : ℝ) :
    finitePlan q n T b = (List.range (3*n)).map (finiteAt q n T b) := by sorry

theorem split_eq (n : ℕ) (T b : ℝ) :
    splitPlan n T b = (List.range (4*n)).map (splitAt n T b) := by sorry

def order (L p q i : ℕ) := i / PulseTable.total L p q
def offset (L p q i : ℕ) := i % PulseTable.total L p q

def direction (L p : ℕ) (hq : 0 < q) (i : ℕ) :=
  PulseTable.letter hq (PulseTable.select L p q (offset L p q i))

def factor (L p : ℕ) (hq : 0 < q) (i : ℕ) (s : Segment q) :=
  PulseTable.duration L p s.g s.amp s.freq hq (PulseTable.select L p q (offset L p q i)) *
    s.gain

def clock (L p : ℕ) (hq : 0 < q) (S : ℕ → Segment q) (i : ℕ) :=
  factor L p hq i (S (order L p q i))

theorem compile_count (L p n : ℕ) (S : ℕ → Segment q) :
    (compile L p ((List.range n).map S)).length = n*PulseTable.total L p q := by sorry

theorem compile_at (hq : 0 < q) (S : ℕ → Segment q) (hi : i < n*PulseTable.total L p q) :
    (compile L p ((List.range n).map S))[i]? =
      some (direction L p hq i,clock L p hq S i) := by sorry

theorem finite_at (T b : ℝ) (hi : i < 3*n*PulseTable.total L p (q+1)) :
    let hq := Nat.succ_pos q
    (compile L p (finitePlan q n T b))[i]? =
      some (direction L p hq i,clock L p hq (finiteAt q n T b) i) := by sorry

theorem split_at (T b : ℝ) (hi : i < 4*n*PulseTable.total L p 3) :
    let hq := Nat.succ_pos 2
    (compile L p (splitPlan n T b))[i]? =
      some (direction L p hq i,clock L p hq (splitAt n T b) i) := by sorry

end FourierSchur.RegisterBus.Program

end
end

-- Register Loading Retain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two spectator arrays are transferred to ordinary physical rows
by a fixed relabelling. Neither the logical action nor the site ordering
depends on the arbitrary enumeration of the function encoding. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.RegisterLoading
open Model NandCompiler Control OriginalAlphabet
open InteractionLayerNext.Slot (stack stack_pair rowOrder row_bits)
open InteractionLayerEvolve (cutWidth cutTag idleLetter)
open InteractionLayerRoute (Keys)
open BitCircuit (code width)
open QueryKey (keyBits)
variable {S : Type} {n M d a b : ℕ}

theorem stack_join (f : Fin a ≃ Fin b) (t : Bits n) (x : Bits b) :
    join t x ∘ stack (Equiv.refl _) f = join t (x ∘ f) := by sorry

abbrev SiteKey (M d : ℕ) := RoutingRecord.Word (keyBits (2*M) d) × Bool
def visible (n M d : ℕ) :=
  n + (2*M*width (SiteKey M d) + 2*M*width (Fin (d+1)))

def roll (n M d : ℕ) : Fin (visible n M d) ≃ Fin (cutWidth n M d) :=
  stack (Equiv.refl (Fin n)) (stack (rowOrder (SiteKey M d) (2*M)) (rowOrder (Fin (d+1)) (2*M)))

theorem visible_eq (n M d : ℕ) : visible n M d = cutWidth n M d := by sorry

def hotTag (e : Fin (2*M) ≃ S) (z : Keys (2*M) d) (x : S → Fin d) (t : Bits n) :
    Bits (visible n M d) :=
  join t (join
    ((GridTensorCore.read (Hot.rows (2*M) (width (SiteKey M d)))).symm (fun i => code (z i)))
    ((GridTensorCore.read (Hot.rows (2*M) (width (Fin (d+1))))).symm
      (fun i => code (idleLetter e z x i))))

theorem cutTag_roll (e : Fin (2*M) ≃ S) (z : Keys (2*M) d) (x : S → Fin d) (t : Bits n) :
    cutTag e z x t ∘ roll n M d = hotTag e z x t := by sorry

end FourierSchur.RegisterLoading

end
end

-- Ordering Circuit Spectator
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The compact length field is an untouched spectator between the packed
alphabet and fresh workspace. The installed transformation is exact on the
entire tensor product with the spectator. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.InteractionLayerNext.Order
open Model Control ShuffleLift
open NandCompiler (ket join zeros clean_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters)
open SmallUniform (nplus uniform_place binary_k)
open scoped Classical
variable {n t a : ℕ}

def spectator (n t a : ℕ) : Layout (n+t+a) (n+a) t :=
  QueryPhysical.wires (flat n t) a

def spectatorAt (n t i : ℕ) : ℕ := if i < n then i else n+t+(i-n)

theorem spectator_at (i : Fin (n+a)) :
    (spectator n t a (.inl i)).val = spectatorAt n t i.val := by sorry

theorem spectatorAt_fast {N T : ℕ → ℕ} (hn : Fast N) (ht : Fast T) :
    Fast (fun z : ℕ × ℕ => spectatorAt (N z.1) (T z.1) z.2) := by sorry

def install (t : ℕ) (c : Circuit (n+a)) : Circuit (n+t+a) :=
  place (spectator n t a) c

theorem install_printed {N T A : ℕ → ℕ} {C : ∀ q, Circuit (N q + A q)}
    (hn : Fast N) (ht : Fast T) (ha : Fast A)
    (hc : Model.Generation.Uniform parameters (fun q => N q + A q) C) :
    Printed (fun q => ⟨N q + T q + A q,install (n:=N q) (a:=A q) (T q) (C q)⟩) := by sorry

theorem spectator_clean (x : Bits n) (b : Bits t) :
    clean (n+t) a (ket (join x b)) = slot (spectator n t a) b (ket (join x (zeros a))) := by sorry

theorem install_run (x : Bits n) (b : Bits t) (c : Circuit (n+a)) :
    run (install (n:=n) (a:=a) t c)
      (ReachPad (Nat.le_add_right (n+t) a) (ket (join x b))) =
    slot (spectator n t a) b (run c (ket (join x (zeros a)))) := by sorry

end FourierSchur.InteractionLayerNext.Order

end
end

-- Register Bus Pulse TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary decoding uses a constant number of integer operations for a
fixed grid exponent, even if the total number of pulses is large. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace FourierSchur.RegisterBus.PulseTable
open EffectiveLibraryBits EffectiveLibraryBinary A2TM GridSymbol
open SmallUniform (nplus nprod npow)
open TMDiv (nat_div nat_mod)
open OriginalAlphabet.PulseAddress (startsAtOne reverseIndex endpoint)

section
variable {α : Type} [Data α] {i n : α → ℕ} {q : α → Bool}

theorem sub_fast (hn : Fast n) (hi : Fast i) : Fast (fun z => n z - i z) := by sorry

theorem flip_fast (hq : Fast q) : Fast (fun x => !(q x)) := by sorry

theorem fast_first : Fast startsAtOne := by sorry

theorem fast_reverse (hn : Fast n) (hi : Fast i) :
    Fast (fun x => reverseIndex (n x) (i x)) := by sorry

theorem fast_endpoint (hq : Fast q) (hn : Fast n) (hi : Fast i) :
    Fast (fun x => endpoint (q x) (n x) (i x)) := by sorry

theorem fdiv (hi : Fast i) (hn : Fast n) : Fast (fun x => i x / n x) := by sorry

theorem fmod (hi : Fast i) (hn : Fast n) : Fast (fun x => i x % n x) := by sorry

end

variable {α : Type} [Data α] {L q i j J : α → ℕ} {u : α → Address}

theorem iterations_fast (p : ℕ) (hl : Fast L) :
    Fast (fun z => iterations (L z) p) := by sorry

theorem width_fast (hJ : Fast J) (hq : Fast q) :
    Fast (fun z => width (J z) (q z)) := by sorry

theorem total_fast (p : ℕ) (hl : Fast L) (hq : Fast q) :
    Fast (fun z => total (L z) p (q z)) := by sorry

theorem item_fast (hJ : Fast J) (hq : Fast q) (hj : Fast j) (hi : Fast i) :
    Fast (fun z => item (J z) (q z) (j z) (i z)) := by sorry

theorem select_fast (p : ℕ) (hl : Fast L) (hq : Fast q) (hi : Fast i) :
    Fast (fun z => select (L z) p (q z) (i z)) := by sorry

theorem letter_fast (hq : Fast q) (hu : Fast u) (hp : ∀ z, 0 < q z) :
    Fast (fun z => (letter (hp z) (u z)).val) := by sorry

theorem vertex_index {L : ℕ} (hl : 1 ≤ L) (p q i : ℕ) :
    (select L p q i).1+1 ≤ 2*L := by sorry

end FourierSchur.RegisterBus.PulseTable

end
end

-- Register Bus Numbers
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The arithmetic used below is independent of the alphabet shuffle.
As in OriginalAlphabetScheduleRealTM, one coarse absolute approximation
bounds the cancellation loss when printing a real product. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace FourierSchur.RegisterBus.Numerics
open EffectiveLibraryBits EffectiveLibraryBinary A2TM SmallEraseTM
open scoped Real
variable {α : Type} [Data α] {f g : α → ℝ} {n : α → ℕ} {b : α → Bool}

theorem natural (hn : Fast n) : Exact (fun i => (n i:ℝ)) := by sorry

theorem exact_bound (hf : Exact f) :
    ∃ m : α → ℕ, Small m ∧ ∀ i, |f i| ≤ 2^m i := by sorry

theorem bound (hf : Printable f) :
    ∃ m : α → ℕ, Small m ∧ ∀ i, |f i| ≤ 2^m i := by sorry

theorem mul (hf : Printable f) (hg : Printable g) :
    Printable (fun i => f i * g i) := by sorry

theorem pow (hf : Printable f) (k : ℕ) :
    Printable (fun i => f i ^ k) := by sorry

theorem neg (hf : Printable f) : Printable (fun i => -f i) := by sorry

theorem add (hf : Printable f) (hg : Printable g) : Printable (fun i => f i + g i) := by sorry

theorem branch (hb : Fast b) (hf : Printable f) (hg : Printable g) :
    Printable (fun i => if b i then f i else g i) := by sorry

theorem angle_bound {L j : ℕ} (hL : 1 ≤ L) (hj : j+1 ≤ 2*L) :
    |π * ((j+1:ℕ):ℝ)/(2*L)| ≤ 4 := by sorry

end FourierSchur.RegisterBus.Numerics

end
end

-- Register Bus Turn
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The turn consumes the negative signed time register. Its masks
use precisely the enabled bit, including an enabled identity pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RegisterBus
open QuerySegmentsRotation (source)
open QuerySegmentsLayer (Full Layer)
open InteractionLayerNext (bandCount)
open InteractionLayerLedger.Comb (turnAt)
open InteractionLayerAddress (left right blankArm read_disabled read_enabled)
open InteractionLayerRoute (total)
open InteractionLayerCommon (Branch vacant index_hit)
open InteractionLayerEvolve (rects)
open InteractionLayerShare
open ElementaryFixed (val)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {M d w D m n e j : ℕ} {b on : Bool} {X : Type} {τ : ℝ}

theorem turn_branch (hd : 1 ≤ d) (k : Positive M) {x y : X → Full k.val.val d}
    (h : if on then Nat.clog 2 k.val.val = n ∧ Turn D w m b e j τ x y else x = y) :
    ∃ r : Branch hd D w n e j b k x y, r.en = on ∧ r.t = if on then -τ else 0 := by sorry

theorem turn_rows {g e j : Fin (bandCount M)} {en : ℕ → Bool}
    {x y : FullFamily M d X}
    (h : ∀ k : Positive M, Fired D w m (g,.inl (b,e,j)) (en k.val.val) τ (x k) (y k))
    (hd : 1 ≤ d) :
    ∃ r : ∀ k, Branch hd D w g.val e.val j.val b k (x k) (y k),
      ∀ k, (r k).en = en k.val.val ∧ (r k).t = if en k.val.val then -τ else 0 := by sorry

end FourierSchur.RegisterBus

end
end

-- Register Loading Retag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical relabelling is a total equivalence of the spectator
register, also outside the span of valid key or letter words. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RegisterLoading
open Model NandCompiler
open InteractionLayerEvolve (cutWidth cutTag idleLetter)
open InteractionLayerRoute (Keys)
open BitCircuit (code)
variable {S : Type} {n M d : ℕ}

def retag (n M d : ℕ) : Bits (cutWidth n M d) ≃ Bits (cutWidth n M d) :=
  Equiv.arrowCongr ((roll n M d).symm.trans (finCongr (visible_eq n M d))) (Equiv.refl Bool)

def tag (t : Bits n) (z : Keys (2*M) d) (w : Fin (2*M) → Fin (d+1)) : Bits (cutWidth n M d) :=
  retag n M d (join t (code (z,w)))

theorem tag_eq (e : Fin (2*M) ≃ S) (z : Keys (2*M) d) (x : S → Fin d) (t : Bits n) :
    tag t z (idleLetter e z x) =
      hotTag e z x t ∘ (finCongr (visible_eq n M d)).symm := by sorry

end FourierSchur.RegisterLoading

end
end

-- Register Bus Real
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Rational approximation of the query profile functions. In particular a
large oscillatory argument is reduced using a computed integer, and the cost of
the trigonometric call is independent of the magnitude of the frequency. -/
set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RegisterBus.RealMachine
open EffectiveLibraryBits A2TM SmallEraseTM
open Numerics (add mul pow)
open scoped Real
variable {α : Type} [Data α] {f g : α → ℝ} {R : α → ℕ}

theorem e_shift (p b : ℕ) : err (p+b) * (2:ℝ)^b = err p := by sorry

theorem reciprocal (hf : Printable f) (hb : ∀ i, 1/2 ≤ f i) :
    Printable (fun i => (f i)⁻¹) := by sorry

theorem divide (hf : Printable f) (hg : Printable g) (hb : ∀ i, 1/2 ≤ g i) :
    Printable (fun i => f i / g i) := by sorry

theorem clip (hf : Printable f) (hg : Printable g) :
    Printable (fun i => max (f i) (g i)) := by sorry

theorem cosine (hf : Printable f) : Printable (fun i => Real.cos (f i)) := by sorry

theorem exp_change (p R : ℕ) {x y : ℝ} (hy : |y| ≤ R)
    (hx : |x-y| ≤ err (p+(2*R+1))) : |Real.exp x - Real.exp y| ≤ err p := by sorry

theorem exponential (hf : Printable f) (hr : Small R) (hb : ∀ i, |f i| ≤ R i) :
    Printable (fun i => Real.exp (f i)) := by sorry

theorem log_one_side {x y t : ℝ} (hx : 0 < x) (hy : 1/2 ≤ y) (ht : 0 ≤ t)
    (he : x - y ≤ t) : Real.log x - Real.log y ≤ 2*t := by sorry

theorem logarithm (hf : Printable f) (hb : ∀ i, 1 ≤ f i) :
    Printable (fun i => Real.log (f i)) := by sorry

end FourierSchur.RegisterBus.RealMachine

end
end

-- Main Physical Store
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model Control NandCompiler SchurControl PulseRoutePlace GridFlagAux
open ShuffleLift (slot slot_ket)
open InteractionLayerNext.Slot (stack)
open QueryPhysical
variable {n m a : ℕ}

theorem bits_perm (σ : Equiv.Perm (Fin a)) (r : Bits a) (x : Bits n) :
    pack (turn (flat a n)) (r ∘ σ) x ∘ (stack σ (Equiv.refl (Fin n))).symm =
      pack (turn (flat a n)) r x := by sorry

theorem slot_perm (σ : Equiv.Perm (Fin a)) (r : Bits a) (v : Space n) :
    transport (stack σ (Equiv.refl (Fin n))) (slot (turn (flat a n)) (r ∘ σ) v) =
      slot (turn (flat a n)) r v := by sorry

theorem store_perm {J : Type} [Fintype J] (σ : Equiv.Perm (Fin a))
    (τ : J → Bits a) (v : J → Space n) :
    transport (stack σ (Equiv.refl (Fin n))) (store (fun j => τ j ∘ σ) v) =
      store τ v := by sorry

theorem relabel_price {g : ℕ} {l : List ℕ} {lib : Library} {c : Circuit n}
    (hp : Billed (Extended lib) c g l) (σ : Equiv.Perm (Fin n)) :
    Billed (Extended lib) (relabel σ c) g l := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Register Bus Profile
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual functions of the finite and oscillatory charts at the address
of a query pulse. The geometric mesh is computed by a single exponential,
including when its position is far from the origin. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RegisterBus.RealMachine
open EffectiveLibraryBits A2TM SmallEraseTM
open Numerics (add mul neg branch natural)
open QuerySegments (Mesh location edge stretch start cutoff sample)
open QueryCoefficients (Profile logistic value)
open scoped Real
variable {α : Type} [Data α] {T d δ t θ u z : α → ℝ} {R n i : α → ℕ} {b : α → Bool}

theorem logistic_printable (hu : Printable u) (hr : Small R) (hb : ∀ i, |u i| ≤ R i) :
    Printable (fun i => logistic (u i)) := by sorry

theorem finite_printable (hb : Fast b) (hu : Printable u) (hd : Printable d)
    (ht : Printable t) (hr : Small R)
    (h₁ : ∀ i, |u i| ≤ R i) (h₂ : ∀ i, |d i| ≤ 1/2) (h₃ : ∀ i, |t i| ≤ 1) :
    Printable (fun i => value (.finite (b i) (u i) (d i)) (t i) (θ i)) := by sorry

theorem three : Exact (fun _ : α => (3:ℝ)) := by sorry

theorem sample_printable {s : α → Fin 3} (hs : Fast (fun i => (s i).val)) :
    Printable (fun i => sample (s i)) := by sorry

theorem infinite_printable (hz : Printable z) (hu : Printable u) (hd : Printable d)
    (ht : Printable t) (hθ : Printable θ) (h₂ : ∀ i, |d i| ≤ 1/2) (h₃ : ∀ i, |t i| ≤ 1) :
    Printable (fun i => value (.infinite (z i) (u i) (d i)) (t i) (θ i)) := by sorry

theorem edge_printable (ht : Printable T) (hr : Small R)
    (h₀ : ∀ i, 1 ≤ T i) (h₁ : ∀ i, T i ≤ R i) :
    Printable (fun i => edge (T i)) := by sorry

theorem hstep_printable (ht : Printable T) (hr : Small R) (hn : Fast n)
    (hm : ∀ i, Mesh (T i) (δ i) (n i)) (h₁ : ∀ i, T i ≤ R i) :
    Printable (fun i => 2*edge (T i)/n i) := by sorry

theorem location_printable (ht : Printable T) (hr : Small R) (hn : Fast n) (hi : Fast i)
    (hm : ∀ i, Mesh (T i) (δ i) (n i)) (h₁ : ∀ i, T i ≤ R i) :
    Printable (fun j => location (T j) (n j) (i j)) := by sorry

theorem stretch_printable (ht : Printable T) (hr : Small R) (hn : Fast n)
    (hm : ∀ i, Mesh (T i) (δ i) (n i)) (h₁ : ∀ i, T i ≤ R i) :
    Printable (fun i => stretch (T i) (n i)) := by sorry

theorem start_eq (T : ℝ) (n i : ℕ) :
    start T n i = Real.exp (-T + (i:ℝ)*(T/n)) := by sorry

theorem start_printable (ht : Printable T) (hr : Small R) (hn : Fast n) (hi : Fast i)
    (hm : ∀ i, Mesh (T i) (δ i) (n i)) (h₁ : ∀ i, T i ≤ R i)
    (h₂ : ∀ j, i j < 2*n j) :
    Printable (fun j => start (T j) (n j) (i j)) := by sorry

end FourierSchur.RegisterBus.RealMachine

end
end

-- Register Bus Pulse Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Evaluation of a single linear seed at a binary address. The full frequency
enters the phase, whereas the envelope is evaluated at the clipped time. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RegisterBus.PulseTable
open EffectiveLibraryBits A2TM GridSymbol SmallEraseTM
open SmallUniform (nplus)
open OriginalAlphabet.PulseAddress.Cutoff (printable_g)
open Numerics (add mul neg pow natural branch angle_bound)
open QueryCoefficients (Profile value)
open scoped Real
variable {α : Type} [Data α] {L j m i q : α → ℕ} {e : α → Bool} {u : α → Address}
  {ν w : α → ℝ}

theorem vertex_printable (p : ℕ) (hl : Small L) (hp : ∀ i, 1 ≤ L i)
    (hf : Fast j) (hj : ∀ i, j i+1 ≤ 2*L i) :
    Printable (fun i => vertex (L i) p (j i)) := by sorry

theorem vertex_nonneg (L p j : ℕ) : 0 ≤ vertex L p j := by sorry

theorem arg_abs {ν w : ℝ} (hν : 0 ≤ ν) (hw : 0 ≤ w) (e : Bool) (m : ℕ) :
    |arg e ν w m| ≤ 1 := by sorry

theorem x_printable (hn : Printable ν) (hp : ∀ i, 0 ≤ ν i) (hw : Printable w) :
    Printable (fun i => x (ν i) (w i)) := by sorry

theorem arg_printable (hn : Printable ν) (hp : ∀ i, 0 ≤ ν i) (hw : Printable w)
    (he : Fast e) (hm : Fast m) :
    Printable (fun i => arg (e i) (ν i) (w i) (m i)) := by sorry

theorem theta_printable (hn : Printable ν) (hp : ∀ i, 0 ≤ ν i) (hw : Printable w)
    (he : Fast e) (hm : Fast m) :
    Printable (fun i => theta (e i) (ν i) (w i) (m i)) := by sorry

def Readable (g : α → Profile) :=
  ∀ {t θ : α → ℝ}, Printable t → Printable θ → (∀ i, |t i| ≤ 1) →
    Printable (fun i => value (g i) (t i) (θ i))

theorem read_constant : Readable (fun _ : α => .constant) := by sorry

theorem read_finite {d : α → ℝ} {R : α → ℕ} (he : Fast e) (hw : Printable w)
    (hd : Printable d) (hr : Small R) (hb : ∀ i, |w i| ≤ R i) (hs : ∀ i, |d i| ≤ 1/2) :
    Readable (fun i => .finite (e i) (w i) (d i)) := by sorry

theorem read_infinite {d : α → ℝ} {s : α → Fin 3} (hw : Printable w)
    (he : Fast (fun i => (s i).val)) (hd : Printable d) (hs : ∀ i, |d i| ≤ 1/2) :
    Readable (fun i => .infinite (w i) (QuerySegments.sample (s i)) (d i)) := by sorry

theorem duration_printable (p : ℕ)
    (g : ∀ i, Fin (q i) → Profile) (a : ∀ i, Fin (q i) → ℝ) (hq : ∀ i, 0 < q i)
    (hl : Small L) (hp : ∀ i, 1 ≤ L i)
    (hn : Printable ν) (hν : ∀ i, 0 ≤ ν i) (hu : Fast u) (hj : ∀ i, (u i).1+1 ≤ 2*L i)
    (hg : Readable (fun i => g i (letter (hq i) (u i))))
    (ha : Printable (fun i => a i (letter (hq i) (u i)))) :
    Printable (fun i => duration (L i) p (g i) (a i) (ν i) (hq i) (u i)) := by sorry

theorem slot_printable (p : ℕ)
    (g : ∀ z, Fin (q z) → Profile) (a : ∀ z, Fin (q z) → ℝ)
    (hq : ∀ z, 0 < q z) (hb : Fast q) (hl : Small L) (hp : ∀ z, 1 ≤ L z)
    (hn : Printable ν) (hν : ∀ z, 0 ≤ ν z) (hi : Fast i)
    (hg : Readable (fun z => g z (letter (hq z) (select (L z) p (q z) (i z)))))
    (ha : Printable (fun z => a z (letter (hq z) (select (L z) p (q z) (i z))))) :
    Printable (fun z => duration (L z) p (g z) (a z) (ν z) (hq z)
      (select (L z) p (q z) (i z))) := by sorry

end FourierSchur.RegisterBus.PulseTable

end
end

-- Register Bus Program TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary segment selection and polynomial time approximation of the
actual coefficient at every finite and oscillatory program address. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RegisterBus.Program
open EffectiveLibraryBits EffectiveLibraryBinary A2TM SmallEraseTM
open SmallUniform (min_binary)
open SmallUniform (nplus nprod)
open Numerics (add mul neg natural branch)
open PulseTable (fdiv fmod sub_fast)
open QuerySegments (Mesh location start stretch edge)
open QueryCoefficients (Profile)
variable {α : Type} [Data α] {L q i n m j R : α → ℕ} {T b δ : α → ℝ} {p : ℕ}

theorem branch_if {f g : α → ℝ} {P : α → Prop} [DecidablePred P]
    (hb : Fast (fun z => decide (P z))) (hf : Printable f) (hg : Printable g) :
    Printable (fun z => if P z then f z else g z) := by sorry

theorem order_fast (p : ℕ) (hl : Fast L) (hq : Fast q) (hi : Fast i) :
    Fast (fun z => order (L z) p (q z) (i z)) := by sorry

theorem offset_fast (p : ℕ) (hl : Fast L) (hq : Fast q) (hi : Fast i) :
    Fast (fun z => offset (L z) p (q z) (i z)) := by sorry

theorem direction_fast (p : ℕ) (hl : Fast L) (hq : Fast q) (hi : Fast i)
    (hp : ∀ z, 0 < q z) :
    Fast (fun z => (direction (L z) p (hp z) (i z)).val) := by sorry

theorem factor_printable (p : ℕ) (S : ∀ z, Segment (q z))
    (hl : Small L) (hp : ∀ z, 1 ≤ L z)
    (hq : Fast q) (hq₀ : ∀ z, 0 < q z) (hi : Fast i)
    (hg : PulseTable.Readable (fun z => (S z).g (direction (L z) p (hq₀ z) (i z))))
    (ha : Printable (fun z => (S z).amp (direction (L z) p (hq₀ z) (i z))))
    (hn : Printable (fun z => (S z).freq)) (hν : ∀ z, 0 ≤ (S z).freq)
    (hs : Printable (fun z => (S z).gain)) :
    Printable (fun z => factor (L z) p (hq₀ z) (i z) (S z)) := by sorry

theorem flat_printable (p : ℕ) (a : ∀ z, Fin (q z) → ℝ)
    (hl : Small L) (hp : ∀ z, 1 ≤ L z) (hq : Fast q) (hq₀ : ∀ z, 0 < q z)
    (hi : Fast i) (ha : Printable (fun z => a z (direction (L z) p (hq₀ z) (i z))))
    (hb : Printable b) :
    Printable (fun z => factor (L z) p (hq₀ z) (i z) (flat (a z) (b z))) := by sorry

theorem piece_printable (p : ℕ) (a b : ∀ z, Segment (q z))
    (mid : ∀ z, ℕ → Segment (q z)) (hl : Fast L) (hq : Fast q)
    (hq₀ : ∀ z, 0 < q z) (hi : Fast i) (hn : Fast n) (hm : Fast m) (hm₀ : ∀ z, 0 < m z)
    (ha : Printable (fun z => factor (L z) p (hq₀ z) (i z) (a z)))
    (hb : Printable (fun z => factor (L z) p (hq₀ z) (i z) (b z)))
    (hc : ∀ j : α → ℕ, Fast j → (∀ z, j z < m z) →
      Printable (fun z => factor (L z) p (hq₀ z) (i z) (mid z (j z)))) :
    Printable (fun z => clock (L z) p (hq₀ z) (piece (n z) (m z) (a z) (mid z) (b z)) (i z)) := by sorry

theorem first_scale (ht : Printable T) (hn : Fast n) (hn₀ : ∀ i, 0 < n i)
    (hb : Printable b) : Printable (fun i => (-T i / n i)*b i) := by sorry

theorem fin_zero {v : ∀ z, Fin (q z + 1)} (hv : Fast (fun z => (v z).val)) :
    Fast (fun z => decide (v z = 0)) := by sorry

theorem finite_printable (p : ℕ) (hl : Small L) (hp : ∀ z, 1 ≤ L z) (hq : Fast q)
    (hi : Fast i) (hn : Fast n) (ht : Printable T) (hb : Printable b)
    (hr : Small R) (hu : ∀ z, T z ≤ R z) (hm : ∀ z, Mesh (T z) (δ z) (n z)) :
    Printable (fun z => clock (L z) p (Nat.succ_pos (q z))
      (finiteAt (q z) (n z) (T z) (b z)) (i z)) := by sorry

theorem oscillatory_printable (p : ℕ) (hl : Small L) (hp : ∀ z, 1 ≤ L z)
    (hi : Fast i) (hn : Fast n) (ht : Printable T) (hb : Printable b)
    (hr : Small R) (hu : ∀ z, T z ≤ R z) (hm : ∀ z, Mesh (T z) (δ z) (n z)) :
    Printable (fun z => clock (L z) p (Nat.succ_pos 2)
      (splitAt (n z) (T z) (b z)) (i z)) := by sorry

end FourierSchur.RegisterBus.Program

end
end

-- Interaction Layer General Retag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A permutation of the retained tag induces the same permutation of
the external registers of each job. No implementation of the abstract
permutation is needed. The load network may use its own row order. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (ket)
open InteractionLayerRoute (SlotBits)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {M n p D : ℕ} {l : List Item} {X : Type}

theorem permute_exists (p : ℕ) (hd : l.Nodup) (f : Bits n ≃ Bits n) :
    ∃ g : Bits (span p n l) ≃ Bits (span p n l), ∀ u : SlotBits p, ∀ z,
      g (rows₀ p (payload u) z l) = rows₀ p (payload u) (f z) l := by sorry

def relocate (p : ℕ) (hd : l.Nodup) (f : Bits n ≃ Bits n) :=
  (permute_exists p hd f).choose

def retag (p : ℕ) (hd : l.Nodup) (f : Bits n ≃ Bits n) :
    Space (span p n l) ≃ₗᵢ[ℂ] Space (span p n l) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (relocate p hd f)

theorem retag_rows (hd : l.Nodup) (f : Bits n ≃ Bits n) (u : SlotBits p) (z : Bits n) :
    retag p hd f (ket (rows₀ p (payload u) z l)) = ket (rows₀ p (payload u) (f z) l) := by sorry

theorem retag_entry (p : ℕ) (hd : l.Nodup) (f : Bits n ≃ Bits n) (g : {g // g ∈ l})
    (z : Bits (entry p n hd g).t) :
    ∃ w, ∀ x : Space (span p n l),
      split (entry p n hd g).e (retag p hd f x) z = split (entry p n hd g).e x w := by sorry

theorem retag_job (hd : l.Nodup) (f : Bits n ≃ Bits n) (g : {g // g ∈ l})
    {x y : X → Space (span p n l)} (h : (entry p n hd g).acts D x y) :
    (entry p n hd g).acts D (fun i => retag p hd f (x i)) (fun i => retag p hd f (y i)) := by sorry

theorem retag_runs (hd : l.Nodup) (f : Bits n ≃ Bits n)
    {x y : X → Space (span p n l)} (h : Runs D (tableJobs p n hd) x y) :
    Runs D (tableJobs p n hd) (fun i => retag p hd f (x i)) (fun i => retag p hd f (y i)) := by sorry

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Retained Registers Column
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A coherent digit of h selects the actual common band circuit, including
all lengths, all zero and idle slots and the length-zero vacuum. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RetainedRegisters
open Model SchurControl
open QuerySegmentsLayer (Full)
open QueryPhysical (Library capBill roundoff)
open InteractionLayerShare (Positive FullFamily collect stacked fullBox layerFee)
open InteractionLayerLedger (Guard)
open InteractionLayerLedger.Comb (Band)
open InteractionLayerNext (Installed slotBits)
open InteractionLayerNext.BandTree (Bus Tick Column tick_norm panel_column)
open InteractionLayerPrice (Paid)
open InteractionLayerVoucher (book cap path)
variable {n a M k d m w D p G R g : ℕ} {X J : Type} [Fintype J]
  {δ : ℝ} {V : ℕ → Σ n, Circuit n} {lib : Library} {τ : J → Bits a}

theorem scale_tick {x y : X → Full k d} (h : Tick D w m x y) (b : X → ℂ) :
    Tick D w m (fun z => b z • x z) (fun z => b z • y z) := by sorry

def state (hd : 1 ≤ d) (b : X → ℂ) (u : FullFamily M d X) :=
  collect b (stacked hd u)

theorem state_scale (hd : 1 ≤ d) (u : FullFamily M d X) (b f : X → ℂ) :
    state hd (fun z => f z * b z) (M:=M) (fun k z => f z • u k z) =
      fun z => f z • state hd b u z := by sorry

theorem state_norm (hd : 2 ≤ d) {u v : FullFamily M d X} (b : X → ℂ)
    (hv : ∀ k z, ‖v k z‖ = ‖u k z‖) (z : X) :
    ‖state (by omega : 1 ≤ d) b v z‖ = ‖state (by omega : 1 ≤ d) b u z‖ := by sorry

def work (M d : ℕ) := Fintype.card (Band M d) * capBill M
def fee (M d g G : ℕ) := Fintype.card (Band M d) * layerFee M g + work M d * G
def loss (p D M d : ℕ) (δ : ℝ) :=
  (work M d:ℝ) * (δ + roundoff p M d D)

theorem physical (hd : 2 ≤ d) (hm : 0 < M) (hdD : d ≤ D)
    (hb : Bus (slotBits p) D w m M d g X (by omega))
    (hi : Installed V lib p M D G R δ)
    {u v : FullFamily M d X} (h : Column D w m u v) (b : X → ℂ)
    (hn : ∀ z, ‖state (by omega : 1 ≤ d) b u z‖ ≤ 1) :
    Paid (book V p M d D G) (state (by omega) b u) (state (by omega) b v)
      (fee M d g G) (work M d * G) (cap M G) (loss (slotBits p) D M d δ) := by sorry

def bus (τ : J → Bits a) (hd : 1 ≤ d) (b : X × J → ℂ) (u : FullFamily M d (X × J)) :=
  fun z : X => store τ (fun j => state hd b u (z,j))

def switch (τ : J → Bits a) (i : Fin a)
    (u v : FullFamily M d (X × J)) : FullFamily M d (X × J) :=
  fun k z => if τ z.2 i then v k z else u k z

omit [Fintype J] in
theorem switch_state (i : Fin a) (hd : 1 ≤ d) (b : X × J → ℂ)
    (u v : FullFamily M d (X × J)) (z : X × J) :
    state hd b (switch τ i u v) z =
      if τ z.2 i then state hd b v z else state hd b u z := by sorry

theorem column (ht : Function.Injective τ) (i : Fin a) (hd : 2 ≤ d)
    (hm : 0 < M) (hdD : d ≤ D)
    (hb : Bus (slotBits p) D w m M d g (X × J) (by omega))
    (hi : Installed V lib p M D G R δ)
    {u v : FullFamily M d (X × J)} (h : Column D w m u v) (b : X × J → ℂ)
    (hn : ∀ z, ‖bus τ (by omega : 1 ≤ d) b u z‖ ≤ 1) :
    Paid (Guard (book V p M d D G)) (bus τ (by omega) b u)
      (bus τ (by omega) b (switch τ i u v))
      (22*fee M d g G) (work M d * G) (cap M G) (loss (slotBits p) D M d δ) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Orient
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every retained clock uses the same orientation flags. Conjugation
is performed on the whole tagged state, including vacuum amplitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ComplexConjugate
namespace FourierSchur.RetainedRegisters
open Model InteractionLayerShare QuerySegmentsConjugate
open QueryCapacityPack (bar_sum)
open QuerySegmentsFlags PrefixCoordinates
open QueryPhysical (Library)
open InteractionLayerPrice (Paid)
open InteractionLayerLedger (bar_slot bar_wave reflect)
open PhaseLogCalls (Query)
open PhaseLogRetained (scale)
open TwoGroupsCoherent (family)
variable {X J : Type} [Fintype J] {M d a n B F : ℕ} {H δ : ℝ} {lib : Library}
    {τ : J → Bits a}

theorem bus_bar (τ : J → Bits a) (hd : 1 ≤ d) (b : X × J → ℂ)
    (x : FullFamily M d (X × J)) (i : X) :
    bar (bus τ hd b x i) = bus τ hd (fun z => conj (b z)) (fun k z => bar (x k z)) i := by sorry

theorem reflect_bus (τ : J → Bits a) (hd : 1 ≤ d) (r : Bool) (b : X × J → ℂ)
    (x y : FullFamily M d (X × J))
    (h : Paid lib (bus τ hd (reflect r b) (fun k z => mirror r (x k z)))
      (bus τ hd (reflect r b) (fun k z => mirror r (y k z))) B F H δ) :
    Paid lib (bus τ hd b x) (bus τ hd b y) B F H δ := by sorry

variable [Nonempty (Fin d)]

def rotated (f : J → ℝ) (q : Query) (x : FullFamily M d (X × J)) :
    FullFamily M d (X × J) :=
  fun k z => InteractionLayerLedger.action (branch f q z.2) x k z

def starting (f : J → ℝ) (q : Query) (x : FullFamily M d (X × J)) :
    FullFamily M d (X × J) :=
  fun k z => InteractionLayerLedger.before (branch f q z.2) x k z

omit [Fintype J] [Nonempty (Fin d)] in
theorem state_congr (hd : 1 ≤ d)
    {u v : FullFamily M d X} (b : X → ℂ) (i : X) (h : ∀ k, u k i = v k i) :
    state hd b u i = state hd b v i := by sorry

theorem begin_norm (ht : Function.Injective τ) (hd : 2 ≤ d) (f : J → ℝ) (q : Query)
    (hq : ∀ j, (branch f q j).parameter ≤ 0)
    (x : FullFamily M d (X × J)) (b : X × J → ℂ) (i : X) :
    ‖bus τ (by omega : 1 ≤ d) (reflect q.conjugate b) (starting f q x) i‖ ≤
      ‖bus τ (by omega : 1 ≤ d) b x i‖ := by sorry

theorem orient (τ : J → Bits a) (hd : 1 ≤ d) (f : J → ℝ) (q : Query)
    (b : X × J → ℂ) (x : FullFamily M d (X × J))
    (h : Paid lib (bus τ hd (reflect q.conjugate b) (starting f q x))
      (bus τ hd (reflect q.conjugate b)
        (fun k z => op k.val.val d (family k.val.val d (branch f q z.2).parameter)
           (starting f q x k z))) B F H δ) :
    Paid lib (bus τ hd b x) (bus τ hd b (rotated f q x)) B F H δ := by sorry

end FourierSchur.RetainedRegisters

end
end
