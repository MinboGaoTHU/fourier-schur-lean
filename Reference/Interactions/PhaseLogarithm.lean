import Reference.CircuitPrimitives.CapacityInput
import Reference.Hecke.InitialState
import Reference.Hecke.SuccessiveMeasurements
import Reference.QueryCircuits.QueryCapacityPackBase
import Reference.Fourier.RestrictedTransform
import Mathlib.Analysis.Complex.Trigonometric
import Reference.Interactions.TwoGroupCoupling
import Mathlib.LinearAlgebra.Matrix.Reindex
import Reference.HarmonicAnalysis.PieriSpectrum
import Reference.Uniformity.ReversibleEvaluation
import Reference.CircuitPrimitives.TwistFlatChart

-- Phase Log Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 6.3, identification of individual basis lines

Once the wrapping-tree vector and the prefix-invariance statements are
available, the identification of the real normalized columns with the
transported basis, up to phases, follows. No assumption on continuity
of the selected phases is made.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.PhaseLogBasis
open HeckeEncoding HeckeTensor PhaseLogHecke PhaseLogImage PhaseLogRigidity PhaseLogPrefix
open Transport Matrix Set

variable {k d : ℕ} {T : Realization k d}
  {S : ℂ → Matrix (Register k d) (Register k d) ℂ}

def transition (T : Realization k d) (S : ℂ → Matrix (Register k d) (Register k d) ℂ)
    (a : ℝ) := (atParameter T a)ᴴ * (S a * atParameter T 0)

theorem transition_zero (T : Realization k d) (hs : S 0 = 1) : transition T S 0 = 1 := by sorry

theorem transition_cont (T : Realization k d)
    (hs : ContinuousOn (fun a : ℝ => S a) (Icc (-1:ℝ) 0)) :
    ContinuousOn (transition T S) (Icc (-1:ℝ) 0) := by sorry

theorem phase {α : Type*} [Fintype α] [DecidableEq α] (V : Matrix α α ℂ)
    (hu : Vᴴ * V = 1) (hd : ∀ x y, x ≠ y → V x y = 0) (y : α) :
    cis (Complex.arg (V y y)) = V y y := by sorry

/-- The wrapped seed, adjacent-generator stability and preservation of
    classical prefix types are the input from the geometric construction. -/
theorem identify (hs : ContinuousOn (fun a : ℝ => S a) (Icc (-1:ℝ) 0)) (h0 : S 0 = 1)
    (hu : ∀ a ∈ Icc (-1:ℝ) 0, (S a)ᴴ * S a = 1)
    (hw : ∀ a ∈ Icc (-1:ℝ) 0, Seed (Real.exp (-Real.pi*a)) (S a * atParameter T 0))
    (hg : ∀ a ∈ Icc (-1:ℝ) 0, Stable (Real.exp (-Real.pi*a)) (S a * atParameter T 0))
    (hp : ∀ a ∈ Icc (-1:ℝ) 0, PreservesPrefix T (Real.exp (-Real.pi*a)) (S a)) :
    CarriesLines T S := by sorry

end FourierSchur.PhaseLogBasis

end
end

-- Grid Seed Power
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.3. Explicit uniform exponents for the seed estimates -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridSeed
open Pulse
variable {ι : Type*} {L c : ℕ} {D P M : ℝ}

theorem seedBase_power (hL : 4 ≤ L) (hD : 1 ≤ D) (hP : 1 ≤ P)
    (hd : D ≤ (L:ℝ)^c) (hp : P ≤ (L:ℝ)^c) :
    seedBase L D P ≤ (L:ℝ)^(2*c+21) := by sorry

theorem linear_D_power (hL : 4 ≤ L) (l : List ι) (hl : (l.length:ℝ) ≤ (L:ℝ)^c) :
    8*l.length+1 ≤ (L:ℝ)^(c+2) := by sorry

theorem quartic_D_power (hL : 4 ≤ L) (l : List (ℝ × Pulse.Tree ι))
    (hl : (l.length:ℝ) ≤ (L:ℝ)^c) (hM : 1 ≤ M) (hm : M ≤ (L:ℝ)^c) :
    512*l.length*M+1 ≤ (L:ℝ)^(2*c+5) := by sorry

theorem linear_base (hL : 4 ≤ L) (l : List ι) (hl : (l.length:ℝ) ≤ (L:ℝ)^c)
    (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^c) :
    seedBase L (8*l.length+1) P ≤ (L:ℝ)^(2*c+25) := by sorry

theorem quartic_base (hL : 4 ≤ L) (l : List (ℝ × Pulse.Tree ι))
    (hl : (l.length:ℝ) ≤ (L:ℝ)^c) (hM : 1 ≤ M) (hm : M ≤ (L:ℝ)^c) :
    seedBase L (512*l.length*M+1) 1 ≤ (L:ℝ)^(4*c+31) := by sorry

end FourierSchur.GridSeed

end
end

-- Twist Tree Rotate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.3. Intertwining at a site rotation

The alphabet identity treats the two affected internal nodes.
Invariance under total matrix units moves the associator through every
ancestor, while disjointness handles all sibling subtrees.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.TwistTree
open Finset HilbertConnection MixedConnection TwistSites ConnectionCommute

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α] [Nonempty α]
  {d : S → Bool} {h : ℝ} {I : Finset α} {A B E : Finset S}
  {a b c : Site S} {X Y : Op (Space S α)} (t : Tree I)

theorem product_eval (hab : Disjoint A B) (hu : Product d A B h t X)
    (hc : c.Valid) (hs : Disjoint (A ∪ B) c.support) : Commute X (eval d h t c) := by sorry

theorem rotation_formula {M : Type*} [Monoid M] {x y z u v w q f : M}
    (hx : Commute v x) (hf : v * w * f = u * q) :
    z * y * v * x * w * f = z * (y * x * u) * q := by sorry

theorem rotate (ha : ((a.node b).node c).Valid)
    (hf : reassociate d a.support b.support c.support I h X) :
    eval d h t (a.node (b.node c)) * X = eval d h t ((a.node b).node c) := by sorry

theorem motion_cut (hm : Motion d I h E X) (hab : Disjoint A B)
    (hs : E ⊆ A ∨ E ⊆ B) : Commute (cut d h t A B) X := by sorry

theorem motion_eval (hm : Motion d I h E X) (hc : c.Valid) (hs : Disjoint c.support E) :
    Commute (eval d h t c) X := by sorry

theorem lift_left_eq {M : Type*} [Monoid M] {a b x w : M} (y : M)
    (hw : Commute w x) (hb : b*x = a) : y*b*w*x = y*a*w := by sorry

theorem lift_right_eq {M : Type*} [Monoid M] {a b x w y : M}
    (hw : Commute w x) (hy : Commute y x) (hb : b*x = a) : b*y*w*x = a*y*w := by sorry

theorem Move.correct (hm : Move d I h a b X) (ha : a.Valid) :
    eval d h t b * X = eval d h t a := by sorry

end FourierSchur.TwistTree

end
end

-- Phase Log Sectors
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# From classical prefix shapes to individual phase lines

Only preservation of the classical shape of each prefix is needed.
The condition is on adjacent Hecke generators, before selecting any
individual basis lines, and implies the full-image stability as well.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.PhaseLogSectors
open HeckeTensor HeckeEncoding PhaseLogHecke PhaseLogImage PhaseLogRigidity PhaseLogJucys
open PhaseLogPrefix Matrix Set

variable {k d : ℕ} {t : ℝ} {T : Realization k d}

def diagram (b : Bool) (n : ℕ) (x : Labels k d) : Finset (Fin k × Fin k) :=
  (Finset.univ.filter (fun i : Fin k => i.val < n)).image
    (fun i => ((tableau b x).val.symm i).val)

theorem sum_content (b : Bool) (n : ℕ) (x : Labels k d) :
    statistic b n x = ∑ c ∈ diagram b n x, ((c.2.val : ℤ) - c.1.val) := by sorry

def Sectors (t : ℝ) (A : Matrix (Register k d) (Labels k d) ℂ) : Prop :=
  ∀ b n, ∀ u : ℕ, u+1 < n → ∃ C : Matrix (Labels k d) (Labels k d) ℂ,
    side b (family t k d u) * A = A * C ∧
    ∀ x y, diagram b n x ≠ diagram b n y → C x y = 0

theorem stable {A : Matrix (Register k d) (Labels k d) ℂ} (hu : Aᴴ * A = 1)
    (hg : Sectors t A) : Stable t A := by sorry

theorem preserves {A : Matrix (Register k d) (Labels k d) ℂ} (hu : Aᴴ * A = 1)
    (hg : Sectors t A) (b : Bool) (n : ℕ) (c : ℤ) (u : ℕ) (hn : u+1 < n) :
    Commute (A * proj k d b n c * Aᴴ) (side b (family t k d u)) := by sorry

theorem pullback {ι : Type*} [Fintype ι] [DecidableEq ι] {P S G : Matrix ι ι ℂ}
    (hu : Sᴴ * S = 1) (hp : Commute (S * P * Sᴴ) G) : Commute P (Sᴴ * G * S) := by sorry

set_option maxHeartbeats 700000 in
theorem identify {S : ℂ → Matrix (Register k d) (Register k d) ℂ}
    (hs : ContinuousOn (fun a : ℝ => S a) (Icc (-1:ℝ) 0)) (h0 : S 0 = 1)
    (hu : ∀ a ∈ Icc (-1:ℝ) 0, (S a)ᴴ * S a = 1)
    (hw : ∀ a ∈ Icc (-1:ℝ) 0, Seed (Real.exp (-Real.pi*a)) (S a * atParameter T 0))
    (hg : ∀ a ∈ Icc (-1:ℝ) 0, Sectors (Real.exp (-Real.pi*a)) (S a * atParameter T 0)) :
    CarriesLines T S := by sorry

open PhaseLogCalls PhaseLogInverse PhaseLogClean Transport
open scoped Matrix.Norms.L2Operator

/-- The analytic hypotheses of F.4 give continuity. The two geometric
    inputs replace all uses of the phase-line assertion in both directions. -/
theorem clean_change {A C K L h : ℝ} {r : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : ℂ → Matrix (Register k d) (Register k d) ℂ}
    {E : Matrix κ (Register k d) ℂ} {V : Query → Matrix κ κ ℂ}
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 1 ≤ L) (hk : 2 ≤ K) (hk' : K ≤ Real.exp (C*L))
    (hh : h ∈ Icc (-1:ℝ) 0)
    (hs : DifferentiableOn ℂ S (Ω K)) (hb : ∀ z ∈ Ω K, ‖S z‖ ≤ Real.exp (C*K^r))
    (hu : ∀ a ∈ Icc (-1:ℝ) 0, (S a)ᴴ * S a = 1) (hz : S 0 = 1)
    (hw : ∀ a ∈ Icc (-1:ℝ) 0, Seed (Real.exp (-Real.pi*a)) (S a * atParameter T 0))
    (hg : ∀ a ∈ Icc (-1:ℝ) 0, Sectors (Real.exp (-Real.pi*a)) (S a * atParameter T 0))
    (hj : Eᴴ * E = 1)
    (hp : Local (fun a : ℝ => S a) E V (Real.exp (-(A+countFactor A C r+3)*L))
      (schedule A C r L h) (atParameter T 0)) :
    let l := schedule A C r L h
    let X := E * atParameter T 0
    let Y := E * atParameter T h
    ‖(Matrix.toEuclideanLin (circuit V l * X - Y)).toContinuousLinearMap‖ ≤ Real.exp (-A*L) ∧
    ‖(Matrix.toEuclideanLin (circuit (reverseGate V) (backwards l) * Y - X)
      ).toContinuousLinearMap‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.PhaseLogSectors

end
end

-- Grid Seed Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.3. From the input data of (G.1) to the grid recursion and the Dyson equation -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridSeed
open Pulse FreeWords PowerSeries GridPrimitive
variable {ι : Type} {L d : ℕ} {ν B M P : ℝ}

theorem parameter_bounds (hν : 0 ≤ ν) : 0 < a ν ∧ |a ν| ≤ 1 := by sorry

def linearCoeffs (L : ℕ) (ν : ℝ) (c : ι → ℝ → ℝ → ℝ) (l : List ι)
    (n : ℕ) : GridSymbol.Field ι :=
  coeff n (linearA (a ν) (GridCutoff.g L) c l)

def quarticCoeffs (L : ℕ) (l : List (ℝ × Pulse.Tree ι)) (n : ℕ) : GridSymbol.Field ι :=
  coeff n (quarticA (a 0) (GridCutoff.g L) l)

theorem linear_spec (hL : 4 ≤ L) (hν : 0 ≤ ν)
    (l : List ι) (hl : (l.length:ℝ) ≤ (L:ℝ)^d)
    (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^d) (hB : (L:ℝ)^(2*d+25) ≤ B)
    (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hs : ∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 → ContDiff ℝ (4*L:ℕ) (f i m))
    (hc : ∀ i t θ, (c i t θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, GridSymbol.phase m θ * f i m t)
    (hb : ∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ p ≤ 4*L, ∀ t ∈ Set.Icc (-1:ℝ) 1,
      ‖iteratedDeriv p (f i m) t‖ ≤ P^(p+1)) :
    GridSymbol.SeedBounds L B (linearCoeffs L ν c l) ∧
    GridSymbol.Origin L ν (linearCoeffs L ν c l)
      (fun t => C (linearY l (fun i => c i t (ν*t))) * X^1) ∧
    ∀ t θ w : ℝ, (↑(run (pulseUnit L) (linearSeed (GridCutoff.g L) c l t θ
      (a ν+w) w)) : Jet ι L) = 1 + ((w^1*(a ν+w):ℝ):ℂ) •
        GridSymbol.total L (linearCoeffs L ν c l) t θ w := by sorry

theorem quartic_spec (hL : 4 ≤ L) (l : List (ℝ × Pulse.Tree ι))
    (hl : (l.length:ℝ) ≤ (L:ℝ)^d) (hM : 1 ≤ M) (hm : M ≤ (L:ℝ)^d)
    (hB : (L:ℝ)^(4*d+31) ≤ B)
    (ht : ∀ r ∈ l, leaves r.2 = 4) (hb : ∀ r ∈ l, |r.1| ≤ M) :
    GridSymbol.SeedBounds L B (quarticCoeffs L l) ∧
    GridSymbol.Origin L 0 (quarticCoeffs L l) (fun _ => C (quarticY l) * X^4) ∧
    ∀ t θ w : ℝ, (↑(run (pulseUnit L) (bracketSeed (GridCutoff.g L) l t θ
      (a 0+w) w)) : Jet ι L) = 1 + ((w^4*(a 0+w):ℝ):ℂ) •
        GridSymbol.total L (quarticCoeffs L l) t θ w := by sorry

end FourierSchur.GridSeed

end
end

-- Grid Seed Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm G.1. Both resource bounds for the actual pulses -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridSeed
open Pulse FreeWords
variable {ι : Type*} {P M w : ℝ} {L : ℕ}

theorem count_charge (v : Word ι) : charge (fun _ => 1) v = (v.length:ℝ) := by sorry

theorem charge_realize (v : Word (Tag ι)) (b : ι → ℝ) (hP : 1 ≤ P)
    (hb : ∀ i, |b i| ≤ P) (hw : |w| ≤ 1) :
    charge id (realize v b w) ≤ charge id v * P := by sorry

theorem cutoff_scale {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) (t : ℝ) :
    |x * GridCutoff.g L t| ≤ 2 := by sorry

theorem linear_cost (L : ℕ) (l : List ι) (c : ι → ℝ → ℝ → ℝ) (hP : 1 ≤ P)
    (hc : ∀ i, ∀ t ∈ Set.Icc (-1:ℝ) 1, ∀ θ, |c i t θ| ≤ P) :
    SeedBound (fun _ => 1) (linearSeed (GridCutoff.g L) c l) l.length ∧
    SeedBound id (linearSeed (GridCutoff.g L) c l) (l.length*(2*P)) := by sorry

theorem quartic_cost (L : ℕ) (l : List (ℝ × Pulse.Tree ι)) (hl : ∀ r ∈ l, leaves r.2 = 4)
    (hM : 1 ≤ M) (hb : ∀ r ∈ l, |r.1| ≤ M) :
    SeedBound (fun _ => 1) (bracketSeed (GridCutoff.g L) l) (64*l.length) ∧
    SeedBound id (bracketSeed (GridCutoff.g L) l) (64*l.length*M*2) := by sorry

theorem mode_abs (m : ℤ) (θ : ℝ) : ‖GridSymbol.phase m θ‖ = 1 := by sorry

theorem linear_value (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hc : ∀ i, ∀ t ∈ Set.Icc (-1:ℝ) 1, ∀ θ,
      (c i t θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, GridSymbol.phase m θ * f i m t)
    (hb : ∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ t ∈ Set.Icc (-1:ℝ) 1, ‖f i m t‖ ≤ P) :
    ∀ i, ∀ t ∈ Set.Icc (-1:ℝ) 1, ∀ θ, |c i t θ| ≤ 3*P := by sorry

theorem pulse_cost (S : Seed ι) {A B : ℝ}
    (hS : SeedBound (fun _ => 1) S A ∧ SeedBound id S B)
    (L k : ℕ) {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 < z) (hz' : z ≤ 1) :
    ((pulseWord S L k ν z).length:ℝ) ≤ ((2*L-1:ℕ):ℝ) * (2 * (steps L k z * A)) ∧
    charge id (pulseWord S L k ν z) ≤ ((2*L-1:ℕ):ℝ) * (2 * (steps L k z * B)) := by sorry

end FourierSchur.GridSeed

end
end

-- Twist Tree
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.3. Independence of the site tree

All valid parenthesizations of the same ordered list are joined by
rotations of consecutive subtrees. Their connecting operator is unique,
is independent of the alphabet tree, and preserves all vectors annihilated
by the total matrix units. Thus the transported invariant space is the
same for every parenthesization.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open HilbertConnection MixedConnection TwistSites

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {d : S → Bool} {I : Finset α} {h : ℝ} {E Z : Finset S}
  {a b : Site S} {X Y : Op (Space S α)}

def invariants (d : S → Bool) (Z : Finset S) (I : Finset α) : Set (Space S α) :=
  {v | ∀ i ∈ I, ∀ j ∈ I, block d Z i j v = 0}

theorem Motion.total (hm : Motion d I h E X) (hz : E ⊆ Z) {i j : α}
    (hi : i ∈ I) (hj : j ∈ I) : Commute X (block d Z i j) := by sorry

theorem Motion.preserves (hm : Motion d I h E X) (hz : E ⊆ Z)
    {v : Space S α} (hv : v ∈ invariants d Z I) : X v ∈ invariants d Z I := by sorry

variable [Nonempty α]

theorem Move.unique (t : Tree I) (ha : a.Valid) (hx : Move d I h a b X)
    (hy : Move d I h a b Y) : X = Y := by sorry

theorem site_independence (d : S → Bool) (h : ℝ) (t : Tree I)
    (ha : a.Valid) (he : a.leaves = b.leaves) :
    ∃ X, Motion d I h a.support X ∧ eval d h t b * X = eval d h t a := by sorry

theorem coherent_moves (d : S → Bool) (h : ℝ) (I : Finset α)
    (ha : a.Valid) (he : a.leaves = b.leaves) :
    ∃ X, Move d I h a b X ∧ X ∈ unitary _ ∧
      ∀ t : Tree I, eval d h t b * X = eval d h t a := by sorry

theorem tree_image (d : S → Bool) (h : ℝ) (t : Tree I)
    (ha : a.Valid) (he : a.leaves = b.leaves) (hz : a.support ⊆ Z) :
    (eval d h t a) '' invariants d Z I = (eval d h t b) '' invariants d Z I := by sorry

end FourierSchur.TwistTree

end
end

-- Prefix Coordinates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.3. Coordinates for the two words and the generators of (D.2) -/
set_option autoImplicit false
noncomputable section
open scoped Classical Kronecker
namespace FourierSchur.PrefixCoordinates

open HeckeTensor PhaseLogHecke PhaseLogImage PhaseLogJucys Matrix
open HilbertConnection MixedConnection

abbrev Sites (k : ℕ) := Bool × Fin k
abbrev O (k d : ℕ) := Op (Space (Sites k) (Fin d))

def β (k d : ℕ) : (Sites k → Fin d) ≃ Register k d where
  toFun f := (fun i => f (false,i),fun i => f (true,i))
  invFun w := fun i => if i.1 then w.2 i.2 else w.1 i.2
  left_inv f := by funext ⟨b,i⟩; cases b <;> rfl
  right_inv w := by rfl

def reindexWords (k d : ℕ) :
    Matrix (Register k d) (Register k d) ℂ ≃⋆ₐ[ℂ] Matrix (Sites k → Fin d) (Sites k → Fin d) ℂ :=
  { Matrix.reindexAlgEquiv ℂ ℂ (β k d).symm with
    map_star' := fun _ => rfl
    map_smul' := fun _ _ => rfl }

def op (k d : ℕ) : Matrix (Register k d) (Register k d) ℂ ≃⋆ₐ[ℂ] O k d :=
  (reindexWords k d).trans (Matrix.toEuclideanCLM (n:=Sites k → Fin d) (𝕜:=ℂ))

def G (t : ℝ) (k d : ℕ) (b : Bool) (u : ℕ) : O k d := op k d (side b (family t k d u))

variable {k d : ℕ}

theorem op_apply (M : Matrix (Register k d) (Register k d) ℂ)
    (f : Space (Sites k) (Fin d)) (x : Sites k → Fin d) :
    op k d M f x = (M *ᵥ (fun w => f ((β k d).symm w))) (β k d x) := by sorry

theorem transpose (t : ℝ) (k d u : ℕ) : (family t k d u)ᵀ = family t k d u := by sorry

theorem side_left (M : Mat k d) (f : Register k d → ℂ) (x y : Tableaux.Word k d) :
    (side false M *ᵥ f) (x,y) = (M *ᵥ (fun w => f (w,y))) x := by sorry

theorem side_right (M : Mat k d) (f : Register k d → ℂ) (x y : Tableaux.Word k d) :
    (side true M *ᵥ f) (x,y) = (Mᵀ *ᵥ (fun w => f (x,w))) y := by sorry

theorem sliced (x : Sites k → Fin d) (b : Bool) (i j : Fin k) :
    Hecke.exchange (b,i) (b,j) x =
      fun s => if s.1 = b then x (b,Equiv.swap i j s.2) else x s := by sorry

theorem G_apply (t : ℝ) (b : Bool) {i j : Fin k} (hij : i.val+1 = j.val)
    (f : Space (Sites k) (Fin d)) (x : Sites k → Fin d) :
    G t k d b i.val f x = f (Hecke.exchange (b,i) (b,j) x) +
      Hecke.diagonal t (x (b,i)) (x (b,j)) * f x := by sorry

theorem G_single (t : ℝ) (b : Bool) {i j : Fin k} (hij : i.val+1 = j.val)
    (w : Sites k → Fin d) :
    G t k d b i.val (EuclideanSpace.single w 1) =
      EuclideanSpace.single (w ∘ Equiv.swap (b,i) (b,j)) 1 +
        Hecke.diagonal t (w (b,i)) (w (b,j)) • EuclideanSpace.single w 1 := by sorry

theorem G_star (t : ℝ) (k d : ℕ) (b : Bool) (u : ℕ) : star (G t k d b u) = G t k d b u := by sorry

end FourierSchur.PrefixCoordinates

end
end

-- Reassociate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reassociation Hamiltonians preserve the width cut

After expansion in site masks, each nonzero pair of equal variances is a
slot transposition. Its restriction to a preserved parent is another
permutation of that parent's positions. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.Reassociate
open Tableaux hiding letters
open WordCasimir SiteWidth SiteRestriction BlockWidth SlotBlocks
open TransportBracket TransportWords Collective
open scoped Classical

variable {k d w : ℕ} {s : Finset (Fin k)} {v : V k d}

def permute (g : Perm k) : Module.End ℂ (V k d) where
  toFun v := (vec k d).symm (slots g (vec k d v))
  map_add' x y := by
    apply (vec k d).injective
    rw [map_add,map_add,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    rfl
  map_smul' c x := by
    apply (vec k d).injective
    rw [map_smul,RingHom.id_apply,map_smul,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    rfl

theorem permute_coeff (g : Perm k) (v : V k d) (y : Word k d) :
    vec k d (permute g v) y = vec k d v (y ∘ g) := by sorry

theorem block_permute (hv : Bound s w v) (g : Perm k) (hg : ∀ a, a ∈ s ↔ g a ∈ s) :
    Bound s w (permute g v) := by sorry

theorem swap_action {a c : Fin k} (h : a ≠ c) :
    swapSum (site (I := Fin d) a) (site c) = permute (Equiv.swap a c) := by sorry

theorem swap_preserves (a c : Fin k) (h : a ∈ s ↔ c ∈ s) :
    ∀ i, i ∈ s ↔ Equiv.swap a c i ∈ s := by sorry

theorem dual_pair {I R : Type} [Fintype I] [Ring R] (X Y : I → I → R) :
    swapSum (dual X) (dual Y) = swapSum X Y := by sorry

theorem exchange_pair (b : Fin k → Bool) {a c : Fin k} (h : a ≠ c) (hb : b a = b c) :
    swapSum (letters (d := d) b a) (letters b c) = permute (Equiv.swap a c) := by sorry

theorem shuffle {I J M : Type} [Fintype I] [Fintype J] [AddCommMonoid M]
    (F : I → I → J → J → M) :
    (∑ i, ∑ j, ∑ a, ∑ c, F i j a c) = ∑ a, ∑ c, ∑ i, ∑ j, F i j a c := by sorry

theorem expand {I R : Type} [Fintype I] [Ring R] [Algebra ℂ R]
    (E : Fin k → I → I → R) (δ : ℂ) (p q : Fin k → ℂ) :
    ham E δ p q (fun _ => 1) (fun _ => 1) =
      ∑ a, ∑ c, (δ * (p a * q c)) • swapSum (E a) (E c) := by sorry

theorem ham_permutations (b : Fin k → Bool) (δ : ℂ) (p q : Fin k → ℂ)
    (hd : ∀ i, p i * q i = 0) (hb : ∀ a c, p a * q c ≠ 0 → b a = b c) :
    ham (letters (d := d) b) δ p q (fun _ => 1) (fun _ => 1) =
      ∑ a, ∑ c, (δ * (p a * q c)) • permute (Equiv.swap a c) := by sorry

theorem ham_width (b : Fin k → Bool) (δ : ℂ) (p q : Fin k → ℂ)
    (hd : ∀ i, p i * q i = 0) (hb : ∀ a c, p a * q c ≠ 0 → b a = b c) (hv : Width w v) :
    Width w (ham (letters b) δ p q (fun _ => 1) (fun _ => 1) v) := by sorry

theorem constant_width (b : Fin k → Bool) (δ : ℂ) (p q : Fin k → ℂ)
    (hd : ∀ i, p i * q i = 0) (hb : ∀ a c, b a = b c) (hv : Width w v) :
    Width w (ham (letters b) δ p q (fun _ => 1) (fun _ => 1) v) := by sorry

theorem ham_block (b : Fin k → Bool) (δ : ℂ) (p q : Fin k → ℂ)
    (hd : ∀ i, p i * q i = 0) (hb : ∀ a c, p a * q c ≠ 0 → b a = b c)
    (hs : ∀ a c, p a * q c ≠ 0 → (a ∈ s ↔ c ∈ s)) (hv : Bound s w v) :
    Bound s w (ham (letters b) δ p q (fun _ => 1) (fun _ => 1) v) := by sorry

theorem pair_width {w' : ℕ} (b : Fin k → Bool) (δ : ℂ) (p q : Fin k → ℂ)
    (hd : ∀ i, p i * q i = 0) (hb : ∀ a ∈ s, ∀ c ∈ s, b a = b c)
    (hp : ∀ i, p i ≠ 0 → i ∈ s) (hq : ∀ i, q i ≠ 0 → i ∈ s)
    (hv : Bound s w v) (hv' : Bound sᶜ w' v) :
    Bound s w (ham (letters b) δ p q (fun _ => 1) (fun _ => 1) v) ∧
      Bound sᶜ w' (ham (letters b) δ p q (fun _ => 1) (fun _ => 1) v) := by sorry

end FourierSchur.Reassociate

end
end

-- Transport Estimate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Nested commutator estimate for a defining and dual pair

The four subsums separate the two signs and the two kinds of letter.
The resulting bound has no unverified norm or commutator hypotheses.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TransportEstimate
open WordCasimir WordNorm Collective TransportBracket TransportNorm TransportWords
open scoped Classical
variable {k d : ℕ}

def part (b : Fin k → Bool) (p : Fin k → ℂ) (c : Bool) (z : ℂ) :=
  Finset.univ.filter fun i => b i = c ∧ p i = z

theorem mask_split (b : Fin k → Bool) {p : Fin k → ℂ} (hp : Signed p) (i j : Fin d) :
    mask (letters b) Finset.univ p i j =
      (units (part b p false 1) j i - units (part b p false (-1)) j i) -
      (units (part b p true 1) i j - units (part b p true (-1)) i j) := by sorry

theorem act_split (b : Fin k → Bool) {p : Fin k → ℂ} (hp : Signed p) (δ : ℂ) (v : X k d) :
    act (factor (letters b) δ p) v =
      δ • ((SiteNorm.op (part b p false 1) 1 v - SiteNorm.op (part b p false (-1)) 1 v) -
        (SiteNorm.op (part b p true 1) (-1) v - SiteNorm.op (part b p true (-1)) (-1) v)) := by sorry

theorem combine (δ : ℂ) (x y z t : X k d) {B : ℝ}
    (hx : block k d x ≤ B) (hy : block k d y ≤ B)
    (hz : block k d z ≤ B) (ht : block k d t ≤ B) :
    block k d (δ • ((x-y)-(z-t))) ≤ ‖δ‖ * (4*B) := by sorry

theorem bound_of_width (b : Fin k → Bool) (δ : ℂ) {p : Fin k → ℂ} (hp : Signed p)
    {v : X k d} {w : ℕ} (hv : Width v w) :
    block k d (act (factor (letters b) δ p) v) ≤
      ‖δ‖ * (4 * (((d : ℝ) + w) * block k d v)) := by sorry

theorem controls (b : Fin k → Bool) (δ : ℂ) (d w K : ℕ) :
    Controls (letters b) δ (filtration k d w) (block k d)
      (‖δ‖ * (4 * ((d : ℝ) + w + K))) K := by sorry

def bound (d : ℕ) (D : ℝ) (L n : ℕ) := D * d * (L : ℝ) ^ (9*(n+1))

theorem numerical {B D u v : ℝ} {n L d : ℕ} (hL : 4 ≤ L) (hn : n ≤ L)
    (hD : 1 ≤ D) (hB : 0 ≤ B) (hb : B ≤ 12 * L) (hv : 0 ≤ v)
    (hu : D⁻¹ * u ≤ (d : ℝ) * (4^n * (n+1).factorial * B^(n+2) * v)) :
    u ≤ bound d D L n * v := by sorry

theorem estimate {b : Fin k → Bool} {D : ℝ} {w L : ℕ} (hL : 4 ≤ L)
    (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D) (hw : (w : ℝ) ≤ 2*D)
    {x : Op (V k d)} (hx : Generator (letters b) (D : ℂ)⁻¹ x)
    (l : List (Op (V k d))) (hl : ∀ y ∈ l, Generator (letters b) (D : ℂ)⁻¹ y)
    (hn : l.length ≤ L) {v : V k d} (hv : SiteWidth.Width w v) :
    word k d (nested x l v) ≤ bound d D L l.length * word k d v := by sorry

theorem two_words {b : Fin k → Bool} {D : ℝ} {w L : ℕ} (hL : 4 ≤ L)
    (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D) (hw : (w : ℝ) ≤ D)
    {x : Op (V k d)} (hx : Generator (letters b) (D : ℂ)⁻¹ x)
    (l : List (Op (V k d))) (hl : ∀ y ∈ l, Generator (letters b) (D : ℂ)⁻¹ y)
    (hn : l.length ≤ L) {v : V k d} {s : Finset (Fin k)}
    (hs : BlockWidth.Bound s w v) (ht : BlockWidth.Bound sᶜ w v) :
    word k d (nested x l v) ≤ bound d D L l.length * word k d v := by sorry

end FourierSchur.TransportEstimate

end
end

-- Grid Actual
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma G.3 with both actual pulse seeds

The linear and degree-four cases use the specified generator Y and
the literal schedule of Algorithm G.1. The result includes existence
of a solution and the estimate for every solution of the truncated
Dyson equation.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.GridSymbol

open Pulse FreeWords PowerSeries
variable {ι : Type} {L p D H : ℕ} {ν P : ℝ}

def linearGenerator (l : List ι) (c : ι → ℝ → ℝ → ℝ) (ν t : ℝ) : Series ι :=
  C (GridSeed.linearY l fun i => c i t (ν*t)) * X^1

def quarticGenerator (l : List (ℝ × Pulse.Tree ι)) (_t : ℝ) : Series ι :=
  C (GridSeed.quarticY l) * X^4

theorem linear_expansion (hL : 4 ≤ L) (hν : 0 ≤ ν)
    (hD : 2*(2*p+25)+12 ≤ D) (hH : D+5 ≤ H) (hH' : 4*(2*p+25)+41 ≤ H)
    (l : List ι) (hl : (l.length:ℝ) ≤ (L:ℝ)^p) (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hs : ∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 → ContDiff ℝ (4*L:ℕ) (f i m))
    (hc : ∀ i t θ, (c i t θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * f i m t)
    (hb : ∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ j ≤ 4*L, ∀ t ∈ Set.Icc (-1:ℝ) 1,
      ‖iteratedDeriv j (f i m) t‖ ≤ P^(j+1)) :
    Result L 1 (2*p+25) D H ν (linearGenerator l c ν) (linearSeed (GridCutoff.g L) c l) := by sorry

theorem quartic_expansion (hL : 4 ≤ L)
    (hD : 2*(4*p+31)+12 ≤ D) (hH : D+5 ≤ H) (hH' : 4*(4*p+31)+41 ≤ H)
    (l : List (ℝ × Pulse.Tree ι)) (hl : (l.length:ℝ) ≤ (L:ℝ)^p) (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (ht : ∀ r ∈ l, GridSeed.leaves r.2 = 4) (hb : ∀ r ∈ l, |r.1| ≤ P) :
    Result L 4 (4*p+31) D H 0 (quarticGenerator l) (bracketSeed (GridCutoff.g L) l) := by sorry

end FourierSchur.GridSymbol

end
end

-- Grid Seed Signal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.1. Real Fourier inputs on the given time interval -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSeed
open GridSymbol Set
variable {ι : Type*} {L : ℕ} {P : ℝ}

theorem extend_modes (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hs : ∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 →
      ContDiffOn ℝ (4*L:ℕ) (f i m) (Icc (-1) 1))
    (hc : ∀ i, ∀ t ∈ Icc (-1:ℝ) 1, ∀ θ, (c i t θ:ℂ) =
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * f i m t)
    (hb : ∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ p ≤ 4*L, ∀ t ∈ Icc (-1:ℝ) 1,
      ‖iteratedDerivWithin p (f i m) (Icc (-1) 1) t‖ ≤ P^(p+1)) :
    ∃ (c' : ι → ℝ → ℝ → ℝ) (f' : ι → ℤ → ℝ → ℂ),
      (∀ i, ∀ t ∈ Icc (-1:ℝ) 1, ∀ θ, c' i t θ = c i t θ) ∧
      (∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 → ContDiff ℝ (4*L:ℕ) (f' i m)) ∧
      (∀ i t θ, (c' i t θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * f' i m t) ∧
      (∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ p ≤ 4*L, ∀ t ∈ Icc (-1:ℝ) 1,
        ‖iteratedDeriv p (f' i m) t‖ ≤ P^(p+1)) := by sorry

theorem pointwise_modes [Fintype ι] (f : ι → ℤ → ℝ → ℂ)
    (hb : ∀ p ≤ 4*L, ∀ t ∈ Icc (-1:ℝ) 1,
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, ∑ i, ‖iteratedDerivWithin p (f i m) (Icc (-1) 1) t‖ ≤ P^(p+1)) :
    ∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ p ≤ 4*L, ∀ t ∈ Icc (-1:ℝ) 1,
      ‖iteratedDerivWithin p (f i m) (Icc (-1) 1) t‖ ≤ P^(p+1) := by sorry

end FourierSchur.GridSeed

end
end

-- Grid Cost Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm G.1. Polynomial cost of the literal extrapolation schedule -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridCost
open Pulse GridSeed FreeWords
variable {ι : Type*} {k L p : ℕ} {ν P : ℝ}

theorem steps_power (H : ℕ) (hL : 4 ≤ L) (hk : k ≤ 4) :
    (steps L k ((L:ℝ)^H)⁻¹ : ℝ) ≤ (L:ℝ)^(5*H+11) := by sorry

theorem price_power (H : ℕ) (hL : 4 ≤ L) (hk : k ≤ 4)
    (h : P ≤ (L:ℝ)^(2*p+5)) :
    ((2*L-1:ℕ):ℝ) * (2 * (steps L k ((L:ℝ)^H)⁻¹ * P)) ≤ (L:ℝ)^(5*H + 2*p + 18) := by sorry

theorem bounds (H : ℕ) (hL : 4 ≤ L) (hk : k ≤ 4) (hν : 0 ≤ ν) (S : Seed ι)
    {A B : ℝ} (hS : SeedBound (fun _ => 1) S A ∧ SeedBound id S B)
    (ha : A ≤ (L:ℝ)^(2*p+5)) (hb : B ≤ (L:ℝ)^(2*p+5)) :
    let w := (pulseWord S L k ν ((L:ℝ)^H)⁻¹).reverse
    w.length ≤ L^(5*H + 2*p + 18) ∧ charge id w ≤ (L:ℝ)^(5*H + 2*p + 18) := by sorry

theorem coefficient_charge (l : List ι) (b : ι → ℝ) (h : ∀ i, |b i| ≤ P) :
    charge id (l.map fun i => (i,b i)) ≤ (l.length:ℝ)*P := by sorry

end FourierSchur.GridCost

end
end

-- Prefix Words
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.3. The prefix permutation algebra and the classical site couplings -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.PrefixWords

open PrefixCoordinates MixedConnection TwistSites SiteConnection Finset

variable {k d n u : ℕ} {b : Bool} {i j : Fin k}

def algebra (b : Bool) (n : ℕ) : Subalgebra ℂ (O k d) :=
  Subalgebra.centralizer ℂ
    {R : O k d | ∀ u : ℕ, u+1 < n → Commute (G 1 k d b u) R}

theorem mem {M : O k d} : M ∈ algebra b n ↔
    ∀ R : O k d, (∀ u : ℕ, u+1 < n → Commute (G 1 k d b u) R) → Commute M R := by sorry

theorem adjacent (k d : ℕ) (b : Bool) {u n : ℕ} (hu : u+1 < n) :
    G 1 k d b u ∈ algebra b n := by sorry

theorem star_mem {M : O k d} (hm : M ∈ algebra b n) : star M ∈ algebra b n := by sorry

def Acts (d : ℕ) (b : Bool) (n : ℕ) (i j : Fin k) : Prop :=
  ∃ M : O k d, M ∈ algebra b n ∧
    ∀ f x, M f x = f (Hecke.exchange (b,i) (b,j) x)

theorem step (d : ℕ) (b : Bool) (hij : i.val+1 = j.val) (hj : j.val < n) :
    Acts d b n i j := by sorry

theorem sandwich {p : Fin k} (hi : i ≠ p) (hj : i ≠ j)
    (hp : Acts d b n p j) (hm : Acts d b n i p) : Acts d b n i j := by sorry

theorem ascending (d : ℕ) (b : Bool) {j : Fin k} (hij : i.val < j.val) (hj : j.val < n) :
    Acts d b n i j := by sorry

theorem exchange (d : ℕ) (b : Bool) (hi : i.val < n) (hj : j.val < n) (hne : i ≠ j) :
    Acts d b n i j := by sorry

theorem letter_sum (d : ℕ) {r s : Sites k} (hrs : r ≠ s)
    (f : Space (Sites k) (Fin d)) (x : Sites k → Fin d) :
    (∑ u : Fin d, ∑ v : Fin d, letter r u v * letter s v u) f x =
      f (Hecke.exchange r s x) := by sorry

theorem same_side (d : ℕ) (b : Bool) (hne : i ≠ j)
    (f : Space (Sites k) (Fin d)) (x : Sites k → Fin d) :
    omega (oriented Prod.fst (b,i)) (oriented Prod.fst (b,j)) univ f x =
      f (Hecke.exchange (b,i) (b,j) x) := by sorry

def positions (k : ℕ) (b : Bool) (n : ℕ) : Finset (Sites k) :=
  univ.filter fun r => r.1 = b ∧ r.2.val < n

theorem pair {r s : Sites k} (d : ℕ) (hr : r ∈ positions k b n)
    (hs : s ∈ positions k b n) (hne : r ≠ s) :
    omega (oriented Prod.fst r) (oriented Prod.fst s) (univ : Finset (Fin d)) ∈ algebra b n := by sorry

theorem reorder {α ι V : Type*} [Fintype α] [AddCommMonoid V]
    (A B : Finset ι) (f : α → α → ι → ι → V) :
    (∑ u, ∑ v, ∑ i ∈ A, ∑ j ∈ B, f u v i j) =
      ∑ i ∈ A, ∑ j ∈ B, ∑ u, ∑ v, f u v i j := by sorry

variable {A B D : Finset (Sites k)}

theorem pole_mem (d : ℕ) (hA : A ⊆ positions k b n) (hB : B ⊆ positions k b n)
    (hab : Disjoint A B) (h : ℝ) :
    pole Prod.fst A B (univ : Finset (Fin d)) h ∈ algebra b n := by sorry

theorem phi {W : O k d} {h : ℝ}
    (hA : A ⊆ positions k b n) (hB : B ⊆ positions k b n) (hD : D ⊆ positions k b n)
    (hab : Disjoint A B) (hbd : Disjoint B D)
    (hw : reassociate Prod.fst A B D univ h W) : W ∈ algebra b n := by sorry

end FourierSchur.PrefixWords

end
end

-- Query Capacity Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Occupancy of a simultaneous pulse

A rectangle labels two sets of sites and an interval of letters. The
sign of each of its sides specifies a defining or a dual word. Keeping
these choices fixed gives one kind of interaction. A site is charged
at most once, even if many disjoint intervals use the same sites.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacity
open Finset PrefixCoordinates

structure Rect (S α : Type*) where
  A : Finset S
  B : Finset S
  I : Finset α

variable {S α ι : Type*} [DecidableEq S] {k M : ℕ}

def Rect.sites (z : Rect S α) := z.A ∪ z.B

def Apart (z w : Rect S α) : Prop := Disjoint z.sites w.sites ∨ Disjoint z.I w.I

theorem Apart.symm {z w : Rect S α} (h : Apart z w) : Apart w z := by sorry

def Pulse (p : ι → Rect S α) : Prop :=
  (∀ i, Disjoint (p i).A (p i).B) ∧ Pairwise (fun i j => Apart (p i) (p j))

theorem pulse_list {p : List (Rect S α)} (h : ∀ r ∈ p, Disjoint r.A r.B)
    (hs : p.Pairwise Apart) : Pulse p.get := by sorry

variable [DecidableEq α]

def support (x : S → α) (z : Rect S α) :=
  z.sites.filter (fun i => x i ∈ z.I)

theorem Apart.disjoint {z w : Rect S α} (h : Apart z w) (x : S → α) :
    Disjoint (support x z) (support x w) := by sorry

def side (x : Sites k → α) (b : Bool) (I : Finset α) (T : Finset (Sites k)) :=
  T.filter fun i => i.1 = b ∧ x i ∈ I

theorem side_bound (x : Sites k → α) (b : Bool) (I : Finset α) (T : Finset (Sites k)) :
    (side x b I T).card ≤ k := by sorry

def occupied (x : Sites k → α) (a b : Bool) (z : Rect (Sites k) α) :=
  max (side x a z.I z.A).card (side x b z.I z.B).card

theorem occupied_le (x : Sites k → α) (a b : Bool) (z : Rect (Sites k) α) :
    occupied x a b z ≤ k := by sorry

theorem occupied_support (x : Sites k → α) (a b : Bool) (z : Rect (Sites k) α) :
    occupied x a b z ≤ (support x z).card := by sorry

variable [Fintype ι] {p : ι → Rect (Sites k) α}

theorem Pulse.total (hp : Pulse p) (x : Sites k → α) (a b : Bool) (hk : k ≤ M) :
    ∑ i, occupied x a b (p i) ≤ 2*M := by sorry

theorem Pulse.bound (hp : Pulse p) (x : Sites k → α) (a b : Bool) (hk : k ≤ M) (K : ℕ) :
    (bucket M (fun i => occupied x a b (p i)) K).card ≤ 4*M/K := by sorry

end FourierSchur.QueryCapacity

end
end
