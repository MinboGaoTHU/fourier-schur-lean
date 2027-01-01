import Reference.Interactions.AlphabetTransport
import Reference.Uniformity.GeneratedCircuits
import Reference.Interactions.TwistSites
import Reference.Synthesis.EffectiveLibrary
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Reference.Arithmetic.ModularOperations
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

-- Query Capacity Balance
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. A comb balancing path with a fixed mask budget -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacity
open PrefixCoordinates Finset TwistTree HilbertConnection MixedConnection

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  [Nonempty α] (d : S → Bool) (I : Finset α) (h : ℝ)

theorem balance (b : Bool) (n : ℕ) (E : Finset S) {xs : List (Site S)} {u : ℕ}
    (hl : xs.length ≤ 2^n) (hx : ∀ x ∈ xs, height x ≤ u)
    (hv : (stem b xs .empty).Valid) (he : (stem b xs .empty).support ⊆ E) :
    ∃ (s : Site S) (ls : List (List (Op (Space S α)))),
      Move d I h (stem b xs .empty) s ls.flatten.reverse.prod ∧ height s ≤ u+n+1 ∧
      ls.length ≤ n ∧ ∀ l ∈ ls, Layer d I h l ∧ Steps d I h b E ∅ l ∧ l.length ≤ 2^n := by sorry

def zone (k : ℕ) (b : Bool) := (univ : Finset (Sites k)).filter (fun z => z.1 = b)

theorem arm_path (b : Bool) (k : ℕ) :
    ∃ (s : Site (Sites k)) (ls : List (List (Op (Space (Sites k) α)))),
      Move Prod.fst I h (half b (word k b)) s ls.flatten.reverse.prod ∧
      height s ≤ Nat.clog 2 k + 1 ∧ ls.length ≤ Nat.clog 2 k ∧
      ∀ l ∈ ls, Layer Prod.fst I h l ∧ Steps Prod.fst I h b (zone k b) ∅ l ∧
        l.length ≤ 2^Nat.clog 2 k := by sorry

def Round (I : Finset α) (h : ℝ) {k : ℕ} (l : List (Op (Space (Sites k) α))) : Prop :=
  Layer Prod.fst I h l ∧ l.length ≤ 2^Nat.clog 2 k ∧
    ∃ b, Steps Prod.fst I h b (zone k b) ∅ l

theorem comb_path (k : ℕ) :
    ∃ (s : Site (Sites k)) (ls : List (List (Op (Space (Sites k) α)))),
      Move Prod.fst I h (comb k) s ls.flatten.reverse.prod ∧
      height s ≤ Nat.clog 2 k + 2 ∧ ls.length ≤ 2*Nat.clog 2 k ∧
      ∀ l ∈ ls, Round I h l := by sorry

end FourierSchur.QueryCapacity

end
end

-- Query Rotation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemmas 6.1 and F.6. Dyadic masks for an actual reassociation level

Tag each occupied site by its unique pair. Inactive sites carry a zero
amplitude. Any additional labels introduced by dyadic padding have empty
fresh blocks, so their two Hamiltonians vanish.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QueryRotation
open Finset TransportBracket DyadicPrefix QueryCapacity

variable {S : Type} [DecidableEq S] {m n : ℕ} {E : Finset S} {A B C : Fin m → Finset S}

def flag (E : Finset S) (s : S) : ℂ := if s ∈ E then 1 else 0

def active (A : Fin m → Finset S) (s : S) : ℂ := if ∃ i, s ∈ A i then 1 else 0

theorem active_signed (A : Fin m → Finset S) : Signed (active A) := by sorry

theorem active_support (he : ∀ i, A i ⊆ E) (s : S) (hs : active A s ≠ 0) : s ∈ E := by sorry

def label (hl : m ≤ 2^n) (C : Fin m → Finset S) (s : S) : Fin (2^n) :=
  if h : ∃ i, s ∈ C i then Fin.castLE hl h.choose else ⟨0,by positivity⟩

theorem label_of_mem (hl : m ≤ 2^n) (hp : Pairwise (fun i j => Disjoint (C i) (C j)))
    (i : Fin m) (s : S) (hs : s ∈ C i) : label hl C s = Fin.castLE hl i := by sorry

theorem block_eq (hl : m ≤ 2^n) (hp : Pairwise (fun i j => Disjoint (C i) (C j)))
    (ha : ∀ i, A i ⊆ C i) (i : Fin m) (s : S) :
    oneBlock (label hl C) (active A) (Fin.castLE hl i) s = flag (A i) s := by sorry

theorem block_empty (hl : m ≤ 2^n) (hp : Pairwise (fun i j => Disjoint (C i) (C j)))
    (ha : ∀ i, A i ⊆ C i) (j : Fin (2^n)) (hj : m ≤ j.val) :
    oneBlock (label hl C) (active A) j = 0 := by sorry

variable [Fintype S]

theorem preceding_eq (hl : m ≤ 2^n)
    (hp : Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j)))
    (i : Fin m) (s : S) :
    preceding (label hl (fun j => A j ∪ B j)) (active (fun j => A j ∪ B j)) (Fin.castLE hl i) s =
      flag (before ∅ A B i) s := by sorry

theorem masks (hl : m ≤ 2^n) (hd : ∀ i, Disjoint (A i) (B i))
    (he : ∀ i, A i ∪ B i ⊆ E)
    (hp : Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j))) :
    ∃ (f : S → Fin (2^n)) (u x y : S → ℂ),
      Signed u ∧ Signed x ∧ Signed y ∧ (∀ i, x i * y i = 0) ∧
      (∀ i, u i ≠ 0 → i ∈ E) ∧ (∀ i, x i ≠ 0 → i ∈ E) ∧ (∀ i, y i ≠ 0 → i ∈ E) ∧
      (∀ i : Fin m, ∀ s, oneBlock f x (Fin.castLE hl i) s = (if s ∈ A i then 1 else 0) ∧
        oneBlock f y (Fin.castLE hl i) s = (if s ∈ B i then 1 else 0) ∧
        preceding f u (Fin.castLE hl i) s = (if s ∈ before ∅ A B i then 1 else 0)) ∧
      (∀ j : Fin (2^n), m ≤ j.val → oneBlock f x j = 0 ∧ oneBlock f y j = 0) := by sorry

end FourierSchur.QueryRotation

namespace FourierSchur.QueryRotation
open Finset TransportBracket DyadicPrefix QueryCapacity
open TransportLevel WordCasimir TransportWords TransportNorm
variable {k m n : ℕ} {s : Finset (Fin k)} {b : Fin k → Bool} {δ : ℂ}
  {A B : Fin m → Finset (Fin k)}

theorem rotations (hδ : star δ = δ) (hb : ∀ i ∈ s, ∀ j ∈ s, b i = b j)
    (d : ℕ) (hl : m ≤ 2^n) (hd : ∀ i, Disjoint (A i) (B i))
    (he : ∀ i, A i ∪ B i ⊆ s)
    (hp : Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j))) :
    ∃ H : Fin (n+1) → Op (V k d), (∀ j, Fixed s b δ (H j)) ∧
      (∑ i, ham (letters b) δ (flag (before ∅ A B i)) (flag (A i)) 1 1) =
        ∑ l : Fin n, H l.succ ∧
      (∑ i, ham (letters b) δ (flag (A i)) (flag (B i)) 1 1) = H 0 := by sorry

end FourierSchur.QueryRotation

end
end

-- Query Flow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1 and F.6. Physical generators for the linear short-evolution theorem -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.QueryFlow
open WordCasimir TransportWords TransportAdjoint TransportNorm TransportBlocks
  TransportBracket TransportReference TransportG2 Duhamel DuhamelComparison
open scoped InnerProductSpace

theorem of_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E)
    (h : ∀ v u, ⟪v,A u⟫_ℂ = ⟪-(A v),u⟫_ℂ) : star A = -A := by sorry

def fromInner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {ι : Type} (X : ι → End E)
    (h : ∀ i v u, ⟪v,X i u⟫_ℂ = ⟪-(X i v),u⟫_ℂ) : Flow X := by
  letI := FiniteDimensional.complete ℂ E
  exact flow (E := E) (fun i => LinearMap.toContinuousLinearMap (X i))
    (fun i => of_inner (E := E) _ (h i))

variable {k d w L : ℕ} {C D : ℝ} {ι : Type} {S : Submodule ℂ (V k d)}
  (H : ι → Op (V k d))

def pulses (hi : ∀ i, Preserves S (H i)) (ha : ∀ i, Adj (H i) (H i)) :
    Flow (Y H hi) := by
  refine fromInner (E := Sector S) (Y H hi) ?_
  intro i v u
  exact skew_inner (S:=S) (H i) (hi i) (ha i) v u

theorem pulses_apply (hi : ∀ i, Preserves S (H i)) (ha : ∀ i, Adj (H i) (H i))
    (i : ι) (t : ℝ) :
    (pulses H hi ha).P i t  = pulse (E := Sector S) (skewOp (H i) (hi i)) t := by sorry

theorem uniform_rotations {b : Fin k → Bool} {s : Finset (Fin k)}
    (hi : ∀ i, Preserves (localSpace s d w ⊓ localSpace sᶜ d w) (H i))
    (hL : 4 ≤ L) (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D) (hw : (w : ℝ) ≤ D)
    (hC : D ≤ Real.exp (C*L))
    (hH : ∀ i, Generator (letters b) (D : ℂ)⁻¹ (H i)) :
    Uniform (Y H hi) L (Real.exp ((5*C+1)*L)) ((L:ℝ)^9) := by sorry

variable {A Z : Type} [Fintype A] [Fintype Z] {T : A → Finset (Fin k)}
  {b : A → Bool} {P : Z → Finset A} {X : Z → Set (Fin d)}

theorem alphabet_invariant (hT : Separate T)
    (hH : ∀ i, TransportRectangles.Group (parts T b) (D : ℂ)⁻¹ P X (H i)) :
    ∀ i, Preserves (familySpace T d w) (H i) := by sorry

theorem uniform_alphabet (hT : Separate T)
    (hp : TransportRectangles.partitioned P X) (hP : ∀ z, (P z).card ≤ 4)
    (hne : ∀ z, ∃ a ∈ P z, (T a).Nonempty ∧ (X z).Nonempty)
    (hL : 4 ≤ L) (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D) (hw : (w : ℝ) ≤ D)
    (hC : D ≤ Real.exp (C*L)) (hk : (k : ℝ) ≤ 2*D^2)
    (hH : ∀ i, TransportRectangles.Group (parts T b) (D : ℂ)⁻¹ P X (H i)) :
    Uniform (Y H (alphabet_invariant (w:=w) H hT hH)) L
      (Real.exp ((5*C+1)*L)) ((L:ℝ)^9) := by sorry

end FourierSchur.QueryFlow

end
end

-- Query Flow Coordinates Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Reindexing a transport sector by physical site names -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.QueryFlow
open WordCasimir TransportWords TransportAdjoint Collective
variable {k d : ℕ} {S : Type} [Fintype S] [DecidableEq S] (e : Fin k ≃ S)

def reorder (d : ℕ) :
    EuclideanSpace ℂ (Tableaux.Word k d) →ₗᵢ[ℂ] MixedConnection.Space S (Fin d) where
  toFun v := WithLp.toLp 2 (fun x => v (x ∘ e))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt ((e.arrowCongr (Equiv.refl (Fin d))).symm.sum_comp
      (fun x => ‖v x‖^2))

def physical : V k d →ₗ[ℂ] MixedConnection.Space S (Fin d) :=
  (reorder e d).toLinearMap.comp (wordMap k d)

theorem physical_apply (v : V k d) (x : S → Fin d) :
    physical e v x = vec k d v (x ∘ e) := by sorry

def embed (T : Submodule ℂ (V k d)) : Sector T →ₗᵢ[ℂ] MixedConnection.Space S (Fin d) where
  toLinearMap := (physical e).comp (coord T)
  norm_map' v := ((reorder e d).norm_map _).trans (coord_norm v)

theorem embed_eq (T : Submodule ℂ (V k d)) (v : Sector T) :
    embed e T v = physical e (coord T v) := by sorry

theorem site_apply (a : Fin k) (i j : Fin d) (v : V k d) (x : Tableaux.Word k d) :
    vec k d (site a i j v) x = if x a = i then vec k d v (Function.update x a j) else 0 := by sorry

theorem letter_action (a : Fin k) (i j : Fin d) (v : V k d) :
    MixedConnection.letter (e a) i j (physical e v) = physical e (site a i j v) := by sorry

theorem oriented_action (b : S → Bool) (a : Fin k) (i j : Fin d) (v : V k d) :
    MixedConnection.oriented b (e a) i j (physical e v) =
      physical e (letters (b ∘ e) a i j v) := by sorry

end FourierSchur.QueryFlow

end
end

-- Query Pulse Amplify
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Uniform error for inverse words and retained controls -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.QueryPulse

open GridSymbol QueryCoefficients Pulse Duhamel DuhamelTangent Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q L p m : ℕ}
  {Y : Fin q → End E} {A Z ν s : ℝ}

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] {R : Type*}
  [CStarAlgebra R] (ρ : R →ₐ[ℂ] (U →L[ℂ] U)) (e : E →ₗᵢ[ℂ] U)

variable {W : R}

theorem homogeneous (X T : E →ₗ[ℂ] U) {b : ℝ}
    (hu : ∀ v, ‖v‖ = 1 → ‖X v - T v‖ ≤ b)
    (v : E) : ‖X v - T v‖ ≤ b * ‖v‖ := by sorry

theorem forward_inverse
    (hn : ∀ W ∈ unitary R, ∀ x : U, ‖ρ W x‖ = ‖x‖)
    (F : Flow Y) (hw : W ∈ unitary R) (w : Pulse.Word (Fin q))
    {b : ℝ} (hu : ∀ v : E, ‖v‖ = 1 → ‖e (evolve F w 1 v) - ρ W (e v)‖ ≤ b) (v : E) :
    ‖e (evolve F w 1 v) - ρ W (e v)‖ ≤ b * ‖v‖ ∧
    ‖e (evolve F (reverseWord w) 1 v) - ρ (star W) (e v)‖ ≤ b * ‖v‖ := by sorry

def square {J : Type*} (u : J → U) : ℝ := ∑' i, ‖u i‖^2

omit [NormedSpace ℂ E] [NormedSpace ℂ U] in
theorem amplify {J : Type*} {v : J → E} (hv : Summable fun i => ‖v i‖^2)
    {b : ℝ} (hb : 0 ≤ b) {u : J → U} (h : ∀ i, ‖u i‖ ≤ b * ‖v i‖) :
    (Summable fun i => ‖u i‖^2) ∧
      Real.sqrt (square u) ≤ b * Real.sqrt (square v) := by sorry

theorem segment_tolerance {n d : ℕ} (hL : 4 ≤ L) (hn : n ≤ L^d)
    (ht : 2 * Nat.factorial (d+1) ≤ L) (A : ℝ) :
    Real.exp (-(A+1)*L) + n * Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.QueryPulse

end
end

-- Query Pulse Segments
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Generating the pulse list for an entire product of segments -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.QueryPulse

open GridSymbol QueryCoefficients Pulse Duhamel DuhamelTangent Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {q L p m : ℕ}
  {Y : Fin q → End E} {A Z ν s : ℝ}

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {R : Type*}
  [CStarAlgebra R] (ρ : R →ₐ[ℂ] (U →L[ℂ] U)) (e : E →ₗᵢ[ℂ] U)

open QuerySegments

def pattern (L p q n : ℕ) : List (Fin q) :=
  (List.replicate n ((word L p (fun _ : Fin q => .constant) (fun _ => 0) 0 0).map Prod.fst)).flatten

theorem pattern_add (L p q n m : ℕ) :
    pattern L p q (n+m) = pattern L p q m ++ pattern L p q n := by sorry

variable [CompleteSpace U] [CompleteSpace E] {n : ℕ} {W : R}

theorem segments (hρ : Continuous ρ)
    (hn : ∀ W ∈ unitary R, ∀ x : U, ‖ρ W x‖ = ‖x‖)
    (F : Flow Y) (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (h : DuhamelComparison.Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m))
    (hu : Uses (ok ρ e Y L p m A Z) n W) :
    ∃ w : Pulse.Word (Fin q), w.map Prod.fst = pattern L p q n ∧
      w.length ≤ n * L^(expn p) ∧ (∀ a ∈ w, |a.2| ≤ 1) ∧
      ∀ v : E, ‖v‖ = 1 →
        ‖e (evolve F w 1 v) - ρ W (e v)‖ ≤ (n:ℝ) * Real.exp (-A*L) := by sorry

end FourierSchur.QueryPulse

end
end

-- Query Segments Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Passing the real symbol through a Hilbert space embedding

One intertwining identity per fixed generator suffices. The identity outside
the promised sector is never used.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegments
open QueryCoefficients Duhamel QueryPulse Connection ConnectionCommute

variable {R : Type*} [CStarAlgebra R]
  {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {q L p m n : ℕ} {ρ : R →ₐ[ℂ] (U →L[ℂ] U)} {e : E →ₗᵢ[ℂ] U}
  {A C T δ b : ℝ} {W X Y B P Q : R}

def Realizes (ρ : R →ₐ[ℂ] (U →L[ℂ] U)) (e : E →ₗᵢ[ℂ] U)
    (Z : Fin q → R) (F : Fin q → End E) : Prop :=
  ∀ i v, ρ (Z i) (e v) = e (F i v)

def allowance (L p m : ℕ) (A C : ℝ) := ((L:ℝ)^small p m A C)⁻¹

theorem Signal.ok {Z : Fin q → R} {F : Fin q → End E} {H : ℝ → R}
    (hr : Realizes ρ e Z F) (h : Signal Z (allowance L p m A C) H) :
    QueryPulse.ok ρ e F L p m A C H := by sorry

theorem finite_pieces {Z : Fin (q+1) → R} {F : Fin (q+1) → End E}
    (hr : Realizes ρ e Z F) (h : Mesh T δ n) (hs : δ*|b| ≤ allowance L p m A C)
    (hX : X = b • ∑ i : Fin q, Z i.succ) (hY : Y = b • Z 0) (hw : Phi X Y W) :
    ∃ V, Uses (QueryPulse.ok ρ e F L p m A C) (3*n) V ∧
      ‖V-W‖ ≤ (2*‖Y‖+2*‖X‖) * cutoff T := by sorry

theorem split_pieces {Z : Fin 3 → R} {F : Fin 3 → End E}
    (hr : Realizes ρ e Z F) (h : Mesh T δ n) (hs : δ*|b| ≤ allowance L p m A C)
    (hZ : ∀ i, Infinity.field B P Q (sample i) = b • Z i) (hw : Split B P Q W) :
    ∃ V, Uses (QueryPulse.ok ρ e F L p m A C) (4*n) V ∧
      ‖V-W‖ ≤ twistCost B P Q * cutoff T := by sorry

end FourierSchur.QuerySegments

end
end

-- Query Capacity Phi
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Combining one rotation layer into a single two-pole problem

Reflection reverses the normalized transport and swaps its residues.
The earlier pair and all of its prefix are contained in the later
prefix, so total invariance gives all four cross-commutators.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.QueryCapacity
open Filter Finset TwistTree TwistSites HilbertConnection MixedConnection SiteConnection
open Connection ConnectionCommute
open scoped Topology

section
variable {R : Type*} [CStarAlgebra R] {X Y F : R}

theorem flip_phi (h : Phi X Y F) : Phi Y X (star F) := by sorry

theorem zero_phi (R : Type*) [CStarAlgebra R] : Phi (0:R) 0 1 := by sorry

theorem fold_phi (fs : List R) (X Y : Fin fs.length → R)
    (hf : ∀ i, Phi (X i) (Y i) (fs.get i))
    (hc : ∀ i j, i < j → Commute (X i) (X j) ∧ Commute (X i) (Y j) ∧
      Commute (Y i) (X j) ∧ Commute (Y i) (Y j)) :
    Phi (∑ i, X i) (∑ i, Y i) fs.reverse.prod := by sorry

end

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {d : S → Bool} {I : Finset α} {h : ℝ} {b : Bool} {n : ℕ} {P : Finset S}

theorem prior_away {A B : Fin n → Finset S}
    (hP : ∀ i, Disjoint P (A i ∪ B i))
    (hp : Pairwise fun i j => Disjoint (A i ∪ B i) (A j ∪ B j)) (i : Fin n) :
    Disjoint (before P A B i) (A i ∪ B i) := by sorry

theorem prior_contains (P : Finset S) (A B : Fin n → Finset S) {i j : Fin n} (hij : i < j) :
    before P A B i ∪ (A i ∪ B i) ⊆ before P A B j := by sorry

theorem pole_later (d : S → Bool) (I : Finset α) (h : ℝ)
    {U V W X Y : Finset S} (hu : Disjoint U V)
    (hs : U ∪ V ⊆ W) (hd : Disjoint W (X ∪ Y)) :
    Commute (pole d U V I h) (pole d W X I h) ∧
    Commute (pole d U V I h) (pole d X Y I h) := by sorry

theorem Steps.phi {fs : List (Op (Space S α))} {A B : Fin fs.length → Finset S}
    (hd : ∀ i, Disjoint (A i) (B i)) (hP : ∀ i, Disjoint P (A i ∪ B i))
    (hp : Pairwise fun i j => Disjoint (A i ∪ B i) (A j ∪ B j))
    (hr : ∀ i, Rot d I h b (before P A B i) (A i) (B i) (fs.get i)) :
    Phi (∑ i, pole d (before P A B i) (A i) I h)
      (∑ i, pole d (A i) (B i) I h) fs.reverse.prod := by sorry

end FourierSchur.QueryCapacity
namespace FourierSchur.QueryCapacity
open Finset PrefixCoordinates TwistTree TwistSites HilbertConnection MixedConnection
open ConnectionCommute DyadicPrefix
open TransportBracket (Signed)

variable {α : Type} [Fintype α] [DecidableEq α] {I : Finset α} {h : ℝ} {k : ℕ}

theorem Round.full {fs : List (Op (Space (Sites k) α))} (hr : Round I h fs) :
    ∃ (b : Bool) (A B : Fin fs.length → Finset (Sites k))
      (f : Sites k → Fin (2^Nat.clog 2 k)) (u x y : Sites k → ℂ),
      Phi (∑ i, pole Prod.fst (before ∅ A B i) (A i) I h)
        (∑ i, pole Prod.fst (A i) (B i) I h) fs.reverse.prod ∧
      Signed u ∧ Signed x ∧ Signed y ∧ (∀ s, x s * y s = 0) ∧
      (∀ s, u s ≠ 0 → s ∈ zone k b) ∧ (∀ s, x s ≠ 0 → s ∈ zone k b) ∧
      (∀ s, y s ≠ 0 → s ∈ zone k b) ∧
      (∀ i : Fin fs.length, ∀ s,
        oneBlock f x (Fin.castLE hr.2.1 i) s = (if s ∈ A i then 1 else 0) ∧
        oneBlock f y (Fin.castLE hr.2.1 i) s = (if s ∈ B i then 1 else 0) ∧
        preceding f u (Fin.castLE hr.2.1 i) s = (if s ∈ before ∅ A B i then 1 else 0)) ∧
      (∀ j : Fin (2^Nat.clog 2 k), fs.length ≤ j.val → oneBlock f x j = 0 ∧ oneBlock f y j = 0) ∧
      Pulse (mask I (oneBlock f x) (oneBlock f y)) ∧
      ∀ l, Pulse (mask I (leftHalf f u l) (rightHalf f x l)) := by sorry

end FourierSchur.QueryCapacity

end
end

-- Query Flow Global
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. The global operator corresponding to a word endomorphism -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.QueryFlow
open WordCasimir
variable {k d : ℕ} {S : Type} [Fintype S] [DecidableEq S] (e : Fin k ≃ S)

def physicalEquiv (d : ℕ) : V k d ≃ₗ[ℂ] MixedConnection.Space S (Fin d) where
  toLinearMap := physical e
  invFun u := (vec k d).symm (fun x => u (x ∘ e.symm))
  left_inv v := by
    apply (vec k d).injective
    rw [LinearEquiv.apply_symm_apply]
    funext x
    change vec k d v ((x ∘ e.symm) ∘ e) = _
    simp [Function.comp_def]
  right_inv u := by
    apply PiLp.ext
    intro x
    change vec k d ((vec k d).symm (fun y => u (y ∘ e.symm))) (x ∘ e) = _
    rw [LinearEquiv.apply_symm_apply]
    simp [Function.comp_def]

theorem physical_surjective (d : ℕ) : Function.Surjective (physical (d:=d) e) := by sorry

def global : Module.End ℂ (V k d) →ₗ[ℂ]
    HilbertConnection.Op (MixedConnection.Space S (Fin d)) where
  toFun H := LinearMap.toContinuousLinearMap
    ((physical e).comp (H.comp (physicalEquiv e d).symm.toLinearMap))
  map_add' H K := by
    apply ContinuousLinearMap.ext
    intro u
    exact map_add (physical e) (H ((physicalEquiv e d).symm u)) (K ((physicalEquiv e d).symm u))
  map_smul' c H := by
    apply ContinuousLinearMap.ext
    intro u
    exact map_smul (physical e) c (H ((physicalEquiv e d).symm u))

theorem global_apply (H : Module.End ℂ (V k d)) (v : V k d) :
    global e H (physical e v) = physical e (H v) := by sorry

theorem global_unique (H : Module.End ℂ (V k d))
    (U : HilbertConnection.Op (MixedConnection.Space S (Fin d)))
    (h : ∀ v, U (physical e v) = physical e (H v)) : U = global e H := by sorry

theorem global_mul (H K : Module.End ℂ (V k d)) :
    global e (H*K) = global e H * global e K := by sorry

theorem global_oriented (b : S → Bool) (a : Fin k) (i j : Fin d) :
    global e (TransportWords.letters (b ∘ e) a i j) = MixedConnection.oriented b (e a) i j := by sorry

end FourierSchur.QueryFlow

end
end

-- Query Pulse Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 6.1. Common digital pulse schedule with arbitrary reference

The count n is the number of regularized pieces before compiling their
pulses. Their accuracy budget includes one unit of exponential slack.
The lower threshold in L may depend on the polynomial degree of the
number of pieces, which can itself depend on the desired accuracy.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.QueryPulse

open GridSymbol QueryCoefficients Pulse Duhamel DuhamelTangent Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {q L p m : ℕ}
  {Y : Fin q → End E} {A Z ν s : ℝ}

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {R : Type*}
  [CStarAlgebra R] (ρ : R →ₐ[ℂ] (U →L[ℂ] U)) (e : E →ₗᵢ[ℂ] U)

open QuerySegments

variable [CompleteSpace U] [CompleteSpace E] {n d : ℕ} {W : R}

theorem compile_segments (hρ : Continuous ρ)
    (hn : ∀ W ∈ unitary R, ∀ x : U, ‖ρ W x‖ = ‖x‖)
    (F : Flow Y) (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (h : DuhamelComparison.Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m))
    (hu : Uses (ok ρ e Y L p m (A+1) Z) n W) (hd : n ≤ L^d)
    (ht : 2 * Nat.factorial (d+1) ≤ L) :
    ∃ w : Pulse.Word (Fin q), w.map Prod.fst = pattern L p q n ∧
      w.length ≤ L^(d + expn p) ∧ (∀ a ∈ w, |a.2| ≤ 1) ∧
      let z := quantize (angleBits L (d + expn p) m (A+1) Z) w
      (∀ a ∈ z, |a.2| ≤ 1) ∧ (∀ a ∈ reverseWord z, |a.2| ≤ 1) ∧
      ∀ v : E, ‖e (evolve F z 1 v) - ρ W (e v)‖ ≤ Real.exp (-A*L) * ‖v‖ ∧
        ‖e (evolve F (reverseWord z) 1 v) - ρ (star W) (e v)‖ ≤ Real.exp (-A*L) * ‖v‖ := by sorry

/-- Either orientation, including the reversed order of the pulses. -/
def orient (backward : Bool) (w : Pulse.Word (Fin q)) :=
  if backward then reverseWord w else w

def target (backward : Bool) (W : R) :=
  if backward then star W else W

def orientedPattern (backward : Bool) (L p q n : ℕ) :=
  if backward then (pattern L p q n).reverse else pattern L p q n

theorem shared (b : Bool) (k : ℕ) (w : Pulse.Word (Fin q))
    (hw : w.map Prod.fst = pattern L p q n) :
    (orient b (quantize k w)).map Prod.fst = orientedPattern b L p q n := by sorry

theorem controlled {κ : Type*} (hρ : Continuous ρ)
    (hn : ∀ W ∈ unitary R, ∀ x : U, ‖ρ W x‖ = ‖x‖)
    (F : Flow Y) (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (h : DuhamelComparison.Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m))
    (W : κ → R) (hu : ∀ i, Uses (ok ρ e Y L p m (A+1) Z) n (W i)) (hd : n ≤ L^d)
    (ht : 2 * Nat.factorial (d+1) ≤ L) :
    ∃ w : κ → Pulse.Word (Fin q), ∀ b : Bool,
      let z := fun i => orient b (quantize (angleBits L (d + expn p) m (A+1) Z) (w i))
      (∀ i, (z i).map Prod.fst = orientedPattern b L p q n ∧
        (z i).length ≤ L^(d + expn p) ∧ (∀ a ∈ z i, |a.2| ≤ 1)) ∧
      ∀ {J : Type*} (c : J → κ) (v : J → E), Summable (fun j => ‖v j‖^2) →
        let err := fun j => e (evolve F (z (c j)) 1 (v j)) -
          ρ (target b (W (c j))) (e (v j))
        (Summable fun j => ‖err j‖^2) ∧
          Real.sqrt (square err) ≤ Real.exp (-A*L) * Real.sqrt (square v) := by sorry

end FourierSchur.QueryPulse

end
end

-- Query Flow Coordinates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. The operator realization on named physical sites -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QueryFlow
open WordCasimir
variable {k d q : ℕ} {S : Type} [Fintype S] [DecidableEq S] (e : Fin k ≃ S)
  {T : Submodule ℂ (V k d)}

theorem realizes (H : Fin q → Module.End ℂ (V k d)) (hi : ∀ i, Preserves T (H i))
    (Z : Fin q → HilbertConnection.Op (MixedConnection.Space S (Fin d)))
    (hz : ∀ i v, Z i (physical e v) = physical e (Complex.I • H i v)) :
    QuerySegments.Realizes (E := Sector T) (U := MixedConnection.Space S (Fin d)) (AlgHom.id ℂ (HilbertConnection.Op (MixedConnection.Space S (Fin d))))
      (embed e T) Z (Y H hi) := by sorry

end FourierSchur.QueryFlow

end
end

-- Query Rotation Global
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Exact physical poles for a rotation layer

The word convention transposes the matrix indices in each mask. The
exchange of the two indices of the double sum compensates for both
transposes without reversing the order of the operator product.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.QueryRotation
open Finset QueryFlow QueryCapacity WordCasimir TransportWords TransportBracket
open MixedConnection Collective TransportNorm TransportLevel
open TwistSites (pole)

variable {S : Type} [Fintype S] [DecidableEq S] {k d m n : ℕ} (e : Fin k ≃ S)
  {b : S → Bool} {D : ℝ} {E : Finset S} {A B : Fin m → Finset S}

theorem block_global (b : S → Bool) (P : Finset S) (i j : Fin d) :
    MixedConnection.block b P i j = QueryFlow.global e
      (mask (letters (b ∘ e)) univ (flag (P.map e.symm.toEmbedding)) j i) := by sorry

theorem coupling_global (b : S → Bool) (P Q : Finset S) :
    coupling b P Q (univ : Finset (Fin d)) =
      QueryFlow.global e (coupled (fun _ _ : Fin d => 1)
        (mask (letters (b ∘ e)) univ (flag (P.map e.symm.toEmbedding)))
        (mask (letters (b ∘ e)) univ (flag (Q.map e.symm.toEmbedding)))) := by sorry

theorem pole_global (hD : 0 < D) (b : S → Bool) (P Q : Finset S) (h : ℝ) :
    pole b P Q (univ : Finset (Fin d)) h =
      (-D*h) • (Complex.I • QueryFlow.global e (ham (letters (b ∘ e)) (D:ℂ)⁻¹
        (flag (P.map e.symm.toEmbedding)) (flag (Q.map e.symm.toEmbedding)) 1 1)) := by sorry

theorem before_map (A B : Fin m → Finset S) (i : Fin m) :
    (before ∅ A B i).map e.symm.toEmbedding =
      before ∅ (fun j => (A j).map e.symm.toEmbedding) (fun j => (B j).map e.symm.toEmbedding) i := by sorry

theorem global_rotations (hD : 0 < D) (hb : ∀ i ∈ E, ∀ j ∈ E, b i = b j)
    (d : ℕ) (h : ℝ) (hl : m ≤ 2^n) (hd : ∀ i, Disjoint (A i) (B i))
    (he : ∀ i, A i ∪ B i ⊆ E)
    (hp : Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j))) :
    ∃ H : Fin (n+1) → Op (V k d),
      (∀ j, Fixed (E.map e.symm.toEmbedding) (b ∘ e) (D:ℂ)⁻¹ (H j)) ∧
      (∑ i, pole b (before ∅ A B i) (A i) univ h) =
        (-D*h) • ∑ i : Fin n, Complex.I • QueryFlow.global e (H i.succ) ∧
      (∑ i, pole b (A i) (B i) univ h) = (-D*h) • (Complex.I • QueryFlow.global e (H 0)) := by sorry

end FourierSchur.QueryRotation

end
end

-- Query Segments Approx
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A polynomial pulse schedule for each regularized connection

The generator-index pattern, length, mesh, and global error apply uniformly
to the whole range of the scale b. Only the pulse angles depend on b.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QuerySegments
open QueryPulse Duhamel Connection ConnectionCommute Pulse

structure Parameters (L p m r : ℕ) (A C K : ℝ) : Prop where
  long : 4 ≤ L
  accuracy : 0 ≤ A
  tail : 0 ≤ K
  horizon : 2*(A + 1 + K) ≤ L
  tolerance : 2 * Nat.factorial (depth p m r A C + 4) ≤ L

variable {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {q L p m n r : ℕ} {A C K b : ℝ} {W X Y B P Q : U →L[ℂ] U}
  {e : E →ₗᵢ[ℂ] U}

def lengthExponent (p m r : ℕ) (A C : ℝ) := depth p m r A C + 3 + expn p

def Compiled (e : E →ₗᵢ[ℂ] U) {G : Fin q → End E} (F : Flow G) (L p m r j : ℕ)
    (A C : ℝ) (W : U →L[ℂ] U) : Prop :=
  ∃ w : Pulse.Word (Fin q), w.map Prod.fst = pattern L p q (j * meshSize L p m r A C) ∧
    w.length ≤ L^lengthExponent p m r A C ∧ (∀ a ∈ w, |a.2| ≤ 1) ∧
    let z := quantize (angleBits L (lengthExponent p m r A C) m (A+1) C) w
    (∀ a ∈ z, |a.2| ≤ 1) ∧ (∀ a ∈ reverseWord z, |a.2| ≤ 1) ∧
    ∀ v : E, ‖e (evolve F z 1 v) - W (e v)‖ ≤ 2 * Real.exp (-A*L) * ‖v‖ ∧
      ‖e (evolve F (reverseWord z) 1 v) - star W (e v)‖ ≤ 2 * Real.exp (-A*L) * ‖v‖

omit [CompleteSpace U] [CompleteSpace E] in
theorem residual {V : U →L[ℂ] U} (he : ‖V-W‖ ≤ Real.exp (-(A+1)*L))
    (v : E) {x : U} (hx : ‖x - V (e v)‖ ≤ Real.exp (-A*L) * ‖v‖) :
    ‖x - W (e v)‖ ≤ 2 * Real.exp (-A*L) * ‖v‖ := by sorry

theorem compile {G : Fin q → End E} (F : Flow G) {j : ℕ} (hj : j ≤ 4)
    (hl : Parameters L p m r A C K) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (C*L)) ((L:ℝ)^m))
    {V : U →L[ℂ] U}
    (hv : Uses (QueryPulse.ok (AlgHom.id ℂ (U →L[ℂ] U)) e G L p m (A+1) C)
      (j * meshSize L p m r A C) V)
    (he : ‖V-W‖ ≤ Real.exp (-(A+1)*L)) : Compiled e F L p m r j A C W := by sorry

theorem compile_finite {Z : Fin (q+1) → (U →L[ℂ] U)} {G : Fin (q+1) → End E}
    (F : Flow G) (hl : Parameters L p m r A C K)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z G) (hb : |b| ≤ (L:ℝ)^r)
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp (K*L))
    (hX : X = b • ∑ i : Fin q, Z i.succ) (hY : Y = b • Z 0) (hw : Phi X Y W) :
    Compiled e F L p m r 3 A C W := by sorry

theorem compile_split {Z : Fin 3 → (U →L[ℂ] U)} {G : Fin 3 → End E}
    (F : Flow G) (hl : Parameters L p m r A C K)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z G) (hb : |b| ≤ (L:ℝ)^r)
    (ht : twistCost B P Q ≤ Real.exp (K*L))
    (hZ : ∀ i, Infinity.field B P Q (sample i) = b • Z i) (hw : Split B P Q W) :
    Compiled e F L p m r 4 A C W := by sorry

end FourierSchur.QuerySegments

end
end

-- Query Flow Realizes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Global skew generators and their restriction to a sector -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.QueryFlow
open WordCasimir TransportAdjoint
open scoped InnerProductSpace
variable {k d q : ℕ} {S : Type} [Fintype S] [DecidableEq S] (e : Fin k ≃ S)
  {T : Submodule ℂ (V k d)}

theorem realizes_global (H : Fin q → Module.End ℂ (V k d)) (hi : ∀ i, Preserves T (H i)) :
    QuerySegments.Realizes (E := Sector T) (U := MixedConnection.Space S (Fin d)) (AlgHom.id ℂ (HilbertConnection.Op (MixedConnection.Space S (Fin d))))
      (embed e T) (fun i => Complex.I • global e (H i)) (Y H hi) := by sorry

theorem physical_inner (v u : V k d) :
    ⟪physical e v,physical e u⟫_ℂ = form v u := by sorry

theorem global_star {H K : Module.End ℂ (V k d)} (h : Adj H K) :
    star (global e H) = global e K := by sorry

end FourierSchur.QueryFlow

end
end

-- Query Rotation Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Pair supports of each of the actual fixed Hamiltonians -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.QueryRotation
open Finset QueryFlow QueryCapacity WordCasimir TransportWords TransportBracket
open MixedConnection TransportNorm TransportLevel DyadicPrefix

variable {S : Type} [DecidableEq S] {k d m n : ℕ} {E : Finset S} {p : S → ℂ}

def BitsOn (E : Finset S) (p : S → ℂ) := ∀ i, p i = 0 ∨ p i = 1 ∧ i ∈ E

theorem active_bits {A : Fin m → Finset S} (he : ∀ i, A i ⊆ E) :
    BitsOn E (active A) := by sorry

theorem BitsOn.pick (hp : BitsOn E p) (f : S → Fin (2^n)) (j : Fin (2^n)) :
    BitsOn E (oneBlock f p j) := by sorry

theorem BitsOn.mul (hp : BitsOn E p) {q : S → ℂ} (hq : ∀ i, q i = 0 ∨ q i = 1) :
    BitsOn E (fun i => q i * p i) := by sorry

theorem BitsOn.signed (hp : BitsOn E p) (e : Fin k ≃ S) : Signed (p ∘ e) := by sorry

theorem BitsOn.mem (hp : BitsOn E p) (e : Fin k ≃ S) {i : Fin k} (hi : (p ∘ e) i ≠ 0) :
    i ∈ E.map e.symm.toEmbedding := by sorry

variable [Fintype S]

theorem BitsOn.eq (hp : BitsOn E p) (e : Fin k ≃ S) :
    flag ((univ.filter fun s => p s ≠ 0).map e.symm.toEmbedding) = p ∘ e := by sorry

def Routed (e : Fin k ≃ S) (n : ℕ) (E : Finset S) (b : S → Bool) (δ : ℂ) (H : Op (V k d)) : Prop :=
  ∃ P Q : Fin (2^n) → Finset S,
    QueryCapacity.Pulse (fun j => ⟨P j,Q j,(univ : Finset (Fin d))⟩) ∧
    (∀ j, P j ∪ Q j ⊆ E) ∧
    QueryFlow.global e H = δ • ∑ j, coupling b (P j) (Q j) univ

variable (e : Fin k ≃ S) {b : S → Bool} {δ : ℂ}

theorem route_sum (hδ : star δ = δ) (hb : ∀ i ∈ E, ∀ j ∈ E, b i = b j)
    (d : ℕ) (P Q : Fin (2^n) → S → ℂ) (hp : ∀ j, BitsOn E (P j)) (hq : ∀ j, BitsOn E (Q j))
    (hc : QueryCapacity.Pulse (QueryCapacity.mask (univ : Finset (Fin d)) P Q))
    (hg : Generator (letters (d:=d) (b ∘ e)) δ
      (∑ j, ham (letters (b ∘ e)) δ (P j ∘ e) (Q j ∘ e) 1 1)) :
    let H := ∑ j, ham (letters (d:=d) (b ∘ e)) δ (P j ∘ e) (Q j ∘ e) 1 1
    Fixed (E.map e.symm.toEmbedding) (b ∘ e) δ H ∧ Routed e n E b δ H := by sorry

theorem route_all (hδ : star δ = δ) (hb : ∀ i ∈ E, ∀ j ∈ E, b i = b j)
    (d : ℕ) (f : S → Fin (2^n)) {u x y : S → ℂ}
    (hu : BitsOn E u) (hx : BitsOn E x) (hy : BitsOn E y) (hd : ∀ s, x s * y s = 0) :
    ∃ H : Fin (n+1) → Op (V k d),
      (∀ j, Fixed (E.map e.symm.toEmbedding) (b ∘ e) δ (H j) ∧ Routed e n E b δ (H j)) ∧
      (∑ j, ham (letters (b ∘ e)) δ (preceding f u j ∘ e) (oneBlock f x j ∘ e) 1 1) =
        ∑ l : Fin n, H l.succ ∧
      (∑ j, ham (letters (b ∘ e)) δ (oneBlock f x j ∘ e) (oneBlock f y j ∘ e) 1 1) = H 0 := by sorry

variable {A B : Fin m → Finset S}

theorem finite_routed (hδ : star δ = δ) (hb : ∀ i ∈ E, ∀ j ∈ E, b i = b j)
    (d : ℕ) (hl : m ≤ 2^n) (hd : ∀ i, Disjoint (A i) (B i))
    (he : ∀ i, A i ∪ B i ⊆ E)
    (hp : Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j))) :
    ∃ H : Fin (n+1) → Op (V k d),
      (∀ j, Fixed (E.map e.symm.toEmbedding) (b ∘ e) δ (H j) ∧ Routed e n E b δ (H j)) ∧
      (∑ i, ham (letters (b ∘ e)) δ (flag (before ∅ A B i) ∘ e) (flag (A i) ∘ e) 1 1) =
        ∑ l : Fin n, H l.succ ∧
      (∑ i, ham (letters (b ∘ e)) δ (flag (A i) ∘ e) (flag (B i) ∘ e) 1 1) = H 0 := by sorry

end FourierSchur.QueryRotation

namespace FourierSchur.QueryRotation
open Finset QueryFlow QueryCapacity WordCasimir TransportNorm TransportLevel
open TwistSites (pole)
variable {S : Type} [Fintype S] [DecidableEq S] {k d m n : ℕ} {E : Finset S}
  (e : Fin k ≃ S) {b : S → Bool} {D : ℝ} {A B : Fin m → Finset S}

theorem flag_map (P : Finset S) :
    flag (P.map e.symm.toEmbedding) = flag P ∘ e := by sorry

theorem global_routed (hD : 0 < D) (hb : ∀ i ∈ E, ∀ j ∈ E, b i = b j)
    (d : ℕ) (h : ℝ) (hl : m ≤ 2^n) (hd : ∀ i, Disjoint (A i) (B i))
    (he : ∀ i, A i ∪ B i ⊆ E)
    (hp : Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j))) :
    ∃ H : Fin (n+1) → Op (V k d),
      (∀ j, Fixed (E.map e.symm.toEmbedding) (b ∘ e) (D:ℂ)⁻¹ (H j)) ∧
      (∑ i, pole b (before ∅ A B i) (A i) univ h) =
        (-D*h) • ∑ i : Fin n, Complex.I • QueryFlow.global e (H i.succ) ∧
      (∑ i, pole b (A i) (B i) univ h) = (-D*h) • (Complex.I • QueryFlow.global e (H 0)) ∧
      ∀ j, Routed e n E b (D:ℂ)⁻¹ (H j) := by sorry

end FourierSchur.QueryRotation

end
end

-- Query Segments Lift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Applying G.1 to the actual generators controlled by Lemma F.6 -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.QuerySegmentsFlow
open QueryFlow QuerySegments MixedConnection WordCasimir TransportBlocks TransportLevel
open TransportAdjoint ConnectionCommute Connection TransportRectangles

variable {S : Type} [Fintype S] [DecidableEq S] {k d q w L p r : ℕ}
  {C D A K h : ℝ} (e : Fin k ≃ S)
  {W X Y B P Q : HilbertConnection.Op (Space S (Fin d))}

def Built (T : Submodule ℂ (V k d)) (H : Fin q → Module.End ℂ (V k d))
    (L p r j : ℕ) (A C : ℝ) (W : HilbertConnection.Op (Space S (Fin d))) : Prop :=
  ∃ (hi : ∀ i, Preserves T (H i)) (ha : ∀ i, Adj (H i) (H i)),
    Compiled (E := Sector T) (U := Space S (Fin d)) (embed e T)
      (pulses H hi ha) L p 9 r j A (5*C+1) W

theorem fixed_invariant {s : Finset (Fin k)} {b : Fin k → Bool}
    {H : Module.End ℂ (V k d)} {z : ℂ}
    (hh : Fixed s b z H) : Preserves (pairSpace s d w) H := by sorry

theorem fixed_generator {s : Finset (Fin k)} {b : Fin k → Bool}
    {H : Module.End ℂ (V k d)} {z : ℂ}
    (hh : Fixed s b z H) : TransportBracket.Generator (TransportWords.letters b) z H := by sorry

structure Data (k d w L p r : ℕ) (C D A h : ℝ) : Prop where
  params : Parameters L p 9 r A (5*C+1) (1 + 12*C)
  nonnegative : 0 ≤ C
  positive : 1 ≤ D
  letters : (d : ℝ) ≤ D
  width : (w : ℝ) ≤ D
  capacity : (k : ℝ) ≤ 2 * D^2
  bound : D ≤ Real.exp (C*L)
  sites : (k : ℝ) ≤ Real.exp (C*L)
  parameter : |h| ≤ 1
  scale : |-D*h| ≤ (L:ℝ)^r

end FourierSchur.QuerySegmentsFlow

end
end

-- Query Segments Balance
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Regular singular sector lifting -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.QuerySegmentsFlow
open QueryFlow QuerySegments MixedConnection WordCasimir TransportBlocks TransportLevel
open TransportAdjoint ConnectionCommute Connection TransportRectangles

attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {S : Type} [Fintype S] [DecidableEq S] {k d q w L p r : ℕ}
  {C D A K h : ℝ} (e : Fin k ≃ S)
  {W X Y B P Q : HilbertConnection.Op (Space S (Fin d))}

theorem raw_finite {T : Submodule ℂ (V k d)}
    (τ : Sector T →ₗᵢ[ℂ] Space S (Fin d))
    (G : Fin (q+1) → Duhamel.End (Sector T)) (F : Duhamel.Flow G)
    (Z : Fin (q+1) → HilbertConnection.Op (Space S (Fin d)))
    (hd : Data k d w L p r C D A h)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform (E := Sector T) G L (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (hr : Realizes (E := Sector T) (U := Space S (Fin d)) (AlgHom.id ℂ (HilbertConnection.Op (Space S (Fin d)))) τ Z G)
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp ((1+12*C)*L))
    (hx : X = (-D*h) • ∑ i : Fin q, Z i.succ)
    (hy : Y = (-D*h) • Z 0)
    (hw : Phi X Y W) :
    Compiled (E := Sector T) (U := Space S (Fin d)) (G := G) τ F L p 9 r 3 A (5*C+1) W := by sorry

theorem finite_sector {T : Submodule ℂ (V k d)}
    {H : Fin (q+1) → Module.End ℂ (V k d)}
    (hd : Data k d w L p r C D A h)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hi : ∀ j, Preserves T (H j)) (ha : ∀ j, Adj (H j) (H j))
    (hg : DuhamelComparison.Uniform (E := Sector T) (QueryFlow.Y H hi) L
      (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp ((1+12*C)*L))
    (hx : X = (-D*h) • ∑ i : Fin q, Complex.I • global e (H i.succ))
    (hy : Y = (-D*h) • (Complex.I • global e (H 0)))
    (hw : Phi X Y W) : Built e T H L p r 3 A C W := by sorry

end FourierSchur.QuerySegmentsFlow

end
end

-- Query Segments Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Three-frequency sector lifting -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.QuerySegmentsFlow
open QueryFlow QuerySegments MixedConnection WordCasimir TransportBlocks TransportLevel
open TransportAdjoint ConnectionCommute Connection TransportRectangles

attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {S : Type} [Fintype S] [DecidableEq S] {k d q w L p r : ℕ}
  {C D A K h : ℝ} (e : Fin k ≃ S)
  {W X Y B P Q : HilbertConnection.Op (Space S (Fin d))}

theorem raw_split {T : Submodule ℂ (V k d)}
    (τ : Sector T →ₗᵢ[ℂ] Space S (Fin d))
    (G : Fin 3 → Duhamel.End (Sector T)) (F : Duhamel.Flow G)
    (Z : Fin 3 → HilbertConnection.Op (Space S (Fin d)))
    (hd : Data k d w L p r C D A h)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform (E := Sector T) G L (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (hr : Realizes (E := Sector T) (U := Space S (Fin d)) (AlgHom.id ℂ (HilbertConnection.Op (Space S (Fin d)))) τ Z G)
    (ht : twistCost B P Q ≤ Real.exp ((1+12*C)*L))
    (hz : ∀ i, Infinity.field B P Q (sample i) = (-D*h) • Z i)
    (hw : Split B P Q W) :
    Compiled (E := Sector T) (U := Space S (Fin d)) (G := G) τ F L p 9 r 4 A (5*C+1) W := by sorry

theorem alphabet_sector {T : Submodule ℂ (V k d)}
    {H : Fin 3 → Module.End ℂ (V k d)}
    (hd : Data k d w L p r C D A h)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hi : ∀ j, Preserves T (H j)) (ha : ∀ j, Adj (H j) (H j))
    (hg : DuhamelComparison.Uniform (E := Sector T) (QueryFlow.Y H hi) L
      (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (ht : twistCost B P Q ≤ Real.exp ((1+12*C)*L))
    (hz : ∀ i, Infinity.field B P Q (sample i) = (-D*h) • (Complex.I • global e (H i)))
    (hw : Split B P Q W) : Built e T H L p r 4 A C W := by sorry

end FourierSchur.QuerySegmentsFlow

end
end

-- Query Segments Flow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # F.6 uniform bounds transferred to the physical word subspaces -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.QuerySegmentsFlow
open QueryFlow QuerySegments MixedConnection WordCasimir TransportBlocks TransportLevel
open TransportAdjoint ConnectionCommute Connection TransportRectangles

attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {S : Type} [Fintype S] [DecidableEq S] {k d q w L p r : ℕ}
  {C D A K h : ℝ} (e : Fin k ≃ S)
  {W X Y B P Q : HilbertConnection.Op (Space S (Fin d))}

theorem rotation {s : Finset (Fin k)} {b : Fin k → Bool}
    {H : Fin (q+1) → Module.End ℂ (V k d)}
    (hd : Data k d w L p r C D A h)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hf : ∀ j, Fixed s b (D:ℂ)⁻¹ (H j))
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp ((1+12*C)*L))
    (hx : X = (-D*h) • ∑ i : Fin q, Complex.I • global e (H i.succ))
    (hy : Y = (-D*h) • (Complex.I • global e (H 0)))
    (hw : Phi X Y W) : Built e (pairSpace s d w) H L p r 3 A C W := by sorry

theorem alphabet {ι J : Type} [Fintype ι] [Fintype J]
    {T : ι → Finset (Fin k)} {o : ι → Bool} {U : J → Finset ι} {I : J → Set (Fin d)}
    {H : Fin 3 → Module.End ℂ (V k d)}
    (hd : Data k d w L p r C D A h)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hst : Separate T) (hpart : partitioned U I) (hsize : ∀ j, (U j).card ≤ 4)
    (hne : ∀ j, ∃ a ∈ U j, (T a).Nonempty ∧ (I j).Nonempty)
    (hf : ∀ j, Adj (H j) (H j) ∧ Group (parts T o) (D:ℂ)⁻¹ U I (H j))
    (ht : twistCost B P Q ≤ Real.exp ((1+12*C)*L))
    (hz : ∀ i, Infinity.field B P Q (sample i) = (-D*h) • (Complex.I • global e (H i)))
    (hw : Split B P Q W) : Built e (familySpace T d w) H L p r 4 A C W := by sorry

end FourierSchur.QuerySegmentsFlow

end
end

-- Query Segments Rotation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Digital pulse schedules for the actual balancing moves of both arms -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FourierSchur.QuerySegmentsRotation
open QueryCapacity QuerySegmentsTail QuerySegmentsFlow PrefixCoordinates QueryFlow
open Finset MixedConnection WordCasimir TwistSites

variable {k d w L p r : ℕ} {C D A h : ℝ}

theorem power (hk : 0 < k) : 2^Nat.clog 2 k ≤ 2*k := by sorry

def source (k : ℕ) : Fin (2*k) ≃ Sites k :=
  (finCongr (show 2*k = Fintype.card (Sites k) by simp [Sites])).trans (Fintype.equivFin _).symm

theorem rescale {n : ℕ} (U V : Fin n → Finset (Sites k))
    (Z : HilbertConnection.Op (Space (Sites k) (Fin d)))
    (hz : (∑ i, pole Prod.fst (U i) (V i) univ 1) = (-D*(1:ℝ)) • Z) (h : ℝ) :
    (∑ i, pole Prod.fst (U i) (V i) univ h) = (-D*h) • Z := by sorry

theorem arm (hk : 0 < k) (hd' : 0 < d) (hD : 0 < D)
    {n : ℕ} (b : Bool) {U V : Fin n → Finset (Sites k)}
    (hl : n ≤ 2^Nat.clog 2 k) (hu : ∀ i, Disjoint (U i) (V i))
    (he : ∀ i, U i ∪ V i ⊆ zone k b)
    (hp : Pairwise fun i j => Disjoint (U i ∪ V i) (U j ∪ V j)) :
    ∃ H : Fin (Nat.clog 2 k+1) → Module.End ℂ (WordCasimir.V (2*k) d),
      let s := (zone k b).map (source k).symm.toEmbedding
      (∀ j, TransportLevel.Fixed s (Prod.fst ∘ source k) (D:ℂ)⁻¹ (H j)) ∧
      (∀ j, QueryRotation.Routed (source k) (Nat.clog 2 k) (zone k b) Prod.fst (D:ℂ)⁻¹ (H j)) ∧
      ∀ {h : ℝ} {w L p r : ℕ} {C A : ℝ} {W : HilbertConnection.Op (Space (Sites k) (Fin d))},
        Data (2*k) d w L p r C D A h → ((Nat.clog 2 k+1:ℕ):ℝ) ≤ (L:ℝ)^p →
        ConnectionCommute.Phi (∑ i, pole Prod.fst (before ∅ U V i) (U i) univ h)
          (∑ i, pole Prod.fst (U i) (V i) univ h) W →
        Built (source k) (TransportLevel.pairSpace s d w) H L p r 3 A C W := by sorry

end FourierSchur.QuerySegmentsRotation

end
end

-- Interaction Layer Ledger Axis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Deterministic Hamiltonians at every balancing row. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FourierSchur.InteractionLayerLedger.Comb
open Finset QueryFlow QueryCapacity WordCasimir TransportWords TransportBracket
open MixedConnection TransportNorm TransportLevel DyadicPrefix QueryRotation
open TwistSites (pole)
section
variable {S : Type} [Fintype S] [DecidableEq S] {k d m n : ℕ} {E : Finset S}
  (e : Fin k ≃ S) {b : S → Bool} {δ : ℂ} {D : ℝ}

def axis (b : S → Bool) (δ : ℂ) (d : ℕ) (f : S → Fin (2^n)) (u x y : S → ℂ) :
    Fin (n+1) → Op (V k d) :=
  let L := letters (d:=d) (b ∘ e)
  let W := ∑ j, ham L δ (oneBlock f x j ∘ e) (oneBlock f y j ∘ e) 1 1
  Fin.cases W (layer L δ 1 1 (f ∘ e) (u ∘ e) (x ∘ e))

def axisFor (b : S → Bool) (δ : ℂ) (d : ℕ) (hl : m ≤ 2^n)
    (A B : Fin m → Finset S) :=
  axis e b δ d (label hl (fun i => A i ∪ B i))
    (active (fun i => A i ∪ B i)) (active A) (active B)

theorem route_all (hδ : star δ = δ) (hb : ∀ i ∈ E, ∀ j ∈ E, b i = b j)
    (d : ℕ) (f : S → Fin (2^n)) {u x y : S → ℂ}
    (hu : BitsOn E u) (hx : BitsOn E x) (hy : BitsOn E y) (hd : ∀ s, x s * y s = 0) :
    ∃ H : Fin (n+1) → Op (V k d), H = axis e b δ d f u x y ∧
      (∀ j, Fixed (E.map e.symm.toEmbedding) (b ∘ e) δ (H j) ∧ Routed e n E b δ (H j)) ∧
      (∑ j, ham (letters (b ∘ e)) δ (preceding f u j ∘ e) (oneBlock f x j ∘ e) 1 1) =
        ∑ l : Fin n, H l.succ ∧
      (∑ j, ham (letters (b ∘ e)) δ (oneBlock f x j ∘ e) (oneBlock f y j ∘ e) 1 1) = H 0 := by sorry

variable {A B : Fin m → Finset S}

theorem finite_routed (hδ : star δ = δ) (hb : ∀ i ∈ E, ∀ j ∈ E, b i = b j)
    (d : ℕ) (hl : m ≤ 2^n) (hd : ∀ i, Disjoint (A i) (B i))
    (he : ∀ i, A i ∪ B i ⊆ E)
    (hp : Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j))) :
    ∃ H : Fin (n+1) → Op (V k d), H = axisFor e b δ d hl A B ∧
      (∀ j, Fixed (E.map e.symm.toEmbedding) (b ∘ e) δ (H j) ∧ Routed e n E b δ (H j)) ∧
      (∑ i, ham (letters (b ∘ e)) δ (flag (before ∅ A B i) ∘ e) (flag (A i) ∘ e) 1 1) =
        ∑ l : Fin n, H l.succ ∧
      (∑ i, ham (letters (b ∘ e)) δ (flag (A i) ∘ e) (flag (B i) ∘ e) 1 1) = H 0 := by sorry

theorem global_routed (hD : 0 < D) (hb : ∀ i ∈ E, ∀ j ∈ E, b i = b j)
    (d : ℕ) (h : ℝ) (hl : m ≤ 2^n) (hd : ∀ i, Disjoint (A i) (B i))
    (he : ∀ i, A i ∪ B i ⊆ E)
    (hp : Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j))) :
    ∃ H : Fin (n+1) → Op (V k d), H = axisFor e b (D:ℂ)⁻¹ d hl A B ∧
      (∀ j, Fixed (E.map e.symm.toEmbedding) (b ∘ e) (D:ℂ)⁻¹ (H j)) ∧
      (∑ i, pole b (before ∅ A B i) (A i) univ h) =
        (-D*h) • ∑ i : Fin n, Complex.I • QueryFlow.global e (H i.succ) ∧
      (∑ i, pole b (A i) (B i) univ h) = (-D*h) • (Complex.I • QueryFlow.global e (H 0)) ∧
      ∀ j, Routed e n E b (D:ℂ)⁻¹ (H j) := by sorry

end

open QuerySegmentsRotation (source rescale)
open QueryCapacity QuerySegmentsTail QuerySegmentsFlow PrefixCoordinates QueryFlow
open Finset MixedConnection WordCasimir TwistSites

variable {k d w L p r : ℕ} {C D A h : ℝ}

theorem rotateArm (hk : 0 < k) (hd' : 0 < d) (hD : 0 < D)
    {n : ℕ} (b : Bool) {U V : Fin n → Finset (Sites k)}
    (hl : n ≤ 2^Nat.clog 2 k) (hu : ∀ i, Disjoint (U i) (V i))
    (he : ∀ i, U i ∪ V i ⊆ zone k b)
    (hp : Pairwise fun i j => Disjoint (U i ∪ V i) (U j ∪ V j)) :
    ∃ H : Fin (Nat.clog 2 k+1) → Module.End ℂ (WordCasimir.V (2*k) d),
      H = axisFor (source k) Prod.fst (D:ℂ)⁻¹ d hl U V ∧
      let s := (zone k b).map (source k).symm.toEmbedding
      (∀ j, TransportLevel.Fixed s (Prod.fst ∘ source k) (D:ℂ)⁻¹ (H j)) ∧
      (∀ j, QueryRotation.Routed (source k) (Nat.clog 2 k) (zone k b) Prod.fst (D:ℂ)⁻¹ (H j)) ∧
      ∀ {h : ℝ} {w L p r : ℕ} {C A : ℝ} {W : HilbertConnection.Op (Space (Sites k) (Fin d))},
        Data (2*k) d w L p r C D A h → ((Nat.clog 2 k+1:ℕ):ℝ) ≤ (L:ℝ)^p →
        ConnectionCommute.Phi (∑ i, pole Prod.fst (before ∅ U V i) (U i) univ h)
          (∑ i, pole Prod.fst (U i) (V i) univ h) W →
        Built (source k) (TransportLevel.pairSpace s d w) H L p r 3 A C W := by sorry

end FourierSchur.InteractionLayerLedger.Comb

end
end
